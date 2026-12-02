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
namespace PEqualNP.Outside.V_meta_126931__k11_aux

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

def dom_80 : Nat := 0x50005000500050
def goal_80 : Nat := 0x10005000100000
def roots_80 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_80
def pairsG : List (Nat × Nat) := [(4, 20), (4, 36), (6, 38), (54, 52), (22, 20), (54, 38), (4, 38), (4, 52), (22, 52), (6, 36), (6, 20), (22, 38), (54, 36), (54, 20), (6, 52), (22, 36)]
def r1sG : List Nat := [0x4, 0x4, 0x6, 0x36, 0x16, 0x36, 0x4, 0x4, 0x16, 0x6, 0x6, 0x16, 0x36, 0x36, 0x6, 0x16]
def r2sG : List Nat := [0x14, 0x24, 0x26, 0x34, 0x14, 0x26, 0x26, 0x34, 0x34, 0x24, 0x14, 0x26, 0x24, 0x14, 0x34, 0x24]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x161616141414, 0x363636141414, 0x363636242424]
def goalM : Nat := goal_80 &&& dom_80
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x40cf823c11911f8f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00000000140000001400002000200020002010001000100010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3028b938ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbee65990864f79b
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_80 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_80 goalM u ys) : RunD dom_80 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_80 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_80.map (· &&& dom_80)).sublists.all
  (rootCheck dom_80 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_80 roots_80 goal_80 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_80

theorem low_80 : Lower dom_80 roots_80 goal_80 4 := S_80.noCircuit

def dom_91 : Nat := 0x5000500050005000
def goal_91 : Nat := 0x1000500010000000
def roots_91 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_91
def pairsG : List (Nat × Nat) := [(12, 28), (14, 46), (12, 44), (30, 28), (62, 46), (62, 60), (12, 60), (12, 46), (14, 44), (14, 28), (30, 46), (30, 60), (62, 44), (62, 28), (14, 60), (30, 44)]
def r1sG : List Nat := [0xc, 0xe, 0xc, 0x1e, 0x3e, 0x3e, 0xc, 0xc, 0xe, 0xe, 0x1e, 0x1e, 0x3e, 0x3e, 0xe, 0x1e]
def r2sG : List Nat := [0x1c, 0x2e, 0x2c, 0x1c, 0x2e, 0x3c, 0x3c, 0x2e, 0x2c, 0x1c, 0x2e, 0x3c, 0x2c, 0x1c, 0x3c, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1e1e1e1c1c1c, 0x3e3e3e1c1c1c, 0x3e3e3e2c2c2c]
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xae82a9d839b785ee
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a0000000000140000001400000020002000200020001000100010001000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030bc38ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xddf66a690492fb6d
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_91.map (· &&& dom_91)).sublists.all
  (rootCheck dom_91 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_91 roots_91 goal_91 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 4 := S_91.noCircuit

def dom_99 : Nat := 0x5050505050505050
def goal_99 : Nat := 0x1010505010100000
def roots_99 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_99
def pairsG : List (Nat × Nat) := [(4, 20), (12, 28), (4, 36), (14, 46), (12, 44), (6, 38), (54, 52), (30, 28), (62, 46), (22, 20), (62, 60), (54, 38), (4, 38), (12, 60), (4, 28), (12, 46), (6, 46), (4, 44), (4, 52), (12, 20), (22, 52), (12, 36), (14, 44), (14, 28), (22, 28), (30, 46), (54, 46), (6, 36), (14, 38), (6, 20), (54, 60), (22, 38), (30, 60), (62, 52), (62, 44), (54, 36), (62, 28), (30, 20), (62, 38), (54, 20), (4, 60), (4, 46), (12, 38), (6, 52), (6, 44), (6, 28), (22, 46), (12, 52), (14, 60), (22, 60), (30, 52), (54, 44), (30, 44), (22, 36), (14, 36), (54, 28), (14, 20), (30, 38), (62, 36), (62, 20), (6, 60), (14, 52), (22, 44), (30, 36)]
def r1sG : List Nat := [0x4, 0xc, 0x4, 0xe, 0xc, 0x6, 0x36, 0x1e, 0x3e, 0x16, 0x3e, 0x36, 0x4, 0xc, 0x4, 0xc, 0x6, 0x4, 0x4, 0xc, 0x16, 0xc, 0xe, 0xe, 0x16, 0x1e, 0x36, 0x6, 0xe, 0x6, 0x36, 0x16, 0x1e, 0x3e, 0x3e, 0x36, 0x3e, 0x1e, 0x3e, 0x36, 0x4, 0x4, 0xc, 0x6, 0x6, 0x6, 0x16, 0xc, 0xe, 0x16, 0x1e, 0x36, 0x1e, 0x16, 0xe, 0x36, 0xe, 0x1e, 0x3e, 0x3e, 0x6, 0xe, 0x16, 0x1e]
def r2sG : List Nat := [0x14, 0x1c, 0x24, 0x2e, 0x2c, 0x26, 0x34, 0x1c, 0x2e, 0x14, 0x3c, 0x26, 0x26, 0x3c, 0x1c, 0x2e, 0x2e, 0x2c, 0x34, 0x14, 0x34, 0x24, 0x2c, 0x1c, 0x1c, 0x2e, 0x2e, 0x24, 0x26, 0x14, 0x3c, 0x26, 0x3c, 0x34, 0x2c, 0x24, 0x1c, 0x14, 0x26, 0x14, 0x3c, 0x2e, 0x26, 0x34, 0x2c, 0x1c, 0x2e, 0x34, 0x3c, 0x3c, 0x34, 0x2c, 0x2c, 0x24, 0x24, 0x1c, 0x14, 0x26, 0x24, 0x14, 0x3c, 0x34, 0x2c, 0x24]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x161616141414, 0x1e1e1e141414, 0x363636141414]
def goalM : Nat := goal_99 &&& dom_99
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfef7eaa1
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141414140000000028280000282800001010101010101010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc8800de44000d40cebe40ffc7100fc000008700002ef017
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf67fdf4fde77bd7c3987a9b3619c66c3fdffb9bf69fe66d7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
  | 3, 0 => 0xe6192e60
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_80 roots_80 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_99 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_80 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_99 goalM u ys) : RunD dom_99 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_99 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_99.map (· &&& dom_99)).sublists.all
  (rootCheck dom_99 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_99 roots_99 goal_99 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_99

theorem low_99 : Lower dom_99 roots_99 goal_99 4 := S_99.noCircuit

def dom_104 : Nat := 0x55005500550055
def goal_104 : Nat := 0x15005500110000
def roots_104 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_104 : Lower dom_104 roots_104 goal_104 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000500050, 50, 54)] (by decide +kernel) (by decide +kernel) low_80

def dom_110 : Nat := 0x55000000550000
def goal_110 : Nat := 0x15000000110000
def roots_110 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_110
def pairsG : List (Nat × Nat) := [(18, 50), (54, 52), (54, 50), (18, 16), (22, 20), (22, 52), (18, 20), (22, 50), (18, 48), (22, 16), (54, 48), (54, 20), (18, 52), (22, 48), (54, 16)]
def r1sG : List Nat := [0x12, 0x36, 0x36, 0x12, 0x16, 0x16, 0x12, 0x16, 0x12, 0x16, 0x36, 0x36, 0x12, 0x16, 0x36]
def r2sG : List Nat := [0x32, 0x34, 0x32, 0x10, 0x14, 0x34, 0x14, 0x32, 0x30, 0x10, 0x30, 0x14, 0x34, 0x30, 0x10]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x121212101010, 0x161616101010, 0x363636101010]
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x121e47d6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x154000000000002800000028000044000000440000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1301b75b7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd69cc390085
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_110.map (· &&& dom_110)).sublists.all
  (rootCheck dom_110 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_110 roots_110 goal_110 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 4 := S_110.noCircuit

def dom_115 : Nat := 0x55005500550055
def goal_115 : Nat := 0x15005500110000
def roots_115 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_115
def pairsG : List (Nat × Nat) := [(4, 20), (18, 50), (0, 32), (4, 36), (0, 16), (2, 34), (6, 38), (54, 52), (54, 50), (18, 16), (22, 20), (54, 38), (0, 36), (4, 38), (2, 50), (2, 38), (0, 20), (0, 34), (0, 48), (4, 52), (2, 32), (6, 34), (22, 52), (18, 20), (4, 32), (22, 50), (18, 48), (2, 16), (18, 34), (6, 36), (6, 20), (22, 38), (4, 16), (54, 34), (22, 16), (54, 48), (54, 36), (54, 20), (0, 50), (0, 38), (0, 52), (6, 52), (2, 36), (2, 20), (18, 38), (2, 48), (6, 50), (18, 52), (4, 48), (4, 34), (18, 32), (22, 48), (6, 16), (22, 34), (6, 32), (22, 36), (54, 16), (54, 32), (4, 50), (2, 52), (6, 48), (18, 36), (22, 32)]
def r1sG : List Nat := [0x4, 0x12, 0x0, 0x4, 0x0, 0x2, 0x6, 0x36, 0x36, 0x12, 0x16, 0x36, 0x0, 0x4, 0x2, 0x2, 0x0, 0x0, 0x0, 0x4, 0x2, 0x6, 0x16, 0x12, 0x4, 0x16, 0x12, 0x2, 0x12, 0x6, 0x6, 0x16, 0x4, 0x36, 0x16, 0x36, 0x36, 0x36, 0x0, 0x0, 0x0, 0x6, 0x2, 0x2, 0x12, 0x2, 0x6, 0x12, 0x4, 0x4, 0x12, 0x16, 0x6, 0x16, 0x6, 0x16, 0x36, 0x36, 0x4, 0x2, 0x6, 0x12, 0x16]
def r2sG : List Nat := [0x14, 0x32, 0x20, 0x24, 0x10, 0x22, 0x26, 0x34, 0x32, 0x10, 0x14, 0x26, 0x24, 0x26, 0x32, 0x26, 0x14, 0x22, 0x30, 0x34, 0x20, 0x22, 0x34, 0x14, 0x20, 0x32, 0x30, 0x10, 0x22, 0x24, 0x14, 0x26, 0x10, 0x22, 0x10, 0x30, 0x24, 0x14, 0x32, 0x26, 0x34, 0x34, 0x24, 0x14, 0x26, 0x30, 0x32, 0x34, 0x30, 0x22, 0x20, 0x30, 0x10, 0x22, 0x20, 0x24, 0x10, 0x20, 0x32, 0x34, 0x30, 0x24, 0x20]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x121212101010, 0x161616101010, 0x363636101010]
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe14c4d9b
  | 4, 0 => 0xde134d337bb0698658da7b67359d7af40ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x9613
  | 4, 0 => 0x9832498434987149851485304
  | 5, 0 => 0x98534
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2a802a8000000055000000550000a200a200a200a3440000014400028002800280028500050000000008800880088008900010001000100880088008800880000000550055
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x180001d000004c063ac903e96c00f82aff687ffc6de7bbb0ea000fa09003602bfda11ff1b416e48300003a00000980f7f9fc7dfde19fc54fe108fb8980370020180e08087980efcffffc5fffff67f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3f77fbed5bbf7cf71d19eb6d4ecd4793f7bb7f7bdbbb7dba6466acb533341a454404fd87064de64a8809790a048b8c80844a1852445d2c4000042020002a103deed79eb6ee8b4e8110082548810611
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def CN : Nat → Nat
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf5222b96ee504f08d19745bb86e9c2f82e635143
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa6
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_80 roots_80 4 s ws hint
  | 1 => checkCutEntry dom_104 roots_104 5 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_104 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

def dom_141 : Nat := 0x5555555555555555
def goal_141 : Nat := 0x1515555511110000
def roots_141 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_141
def pairsG : List (Nat × Nat) := [(4, 20), (18, 50), (8, 40), (0, 32), (12, 28), (10, 42), (4, 36), (14, 46), (0, 16), (8, 24), (2, 34), (12, 44), (6, 38), (26, 58), (54, 52), (62, 58), (26, 24), (30, 28), (54, 50), (62, 46), (18, 16), (22, 20), (62, 60), (54, 38), (0, 36), (10, 46), (4, 38), (2, 50), (12, 60), (8, 44), (4, 28), (2, 38), (12, 46), (0, 24), (2, 42), (0, 20), (8, 56), (6, 46), (0, 34), (8, 42), (0, 48), (4, 44), (8, 28), (18, 58), (10, 58), (0, 40), (4, 52), (12, 20), (26, 50), (26, 28), (2, 32), (6, 34), (12, 24), (22, 52), (30, 58), (18, 20), (4, 32), (26, 56), (54, 58), (8, 16), (10, 24), (12, 36), (18, 24), (26, 42), (14, 44), (22, 50), (14, 28), (22, 28), (12, 40), (30, 46), (18, 48), (10, 34), (2, 16), (54, 46), (18, 34), (6, 36), (14, 38), (6, 20), (54, 60), (8, 32), (22, 38), (10, 40), (14, 42), (4, 16), (30, 60), (62, 52), (54, 34), (22, 16), (54, 48), (62, 44), (54, 36), (62, 50), (26, 16), (62, 28), (30, 20), (62, 42), (62, 38), (30, 24), (62, 56), (54, 20), (2, 46), (8, 58), (4, 60), (0, 50), (0, 28), (4, 46), (0, 42), (0, 38), (0, 56), (0, 52), (8, 60), (8, 46), (0, 44), (2, 58), (12, 38), (10, 28), (12, 56), (18, 28), (10, 50), (26, 46), (4, 24), (6, 52), (12, 42), (2, 36), (10, 38), (22, 58), (8, 48), (2, 20)]
def r1sG : List Nat := [0x4, 0x12, 0x8, 0x0, 0xc, 0xa, 0x4, 0xe, 0x0, 0x8, 0x2, 0xc, 0x6, 0x1a, 0x36, 0x3e, 0x1a, 0x1e, 0x36, 0x3e, 0x12, 0x16, 0x3e, 0x36, 0x0, 0xa, 0x4, 0x2, 0xc, 0x8, 0x4, 0x2, 0xc, 0x0, 0x2, 0x0, 0x8, 0x6, 0x0, 0x8, 0x0, 0x4, 0x8, 0x12, 0xa, 0x0, 0x4, 0xc, 0x1a, 0x1a, 0x2, 0x6, 0xc, 0x16, 0x1e, 0x12, 0x4, 0x1a, 0x36, 0x8, 0xa, 0xc, 0x12, 0x1a, 0xe, 0x16, 0xe, 0x16, 0xc, 0x1e, 0x12, 0xa, 0x2, 0x36, 0x12, 0x6, 0xe, 0x6, 0x36, 0x8, 0x16, 0xa, 0xe, 0x4, 0x1e, 0x3e, 0x36, 0x16, 0x36, 0x3e, 0x36, 0x3e, 0x1a, 0x3e, 0x1e, 0x3e, 0x3e, 0x1e, 0x3e, 0x36, 0x2, 0x8, 0x4, 0x0, 0x0, 0x4, 0x0, 0x0, 0x0, 0x0, 0x8, 0x8, 0x0, 0x2, 0xc, 0xa, 0xc, 0x12, 0xa, 0x1a, 0x4, 0x6, 0xc, 0x2, 0xa, 0x16, 0x8, 0x2]
def r2sG : List Nat := [0x14, 0x32, 0x28, 0x20, 0x1c, 0x2a, 0x24, 0x2e, 0x10, 0x18, 0x22, 0x2c, 0x26, 0x3a, 0x34, 0x3a, 0x18, 0x1c, 0x32, 0x2e, 0x10, 0x14, 0x3c, 0x26, 0x24, 0x2e, 0x26, 0x32, 0x3c, 0x2c, 0x1c, 0x26, 0x2e, 0x18, 0x2a, 0x14, 0x38, 0x2e, 0x22, 0x2a, 0x30, 0x2c, 0x1c, 0x3a, 0x3a, 0x28, 0x34, 0x14, 0x32, 0x1c, 0x20, 0x22, 0x18, 0x34, 0x3a, 0x14, 0x20, 0x38, 0x3a, 0x10, 0x18, 0x24, 0x18, 0x2a, 0x2c, 0x32, 0x1c, 0x1c, 0x28, 0x2e, 0x30, 0x22, 0x10, 0x2e, 0x22, 0x24, 0x26, 0x14, 0x3c, 0x20, 0x26, 0x28, 0x2a, 0x10, 0x3c, 0x34, 0x22, 0x10, 0x30, 0x2c, 0x24, 0x32, 0x10, 0x1c, 0x14, 0x2a, 0x26, 0x18, 0x38, 0x14, 0x2e, 0x3a, 0x3c, 0x32, 0x1c, 0x2e, 0x2a, 0x26, 0x38, 0x34, 0x3c, 0x2e, 0x2c, 0x3a, 0x26, 0x1c, 0x38, 0x1c, 0x32, 0x2e, 0x18, 0x34, 0x2a, 0x24, 0x26, 0x3a, 0x30, 0x14]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x121212101010, 0x161616101010, 0x1a1a1a101010]
def goalM : Nat := goal_141 &&& dom_141
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xec48bcfe
  | 4, 0 => 0xf285986a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1083
  | 4, 0 => 0x8d04
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5555555500000000aaaa0000aaaa000145454545454545468a8800028a880001111111111111111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xdaf6042000400000000ccc00020a0000ffff1466ac6e3080000ffe0026715ffefeffdfa3f2d78e7fb75eedbdd2000000feff1422a0460000000eec0004515ffe0000880102910e7db75000b5d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7ed7fef58f77def3a76d7bf5bfccfceee37a71ee79b8614e5ef3dd1a5877e313dbbdfb5f77bbfb7d7bb6e73bf7fb5bddc338714e71b8614c5ab2c51a50734311cb39714e77bae95d7bb6e71a71734b5d
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 5 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 0 = true)
def wireS (i : Nat) := if i < 5 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 5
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
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc56bddce
  | 5, 0 => 0xc56bddce0c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_141 goalM u ys) : RunD dom_141 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_141 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_141.map (· &&& dom_141)).sublists.all
  (rootCheck dom_141 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_141 roots_141 goal_141 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_141

theorem low_141 : Lower dom_141 roots_141 goal_141 6 := S_141.noCircuit

def dom_198 : Nat := 0xa000a000a000a
def goal_198 : Nat := 0xa000800020000
def roots_198 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_198
def pairsG : List (Nat × Nat) := [(19, 51), (33, 49), (33, 35), (3, 35), (1, 17), (19, 17), (3, 51), (33, 51), (1, 35), (1, 49), (33, 17), (19, 35), (3, 17), (19, 49), (1, 51), (3, 49)]
def r1sG : List Nat := [0x13, 0x21, 0x21, 0x3, 0x1, 0x13, 0x3, 0x21, 0x1, 0x1, 0x21, 0x13, 0x3, 0x13, 0x1, 0x3]
def r2sG : List Nat := [0x33, 0x31, 0x23, 0x23, 0x11, 0x11, 0x33, 0x33, 0x23, 0x31, 0x11, 0x23, 0x11, 0x31, 0x33, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313111111]
def goalM : Nat := goal_198 &&& dom_198
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8f7fd5fb4f34c37f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00000000a0000000a000080008000800082000200020002
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4862821b8694796
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xebcff6f349cdb632
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_198 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_198 goalM u ys) : RunD dom_198 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_198 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_198.map (· &&& dom_198)).sublists.all
  (rootCheck dom_198 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_198 roots_198 goal_198 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_198

theorem low_198 : Lower dom_198 roots_198 goal_198 4 := S_198.noCircuit

def dom_209 : Nat := 0xa000a000a000a00
def goal_209 : Nat := 0xa00080002000000
def roots_209 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_209
def pairsG : List (Nat × Nat) := [(41, 57), (41, 43), (27, 59), (9, 25), (11, 43), (27, 25), (11, 59), (9, 43), (9, 57), (41, 59), (41, 25), (11, 25), (27, 43), (27, 57), (9, 59), (11, 57)]
def r1sG : List Nat := [0x29, 0x29, 0x1b, 0x9, 0xb, 0x1b, 0xb, 0x9, 0x9, 0x29, 0x29, 0xb, 0x1b, 0x1b, 0x9, 0xb]
def r2sG : List Nat := [0x39, 0x2b, 0x3b, 0x19, 0x2b, 0x19, 0x3b, 0x2b, 0x39, 0x3b, 0x19, 0x19, 0x2b, 0x39, 0x3b, 0x39]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1b1b1b191919]
def goalM : Nat := goal_209 &&& dom_209
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x70a31e432494040d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a0000000000a0000000a000000800080008000800200020002000200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6033024b874478b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3d7ef6d52d6ad29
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_209 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_209 goalM u ys) : RunD dom_209 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_209 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_209.map (· &&& dom_209)).sublists.all
  (rootCheck dom_209 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_209 roots_209 goal_209 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_209

theorem low_209 : Lower dom_209 roots_209 goal_209 4 := S_209.noCircuit

def dom_275 : Nat := 0xaa00aa00000000
def goal_275 : Nat := 0x2a000800000000
def roots_275 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_275
def pairsG : List (Nat × Nat) := [(33, 49), (33, 35), (37, 53), (55, 53), (39, 35), (55, 51), (33, 53), (33, 51), (39, 53), (37, 49), (37, 35), (39, 51), (55, 49), (55, 35), (37, 51), (39, 49)]
def r1sG : List Nat := [0x21, 0x21, 0x25, 0x37, 0x27, 0x37, 0x21, 0x21, 0x27, 0x25, 0x25, 0x27, 0x37, 0x37, 0x25, 0x27]
def r2sG : List Nat := [0x31, 0x23, 0x35, 0x35, 0x23, 0x33, 0x35, 0x33, 0x35, 0x31, 0x23, 0x33, 0x31, 0x23, 0x33, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727232323, 0x373737232323, 0x373737313131]
def goalM : Nat := goal_275 &&& dom_275
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaf4e95585086df18
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000000a000a0000000008800880000000022002200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3028ff3cb93846c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbed014c6cb2934d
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_275 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_275 goalM u ys) : RunD dom_275 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_275 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_275.map (· &&& dom_275)).sublists.all
  (rootCheck dom_275 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_275 roots_275 goal_275 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_275

theorem low_275 : Lower dom_275 roots_275 goal_275 4 := S_275.noCircuit

def dom_288 : Nat := 0xaa0000000000
def goal_288 : Nat := 0x280000000000
def roots_288 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_288
def pairsG : List (Nat × Nat) := [(41, 43), (41, 45), (47, 43), (47, 45)]
def r1sG : List Nat := [0x29, 0x29, 0x2f, 0x2f]
def r2sG : List Nat := [0x2b, 0x2d, 0x2b, 0x2d]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2f2f2f2b2b2b, 0x2f2f2f2d2d2d]
def goalM : Nat := goal_288 &&& dom_288
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xbe47cc68a262936462a3c61d
  | 3, 0 => 0xa26293647c43912262a3c61d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0xe2e0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000000000008800000000002200000000000a0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_288 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_288 == dom_288) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_288 goalM u ys) : RunD dom_288 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_288 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_288.map (· &&& dom_288)).sublists.all
  (rootCheck dom_288 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_288 roots_288 goal_288 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_288

theorem low_288 : Lower dom_288 roots_288 goal_288 4 := S_288.noCircuit

def dom_289 : Nat := 0xaa000000aa00
def goal_289 : Nat := 0x280000002000
def roots_289 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_289 : Lower dom_289 roots_289 goal_289 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa0000000000, 11, 43)] (by decide +kernel) (by decide +kernel) low_288

def dom_290 : Nat := 0xaa00aa00aa00aa00
def goal_290 : Nat := 0x2a00280022002000
def roots_290 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_290 : Lower dom_290 roots_290 goal_290 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000, 9, 25)] (by decide +kernel) (by decide +kernel) low_289

def dom_296 : Nat := 0xaa000000aa000000
def goal_296 : Nat := 0x2a00000022000000
def roots_296 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_296
def pairsG : List (Nat × Nat) := [(27, 59), (63, 61), (63, 59), (31, 29), (27, 25), (27, 29), (31, 61), (31, 59), (27, 57), (63, 57), (31, 25), (63, 29), (27, 61), (31, 57), (63, 25)]
def r1sG : List Nat := [0x1b, 0x3f, 0x3f, 0x1f, 0x1b, 0x1b, 0x1f, 0x1f, 0x1b, 0x3f, 0x1f, 0x3f, 0x1b, 0x1f, 0x3f]
def r2sG : List Nat := [0x3b, 0x3d, 0x3b, 0x1d, 0x19, 0x1d, 0x3d, 0x3b, 0x39, 0x39, 0x19, 0x1d, 0x3d, 0x39, 0x19]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x1b1b1b191919, 0x1f1f1f191919, 0x3f3f3f191919]
def goalM : Nat := goal_296 &&& dom_296
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc1c64254
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000000000000a0000000a00000008800000088000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1281b7677fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcf1cc350085
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_296 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_296 goalM u ys) : RunD dom_296 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_296 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_296.map (· &&& dom_296)).sublists.all
  (rootCheck dom_296 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_296 roots_296 goal_296 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_296

theorem low_296 : Lower dom_296 roots_296 goal_296 4 := S_296.noCircuit

def dom_302 : Nat := 0xaa00aa0000000000
def goal_302 : Nat := 0x2a00280000000000
def roots_302 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_302 : Lower dom_302 roots_302 goal_302 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_288

def dom_303 : Nat := 0xaa00aa00aa00aa00
def goal_303 : Nat := 0x2a00280022002000
def roots_303 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_303
def pairsG : List (Nat × Nat) := [(41, 57), (41, 43), (27, 59), (9, 25), (11, 43), (9, 13), (41, 45), (47, 43), (15, 13), (63, 61), (63, 59), (31, 29), (47, 45), (27, 25), (9, 45), (9, 29), (41, 61), (11, 59), (9, 43), (9, 57), (41, 59), (41, 13), (47, 61), (27, 29), (15, 43), (31, 61), (41, 25), (47, 59), (15, 29), (11, 13), (11, 25), (15, 45), (27, 43), (31, 59), (27, 57), (63, 57), (31, 13), (63, 43), (31, 25), (47, 13), (63, 45), (63, 29), (9, 59), (9, 61), (11, 29), (15, 61), (11, 45), (41, 29), (27, 61), (11, 57), (15, 59), (47, 57), (15, 25), (31, 43), (31, 57), (27, 13), (31, 45), (47, 29), (63, 25), (63, 13), (11, 61), (27, 45), (15, 57), (47, 25)]
def r1sG : List Nat := [0x29, 0x29, 0x1b, 0x9, 0xb, 0x9, 0x29, 0x2f, 0xf, 0x3f, 0x3f, 0x1f, 0x2f, 0x1b, 0x9, 0x9, 0x29, 0xb, 0x9, 0x9, 0x29, 0x29, 0x2f, 0x1b, 0xf, 0x1f, 0x29, 0x2f, 0xf, 0xb, 0xb, 0xf, 0x1b, 0x1f, 0x1b, 0x3f, 0x1f, 0x3f, 0x1f, 0x2f, 0x3f, 0x3f, 0x9, 0x9, 0xb, 0xf, 0xb, 0x29, 0x1b, 0xb, 0xf, 0x2f, 0xf, 0x1f, 0x1f, 0x1b, 0x1f, 0x2f, 0x3f, 0x3f, 0xb, 0x1b, 0xf, 0x2f]
def r2sG : List Nat := [0x39, 0x2b, 0x3b, 0x19, 0x2b, 0xd, 0x2d, 0x2b, 0xd, 0x3d, 0x3b, 0x1d, 0x2d, 0x19, 0x2d, 0x1d, 0x3d, 0x3b, 0x2b, 0x39, 0x3b, 0xd, 0x3d, 0x1d, 0x2b, 0x3d, 0x19, 0x3b, 0x1d, 0xd, 0x19, 0x2d, 0x2b, 0x3b, 0x39, 0x39, 0xd, 0x2b, 0x19, 0xd, 0x2d, 0x1d, 0x3b, 0x3d, 0x1d, 0x3d, 0x2d, 0x1d, 0x3d, 0x39, 0x3b, 0x39, 0x19, 0x2b, 0x39, 0xd, 0x2d, 0x1d, 0x19, 0xd, 0x3d, 0x2d, 0x39, 0x19]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xf0f0f0d0d0d, 0x1f1f1f0d0d0d, 0x2f2f2f0d0d0d]
def goalM : Nat := goal_303 &&& dom_303
def NN : Nat → Nat
  | 4 => 12
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd1152f06bebc2367b8df1c5278f8e61057ef0edc4f7eed814ec5b84f4d17c8384c5e93064888e1864621bc3d43ee71ab
  | 5, 0 => 0xdf564c0e70daa19064c172cf64083d9d5dcb66d45b981c425930f6f95757ccf8
  | 6, 0 => 0x70daa190
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xb6434a7644a6424a8644ec404a4304c6434ea104ec614d6434ed614a6314
  | 5, 0 => 0xea6415ea65450ea4040ec6440ed6440a64340ea614ea9645
  | 6, 0 => 0xea644
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa0000000000aa00a000aa00a000aa008800aa008800aa008800aa000000aa000000aa000000a800a800a800a800a800a800a000a000a800a80000000000a000a000a000a000a0000000a00000008800880088008800880088000000000022002200aa00aa0022002200220022000a000a000a000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8e0883a80c7116c3effd23ff9bc03f84ffff73fffbc23f94afe903ff0ac03e842de1037f02802e04ffff73fffbc23f94cf7c23fa9b401f808e0803a808401680cf7c23fa9b401f800d60037a02000e00ffff73fffbc23f948e0803a80840168071f7fc57f7bfe97f00008c00043dc06b3083dc0564bfe07f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x716f6d2f8b5f56d7ffdfffdefefbff6dd67fbe6f5fdfae9fd67fbe6f5fdfae9fd65fbe4e5edbae0d3ba5ffb3bbf7dff63ba5ffb3bbf7dff631256d238b5756d63b81fb90b2e1db601201ba0012c18a0000240423091604960024042309160496ffdbfbdcf6e9fb69ffdbfbdcf6e9fb69c47e046f4d1e249f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x92208244104080861040c202084101080800040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
def CN : Nat → Nat
  | 4 => 25
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff44f375f03e834ed6f27bd1d15364ecc82a0e5fc5c2e916ac412afe8c89de5c83be567374e033c570daa19064c172cf57e592ae51b238134c3650983d4e4e3f2f43364c29065f83246befa81f9fc0da1712037d0ad56f4b0a1c3a1907f6164303df6350
  | 5, 0 => 0xf2b1c097f25ca246dd6c93adcb1eb348b11ee32eab9c3145a5a43dc99e5428189817514f8675351270daa19050d53e57443089043c159a3f17b87e2816ee9e0c003330b4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6b17950436273033ab6108a5b
  | 5, 0 => 0x41141401142144140
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_209 roots_209 4 s ws hint
  | 1 => checkCutEntry dom_289 roots_289 5 s ws hint
  | 2 => checkCutEntry dom_290 roots_290 6 s ws hint
  | 3 => checkCutEntry dom_296 roots_296 4 s ws hint
  | 4 => checkCutEntry dom_302 roots_302 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_303 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_209 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_289 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_290 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_296 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_302 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_303 goalM u ys) : RunD dom_303 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_303 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
def RootG (s : Nat) := ((roots_303.map (· &&& dom_303)).sublists.all
  (rootCheck dom_303 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_303 roots_303 goal_303 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_303

theorem low_303 : Lower dom_303 roots_303 goal_303 7 := S_303.noCircuit

def dom_304 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_304 : Nat := 0x2a2a280822222000
def roots_304 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_304 : Lower dom_304 roots_304 goal_304 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 5, 13)] (by decide +kernel) (by decide +kernel) low_303

def dom_380 : Nat := 0x303000003030
def goal_380 : Nat := 0x301000002000
def roots_380 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_380
def pairsG : List (Nat × Nat) := [(4, 36), (5, 13), (37, 45), (12, 13), (12, 44), (37, 36), (12, 45), (4, 13), (5, 45), (4, 44), (12, 36), (37, 13), (5, 36), (37, 44), (4, 45), (5, 44)]
def r1sG : List Nat := [0x4, 0x5, 0x25, 0xc, 0xc, 0x25, 0xc, 0x4, 0x5, 0x4, 0xc, 0x25, 0x5, 0x25, 0x4, 0x5]
def r2sG : List Nat := [0x24, 0xd, 0x2d, 0xd, 0x2c, 0x24, 0x2d, 0xd, 0x2d, 0x2c, 0x24, 0xd, 0x24, 0x2c, 0x2d, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x252525242424]
def goalM : Nat := goal_380 &&& dom_380
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa9fac21f538cee82
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000030000000300080800000808101000001010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x28240458b92646d9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf775ebde49ceb631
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_380 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_380 goalM u ys) : RunD dom_380 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_380 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_380.map (· &&& dom_380)).sublists.all
  (rootCheck dom_380 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_380 roots_380 goal_380 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_380

theorem low_380 : Lower dom_380 roots_380 goal_380 4 := S_380.noCircuit

def dom_381 : Nat := 0x3030303030303030
def goal_381 : Nat := 0x3030301030302000
def roots_381 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_381 : Lower dom_381 roots_381 goal_381 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 4, 20)] (by decide +kernel) (by decide +kernel) low_380

def dom_387 : Nat := 0x3333333333333333
def goal_387 : Nat := 0x3333311133332000
def roots_387 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_387 : Lower dom_387 roots_387 goal_387 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 9, 13)] (by decide +kernel) (by decide +kernel) low_381

def dom_404 : Nat := 0x330000003300
def goal_404 : Nat := 0x310000002000
def roots_404 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_404
def pairsG : List (Nat × Nat) := [(8, 40), (12, 13), (12, 44), (9, 13), (41, 45), (41, 40), (9, 45), (8, 13), (8, 44), (12, 45), (41, 13), (41, 44), (12, 40), (9, 40), (8, 45), (9, 44)]
def r1sG : List Nat := [0x8, 0xc, 0xc, 0x9, 0x29, 0x29, 0x9, 0x8, 0x8, 0xc, 0x29, 0x29, 0xc, 0x9, 0x8, 0x9]
def r2sG : List Nat := [0x28, 0xd, 0x2c, 0xd, 0x2d, 0x28, 0x2d, 0xd, 0x2c, 0x2d, 0xd, 0x2c, 0x28, 0x28, 0x2d, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x292929282828]
def goalM : Nat := goal_404 &&& dom_404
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
  | 0 => 0xc301206ac785387
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfb75cfde46dab925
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_404 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_404 goalM u ys) : RunD dom_404 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_404 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_404.map (· &&& dom_404)).sublists.all
  (rootCheck dom_404 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_404 roots_404 goal_404 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_404

theorem low_404 : Lower dom_404 roots_404 goal_404 4 := S_404.noCircuit

def dom_484 : Nat := 0xf000f000f000f
def goal_484 : Nat := 0xf000d00030000
def roots_484 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_484 : Lower dom_484 roots_484 goal_484 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 32, 33)] (by decide +kernel) (by decide +kernel) low_198

def dom_498 : Nat := 0xf000f000f000f
def goal_498 : Nat := 0xf000d00030000
def roots_498 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_498
def pairsG : List (Nat × Nat) := [(18, 50), (19, 51), (33, 49), (0, 32), (33, 35), (0, 16), (3, 35), (2, 34), (1, 17), (19, 17), (18, 16), (33, 32), (3, 51), (2, 50), (18, 51), (0, 34), (33, 51), (0, 48), (0, 17), (1, 35), (2, 35), (1, 49), (2, 32), (33, 17), (1, 32), (33, 48), (33, 34), (19, 50), (19, 35), (1, 16), (3, 17), (18, 48), (19, 49), (2, 16), (18, 34), (3, 34), (18, 17), (19, 16), (0, 50), (1, 51), (2, 51), (0, 35), (0, 49), (3, 50), (1, 34), (2, 48), (1, 48), (3, 49), (18, 49), (33, 50), (18, 35), (2, 17), (18, 32), (33, 16), (3, 32), (3, 16), (19, 34), (19, 48), (0, 51), (1, 50), (2, 49), (3, 48), (19, 32)]
def r1sG : List Nat := [0x12, 0x13, 0x21, 0x0, 0x21, 0x0, 0x3, 0x2, 0x1, 0x13, 0x12, 0x21, 0x3, 0x2, 0x12, 0x0, 0x21, 0x0, 0x0, 0x1, 0x2, 0x1, 0x2, 0x21, 0x1, 0x21, 0x21, 0x13, 0x13, 0x1, 0x3, 0x12, 0x13, 0x2, 0x12, 0x3, 0x12, 0x13, 0x0, 0x1, 0x2, 0x0, 0x0, 0x3, 0x1, 0x2, 0x1, 0x3, 0x12, 0x21, 0x12, 0x2, 0x12, 0x21, 0x3, 0x3, 0x13, 0x13, 0x0, 0x1, 0x2, 0x3, 0x13]
def r2sG : List Nat := [0x32, 0x33, 0x31, 0x20, 0x23, 0x10, 0x23, 0x22, 0x11, 0x11, 0x10, 0x20, 0x33, 0x32, 0x33, 0x22, 0x33, 0x30, 0x11, 0x23, 0x23, 0x31, 0x20, 0x11, 0x20, 0x30, 0x22, 0x32, 0x23, 0x10, 0x11, 0x30, 0x31, 0x10, 0x22, 0x22, 0x11, 0x10, 0x32, 0x33, 0x33, 0x23, 0x31, 0x32, 0x22, 0x30, 0x30, 0x31, 0x31, 0x32, 0x23, 0x11, 0x20, 0x10, 0x20, 0x10, 0x22, 0x30, 0x33, 0x32, 0x31, 0x30, 0x20]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x121212101010, 0x131313101010, 0x131313111111]
def goalM : Nat := goal_498 &&& dom_498
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcc3cd03a9e9958d19a4086d64213af5922ab64c7
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x6540486424865348541487544
  | 5, 0 => 0x86544
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000f00000000f000c000f000cf0000000f0000c000c000c000ca000a000a000aa000a0000000030003000300030000f0000000f00000000f000f
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x22000006810814e7bb527fb0a0ed870c5400d66001180f9eed49fec283b61ebe2d8a97fa91b56004400000d02102830895b009ebe24f1e757fe533ffdcfe7fddfffff97ef7eb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7f57ffcd9f7bf8df7f5ffffffd7fefeefaafb7cfaa9ddc9c6830de60e0cf869940d879150bd5356280b0f022072a0adcbe790cf8f983cb20aa09060aac446c00a8003260840720
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 9 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 0 = true)
def wireS (i : Nat) := if i < 9 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 9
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xafb7cc9b5da7211329c5ac2a23682363
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_198 roots_198 4 s ws hint
  | 1 => checkCutEntry dom_484 roots_484 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_498 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_198 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_484 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_498 goalM u ys) : RunD dom_498 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_498 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) := ((roots_498.map (· &&& dom_498)).sublists.all
  (rootCheck dom_498 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_498 roots_498 goal_498 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_498

theorem low_498 : Lower dom_498 roots_498 goal_498 6 := S_498.noCircuit

def dom_529 : Nat := 0xf0f0f0f0f0f0f0f
def goal_529 : Nat := 0xf0f0d0d03030000
def roots_529 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_529
def pairsG : List (Nat × Nat) := [(18, 50), (8, 40), (19, 51), (33, 49), (0, 32), (33, 35), (41, 57), (41, 43), (27, 59), (10, 42), (9, 25), (0, 16), (3, 35), (8, 24), (2, 34), (11, 43), (26, 58), (1, 17), (41, 40), (26, 24), (19, 17), (18, 16), (27, 25), (33, 32), (26, 59), (3, 51), (2, 50), (33, 57), (0, 24), (2, 42), (8, 25), (33, 43), (19, 59), (18, 51), (11, 59), (8, 56), (9, 43), (1, 25), (0, 34), (8, 42), (33, 51), (10, 43), (9, 57), (0, 48), (18, 58), (0, 17), (3, 43), (1, 35), (41, 59), (10, 58), (0, 40), (2, 35), (1, 49), (26, 50), (11, 42), (33, 40), (2, 32), (27, 51), (41, 49), (33, 17), (41, 35), (1, 32), (9, 24), (33, 48), (26, 56), (41, 25), (8, 16), (33, 34), (10, 24), (19, 50), (18, 24), (26, 42), (19, 35), (1, 16), (41, 56), (3, 17), (11, 35), (18, 48), (10, 34), (19, 49), (41, 42), (2, 16), (27, 58), (26, 25), (18, 34), (11, 25), (3, 34), (27, 43), (8, 32), (19, 25), (9, 17), (10, 40), (18, 17), (27, 57), (9, 40), (27, 24), (27, 17), (26, 16), (41, 32), (19, 16), (18, 59), (8, 58), (10, 59), (0, 50), (9, 59), (1, 51), (8, 57), (0, 42), (2, 51), (8, 43), (0, 56), (3, 59), (1, 43), (0, 25), (2, 43), (1, 57), (0, 35), (2, 58), (33, 59), (0, 49), (3, 42), (11, 51), (10, 50), (41, 58), (8, 17), (1, 24), (8, 48), (9, 42)]
def r1sG : List Nat := [0x12, 0x8, 0x13, 0x21, 0x0, 0x21, 0x29, 0x29, 0x1b, 0xa, 0x9, 0x0, 0x3, 0x8, 0x2, 0xb, 0x1a, 0x1, 0x29, 0x1a, 0x13, 0x12, 0x1b, 0x21, 0x1a, 0x3, 0x2, 0x21, 0x0, 0x2, 0x8, 0x21, 0x13, 0x12, 0xb, 0x8, 0x9, 0x1, 0x0, 0x8, 0x21, 0xa, 0x9, 0x0, 0x12, 0x0, 0x3, 0x1, 0x29, 0xa, 0x0, 0x2, 0x1, 0x1a, 0xb, 0x21, 0x2, 0x1b, 0x29, 0x21, 0x29, 0x1, 0x9, 0x21, 0x1a, 0x29, 0x8, 0x21, 0xa, 0x13, 0x12, 0x1a, 0x13, 0x1, 0x29, 0x3, 0xb, 0x12, 0xa, 0x13, 0x29, 0x2, 0x1b, 0x1a, 0x12, 0xb, 0x3, 0x1b, 0x8, 0x13, 0x9, 0xa, 0x12, 0x1b, 0x9, 0x1b, 0x1b, 0x1a, 0x29, 0x13, 0x12, 0x8, 0xa, 0x0, 0x9, 0x1, 0x8, 0x0, 0x2, 0x8, 0x0, 0x3, 0x1, 0x0, 0x2, 0x1, 0x0, 0x2, 0x21, 0x0, 0x3, 0xb, 0xa, 0x29, 0x8, 0x1, 0x8, 0x9]
def r2sG : List Nat := [0x32, 0x28, 0x33, 0x31, 0x20, 0x23, 0x39, 0x2b, 0x3b, 0x2a, 0x19, 0x10, 0x23, 0x18, 0x22, 0x2b, 0x3a, 0x11, 0x28, 0x18, 0x11, 0x10, 0x19, 0x20, 0x3b, 0x33, 0x32, 0x39, 0x18, 0x2a, 0x19, 0x2b, 0x3b, 0x33, 0x3b, 0x38, 0x2b, 0x19, 0x22, 0x2a, 0x33, 0x2b, 0x39, 0x30, 0x3a, 0x11, 0x2b, 0x23, 0x3b, 0x3a, 0x28, 0x23, 0x31, 0x32, 0x2a, 0x28, 0x20, 0x33, 0x31, 0x11, 0x23, 0x20, 0x18, 0x30, 0x38, 0x19, 0x10, 0x22, 0x18, 0x32, 0x18, 0x2a, 0x23, 0x10, 0x38, 0x11, 0x23, 0x30, 0x22, 0x31, 0x2a, 0x10, 0x3a, 0x19, 0x22, 0x19, 0x22, 0x2b, 0x20, 0x19, 0x11, 0x28, 0x11, 0x39, 0x28, 0x18, 0x11, 0x10, 0x20, 0x10, 0x3b, 0x3a, 0x3b, 0x32, 0x3b, 0x33, 0x39, 0x2a, 0x33, 0x2b, 0x38, 0x3b, 0x2b, 0x19, 0x2b, 0x39, 0x23, 0x3a, 0x3b, 0x31, 0x2a, 0x33, 0x32, 0x3a, 0x11, 0x18, 0x30, 0x2a]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x121212101010, 0x131313101010, 0x1a1a1a101010]
def goalM : Nat := goal_529 &&& dom_529
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def SW : Nat → Nat
  | _ => 0
def SB : Nat → Nat → Nat
  | _, _ => 0
def WB : Nat → Nat
  | _ => 0
def W1 : Nat → Nat
  | _ => 0
def W2 : Nat → Nat
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked : ∀ i, 0 ≤ i → i < 0 → wireOK i = true := by omega
def wireS (i : Nat) := if i < 0 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 0 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 0
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 1 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 1 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa094dd5b
  | 5, 0 => 0xa094dd5b0f0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_498 roots_498 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_529 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_498 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_529 goalM u ys) : RunD dom_529 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_529 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_529.map (· &&& dom_529)).sublists.all
  (rootCheck dom_529 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_529 roots_529 goal_529 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_529

theorem low_529 : Lower dom_529 roots_529 goal_529 6 := S_529.noCircuit

def dom_545 : Nat := 0xf000f000000000
def goal_545 : Nat := 0x30005000000000
def roots_545 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_545
def pairsG : List (Nat × Nat) := [(37, 53), (54, 52), (55, 53), (37, 36), (39, 38), (54, 38), (37, 38), (54, 53), (39, 53), (37, 52), (55, 52), (54, 36), (39, 36), (55, 38), (39, 52), (55, 36)]
def r1sG : List Nat := [0x25, 0x36, 0x37, 0x25, 0x27, 0x36, 0x25, 0x36, 0x27, 0x25, 0x37, 0x36, 0x27, 0x37, 0x27, 0x37]
def r2sG : List Nat := [0x35, 0x34, 0x35, 0x24, 0x26, 0x26, 0x26, 0x35, 0x35, 0x34, 0x34, 0x24, 0x24, 0x26, 0x34, 0x24]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x252525242424, 0x272727242424, 0x363636242424]
def goalM : Nat := goal_545 &&& dom_545
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcfa90513c87077bb78e2f47a4ef4e8ac339abde20e22901f
  | 4, 0 => 0xcfa90513
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3567993d19d60fea7aa3
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000a000000000f0000000000000c000c000000000c0000000000000a000a00000000050005000000000300030000000000000f000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffaca6fdb6aca6f75d08a202495359
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x47874787207000000185fe7adf8fb878
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_545 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_545 goalM u ys) : RunD dom_545 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_545 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_545.map (· &&& dom_545)).sublists.all
  (rootCheck dom_545 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_545 roots_545 goal_545 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_545

theorem low_545 : Lower dom_545 roots_545 goal_545 5 := S_545.noCircuit

def dom_546 : Nat := 0xf000f000f000f0
def goal_546 : Nat := 0x30005000300000
def roots_546 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_546 : Lower dom_546 roots_546 goal_546 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_545

def dom_547 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_547 : Nat := 0x3030705030302000
def roots_547 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_547 : Lower dom_547 roots_547 goal_547 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000, 5, 13)] (by decide +kernel) (by decide +kernel) low_546

def dom_549 : Nat := 0xf000f000f000f000
def goal_549 : Nat := 0x3000700030002000
def roots_549 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_549 : Lower dom_549 roots_549 goal_549 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000, 12, 13)] (by decide +kernel) (by decide +kernel) low_91

def dom_557 : Nat := 0xf0000000f000
def goal_557 : Nat := 0x700000002000
def roots_557 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_557
def pairsG : List (Nat × Nat) := [(14, 46), (12, 13), (12, 44), (15, 13), (47, 46), (47, 45), (12, 46), (12, 45), (14, 13), (14, 44), (15, 45), (15, 46), (47, 13), (47, 44), (14, 45), (15, 44)]
def r1sG : List Nat := [0xe, 0xc, 0xc, 0xf, 0x2f, 0x2f, 0xc, 0xc, 0xe, 0xe, 0xf, 0xf, 0x2f, 0x2f, 0xe, 0xf]
def r2sG : List Nat := [0x2e, 0xd, 0x2c, 0xd, 0x2e, 0x2d, 0x2e, 0x2d, 0xd, 0x2c, 0x2d, 0x2e, 0xd, 0x2c, 0x2d, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xf0f0f0d0d0d, 0x2f2f2f0d0d0d, 0x2f2f2f2c2c2c]
def goalM : Nat := goal_557 &&& dom_557
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x63d5f2454d5f752a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000c0000000c000a0000000a000500000005000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030ff39bc3843c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xeef5085155aaaa55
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_557 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_557 goalM u ys) : RunD dom_557 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_557 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_557.map (· &&& dom_557)).sublists.all
  (rootCheck dom_557 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_557 roots_557 goal_557 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_557

theorem low_557 : Lower dom_557 roots_557 goal_557 4 := S_557.noCircuit

def dom_567 : Nat := 0xf0f00000f0f0
def goal_567 : Nat := 0x705000002000
def roots_567 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_567 : Lower dom_567 roots_567 goal_567 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c0, 13, 15)] (by decide +kernel) (by decide +kernel) low_380

def dom_572 : Nat := 0xf0f000000000
def goal_572 : Nat := 0x705000000000
def roots_572 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_572
def pairsG : List (Nat × Nat) := [(37, 45), (37, 36), (47, 46), (47, 45), (39, 38), (37, 38), (39, 46), (37, 44), (39, 45), (47, 44), (39, 36), (47, 38), (37, 46), (39, 44), (47, 36)]
def r1sG : List Nat := [0x25, 0x25, 0x2f, 0x2f, 0x27, 0x25, 0x27, 0x25, 0x27, 0x2f, 0x27, 0x2f, 0x25, 0x27, 0x2f]
def r2sG : List Nat := [0x2d, 0x24, 0x2e, 0x2d, 0x26, 0x26, 0x2e, 0x2c, 0x2d, 0x2c, 0x24, 0x26, 0x2e, 0x2c, 0x24]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x252525242424, 0x272727242424, 0x2f2f2f242424]
def goalM : Nat := goal_572 &&& dom_572
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x501ff582
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000c0c000000000a0a000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x128337ae7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcf34c3a0109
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_572 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_572 goalM u ys) : RunD dom_572 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_572 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_572.map (· &&& dom_572)).sublists.all
  (rootCheck dom_572 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_572 roots_572 goal_572 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_572

theorem low_572 : Lower dom_572 roots_572 goal_572 4 := S_572.noCircuit

def dom_573 : Nat := 0xf0f00000f0f0
def goal_573 : Nat := 0x705000002000
def roots_573 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_573
def pairsG : List (Nat × Nat) := [(4, 36), (5, 13), (37, 45), (14, 46), (12, 13), (12, 44), (6, 38), (15, 13), (37, 36), (47, 46), (47, 45), (39, 38), (4, 38), (12, 46), (12, 45), (6, 46), (4, 13), (5, 45), (4, 44), (37, 38), (7, 13), (14, 13), (12, 36), (14, 44), (39, 46), (37, 13), (5, 36), (7, 38), (37, 44), (39, 45), (6, 36), (14, 38), (15, 45), (15, 46), (47, 13), (47, 44), (39, 36), (47, 38), (4, 46), (4, 45), (12, 38), (37, 46), (5, 44), (6, 13), (6, 44), (14, 45), (7, 45), (7, 46), (5, 38), (15, 44), (39, 13), (39, 44), (15, 38), (14, 36), (7, 36), (47, 36), (5, 46), (6, 45), (7, 44), (15, 36)]
def r1sG : List Nat := [0x4, 0x5, 0x25, 0xe, 0xc, 0xc, 0x6, 0xf, 0x25, 0x2f, 0x2f, 0x27, 0x4, 0xc, 0xc, 0x6, 0x4, 0x5, 0x4, 0x25, 0x7, 0xe, 0xc, 0xe, 0x27, 0x25, 0x5, 0x7, 0x25, 0x27, 0x6, 0xe, 0xf, 0xf, 0x2f, 0x2f, 0x27, 0x2f, 0x4, 0x4, 0xc, 0x25, 0x5, 0x6, 0x6, 0xe, 0x7, 0x7, 0x5, 0xf, 0x27, 0x27, 0xf, 0xe, 0x7, 0x2f, 0x5, 0x6, 0x7, 0xf]
def r2sG : List Nat := [0x24, 0xd, 0x2d, 0x2e, 0xd, 0x2c, 0x26, 0xd, 0x24, 0x2e, 0x2d, 0x26, 0x26, 0x2e, 0x2d, 0x2e, 0xd, 0x2d, 0x2c, 0x26, 0xd, 0xd, 0x24, 0x2c, 0x2e, 0xd, 0x24, 0x26, 0x2c, 0x2d, 0x24, 0x26, 0x2d, 0x2e, 0xd, 0x2c, 0x24, 0x26, 0x2e, 0x2d, 0x26, 0x2e, 0x2c, 0xd, 0x2c, 0x2d, 0x2d, 0x2e, 0x26, 0x2c, 0xd, 0x2c, 0x26, 0x24, 0x24, 0x24, 0x2e, 0x2d, 0x2c, 0x24]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xf0f0f0d0d0d, 0x2f2f2f0d0d0d, 0x252525242424]
def goalM : Nat := goal_573 &&& dom_573
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x828d470b2f188a33
  | 5, 0 => 0xbdb5564
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xad14b184
  | 5, 0 => 0xb1a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f000000000f0000000f000c0c00000c0c0a0a00000a0a0a0000000a000505000005050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8c023c33080f048b2212f80e066b8efef83fe9b08ec8ddfc63f3f1a0f86892002f0000068022039c0c0e5f079
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffbf7fbfdceff6d70efecf33b7e6be11183628908ba48204688522334496204688522334496dfb977addccbb69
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
  | 4 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb12fd45da1c11f4cde3e3a0759b890f5a362d6b410dda5f1d73df570bdb5564
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3036
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_380 roots_380 4 s ws hint
  | 1 => checkCutEntry dom_557 roots_557 4 s ws hint
  | 2 => checkCutEntry dom_567 roots_567 5 s ws hint
  | 3 => checkCutEntry dom_572 roots_572 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_573 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_380 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_557 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_567 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_572 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_573 goalM u ys) : RunD dom_573 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_573 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_573.map (· &&& dom_573)).sublists.all
  (rootCheck dom_573 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_573 roots_573 goal_573 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_573

theorem low_573 : Lower dom_573 roots_573 goal_573 6 := S_573.noCircuit

def dom_583 : Nat := 0xf0f0f0f000000000
def goal_583 : Nat := 0x3030705000000000
def roots_583 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_583 : Lower dom_583 roots_583 goal_583 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000000, 37, 45)] (by decide +kernel) (by decide +kernel) low_545

def dom_584 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_584 : Nat := 0x3030705030302000
def roots_584 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_584
def pairsG : List (Nat × Nat) := [(4, 20), (5, 21), (12, 28), (4, 36), (5, 13), (37, 45), (14, 46), (12, 13), (37, 53), (12, 44), (6, 38), (54, 52), (15, 13), (63, 61), (23, 21), (55, 53), (37, 36), (47, 46), (30, 28), (31, 29), (47, 45), (62, 46), (39, 38), (22, 20), (62, 60), (54, 38), (12, 29), (4, 38), (12, 60), (4, 28), (12, 46), (5, 53), (12, 45), (6, 46), (4, 13), (5, 45), (4, 44), (4, 21), (4, 52), (5, 29), (37, 61), (12, 20), (23, 53), (22, 21), (37, 38), (62, 61), (47, 61), (7, 13), (55, 61), (22, 52), (54, 53), (31, 61), (14, 13), (12, 36), (7, 21), (39, 53), (14, 44), (39, 46), (14, 28), (22, 28), (30, 46), (37, 13), (5, 36), (15, 29), (7, 38), (54, 46), (37, 44), (23, 29), (39, 45), (6, 36), (14, 38), (6, 20), (15, 45), (37, 21), (54, 60), (30, 29), (22, 38), (5, 20), (15, 46), (37, 52), (30, 60), (55, 21), (62, 52), (31, 13), (55, 52), (62, 44), (47, 13), (31, 21), (63, 53), (47, 44), (54, 36), (63, 46), (63, 45), (23, 20), (39, 36), (62, 28), (47, 38), (63, 29), (30, 20), (55, 38), (62, 38), (31, 28), (63, 60), (54, 20), (4, 29), (5, 61), (4, 60), (4, 46), (4, 45), (4, 53), (12, 61), (12, 38), (37, 29), (5, 52), (7, 53), (6, 21), (54, 61), (37, 60), (39, 61), (6, 52), (30, 61), (15, 61), (37, 46), (5, 44), (23, 61), (6, 13), (22, 53), (6, 44)]
def r1sG : List Nat := [0x4, 0x5, 0xc, 0x4, 0x5, 0x25, 0xe, 0xc, 0x25, 0xc, 0x6, 0x36, 0xf, 0x3f, 0x17, 0x37, 0x25, 0x2f, 0x1e, 0x1f, 0x2f, 0x3e, 0x27, 0x16, 0x3e, 0x36, 0xc, 0x4, 0xc, 0x4, 0xc, 0x5, 0xc, 0x6, 0x4, 0x5, 0x4, 0x4, 0x4, 0x5, 0x25, 0xc, 0x17, 0x16, 0x25, 0x3e, 0x2f, 0x7, 0x37, 0x16, 0x36, 0x1f, 0xe, 0xc, 0x7, 0x27, 0xe, 0x27, 0xe, 0x16, 0x1e, 0x25, 0x5, 0xf, 0x7, 0x36, 0x25, 0x17, 0x27, 0x6, 0xe, 0x6, 0xf, 0x25, 0x36, 0x1e, 0x16, 0x5, 0xf, 0x25, 0x1e, 0x37, 0x3e, 0x1f, 0x37, 0x3e, 0x2f, 0x1f, 0x3f, 0x2f, 0x36, 0x3f, 0x3f, 0x17, 0x27, 0x3e, 0x2f, 0x3f, 0x1e, 0x37, 0x3e, 0x1f, 0x3f, 0x36, 0x4, 0x5, 0x4, 0x4, 0x4, 0x4, 0xc, 0xc, 0x25, 0x5, 0x7, 0x6, 0x36, 0x25, 0x27, 0x6, 0x1e, 0xf, 0x25, 0x5, 0x17, 0x6, 0x16, 0x6]
def r2sG : List Nat := [0x14, 0x15, 0x1c, 0x24, 0xd, 0x2d, 0x2e, 0xd, 0x35, 0x2c, 0x26, 0x34, 0xd, 0x3d, 0x15, 0x35, 0x24, 0x2e, 0x1c, 0x1d, 0x2d, 0x2e, 0x26, 0x14, 0x3c, 0x26, 0x1d, 0x26, 0x3c, 0x1c, 0x2e, 0x35, 0x2d, 0x2e, 0xd, 0x2d, 0x2c, 0x15, 0x34, 0x1d, 0x3d, 0x14, 0x35, 0x15, 0x26, 0x3d, 0x3d, 0xd, 0x3d, 0x34, 0x35, 0x3d, 0xd, 0x24, 0x15, 0x35, 0x2c, 0x2e, 0x1c, 0x1c, 0x2e, 0xd, 0x24, 0x1d, 0x26, 0x2e, 0x2c, 0x1d, 0x2d, 0x24, 0x26, 0x14, 0x2d, 0x15, 0x3c, 0x1d, 0x26, 0x14, 0x2e, 0x34, 0x3c, 0x15, 0x34, 0xd, 0x34, 0x2c, 0xd, 0x15, 0x35, 0x2c, 0x24, 0x2e, 0x2d, 0x14, 0x24, 0x1c, 0x26, 0x1d, 0x14, 0x26, 0x26, 0x1c, 0x3c, 0x14, 0x1d, 0x3d, 0x3c, 0x2e, 0x2d, 0x35, 0x3d, 0x26, 0x1d, 0x34, 0x35, 0x15, 0x3d, 0x3c, 0x3d, 0x34, 0x3d, 0x3d, 0x2e, 0x2c, 0x3d, 0xd, 0x35, 0x2c]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xf0f0f0d0d0d, 0x1f1f1f0d0d0d, 0x2f2f2f0d0d0d]
def goalM : Nat := goal_584 &&& dom_584
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 63
  | 6 => 28
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9a4e4174
  | 4, 0 => 0xe309e407e00c8d93db33d34ed805727fd56a7dd48fa08e68
  | 5, 0 => 0xfc37e9a6fbb75851f88e8db3f3bb09b1f04e81a1ef838886eb8f3370e4c28efcdb5de735d9894635c7bb3c45c18197ccc0dfd77bbd7596fcb2b5cce1addeecdcad4d721bac9368079ea23007985ca22b9543d0568fc46ad5836322f3830359db823860c08184d5427777673676d699f675f248f775e81b6c72e1cea072db34fa72103bdf6c90f4ad69ffdef26902801767a885d9674f4255610502086043cca05cfa4a8d5c15f98e55cbb94149739be34494b81c413323f03d9e69143992ff09393de536367644bd3506640b3153be71310aff0f2ef83fed2ac0bec225c7cbcc24bd0a3821f2502e1f6195cd1b2a14a216c881c6081600c5032d8433
  | 6, 0 => 0xf365959ef11cc577f107fb9dddc0c760d9894635cf5cf79fb580a836b4e8a662b2c63a48a32f9028940d7a967cf1c823756265396fa808aa6c3e1e6f60115e8a5c15f98e55cbb94146350f213a74504e2f3b078721532171209800e51b597c201a8e83050fcd897b099b52b6049440b4
  | 7, 0 => 0x1e70901d049440b4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x248913
  | 4, 0 => 0xa5f48b49625d1489f44c47d54494a5f2c647da4494
  | 5, 0 => 0xa5f7512d6b7dc44d57d759125697dc3475a512c4095f5cb2475adf7912d697de2c75a637d111699df3cb589f5d1356b7dc44b5a5f70b1d69a1f44b589f5d12d697d12c35
  | 5, 1 => 0x5d12c9095f44b2445a5e44b09697db44b5a677cb1d617d744b58df5d125698df79157d744b29697112c257d744b25697de44b5a5f6112d6995f71157d72c701697cb1c55
  | 5, 2 => 0x7dc44b015f7912c9581f5d12d5f65744b5aa37d745697d73cb57d74d135697d12c155d12c2015f44b100585f5d135637d74405a5c44d095f5d134957d74d12d6385f5d15
  | 5, 3 => 0x1f5d444959df44b01699635d15adf44b11695cb1c25a5f2c711677d12c95a637d71d5f6d13495a5f5cb1d5f71134057db44b255f5d138b57de44b016b7d72c75
  | 6, 0 => 0xa5f5d140b60297de44d501f5d12c050297dc44d501f5d12c950297de44b50297dc44b5a637d744d6a5f5d134b6a5f5d12c86a637d744b60295d12c250297d12c450298df5d15a5f5d644d60297d744b5
  | 6, 1 => 0x297d73475a5f5d12c96a677d744b602b7d744b50297d72c75a5f5d444d6a5f5d444b6a5f5d12c76a5f79744b6a5f71744b60299df44b5a667d744b6
  | 7, 0 => 0xa5f5d135697d744b5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c000c0c0c000a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0a000a000a000a000505050505050505050505050505000005050505000000000404040404040404030303030303030303030300030303000300030003000300000f000f000f000f000300030003000300000f0f00000f0f0000000f0000000f000000000f0f0f0f0
  | 1 => 0xf0f00000f0f00000f0c0f0c0f0c0f0c0f0c0f0c0f000f000f050f050f050f050f050f050f000f000f050f050a000a000f050f05000000000f040f040f040f040f000f000f000f000e0e0e0e0e0e0e0e0e0c0e0c0e0c0e0c0d0d0d0d0d0d0d0d0d0d0d0d000000000c0c0c0f0c0c0c0f0c0c0c0c0c0c0c0c0c0c0c0c000000000
  | 2 => 0xf0f0f0f0f0f00000f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a000f0f0a000f0f05050f0f05050f0f05050f0f00000f0f0505000000000f0f00000f0f0f0f0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x531000ffbfff5d4a9d1f6c0003bef840ffefff6f7bdbfbfdfffbdffffcdff7ff1e67026b7bdae31de2c9d588805bf132020000631bc8410080084000001a3000e198fd9484251ce21d362a777fa40ecd4110009484251c021806280003a4080000100090842404020004200003200800e198009484251ce21d16280203a40c400c23ff000000a204602013fdfc0103bf0000c0000000000000200201540002840000c000000000000020020154000284fcff3f886412b6bf6ac79dfeaac1cd3b0c233f000000a204600011fca801013baeefff014240e3f5e7f0d3fffc5317ffacef3f004000a2b562c091fea841053bfb8eff24208979e9dd7a8efffc8c56df
  | 1 => 0x511000febdbf1c0a180f2c0003ace800f3dcc0ffffff5dfb9fffee0357fefec40350c0ffdfff4d5297bd6201577ebac4e398fdf79fed5de29d3e6a777fbe3ecd0310c0f79fed4d42953c6201573e3ac4021000f39fec4502800c6000033a3800001000d39f6404020004600003322800e398c0f79fed5de29d3e6a0357be3ec40300c0779bed494095386201553e32c4ffff02ffffffffffffdffd8a83fffd72f3dc00ffffff5dfb9fdfec0203fefc40f3dcfdffffff5dfb9fffee777ffefecd005000dbdf760412028560000372a800ffff3fffffffffffffdffdfeabfffd7bf3dc00ffffff5dfb9fdfec0203fefc40005000dbdf760412028560000372a800
  | 2 => 0x557100ffffff9e1e3a8f7d0003ffe9201e7702fbfffee71fe2cdf588837bf932047100dbdf768616228571000373a920f3dcc0ffffff5dfb9fffee0357fefec45310c0ffbfff5d4a9d3f6e0157befac4f3dc00ffffff5dfb9fdfec0203fefc405f7702ffffffff1ffacffd8883fff932531000ffbfff5d0a980f6c0003bef800f198fdfebdbf1cea1d3f2e777faceecd511000febdbf1c0a180f2c0003ace800001000da9d360402000520000320a800fb9efffebdbf7debdd7faeffffacfedf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4000800080040021200000240220040735d73a6b1ca2b98acddefada49cf1b7735d730211ca0b18a0ddedad8418f1b23351530210480918a019e18d041830b08ca28cfdee35f4e75f2212527be70e4d8ca28cfdee35f4e75f2212527be70e4d8ca28c594e35d467532210525b630e480400881908005043120010024a620440fbff77e6f7ffafbcedffeffdb59dfbbffbff77e6b3ffaf9caddfeffdb59cfbb7bb71576292690d1cad19e19d351c32b4408ea09d6596b2e140e61e608ac1cd0b408e20846596a2a040e60e608081c90bac0098195e6851777330901f4a7316f80000801944001061402010000a410408200901a6a0ca2a88ac508aa4248c5097
  | 1 => 0x53ff67e6a197ae888ccf6fe0b58ce907bf71df7b9a695d5fbf19f19f7f7e36f4bf71df7b9a695d5fbf19f19f7f7e36f4bff3dffffe7dfdffff3bf3df7fff3efdbff3df7bde7ddd7fff3bf1df7f7f3efcbff3df5b5e7ddd7ff33bf1df5f7b3ef89ff2de595e35d577532b715b5b732e68bf71df7b9a695d5fbf19f19f7f7e36f4bf715f629a694d1ebf19e19f753e32f4775dfb1b19ca5b5bb2ddfdafce7af5f23751db1b1848595bb219f18f4e7a34f08ca28cfdee35f4e75f2212527be70e4d8ca28c594e35d467532210525b630e48040088194c005063522010024a6304480400881908005043120010024a6204400400881908005043120010024a620440
  | 2 => 0xdfffffffffb7ffffdfef7ffbffffef6fffffff5b5fffdf7ff3fffdffdf7bfffadff6fe595f35d57753af755bdb73af68ffffffffbbffffdfbfdffffffffefff7ffff7fe6bbffef9ebfdfeffff5befbf757ffefffa997fecb9ecf7fe2ffeeed4773ff77e6b1dfaf98acdfefedb59cf9b773ff77e6b1dfaf98acdfefedb59cf9b7dfffefffefb7feefdfef7ff2ffefef4fdfffefffefb7feefdfef7ff2ffefef4fdff6ee594f35d46753af7552db63af4873ff67e6a1dfae88acdfefe4b58cf997
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2040c00061060001841400061030001840800021060000841400021030000840800000060000001400000040000000c0000002000000040000000
  | 1 => 0xd0008808440e2020034440c008d1030012441800491050012440c00121030004440c000e1030002840c0009104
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 44 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 12 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 44 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 44 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 44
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
  | 3 => 1
  | 4 => 7
  | 5 => 74
  | 6 => 52
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x5318182a
  | 4, 0 => 0xf1838782e3fad49f93fdaa043ac658622f33cc1722bbf2ed1bf8d4de
  | 5, 0 => 0xe8a0773ae87c8aa7e042fe74ddc0c760dabc26e4d7e8ef30d751e665d74ddf91d5b24056d541936ece81f781cda507abcc921c4ac9fc6f04ade9c9ffaad2b602a6ffa8cd9f46c35d9db6c7fb940d7a9693a297708d235964888fd46c866d4416861a6dd882decf807bf4ae4e77621fff764d62b170d689ca6fa808aa6d3a01426c3e1e6f68e166bd68a9639360115e8a5b0f7359577ab87d542b623c516e57e8515f8d9f4a76274948d48f5646350f21449d0e2b3535cb89346ad26e33694a1d30a4d12f2edda1232692c4e724c6437b1e70901d1d09d39c1b597c201a8e8305198cfab40fcd897b0e74364e0a2ad10a0979bd50095fd7ef049440b40258da10
  | 5, 1 => 0xfa1f4dddf837215af79d16c9f5e100e6f48602ccf3b5d36ef365959eef9d6de7ef8e8fbfe8fa1027
  | 6, 0 => 0xfb4258fdf9f01f0ff79d16c9f075592de1660994d69909c4cec4f5cbcca289b1bd0bdf91b080e670ade9c9ffa6ffa8cda138e22f993e22a596ce178c96a49707935c918991655375913b5c7c8f3eb4a28ca3e2b2861a6dd87f61d33c7aaa898c798042207789040c775f0d1372c7934970dbd5f464c3bdfb5f535b175b9ee7b650ea7df441c2984d3c0674b63b2f70da3a020de3370e2e8b3535cb89346ad26e2d9ab08224849b982025be7a1e70901d1b2139c113cc6e780f95ed050ae44b060aa84c2f02f3e9af0258da100144ea58
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1a
  | 4, 0 => 0x437a06f7b
  | 5, 0 => 0x1c09336eb01ce9683099a4092a936a35c93aaa9528e472ec0da6c00ca24b292019127024ed12d0f
  | 5, 1 => 0x97c892060089
  | 6, 0 => 0x29ca54a422214a6098a9108462994239cea01845124c1328a228943308a23944a
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_99 roots_99 4 s ws hint
  | 1 => checkCutEntry dom_381 roots_381 5 s ws hint
  | 2 => checkCutEntry dom_546 roots_546 6 s ws hint
  | 3 => checkCutEntry dom_547 roots_547 7 s ws hint
  | 4 => checkCutEntry dom_549 roots_549 5 s ws hint
  | 5 => checkCutEntry dom_573 roots_573 6 s ws hint
  | 6 => checkCutEntry dom_583 roots_583 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_584 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_381 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_546 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_547 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_549 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_573 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_583 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_584 goalM u ys) : RunD dom_584 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_584 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 63 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 63 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 28 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 28 → Z 6 i = true := (range_split z6_0 z6_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 2 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 0 = true)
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
def RootG (s : Nat) := ((roots_584.map (· &&& dom_584)).sublists.all
  (rootCheck dom_584 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_584 roots_584 goal_584 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_584

theorem low_584 : Lower dom_584 roots_584 goal_584 8 := S_584.noCircuit

def dom_591 : Nat := 0xff00000000
def goal_591 : Nat := 0x5d00000000
def roots_591 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_591
def pairsG : List (Nat × Nat) := [(33, 35), (39, 35), (37, 36), (39, 38), (33, 32), (37, 38), (33, 34), (37, 35), (33, 36), (39, 34), (37, 32), (39, 36), (33, 38), (37, 34), (39, 32)]
def r1sG : List Nat := [0x21, 0x27, 0x25, 0x27, 0x21, 0x25, 0x21, 0x25, 0x21, 0x27, 0x25, 0x27, 0x21, 0x25, 0x27]
def r2sG : List Nat := [0x23, 0x23, 0x24, 0x26, 0x20, 0x26, 0x22, 0x23, 0x24, 0x22, 0x20, 0x24, 0x26, 0x22, 0x20]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x212121202020, 0x252525202020, 0x272727202020]
def goalM : Nat := goal_591 &&& dom_591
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
  | 0 => 0x1baba5057fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x64b19758083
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_591 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_591 goalM u ys) : RunD dom_591 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_591 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_591.map (· &&& dom_591)).sublists.all
  (rootCheck dom_591 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_591 roots_591 goal_591 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_591

theorem low_591 : Lower dom_591 roots_591 goal_591 4 := S_591.noCircuit

def dom_604 : Nat := 0xff00ff00000000
def goal_604 : Nat := 0x3f005d00000000
def roots_604 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_604 : Lower dom_604 roots_604 goal_604 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000000000, 35, 39)] (by decide +kernel) (by decide +kernel) low_545

def dom_605 : Nat := 0xff00ff00000000
def goal_605 : Nat := 0x3f005d00000000
def roots_605 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_605
def pairsG : List (Nat × Nat) := [(33, 49), (33, 35), (37, 53), (54, 52), (55, 53), (39, 35), (37, 36), (54, 50), (39, 38), (33, 32), (55, 51), (54, 38), (33, 53), (33, 51), (37, 38), (54, 53), (33, 48), (33, 34), (39, 53), (37, 49), (37, 35), (54, 51), (39, 51), (37, 52), (33, 36), (54, 34), (39, 34), (54, 48), (55, 52), (55, 49), (37, 32), (55, 35), (55, 50), (54, 36), (39, 36), (55, 38), (37, 51), (33, 52), (33, 38), (33, 50), (39, 52), (54, 35), (39, 49), (54, 49), (39, 50), (37, 48), (37, 34), (55, 48), (55, 34), (39, 32), (54, 32), (55, 36), (37, 50), (39, 48), (55, 32)]
def r1sG : List Nat := [0x21, 0x21, 0x25, 0x36, 0x37, 0x27, 0x25, 0x36, 0x27, 0x21, 0x37, 0x36, 0x21, 0x21, 0x25, 0x36, 0x21, 0x21, 0x27, 0x25, 0x25, 0x36, 0x27, 0x25, 0x21, 0x36, 0x27, 0x36, 0x37, 0x37, 0x25, 0x37, 0x37, 0x36, 0x27, 0x37, 0x25, 0x21, 0x21, 0x21, 0x27, 0x36, 0x27, 0x36, 0x27, 0x25, 0x25, 0x37, 0x37, 0x27, 0x36, 0x37, 0x25, 0x27, 0x37]
def r2sG : List Nat := [0x31, 0x23, 0x35, 0x34, 0x35, 0x23, 0x24, 0x32, 0x26, 0x20, 0x33, 0x26, 0x35, 0x33, 0x26, 0x35, 0x30, 0x22, 0x35, 0x31, 0x23, 0x33, 0x33, 0x34, 0x24, 0x22, 0x22, 0x30, 0x34, 0x31, 0x20, 0x23, 0x32, 0x24, 0x24, 0x26, 0x33, 0x34, 0x26, 0x32, 0x34, 0x23, 0x31, 0x31, 0x32, 0x30, 0x22, 0x30, 0x22, 0x20, 0x20, 0x24, 0x32, 0x30, 0x20]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x212121202020, 0x252525202020, 0x272727202020]
def goalM : Nat := goal_605 &&& dom_605
def NN : Nat → Nat
  | 3 => 8
  | 4 => 65
  | 5 => 60
  | 6 => 6
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd6f81d22bd7cf251ba1769d29723285d821e02d1811d9096724f21805d2706e2
  | 4, 0 => 0xfba4afd9fb3f92fef4e36e39eaa1ba00e5c624a2e3c65af8e1c35e69df01da53ddea945adae52c51da9eec57d6ac23d4cec1356cce5cc8c6c4d4f5a0c4c06120bc230217b3b7e25faef66a69acf6a0bf9eb2bcd39d9be2929b9f64759b1d3e9598856c1697f17b338fc5a5558ee3db82855347de851916c68226e09c807649747c961f1079bbc0e475eb56487172244b6dfc209b66fb1ea366cc285963dd35ad627bbefa61a342fa5e894a9b5d9771385d2706e2587fa9905389388f4b5726634b1cf54b40a154af3c39dccc3a3a1322398befdd394d4a6532866e782edf8fb42b9c2f232a4e7d8a239b4fbd20b414e710a1489e0dd9cc3206a5333400d1af34
  | 4, 1 => 0xff8fce62
  | 5, 0 => 0xff092f62fccf7652fb969455ed308010e3c65af8e2cb76b7db343c3bd32c53c7c2c09776c0982d52bfec9e7bbe230ee1bd54d9a0b8341e77b3a2733eacf6a0bfa9ca397da522dc2ba1add0c8941fe652929cafbc9280104a8e06de4d841d18a97e37fcfc7cd2b9057cb89b9d79bbc0e4786e26c67514639272fa7f446e5321f26a24752867b1af4d63dd35ad61dd6c035d360eb15bb2d81b59217f4f557923024e85308b4cd846774b7449b64830e92545e8e1643a3a132236cb97cd3354baef2339ed3622e2ebdf2237a7ae1bb2f39d131d02f31208fecc1178283b100f584c0d3282220a162b6806a53334003df1a7
  | 6, 0 => 0xfacfaca8e83b863361dd6c0331b9844927e14a882339ed36
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x98f1ce6651344f04e64483a2644e640f3a6844e644f3
  | 4, 0 => 0x8d744f48d13084920503481420348d550849a044f48140c048d12064a2344c48d43c548d43c7496050f48de50f48c818448d13cc49207544
  | 4, 1 => 0x6d43c449a050f48d13ca49a344f48d83c648d944c481b3c64923814499e50f4a6344f48df50f48d4207402644f39913cc48e1206480f1834
  | 4, 2 => 0x51120349a0508492380648e02064a2681446d444f4a63448450810348df5084a2380649a04cf4a68814480818348d744845113c348cf3074
  | 4, 3 => 0x99444f46143c348d13c649a0714492351148d444848e2814444f30348e0594492051249943c448143c14a2351148143c249a03c649235044
  | 4, 4 => 0x8d550f4
  | 5, 0 => 0x8e03c819408142034923814216380f34658e050f31408d850f48e050d214081b50f48e075421638143c958e050f19638123cc5a2381435607143c3502344f31008143c34
  | 5, 1 => 0x8e06943d668143cc502380f192380f30658d444f356381750f50248e051008e050848e050c216350f20458e0714356381438858e05080d40a2381448e050819688e050c5
  | 5, 2 => 0x8dd50f35698e050858dc5113d408e020640235113d235113cc58e05d4216381c50c58dc50f11638143ca59a38143d6350f3045a638143d6381c3c658d444f21409a050f4
  | 5, 3 => 0x8e06143d648e050f58143cc0d63814488502351121238113cc59e38143d6050f2035023508112050f34358e051121638143cb5
  | 6, 0 => 0x8e050f21638143cd5023814212381c50f50238143d238143cc5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa00000000aa000000000000a000a0000000008800880000000080008000000000770077000000005f005f00000000550055000000003f003f00000000330033000000001f001f000000000f000f000000000000ff000000000000ee000000000000770000000000005500000000
  | 1 => 0xf000c000000000f0008000000000f0000000000000ee00ee00000000ee000000000000ec00ec00000000ea00ea00000000e000e000000000dd00dd00000000dd005500000000d000d000000000cc00cc00000000cc008800000000cc000000000000c000c000000000c0008000000000
  | 2 => 0xff00cc00000000ff00aa00000000ff00a000000000ff008800000000ff008000000000ff005500000000ff000000000000f5005500000000f300f300000000f000f000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7ebfbebbeeeef260026c0001043dfa8efa6e22ba6b950db4440530d72a1b68880a6051abc92eefeb3c205710591dd45840a020a20888820c1e08336e48e4183c1066dc91c00070008199018000e00103320364ebe88bbee6cec9d7d1177dcd9c8307820cdb92380000000000000
  | 1 => 0xdf3e1f7cc91b71be7c3ef99236e26c505dd10464c7fffffffffffff9b141774411931fffc7ffbf337f3fffffffffffffffff1ffefccdfcdf3e1f7cc91b7136282ee88232637cf87df3246dc6f9f0fbe648db8df3e1f7cc91b7136282ee88232637cf87df3246dc6f9f0fbe648db8
  | 2 => 0x37cf87df3246dc7ffffffffffffffffe3ffdf99bf9be7c3ef99236e37cf87df3246dc4d8a0bba208c989b14177441193136282ee8823263fffffffffffffffff1ffefccdfc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1c2140f9686e00304081b2d054000000002480a0002108070242200000000000001fff7bdfe3f6f77ffffffffdb7f5fff1ef5f834bc8ffff6fffff6dffbab499e6364977fffdbfffd9375f7fe91ee7b26a39e849d8e2496c40509221849248a7a027238125a04f404e47024b40
  | 1 => 0x2d02109b23800048042124070000900842480e115ed9a67efdb720392240d9692a454b6619dbf6d80072c503e7e9b8000480004d914ffe7ffbfe6dfd5ffc7fd7f8dbf20400b708c024a41152d986726da220252300e0494440424401809200000240000248000000000000000
  | 2 => 0x18fffcdf7ffedfb0bfb1b8fdb4bf617b6271db693ac2fec6e3f6d2fd85ed89c76da4efffdff7fefffdd617b6271db693bffc7bd7e1f6f73756b73cc6edae88016e1184d95c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x240818e1031a2062840c5080891010c206184041081821010000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 4 => 37
  | 5 => 43
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa40f52cf72eea7ae6e60f3ed4f04a24d3ddaab7ce73e258cbf4870dc2c09776adbb71eaa9ca397d94fdf76e88c475fb7fbde596788ded54762f330c7545fb8572fa7f447006fb7f62e22ae861dd6c0361211d1a5cdf0d5a5a29c75955af15185098905e4e8bda2b4cd8467747d9e7ce3deb2ef927e14a88258d18a52534ed9622e2ebdf198d17140d7b54d8087003d3003df1a7
  | 5, 0 => 0xfeb0c531fb18786dfacfaca8f8b190f6f629c0bff0306928ec8c6b44ea80fe48e83b8633e5ca871ce2e4bd59e04885fed920e178c6e1f9b3c11c56f2b3345e95b29049c9b084dccd9ee6daf98e947e0088c475fb85f07d007a51f0647348f4b06bb5a5c464eab97e60b132ba56b08038491eb1a648e9e4404055cee938ace6ac31b984492ffe11062cbb25a027e14a8826b5113f2618c037258b2d5e1fc6a8971b7d018714890f100eedc2c5
  | 6, 0 => 0xfeb0c531
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x410261248d0a00217005900022b003120604c
  | 5, 0 => 0x1400020410121112014011010100140402030100221
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_275 roots_275 4 s ws hint
  | 1 => checkCutEntry dom_545 roots_545 5 s ws hint
  | 2 => checkCutEntry dom_591 roots_591 4 s ws hint
  | 3 => checkCutEntry dom_604 roots_604 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_605 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_275 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_591 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_604 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_605 goalM u ys) : RunD dom_605 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_605 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 65 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 65 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_605.map (· &&& dom_605)).sublists.all
  (rootCheck dom_605 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_605 roots_605 goal_605 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_605

theorem low_605 : Lower dom_605 roots_605 goal_605 7 := S_605.noCircuit

def dom_606 : Nat := 0xff00ff00ff00ff
def goal_606 : Nat := 0x3f005d00330000
def roots_606 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_606 : Lower dom_606 roots_606 goal_606 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_605

def dom_615 : Nat := 0xff0000000000
def goal_615 : Nat := 0x7d0000000000
def roots_615 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_615 : Lower dom_615 roots_615 goal_615 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa0000000000, 40, 41)] (by decide +kernel) (by decide +kernel) low_288

def dom_616 : Nat := 0xff0000000000
def goal_616 : Nat := 0x7d0000000000
def roots_616 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_616
def pairsG : List (Nat × Nat) := [(41, 43), (41, 45), (41, 40), (47, 43), (47, 46), (47, 45), (41, 44), (41, 42), (47, 44), (47, 42), (41, 46), (47, 40)]
def r1sG : List Nat := [0x29, 0x29, 0x29, 0x2f, 0x2f, 0x2f, 0x29, 0x29, 0x2f, 0x2f, 0x29, 0x2f]
def r2sG : List Nat := [0x2b, 0x2d, 0x28, 0x2b, 0x2e, 0x2d, 0x2c, 0x2a, 0x2c, 0x2a, 0x2e, 0x28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x292929282828, 0x2f2f2f282828, 0x2f2f2f2a2a2a]
def goalM : Nat := goal_616 &&& dom_616
def NN : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe1d380e6ae8da27e90591136
  | 4, 0 => 0xd16d67ac8ce253424aa86dfe2c73dcb62579b3d1188a588b
  | 5, 0 => 0x47cc91f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x78cd906883
  | 4, 0 => 0xd634d51419931913fab4d584
  | 5, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfc0000000000f00000000000cc0000000000c00000000000aa00000000005500000000003300000000000f0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb38b38b38b38fff0004c74c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7fb57269941002bfd4966a8d
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3080e100420284000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
  | 3 => 8
  | 4 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe64837d790b64f724aa86dfe35da094c2e356bf12c73dcb61ab764a5047cc91f
  | 4, 0 => 0xe64837d7da2e2f7eb6d2302535ff4f562cd11af22929c3a71e1c94241740a6b1047cc91f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x72c8a1
  | 4, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_288 roots_288 4 s ws hint
  | 1 => checkCutEntry dom_615 roots_615 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_616 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_288 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_615 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_616 == dom_616) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_616 goalM u ys) : RunD dom_616 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_616 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
def RootG (s : Nat) := ((roots_616.map (· &&& dom_616)).sublists.all
  (rootCheck dom_616 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_616 roots_616 goal_616 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_616

theorem low_616 : Lower dom_616 roots_616 goal_616 6 := S_616.noCircuit

def dom_617 : Nat := 0xff000000ff00
def goal_617 : Nat := 0x7d0000002000
def roots_617 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_617 : Lower dom_617 roots_617 goal_617 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 8, 40)] (by decide +kernel) (by decide +kernel) low_616

def dom_618 : Nat := 0xff000000ff00
def goal_618 : Nat := 0x7d0000002000
def roots_618 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_618
def pairsG : List (Nat × Nat) := [(8, 40), (41, 43), (10, 42), (14, 46), (12, 13), (12, 44), (11, 43), (9, 13), (41, 45), (41, 40), (47, 43), (15, 13), (47, 46), (47, 45), (10, 46), (9, 45), (8, 13), (8, 44), (12, 46), (12, 45), (9, 43), (8, 42), (10, 43), (11, 42), (41, 13), (41, 44), (15, 43), (14, 13), (14, 44), (12, 40), (41, 42), (11, 13), (15, 45), (10, 40), (14, 42), (15, 46), (9, 40), (47, 13), (47, 44), (47, 42), (8, 43), (8, 46), (8, 45), (14, 43), (12, 42), (9, 42), (11, 45), (11, 46), (14, 45), (41, 46), (10, 13), (9, 44), (10, 44), (15, 44), (14, 40), (15, 42), (11, 40), (47, 40), (9, 46), (10, 45), (12, 43), (11, 44), (15, 40)]
def r1sG : List Nat := [0x8, 0x29, 0xa, 0xe, 0xc, 0xc, 0xb, 0x9, 0x29, 0x29, 0x2f, 0xf, 0x2f, 0x2f, 0xa, 0x9, 0x8, 0x8, 0xc, 0xc, 0x9, 0x8, 0xa, 0xb, 0x29, 0x29, 0xf, 0xe, 0xe, 0xc, 0x29, 0xb, 0xf, 0xa, 0xe, 0xf, 0x9, 0x2f, 0x2f, 0x2f, 0x8, 0x8, 0x8, 0xe, 0xc, 0x9, 0xb, 0xb, 0xe, 0x29, 0xa, 0x9, 0xa, 0xf, 0xe, 0xf, 0xb, 0x2f, 0x9, 0xa, 0xc, 0xb, 0xf]
def r2sG : List Nat := [0x28, 0x2b, 0x2a, 0x2e, 0xd, 0x2c, 0x2b, 0xd, 0x2d, 0x28, 0x2b, 0xd, 0x2e, 0x2d, 0x2e, 0x2d, 0xd, 0x2c, 0x2e, 0x2d, 0x2b, 0x2a, 0x2b, 0x2a, 0xd, 0x2c, 0x2b, 0xd, 0x2c, 0x28, 0x2a, 0xd, 0x2d, 0x28, 0x2a, 0x2e, 0x28, 0xd, 0x2c, 0x2a, 0x2b, 0x2e, 0x2d, 0x2b, 0x2a, 0x2a, 0x2d, 0x2e, 0x2d, 0x2e, 0xd, 0x2c, 0x2c, 0x2c, 0x28, 0x2a, 0x28, 0x28, 0x2e, 0x2d, 0x2b, 0x2c, 0x28]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xf0f0f0d0d0d, 0x2f2f2f0d0d0d, 0x292929282828]
def goalM : Nat := goal_618 &&& dom_618
def NN : Nat → Nat
  | 2 => 1
  | 3 => 12
  | 4 => 60
  | 5 => 129
  | 6 => 24
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa7e2e9a9
  | 3, 0 => 0xfeb2b546c9905fad92686ca871882dd7702538cf56b9b46a404251543a2b92b73645c4071d1ec57a1aeca38d08ed503e
  | 4, 0 => 0xfe0c83c1fc53f774f5ffbf30f15fe1c3e5f0e96ae05ed328dcafc0fdda74ac19d5af0ebad4c47d9bcc594e89c9bd6dbec9139359c87e4bc1c4a6751bc1e69303c0b2899bbf82fd96bf6d5d87be43b0c9bb925abfba6737b3ba1cc2d6b920ed07b5e70452b597cff4b199b6029dd916009d82479893ee47118e762a288cfc5df88cea66b489215b3089049804840a202576bbe8b770b6eb086c7676516214a61060fdd5665ae768bc570c65f44d77be7c4c9be218499cbbb43dda68863ae7c45b37ccd4e5279c05b617647aed17459342136a907a10f6ee5c0e8640430dee037608a007da049b3a7d03ae4f9f01e58643
  | 5, 0 => 0x73e9bc057325850f6e582d366bdef7ba6ace1004691f15a268e06b9a6803f4f2675a1a8d6631904663b5c25962589e85622e359662096a27589bf9665886eb33575a0e7a4ef6955b4e9a94584e0725ab47aa842a47a9ee994727a0a646d86c48462cb33544d516ef44795bc7441eb5c043cf81623e23023c3e1a95583cc9464d3bb5924d3acbecc73a47ff7438ee438534cb4ad3347c16753422e953334feef532510ef33182ef113047e68b2b77087e27eb3a14279c05b6257d5deb21e364d42186f95a2145ac2b1d6aa96318cb6dab161cd45b1241d19311e7e0ac0eaa351a0a4c600c0884a611077e7af306a036030555432104f8d7a704f8856604a9a349
  | 5, 1 => 0xfad0798dfa78bfdef9e958aff93f7e4af7f00a39f60e55e7f5b3afe0f5a7e1d1f4a1b6b3f2410c28f22e79f3f21c1367f1ccdf09f1b18c97f0411b95efae373ee4b1330bde42b6c8db8e6a87d40d9fe9d3b2f9e2d2752605ca20ec66c81d970dc6b3eadcc0356ab8bf9af293bddb9487bb1f2aeeba5f9da9ba04f7a2b7442826b540d2cdb46bc672b2055bb3af82c398a7f0bd39a68e9bd4a4e7d253a30cd0e09dd17bf69ca5ff589c13edc99805a974978e70619785116596d7b9489057ac1a8c7ca9528aec515e893729898552914e84852f338437709e8435fad57e8c1a317e3ce5d37aa7bb547aa43d9c78b2c993781e4a0d77c4becd75155f277505b44d
  | 5, 2 => 0xfe53c2a6
  | 6, 0 => 0xf41c1e5df0eaf5faf0904ff3f0411b95d7e8a2b1d45cd447d40d9fe9a11350e6978193ad7ee6c0386b77ea696790c52163b5c25961b26d0051596c8648545e8f44795bc735a8c3bc31c42b812561fc222186f95a1590afd5128537e20eaa351a
  | 7, 0 => 0xf4c5f8c2f0eaf5fa
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 28
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x9532
  | 3, 0 => 0x264c0302999230354c73033998303581130237d3302661230268d33a6340a4026485303799330264d23
  | 4, 0 => 0x35c5c4100d501c54d697d02540d6999340299a35d00d503454035a902d00d5a4cd40354d03500a637104035a5f45008df405402d40d0100a63850401f69849007d00804
  | 4, 1 => 0x298d03500d6960740359931500a5f692403599f4d00a5f4904d697d02940a501c04035d2661000359933d699902940d5f4454033b5f4100d5a342403540d0900d5a1c54
  | 4, 2 => 0x3560d1d007d34904035a665100d665c54035a665500a63407403569415007d340040355101500ce97d04035a665900a664084026405010040d14040359984d00ce99904
  | 4, 3 => 0x35b5f4d00a665c0402951001009a340540357d81d00da9407401f4901500d5f4c240297d02100d60403401f69349000356073
  | 5, 0 => 0xd72a5f4175a5a34b5d6940d2d75a5a60d5d697da1d75a5f4075d6fa5f4175a5f4055d6d7dc4175ca968d5d72a1f4175ba96975d699a34175ca99905d697d01175ca940d5
  | 5, 1 => 0xd6989f4175a668505d697d02d75a607d05d6999e4175a5e40d50357da4d35a5a5c55d697d03975b5f75050357d34100d5a34540359901500d50345402d7d00135a637d05
  | 5, 2 => 0xd6985f4175c297d0503569835357d34055d5f68d1575b687d05d6999c4175a5c40d5d72a5a5d75b6940d50357d0153599f4055d5f40d1575a5f68b5d697d00975a607da5
  | 5, 3 => 0x357d00935a5f4035035a665d00d696944d5f6983540d5a5c54d677da6140d695104d695103575d2d7d05d697dc4140a664004d697d01940a503404d6dadf41757d01445
  | 5, 4 => 0xd607d01575a5f7505d5f69815757da5c55d69a264175a5f5105d69a10356999f4005a5f40d0175a5034c5035b503535a5f4015d72a5c4140d5f6824d727d015757da6135
  | 5, 5 => 0xd6d7d01575aa97d05d6ba5f4172a5f4005d6979c4175a5f40f5d5f7901575d2999050299a341297d01405d727da6175a5f6995d6aa503575a5f40c5d6d7d0357581f6855
  | 5, 6 => 0xd6d7d009757dc6985d6991f4140d6940d4d6999035407d01404d727dc4175cad7d05d5f4050d75c697d05d74a5f4175a5f6d05d5f71a1540a637d04a668df41757dc4055
  | 5, 7 => 0xd5f6985575a5f4d05035a5a1d35a5a3475d6d7de4140d694074d699901d75a5a3455d687d01575b297d05d699df6975a664055d6940d15697dc4005d697d0356da5f4005
  | 5, 8 => 0x35a5f6935
  | 6, 0 => 0x35b5f4100a5f40040357da6135a5f71a5d697dc4175b697d05d697de4140d5f68540357d01535a5f6985d697da5d75ca97da5d72a5f4140d696974d697da1575a5f4055
  | 6, 1 => 0xd697da3540d697d04d6999f4175a5f40d5035a5a3500d699904035a503535a687d05
  | 7, 0 => 0xd697da4d697d04
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3f0000003f0033000000ff003300000033003300000000003000000030002f0000002f002a0000002a0022000000ff002200000022000f000000ff000f0000000f000f00000000000c0000000c000a0000000a0003000000030000000000ff00
  | 1 => 0xcc000000cc00cc0000000000c4000000c400c0000000c000c00000000000aa000000aa00a8000000a800a0000000a0008800000088008800000000008000000080007700000077005f0000005f005f00000000005d0000005d00550000005500
  | 2 => 0xfc0000000000f8000000f800f5000000f500f50000005500f50000000000f3000000f300f0000000f000f00000000000ec000000ec00dd000000dd00dd0000008000dd0000005500dd0000000000d5000000d500d0000000d000cf000000cf00
  | 3 => 0xff000000a000ff0000002200ff0000000000fd000000fd00fd0000000000fc000000fc00fc000000f000fc000000cc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7a3dee25c7ff87eff7fffc7fffff2ffca051b88319fc1d980020000430003022000200040180060b47b9c4b0fcf0f1d285700861c841e17dffff1fffffcbff0814402086210705f7fffc7fffff2ffd68f738961f9e1e380020000430003025229800501808088942b80430e420f0820513882199c1c1fdfdff1fbcffc8fd
  | 1 => 0xd7eb91df3980f898080003800000d00257a84778e203e0642e108ed1c003c08040001c0000068019eab83e71e42ff0b1d06074c2401e2042a000e904003c00c74181d309007880080003800000d002150007482001e001c5f3f167b7fc3bf7abffe2df7ff87fe000800010c000c09caaef835c77a03e98551f06386f403d
  | 2 => 0x40001c000006801cf8763b6f230f1e2d7a8ff79e37be1e9a551fe6386f743d040001c0000068015bacfff5fcfefeee9708c769e061e1c020000e000003400d7eb91df3980f899efd77fbef3bdf1f6150007482001e001a551fe6386f743d040001c0000068016bd47fbcf1bdf0f69708c769e061e1c6fffefffdff3ffcf
  | 3 => 0x854401d28e007e04182883c10c42de08101007021801b817bf5dfefbcef7c7d040001c000006801efd763bef331f1f29708c769e061e1c6bf5c8ef9cc07c4c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf7fafbeffff75fefadf511ceec2eaec75bea239dd85d5d8eb794453320aa321507a88c3361753616f15f6dfb7e6bf5cc02a690c6acd6e9080544218909a990100a8843121353214f10e6dbb7c43b5e9e01ccb32780323d3c0399664f006472100730889e0088c400024001140110a1a00009100001008004002089010890
  | 1 => 0x2905771889e8a89c520aee3113d151382415946205228060402820800045008080504100008a010601534863566b748c02a690c6acd6e9080544218909a9902000120008a0088440002400114011080000000000000006ffff6fffbaffbbdeff577bcedecacdfdfeaef79dbd959bfbfd5def3b7b2b37e7fab2de72a6522d
  | 2 => 0x7977ff9aadfdeadcf0ff3da67d7ff7eb7fffb7ffdd7fddeeffbf6df72aef32ddff7edbee55de65bbdff19eeec3feee561fe334cd87fcdc2c3bc649120ef128390fff5b9bfbfbbddfeaef79dbd959bfbfd5def3b7b2b37f7fabbde76f6566feff577bcedecacdf9feacb79ca9948b521d41240903281457c2bb9e64f4564f
  | 3 => 0xffffffffffffffffffffffffffffffffffdffefbb7f7bb7fffffffffffffffffff7ffbeedfdeedef2ffffb77ffff7f9e5ffff6effffeff3cbbffcd56fef56e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x10208000002040c0000040800000006104000000c206000001840000000208200000041030000004208000000840c0000010800000000004000000000600000000080000000008000000000
  | 1 => 0x400c4060008014810001001102000180220400030044060004008810000046082000004c1040000092208000012440c0000240820000048103000001c2080000028410000005081800000a100
  | 2 => 0x9010408001201081000200510200040062040007014408000e02080c001c0310200038042030007004408000c02880c0018031018002806204000500c406000a01080c0014011020002802203
  | 3 => 0x15402020c10800c041818024402204004800a408008d00880c00a2011020013402203
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 56 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 24 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 56 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 56 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 56 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 56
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
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def CN : Nat → Nat
  | 3 => 4
  | 4 => 106
  | 5 => 219
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb40deaffa80bec1e73f3264357b937fc
  | 4, 0 => 0x9ba2af679b5c9675988f75e0978193ad9009aed687e522ed821e5b36812b04627f157c067ee6c0387e7f40647d77c9f67c03a77c7aa43d9c77c4becd75de1f8c743b864773e9bc05709b4a566bdef7ba6b77ea696803f4f2679ce7a16633a14d65e46cef654412da62f6731a62096a2760f63b5c5f00113f5bc648565a99c6a3594ffdd9575b9a5254eda066505b157f4abf919048545e8f46f173be44795bc7446819a941c911b83422e9533047e68b2e23a1b52bc63cdc2b77087e295860b328bce27627eb3a14253af0051b3f7db517f337fe1590afd513b9c4d811c9ad2f11b5ad0d112ec3c80e9a92a50d01a10e08ef3c38070b60d605c0890b01264f19
  | 4, 1 => 0xfff61037fb15e1edf9e958aff9dac1f8f8d04cddf71adfe0f60e55e7f4c5f8c2f28a1714f11679c8f0eaf5fae9c21294e657f6bbe448f908e439d5f0e290e961e09e36e8df167603decb7704de58a1d8dc965e96db3b733bd89f8063d837d70fd7e8a2b1d67648bdd65028cdd45cd447d40d9fe9d2752605d0800885c2391ff2c21eb391bead5188be3aa071ba5f9da9b972d2bcb177b55daf54ae23a1ac7ebe9dd17bf69ca4f39a
  | 5, 0 => 0x46e350f145244b4d43702bb541f59820401e1f723f9528ed3e5f70453dd3eff83c3a56363b94a2ff3af064ec3a8f922a39f8ed303857193d33cc81ca31cdc0f42f0f1b242de928b92d6f35f42c4d96232bfe61c52b41ccde2a552f3e2a05fae02994332c28e85c602692d5a425c49cd02561fc22233edc8222b7d2dc2218286021ee11a320e7e6851e6243391e130edb1cfa93981c42c91a1ba045551b5743d91a2ac22619c4db171954732a17f337fe162f1a1015c2e37415ada2ee1590afd5153609ce14e6d57014aad020128537e211b5ad0d0fec11020fdb90d00e7ac4390e65c3c70b597dbb0b10413e0976a77c08d3882e070b60d6067f7872053ad24f
  | 5, 1 => 0x978193ad9726eda69583fded94326a639259cd818e7ecab98d0125168c47cc7a8c42a17c88b38162886cc9b2885b7c34881273668810fd9d8527b2f88517b56e84d87e9a841e87e68394f8ad82c1c30082b0decb8217e89b7ee6c0387e82be1c7d88c1217d316a197c8dcc5b7bf94cd57b3ab0df7af371fa7aeb7c8178f061ef77f9c402770087d775ff266172bdd5776ee5a9a66d32fa0c6ba11b7f69a66ee968e9da02679ce7a16790c52165e46cef658d6fc861b26d0060f77bd25f961ec75f5de2105e4f8ca65c61edfb5bc6485656737acf562fb3c455e07f6655346f4e538ca24751b41f9651596c864f12f9cc4bbc8d6f4ab36f1048545e8f484c725e
  | 5, 2 => 0xdfd63247df5536c4de3f7916dbfb2f7fd837d70fd7e8a2b1d65028cdd559f693d4df1b2fd45cd447cdfbef2ecd68341acbe660f5cbce9a58ca8eeda4c9dc65b0c98d3152c69c5c59c65b8e86c64c3b44c5b90ac1c3a48dfac1ede18cc1b6974fbfbff5bfbf8da97dbf870bbabed11496bb416dd3b8ce4befb89389a5b8800578b846c93ab57d595bb35dc660ac8ed7baabcbc001aa699e9caa0e3aa6a9bf0648a9530e17a8dd2a79a8c2d51ba8761d28a4ee53aea4e93ef9a38c7a13a385d11aa1b5d4aba11350e6a08102209f5553b29efbb1479e5378349c6a1da39bad88bc9b7a50ea9b6973299b60142d9b5c96759aa0840c9a71b6be998f5d5397c8d292
  | 5, 3 => 0xfec92226fe79edc8f973b4a7f91f3d40f87cb97bf697fda0f58c8f5ff5443a78f4c5f8c2f46b52bbf41c1e5df2fe3abff0eaf5faf0904ff3edf47ddfed79eea4eb57385fea36e4dee91be10fe7c0d030e66a8763e5f0cf8be5d57ef0e2e0a638e2241151e187029fdfde7c41
  | 6, 0 => 0xf4c5f8c2ea458a2be8abf069e66a8763c96c2dcbc69c5c59a590d773a4ee53aea1b5d4ab97c8d29282c1c30072bdd57755346f4e48dbb7d6481f22ef46e350f13ecb67b43af064ec1b5743d9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xd76d75
  | 4, 0 => 0x7f42b40652ea027145005b4600a16e3c5770a4a29b37300ac0a2b015296134dbca00a93214a341789282680170430980
  | 4, 1 => 0x345b287e21444461d0045945283caa7c60b130daf172034bab034d8ce28d345
  | 5, 0 => 0xc238601144018880b0001800c014500518a2c65c06c02c6c1b44e380283c801963890011920060003962084400c5
  | 5, 1 => 0x80460c8300b18104bc0e6c119338b18b20e08200014200120628018000054b0003883804400306d81801b01814b2
  | 5, 2 => 0x44602000c44040004b38b0b06c622020e014200340c8600e04e58b5010054014406412001864430c828a1812c018a007
  | 5, 3 => 0x14e45101480400c14700600a200286182000c8e
  | 6, 0 => 0x40c31830030c6003183000003180
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 39 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_289 roots_289 5 s ws hint
  | 1 => checkCutEntry dom_404 roots_404 4 s ws hint
  | 2 => checkCutEntry dom_557 roots_557 4 s ws hint
  | 3 => checkCutEntry dom_616 roots_616 6 s ws hint
  | 4 => checkCutEntry dom_617 roots_617 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_618 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_289 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_404 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_557 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_616 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_617 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_618 goalM u ys) : RunD dom_618 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_618 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_120 : ∀ i, 120 ≤ i → i < 129 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 129 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 2 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 0 = true)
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
def RootG (s : Nat) := ((roots_618.map (· &&& dom_618)).sublists.all
  (rootCheck dom_618 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_618 roots_618 goal_618 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_618

theorem low_618 : Lower dom_618 roots_618 goal_618 8 := S_618.noCircuit

def dom_619 : Nat := 0xff00ff00ff00ff00
def goal_619 : Nat := 0x3f007d0033002000
def roots_619 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_619 : Lower dom_619 roots_619 goal_619 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000, 8, 24)] (by decide +kernel) (by decide +kernel) low_618

def dom_632 : Nat := 0xff00ff0000000000
def goal_632 : Nat := 0x3f007d0000000000
def roots_632 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_632 : Lower dom_632 roots_632 goal_632 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_616

def dom_633 : Nat := 0xff00ff0000000000
def goal_633 : Nat := 0x3f007d0000000000
def roots_633 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_633
def pairsG : List (Nat × Nat) := [(41, 57), (41, 43), (41, 45), (41, 40), (47, 43), (63, 61), (62, 58), (63, 59), (47, 46), (47, 45), (62, 46), (62, 60), (41, 61), (41, 59), (62, 61), (47, 61), (41, 44), (41, 56), (47, 59), (62, 59), (41, 42), (63, 57), (63, 43), (63, 58), (62, 44), (47, 44), (63, 46), (63, 45), (62, 42), (47, 42), (62, 56), (63, 60), (41, 58), (41, 60), (41, 46), (47, 57), (62, 43), (62, 57), (47, 58), (62, 45), (47, 60), (47, 40), (62, 40), (63, 44), (63, 56), (63, 42), (47, 56), (63, 40)]
def r1sG : List Nat := [0x29, 0x29, 0x29, 0x29, 0x2f, 0x3f, 0x3e, 0x3f, 0x2f, 0x2f, 0x3e, 0x3e, 0x29, 0x29, 0x3e, 0x2f, 0x29, 0x29, 0x2f, 0x3e, 0x29, 0x3f, 0x3f, 0x3f, 0x3e, 0x2f, 0x3f, 0x3f, 0x3e, 0x2f, 0x3e, 0x3f, 0x29, 0x29, 0x29, 0x2f, 0x3e, 0x3e, 0x2f, 0x3e, 0x2f, 0x2f, 0x3e, 0x3f, 0x3f, 0x3f, 0x2f, 0x3f]
def r2sG : List Nat := [0x39, 0x2b, 0x2d, 0x28, 0x2b, 0x3d, 0x3a, 0x3b, 0x2e, 0x2d, 0x2e, 0x3c, 0x3d, 0x3b, 0x3d, 0x3d, 0x2c, 0x38, 0x3b, 0x3b, 0x2a, 0x39, 0x2b, 0x3a, 0x2c, 0x2c, 0x2e, 0x2d, 0x2a, 0x2a, 0x38, 0x3c, 0x3a, 0x3c, 0x2e, 0x39, 0x2b, 0x39, 0x3a, 0x2d, 0x3c, 0x28, 0x28, 0x2c, 0x38, 0x2a, 0x38, 0x28]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0x292929282828, 0x2f2f2f282828, 0x3e3e3e282828]
def goalM : Nat := goal_633 &&& dom_633
def NN : Nat → Nat
  | 3 => 13
  | 4 => 114
  | 5 => 234
  | 6 => 59
  | 7 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb7b9a502a6ec22ad8f2bdbd68c9ff9667886ee434d6d42a74b8479d84021208438f72f7f2f48663d2c694d6b2c3846ac1f668c69
  | 4, 0 => 0x642a1e0a637e095961c37cce6062d8665622a0d5517028384e830a2c4cd0c1944b0b9ab349088c8f4823bedd45cc1f57446d95fc44670151445a6bc7440860f13dbc67103cac49c539b3a3bf38b596a037bfaba7360890b035e16fb43448eaa83441456a307113bd2f2094c82bb1c7632896a6f32806cce6251a950923967a2122d47d65222f010b222048ad22178fa12165a1f2203658d71f814be31deee0f31c8431301ab273bb1a12ad9319c5431317fee46b1682a04711dfd6aa101043120ea356780e8ca5280d7038a20b2ea7be0aeee5140ab147ee0aacca0d0a74c19808ea402207db763c07d71a9805002e450464f35d02428ae901c9dae4001906db
  | 4, 1 => 0xf265edd7e6228d2de3b55b85e3582b99e04db814dd421ab1d8e141d3d3b8ebf3ce3ad630cbb03cd4c73fe477c657f539bfb22fb3bd64187ebca52e38bc595a50bb1af772b3e017cbae337c03acf25adaa6734388a06883079fd53ed19fceaa269d9fdca99b321e6999b7541b97b74ba596b8509b90b8cdb68fcfeb1e8fa8ee3f8db3e2308b531da186437e268426a5d98319d06781eac51f7c54561c7b6badcd7762e6af75c4d5d5754ed76b70be407e6f220c8d6e9da87f6d477f7f6a497cd569f44dfd68ad809d
  | 5, 0 => 0x258bb5db25578674251feb94242cd041241518962411f769230a531a22f2c700229d402d22364c4822178fa121e0c575211dbd08207c773920729a181fdf55e21fbaa2381eca18521e96511e1e40ca4b1deee0f31d7ba1551d05b63a1cc8a4e71c7d36d21c5e74031be0eec91a04bd0c19bd1c8318b31f5b184383f417d7c14117736dfc1735b09916e029c6152225f0150b011814ba068914370a6f1407042614011fa1139ea7541393964110d771e20f478d1a0e9a02b50d55d53a0cfa3a380c6a9a5d0bc62afd0b69cd480a0d90b608ef749c08c875c807de15ef06b7084806490b4c05eb830b04b89e5c03730a0603450d5700d9eeaa007d756a00731178
  | 5, 1 => 0x5cd4dbb55c6eb11c5bfef21b5bf48da05bea9e8959f881e359ab2df65941211f590d04cf58becd39574a27ac547d678353c256f153b4bd3453796a915230bef050f3f1f150d51fea5044d9994f6309724d98b2b24c77e1e549d0aea74993aaad49088c8f472ce1a14651aa42459accb043169cd642fac24041ea1be4416ea9e7409d66f34029bbab3fff4b363bb7ca813a4f22d539a82678398e5d2c371f38923651eff4352176fc33d00b8331bb30193117685a301b73bb2fc8a0c62f93feff2e91825a2dcb2db32d2b72212cdfaa712b8932c02aeeac762aa50b2528ea809d28b5639a285fdcc7283dc74427d0e439273e3450263e327c260d1c3c25ad0d47
  | 5, 2 => 0x9d51c4b996f24fa89335bb0a919e26a79138345390ee53a4905b0f6e8ea70a9a8d18d9e28c9fa2098beb07af8a3562a889d3c0248886fb828858bec68778204587613bbc8667aaf686139068830b3a15823a148a8174c511808794697fc2b5d27f9479167e48a3f57d7f38767d7578067b6badcd7a69d1c07a3bb756795e98dd7832f2ab77038c8175edc44d74b99ab273864b7d7309d8667309a90d711d12fb711223807089cec56f6eacfb6e40203e6dfeea116daafacb6d477f7f6cf4644d6c8a91bb6c61782d6bd8a40c6bceb1d16aa95af16a17719069f44dfd6861e30d66d1761d64f91d926319274361900f1a6115b3ee60bd9bbd5f57c9be5ef004aa
  | 5, 3 => 0xffdace8ef2492685eaf244d3dffb2f13dbb78fbdd86862aed6d356a2d58086d8d2b96c42d1c3c94cd1b733c2ce4c2f58ca0911c0c912a3a0c72c1f03c6791ca0c61cb5c4c6125e9bc4385fb5c19e0d65bfc7edb4bc7d5cc3bac9085db9566490b7a55916b470c81eb34514b7b22b99c0b0f3421cad2925e7abac826eaacab247a797f798a76034eaa6734388a1d88b4ba1a37e3aa10275859fd53ed19ebee3039e9d8b979e626b15
  | 6, 0 => 0xd9957eb1c96692e6c5769080c3000197ba9e29cdaee11366abac826e981e74458e4e2aeb8d37968989032aa78827f34886208ab77f9479167a3ba2e0784f0cce7594e49e75721a117049e45a6f6eacfb6c8a91bb6861e30d66d1761d64301e9d61532be05e7a064057c8d754575746ba53796a913aef92953ace3b2939729c2338e1a517378606113604b25a34fd278634a9135433d00b8332f384d1304b70f02a24c0d32949897423aaa49e22364c4821e0c57521de6b6b1f0c9e891c8b3bc817922aa316498d95152a9b431385a5ba0ab50bda0925251e08c875c80725f2f705f0942605eb830b0435f488
  | 7, 0 => 0x73bc8b8e5f9d9d5d344f23d732f384d10435f488
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1663983b4c979e462bcec47307663973b11cb9da647ce2b90071dc853c96d91c7720cecb22a7624b23
  | 4, 0 => 0xb319caf48ee4f864b11dd2f4b75e3b94b11deb94b33592f472c97844b11d796472bc8894b71dc8649f1dca24b309cb248ee55094b11e0324991dc844c315caf4
  | 4, 1 => 0xaf1d7994a71dcaf49ee541049e7cc914b1323994b31579948ebcc864b11d79949ebcb914b11dc8d472bc78a4bf623b949f1d51749f3579c4af1dc9f4b11d79c4
  | 4, 2 => 0xb765cb24ab3e6b249f1d5994b0c97914b5323b94b31deb94b109c914b51dcaf49ec961f4c36592f49ec978b4c911caf43e6488a4a0e57914c56d92849ec97924
  | 4, 3 => 0xb11d79a48f09c8449ebcc934b2c97a848ebcc894a2e579149f1dca047ebcc8a49f0591f4b31d79949ef592a4b31dc8d4b2e591f49f3991f4b73e0b24b11cc954
  | 4, 4 => 0xb0bcc9149f1dcab4b11e11949ac8f8a4a71cf9949f3591f49ee550f4b0e97914b0e4f914af323b94b31cc954b761c914af1dcaf4ab4a3b948ee578648ee42004
  | 4, 5 => 0xb31e119482c978a49f0592f4b2e4f914b2e592f49f3992f4b2e58af49ee55104b765c9148ebcd8a4c56192f49f1dc9e4ab5239949ec97ac4a31dc9f48ee54094
  | 4, 6 => 0xcb3d91f4ab3cc9148ee57874b11dc824b51dc9f49ec8f8b4b1563b949ec95154c511caf4b12992f4a11dcaf49f1d1194c96e3b948edd78649f34f9c48ebcc844
  | 4, 7 => 0xc93d92f49f0579c4
  | 5, 0 => 0x8ee591f14b3e3b95e396cc772a8fad29f1dc9f59f1dcaf1eb3e6c7727d67ca8ed17acf74e57915016ec477293e3b9647d6dd98ee552cf8ebcc9759f1df395eb667b964bd67ca8ebccacf84e55115
  | 5, 1 => 0x9f1cf9922b3dcaf324567c764bccacf9ae591f5b11dbaf50b567c772656ecf8ee57acf8ea0f9959ee57a622b727c7727d404f72bc7a4f8f09ca659b1dc9f14b3e3aa32556dcf8ea0ca80b11dc9f4
  | 5, 2 => 0xab3e3b950b7ac4772bd67b968bc8acf8ed192f501623af3296e7c7729167c772bd62c77ae4f8a59f1e1395ab663af546567c772cd7ac98ee578a59f363af32b3dc9f223967c7727c0acf94c97a85
  | 5, 3 => 0x8f09ca814b3e64764a16fcf8ee4facf8ee521f5c5623b95eb3e3bb727d404768bc525e9ee4f915bd3e3b23eb3dcaf5045404f3e648a4f8ec97a859f363b45eb3e64772b167c9727c8acf92e592f5
  | 5, 4 => 0xb13e3c272a02acf724527ce8ee57acf8ee5b2f5c56e3b954b3e3b95e6d6c4764bd42cf94e57aa572bd41114b1d92f5029714f727c8ad88f09ca859f1deaf32b7adc772a967c7727c6acf98e54115
  | 5, 5 => 0xaf1dcaf54b3e0b964bd67c7727cb2d88ee57aa58f05caf14b3e4473e6567c75e84cacf8ef1caf59f1dca11ab3e3af486567c782e57ad89ee579159f3592f50a023b95e2123af3e6452d49f1cf995
  | 5, 6 => 0x9f1d7992cb3d7aa324567c77298facf8e7cc9559ee55111ab8a7bf72bd67cd98c97adb9f1dca6501663af3297a7bf72bd404f7ebcca4f8ee4f9c59f1d79928b3e3ba727d6acf727c8acc72bc88a5
  | 5, 7 => 0xb33dcaf22b3e3bd72a16f4f64bd52cf8ebd41659f1dcad3eb1dc9f32296ccf8f09cae3ab3e3b959f1dcaa2ab3e3b96abd67ca72c97ad88ee5baf59f1e03250b6254772bd67c7727ccacf84bcc915
  | 5, 8 => 0x13dc9f2293e3b95e9d4058991dca4f8ed1799501662b95e9623b964bd404772bc3200b11dcaf4b31dcaf54b1dca83e296acf8f0dcacf8ebd41c59f1dc9f16b663b96cbd67c772bc22cf8ee97a85
  | 5, 9 => 0xb11d7a832b3e3b95e9563af506452cf8f19c9f5ad3e3b95eb3e42f546540393e44524f9ae4f915cb3e3b93eb3e6b964bd67c75ea0cacf72c8f915b13e3b93eb3e4c73e6540578ee57a589b1dcaf5
  | 5, 10 => 0x9f09ca822b6e7c7546563b95e9052cf991dca459f1dcaf18b3e3b95e356fcf8ee57ae49f1dcaf59f1dcaf48b3e3bd647d404f5e648a4772bd2235013e6b23e93e3b95ea567c768bc8ad59f263b95
  | 5, 11 => 0xab3dcaf22a02ccc8ee52cc772bc22cf5e7cc915013e3af3693dca13e4567b964bd0acc8ebcc8a59f1d51f32b1dfb95e296cc772bd72cf64bd41159f1d82f32b92c4772bd6c4772bd22cf991dca15
  | 5, 12 => 0x9f29caf22b1dcaf4c2967c772bc92cf8ee17a859f1dcaf4cb3e3af325567c772bceae09efdcaf5013e0b25e93e3c3727d67ca72bd32cf8ee579c50165cb25e93e639544563c272a852cf8ee9caf5
  | 5, 13 => 0xb73e3c172b5e7c772bd6acf9b1dcacf931d7995ab3e3b964b3e3b2507d6c4c8ee542d88ee579158ee57a80cb3e3b9587d6dcf8ec942cf8ee578b59f323b95ab5e3b95e996c4772bccad88ee57a65
  | 5, 14 => 0x27b25ea942cf971dcaf59f3592f3eb3e3b9505567c778e4facf8f05c9f5013e6b25e93e3bd72a967bf72bc9acf9d1dc9f5
  | 6, 0 => 0x13dcaf5045404f8ec97a859f323b95e65804f8f09ca8500027c768bd27c772bd4116013e3bd727d40009f1d7994013e4c772bd40008ee4f8a49f1dcaf5065804f9b1dc9f59f1e0b95ea9a7c772bd4266013e3b9647d40009f1dc9f4
  | 6, 1 => 0x9f1dcaf5485804f8ee4f995013e6395e45404784e578a5011dcaf542967cd8f09caf69f363b95ea9a7c784e592f601567c772bd67c772c97aa6013e3c172bd404f8ee57aa59f323b95e45af4f8ee579f6013e3af3e656c4f8ee57a86
  | 6, 2 => 0x13e6475e65404f8efdcaf5013e3b95e91404772bcf8a59f363b95e7db14f8ee57a869f1dcb25e7daf4f8ee57a86013e3af506540009ee4f9140002c4772bd00598ee57aa5013e6c772bd404f8ee592f5013e3b9507d405b9f1dca85
  | 6, 3 => 0x559f1dc9f501627c772bd4000ab3e3b949f1dcaf3e65805e9f1dc9f5013e3b95e65404f8ee57a65013e3c272a9714f991dcaf69f1dcaf54a1af4f991dcaf6
  | 7, 0 => 0x4f8ee579f5013e3b95e93e3c272bd67c772bd52809f1dc9f4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xe000e00000000000c000c00000000000a000a0000000000080008000000000003000300000000000000ff00000000000000fa00000000000000ee000000000000007f00000000000000770000000000000072000000000000005f000000000000005a0000000000000022000000000000000f000000000000000a0000000000
  | 1 => 0x55005500000000004e004e00000000004c004c00000000003f003f0000000000370037000000000033007700000000003300330000000000330022000000000032003200000000003000300000000000220022000000000020002000000000001f001f000000000013001300000000000f000f00000000000f000a0000000000
  | 2 => 0xaa00aa0000000000aa00a00000000000aa00880000000000a800a80000000000a200a20000000000a000a000000000008f008f00000000008800880000000000880080000000000080008000000000007f007f00000000007700770000000000770000000000000075007500000000005f005f00000000005a005a0000000000
  | 3 => 0xe000e00000000000df00df0000000000dd00dd0000000000d500d50000000000d000d00000000000cf00cf0000000000cc00cc0000000000cc00c00000000000cc00880000000000cc00800000000000cc00440000000000c800c80000000000c400c40000000000c000c00000000000c000800000000000b300b30000000000
  | 4 => 0xff00000000000000fd00fd0000000000fc00fc0000000000fa00fa0000000000fa00c80000000000f800f80000000000f500f50000000000f300f30000000000f000f00000000000f000c00000000000f000a00000000000f000800000000000f000500000000000ee00ee0000000000ec00ec0000000000ea00ea0000000000
  | 5 => 0xff00dd0000000000ff00cc0000000000ff00c80000000000ff00c00000000000ff00aa0000000000ff00a80000000000ff00a00000000000ff00880000000000ff00800000000000ff005f0000000000ff00550000000000ff00330000000000ff00300000000000ff000f0000000000ff000c0000000000ff00080000000000
  | 6 => 0xff00fc0000000000ff00f80000000000ff00f50000000000ff00f00000000000ff00ec0000000000ff00e00000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x70013300f00000000000000070013300f00000000000000070013300f434f2217b31f434f2217b31f434f2217b31f00070013300f00070013300f00070013300f00070013300f00070013300f00070013300f00070013300f00070013300f
  | 1 => 0x4b051084c4004b7511b7c4f04b051084c4000070013300f00070013300f00070013300f00070013300f00070013300f00070013300f00000000000000070013300f00000000000000070013300f00070013300f00070013300f00070013300f
  | 2 => 0xfb4faef7b3bffb48aee483b0fb48aee483b0fb48aee483b0fb4faef7b3bffb48aee483b0fb4faef7b3bffb48aee483b0fb48aee483b0fb48aee483b004b7511b7c4f04b7511b7c4f04b051084c4004b051084c4004b7511b7c4f04b7511b7c4f
  | 3 => 0xfff8ffeccff0fffffffffffffff8ffeccff0fff8ffeccff0fff8ffeccff0fffffffffffffff8ffeccff0fff8ffeccff0fff8ffeccff0fff8ffeccff0bcb0dde84ce0fff8ffeccff0fff8ffeccff0fff8ffeccff0fff8ffeccff0fb4faef7b3bf
  | 4 => 0xbcb0dde84ce0fff8ffeccff0fff8ffeccff0fffffffffffffff8ffeccff0fff8ffeccff0fff8ffeccff0fffffffffffffff8ffeccff0fff8ffeccff0fff8ffeccff0fff8ffeccff0bcb0dde84ce0fffffffffffffff8ffeccff0ffffffffffff
  | 5 => 0xfff8ffeccff0fff8ffeccff0fff8ffeccff0fff8ffeccff0fffffffffffffff8ffeccff0fff8ffeccff0fff8ffeccff0fff8ffeccff0bcb7ddfb7cefbcb0dde84ce0bcb7ddfb7cefbcb0dde84ce0bcb7ddfb7cefbcb0dde84ce0bcb0dde84ce0
  | 6 => 0xfff8ffeccff0fff8ffeccff0fff8ffeccff0fff8ffeccff0fff8ffeccff0fff8ffeccff0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x207930fc20d3205130dc20d20038006c20930010004c2092d62840220009ae943f51071e08940f41071620943c500716ae943f51071eae843f11070c08840f010704ae143751051a081407410512008008000204a6103050001a001000400012
  | 1 => 0xff47f7930d48207d34fc25d3205534dc25d2fffbfbfffaffffebfbb3da6dffaeff33df2ddfaacb23da2d51aac822da2509aa8b21da2509828b01da2400a80820d22500800800d224ff7bf3ff28dbdf2ac3230809f67970fe20db507940ee20d3
  | 2 => 0xb8086cf2b700a8082cf2a50038006cf0b30090084cf2b600a80820d22500800800d224f67970fe20db0010004c20920000000c2080000000000000ffffffffffffffefffb3df6d516bc0a2d861ffc7ff93df6cff7ff7ff2ddb093e876d2d93
  | 3 => 0x840c00d724ff7ff7ff2ddbff57f7df2ddaff47f7930d48090687010d00f67d74fe25db205534dc25d20045048c25c0005100cc20d20041008c20c02045349c25c00014044c2592204534900540000404000500000000000000dfaacb23da2d
  | 4 => 0x516bc0aef8e1ffd7ffdffffe29d7bfddfff609be8f6dffb7013e846cfdb309968f4dffb6ffc7ff93df6cdfaecf23df2d09868f01df2401068400dd2001828800da2401028000d82009068701dd2020fd3cfcf7f720d53cdcf7f600bc0c6cf7b7
  | 5 => 0xff7ff7fffdfb717ff4fefdf3517fc4eefdf3516fc4aefde151fbc8eefaf751fbc8eefaf751ebc8aefae5517bc0eef8f3516bc0aef8e1ff7ff7fffdfbff6ff7bffde9dfebcbaffaed59ebcbaffae5f77bf0fef8fb717bf0fef8f3517bc0eef8f3
  | 6 => 0x79fffffffff759ffcfeffff7ffefffbfffed59efcfafffe571fffcfefff751efccaeffe5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x284000009101000244000008102000204040006102000184040006100000144080004101000084080002101000084000000002000000040000000
  | 1 => 0x9010804200620108014804200220106008804100220100134408004910200124404004910000120408004810100038408000d10200030408000a101
  | 2 => 0x50024809340d2024d00880530092014912080924482011113080838062020e01080438022020d02880828062020a01880428042010a0088082802201
  | 3 => 0x34404202d100880b40092028d0088063005201
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 102 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 6 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 102 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 102 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 102 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 102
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
  | 3 => 4
  | 4 => 125
  | 5 => 272
  | 6 => 59
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8aee005f69bc94fd3b9facef026159dd
  | 4, 0 => 0x52a1294e5216bc3c515245f1511982d54f0bc6aa4c519b314a1ba68e496b16de49068521484918c04651aa4245efc8f8452dfa1a418a61753f84d3103f1d045a3d2c7d663bdc1ad93843917935d08b7e355d0387349c213b344a450532d3b1d1304aa6622fcf98932f1f5c922eabd49b2dcb2db32978302628c64277276c9dd2254f817824f50390230a531a22cd653322c7013a1e8276771c8b3bc81ba9b2951ba3244f1b6660b51a5746e318279cc7165d6f5615f0fff1152a9b431520e9b7130b9a330fd5e9730f41b21c0e0721400d4a0fe70cfa3a380cb12f600ab50bda0aa940230890833007662f1c0712685506490b4c0435f4880216f37801045c33
  | 4, 1 => 0xfd84c59cf66cd898e5f3e15ddd526df4d97f93a5d7730cafd6d356a2cfeef446ce8cb266c5769080be3db05fbd5c1fb8bb9df88cb7a3f15eb5ac8b13ae08d223aa3518ada8b2a3d8a61ec847a254a2f09ebdcb229bf659199a43748998391bf396f24fa88e35b95d8c68e032865f608683fe4fc883c7c33b82e9b7f67f49812d7d7f38767ccab7207cb7d43b75d2dc5c74c30a8b74ba7ee17309a90d6cc4187d6cb993676ca40d116c8a91bb6bd8a40c6aa95af16861e30d676f64f865d962cf61cda0c9613ba891602ba4f85f9d9d5d5d7e9c4d5c41d88c5ae9442f59739a9558c7eb2857d00c5a569b00db53dfee1352e84b08
  | 5, 0 => 0x26d37a50260f1b8724b8e8492407b2f623f295bf233fb96322e159e022985a882146b99920bdd2d720741c54205e9db8200c7e6e1f0c9e891c8b3bc81c7be81c1bcb9f391ba9b2951b1da4801b19d4061b0330bc1958cb43168dca7c16498d9516199e671605d2a215cab930158c994e152a9b431385a5ba10a14ffe102027ad0f985ea90f7f75990f5d83970e4462280de734cb0d6945600c350c810c1c03390ba7c11f0b8830190b6b8abb0ae16e950ab50bda0a21511908ce46ad084ce3db08367c2e08196a1a0732b60b0678e6ae05bad21e05246d2904d9363104ccfa350435f48803c20461023e250b021746dc01a2d8f00190a9d80105c5df00411d48
  | 5, 1 => 0x549f574b53839504515245f15100bbf25033ad884ce509f64cc83ba54c1ee7cf4a2aeec349143c0946ae244c46a2cf764538bc0244c027084496d394445472fa421b298440f8383b40b36f3d3e9eaca03e81df033bce1b0e3b7c3ed83b2a41143aef92953a8a5b2f39729c2339704aa23873e885381f954e37fd2fd437e09225370973e036cb69a536678b723614402a355d038734fd2786344f23d73442529f3438bfb1340b43dd32f384d132dbc578322cd4de31637a7e30aa29f9306029ce3038c2b82f7601bb2eabd49b2cfa57ab2ce4d1c62cc04a732c2748002b58c7152ab8e1e22a321a0229f8fb0d294989742941b6f027aa830e2799d182272cec02
  | 5, 2 => 0x86208ab785bd982285b7f53e8599c2d784f74598840f02f383a5701982dad053814f649b7fbc7fb47e5a6fd57db263df7c80d13e7bdec5c57bd34c427a460e7f7a3ba2e079f8510077e390f175cfa252759c5bab74a6a3277489a9b473bc8b8e72cc805b72062dd171df9fec7181473c6f0650296d0b5ca26bf54a286bb9bbb36b2382666ae71e6e6aaf35ef6a6699ed682d152367d24332679cb556679c810d674dbb2567412e066707393966efd8ee661cb4af65d962cf657632d66575398b64d5164d64301e9d641a93d0628299f761532be05f9d9d5d5e7a06405e47eea65d7e9c4d5d796d555d315a9f5cf852ad5ccf7d66580d166357c8d75455fb3233
  | 5, 3 => 0xe0149603d9957eb1d8d116dcd69845e4d4899ec9d2e44fc5d29216a1cfe5aa38cdc77924cd47165dcc79cc55cc478408cbf5a7d2c9834134c96692e6c8acef5dc5e85fd7c5769080c30429e2c1935f74c11d411fc03079ccbe85c913bd53870fba9e29cdba4ba773b95c8827b71415cdb5602ab8b2dcb953b27f8bf6b094fe7baee11366aecbca1dae08d223acced359aa31c9c0a8a624aba84cb2cba8087958a59e1d0aa59415a6a1ad37a8a04690f59fe1defb9f8e742f9ec50fba9ebdcb229d2ed8b09a53a1f699e43700993064b3992fd4cc981e7445968e69f29630ec7993e5646f9364d8a991271f648e7478e88e3098ee8afba7d48827f34887c349fc
  | 5, 4 => 0xff3a541ffe9b0381fd84c59cf937ae76f81bec2ff198954eeb08be14e99841c3e92f2abfe5ed27b4e472efc7e4284e77e3fcfdfee16636f2e11f9e13e0667239
  | 6, 0 => 0xfd84c59cdb4052b9c7216488c30429e2bb9df88cb9b185c9b400cd2cb094fe7baf981dd5ae087609a84cb2cba74c7bdca59297989fe1defb99e987d88fa0006a8e93358f812a4ad377e390f177334c8d73bc8b8e7337c66f70821da16d0b5ca26bb9bbb36b4370636ae71e6e661cb4af657632d65f9d9d5d4f3f8e664a2aeec3491c15b7486e1208482a320e47127302447a362641bce31c406144163e81df033a1ebc8d381f954e36864819360181e7344f23d7340b43dd306029ce2e9b5091293f0bf027a493eb2791e425216576401ca2a8651b4a0ad01605d2a212df370011a3b3cd0ce6dfdd07a50b4b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x78670d
  | 4, 0 => 0x10300da5042020d0c03cdb2ac4f20302082a58d0f080834334eb10204be8c2388040129624d58d04d1a688b1a018510f
  | 4, 1 => 0x12104aa302b00dccd0726c104618b18474d1169c912358b5a459c201aa02035a134bd1b9482c0081356b4319a5ae
  | 5, 0 => 0x34004000096c324100001c1890000c00000192c128020b00400443010024310910b04640e2d612210f140417200001
  | 5, 1 => 0xb4100000024310300320642c10800f10410020f2cb0001010cb6c00041c604030100000e0d00045832c8000003254343
  | 5, 2 => 0x1010042c40900b40f3440001082cd0448050410005123c41015c35940401813434d001001802754200604e200b0b180
  | 5, 3 => 0x1041000442c62cb5c410f18400400011711410310f24480028f0602c600b00619f4442c4200004b000041010030c90c3
  | 5, 4 => 0x5044ad101003803583040044
  | 6, 0 => 0x110100110400b10000104138000b0002c004400104008e10000000400010e006000000000006181001380380
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_302 roots_302 5 s ws hint
  | 1 => checkCutEntry dom_616 roots_616 6 s ws hint
  | 2 => checkCutEntry dom_632 roots_632 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_633 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_302 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_616 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_632 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_633 == dom_633) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_633 goalM u ys) : RunD dom_633 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_633 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 114 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 114 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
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
private theorem z5_216 : ∀ i, 216 ≤ i → i < 234 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 216 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 234 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 z5_144) (range_split z5_168 (range_split z5_192 z5_216))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 59 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 59 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 5 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 0 = true)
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
def RootG (s : Nat) := ((roots_633.map (· &&& dom_633)).sublists.all
  (rootCheck dom_633 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_633 roots_633 goal_633 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_633

theorem low_633 : Lower dom_633 roots_633 goal_633 8 := S_633.noCircuit

def dom_634 : Nat := 0xffffffffffffffff
def goal_634 : Nat := 0x3f3f7d5d33332000
def roots_634 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_634 : Lower dom_634 roots_634 goal_634 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 5, 13)] (by decide +kernel) (by decide +kernel) low_619

def dom_637 : Nat := 0xffff0000ffff
def goal_637 : Nat := 0x7d5d00002000
def roots_637 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_637 : Lower dom_637 roots_637 goal_637 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 5, 13)] (by decide +kernel) (by decide +kernel) low_618

def dom_656 : Nat := 0xffffffff00000000
def goal_656 : Nat := 0x3f3f7d5d00000000
def roots_656 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_656 : Lower dom_656 roots_656 goal_656 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000, 37, 45)] (by decide +kernel) (by decide +kernel) low_633

def dom_657 : Nat := 0xffffffffffffffff
def goal_657 : Nat := 0x3f3f7d5d33332000
def roots_657 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_657
def pairsG : List (Nat × Nat) := [(4, 20), (18, 50), (8, 40), (19, 51), (33, 49), (0, 32), (33, 35), (5, 21), (41, 57), (12, 28), (41, 43), (27, 59), (10, 42), (4, 36), (5, 13), (37, 45), (9, 25), (14, 46), (0, 16), (12, 13), (3, 35), (8, 24), (2, 34), (37, 53), (12, 44), (11, 43), (6, 38), (26, 58), (1, 17), (9, 13), (41, 45), (54, 52), (41, 40), (47, 43), (15, 13), (63, 61), (23, 21), (55, 53), (62, 58), (39, 35), (26, 24), (37, 36), (63, 59), (19, 17), (47, 46), (30, 28), (54, 50), (31, 29), (47, 45), (62, 46), (18, 16), (39, 38), (27, 25), (22, 20), (62, 60), (33, 32), (55, 51), (54, 38), (12, 29), (0, 36), (26, 59), (3, 51), (10, 46), (4, 38), (9, 45), (2, 50), (8, 13), (12, 60), (33, 53), (8, 44), (4, 28), (2, 38), (12, 46), (33, 57), (5, 53), (0, 24), (9, 29), (41, 61), (2, 42), (8, 25), (33, 43), (19, 59), (12, 45), (0, 20), (18, 51), (11, 59), (8, 56), (6, 46), (9, 43), (1, 25), (0, 34), (4, 13), (5, 45), (8, 42), (33, 51), (10, 43), (9, 57), (0, 48), (4, 44), (1, 21), (8, 28), (18, 58), (0, 17), (3, 43), (4, 21), (1, 35), (41, 59), (10, 58), (0, 40), (4, 52), (5, 29), (37, 61), (2, 35), (1, 49), (1, 13), (33, 45), (12, 20), (23, 53), (26, 50), (22, 21), (37, 38), (11, 42), (7, 35), (41, 13), (33, 40), (62, 61), (26, 28), (2, 32)]
def r1sG : List Nat := [0x4, 0x12, 0x8, 0x13, 0x21, 0x0, 0x21, 0x5, 0x29, 0xc, 0x29, 0x1b, 0xa, 0x4, 0x5, 0x25, 0x9, 0xe, 0x0, 0xc, 0x3, 0x8, 0x2, 0x25, 0xc, 0xb, 0x6, 0x1a, 0x1, 0x9, 0x29, 0x36, 0x29, 0x2f, 0xf, 0x3f, 0x17, 0x37, 0x3e, 0x27, 0x1a, 0x25, 0x3f, 0x13, 0x2f, 0x1e, 0x36, 0x1f, 0x2f, 0x3e, 0x12, 0x27, 0x1b, 0x16, 0x3e, 0x21, 0x37, 0x36, 0xc, 0x0, 0x1a, 0x3, 0xa, 0x4, 0x9, 0x2, 0x8, 0xc, 0x21, 0x8, 0x4, 0x2, 0xc, 0x21, 0x5, 0x0, 0x9, 0x29, 0x2, 0x8, 0x21, 0x13, 0xc, 0x0, 0x12, 0xb, 0x8, 0x6, 0x9, 0x1, 0x0, 0x4, 0x5, 0x8, 0x21, 0xa, 0x9, 0x0, 0x4, 0x1, 0x8, 0x12, 0x0, 0x3, 0x4, 0x1, 0x29, 0xa, 0x0, 0x4, 0x5, 0x25, 0x2, 0x1, 0x1, 0x21, 0xc, 0x17, 0x1a, 0x16, 0x25, 0xb, 0x7, 0x29, 0x21, 0x3e, 0x1a, 0x2]
def r2sG : List Nat := [0x14, 0x32, 0x28, 0x33, 0x31, 0x20, 0x23, 0x15, 0x39, 0x1c, 0x2b, 0x3b, 0x2a, 0x24, 0xd, 0x2d, 0x19, 0x2e, 0x10, 0xd, 0x23, 0x18, 0x22, 0x35, 0x2c, 0x2b, 0x26, 0x3a, 0x11, 0xd, 0x2d, 0x34, 0x28, 0x2b, 0xd, 0x3d, 0x15, 0x35, 0x3a, 0x23, 0x18, 0x24, 0x3b, 0x11, 0x2e, 0x1c, 0x32, 0x1d, 0x2d, 0x2e, 0x10, 0x26, 0x19, 0x14, 0x3c, 0x20, 0x33, 0x26, 0x1d, 0x24, 0x3b, 0x33, 0x2e, 0x26, 0x2d, 0x32, 0xd, 0x3c, 0x35, 0x2c, 0x1c, 0x26, 0x2e, 0x39, 0x35, 0x18, 0x1d, 0x3d, 0x2a, 0x19, 0x2b, 0x3b, 0x2d, 0x14, 0x33, 0x3b, 0x38, 0x2e, 0x2b, 0x19, 0x22, 0xd, 0x2d, 0x2a, 0x33, 0x2b, 0x39, 0x30, 0x2c, 0x15, 0x1c, 0x3a, 0x11, 0x2b, 0x15, 0x23, 0x3b, 0x3a, 0x28, 0x34, 0x1d, 0x3d, 0x23, 0x31, 0xd, 0x2d, 0x14, 0x35, 0x32, 0x15, 0x26, 0x2a, 0x23, 0xd, 0x28, 0x3d, 0x1c, 0x20]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xf0f0f0d0d0d, 0x1f1f1f0d0d0d, 0x2f2f2f0d0d0d]
def goalM : Nat := goal_657 &&& dom_657
def NN : Nat → Nat
  | 5 => 5
  | 6 => 57
  | 7 => 74
  | 8 => 39
  | 9 => 9
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc398ea8c8677a9c782b50f4b490a25db0170937a
  | 6, 0 => 0xf6d213e0f30edf8debf03069e46f7c0cdcdc2181d71e2c7dd697a42ec6cedc55c2a4d524bc974a8fb91e10f8b24618d9ab168a5ba6428ec8a5e6e473a0553c3a9cfab2859946838f907ddaa789ad9b908879d4b7833bb76a82102af5810ed0cf7cee1cf67bbdf0237b3832d67606508b746e6feb74678ea16df501ba6ba5c70366a8b8e865817cdf59fca7f65016034c4a00eacc41bc43433d6089e8356ab15132c3e64d2f9ad2e528f36e85284ce7e32654197d24be069d1c87730916bb136512aa2150123e5a5e110998460cd96cab0975b17605234a3904a68543041b5ae103e9545e
  | 7, 0 => 0xd9226d42d3ef151ad24abebbcb938cc8caaa6746c9abfb08c63b6dfdc5ce3c97c4f09b0fbc9b2ea7b661d4a0b62fce1db1dd3b33b0ad0e60b0499080a6360ff6a214873f9feba4889b3cd8b896d2302a96b5f5cb939c81438f229b408b5058e2887d1ef58864a7b7885bec3380240ebf7cf9986b7814b6567304f2e971b0ff4471a4f8a46b648ab76a81fb6d676ae4a963f75df35a85e437548235c25431bf13529bb5f94f88446d465f94303c5fea2a35282e4f3456a4b433fcfc5c33c372a42f59ab6f2f3496b52e0469e22dc3a2552b82d9ac254b6ca81e4d301b1863ed8717c7f69e1765f31f163dd7b215ef00860f51ae2d0667ead805e4af2401d5f4bc
  | 7, 1 => 0xfcef1659fad74509f6b5bc52f0d93716eea663e9e1560784e10c9b80df0fbfd0de49bf18dab8765c
  | 8, 0 => 0xec58a0dbe643761be1f09bdde1a0252ee00a1c14cd52d7cdc9ac6cdec8357a45c0d8a1d6bdf9dc12b3a2f845af359018ad1dbec8a8fc3611a837e8f9a4a77657a31fb0d59353153f92a935379244de838d4f66ca8c0b847c7dda068776abcfae679e3ab85f01c3325901f2e3376a4f69326a887e3092a0e228f2496d220a9a9b21f40ce019e4b47719b15e681579d6e912fd05a506c8af810460bdd0
  | 9, 0 => 0xd43a869fc7c050a8b749d50a9437159c62a89ff744efaef6448b58423e51fe3b0b486ca2
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 52
  | 9 => 46
  | 10 => 40
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0x3985e4855e6f85d4979db57d25e779e0796f85e4805
  | 6, 0 => 0xe6d81e2436e6fb207d46e6f8607926e73b2981e6e6fa6078c6e6f81e2896e6f9237de6e6da5e4836e667de4856e6f96078d6e729e681e6e76bdf7926e6fa607886bde7122406e6fb295126beda5e5526
  | 6, 1 => 0xe6f9617926bed5122406e78bd44896e699944856e6f81f7876e77ca981e6e76be95126e699a07836e6f95e4896e6fa265126be67de4806e70bed4896e72b2981e6e6d5122456e74bde4896e6f86078a6
  | 6, 2 => 0xe6fb944896e72a667926be99944806e75be67d26e6fb5f78b6e70be681f6e6f99f5126e6981e0c26e6681f5056e76be07d46e6f75c4896e6faa078a6e6f5122466e72b5e4896e70be99926039be17925
  | 6, 3 => 0xe72ae981e6e6f5124496e6da600c16e6fae97926e6fa627926be681f5006e6fa605076e5e7122456e6da607846
  | 7, 0 => 0x39beca5e4980039be181e5039be58607980e6fa665126e6f81e71225f9be981e44f7039bde49125b9be999e48f7039be581e2580e72b697926e6fa6079141f9beda5e5927e72b6079925f9be981e7137e6fb6481f79c0e6fa607876
  | 7, 1 => 0xe6fb2981e6dc0e72a6681e6e6fa6281f79f9beda5f5127e6fa5e49141c0e6fb647de6e6fb5f79a49c0e6fb207de6039be681f51b9be992381e7e72a6681e65f9beda544907e6fb2981e1dc0e72b607896e6fa6679949f9be98144917
  | 7, 2 => 0xe6fb6051225f9b6981e6437e6fb6079725f9be996181e7039beba6079b9bed81e3c97039be98a079b9cada607837e6fa6581f79c0e6fa544916e6fb6979239c0e6f79c4896e6fb698144df9be981e7107e6fa5e4913df9beba607997
  | 7, 3 => 0xe6fa6681449f9cada6781e7e6fa6681e5dc0e6f99f7926e6fa6681e3df9be07924497e6fb696923df9be979c4907039b6981e0db9beca607997039beca605180beda607956039be981e29b9be996078a7039c6da6079b9be99607927
  | 7, 4 => 0xe6fb5e65225c0e6fa657926039bed51225b9be97de7127e6fb6981441f9bed7923c97e6fb6991e49f9beda6078b7e6fa5e69245f9beca607927
  | 8, 0 => 0x39beda5e48f7039beda5e4907039be981e4917000e6fa667926039beda605127000e6f81e7096039beda607977039beda6078f7e6fb6981e48f8000e6fb5e4896039beda607907039beda607d47000e6fa5e7126e6fb6981e4908039bed81f79a7039be99a07927
  | 8, 1 => 0x39beda607967039be981e7127e6fb6992079a8000e6fa5e4916039bed81e6497000e6fa6581e6000e6fb605096039beda607937039cada607997039be981f79c7039beda6481e7039beda5f7927039beda5e6527e6fb6981e6928000e6fb695126000e6f9a07de6
  | 8, 2 => 0x39beda607987039be99a07997039beda5e6927000e6fb2981e6000e6fa668146039bed81e4897000e72b6981e6
  | 9, 0 => 0xe6fb607896039be981e7180e6fb697926e6fb6981e69f9beda607927e6fb6981f79f9beda607997039beda605180e6fa6681e6
  | 10, 0 => 0xe6fb6981e6
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x222222222222222220202020202020201f3f1f3f1f3f1f3f153f153f153f153f131313131313131311331133113311330f0f0f0f0f0f0f0f0777077707770777033303330333033300ff00ff00ff00ff0000ffff0000ffff00007f7f00007f7f00007777000077770000770000007700000022220000222200000000ffffffff
  | 1 => 0xc0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaa00000000aa00aa00aa00aa00a888a888a888a888a0a0a0a0a0a0a0a08888888888888888808080808080808077777777777777775f5f5f5f5f5f5f5f5f5f5f5f0000000055555555555555553f3f3f3f3f3f3f3f333333333333333333003300330033003030303030303030
  | 2 => 0xffff0000ffff0000ffccffccffccffccff00ff00ff00ff00fcccfcccfcccfcccf888f888f888f888f1f3f1f3f1f3f1f3f0f0f0f0f0f0f0f0f0f0f0f000000000f0f08080f0f08080f000f000f000f000eecceecceecceeccececececececececec00ec00ec00ec00eac0eac0eac0eac0e0c0e0c0e0c0e0c0cccccccccccccccc
  | 3 => 0xffffffff00000000ffffff00ffffff00fffff888fffff888fffff000fffff000ffffaaaaffffaaaaffffaa00ffffaa00ffffa888ffffa888ffff8888ffff8888ffff8080ffff8080ffff5555ffff5555
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x190ec60953013611008002017081c5d00100c00010000400000002000080c080db5fffffff7ffffffc940b017bfdffffd15ffbfefe5fcffefc840b0019fcf2ff181e375f6f4dbb7d8c800001712d2775111ef35e7e4d8f7c8c80020011ace2f5da4f1efbe77bfab7789409017a751d7ed9cfff7fffd9fef7daa44301fce5f5f7190ef75f7f49be758880020170a5e5f595aff3ee5e9b4ed2abac4ab094d4e0fb9f1fffdfffedffffec89128777fff7f59b1fffdfffedffffec80020177fff7f5991fff5fffcdffffcc80020175eff7f508100c11a144b12d44000001612b1704190ec60953013611008002017081c5d0c6f77bffbffeddeffc34a9143f7f7aaf
  | 1 => 0x24a0000000800000036bf4fe840200001f2ec6895323361121999ebf7291cdd81908840040012210018916ab408085500a000401012030010011940f62010d00062000800022000021199cbe021008080520c00010000400010996be0080c080062000800022000021199cbe021008080420000000000000010994be00000000f9dfff7fffddffffdee66341fdeff7f7fadf3fffeffffbfffef66941ff7f3f7f380804004001221002c24041c0000550e0d13976acdcc9eede6661408d6e3227db5fffffff7ffffffc940b017bfdffff191ef75f7f4dbf7d8c80020171ade7f5081004112144b12d04000001612907040110e10418040548840002000188e281
  | 2 => 0x60e00020001200001376ed788800080aeef10cb1a1f6f1af777ffdffef7b1f0e6a500c11a164b12d5453b54f6b2b1f04e6f108a080b6418a777ffdfe8f5a1a0a2630008000260108255bbcfe031a0a0835bef35e7ecd8f7c8febf6fe95aee2f525b0e10418840548876bf6fe858ae2812100800000000000034b56ea8080800024a0000000000000036bf4fe8000000020100000000401080443b44e010a0200eee10ca181b27083737ffdffee531d0ae7e1c8a090b24482737ffffe8ed2d88a62400800802000005053b54e0a0218002ea0040101a03001037bf4ffe6030d0024a0000000800000036bf4fe84020000e6e108a080b24082737ffdfe8e52180a
  | 3 => 0x390884004001221003cb56ebc08085506af00c31a176b12d5777fd7feb2b1f0e66f000a000360108377ffdfe8b1a0a0a60f00020001601081777fd7e890a0a0a7feec6a95333361133fffffffa91cdda6ae00421013230011377fd7fea010d0a66e000a000320000337ffdfe8a10080a66e000a000320000337ffdfe8a10080a64e0002000120000137ffdfe8800080ae0f13976acdec9eedf76ed788d6e3a2f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x28aec1491a04b6150411883c7089c19028acc108180434150401803c6088c080d6f33fffe77bce7a39f46ff39bf53fffd6f33b7e64584c7a29e46bf199f432ffd012305702488a6808f42b0191252335d0b2315e00480c7808e42b3191a422b596431ee3e773ca0231944dc31a751d7e93f2396b2648ce928abc4b719ce531b790b2314b02488e1008b40b3190a521b585f3234a44180492abac4ab094d420fb9f0d1284bd8541a5ca8b1287675af4649f0d1284bd8541a5ca8b1287675af4649b0c10043c8441a5ca8b1205654af0241a0c10043884412540031005610ad004080c000018040005000100046008c000489441580a0898440434a914302d4281
  | 1 => 0x100000000800180c20a1000040200002cafc7c9db37b61535118cbe7299cdd8242b8681d1372611310104aa42908d58280cc4819b27b2051411840e6209cd002c0dc680d93730053501848e6218cc4828acc108180434150401803c6088c08004010680c13300003100048202100c4800000000000000000000000000000000fbfef97f3eccffffcefffb7dfdeff3b7d7533ef7e7fbcbeafbfe7fc39f773f7f97433ea7e5f343aafbca56c38f523d7ed350383624c849eacaee73418d663227feffffffff7ffe7f3df5effffbfdfffff8bef15f1a4cbe7d0cf5ab3df1ade3b5780cd0151a44ba6d0451a10d6129c30468bce11c180c347d0c61a23ce188e281
  | 2 => 0x60f2ed7b427abe5a3574ed7898a50b9b7f4ddeb5fff7fbeff75bf5cf6f7bdf4e7a0cdcb5bbe7fb6d5453b54f6b2bdf046f4dceb4fdb771eff74bf4ce6f5ade4a6c0dc694d9b7316d7543b48e631ace48f9bef15e18cc3dfdceefbb3df5aee2b569bce11c188c35fdce6bb23ce58ae2812128a004108425b9ca4b1228c582a00060b0e118000834580460a03880800281680cc0141884316d4443b00c610ac2002f4dcea1ffb7f387f71bd4ce6e5bdd4a2fedcfa8fdb77597f70bd4fe6edadcca2a0ccca0b9a771055403944e6a0adc00290cc4819ba7b385d61b940e660bcd00290cc00018843185c60b900c640ac00007410ea0e5b34182f30a54c20e521c4a
  | 3 => 0xb76bbea7f5f767bbfbcb56ebcfd2bd7e7afefdfffbffff7f7577fd7ffbafdf9f6cffefffdbffbf7f7577fdfefbbfcfdb68feed7f5afebf7f7577fd7cf9afcb9b6cffeffbdb7fbe5f3575edfefabdcfdb68feedfbdb7fbe5f3575ed7efaadcf9b6cffeffbdb7fbe5f3575edfefabdcfdb64f3effbc37bbe5a3574edfa9ab50fdb60f2ed7b427abe5a3574ed7898a50b9bf3f2fd7f66fafffafffeff799de73bbf
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1083000000084140000004208000000210300000010808000000840000000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x30808000001441c000000a20c0000005104000000288080000010424000000821000000041070000002083000000104140000008208000000410100000020800000000842400000042100000002107
  | 2 => 0x5083000000284140000012202000000810900000040840000002041c000001020c0000008105000000408200000018424000000c2100000006107000000308300000018414000000c2080000006103
  | 3 => 0x248830000012441000000902120000048108000002408380000120418000009020a00000481020000024080800000344040000018212000000c1080000006083800000284240000014210000000a107
  | 4 => 0x803104800040188180001118410000088c207000042490200002120820000109040a0000848201000040490080002018820000100c40e0000806205000004608480000230420000011820e0000049107
  | 5 => 0xc2410400006120814000301a402000180c2080000c0610380006024804000301041000018082040000c0290380006010820000300441200018022060000c01102000060088040002808402000108c208
  | 6 => 0x14031028000a0108240005008410000280420600014011048000a008820000500440e0002802206000140110280008018824000400c40c00020052070000c461040000623081c000309240e0001849204
  | 7 => 0x24011030000e018818000700440c00034482010001a031030000d0088040006090412000304820800018051048000c0188240005018410000280c20700014031048000a018820000500c40e0002806206
  | 8 => 0x2c2410300016120814000b01a40200058092010002c0410480016020820000b01040c00058042090002c0210400016010818000a8904020005049206000280310480014018820000a00c40c0004806206
  | 9 => 0x900410400048020818002400c4120012006206000900210080048008824002400440c000640620700030269038001812481c000c01440e00060062070002c2490300016124810000b0904120005848208
  | 10 => 0xb00110380055230824002a918410001540c209000aa0610400055028810002a8104120015408208000aa0410300055020810002a01240200150082080009a0310380049018818002480440c0012008209
  | 11 => 0x1280290300094014804004a008412002500420600128011008008c1208240046090410002304820700118031048008c0108240046004412001648c207000b2061038005902881c002c80440e001600a207
  | 12 => 0x1aa02102000d5010804006a80440c0035006209001a8031040009901881c004c09a40e002600620700130029038009800881c004a8084080025404201001280310480094018820004a00c40c0025006204
  | 13 => 0xd22a02184868d5010c18344a00a60c1a1548c3090d0aa4618406855030c24342a8186101a0104d3080c890021808011901081c008a80841200450062010022801102000d801881c006a80840c0035404205
  | 14 => 0x2c918011849648c008c20b206014612590300a3082c818031849640c018c20b20409061259020483082c8102418316009008c04386c89060e1c264063070e0b2461838704d028c1c382680c60e1c0684d307
  | 15 => 0x4e1b202183a7059030c1d382680c60e9c134043074e09a01183a701a134c1d380280c60e981540c3094c0aa0618426005018c18ba0d11860e5d0680c3072c918241849648c120c20b24600c6125923006308
  | 16 => 0x8c80846184c6404028c26320200c61318058083088c02c0418337006028c1db80300460ed9250043066c8282498336404028c19b20200c60cd80180a3096c00c0518436006008c25b0030046109d0188c307
  | 17 => 0x33a0b01060f9d04804307ce00c46183e7006030c1eb2460086135903448301ac81824184d640c120c22b2021186111925004309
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 58 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 26 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 58 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 58 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 58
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
  | 5 => 20
  | 6 => 342
  | 7 => 1069
  | 8 => 454
  | 9 => 39
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xde03c76fdcd40f25dbf82411c5ee1bac881672be8718417a7cee1cf65ff34b5a5c711a8953ce3cfc51afcc684cf644dd386613362f3496b520eea2bb1bbefcd31a043edd162d549a1239c5190f1e9bef
  | 6, 0 => 0x2f4793a92f3496b52ef30b1b2edbc6cb2e0efa5d2d96c7122bee76392bcff8082a0c93072824ee4c26e67f2125e9ba6b256e4f60253f8be523209cee22a5c73d2298398421f40ce0216785192151836f210c0c7620da05f3206772741ccb05551cc996191cb04f9e1bb82f3f1b386c4f1af3c8561909e2ba15b202f51579d6e9145fcffc13d9a24713d54c0a13bf165a13a511c41239c51910b7a2841009465a0ee245570edca9020eb794480e79925f0dd8e3a50d8767750ce71e3b0c7d9f5d0a93f6e20a2fa02e09e1b02109d5b52609ccc86a09ad031a09478fb00918542604c6ba990497111c0460d1da03f6462703ee109003d0236302c6195401602da1
  | 6, 1 => 0x5cb5f81f5c03d4645b92b1105901f2e357e7ebf657498f2856a7eec456626a4f565d0e1a54e5be3153cb00135234f6f95201ae5951ed12b95176962750fb9bcb4f8f7afd4f4cd4aa4d3dcf844ae7884a4973119348953f1b4880c252483b76d6479366b34764352a473a2808441f3ef34407ad6e42b5c935421621a3418eb50d4182129f416ba52840d7902040263a293ee0c64e3e52bf113ccf8b983c6f2adb3c2f9f583ae44b243aab21763a90c4fa3a151ed13a08e1ca39a6d15b38be23863897ecce37c0a60f37baf6a3378df6b3365fb1b7362c9ac13580625634cc070433b4bca6326a887e31d689fc3184fa76314194a1302a901e30176f582fa8afa7
  | 6, 2 => 0x916038c68fcc8e138c1659438c0c45528c0b847c8bd1b40b8bc1dbf88af17d8f8ad2294c89e9259989e008518773cdef8715e23c869eeaa586586b40850b3ff283ba584c83b6f25d81c15c1c81a895d0800c20ff7febe9247f59bb8d7f08b71f7dda06877ccd89ec7c115c5a7638f35e762b1ebd7604790575df644b7595f4fe74bddebb74af3778743066337400cfa1737f0438719a8d1f712304d4703a9e596f5d8f816f25a7ae6ea598d36d1bcc446c802c926b77a53d6a831c5a6a186f6e69904ec968dfc1126685cf8165afae4164f7fdb1640f710863e44ab261725c67610251205fdcd8575fd5f2925fa70c525f33b5d45e72c4345e7128c55da0a86e
  | 6, 3 => 0xc0dc9fccc05fe731bef98f5dbe811ee8bdce1e3abdaca864bd1715c2bb66c804ba508188b8d91b38b8b5e616b880c1e8b7d1f5afb7a1807bb779f916b6169d22b5e3effcb57273e1b3dc21f3b3b70d39b3a2f845b286e066b0e458f6af7bd6bbaf35d473ae392c1bad73dcc7ad1dbec8aa396b70a9f6ce9fa8fc3611a8227a48a555594ca47398a2a3ebee37a3d32e86a2cfa69fa1eb4554a1d60908a1b68454a1848654a130b1cd9fee7d3a9e66262f9cc219079c4a6d229c4424ae9be869a39adc8ca99a03e34599b24a8199a10e5a98ac2811986dda2b985717dc984ce19098025cfd979d905896e49f0995b2cbb094368e629309fd309286a69391d8c534
  | 6, 4 => 0xeeccfbaceeaf667eed12169aecca7015ec89a610ec27a291e9cebccce9a0836be976cfe0e88ca4ebe80a7a51e7d59b1de70bdf4fe695bfefe665298ee66269e0e5bbe33ee2fb0a89e29ada41e1fbfcb7e1d797e1e1a0252ee17979bfe158f24fe104b4a2e00a1c14df1c95eddf0d6eabdf085abbdefb4ffddebbf901ddf6249cdd60c361dd09e7aadc230409dbb204bbdbafd631da8f249fda5a429cd9d67870d8b43597d727d851d60ec28dd5cd68d6d52d5430d2d06c96d1d8ecbad093a9dacf98f47bcf0f754dcead2860cead08eecd092136ccc23d60cbc40a36cb2ccdc8c9ac6cdec873ce59c725d237c50a8a7dc2eefb6cc18d15eac144ed08c120ee7f
  | 6, 5 => 0xff96c174fe0316c1fdd02daefd0ca236fcda9bb3fbee367bfbc607ecfbb0c53ffb33cc5bfa3832f1f9ccd316f98a4695f8c15160f88808c9f805289ff750fe27f74af431f6e8f0b2f1d88a31f1d19305f0ac0238efe7013b
  | 7, 0 => 0xe29a17e0dfbe30b0dde19270dd92acf0dcf006f0dc9e8ab0d9eff2f0d76d0770d6591f70d5877280d2f75e70c46ec010c4321b50c2475d70b5c18b50b486ca20a3b1b5a09d7963e09d73f870956589108eb077108dacad908c8ac2b08754700086df8bb0809415b0801277907cd02e507c9306407a1618d079b3c1307836f6c077bbb35072c37f006f055490694c2350674bcee067338410661f081062fbdac060e7a4f05f0603705cd752d0572107b0554505405293eca0460bdd0045a4ab403b5e1dd039a82b7034547c70331cac602e66e4e02d77836028e4848025c7d0b01770a730162c20b0129179e0123901d00fda5aa00f2d5fc00a25899001528ba
  | 7, 1 => 0x1a1196c91a0b4c3a19e4b477194a9f6818f37d0b18f15dfa18b6ac3c189eabce18917f9417dc6b6817d58bc31769b970175b54e0174575a9172babbb170b3dd316c75507169411ed168d303e163609a3161b607615e1e74715b01190159b56a615653d6815102e5f14f8ce9d14dd730214d4f99914b7c4bd145e7f491449aa16142367031410fe5513fda563139c18fa135c55a71348cadf131968a612e220cf12a3a9781288b046127c7bbc12235216121fb67511f9c97011ed861111c9fc5911a0ba6e119572bc117a2f931174cb2410f3254310a5c3c5108dfb0010523c5210159e750fea5cda0fce2b8b0fb391260ef660410ee047db0ed4fd100e4e69e1
  | 7, 2 => 0x29e516fe298033072929ecdb28f2496d28d62a62289b6973288a2e342880dc40286eb3dd284cca4a284af2c42817f98f27f2521e27dc6ebd27c003a927a2275927887d322726dd472724f3bb2704587a26b4e9aa26a6ede526657c2425dbb90625c57f8825c57df72501288924d5ba0324259ac924103ef62230b3e3221ea2c3218a6456217a002e2171f6aa216c216d213ed2072112506520e577d620d1d0a420c55f871fd910571fb1f52f1f4b78ae1f2f304f1f25c4b81f0363ba1ecad99b1ec054711e8931f11dec40c21d9a85901d1ff9bc1d04b3a81cc996191c9476741bd07d241ba9074c1b6db4001aa4c8e91a939d131a70570a1a63bf4d1a47a042
  | 7, 3 => 0x3924d04338f9f1d038c12eb9388e752d3884f07638742c9e383848433836fda1382a570f38256ec938168c5937d2245c376a4f6936c497c636a23f29369bdf8b364afb8b363bfb2635823129350b331834c6e9b034bde41134aeaf2434ae4d7b34615310342cea9533fa941033be834033b8069c33554a8e3311e29233036e7132dfb21b3296e17b327bd63e327951d13257779d31a0354c313eddd2313a5bab312d716f3099c37130056c842fb4080e2ee6a1a12e8624512e646d4a2db2de7d2da0bfcf2d7fc8f52d7eac952d0af2122cee43b12cd48a3e2cc994be2cba5f7d2c79f1012c1be5ab2c0c001b2aec94a02ac873db2a9ff2af2a20277c2a14a169
  | 7, 4 => 0x4b36c4a04b0b8b664ad05e494ac203d84ab453ea4a88a2ba49fffdd949f006d249d93c2d49969649497e8ab7495a2b5d48a9c42e47860e7e4721384b46f3f1d646e757da464f4da1461dba18460ee11d455b185a453591d244efaef644e4bf2e44b0b53e448b584243a70ae54398ddee4367f0ed43407b15426867e84242e27e42248ab140e2133140c5f53c40811af040557fc240209dbc3f4ff09c3f4c96c93e84c0c53e5416fa3e52bf113e51fe3b3dd5a4303da2a8383d6f2a1f3cea3cd63ce2b7703cbb41983c8d5deb3c7923253c4b96ca3bf4154f3be2f3163bd23dc43bbb8b303b74edce3b6671ed3ac7142a3aab21763aa265f23a1fbb533a12271c
  | 7, 5 => 0x59d0a6fb5949efae594545ac5934a37c58d5100058c2ef5958b2e66a58984a59586653675790c5c85718dfcc57106ce85702d8b156a7ae8256940023567e156a56713ef9565ca1e356590b95563267f6562ecd4155eaa36555073dee54f61d8054bb755d54bb1162548e179a542ddfbf541b76c253db803f5348a834533c80ee530dd69552e2c50b52d5d4c552d4e873520a8f8351ed12b951d54e5150fece0850edadf150ac9fee506c44ca504f23775047ce894fd1c1f34fc5c1644fac91d14ee29ddf4e832a774e5dd13e4e2ee3624dde6b814dd68a124d737d174cf748a54ccb0fb54cb7f0c94ca36c064c9ad3b34c74bef04c73236b4c4a5d044b6d7f20
  | 7, 6 => 0x69bbc14a69904ec969548d2469273a41689eda766875e0af6814c4b168069c5067b7e4df679e3ab8679103a9673424b76722ad0067068df5670425a9667312616658320f6631295866229bb265e9720464f8b160648c9298637bd03b6369b18d62c9b4a062a89ff7627abbdc6218058a61f8cac661c2507a616dfee361413016609ba71060916599608f820d6085a812605c2bfe6059d8f05fe1aeb85f83829a5f01c3325eb338c75eb20b5c5e5f4a065e5e18185e02996d5d5d041a5d4631575cf696be5ce478105c8704475c7fe52f5c6c90535c52e2da5c24a47f5c0aab315be3a0065b230f2f5b10def85aaac4ff5a5fdbb45a0c2c1c59ddfc1859d8d2e5
  | 7, 7 => 0x7786e6957751c4e1773d6e7876f257b576abcfae76a6f117768fb0a3768b98b5761f446875171e557510e7fd74b29c2b748985367480d24773d38fa97394312f7335e4e272d612d272ab5f4f722c32ca71c7dc1671651dd6714b370f713da7fe71155ac470db175f70322b6770254885700bae0e6fdc58a56fcf14bc6fa79ee46f9d17036f658ee36f5d8f816f45fdfc6f43ea976f0af5a66eddc44e6e7696f56e3d1e5c6e2821e66e1977366d6b7b706d25116d6cfc8ce26cdf4af96cb672f96c7da07b6c6b07056c42b8326c11f9fe6ba935146b21f2666ad97ffd6acf1d166ac5ec9f6abc9c646a8904946a831c5a6a4b76f66a10e98469ed981e69bc6b26
  | 7, 8 => 0x855dbbb6853af884852cab0a85006def84f74de5848eec4d845b963e844692f5842a73ea84135e9583f73f8a83f5816783a8b9b68321daed82b6236a82a2ae688280392f822f57ea81df6e3a819c32b280f382ad8095bce6808229ac80739204806943d180355c7f8032d8127fa5a5fd7fa22deb7f7cb5047f6c93bd7f6b0f107efd09c87e5eb0787e4c27237e151cff7de26d157da992dd7d7347877d2b63477cae0eca7ca027e27c9f7e7c7c68d96c7c3f68397b34b5877ae6c1c97ac9b1e87aa4be5f7a831aff7a5ac633798544d4796c4bf6796925c9791cf46e79155614790cff8978de9bf37881e7bc787c20127862d689785978f077ea643e77e16047
  | 7, 9 => 0x9274f2959242763791dc4b2891be741d9178fd249166de7690ec00ed90ea0da290aebef7909038d79061903f90532baf8fd21ec28fd0d55c8f8dfb1b8f2f8aec8f0258728ec2a2c18eb88dab8e9e01be8e9b99728e8e92828e1708828e10beb48d15fa1a8d0756338cf889688ca0bc5b8c76a0dc8c764e5c8c69174d8c542c768c1523f18c0f8f5c8bd60d088ba1dbf28b9bfd9d8b4b26058ac1d3288ab57de38aa2abe88a66c7708a201d6f8a1656d289c130bb896e5210890572ac88e334548818c84187f2956287bae68c87886c4b875e68b8873c288b8737715887224b4c871af66386d5eff6865fd91e86453eb9861943ba85f083e285d0d02a8562cae2
  | 7, 10 => 0xa05b9f69a01eb416a010042b9fe848eb9facc0799f8bf1c29f6861d19f1dec7a9f0ee7459e6e1c509e672afb9e33d4ec9dfc23f69dc2edb29da56a379d6618129d3f16bb9d246afc9cf729b79cdca2109cd5fbe69c6d66999c64a3b89c3a4b459c3773d99bc071759b9f2bfe9b384ec69aa0fbc69a9a44729a5d64aa9a47073599fc4d6d99e4bddd99c9a773993548b09901f2a19843ad9a98025cfd97956ff496e41791960245c695aba284959a514895832927957c05e6957a19a99553881e952c1b2794b46c4994ad7817946f5c0e9454175a9437159c941e11a093d74059939bbdd3938b73e2934eaa999334660a9325f5d892d8030392aa99d49296efa9
  | 7, 11 => 0xb11cca9ab0952fb4afe3351baf9a15f8af7c994caf2022c0aecee521ae7b6264ae7a07f8ae4d2233ae49084eada685f3ad9f5ad4ad74bff1ad642a73acd5d560acbffc7eaca93da6ac203c81ab8eb84aab07cb1faa820f7faa80a2d2aa6baa8baa4d9733aa4ba25eaa402311a9d79e4ca9cb87b4a9b94552a92f6a71a895004da86f31f2a84a90f6a842dda6a7d22a1aa7b877d8a78eb2fba725c93ca71428cda7070867a6f57586a6897ceda6768364a66aaf8fa651d09aa6375980a632cacda5ac90c8a53ecf91a51759b9a50bcd0ba4a77657a4379baba401ef80a39c9fa5a317fe4ba2b8f1d5a1f11f84a1e76600a188a683a144a119a08f5b06a08eef50
  | 7, 12 => 0xc3f04a81c3ac2ab9c35cbd48c353aa7fc2ef53cbc2c4be0cc2845cfcc268443dc22f8126c2172a5fc1739970c14db770c12322c1c11a504dc0d8a1d6bfc6c247bf8c1ae0bf625b31bee92dd6bebcd181be8bdbb2be4a0e8ebd79a5a7bd569d44bd5324bcbd1d9d66bd189bfabd1715c2bcff855bbc81a0b7bbecc5edbbbc2b35bb9cd250bb697c41bb214498bb05258dbade97aebac6ac71ba522d4dba47a138b8db78a7b8c028f6b88fdd93b854f40eb74e163fb749d50ab7029f95b6ecff02b6bae3a2b6b24b4fb6a74b99b5784485b56c967bb52b3f53b518234cb5151766b3ad647fb3821a32b3394fbbb274a0a9b24f2036b23a2f18b1b90588b12c401a
  | 7, 13 => 0xd4dbd18dd43a869fd420b052d3d3e2c2d3c079edd386daf5d37b4c9cd338bdb8d318d5add2b65212d28c47b6d248728ed1cce4d6d1c4f305d1bf0716d1bac628d1a82a75d093a9dad06fa9abd066cbeed062548ed013fd00d00843b7cf6ae6fbcf117f14cf07a581cee27a34ce9158f6ce4ad0efcdedf44fcd52d7cdcce6e03eccaa3dbecc616e21cc581088cc407f03cbdb9e6ecbccbf42cb2ccdc8cac0797bcaa9a3d6ca9016c2ca622ea7ca54dc08ca2bc00ec9f8ee7ac9ef6d5dc8833829c861da35c7fafa89c7c050a8c74cab47c6fe3e7cc69e7be3c640da83c61b1e54c5c673aec552aedfc5409031c53b428bc4cf2a05c4bc0901c484d41dc406c3f6
  | 7, 14 => 0xe46ef794e4386609e432de88e3e3bb63e3cb7435e38f2d78e38439b6e33caf68e32e2284e3247725e31ed1ebe302c354e2a3a791e2436074e23141c6e1fa81cde1790c8fe122408ae107e125e0b0c46fe0918944e04d6edde02e78d6dfc642b4df92eca5df705132df58f5d2df56b2f6de9849e3de7f93e3de14ee6add95649fdd846967dcb9fd54dcae849bdc8e32f7dc530cc6dc2b90bddb8a5ef3db6c2f77dae3a970da2fd49dda0c1472d9ff41f1d9fde2d5d9c9159dd99e0f2ad98f9349d95b6233d95402cdd92cf8e0d8efac19d8857823d80bf947d7e7ef97d7c4859bd6aecd92d6827ea1d5eb2864d565fa6fd5646722d54daf68d51155b6d4f0f799
  | 7, 15 => 0xf4aee1a7f4897dfef46e7fe6f45c9b62f45333b1f42435d0f4081177f3de9898f3c88c5ef3b21ee7f3b076d2f3733036f2c607f3f2c2df91f26d6205f26422c5f260fc98f2198e46f183171ef13dae53f11892a7f0d4937ef0c49457f0a4d2e6f0945cbff074e062f0727816f0296f4defbe885fefa783c3efa703a7eee2b68feed3d7aaeea82b0cee08beccedf34286ed04ae95ec20b13cebed4b1aeb7a28aeeb04f457eaf43111eadc5150ea3b865be9d791d3e9ca7e6be9840b59e92ab2bfe9060583e8f1d507e8c6eb8be89f75b3e84907c3e7eb30e7e7d59b1de7b12b10e78dd143e6eecef1e67043e3e64bad14e6410dcfe61e278fe5f93c5de4a07e89
  | 7, 16 => 0xffaa842fff844943ff57afedff3d1588fe69be24fe236c5afdfd4d15fdf0164bfdd51137fdb3f8dffd9d02e8fd536d0dfd4bdda6fc886b62fc878134fc672ae6fc49288efc47648bfbdd1008fbb45d77fb88fb78fb2e4632fa4dc5dbfa237a67fa1a8c3ef967b20af9611aa0f93554fff92dd199f8e8ddedf895c760f861ac85f8561392f82ca004f82530ccf8071d74f7568747f713d73ff6742f1ff64e272df5fc63e7f5f16f3af5ed84a4f5e05daef4fcd47c
  | 8, 0 => 0x21d460ea218c77bb212bd53220bd10b41feab86f1ec41a3a1eb180c41e5873bd1d42c60e1c91f0b51c02e4e51b9b06e31ae554351a52295d1a4d160f1a44266019edd2a919d77d68196926bf194d07b418b98c201877a3171867ad14180356601703b38d16ff67ae169f5cd9155b070714c25be71444561113b478a21387a9d512cc21d1128177ed126f593f11f546a611c9fc5910eee49c10bcd6ce109989db108a8de80f970d4b0ecd7e060e6b1e3e0e62c7b30de1f81f0b8daa5b0b8bbf6b0aeb16150ad13d330a6ce67f09d73f8709d69a7108a31ba20801277907e641970621f9fe0499b2c104338c78020c3b2301c0cf2f00a44afd002f48270024e540
  | 8, 1 => 0x46e757da45d1eda14488eff64422c4e7440fed9243fdcee443cfd02242a809fe4299a56e424b4c73422b9d8a417604ab412582f03ff1a89f3e9aa6353e0800243da3a9703da141243d084ce73c5cd0913bcc4b8e3aa5adab391c69b5386dc6753860df7e380b1a5e37fc88ca378172433746e7ae369a694336209e1535ef337534bca48e33ac494932ba0bc331c32ec331b30d7c31b188cf314383872ff00c9c2ee5f83b2ea7d59d2ceb381e2b5379482ac299d12aa950482990644b293de185292e66d9292c0d9728f185fd288a2e34276f815f26c74c0624f1d90e2472ac89240e55d523fc0e4423d4986c226d9e5f226bc244225227cd2238b79e2222d264
  | 8, 2 => 0x6bbf6b7e6b58cb236af4746f6aeac5db6a866f276999900369904ec968f8c50e67af13ba6722ad0067108e52664b1a3365f3de3e65e97204655e0be164bb1a686438425e63ff7f4762a89ff761e08fb760c081b760364b425fecffb25faaa4325e6214035dfdbd4f5dd532095db7a25f5cc71c915bffbf115ab5abb15a910ab55a24f22f5a18a3d958bcfd2357854950575dd37856cff38d5619d07f555e780a538b1ad8533d435d532b31af52c6dafb52652dd551f33a3851d26b815164663950429db54f85907a4f1c75a54ed13bb34de5a5bd4ca3de694c8d80f44c50a0f34c42c72c4c2b379c4c102132492a915047c09368477294e64749554c470ecdb2
  | 8, 3 => 0x92427637919d2cb590dec3a28fcae3268f9730f68f66a91b8f0252678ed4acb68cb80d3c8cac4f718c53b6888b9a7c8c8b3625d88ac1d328895dd9a18911bc2488c8f86088a3b6dc87aae0e187a84624861a5c81857f3777855c728484fccbd184d2c17584135e9584013fe78397492683490ab0825a76bf824ebd768128f3f380346e0e7f82a65d7f2d59fd7f1e4fa97e86f8c27e1339017d2b63477d06f33a7c40e7c27c1b05047bdc910e7ae9648878e4f5a278d7caf17799289e778709f0770282c0764d3db575f2a47875a3370775910ad374cad6bb74aebdfc73ba132f72675a3b71e3fb2171a8d4f071801e4470e422b06f9675c96f321f156ee55b73
  | 8, 4 => 0xb1838f47aff87daeafe37ca7af99e6ccadf473f8ada97aa9ad1f9a1cac6105fdaba7945fab8e1314ab7128a0aabb0592aa7319c3aa70fe3da99d0106a9536d8da7de7870a7434e3ba70cc526a6cff7bda64e8b36a6251257a5095950a4b3dbc4a4aa9c84a2bb5a21a2729855a26835d3a203df1fa1ea2ffda1a94993a185d949a04f388ba039bc459f9b20929f36c9de9dc0a26d9d3b975e9d22cb0f9c82001a9c08a19f9bea8a5f9bca85189ba44aeb9b87d20b9b4c7f429b384ec69b237b579b0d654a9ae5ef729a31aaa69a1c14dc99f9d8c3977c745d97181da996ccd29d967edfc89679584795a70165956af0e49542aab194ea21509492ddb293bf864e
  | 8, 5 => 0xd747a248d7000549d519e096d4b4a79ed48d31c6d45050ead428db12d358ca24d175aa0ed149dd79d111535ad0bc3a17cedaf033ceca0d03ce16f6e3cdef810bcd9702facb884e68cad7f953cab0ad57c972257ac90dcec6c7b80108c7abb727c753aa54c69023d5c613a061c5e292b9c5af49adc58557c3c440432fc3dbec7bc2d474bfc1645d2cc1522335c11b76cfc0edcc81c0701b3dc0425ccac02126d4bfa320febf75efa6bda29274bd541193bb318130bb214498bb0f25eabab4727abaa031c9ba322c81ba2b822db9c192a0b940c30cb8db3bf4b836d9f6b7ba7b55b6e02c80b5e0fc76b5bdd37bb535655eb3bd8432b35ff266b275c1e6b19e29ac
  | 8, 6 => 0xfdf4a2a0fdb187fafbadfa39fba0a51cf7af6be0f78cfa2ef77c0b91f4c886ecf4b6683ef4643038f452118af303e5cdf2dc4118f29f8f19f29bf981f26d989ff267177bf24622c7f1de1c4af1dccc71f1af9c79f179c596f13196a3efe921f7efb5a3deef30b695ef2e9b0feee28738ee9b0dd6ee296cd5ee18b783edbb678dedacebacec663512eb500845eb406b8feacf38b1eacb6a35ea5d0618e9e3dfc4e891754ae72b167be6c3db03e6a7cccfe604fcffe4ee680be4386609e3cc9162e1f93430e0aae709df1b03fddf0b1436dec06ac0deae0fc1ddb2f137dd44ebefdc5b1b28dbff73e2dae1e332da8a437ada5e734eda067d68d9f67adfd992242b
  | 8, 7 => 0xff89d50dff257e59ff123350ff118974fee14d72feb99d2a
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e8e0e302e5f2c308c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b40748eeb158ad0fb03b1c5fa4234630a0e187958ff96af68f8b65ae8302b3d677cbd18269904ec95d017f514e31041e49134c5c46d957713ef2c9303d084ce73ba45360358f846f2f71dd06242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x68c51b0803f445ec2073345cc7f83bf8f6cd55151ba7d
  | 6, 0 => 0x28bf9ee216e3e17ed43821446ce07c611af82a1c54ced25b51ce9c8b379cf1567909c45b6a1b5f0028980d98390cbc1eece88bde04f81ca95f4bb843b8705d833ddd6a5532dd4ac5
  | 6, 1 => 0x2f355e26269b904c224d9487c0d67951bcc4111f0a8506fbb9b68702969260e2242cb0cc753f6327c2c38e1106023be128d293a1f2f8790854af86d0161710791d124487dc2d4c5e
  | 6, 2 => 0x6ca920c0a2286404d46f085ee2e43a31b8ce53211eed06dafdd6325c3b21711843c1ee7a513ddf0921140c90058bc1624a6492162c0503925f0f881ba588031c3a94a5237bb198a5
  | 6, 3 => 0x832edeeff01b462eda1cc38a270111b470430614de2f8693e0265e67bd408b37e974d2be33a1e0a99820e1cad0303a0a62302bb5e70d791811af48994c72f87f43c010c7bbdcba44
  | 6, 4 => 0x71400afd2d1e9eef36c8b8187073981e44b10301de312f2d118db3e1310aa574bdc0c3888b01ef0180925d4e7799499f1237c48330a23c05f80b6f1cd77006b3eca68e8abc1ee47
  | 6, 5 => 0x440281bba180350809f1065335dc2d929015d85670088010f
  | 7, 0 => 0x3308932ae1389d72260fa08a83e5a970a841659dcc8213b120c6822aab4ae755587d0a5c2507d96733413408cb2e18c722305888c4bb558840881660d808ba3910c3e756ab307068
  | 7, 1 => 0x11015900d002b972722a15152685aa6d3a772780548ac3808836af399d90e000020c12226889ce463072e83e21539c96cab55a70ea691f1385cd1558d4aaa043ae44e7745a2842cb
  | 7, 2 => 0x52b1aa940016546910a9a15a9d0c8d8a879479ada23f26b443e77408156e1f28019782239a0d5cd1549546e1268a9c061f4e30cec4e04b089a01192780a722314c0c22350006c36
  | 7, 3 => 0x43118d47931ae55a370cb301689228249ab95b814d01c11a3cd00610ab442233713400a40f935060f42ab0162e68add9825089b0c69b5cb04d6752802c129110820742e5cb04d09c
  | 7, 4 => 0x5818da2c0068506c215d18c42256622584b23082d86d53b098760034060a8d165b001663563006e0d1282c123665a1c00100fadc9c2255a990200569dcb8463602ce00307000a802
  | 7, 5 => 0x1a33ce6a71c1a804b73c02c0a680aab400cb4a8883ed1411a83e4d44b1c3e4310a701cb905888040e44150e6210a81850cc10b44b863290216ed53b08d3e193b22ce021002dc7c0b
  | 7, 6 => 0x3b81caa2339088365c55b2014272282ca6663902d5cd20a2d576cb3b09174260a0e48c6510b2d84b7252e9145369355527644ab9723116aace0c95a850b8011bae80206362acb870
  | 7, 7 => 0x48210e384a2b804212e1b16a22021c95a825d2a0a45f2b2b5743f04af43e5c2f9989a0d4102c0a2239884d06565a091e200492986752a1c1845c5e020e6775b001a2222780c1a70
  | 7, 8 => 0x5d2dc06763a8841a190c9a43e221087c8c78558e45a0400a98f05f35a0ca86c66154e063241a816460295808a36a918e414008e49a0b118998c36340d95875382f000232ab055c14
  | 7, 9 => 0x3328ecac42ab59878000a0e0b71f935a2460102cda02602b512153ab449aab1080826221b884e0551ba80e24606ab00c550c9a196b716b552087139b8240b602701a6b4f121141f
  | 7, 10 => 0x2e1cc3622319640c0b0c8d9869a131c0046305b3c3ea9059ad1ead503444474029b49c543b0884cc14cb30062f31a41aa0b112f4b26b10a804206210a872c3369c93c7065aed76a8
  | 7, 11 => 0x4c9dd0c630a269989b3835584705720c4c72689e4d4634b82cecb16587c6a1d4812032391291902654533d5acc35b550a7360add320b65970b0026b32cea6a3809ceeb75e9c004ac
  | 7, 12 => 0x2a084aa1c0d808b05c3a850b28256850b6d55488d5c3965ad856825ab550c221f0e0aab91083498371303d3e1e12b545c34360915a772a02d588126ae87c8831835984665af0e439
  | 7, 13 => 0x58c19e5441aad6a5416918a421293451672280b88cb908970e00b1d084e49b0598ce20b4f2d40a2252088425c2809cec321b82c4e0b17a786614419515c012802cb86a1888d720b
  | 7, 14 => 0x56260b8631b9a1982226951a21f2307cea083b00d4e215d9ac46c14c820ea46230856a085b8b5a2721780028cb4c809960d5408576702a97c0c565ca05a22d0495016b55ba3d5c55
  | 7, 15 => 0x88916271b304e06355b242c685c9d89070012b036371c8dcd03a1302cb068010d8d49040ae96e733ab0d8e6653330b80b0f9e0a8042a160c6211102ce0755ab04069f020dd2c04
  | 7, 16 => 0xab07884e677108701a1d05998425466059a24d35108106a41b2d3276611cc46405e00402193282d9672252181c8110950da5c
  | 8, 0 => 0xd01446290103c5e34128685e12188f068230c80020011600408151d0002e291188c22292182c4a25068f4462c0d0945e341189400320c8e82e011281416171d0981e341190c4c35
  | 8, 1 => 0x108c40835008ac462f218a44a11158980a020108460121306874231e89434431a88c4204118987812179086e19188980c2f030487a2c0206832231e8c43e3c0c8ac08151a0f07a2c
  | 8, 2 => 0x20f03214008ac0e010202c4a29210144611128c44842178b05e091d05c84061a8dc1011040a464341388c4c2f17894741719108560104804022b0285c1e261a8141242158104c25
  | 8, 3 => 0x108442243058e82e311d0942e3c0c88446250782c862c0783c56110f87c6202130d05e31210e802170281446341e88c342c078b002340300408120a09c682b158940c2c118100223
  | 8, 4 => 0x190985804128a446351909846261488c6225128d04a05179086a3717804523a0b8e85217218c878191608c68011d0981e171e03c4e1921010022f130f03225008d0280f008444c35
  | 8, 5 => 0x218f0523c020642a121d0d42e23188a4220d0c8b01e171e86804320001474420b88c7417090e87a040d0b00a231183c1e251a8dc8412158040223128c8843a130107a251882c1204
  | 8, 6 => 0x128f04a081306812141e004323a0005c10250088478231486452430b814462b130d022011783c5211159080201218985604030041623119080226020a44a0b1d0a4562c1e83c7a1a
  | 8, 7 => 0x7819118d40843
  | 9, 0 => 0x241004030240c06048180c080302010010301810060482002060301c1209040241004030240c08008200c08
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_141 roots_141 6 s ws hint
  | 1 => checkCutEntry dom_304 roots_304 8 s ws hint
  | 2 => checkCutEntry dom_387 roots_387 6 s ws hint
  | 3 => checkCutEntry dom_529 roots_529 6 s ws hint
  | 4 => checkCutEntry dom_584 roots_584 8 s ws hint
  | 5 => checkCutEntry dom_606 roots_606 8 s ws hint
  | 6 => checkCutEntry dom_619 roots_619 9 s ws hint
  | 7 => checkCutEntry dom_634 roots_634 10 s ws hint
  | 8 => checkCutEntry dom_637 roots_637 9 s ws hint
  | 9 => checkCutEntry dom_656 roots_656 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_657 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_141 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_304 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_387 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_529 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_584 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_606 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_619 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_634 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_637 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_656 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_657 goalM u ys) : RunD dom_657 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_657 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 57 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 57 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 39 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 39 → Z 8 i = true := (range_split z8_0 z8_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 9 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_657.map (· &&& dom_657)).sublists.all
  (rootCheck dom_657 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_657 roots_657 goal_657 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_657

theorem low_657 : Lower dom_657 roots_657 goal_657 11 := S_657.noCircuit

def target (x : Fin 6 → Bool) : Bool := (4557499187166650368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_657.testBit r.val = true →
    roots_657.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_657.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_657, Avail mask256 roots_657 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_657 hfan 0 roots_657 roots_657 rfl hsup0
  set out := (execN C.gates roots_657).getD C.output 0
  have hout : out &&& dom_657 = goal_657 &&& dom_657 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_657.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_657 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_657 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_657).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_657)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_657).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_657 &&& mask256 = dom_657 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_657 = goal_657 &&& dom_657 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_657, hd63, hout]
  have hncT : ¬ IsConst dom_657 goal_657 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_657 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_657 roots_657 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_657, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_657 roots_657 0 roots_657 from rfl) hwsD
  have hL := low_657 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126931__k11_aux

theorem PEqualNP.Outside.V_meta_126931__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557499187166650368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557499187166650368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126931__k11_aux.upper, PEqualNP.Outside.V_meta_126931__k11_aux.lower⟩
