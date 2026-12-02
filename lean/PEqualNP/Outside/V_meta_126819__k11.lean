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
namespace PEqualNP.Outside.V_meta_126819__k11_aux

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

def dom_93 : Nat := 0x500050005000500
def goal_93 : Nat := 0x100000001000500
def roots_93 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_93
def pairsG : List (Nat × Nat) := [(40, 56), (40, 8), (26, 10), (42, 10), (26, 24), (58, 56), (26, 56), (42, 56), (40, 24), (40, 10), (58, 10), (58, 24), (42, 8), (26, 8), (42, 24), (58, 8)]
def r1sG : List Nat := [0x28, 0x28, 0x1a, 0x2a, 0x1a, 0x3a, 0x1a, 0x2a, 0x28, 0x28, 0x3a, 0x3a, 0x2a, 0x1a, 0x2a, 0x3a]
def r2sG : List Nat := [0x38, 0x8, 0xa, 0xa, 0x18, 0x38, 0x38, 0x38, 0x18, 0xa, 0xa, 0x18, 0x8, 0x8, 0x18, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1a1a1a080808, 0x282828080808, 0x2a2a2a080808]
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdecadb03db4796c08c4f6444780a711274e3af663c80538f
  | 4, 0 => 0x74e3af66
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3547ab3d09fb0f587603
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a0000014001400000000028000000280000040004000400040080000000800000040004000400040000028000000280000000005000500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffdfabac74fcfcac740303538b2054
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49f100e149f1060c0000f9f3b60eff1e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_93.map (· &&& dom_93)).sublists.all
  (rootCheck dom_93 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_93 roots_93 goal_93 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 5 := S_93.noCircuit

def dom_94 : Nat := 0x505050505050505
def goal_94 : Nat := 0x100000001000504
def roots_94 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 0, 8)] (by decide +kernel) (by decide +kernel) low_93

def dom_107 : Nat := 0x5050505
def goal_107 : Nat := 0x1000504
def roots_107 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_107
def pairsG : List (Nat × Nat) := [(0, 2), (16, 24), (0, 8), (26, 10), (18, 2), (26, 24), (0, 10), (0, 24), (18, 10), (16, 8), (18, 24), (16, 2), (26, 2), (26, 8), (16, 10), (18, 8)]
def r1sG : List Nat := [0x0, 0x10, 0x0, 0x1a, 0x12, 0x1a, 0x0, 0x0, 0x12, 0x10, 0x12, 0x10, 0x1a, 0x1a, 0x10, 0x12]
def r2sG : List Nat := [0x2, 0x18, 0x8, 0xa, 0x2, 0x18, 0xa, 0x18, 0xa, 0x8, 0x18, 0x2, 0x2, 0x8, 0xa, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x121212020202, 0x1a1a1a020202, 0x1a1a1a080808]
def goalM : Nat := goal_107 &&& dom_107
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
  | 0 => 0xff3a3028b5384ac7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4a2e7ee5959a6a6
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_107.map (· &&& dom_107)).sublists.all
  (rootCheck dom_107 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_107 roots_107 goal_107 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 4 := S_107.noCircuit

def dom_111 : Nat := 0x505050505050505
def goal_111 : Nat := 0x100000001000504
def roots_111 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_111
def pairsG : List (Nat × Nat) := [(0, 2), (40, 56), (16, 24), (48, 56), (0, 8), (40, 8), (26, 10), (42, 10), (18, 2), (34, 2), (26, 24), (58, 56), (0, 10), (0, 24), (16, 56), (32, 56), (18, 10), (34, 10), (32, 8), (16, 8), (26, 56), (42, 56), (18, 24), (50, 56), (40, 24), (16, 2), (48, 24), (32, 2), (40, 10), (58, 10), (26, 2), (58, 24), (42, 2), (50, 2), (42, 8), (26, 8), (0, 56), (18, 56), (34, 56), (32, 24), (16, 10), (32, 10), (48, 8), (50, 10), (42, 24), (50, 24), (48, 2), (40, 2), (34, 8), (18, 8), (58, 2), (58, 8), (34, 24), (48, 10), (50, 8)]
def r1sG : List Nat := [0x0, 0x28, 0x10, 0x30, 0x0, 0x28, 0x1a, 0x2a, 0x12, 0x22, 0x1a, 0x3a, 0x0, 0x0, 0x10, 0x20, 0x12, 0x22, 0x20, 0x10, 0x1a, 0x2a, 0x12, 0x32, 0x28, 0x10, 0x30, 0x20, 0x28, 0x3a, 0x1a, 0x3a, 0x2a, 0x32, 0x2a, 0x1a, 0x0, 0x12, 0x22, 0x20, 0x10, 0x20, 0x30, 0x32, 0x2a, 0x32, 0x30, 0x28, 0x22, 0x12, 0x3a, 0x3a, 0x22, 0x30, 0x32]
def r2sG : List Nat := [0x2, 0x38, 0x18, 0x38, 0x8, 0x8, 0xa, 0xa, 0x2, 0x2, 0x18, 0x38, 0xa, 0x18, 0x38, 0x38, 0xa, 0xa, 0x8, 0x8, 0x38, 0x38, 0x18, 0x38, 0x18, 0x2, 0x18, 0x2, 0xa, 0xa, 0x2, 0x18, 0x2, 0x2, 0x8, 0x8, 0x38, 0x38, 0x38, 0x18, 0xa, 0xa, 0x8, 0xa, 0x18, 0x18, 0x2, 0x2, 0x8, 0x8, 0x2, 0x8, 0x18, 0xa, 0x8]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x121212020202, 0x1a1a1a020202, 0x222222020202]
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 40
  | 5 => 30
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x38ab0c27
  | 3, 0 => 0xe484b3ce631566fe
  | 4, 0 => 0xfcd36efff832b834ea916566ea2f7e63e9e29fcbe7c85031e794ad1ae10bde7bd0d856a9c3f10dabc3a22216c2883e40c109394baf59b5d0ad34b73aab70101a9ee49ed186b9066d760b385174287f3a6d1b980f669ea7c4645bb4d6565f419e51a959344a6e82e047d16ff93bbb05733b824e5634bda58831f69068221d9715218b8da71d0e5a391ba0a6ca1b3a39f714dd03a20eef0ea50cea218e0b6140a4
  | 5, 0 => 0xe794ad1add3d5b49d7bb23d4d2613793d0d856a9d0ae69b3cf89cd3dc94cecabc2883e40c0294cc3b6f26b97b0fe4bacaf59b5d098ad8da5923f5a4f87ff544581e510196bf46a9d6a067f6b645bb4d65538142c4c3906574662dffc3292ae142736583c22b924ce1bd657a313db13d00d863f3a013b055d
  | 6, 0 => 0xd2fd553f87ff5445
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 19
  | 3 => 24
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x58a03
  | 3, 0 => 0x76c539a8a04
  | 4, 0 => 0xd4e0a4e4e084bcdaa49c10049c1024ec1884ecd044ec1034dde654bd6654c4e0849a0814cde654ecd454ba0834820614
  | 4, 1 => 0x9c1014ecd054bda654bc1034828624bcd4549a0a14bcde84ba0a349c1404820624bcd684ec1434c4e0a4bcd054828614
  | 4, 2 => 0xbcda849a8a14bca0a4eda0a4ba8a34a4e084ece084ec1064
  | 5, 0 => 0xbce082a82f38212f38292bdbce085bce0a4282f34152f38202b79c1435bcd482a83b38293779c14b7ace0a504e0a0a5e706214178286979c1035
  | 5, 1 => 0x1d9c10979c1455bd6704282f34110138202979c1c85cde7042ded38294178206979c1065ede7052de7041d4179a8a979c6085
  | 6, 0 => 0xbce0a4bce084
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00020002014001400000000028000800280008050000000500000080a080a080a080b01010101010101202000002020000101010101010101202020200000000404000004040000800080008000800050005000500050000a0a00000a0a00014140000000000000002828282800000000000505
  | 1 => 0x282828282828000505050505000000a0a0a0a0808080941414141010000282828280808080d05050501010000a0a0a0a0000000141410101414101282808082828080d05000005050505a0a00000a0a000141400001010000282800000000000500050005000500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x19200b62401144324016c480228864004788806310c0008e0100c40feffffddffffbb7ce1bf83cc3f0271415706886a020c7901f0cf03f418d003a090054811400182100300400008800011736ff20ecff31d2325aa324d6566464b14649a0a881009c212cbaaa80001000003011
  | 1 => 0x3ffff7ffffe7f77dfecffdb68eeafffddffbef1fd5fffbbff7de3fabeffebdfd77d5ffdffc7bfaecaaefbfd8f7b4d1555fdf5bf9bed3f33777dd7feefebfee6d3ae6d97d5ddcda55cdb29a99b9b0ab9344352363601524004040c900df1300ce2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb669f90bf9d87c0001c002c3202ad9a7e42fe761f1030f085f0ec0e499606f4062782932c0de80c4f0400000000000005b34fc85fcec3e0000e00161901440c3c217c3b03ad9a7e42fe761f04c0034a000301df9e1ef41e27e200000000000003fffc7ffa79bfaefcf0f7a0f13f1
  | 1 => 0x8187842f876071030f085f0ec0e4996e6f567b7960001c002c3202ad9a7e42fe761f1030f085f0ec0e0000e001619014d3efcfffcfff3ed9a7e42fe761f7fffffffffffff2061e10be1d81c0001c002c3202800038005864057b3ffcb5fffcfe
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8d101491000e1010a1010a100061010610005101041000210102100000020000100000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 30 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 30 0 = true)
def wireS (i : Nat) := if i < 30 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 30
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
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe2f4c90bd2fd553fd2613793bf268034afd558bfa68705fb97f6c81189e0bd4387ff544586804f507fbba6827cf4916266383af157e82288428a21e032c6512b3292ae142bcdcb6f1d7db3061d5f388d1bd657a30d863f3a0b2da3ef
  | 5, 0 => 0xfb5682baf11d8868e3ab8e9fe2f4c90bd2fd553fba082a5bb1109969b05881c0a036152673562fac6612986f5ed914ca4b42de063c1b89621d5f388d1bac6aad10d86e840044dd0c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6130503342cc97c2d978ba3
  | 5, 0 => 0x32012032030000003
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 5 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_111.map (· &&& dom_111)).sublists.all
  (rootCheck dom_111 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_111 roots_111 goal_111 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

def dom_268 : Nat := 0xa000a000a000a00
def goal_268 : Nat := 0x2000a0002000000
def roots_268 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_268
def pairsG : List (Nat × Nat) := [(9, 41), (9, 25), (11, 43), (59, 57), (59, 43), (27, 25), (9, 43), (9, 57), (11, 41), (11, 25), (27, 43), (27, 57), (59, 41), (59, 25), (11, 57), (27, 41)]
def r1sG : List Nat := [0x9, 0x9, 0xb, 0x3b, 0x3b, 0x1b, 0x9, 0x9, 0xb, 0xb, 0x1b, 0x1b, 0x3b, 0x3b, 0xb, 0x1b]
def r2sG : List Nat := [0x29, 0x19, 0x2b, 0x39, 0x2b, 0x19, 0x2b, 0x39, 0x29, 0x19, 0x2b, 0x39, 0x29, 0x19, 0x39, 0x29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1b1b1b191919, 0x3b3b3b191919, 0x3b3b3b292929]
def goalM : Nat := goal_268 &&& dom_268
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
  | 0 => 0x3018bc38ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdddd6aaa0454fbab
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_268 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_268 goalM u ys) : RunD dom_268 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_268 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_268.map (· &&& dom_268)).sublists.all
  (rootCheck dom_268 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_268 roots_268 goal_268 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_268

theorem low_268 : Lower dom_268 roots_268 goal_268 4 := S_268.noCircuit

def dom_269 : Nat := 0xa0a0a0a0a0a0a0a
def goal_269 : Nat := 0x2000a0802000000
def roots_269 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_269 : Lower dom_269 roots_269 goal_269 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 17, 25)] (by decide +kernel) (by decide +kernel) low_268

def dom_285 : Nat := 0xa0a0a0a00000000
def goal_285 : Nat := 0x2000a0800000000
def roots_285 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_285
def pairsG : List (Nat × Nat) := [(33, 35), (49, 57), (33, 41), (59, 57), (59, 43), (51, 35), (33, 57), (33, 43), (49, 35), (51, 57), (51, 43), (49, 41), (59, 41), (59, 35), (49, 43), (51, 41)]
def r1sG : List Nat := [0x21, 0x31, 0x21, 0x3b, 0x3b, 0x33, 0x21, 0x21, 0x31, 0x33, 0x33, 0x31, 0x3b, 0x3b, 0x31, 0x33]
def r2sG : List Nat := [0x23, 0x39, 0x29, 0x39, 0x2b, 0x23, 0x39, 0x2b, 0x23, 0x39, 0x2b, 0x29, 0x29, 0x23, 0x2b, 0x29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x333333232323, 0x3b3b3b232323, 0x3b3b3b292929]
def goalM : Nat := goal_285 &&& dom_285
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
  | 0 => 0xff3a3018b63849c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x24adede65b19a4e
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_285 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_285 goalM u ys) : RunD dom_285 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_285 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_285.map (· &&& dom_285)).sublists.all
  (rootCheck dom_285 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_285 roots_285 goal_285 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_285

theorem low_285 : Lower dom_285 roots_285 goal_285 4 := S_285.noCircuit

def dom_286 : Nat := 0xa0a0a0a0a0a0a0a
def goal_286 : Nat := 0x2000a0802000000
def roots_286 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_286
def pairsG : List (Nat × Nat) := [(33, 35), (9, 41), (49, 57), (9, 25), (3, 35), (17, 25), (11, 43), (33, 41), (59, 57), (59, 43), (27, 25), (51, 35), (1, 41), (33, 57), (33, 43), (9, 43), (1, 25), (9, 57), (17, 57), (3, 43), (1, 35), (49, 35), (11, 41), (49, 25), (19, 35), (51, 57), (11, 35), (51, 43), (11, 25), (49, 41), (27, 43), (19, 25), (27, 57), (59, 41), (59, 25), (59, 35), (1, 43), (1, 57), (17, 41), (33, 25), (3, 41), (49, 43), (17, 35), (3, 25), (9, 35), (19, 43), (11, 57), (19, 57), (51, 41), (27, 41), (27, 35), (51, 25), (17, 43), (3, 57), (19, 41)]
def r1sG : List Nat := [0x21, 0x9, 0x31, 0x9, 0x3, 0x11, 0xb, 0x21, 0x3b, 0x3b, 0x1b, 0x33, 0x1, 0x21, 0x21, 0x9, 0x1, 0x9, 0x11, 0x3, 0x1, 0x31, 0xb, 0x31, 0x13, 0x33, 0xb, 0x33, 0xb, 0x31, 0x1b, 0x13, 0x1b, 0x3b, 0x3b, 0x3b, 0x1, 0x1, 0x11, 0x21, 0x3, 0x31, 0x11, 0x3, 0x9, 0x13, 0xb, 0x13, 0x33, 0x1b, 0x1b, 0x33, 0x11, 0x3, 0x13]
def r2sG : List Nat := [0x23, 0x29, 0x39, 0x19, 0x23, 0x19, 0x2b, 0x29, 0x39, 0x2b, 0x19, 0x23, 0x29, 0x39, 0x2b, 0x2b, 0x19, 0x39, 0x39, 0x2b, 0x23, 0x23, 0x29, 0x19, 0x23, 0x39, 0x23, 0x2b, 0x19, 0x29, 0x2b, 0x19, 0x39, 0x29, 0x19, 0x23, 0x2b, 0x39, 0x29, 0x19, 0x29, 0x2b, 0x23, 0x19, 0x23, 0x2b, 0x39, 0x39, 0x29, 0x29, 0x23, 0x19, 0x2b, 0x39, 0x29]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x1b1b1b191919, 0x3b3b3b191919, 0x333333232323]
def goalM : Nat := goal_286 &&& dom_286
def NN : Nat → Nat
  | 4 => 9
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xed3db8c8c1322582a3644373831ab34e6dd94b5f628ef51d5bdcdd403993692c0ab96fa4
  | 5, 0 => 0xa364437350c5ef862b02ffc9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x9842496514986449843486404a8644987449641498534
  | 5, 0 => 0x98644986545098654
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a0a0a0a0000a0a0a0a00000000a0a00000a0a0000a080a080a080a08a000a000a000a0080808080808080820202020202020220002000200020000a000a000a000a0000a0a00000a0a00000000a0a0a0a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x17e9b3fae91be9448147155035c2dfa64feba40f24dff21fbe951eb419403d510a1d2b7f487efa407a81016f020b7f0af00200000050015e6bfc2aef5e2d502cd80a2df86df6fd71d55f947a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1ffffffffffffffbfbbdb7bf7deba8c8a59287252cffffffffffffffefafdfeb3fdfb8a1b0c269c6528ebc9e7b2c735aed793cf658e6b5c10502014c02046b9bad36bc6d6988088490810428
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf57807b5ea2db173e37b999674dc751e2b02ffc9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x281
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_268 roots_268 4 s ws hint
  | 1 => checkCutEntry dom_269 roots_269 5 s ws hint
  | 2 => checkCutEntry dom_285 roots_285 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_286 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_268 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_269 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_285 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_286 goalM u ys) : RunD dom_286 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_286 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_286.map (· &&& dom_286)).sublists.all
  (rootCheck dom_286 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_286 roots_286 goal_286 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_286

theorem low_286 : Lower dom_286 roots_286 goal_286 6 := S_286.noCircuit

def dom_381 : Nat := 0x30000000300
def goal_381 : Nat := 0x20000000100
def roots_381 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_381
def pairsG : List (Nat × Nat) := [(9, 41), (40, 41), (40, 8), (9, 8)]
def r1sG : List Nat := [0x9, 0x28, 0x28, 0x9]
def r2sG : List Nat := [0x29, 0x29, 0x8, 0x8]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x90909080808, 0x282828080808]
def goalM : Nat := goal_381 &&& dom_381
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa57b69645b89e0d35b00c46d
  | 3, 0 => 0x82f73bdc5b89e0d35b00c46d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x393208e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc00000000020000000200400000004000000000300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_381 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_381 == dom_381) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_381 goalM u ys) : RunD dom_381 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_381 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_381.map (· &&& dom_381)).sublists.all
  (rootCheck dom_381 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_381 roots_381 goal_381 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_381

theorem low_381 : Lower dom_381 roots_381 goal_381 4 := S_381.noCircuit

def dom_382 : Nat := 0x300030003000300
def goal_382 : Nat := 0x300020003000100
def roots_382 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_382 : Lower dom_382 roots_382 goal_382 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300000003000000, 9, 25)] (by decide +kernel) (by decide +kernel) low_381

def dom_386 : Nat := 0x303030303030303
def goal_386 : Nat := 0x300020003000100
def roots_386 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_386 : Lower dom_386 roots_386 goal_386 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300, 0, 8)] (by decide +kernel) (by decide +kernel) low_382

def dom_389 : Nat := 0x30300000303
def goal_389 : Nat := 0x20000000100
def roots_389 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_389 : Lower dom_389 roots_389 goal_389 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30000000300, 0, 8)] (by decide +kernel) (by decide +kernel) low_381

def dom_479 : Nat := 0xc0000000c
def goal_479 : Nat := 0x800000004
def roots_479 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_479
def pairsG : List (Nat × Nat) := [(3, 35), (34, 35), (3, 2), (34, 2)]
def r1sG : List Nat := [0x3, 0x22, 0x3, 0x22]
def r2sG : List Nat := [0x23, 0x23, 0x2, 0x2]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x30303020202, 0x222222020202]
def goalM : Nat := goal_479 &&& dom_479
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xccae94ad107f0ee9094fe683
  | 3, 0 => 0x69b94bda107f0ee9094fe683
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x393208e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000080000000840000000400000000c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 36 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_479 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_479 == dom_479) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_479 goalM u ys) : RunD dom_479 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_479 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_479.map (· &&& dom_479)).sublists.all
  (rootCheck dom_479 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_479 roots_479 goal_479 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_479

theorem low_479 : Lower dom_479 roots_479 goal_479 4 := S_479.noCircuit

def dom_480 : Nat := 0xc000c000c000c
def goal_480 : Nat := 0x800000004
def roots_480 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_480 : Lower dom_480 roots_480 goal_480 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0000000c0000, 2, 18)] (by decide +kernel) (by decide +kernel) low_479

def dom_485 : Nat := 0xc000c000c000c
def goal_485 : Nat := 0x800000004
def roots_485 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_485
def pairsG : List (Nat × Nat) := [(3, 35), (34, 35), (3, 2), (18, 2), (34, 2), (51, 35), (19, 35), (50, 35), (19, 2), (50, 2), (18, 35), (51, 2)]
def r1sG : List Nat := [0x3, 0x22, 0x3, 0x12, 0x22, 0x33, 0x13, 0x32, 0x13, 0x32, 0x12, 0x33]
def r2sG : List Nat := [0x23, 0x23, 0x2, 0x2, 0x2, 0x23, 0x23, 0x23, 0x2, 0x2, 0x23, 0x2]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x30303020202, 0x121212020202, 0x131313020202]
def goalM : Nat := goal_485 &&& dom_485
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6a132184
  | 3, 0 => 0xa829d68381872a47676a1c96317d58b529a73d1f17c02f8d
  | 4, 0 => 0xfbbf57c98bea17b089b809de61c27b38140f275b12e6d099
  | 5, 0 => 0xc40555c9
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x702
  | 3, 0 => 0xa5338613521308626523b973
  | 4, 0 => 0xa95440952397524065439541495434
  | 5, 0 => 0x9543
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000c0000c000c00080008c000c00000000c0008000c0008c0004000c0004c0000000c000cc0000000c000080008000800088000800000000400040004000400000000c000c000000000000c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffabf7ab2fedffafedfe896582069a54d005
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4e34e34e34e3b1cb1c0004e34e3b1cb1cb1c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x49a25046
  | 3, 0 => 0xc40555c990ce91df61c27b38530bb2683a5205f226f79ab61efb99d9
  | 4, 0 => 0xc40555c9b54e8cf978a531a5696dc67c5716d7f244622183231f24fa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x1fca
  | 4, 0 => 0x1008
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_479 roots_479 4 s ws hint
  | 1 => checkCutEntry dom_480 roots_480 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_485 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_479 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_480 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_485 == dom_485) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_485 goalM u ys) : RunD dom_485 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_485 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
def RootG (s : Nat) := ((roots_485.map (· &&& dom_485)).sublists.all
  (rootCheck dom_485 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_485 roots_485 goal_485 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_485

theorem low_485 : Lower dom_485 roots_485 goal_485 6 := S_485.noCircuit

def dom_491 : Nat := 0xc0000000c00
def goal_491 : Nat := 0x80000000400
def roots_491 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_491
def pairsG : List (Nat × Nat) := [(42, 43), (11, 43), (42, 10), (11, 10)]
def r1sG : List Nat := [0x2a, 0xb, 0x2a, 0xb]
def r2sG : List Nat := [0x2b, 0x2b, 0xa, 0xa]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xb0b0b0a0a0a, 0x2a2a2a0a0a0a]
def goalM : Nat := goal_491 &&& dom_491
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xacaa495a58b831dc26bad156
  | 3, 0 => 0xa2da0f9858b831dc26bad156
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0x39338882
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000800000008004000000040000000000c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_491 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_491 == dom_491) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_491 goalM u ys) : RunD dom_491 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_491 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_491.map (· &&& dom_491)).sublists.all
  (rootCheck dom_491 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_491 roots_491 goal_491 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_491

theorem low_491 : Lower dom_491 roots_491 goal_491 4 := S_491.noCircuit

def dom_492 : Nat := 0xc000c000c000c00
def goal_492 : Nat := 0x80000000400
def roots_492 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_492 : Lower dom_492 roots_492 goal_492 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0000000c000000, 10, 26)] (by decide +kernel) (by decide +kernel) low_491

def dom_497 : Nat := 0xc000c000c000c00
def goal_497 : Nat := 0x80000000400
def roots_497 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_497
def pairsG : List (Nat × Nat) := [(42, 43), (11, 43), (26, 10), (42, 10), (11, 10), (59, 43), (58, 43), (27, 43), (58, 10), (27, 10), (26, 43), (59, 10)]
def r1sG : List Nat := [0x2a, 0xb, 0x1a, 0x2a, 0xb, 0x3b, 0x3a, 0x1b, 0x3a, 0x1b, 0x1a, 0x3b]
def r2sG : List Nat := [0x2b, 0x2b, 0xa, 0xa, 0xa, 0x2b, 0x2b, 0x2b, 0xa, 0xa, 0x2b, 0xa]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0xb0b0b0a0a0a, 0x1a1a1a0a0a0a, 0x1b1b1b0a0a0a]
def goalM : Nat := goal_497 &&& dom_497
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6c126998c34557b
  | 4, 0 => 0xde315dccaa95dc682cd979280ed93e0a
  | 5, 0 => 0xa3d01fb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2107a23
  | 4, 0 => 0xd634b194b1a41183
  | 5, 0 => 0x1633
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c0008000800c000c0000000000c0000000c00000080008000800080080008000000000040004000400040000000000c000c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbfb969fe4ab282054d696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4e34e30004e34e3b1cb1c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 7 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 0 = true)
def wireS (i : Nat) := if i < 7 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 7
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
  | 3 => 4
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xcebbf722501d181a0dace2810a3d01fb
  | 4, 0 => 0xf6d40e938c7791108bbf02b13a2b0f1235c4f9f20a3d01fb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xb9
  | 4, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_491 roots_491 4 s ws hint
  | 1 => checkCutEntry dom_492 roots_492 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_497 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_491 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_492 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_497 == dom_497) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_497 goalM u ys) : RunD dom_497 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_497 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
def RootG (s : Nat) := ((roots_497.map (· &&& dom_497)).sublists.all
  (rootCheck dom_497 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_497 roots_497 goal_497 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_497

theorem low_497 : Lower dom_497 roots_497 goal_497 6 := S_497.noCircuit

def dom_501 : Nat := 0xc0c00000c0c
def goal_501 : Nat := 0x80800000404
def roots_501 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_501
def pairsG : List (Nat × Nat) := [(42, 43), (3, 35), (11, 43), (34, 35), (42, 10), (3, 2), (34, 2), (11, 10), (34, 43), (3, 43), (34, 10), (3, 10), (11, 35), (42, 35), (11, 2), (42, 2)]
def r1sG : List Nat := [0x2a, 0x3, 0xb, 0x22, 0x2a, 0x3, 0x22, 0xb, 0x22, 0x3, 0x22, 0x3, 0xb, 0x2a, 0xb, 0x2a]
def r2sG : List Nat := [0x2b, 0x23, 0x2b, 0x23, 0xa, 0x2, 0x2, 0xa, 0x2b, 0x2b, 0xa, 0xa, 0x23, 0x23, 0x2, 0x2]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303020202, 0xb0b0b020202, 0x222222020202]
def goalM : Nat := goal_501 &&& dom_501
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8fd159a7
  | 3, 0 => 0x5382fd2b119a30df
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000000808000008084040000040400000000c0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5595aa6a5595aa6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x2fa79aca
  | 3, 0 => 0xb1e229df2fa79aca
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
  | 0 => checkCutEntry dom_479 roots_479 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_501 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_479 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_501 == dom_501) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_501 goalM u ys) : RunD dom_501 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_501 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_501.map (· &&& dom_501)).sublists.all
  (rootCheck dom_501 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_501 roots_501 goal_501 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_501

theorem low_501 : Lower dom_501 roots_501 goal_501 4 := S_501.noCircuit

def dom_507 : Nat := 0xc0c0c0c0c0c0c0c
def goal_507 : Nat := 0x80800000404
def roots_507 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_507
def pairsG : List (Nat × Nat) := [(42, 43), (3, 35), (11, 43), (34, 35), (26, 10), (42, 10), (3, 2), (18, 2), (34, 2), (11, 10), (59, 43), (51, 35), (34, 43), (3, 43), (18, 10), (34, 10), (3, 10), (19, 35), (58, 43), (11, 35), (51, 43), (50, 35), (27, 43), (42, 35), (11, 2), (58, 10), (19, 2), (26, 2), (42, 2), (50, 2), (27, 10), (59, 35), (50, 43), (26, 43), (19, 43), (18, 35), (50, 10), (19, 10), (27, 35), (58, 35), (59, 10), (27, 2), (51, 2), (58, 2), (18, 43), (26, 35), (51, 10), (59, 2)]
def r1sG : List Nat := [0x2a, 0x3, 0xb, 0x22, 0x1a, 0x2a, 0x3, 0x12, 0x22, 0xb, 0x3b, 0x33, 0x22, 0x3, 0x12, 0x22, 0x3, 0x13, 0x3a, 0xb, 0x33, 0x32, 0x1b, 0x2a, 0xb, 0x3a, 0x13, 0x1a, 0x2a, 0x32, 0x1b, 0x3b, 0x32, 0x1a, 0x13, 0x12, 0x32, 0x13, 0x1b, 0x3a, 0x3b, 0x1b, 0x33, 0x3a, 0x12, 0x1a, 0x33, 0x3b]
def r2sG : List Nat := [0x2b, 0x23, 0x2b, 0x23, 0xa, 0xa, 0x2, 0x2, 0x2, 0xa, 0x2b, 0x23, 0x2b, 0x2b, 0xa, 0xa, 0xa, 0x23, 0x2b, 0x23, 0x2b, 0x23, 0x2b, 0x23, 0x2, 0xa, 0x2, 0x2, 0x2, 0x2, 0xa, 0x23, 0x2b, 0x2b, 0x2b, 0x23, 0xa, 0xa, 0x23, 0x23, 0xa, 0x2, 0x2, 0x2, 0x2b, 0x23, 0xa, 0x2]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0x30303020202, 0xb0b0b020202, 0x121212020202]
def goalM : Nat := goal_507 &&& dom_507
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcab90ce7
  | 3, 0 => 0xf1d15bc5aceb1f6d4c8ca3072e07ea40
  | 4, 0 => 0xa79889025ccd604c
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x602
  | 3, 0 => 0x5423075275139863
  | 4, 0 => 0x864354314
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0c0c0c0000c0c0c0c00000000c0c08080c0c0808c0c04040c0c0404c0c00000c0c0c0cc0c00000c0c000080808080808080840404040404040400000000c0c0c0c000000000000c0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffef6ddb9cd91b2b49d29ffffef7f6ed6fffffef6ddb9ffffef7f6ed6ffffee764c90c764c55b2e46389b3aa4d1b9326e4d4b62d6000001092246
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x30cf80fe3c0f30cf80fe3c0f30cf80fe3c0fcf307f01c3f0cf307f01c3f000000000000030cf80fe3c0fcf307f01c3f0cf307f01c3f0cf307f01c3f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x10018493000018031000000028404000014200000000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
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
  | 2 => 1
  | 3 => 4
  | 4 => 4
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xbca47fc7
  | 3, 0 => 0xae1c8a8f8abe3fad591cdcc5084f8825
  | 4, 0 => 0xae1c8a8f4dbe0e293a146c29193d3979
  | 5, 0 => 0xae1c8a8f193d3979
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x4
  | 3, 0 => 0xd2
  | 4, 0 => 0x50
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 37 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_485 roots_485 6 s ws hint
  | 1 => checkCutEntry dom_501 roots_501 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_507 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_485 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_501 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_507 == dom_507) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_507 goalM u ys) : RunD dom_507 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_507 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_507.map (· &&& dom_507)).sublists.all
  (rootCheck dom_507 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_507 roots_507 goal_507 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_507

theorem low_507 : Lower dom_507 roots_507 goal_507 6 := S_507.noCircuit

def dom_581 : Nat := 0xf000f000f000f
def goal_581 : Nat := 0x800000004
def roots_581 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_581 : Lower dom_581 roots_581 goal_581 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c, 0, 2)] (by decide +kernel) (by decide +kernel) low_485

def dom_594 : Nat := 0xf000f000f000f00
def goal_594 : Nat := 0x3000a0003000500
def roots_594 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_594 : Lower dom_594 roots_594 goal_594 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c00, 24, 26)] (by decide +kernel) (by decide +kernel) low_497

def dom_598 : Nat := 0xf0000000f00
def goal_598 : Nat := 0xa0000000500
def roots_598 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_598
def pairsG : List (Nat × Nat) := [(9, 41), (42, 43), (11, 43), (40, 41), (40, 8), (42, 10), (11, 10), (9, 8), (40, 43), (9, 43), (9, 10), (42, 41), (11, 41), (40, 10), (11, 8), (42, 8)]
def r1sG : List Nat := [0x9, 0x2a, 0xb, 0x28, 0x28, 0x2a, 0xb, 0x9, 0x28, 0x9, 0x9, 0x2a, 0xb, 0x28, 0xb, 0x2a]
def r2sG : List Nat := [0x29, 0x2b, 0x2b, 0x29, 0x8, 0xa, 0xa, 0x8, 0x2b, 0x2b, 0xa, 0x29, 0x29, 0xa, 0x8, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909080808, 0xb0b0b080808, 0x282828080808]
def goalM : Nat := goal_598 &&& dom_598
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x69388230
  | 3, 0 => 0x1320ad250484a333
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x20b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000a0000000a005000000050000000000f00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa93a56c5a93a56c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1b0f1b0fe4f0e4f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x613d2eca
  | 3, 0 => 0xe377bddf613d2eca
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
  | 0 => checkCutEntry dom_381 roots_381 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_598 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_381 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_598 == dom_598) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_598 goalM u ys) : RunD dom_598 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_598 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_598.map (· &&& dom_598)).sublists.all
  (rootCheck dom_598 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_598 roots_598 goal_598 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_598

theorem low_598 : Lower dom_598 roots_598 goal_598 4 := S_598.noCircuit

def dom_604 : Nat := 0xf000f00
def goal_604 : Nat := 0x3000500
def roots_604 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_604
def pairsG : List (Nat × Nat) := [(9, 25), (26, 10), (11, 10), (26, 24), (27, 25), (9, 8), (9, 10), (9, 24), (26, 25), (11, 25), (27, 24), (27, 10), (11, 8), (26, 8), (11, 24), (27, 8)]
def r1sG : List Nat := [0x9, 0x1a, 0xb, 0x1a, 0x1b, 0x9, 0x9, 0x9, 0x1a, 0xb, 0x1b, 0x1b, 0xb, 0x1a, 0xb, 0x1b]
def r2sG : List Nat := [0x19, 0xa, 0xa, 0x18, 0x19, 0x8, 0xa, 0x18, 0x19, 0x19, 0x18, 0xa, 0x8, 0x8, 0x18, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909080808, 0xb0b0b080808, 0x1a1a1a080808]
def goalM : Nat := goal_604 &&& dom_604
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee1f668adfdf2789d96d8bcfbe159f22808ff5534ad84612
  | 4, 0 => 0xd96d8bcf
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3327583d59fd4f547a33
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000a00f000000c000c00c000000a000a00500050030003000000f00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffad1aff1ead1adef5210a00e152e5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x47994799084600000311fceef7b9b866
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_604 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_604 goalM u ys) : RunD dom_604 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_604 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_604.map (· &&& dom_604)).sublists.all
  (rootCheck dom_604 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_604 roots_604 goal_604 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_604

theorem low_604 : Lower dom_604 roots_604 goal_604 5 := S_604.noCircuit

def dom_607 : Nat := 0xf000f0000000000
def goal_607 : Nat := 0x3000a0000000000
def roots_607 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_607
def pairsG : List (Nat × Nat) := [(42, 43), (40, 56), (40, 41), (58, 56), (59, 57), (59, 43), (40, 43), (40, 57), (42, 41), (42, 56), (58, 43), (58, 57), (59, 41), (59, 56), (42, 57), (58, 41)]
def r1sG : List Nat := [0x2a, 0x28, 0x28, 0x3a, 0x3b, 0x3b, 0x28, 0x28, 0x2a, 0x2a, 0x3a, 0x3a, 0x3b, 0x3b, 0x2a, 0x3a]
def r2sG : List Nat := [0x2b, 0x38, 0x29, 0x38, 0x39, 0x2b, 0x2b, 0x39, 0x29, 0x38, 0x2b, 0x39, 0x29, 0x38, 0x39, 0x29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3b3b3b292929, 0x3b3b3b2b2b2b, 0x3a3a3a383838]
def goalM : Nat := goal_607 &&& dom_607
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfcd6bb07d5fecd4d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000000c000c0000000000a000a0000000000500050000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbc38ff393030cfcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6a9a0461ddf5220a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_607 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_607 goalM u ys) : RunD dom_607 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_607 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_607.map (· &&& dom_607)).sublists.all
  (rootCheck dom_607 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_607 roots_607 goal_607 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_607

theorem low_607 : Lower dom_607 roots_607 goal_607 4 := S_607.noCircuit

def dom_608 : Nat := 0xf000f000f000f00
def goal_608 : Nat := 0x3000a0003000500
def roots_608 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_608
def pairsG : List (Nat × Nat) := [(9, 41), (42, 43), (9, 25), (40, 56), (11, 43), (40, 41), (40, 8), (26, 10), (42, 10), (11, 10), (26, 24), (58, 56), (59, 57), (59, 43), (27, 25), (9, 8), (40, 43), (40, 57), (9, 43), (9, 57), (9, 10), (42, 41), (9, 24), (26, 56), (42, 56), (11, 41), (40, 24), (58, 43), (26, 25), (58, 57), (11, 25), (27, 43), (40, 10), (27, 57), (59, 41), (27, 24), (58, 10), (59, 56), (58, 24), (27, 10), (11, 8), (59, 25), (42, 8), (26, 8), (40, 25), (9, 56), (26, 57), (42, 57), (26, 43), (11, 57), (11, 24), (58, 41), (27, 56), (42, 24), (27, 41), (58, 25), (59, 10), (59, 24), (27, 8), (58, 8), (26, 41), (11, 56), (42, 25), (59, 8)]
def r1sG : List Nat := [0x9, 0x2a, 0x9, 0x28, 0xb, 0x28, 0x28, 0x1a, 0x2a, 0xb, 0x1a, 0x3a, 0x3b, 0x3b, 0x1b, 0x9, 0x28, 0x28, 0x9, 0x9, 0x9, 0x2a, 0x9, 0x1a, 0x2a, 0xb, 0x28, 0x3a, 0x1a, 0x3a, 0xb, 0x1b, 0x28, 0x1b, 0x3b, 0x1b, 0x3a, 0x3b, 0x3a, 0x1b, 0xb, 0x3b, 0x2a, 0x1a, 0x28, 0x9, 0x1a, 0x2a, 0x1a, 0xb, 0xb, 0x3a, 0x1b, 0x2a, 0x1b, 0x3a, 0x3b, 0x3b, 0x1b, 0x3a, 0x1a, 0xb, 0x2a, 0x3b]
def r2sG : List Nat := [0x29, 0x2b, 0x19, 0x38, 0x2b, 0x29, 0x8, 0xa, 0xa, 0xa, 0x18, 0x38, 0x39, 0x2b, 0x19, 0x8, 0x2b, 0x39, 0x2b, 0x39, 0xa, 0x29, 0x18, 0x38, 0x38, 0x29, 0x18, 0x2b, 0x19, 0x39, 0x19, 0x2b, 0xa, 0x39, 0x29, 0x18, 0xa, 0x38, 0x18, 0xa, 0x8, 0x19, 0x8, 0x8, 0x19, 0x38, 0x39, 0x39, 0x2b, 0x39, 0x18, 0x29, 0x38, 0x18, 0x29, 0x19, 0xa, 0x18, 0x8, 0x8, 0x29, 0x38, 0x19, 0x8]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x90909080808, 0xb0b0b080808, 0x1a1a1a080808]
def goalM : Nat := goal_608 &&& dom_608
def NN : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 127
  | 5 => 246
  | 6 => 77
  | 7 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x2532d205
  | 3, 0 => 0xfedc04adfb989861b88167175bc8db80428716383ee12f7d38edb46127c384aa15fa502807e2e140075b2baf
  | 4, 0 => 0x6283f98e626dc4cb62451d4f601bc73359cc817058c886325513b2f254d3f32a528b0b8850d6d12b508cf2c8503cfb1a4ea53c2e4e065e5a4df7ad2b4b87018047b9158740b91af9409fcf844034f1df3e6fb5bc3e46f05c3de020aa3c81b4393c69d6853c4842443c412f0939266a3934cd4f7233bf81db3395de42335b4ef0333413e72977bb7e27a0f7542653fd982502e5372177c875207149951f21fad41bbf57dd1b8ca9fe19edca15199e16af186f391f17b601b11616b95715738aab155d16a7125c450d1232fbfc120474e9117c73bd105437cd1003365c0e225d020dbb93950d5137810b65ae7808a685fb071ff40d05e53fb00435ad4600532872
  | 4, 1 => 0xfd524722faca9ef3f38eba5fef62c1a9e6306d39e0d5de27dfbfa6a6cfb86b97cad122efc95ce83dc90be6ccc859a9c0c84a59a0c72e618ac6e47354c2da9838bd3a3813b5f12eceb343ef9ab07045bbae8b9858adbda63da9a44fb0a7df138da281ba6e9f4c41fe9e10e1b99bdf06ee98a8c61696d641fa968477dc958c208693e0b233922a99bf8a86582a89b3111088c11c078567054c839a980a837903c98103e5be8014e8107fed23c47d0984167c930d097af442967a465ae279f4aec579618e26772af1667627aef27527625074e33ab374645f606f84330a6d4b4d286b9fc8836978f62b67b318e867addf25679448c866971d2b640b1992
  | 5, 0 => 0x27fafef726fa161126bc625a2607f19424b683232494eee223a906ae2392d3892369152e2291e01b21d0aa61219cbcf2211893d820fd40732045aa6e1f5357b51f19e5c01e44e7691e241e701d535a101d4d787e1d2be43d1d217cea1b5f41ea1962444a16e92d1c16d5afb81522893a14c5108214b14a3914740f1114340e0d13ae4e88137e1f8b135d4d171231b73211dc6e391003365c0ecd9a070e752ec70e086b7f0d64d8180c872d440c7585db0a6fa6a40a46ff280a3dc80708a260580837e8d00816548f079332e90715c9f7067d2a47048207d00417516303fe0aea03ee612503d3bf0d0312f2ba025deb36022c4a8b01b095b300623053001ee842
  | 5, 1 => 0x575b7c545758fb8255fd9c5a55c6dcac5574e2ab54ec551a5382f6ee529a60e7528d9aa452561371522c6ca14f3be7524e0d92084e0a7f234acb0e9d4aa48ebd49ff732d49ec257349a517e1498eacbb4877eac148380969480cd8214612c39246085c3f4510a83944ccd29544c6176a43982c104330895f422e7451409fcf843ef6e2a43e449f7f3e379f833de020aa3c4c0a533c0b67943ae018fa3acae9ee3a7bd502391b2d9f38c054d0380282f736a05dea34e13de234db21c7344907fc33c008f63375b41833625b13335fcf3b32e1c85a3205223e31810b0c311c8c372f88de272f4f30412cd8a8c12c3785c62af6bc882a39fce12a16ee8329318065
  | 5, 2 => 0x9a280b8d9a1aab919923bc319862cf6a9857c4a595e2eb5395d867cb95a9d2dc94279193930b464f9127c7cd8f714f998f6f3a518eff852f8e1ac4a08b8ed5bc8a77347b88c11c0787e9dc7e869d709e839a980a837903c98371f08e82ac852d80b6a73b8051d1ec7f5c92b47e10e8267bd271577a148bf579ebe47973cff851730e3bb872a9bce370f618856df165a16c853fd06b69fa236abb7ffa69e6f0fd69a4be0067aead4367158ec666e7cfed664aa74565dff0d86597ac8965956009652ec92c638f80d262cfe75962bec740629b860d6253b4a0623fc0ab61e4e7dc5fae7cf25f6111415f5df55a5ecbdb8f5dccff485aa59e1858d3bdc958252cad
  | 5, 3 => 0xf86ed1e8f80f0c88f6110c08f23079d8efc32609ebab3d75e6719795e6305c32e5ca5263e59feb76e1226c1cdf5a1efada67ad74d939582ad5f6d4bfd319f25ed26af4bad16e840bd0beb746cfb86b97cdebfe55cb554c09cad122efca7ea444c90be6ccc6e47354c311babcc079153dbea17a3ab9d59955b9a10c73b8d674d0b895e2a5b882146eb824183bb8031539b3b62784b1ff4570b09c0d90aec50a4dadef677dad948eaead106a81acbf2b16ac96839aa9654e69a900cf94a42d0fa39f390ca29e05ba439e0471da9da9990b9be467089a8e6165
  | 6, 0 => 0xa5d764dea27692f89f3dbb659b8e298e969b948c95b2fe8593e01306902e3faf8f1e38e08bbd66fa888905ce88426205836c93ea836aab3c8311bb1b7ef9d2877bd271577382e6b06abb7ffa69a4be006939ab60613a9367613573e556c6ec265696bd29548f2e524d6459054c7db0d64ab068c24826e9504510a83944c6176a400dc0283fb79f353d98a21d38eb18fe380282f7361b75f334db21c72f9338dc2da2591a2b7ae5a22b73d2672a78ca4929ab8545252ade2924b913bf238abe7523591dca20483b0a1dd31cff1b5a05d11a4343d716e92d1c15e6cc8914740f11135d4d1711d5b0cd0e4c891e0d9741e20d6321070aee02fc08f2e085043e9d15
  | 6, 1 => 0xdf8fb9d8d9c2b5e4d2cc2565cdebfe55cb080d86c7829371c755398ebd0bfe3ebb477ed0b6d6a61bb50ce645b09c0d90afe6c654
  | 7, 0 => 0xb50ce64577f3bf656daa841565ab6c1c613a93671a4343d711d3f9bc
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x15002
  | 3, 0 => 0x261400e0bf4c60292a2a4a851d38c98e4c7506bc70c378a0d1c75084e9475471d3803
  | 4, 0 => 0x64848004a51de13478849024a4c508f478486084a51c9104a4c4d104a44880c47ef188a493220b14a51e2264931d300478e98a1492f0a0a4a51d3004a6c4f104
  | 4, 1 => 0x62848044a6f0f1247e99080478c488840125e2a378c509d4a711e264a4f161a48ec470c4664060848ef98884930490a4a51de2b48efd88048ec530048ef090e4
  | 4, 2 => 0x627c808492f178a4a51de2c4624070a4624050845e8480e47898d0845e84808478c45004a4f178a49cf188a482fde31478a531a47e84910478bcd00478c4c084
  | 4, 3 => 0xa4cc80c4424880049c849104a51d31e492f1521478c8d0048ef17804789d080486c508e478988884a51d30846290808492b080a47ec4d1048ef18824a4c10904
  | 4, 4 => 0xa515e2f4789090847ef0d124a6c50104a6f131e4a0f188a4931de2a48efd8904a4f1891482c480e48ef18084a505e2f4931ca104784850848ef0a0847ef16214
  | 4, 5 => 0xa51e3264a74a3a64014930a378c470a492c480b478c45084a4c480a462848004a4bd090492bcd104a719e31478bcd0847ef1b314a4bcd104a51932148ef19004
  | 4, 6 => 0x7ef131a46868808482f188e478985084a51de304a4f090a46cc48084344880e434488084931d7904a6f10124a51d7904a4bc80c48efde12498f10924588480e4
  | 4, 7 => 0xa53e3a647868a8844c68808482c45084a4f178c478b108e48e990804a4f188a4626880e48e488084626880849f19e12492f150a49d1de124a4f179a4
  | 5, 0 => 0x78c509c00b49e2f427164c178e58ad2931d8a65a4f18ad34b49e31422964bc62b052c97884906592f18a112b3de26422164c788c482c98ef090a592e509220a01e212a2129c98ef132c978bd09a5
  | 5, 1 => 0x11de121094a3bc6281403c626842498f11e2c59305e3110a029313441264978c4d2c978c4e0a595263bc62a0294578c524bc5e84e2c94248808592f109200b3a4bc424958a13840428092d0d104
  | 5, 2 => 0xa51de3114b25e31341967c98ef092c982f189058ef18a100b4a3bc5e8558a1203042cb62848085a53de3134a0293142411e212440428078c4d0e40126392208024bc6a9900496268824980f189a5
  | 5, 3 => 0xa51de315aaf109a242164b134404280a4f1621492f189a00b4a4bc5e695e3134200a8092f161a4a4f132140a01e364c2124b4424042c98ef17a158ec50901ca0284778c5293c626802c762848085
  | 5, 4 => 0x12589018925e2642295e213848428078c5082478c4d101cb49e315e6940528ec4823c62688085931d62120a0293120311e36628442c98f11e125a4c50901cb25e315a31404982f1325262848085
  | 5, 5 => 0x12531a208000528e98e6c9628482807898d084629509010af5e314221694f8ef18a80930588a400f17a1008c5090100d6931427882bc62848085011de311c8fde314c85404778c4425078c509a5
  | 5, 6 => 0x931d8901caf18a134395e31448402c98e8491058ef109210b25e2c4241693c728492d2931de2f592c480c10a024c778b129314268828078990884a521e2f42b41e264221694578c50a80a51de2c4
  | 5, 7 => 0x78d932110b263bc58215e31468442d08ef18a15a525e2126a01fb14241294778c57ac778c480859309e3142b49e21242158a1203442cf92f13215931de2614af1db14221694f78990a80a6f189e4
  | 5, 8 => 0x7ef18a100af18a6420164c778b082c778c4d085a4f1c3142b49e3962695e2124201ad27884f12500f192100925e212a21404778984250789909a5a4f109220a029477849294982f18ac94c848085
  | 5, 9 => 0x14a3a6428f1321342169c9628482d27884d125a7498a120b1de31423964c7628482c978bd0a058ef18a110afde31426d64c778e492c98ef161e5a51d8a120b263b158415e31428002b14c848085
  | 5, 10 => 0xa71de3110a01e31142100495e84823c6295088500c50900080292f4241004e6284824778c4407562848080ab25e315a2964c778b0e2807ef10924014a3bc628f18ad4201673c62b50ad278d98a15
  | 5, 11 => 0x6284d901cb4e4bc4249693142406ab1426c808500fde31348c50901001405278c10a53a4f109258ef132110b39e315c8564c8628482b142404065a51de2124b3d8a12021694778c442d278dd8a15
  | 5, 12 => 0xa51de3142a0109220211e2642201ad2789909e5a4f18a132a01e212401004e78849200a51d8a6478c531a10b261b962855e31345c42d2789908858ef188806b4a3bc627968c98ef1628078c52084
  | 5, 13 => 0xc4d101c91de314c21403134404200a4f179a4a4c56a120a029bc628124b1424052808efde314a4f132134b0de3142215e21242032d28cf18a159ef109210a0263c62851e3134584280931de144
  | 5, 14 => 0x92f188a10b49e31345d69c978990ac778c440559d258a120b498a1364167c9628482c98ec480a5a53d8a120b4a3c678c567bc626842d3a51de315a5263a642a0293c6229003c6284020092f179a4
  | 5, 15 => 0x3c4c84020078d9888493223bc62a01e1a24211e31427802bc62848005
  | 6, 0 => 0x125cb1424140529ef18a15013e4bc6269400092c509040001e3142210000a4c5090401263bc6299400092c4d1040001e31342100009315e314a5263bc6285a4bc629908860149e315a85404978c569a50125e314229404986f18a15
  | 6, 1 => 0x293c424924bc62b509a600024bc3449005278c57a1500f18a1202164bc72c509b600023bc622124bc62b5090601258a12021405292f17a15013a4bc6285400092f162140149e31426d404978c50865013e4bc628540498ef188a5
  | 6, 2 => 0x294778c5005278c5088501263b14241404778c508850149e3962854000a4f18a14931de315a85804978849085a525e314281803c6284e08501263c478c5404978e50925931de314c85803c6284d08500024c778b1000078990884
  | 6, 3 => 0x92f18a134218049789908850001fbc628524bc72c509a6a525e315e85a4bc6284808601263bc4249400092f132140149e3142694000a4f1321401364bc628540498ef1cb1500f18a1100d404978c509050149e314279405278c50905
  | 6, 4 => 0x498ef1321500f18a1101964c778c509060001e314201003c6284405501258ad424164c778c50886931de396285805392f18a15014e93c628540498ef18a15014a3bc6285403c62990885
  | 7, 0 => 0x1263bc628564bc628442c978e58a150125e314280293c6285003c6284424978c56a15
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000a000000f00000000000000c0000000c000000a0000000a00000050005000500000050000000500000030000000f0000000000f000f0000000000f000a0000000000f00000000000000c000c0000000000a000f0000000000a000a00000000005000f00000000005000500000000000000f00
  | 1 => 0xa000a0000000a00a000a0000000000a0000000a000f00a0000000a0000008000800080008005000500050005005000500050000005000500000005005000000050000004000400040004003000f0003000f00300070003000700300030003000f003000300030003001000500010005000000f0000000f00
  | 2 => 0xc000c000c000000c000c0008000000c000c0000000000c0008000c000800c0008000c000000c0005000c000500c0000000f000f00c0000000c000f00c0000000c000c00c0000000c000000a000f000a000f00a000a000f000a00a000a000e000e00a000a000a000f00a000a000a000a00a000a000a000000
  | 3 => 0xf0000000f000f00f0000000f000c00f0000000f000a00f0000000f000000f0000000a000000f00000000000f00f00000000000000e000e000e000a00e000e000a000a00e000a000e000a00d0005000d000500c000f000c000f00c000e000c000e00c000c000c000f00c000c000c000c00c000c000c000800
  | 4 => 0xf000f000a000a00f000f000a000000f000f0008000800f000f0005000000f000f0000000f00f000f0000000500f000f0000000000f000c000f000000f000a000f000a00f000a000f000000f000a000a000a00f000a0000000000f0008000f000800f00080008000800f0005000f000500f0004000f000400
  | 5 => 0xf000f000f000a00f000f000f000000f000f000c000800f000f000c000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6026b501477f837f402094010523016a602685004320031220062100425c82155021dc0115a305ea402094010523016a20063101465f827d3457698ad2dcc6953457698ad2dcc6951451488a908044803457498ad28046902456218ac25cc2152456218ac25cc2153007690052dc8695100148001080048020062100425c8215
  | 1 => 0xa3062324425cb2158300022400003000a75623aec25cf215875002ae80007000a75603aec200721058a9dc513da30dea58a9dc513da30dea48a894512d23096a1889485038800c8058a9cc5039a00d826026b501477f837f4020b401057f816f20063101465f827d00003001045f806d402094010523016a6026b501477f837f
  | 2 => 0xdff9cefeb9a07d82cff886fea9207902cba8867429203902bfdf4bfefa807e909fd94afeb8807c80dff9deffbda37deabfdf6bfefadcfe95bfdf6bfefadcfe95bfdf4bfefa807e909fd94afeb8807c80e776b7afc77ff37fb7576baed2dcf695b7576baed2dcf695a75623aec25cf215a75623aec25cf215875002ae80007000
  | 3 => 0xbfdf6bfefadcfe95bfdf4bfefa807e90bfdf6bfefadcfe959fd94afeb8807c808fd802fea8007800ab8e23746a5cba158b88027428003800ffffeffefbfcff97effea7feeb7cfb17bfdf6bfefadcfe95dff9deffbda37deaffffffffffffffffffffeffefbfcff97ffffeffefbfcff97ffffcffefba07f92ffffcffefba07f92
  | 4 => 0xeffeb7ffef7ffb7fcff896ffad23796aeffe97ffef237b7adba9de753da33deaebaeb7756f7fbb7fcba896752d23396acba896752d23396adff9cefeb9a07d82bfdf6bfefadcfe959fd94afeb8807c80afde23feea5cfa158b88027428003800bfdf4bfefa807e90afde03feea007a10dff9deffbda37deadff9cefeb9a07d82
  | 5 => 0xffffffffffffffffdff9deffbda37deaffffdfffffa37ffadff9deffbda37dea
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x104900048a252033104900048a2520330101009188152392104900048a2520338f240dd9045087c08d000d91001083c09d480d95023083e1cfa41fd95450c7c442a412485440440442a41248544044040100009100100380cd801f915010c3c440801200500040048f240dd9045087c08f240dd9045087c08d000d91001083c0
  | 1 => 0x104bc006aa2f3033104bc006aa2f3033cd82df93701ad3c44082d202700a50040001000088052012af342df905d08fc82234206805c00c08ad102db101908bc82234206805c00c080100009100100380fffffffffffffffffffeffff77fadfedfffeffff77fadfedfefeff6e77eadc6daf342df905d08fc89d490d958a35a3f3
  | 2 => 0x100008805201200010000880520120001000088052012000100008805201200010000880520128d000d91001083c0cfa41fd95450c7c48d000d91001083c001000091001003800000000000000000ddcbdf97fa3ff3f752efd24efe6f743751cbd297fa3f73b7ddcbdf97fa3ff3f750cbd206fa2f703750cbd206fa2f7037
  | 3 => 0xefb6fffb75dadfcc63b6f2fb75da5f8c62b6f26a75ca5c0c62b6f26a75ca5c0c6092f222718a580cad12edb3219a9bc82012e022218a180850cbd206fa2f703750cbd206fa2f703750cbd206fa2f7037af342df905d08fc89d490d958a35a3f3114900958a3523b38d010d918815a3d201010091881523920001000088052012
  | 4 => 0x70dbf226fbaf783f70dbf226fbaf783f305be026abaf383b327fe06eafef3c3bbd5bedb7abbfbbfbbd5bedb7abbfbbfb305be026abaf383b62b7f26afdcf7c1e72fff26effef7c3f72fff26effef7c3f70dbf226fbaf783f305be026abaf383b62b7f26afdcf7c1e2013e022a98f381aefb6fffb75dadfcc63b6f2fb75da5f8c
  | 5 => 0x72fff26effef7c3f72fff26effef7c3f305be026abaf383b305be026abaf383b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x5102000000410300000041000000002106000000210500000021030000002102000000210000000000070000000006000000000500000000040000000003000000000200000000010000000000
  | 1 => 0xa106000000a105000000a104000000a103000000a102000000a1000000009106000000910400000091030000006106000000610400000061030000006102000000610000000051040000005103
  | 2 => 0x2408203000180220400018022030001406203000008d104000008c104000004c1040000049104000004910300000491020000049100000004810600000481040000048103000000e104000000d104
  | 3 => 0x488d2040004848204000448c204000400a204000384920300038482040003809204000380520300038022040003448203000300620300028062040002806203000280520300028022040002802203
  | 4 => 0x2440e2040023448204002340a204002340920400234062040023404203001440a2040014009204001340a20300134022030012406203001240520300124052020012402203001200a2040012005203
  | 5 => 0x90018053035102805303510084930310018493030034448204003400a204
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 84 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 84 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 84 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 84 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 84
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
  | 2 => 3
  | 3 => 20
  | 4 => 282
  | 5 => 579
  | 6 => 101
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xb8816717731e0b3d7195f4a7
  | 3, 0 => 0xfb2f1dc8dab17eecabf8ab2799bc9ec9922a99bf78635cf65a0fd1274f1518084e24e9944d45bf5b45f345313e449f7f2502e53723a2160120920c8216a4040611c8a3ac0c5f040705be426801c481cc
  | 4, 0 => 0x1b1e110a1a4343d7197f0ee318a75dc7183f3b60182686d416e92d1c16cd1dc216c9d02c15f525161522893a150ea4a6150c8f0f14c5108214b14a3914740f111436851213fbd60513ae4e88135d4d171306afd812de085c12dab444129335b71205c8a911d5b0cd1167c341107cad4b10795d3d104071840ffb96c20f8857180f71ecea0f5f92e50e71951e0d94eff40d64d8180d377d680bcd92120b177e630a4a7bdf0a12d1f40950da8108bdd6ed08a2605808799c25084c2e12078b9e5e06b5915d06656283065736d0065186a8063e1ce905d29fcd05be4268043187a303d3ba450326a6d90289d2b9024833e40234ea4101b095b30165ceaf0117209e
  | 4, 1 => 0x400dc0283fa55ccd3ef6e2a43e747f333e449f7f3d98a21d3cd095773caf11743c9be5ba3c5884603c0472303b8523c03acae9ee3a7bd5023a532d86392029ce36a05dea34db21c7345512dd33c008f631810b0c30e836162ff8ba012f4f30412ddeb8b02d08ebea2c79d87b2bd3866d2bc8508f2b0368052a8c4a662a78ca492a2fa22c2a16ee8329ca02c229c59c8b2971677b291b88992909730e28a3d2e527ee5a3d27cf5b5826ad2c0f2607f19425af5c5325a615ce25800cb4242d691e237d81882291e01b220407ca21eacbf420ed45d0206e85541f88d8f31f3fb97a1df3c2411dd988d91d5f359d1ce011d41c4873a31c1fe0d01c087ffa1b5a05d1
  | 4, 2 => 0x7f6f28ad7f651b4b7f4263217e10e8267de15e607d857a327c1c223d7bd2715779e8e85677c8e95177a041d576f02dd97328dde8730e3bb8708637926f3fe5946db1aeee6c0f42706a393dd369c4bd6169adfa6e6779def366f4d243664fccb265ab6c1c6527b467636ebdf6613a93676123317d5fae7cf25f5df55a5de2a2ce5ce49c025be4d5905aa59e1859d9bd63592977b95568e4ae54ec551a546d7dbf4ff7da354ea7e4684e85281a4d6e66204d18bdf84d1601354ca205314c795db54bff3f3b4b8014064aa48ebd4a144f65491aa66148a7e543468b538d45e5fccb45dcd9644510a83944c6176a443570c042decd6e420518bc4174ebe7416c00af
  | 4, 3 => 0xc079153dbeff7436baa667b4b9d59955b8833a30b8793705b8031539b75f2f68b5595031b39128a3b36e6c55b1ff4570b0070b7aaec50a4dae1d6b9dacbf2b16ac96839aab9632c5ab0496c3aad6672daa29995da9654e69a8a28a5aa78c57a9a65544eaa59304faa540b5499fdd105b9f660e469f3dbb659ee7c3769e09ce7e9bfbd4089a8e616598f94ab398d68e659857c4a59767678095fc5b0195d867cb959f33f89509fff5936c0cac921353f391f097a591a32ca690d2a045908170c0906cb8d3902e3faf902394218d7fbef08bbd66fa8986c21389223fd588387b2a87e9dc7e86ed4c0586ab0d41857e2c0984cfd0a08376a60e8371f08e81b1d421
  | 4, 4 => 0xfc31f23cfb2f1dc8fa887833fa2d3292f86ed1e8f23079d8ea1d1cd4e9867cffe69b185ce09d9b53dff09a43df7c5e64de98f73fdbd449efd84079d0d6e23949d6abda28d29af329d19bc882cdebfe55cd839b89cb554c09ca5fe3eec66d8888c51134f8c21a4f9c
  | 5, 0 => 0xe50685f0e4dcb420d967cac0d9422880d819a170d6321070d3f67b00d377d680d3709480ca29b750c4aed2a0c1f09970c03042a0b8aefaf0b405ee00b177e630b12ef6d0b0787900aee02fc0acf5d700aca49a50a7d31240a2d7d6a09f53d47090c0b2a08f4db5008f2e08508e8ecbf08ce1394089dd162087eb20608670b7808544fc4084492fa080f415407d22ac506ae2bc80686cdcd064f24e70642a8880604468906024b0305fc01ab05700bd30569ef6a0556caca047b09de0478140a04458977041e4fdc0405c078038c408003888b7f027dd9210215f518020ce9c50202f5ff01fc30c001c54ac201936dd4018a92250115889100f916b500ec3405
  | 5, 1 => 0x1e4b22081e2990cb1e0f09711dd31cff1d24d1021d1ff45a1c25aa391c09ff3a1c087ffa1b5c65101b5a05d11aed984c1a4caabc1a4343d719e5b93719b8b816196ce4ad195962b318adb5cc18a75dc718121c1f17eef84017dfda0017c7f58217be45bf17b7328417876f11178614e3175925681755762816b13388163eb42e162b7a6d15e6cc8915b390c71563f011155fed5d14f1e2ea14c89527145030691330e3ea1245187111ff5d1611eb3d3a11d5b0cd11d3f9bc11c69f3a11b04065119fa7d61175f3d41130729f111bdf7110fa4b3010f337f50fef1a080f9ce27e0f8a3f0b0f8857180f81edc50f58bd6e0f4036250efd435b0ea1164c0e71951e
  | 5, 2 => 0x2f67953d2f40ddbd2f38bf692e50d3432e1662ce2da2591a2d77c0692c481e552c30d43e2c25b3922be684552ba144c32b7ae5a22b5cbbbc2a8efd6e2a78ca492a34c06e29eaaa2c29e475ee29ddd1d429caa4a129b3b5fa29ab854529a1235c2906e7b4289e657c27d9ede327d7557d27b4dadd278768ab27710a86276f57e32702f9b226ebe307265375aa2625b03a25f18ead253fbcd2252ade2924b913bf248ddba7241e041623a70416238abe75238811092380caaf237a47c523667cc823591dca22e2835322c58e85226a08b521eacbf421791ccb20cee41d20483b0a2005ec471fedb82b1f2b2bc81f096f101ef812df1ee845151ed67b051ead5d73
  | 5, 3 => 0x47e3839547d8a82747d14a5a46c1463e4682611f45f3f52f45dcd964458164a34497862c447e98dd4417e3b843ded4c443c1f3a842c3fc0c4294efb2429177b9424cb8cd418f033a416c00af415aa7a5410ce50440c187c140896c9d400dc0283fc2bc193fb956463fa70b033df67cfe3df0fbba3dacae443d98a21d3d5bf1b33d312d853d20dd893d0e2f333cf8de043cdfbb043cda39c03c72c7c93c5884603be0031039c7bf1a39c309b8399fc7ed38eb18fe38d0cb1a37e5f49a3675faf3364b36c5361eb629353474cb352eef38345db72933c2ed2133acd88132cc7b1532b9d12d3254fe5831addd7430e8361630d6921e30871a1c3031e8442f94efed
  | 5, 4 => 0x5e1dc0ee5da883185d5128c25d3603be5c0c62855be2cef35ace9f4f5ac0e5b35a4cfd0d59d9bd6359c6991b58d17f2e58afd721585c6fc257fa93fc57f3cfa357a60d2357a3f02d56c6ec2656b2497b565dc69a55f6a5fa5568e4ae5547b7ef55404b8a550591e9548f2e52548dcc3c545f9d0a542e58d8539ef190533a530a5337f4b05237ae705218ae3151c9e06151b93acd5107430850d8341850d6493d50b69419500285144ef595194ec97a554ebff98c4d70fa004d6459054d18bdf84cc52f634cc3ba4e4cafb1f44c852bfd4c4ff1fd4c219b484c1589824b8014064b4812e849f23d584987f69b497ae67248a7e5434826e950480904c548035b82
  | 5, 5 => 0x76e2886276d72fdd76382d4d75f725b3754822d373c4aec8739682e17382e6b0732823ce72f44db271864cfe7082af827002e4e66fdf568b6e0bf3716dd230fa6daa84156cd1449d6c682de36c556e156c2210ac6b7012086ae7f8f6696158456939ab606814a73d67dec546678dd27e6772e335675c328f6734a86366f59b5c66c76a2f669d3f1e66392fb365b802db65b0a83565ab6c1c656f050d654de17c65226db964c4b4c464371f8264091b3f63be4af863a590a1636dec916366d9566326306562f25945629b3972628e99a36285568a6256917a623dd7fd61a3ae6f613a936760dd08c75fa5055c5ee9d1415ed981835ebd2d725eb446655e4b6308
  | 5, 6 => 0x953e538d9501ceb3946645cb9450d978943d9e4f93e0130693bc7ef393bb77db922179489148ea6c91465f24910ab74e906cb8d3902e3faf901105d38f1e38e08eb9f3158eb382738e98b1a48e411e8b8e3313e98db28f058d2dae4b8cf9a5f88cd0fe7c8bbd66fa8a27d8ef895c5516884fadda88426205884089558830a28686ed4c0585f77a8084182d1983d70a9483d18950836c93ea836aab3c832a4d058311bb1b82eb2c278186a1cb815f481f814c89188049b03f7fd1f9237f6e2af67f65d4817f1201e57ef9d2877ecefd727e63d0697e5628e87ddfa74f7c1a6b2c7b67a0a67aa9060279b8fb887992440879715f73794c4de877f3bf657798fc83
  | 5, 7 => 0xb41623acb3c8942db30bd961b305b405b2c53598b29cd0a8b2056763b18f1a23b1814336b118d07ab0fd884eafe6c654afdfd1f5afcd49d8ae5a818aaded7ecfaca7f7c5ac8caf99ab2e6f12aaf94209aab59a88aaa017eeaa828030a9ef13d3a9e9a8d5a9db3a47a97ca61aa93b378ca735c55ca655c032a65544eaa4f802f0a4e82fb9a3091d13a303eac9a27692f8a254498fa0872a3b9fa726b19f3dbb659e52cbe49d9494e69cdc06879c9042649c7dd2ec9c7a38219bf0986b9b79806a9aac34a79a4940809a0608e69991b0779972a76898f94ab398d68e659855048d982d57a8982c5090976767809754183096eb0176966c2502963b5bf2963448b7
  | 5, 8 => 0xf5573c18efe55334ef9be173ee025662edbc71d4e8f58ee4e7e5fb31e76452d0e6e26e15e6ac0410e44499c4e43b89cce2bc4075e24a5842e1d44d47e16485a8e0477612dff09a43df8fb9d8de4b67c0dd637492d9d7948dd9c2b5e4d8dd551dd6b29ad9d5b142a5cf74ecb4ce9ad2f9cc033a6ccbed4de3cbb0ae6acb8aec71cb080d86cad83e21c8f25f7ac7829371c7557497c66d8888c5c64d02c4fa6c4dc3c2ff05c3c270b7c1876276c0e9d298c0899398bf85dab7bdbddb09bd03e7cabcf2ed23bbb2e03ebbb0e4b8bb477ed0bb460c54ba4c5ad9b975b662b925c536b8f73210b80f033cb7fd789bb6d6a61bb6a0c2f0b68120e6b50ce645b4f85845
  | 5, 9 => 0xfb4eee99fa2d3292f65736b8
  | 6, 0 => 0x73e38168714c3f16706aa0a46dd230fa6daa84156b139c9565ab6c1c6582a65364371f8263be4af862195bcd5ed981835bc7d5675b396b0358545aae533a530a50d834184ec97a554e9e64ff4c545c4a45ffdbef447e98dd4409d25e3e6e06db3d5bf1b33c56cd4f3c283c113c1a6b8b37016708361eb629347070e9345db7293424cb8b33ab217032cc7b152d77c0692d396c6a2cb82bb82c25b39228b8891427b4dadd2736673a253fbcd2241c4d0522425bd02179574d1f6ad1201bab44e819d311b5163eb42e1247faad11d3f9bc0f4036250f368a3c0cef8abb0b76437a0aa8f8f908deeaa0080f415407d22ac50604468903772b81034e0692021af011
  | 6, 1 => 0xfb4eee99e6e1a8afdc72df93dc3e2703da44eb9ad84e4132d6e40df9d133623ed0e1a15fc6ea26eec1e79b10c16ec686b79e5fc0b08a95feaf9f47c7af9e5eb0ae5a818aac79f5e3ab2e6f12a7f66e90a7777c39a4e3d171a417ff6699cae719982d57a88f81abc98d863d858b69c3358847e34987a1bbb8878293d0811df88380349f767ff2d75e7b872dbb77f3bf65741a8de8
  | 7, 0 => 0x533a530a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x14e955
  | 3, 0 => 0x862c6d3162da8b1756a448d4c58ba6b2955
  | 4, 0 => 0x5a84d90a89668f210c61f3cb06b188359373c14f3520f469e0a2c9490218e440c1924519145885a30630874478c8d0c28b4ccc38d0a6c2bb
  | 4, 1 => 0x962c5990ab9d855890e32241c38832e40bc0b44285aa1cd4433180c81a34c8688b19136a64ca60a2d2810a6ca003814c8c8f1028f3c1681d
  | 4, 2 => 0x3c340c73e1cfcc3e7829b34153960a256920e41ac308482ab0aecf1e6a16249129cf8d26cca1c7c4ddca363d2c53c992038321d081a18085
  | 4, 3 => 0x4a2c5991e9529e3cc880f04ccf3b9498c960f1059e0accb12173e0053c64e03180a1a68b563b014361890c8e3429c300442640f1b1acc91f
  | 4, 4 => 0x18588d0f300a00cc44e6c69f3cc828112fc3891618f3b
  | 5, 0 => 0x384ce031e9d306369c4010a40e054e045441a045034e180940229386200801c1450d03140c11c043c8453c04297323e2815a640260a59330
  | 5, 1 => 0x21c000003cf850c30e9604859873e1c3900001d944f282997050e1c0c403861e2000510293100ca400d2c1433b4f280011250d30200c31c
  | 5, 2 => 0x3ecc0064e7c00f3ca060a0e00382020138014193894a706874e4120a0e9448604283200018b810eb03873e012b200161074a18187001480e
  | 5, 3 => 0x84287a700e02c20c541810118696889c29900707a70a053920a58527241c1013464d8534148174e153092400d26004030612712826408005
  | 5, 4 => 0x4e9d8271870f8a000c903343468f02b4e190e153a71cd8d270a98c910c9c51a1a7c18900180272440c8248000071a14685262a30d0a68103
  | 5, 5 => 0x62a2810c9c8060a043838e1c910546c10338403440c1c11f345cf9b0a90a470e100143834e1f0c9d30570188033c14a1257153850c18006
  | 5, 6 => 0xa15d999440287241c31a0c8c3253824124386cb0700142a40664800209c3a50a68e874a2138504144a512782b20464f9f0c5031c329d094
  | 5, 7 => 0x981120a7c68a0214a1c26080050a1538c0c3031a0c702900a502810c69b24381d2860a50914361409c04080850a70190481c11b04cd300
  | 5, 8 => 0x40060668a0611000020420a01009c2a68ac0324009d30d0ccc29f389cc94041a2034c00e004e30910004ca01149c8124e680071ebcc01
  | 5, 9 => 0x8ca26
  | 6, 0 => 0x140c0100c1821c38181860688083069c30a060c81c04081060c00100441830004181864e005060c000030c70b832018186029c01c04002a7
  | 6, 1 => 0x3060000306003060c70322060c0064e9c28300003050c3828004005220c40301
  | 7, 0 => 0x3
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 5 s ws hint
  | 1 => checkCutEntry dom_268 roots_268 4 s ws hint
  | 2 => checkCutEntry dom_382 roots_382 5 s ws hint
  | 3 => checkCutEntry dom_497 roots_497 6 s ws hint
  | 4 => checkCutEntry dom_594 roots_594 7 s ws hint
  | 5 => checkCutEntry dom_598 roots_598 4 s ws hint
  | 6 => checkCutEntry dom_604 roots_604 5 s ws hint
  | 7 => checkCutEntry dom_607 roots_607 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_608 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_268 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_382 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_497 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_594 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_598 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_604 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_607 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_608 == dom_608) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_608 goalM u ys) : RunD dom_608 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_608 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_120 : ∀ i, 120 ≤ i → i < 127 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 127 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120)))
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 246 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 246 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 (range_split z5_144 z5_168)) (range_split z5_192 (range_split z5_216 z5_240))))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 77 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 77 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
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
def RootG (s : Nat) := ((roots_608.map (· &&& dom_608)).sublists.all
  (rootCheck dom_608 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_608 roots_608 goal_608 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_608

theorem low_608 : Lower dom_608 roots_608 goal_608 8 := S_608.noCircuit

def dom_609 : Nat := 0xf0f0f0f0f0f0f0f
def goal_609 : Nat := 0x3000a0803000504
def roots_609 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_609 : Lower dom_609 roots_609 goal_609 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_608

def dom_612 : Nat := 0xf0f00000f0f
def goal_612 : Nat := 0xa0800000504
def roots_612 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_612 : Lower dom_612 roots_612 goal_612 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c, 0, 2)] (by decide +kernel) (by decide +kernel) low_389

def dom_626 : Nat := 0xf0f0f0f
def goal_626 : Nat := 0x3000504
def roots_626 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_626 : Lower dom_626 roots_626 goal_626 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_604

def dom_627 : Nat := 0xf0f0f0f
def goal_627 : Nat := 0x3000504
def roots_627 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_627
def pairsG : List (Nat × Nat) := [(0, 2), (9, 25), (17, 25), (16, 24), (0, 8), (26, 10), (3, 2), (18, 2), (11, 10), (26, 24), (27, 25), (9, 8), (0, 10), (0, 24), (16, 25), (1, 25), (18, 10), (9, 10), (16, 8), (9, 24), (17, 24), (3, 10), (1, 2), (18, 24), (16, 2), (26, 25), (11, 25), (1, 8), (19, 25), (27, 24), (11, 2), (19, 2), (26, 2), (27, 10), (11, 8), (26, 8), (0, 25), (1, 10), (1, 24), (18, 25), (16, 10), (3, 25), (11, 24), (19, 24), (9, 2), (19, 10), (17, 2), (3, 8), (17, 8), (18, 8), (27, 2), (27, 8), (3, 24), (17, 10), (19, 8)]
def r1sG : List Nat := [0x0, 0x9, 0x11, 0x10, 0x0, 0x1a, 0x3, 0x12, 0xb, 0x1a, 0x1b, 0x9, 0x0, 0x0, 0x10, 0x1, 0x12, 0x9, 0x10, 0x9, 0x11, 0x3, 0x1, 0x12, 0x10, 0x1a, 0xb, 0x1, 0x13, 0x1b, 0xb, 0x13, 0x1a, 0x1b, 0xb, 0x1a, 0x0, 0x1, 0x1, 0x12, 0x10, 0x3, 0xb, 0x13, 0x9, 0x13, 0x11, 0x3, 0x11, 0x12, 0x1b, 0x1b, 0x3, 0x11, 0x13]
def r2sG : List Nat := [0x2, 0x19, 0x19, 0x18, 0x8, 0xa, 0x2, 0x2, 0xa, 0x18, 0x19, 0x8, 0xa, 0x18, 0x19, 0x19, 0xa, 0xa, 0x8, 0x18, 0x18, 0xa, 0x2, 0x18, 0x2, 0x19, 0x19, 0x8, 0x19, 0x18, 0x2, 0x2, 0x2, 0xa, 0x8, 0x8, 0x19, 0xa, 0x18, 0x19, 0xa, 0x19, 0x18, 0x18, 0x2, 0xa, 0x2, 0x8, 0x8, 0x8, 0x2, 0x8, 0x18, 0xa, 0x8]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x30303020202, 0xb0b0b020202, 0x121212020202]
def goalM : Nat := goal_627 &&& dom_627
def NN : Nat → Nat
  | 4 => 13
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfcdd385cfa29f740f5e5604fc1bc9e2ab187534c9ff375079ad1e5af9026697086753f205055ced23824976622f3e72c14f6d506
  | 5, 0 => 0xfe59022be0c836d4dfc18511de06fcd5c60a764cc3c5b4be9dfa85c59d824dfa9babb3e239a06135358f743d2543baa6
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x8bdc4483dc44945ca4728e247a083472d4847208247b94047b8e447a90348b94247284147b98a4
  | 5, 0 => 0x3dc82245ee5215ee5204af7292857b9aa42bdca3955ee5208b27b9485045ee5201ca4091ee51cca07b9474
  | 6, 0 => 0x7b9484
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0000f000f00e0e0e0ee0e0a0ae0e0000c0c0c0cc0c0000a0a0a0a505050550005004040404303030330003000000f0f0000a0a0000505
  | 1 => 0xf0f0c0cf0f0a0af0f0505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xded317672a8d5830503d98283c8bfff77ff7dc7f37ffeeffefb8fe6ded11765220d497aba3fda841f8271445d94083507dfe66fc7a8d46040332070ae572000024080008801004481408150215170095ef81f002000001410044259d131aae54c84b32263544a100001000003011
  | 1 => 0x1ffbe3fded51fb3ffff7ffffe7f76f699bb39576bd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x201da06d31cc1deebff8fafffcf9239d9ebb1eaf38002901600c4060005202c01880c91c48f058c478400000000000000002901600c406fffadfd3fe77f3eeb5b8a2fcece123891e0b188f0db8edc3e9cee1eb71db87d39dc3dbfc4bf259c67c400000000000006ff12fc96719f1
  | 1 => 0xd1ffcfdfefdfbc807681b4c73077fffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x90202284044880861010420200008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 19 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 19 0 = true)
def wireS (i : Nat) := if i < 19 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 19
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
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 4 => 15
  | 5 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf27bfa63e413d552df4ebd4ccb9141e8caf216bdb50a0213a4075e429d277db198f872c6867b03a868e3f39f415a0ff9205e16f71b70bb5906d8a0f2
  | 5, 0 => 0xe2cc862ccf1dc3059d277db17ce430df7ca810b76a603d986a5fbd6e5ca6efbe551e2d114dec476042d5d9c8256ff9441a9db4f60650cdc405d02eb9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xfe8ec405ace
  | 5, 0 => 0x1a041249248
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_107 roots_107 4 s ws hint
  | 1 => checkCutEntry dom_604 roots_604 5 s ws hint
  | 2 => checkCutEntry dom_626 roots_626 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_627 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_604 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_626 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_627 goalM u ys) : RunD dom_627 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_627 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
def RootG (s : Nat) := ((roots_627.map (· &&& dom_627)).sublists.all
  (rootCheck dom_627 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_627 roots_627 goal_627 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_627

theorem low_627 : Lower dom_627 roots_627 goal_627 7 := S_627.noCircuit

def dom_630 : Nat := 0xf0f0f0f00000000
def goal_630 : Nat := 0x3000a0800000000
def roots_630 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_630 : Lower dom_630 roots_630 goal_630 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a00000000, 34, 35)] (by decide +kernel) (by decide +kernel) low_285

def dom_631 : Nat := 0xf0f0f0f00000000
def goal_631 : Nat := 0x3000a0800000000
def roots_631 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_631
def pairsG : List (Nat × Nat) := [(33, 35), (49, 57), (42, 43), (40, 56), (48, 56), (34, 35), (33, 41), (40, 41), (58, 56), (59, 57), (59, 43), (51, 35), (32, 35), (40, 43), (33, 57), (48, 57), (40, 57), (33, 43), (34, 43), (32, 56), (32, 41), (49, 35), (42, 41), (42, 56), (50, 56), (58, 43), (49, 56), (51, 57), (58, 57), (51, 43), (50, 35), (49, 41), (42, 35), (59, 41), (59, 56), (59, 35), (32, 57), (32, 43), (40, 35), (48, 35), (34, 41), (34, 56), (49, 43), (33, 56), (50, 43), (42, 57), (50, 57), (48, 41), (51, 41), (58, 41), (51, 56), (58, 35), (48, 43), (34, 57), (50, 41)]
def r1sG : List Nat := [0x21, 0x31, 0x2a, 0x28, 0x30, 0x22, 0x21, 0x28, 0x3a, 0x3b, 0x3b, 0x33, 0x20, 0x28, 0x21, 0x30, 0x28, 0x21, 0x22, 0x20, 0x20, 0x31, 0x2a, 0x2a, 0x32, 0x3a, 0x31, 0x33, 0x3a, 0x33, 0x32, 0x31, 0x2a, 0x3b, 0x3b, 0x3b, 0x20, 0x20, 0x28, 0x30, 0x22, 0x22, 0x31, 0x21, 0x32, 0x2a, 0x32, 0x30, 0x33, 0x3a, 0x33, 0x3a, 0x30, 0x22, 0x32]
def r2sG : List Nat := [0x23, 0x39, 0x2b, 0x38, 0x38, 0x23, 0x29, 0x29, 0x38, 0x39, 0x2b, 0x23, 0x23, 0x2b, 0x39, 0x39, 0x39, 0x2b, 0x2b, 0x38, 0x29, 0x23, 0x29, 0x38, 0x38, 0x2b, 0x38, 0x39, 0x39, 0x2b, 0x23, 0x29, 0x23, 0x29, 0x38, 0x23, 0x39, 0x2b, 0x23, 0x23, 0x29, 0x38, 0x2b, 0x38, 0x2b, 0x39, 0x39, 0x29, 0x29, 0x29, 0x38, 0x23, 0x2b, 0x39, 0x29]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x333333232323, 0x3b3b3b232323, 0x3b3b3b292929]
def goalM : Nat := goal_631 &&& dom_631
def NN : Nat → Nat
  | 4 => 8
  | 5 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf58ee5b9ebd6a33cc85bce3ebfb3a5a39a69aeda90b16c5d80016d9b7fe116fd
  | 5, 0 => 0xb8a708cca088239596cfe118068772e5
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x8730487604ba874ca824a8324a8624a9734a7314
  | 5, 0 => 0xa876550a87340a8764a87645
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0a0a00000000f0f050500000000f0f000000000000f0c0f0c00000000f000f0000000000c0c0c0c00000000a0a0a0a00000000a000a000000000080808080000000050505050000000030303030000000000f000f000000000000f0f00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5fdc8eff22cf53ffeffffffb7f7d7f523bfc823c4b7b9a7bde297d60a204f12c1278cdee61ef7881e4814303ab089390c000070000030005000e28000e00f5e7e2a7bb63784233c210efc36faefd8769f6c39a02b7100df70ed
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7fffffffffffff48d4283b13863491a85076270c6bffffffffffffff7ff36bfdfe7de3029d2c44c784befd7efe9dffb9f9fa995d2bf3631814e962263c250814080b1002319fac5a77670f6840064a0100c10db95ebe2763ce5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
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
  | 4 => 6
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc5d21a5ea088239596cfe11876492b1e7628d48000b83385
  | 5, 0 => 0xac8b0ad6452770c01b2f9e9b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x95
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_285 roots_285 4 s ws hint
  | 1 => checkCutEntry dom_607 roots_607 4 s ws hint
  | 2 => checkCutEntry dom_630 roots_630 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_631 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_285 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_607 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_630 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_631 goalM u ys) : RunD dom_631 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_631 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
def RootG (s : Nat) := ((roots_631.map (· &&& dom_631)).sublists.all
  (rootCheck dom_631 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_631 roots_631 goal_631 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_631

theorem low_631 : Lower dom_631 roots_631 goal_631 6 := S_631.noCircuit

def dom_632 : Nat := 0xf0f0f0f0f0f0f0f
def goal_632 : Nat := 0x3000a0803000504
def roots_632 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_632
def pairsG : List (Nat × Nat) := [(33, 35), (9, 41), (49, 57), (0, 2), (42, 43), (9, 25), (3, 35), (17, 25), (40, 56), (16, 24), (48, 56), (11, 43), (0, 8), (34, 35), (33, 41), (40, 41), (40, 8), (26, 10), (42, 10), (3, 2), (18, 2), (34, 2), (11, 10), (26, 24), (58, 56), (59, 57), (59, 43), (27, 25), (9, 8), (51, 35), (32, 35), (0, 10), (1, 41), (40, 43), (33, 57), (0, 24), (16, 25), (48, 57), (40, 57), (33, 43), (9, 43), (16, 56), (34, 43), (1, 25), (32, 56), (9, 57), (17, 57), (32, 41), (3, 43), (1, 35), (18, 10), (34, 10), (49, 35), (32, 8), (9, 10), (42, 41), (16, 8), (9, 24), (17, 24), (26, 56), (3, 10), (1, 2), (42, 56), (11, 41), (18, 24), (50, 56), (49, 25), (40, 24), (16, 2), (19, 35), (48, 24), (32, 2), (58, 43), (49, 56), (51, 57), (11, 35), (26, 25), (58, 57), (51, 43), (11, 25), (50, 35), (49, 41), (27, 43), (1, 8), (19, 25), (42, 35), (40, 10), (27, 57), (59, 41), (27, 24), (11, 2), (58, 10), (19, 2), (26, 2), (59, 56), (58, 24), (42, 2), (50, 2), (27, 10), (11, 8), (59, 25), (42, 8), (26, 8), (59, 35), (0, 41), (16, 57), (32, 57), (32, 43), (0, 56), (1, 43), (0, 25), (1, 57), (0, 35), (40, 35), (48, 35), (1, 10), (17, 41), (34, 41), (48, 25), (1, 24), (40, 25), (18, 56), (34, 56), (33, 25), (9, 56), (17, 56), (3, 41), (49, 43)]
def r1sG : List Nat := [0x21, 0x9, 0x31, 0x0, 0x2a, 0x9, 0x3, 0x11, 0x28, 0x10, 0x30, 0xb, 0x0, 0x22, 0x21, 0x28, 0x28, 0x1a, 0x2a, 0x3, 0x12, 0x22, 0xb, 0x1a, 0x3a, 0x3b, 0x3b, 0x1b, 0x9, 0x33, 0x20, 0x0, 0x1, 0x28, 0x21, 0x0, 0x10, 0x30, 0x28, 0x21, 0x9, 0x10, 0x22, 0x1, 0x20, 0x9, 0x11, 0x20, 0x3, 0x1, 0x12, 0x22, 0x31, 0x20, 0x9, 0x2a, 0x10, 0x9, 0x11, 0x1a, 0x3, 0x1, 0x2a, 0xb, 0x12, 0x32, 0x31, 0x28, 0x10, 0x13, 0x30, 0x20, 0x3a, 0x31, 0x33, 0xb, 0x1a, 0x3a, 0x33, 0xb, 0x32, 0x31, 0x1b, 0x1, 0x13, 0x2a, 0x28, 0x1b, 0x3b, 0x1b, 0xb, 0x3a, 0x13, 0x1a, 0x3b, 0x3a, 0x2a, 0x32, 0x1b, 0xb, 0x3b, 0x2a, 0x1a, 0x3b, 0x0, 0x10, 0x20, 0x20, 0x0, 0x1, 0x0, 0x1, 0x0, 0x28, 0x30, 0x1, 0x11, 0x22, 0x30, 0x1, 0x28, 0x12, 0x22, 0x21, 0x9, 0x11, 0x3, 0x31]
def r2sG : List Nat := [0x23, 0x29, 0x39, 0x2, 0x2b, 0x19, 0x23, 0x19, 0x38, 0x18, 0x38, 0x2b, 0x8, 0x23, 0x29, 0x29, 0x8, 0xa, 0xa, 0x2, 0x2, 0x2, 0xa, 0x18, 0x38, 0x39, 0x2b, 0x19, 0x8, 0x23, 0x23, 0xa, 0x29, 0x2b, 0x39, 0x18, 0x19, 0x39, 0x39, 0x2b, 0x2b, 0x38, 0x2b, 0x19, 0x38, 0x39, 0x39, 0x29, 0x2b, 0x23, 0xa, 0xa, 0x23, 0x8, 0xa, 0x29, 0x8, 0x18, 0x18, 0x38, 0xa, 0x2, 0x38, 0x29, 0x18, 0x38, 0x19, 0x18, 0x2, 0x23, 0x18, 0x2, 0x2b, 0x38, 0x39, 0x23, 0x19, 0x39, 0x2b, 0x19, 0x23, 0x29, 0x2b, 0x8, 0x19, 0x23, 0xa, 0x39, 0x29, 0x18, 0x2, 0xa, 0x2, 0x2, 0x38, 0x18, 0x2, 0x2, 0xa, 0x8, 0x19, 0x8, 0x8, 0x23, 0x29, 0x39, 0x39, 0x2b, 0x38, 0x2b, 0x19, 0x39, 0x23, 0x23, 0x23, 0xa, 0x29, 0x29, 0x19, 0x18, 0x19, 0x38, 0x38, 0x19, 0x38, 0x38, 0x29, 0x2b]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303020202, 0xb0b0b020202, 0x121212020202]
def goalM : Nat := goal_632 &&& dom_632
def NN : Nat → Nat
  | 5 => 19
  | 6 => 52
  | 7 => 41
  | 8 => 11
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe0663f2bf14cfcc9cd5078d89239a498751798151ed40ca485fe55b47d3bafd3dc0cf413543e3a43253b5611382dfff12fbaca411e2857a10a3a10f0d5e2e9308efcd7607cf99be068a1b42
  | 6, 0 => 0xffe05e8cf563ca6fe8b88b97de7f2380db7950efd0f9fb18cb5c2bd0caef9c6cc9ace7e6c6dca62cc64e60d2c53539a8b61a55e5ac6a4c80a8831c03a6bbcd359ca2476891715b768cff25338c11c50a8accf5c48abb53c0868ad5067bf4df697317d14d667887885d9b55405b8025f35027bbbb4173f8b73fdbfbbe3d269bca3d034b433c19786f3aab3fae3a586abd33c8943e32ed33b32bf77caa2adffb5229af0e71266c800525ea48ac243a75ce1ea9c11a1d70b7a619308bb11494aea90d3f36ae071215c0053ff4f803b77614
  | 7, 0 => 0xf055ff71e021f484dc502ae6d0c36bd4c1c86a5bba64c9ee9d1f6fec91d1d7ae8587c4927f60166a7eb2c7de7a2f5a5a734caeea6ded187e6b7b9756696d0a13672e3a69640d73a75dd032dd5cf4d2525c79341b5366037944c40fa43fa6660a3f6479383e9b482931a80ded2f4793972dd9fd012c4877812af206371ede9eb71c2b91e01afd6b9b19da406217d2f667134e83c40ed2da210deeed580bbf8ee709310292
  | 8, 0 => 0xe4fac21bdf9b2bafbb341e12a967b5099374a8b26ecbae435bafac8c3d56226338da78c0104786800d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | 9 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0x81958b295130a241550c2c9055944a24155942c2055544c24157192ca255654e301534b289055950b241581650b095444c24057144480d542c90c1581544c25565110805
  | 5, 1 => 0x1630b28156562ca055434b2405
  | 6, 0 => 0x7dc511309681c50d2c9681651140c671759444d67dc59444268196165116716511345681b59440d66565112c1681c59430b601434b24656d651134068144d1349602065650b501444c241581959444f6
  | 6, 1 => 0x71444b24366d959444167dc65650f601650c2c1551134b241671444d248659444c2c1602050d2c9501444d2405814450349671b511309681444d2c960195942c155113491016016511300571a59444d6
  | 6, 2 => 0x59444e3016016512441571444d247651344d24666d6511301601650d2c050195112415020594442575c50d2c967195d6511659444d2c0681c511309681c594442601434b241501444c246559434b2416
  | 6, 3 => 0x59444c2416716511347681959444b681c65650b6
  | 7, 0 => 0x81c59444d2dc001c50d2c9500059444c055d71b59444d701c59434b258071b656511601f719594458001c59430b501651138d058001e59444d571b65651135c071444d2c9600081444d255c59444d2c977dc65651135c06d65113416
  | 7, 1 => 0x1c6d444d25a071959444d700059444d01407dc51134967dc59444d25c081651140d601d71444d258081651134b675c59444d25c07dc59444c602071650d2d8001c511243501c65444d258001444d241575c59444e35c059444d2416
  | 7, 2 => 0x19594441501d71650d2d8071444d2446020716511319d71651134b7000819594454059444d2c16020719594458002059434b5
  | 8, 0 => 0x1c5113495716511349671651138d671b59444d675c59444d6016511341501c59434b571651134b602059444d581c59444d671651344d6
  | 9, 0 => 0x1c59444d5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c08080c0c0808c0c00000c0c0000a0a0a0a0a0a0a0a50505050505050530303030303030300f000f000f000f0000f0f00000f0f0000f0f00000c0c0000f0f00000a0a0000f0f000000000000e0e00000e0e0000c0c00000c0c0000a0a00000a0a00005050000050500000000f0f0f0f000000000000f0f
  | 1 => 0xf0f0f0f0c0c0c0cf0f0f0f0c0c0000f0f0f0f0a0a0a0af0f0f0f00000000f0f0c0c0f0f0c0cf0f0c0c0a0a0808f0f0a0a0f0f0a0af0f0a0a0f0f0000f0f0a0a0c0c0808f0f00000f0f0000f0c0f0c0f0c0f0cf000f000f000f00e0e0e0e0e0e0e0ee0e0a0a0e0e0a0ac0c0c0c0c0c0c0cc0c0c0c0c0c0000
  | 2 => 0xf0f0f0f0f0f0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x420000deff95fd23980500002fda0840020000d6fb957523080400002f920000f898a09c579ece24b65369853e4848e707675f63a86131db49ac967ac1b7b718b9dfff00004a02dc2772fbffd001d7afeefdff02101b46f7353fdebde03876cd5dabfd2904688888f2ebbdcfd06df97b4d220c2904608888d0a994c6406de9515daaac2904688888f2ebbdc7506de9730d220c210060008840a894c64025e1115ca8a02904288800f2cb2d85106c68734420002904208800d0890400006c28505888a00804088800b24329851048486305235d210060008840a8944ac025b1187299f34c369c9831bf476b1998da1aea5089f10804088800b24329099048186a
  | 1 => 0xcf660cfffff7ffefd8bd94e66fffed558f660cf7fbf777ef48bc94e66fb7e515fdfeacbfdfffefeef6fbfde77f6dedf78d660cb3c96367ce40b894e66725e515e67402ffffb7ff77dd9d46302ffe2ed4e47400bfdfb7ef66d49944202f6c2cd4fadca2deff9fff77bf576bb53fda4ee7aa5402d6fb9777770d1442b42f924685ca4400deff97ff67981500a42fda4c45a25402d6fb9777770d1442302f920684572200fffff5fd2bdacd25423fffa972110200fdefe4b908cac021421fc78932feb8a0ffffbfff27fedf6d853ffe68f7fa98a0deff9fff27be5769853fda48e7462000ffffb5fd23d88d04002ffe2850062000f7fbb57523488c04002fb62010
  | 2 => 0xaf760ef7fbf777ff4dbcd6f66fb7e795
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8007288000254920001305826400285100000000000000000000000000000000c977ef9001b7fd248093edf76e00e8f73688106ffe4802db7f6c120891ff17087ff0d778c39ab64fcfa0fa7d1b81d7a600070083342108b02012000060382049c03f29ef3d6f49b0b1ff8583f47ff85bc03f29873d6749b0b0df8583e47ee85bc037298001274920809385836400e853c037298001274920809385836400e853c03f29873d6749b0b0df8583e47ee85b800f28873c6549b0305f0582e47e2859c037298001274920809385836400e8530008006f3c480090316c0000907f100809c8407fbe5890dd376c081898ff12a80008006f3c480090316c0000907f1008
  | 1 => 0xf63fbf877de76fb2f8dff7e7e77eed5ff637bf8041a76f22c893f7e76700ed57ff77ff9041b7ff26c893fff76f00edf7f637bf8041a76f22c893f7e76700ed57bfcffe97fef5ffff7e5f7ffeeffe2ffdbf47fe9040b5ff2648137ff66f002df5fff7ff90c3b7ff6fce93ffff6f80eff7fff7ff90c3b7ff6fce93ffff6f80eff7f637bf8041a76f22c893f7e76700ed573fc0d610c290b64f4e007a7c0b8007a4fffffffffffffffffffffffffffffffffff8ff7ccbdef74fdfedffff9fc7dfb6c97fef973df7fdb4b0dfedf7ee7ee8ffc977ef9001b7fd248093edf76e00e8f7800f28873c6549b0305f0582e47e285980072880002549200013058264002851
  | 2 => 0xfff7ff90c3b7ff6fce93ffff6f80eff7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1083800000084140000004206000000210200000010808000000840000000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x48828000002441000000122060000009102000000488000000020400000000c2120000006108000000308380000018418000000c20a000000510800000028830000001441400000042120000002108
  | 2 => 0x708180000038408000001c202000000e100000000688480000034420000001a20a000000d104000000688180000034400000001420a000000a1040000005081800000284080000014202000000a100
  | 3 => 0x4688000000134420000009a20c000004d105000002608400000130418000009220a0000048105000000908300000044418000001c212000000e108000000708380000038418000001c20a000000e104
  | 4 => 0xc0710400006038818000301a41000018022080000c0110300006008814000111a400000081220600004071000000202880000001a220c000008d10500000468820000023440c000011a204000008d101
  | 5 => 0x1a241028000d048818000681440a000340620500014469018000a2348000005012408000280620500014029028000a0088140005004406000248d20400012051028000901881400031a240c0001812206
  | 6 => 0x1c091030000e034820000701440a000380a2040001c051018000e028800000701240a00038092040001c049018000e018814000700441000038022050001c011020000e00880c00069a240c000344c206
  | 7 => 0x280710300012234814000911a408000488d203000244690000012034820000901240a000444c208000222410280010038820000801440a000400a20400020051018000e344818000709240a0003848205
  | 8 => 0xa04690280050028814002801240a001340d2080009a051028004d024814002680440a001240a205000920490280048008814000b1a240c000584d2060002c2610300016034818000a9a240c000544c206
  | 9 => 0x1aa02103000d5008818006889040a0034408200001a005102800d0028800004689240a002340a2050011a049028008d02480c004681240400234062050011a029028008d008814002a9a240c001500e206
  | 10 => 0x2a11a049829508d008c14a80481460a1a344063060d1a2011830588d024c142c4680c60a160248d3050b0120718285809018c142a2401c60a14028063050022a2610300115034818006a8a240c0035410206
  | 11 => 0x119350053068c01c031834600e008c1a280701460ad9048023066c8046898336402018c19a80500c60ad402802305
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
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
  | 5 => 97
  | 6 => 635
  | 7 => 312
  | 8 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7d37f3b47a2f5a5a779bb49876c68d6c7584258c731b74ea722c56146cf7b3c26c73d2fb6bf61db269ce892d5ef56a275c79341b5b40b92c5a14f80d59e3a24b58de00c7577b37b555b5b2a6530b7fa151b165fa4f5722484b5071db4b13440448ee2ab54824b7754746be3146f8f65644c40fa443e04cf643382a50420b6b953f92f0093dd78e383aab3fae37ff8c6737067e3f343a85d133a7497431a80ded3056e9ea2f4793972b3804762aa4cd8a249b78e1208b47bd204a67f02003d6011da746ea1c2b91e01b5027fb19da406219308bb11889a38f15e7894412481e550f10a9bc0f0260ba0ed2da210acdebe3097ad56106b223e103e39f4f03b40fa4
  | 5, 1 => 0xf055ff71ed17faa5e673229fe2986e0cdd0a7721d3b54510d2394044cbdc57bdc6dca62cc57fff7cba64c9eeb8a36984b706c3d2b68d48beb475b9b2acd43046abbd4785a6f25c79a262fe78a06aaed39b2d9b099abadcdf95eb223a9401003c90aefdb190ac03e28cff253388a896048680d2ba8587c49284acd83982d1e11c81b5a8e6
  | 6, 0 => 0xd6ebd470d2e66390d18c23e0caa99c80ca777590ca339e90c9919240bc0a7580b9601de0af31ab20abdb1d80a91ce750a8ce5780a7c10cf0a59484a09fa0c8a09ebd21209c8630009c6441709bb22b6097343b50944461d090c821008da4f7d07cecfcd0799491b075318e806f0e9a106c2d94506b4a157067dd08c0657c985063ff759062842ec05d4d86f056cd5c0055960d8054beb0205041a28050083d804c21b95046f30c004618c3e03ecae35036dc70d036791c3032722fd03020b8902fced77029e52ba029bc833026b4288021f64a4019d614801719af3016f8c8b014cdc180120377a010a35cf00ea679800957d0700628b020060efb6002f3f98
  | 6, 1 => 0x1e77462b1de8f2771da62e741d6ea62b1d626ae71d5f1f0b1c311d641bf81fe71be7f8f11b74ee211b6ebf9f1b1f66281abd542f1ab442a91aa538101a66f0bd19de084b19cf69041980c739197221b919692a4218a3deac18a2cecd18469cef1844b257181f0b371815457c17a8273f179be0b116c6de811689464215bad8031524e27914d2bf8914d1052f147059031460d10c13e6bf5c13e35c3713e1e8cd13d9b16113d0f545134e83c412ae272a12a1411e12603857124e5c6612481e5512184d6e120399f311c7c69b11c43948114ebebd1113eb5810975659108afe5710478680102ec7950f6570cf0f0260ba0eedeb120e572a460d874cda0d7370f1
  | 6, 2 => 0x2c435a8e2c0926322ba4aa232b62db9d2aa15e8629e8ef6729d664f229769f1128fd76b828e86c7328d6d9ba28bde8e728b2820028aa4f66282aa3372807cc5127c49a622794c97b2791066d278c2fde27882bf8273e44c2272dd96526c430082699a8ff268ca9e026695fae266117b2258578d8257f0a42257a9ecd251f9baa24dea027249183ee248bbf1a2453934e23c5c68023b7490b23af95f123899f8022e0944b22756f59226503f62228958c222715d52148cd0b211db80220b43fd5207e6375201db4df1ff62e141ff1c3521fed18e11fd327d51fc69b7f1fc687291f892b981f6a334e1f67255c1f379ec31f30f4751ecceecb1ec0c22a1eb25887
  | 6, 3 => 0x418fe6e041803f45411f3e6f41155e8940f7eb3740f1f81a4011cba03feb420d3fb7799a3f6479383ed711e63ea4960b3d8a7e9e3d8976753d5622633cbe6f403cb40ec83c764e773c48af073c0e5f793bf065743b9172373aee813d3aea794839e3e82b395e7a0e3928507438f3410c38da78c0387b2a9e38330c623809253137a3eec93652e200363d7ee1357282633545f5b93543178c350c44f434d5a154346ee1de345c3c443416765833f6b89433a07b0632ff06fb32a52d4f3213ab7f31c31ede31b981ea30c37f2730b9c280308cb95d307f4465307b20c230146a7a2ff901a02eee9dc62db8c6b32db3f0242c9b77e32c9219412c76223a2c487781
  | 6, 4 => 0x556ba3f0555b68d15551519854ca1e3d54ac6c29545d648b53d2cbeb53ce9ce6537e45e45361ed295305155752d4f05d525b1aab523c246751a864c7516ce18150f587d75067279d5038958e4f71fcbc4f674d0d4f5722484f1e15e94ea3dc9b4e95a27e4e94c4684e0d910d4ddf7f384cf83c034c7b5ef84c6505174c2c72734c0a56644bcf5e0d4ac8254f4a52068f4a0f375949dac674495a244b493f3d6248b9f72648b6b6bd489276a1485aaca448304539482e020b47b56ecb4766bdaa4753b46a47290ef04728c71a46dfc0454586417e454aa3254401b1df439c765a43632b7243382a5043342fa242cb61e042b492b5423f671a41c9788441b1dcdb
  | 6, 5 => 0x68127cfa67ca390f67c86de067c19f7267aab76d67355130672e3a6966e8942e66ab59c66696874666878c346687703a6671aa26667079e8662e130b6621170e65ca63f96578a33164f16fd664c951ca647ee6c9646c32f3640e7e3a6365cc796345277462834ec4626757bd6236e0eb6233790d61fd74526186d27161532796610e1cde5ff87fd45fd6cdd35fb324ef5efaf5ab5e9d687d5e75126d5e71851a5e61af6f5cba06225c97c29a5c79341b5bf0e2975bafac8c5b76ae5b5b1a7daf5ade58fd5ad52cae5accdfae5a82bf6158f3fa645866a4dc576afdaa575f790057199daf570c62ed5706f95e57041b315696a4f95675aed256208f8755de4e64
  | 6, 6 => 0x7edfa9c27ea7ec407e6600e87e12c10a7d44e9ed7d2bb8707c03ec477b9be9987b32f6e17b0a16d17a9b36327a6872bf7a38733b7a2f5a5a7a149e5f79f3890b79e4ebf279e0156379dc0d6e796eebac79202cf978ff942178a5c8387821e77177e5538177bf2040774eaa587606cc7a759956427275d355726783fa722c56147227797872143ea771d7d00d71053fa570eb64d5707312526f9d0a1c6f8de01d6f267e8c6efe234c6efb00fe6ecbae436e552a7a6dfa5ab46de87f5a6c8395516c8355af6c1637726c14712e6bf61db26b8bea896b2491fd6aae62426a963e496a7574236a40ec0a6a28e83668de693668daa62868c475446872a02168516c6a
  | 6, 7 => 0x9a40660399c5d6cd99b8b3589758390297445d199713e64796ff526196ad774d9680ca7c967b719a96510d26961dd6119607701d95ee4f789560084d94fef514946640619462ba9d944cfcf79374a8b29345221992ab3ba5915fb9fc90e45eaa905d2b4f8ff7830b8e73d1928e50cb228c8aed638b9791418b8e71108b42871b8afd94e38a9ba9cd8a975eb08a96d33e89bac38e897a55278970b1b1896909f4892f5a87886da772883bf2e987a84ae3879f8ec7877dd2958745252986e3b20686debda08680d2ba86312f11861a5b4084faef4c84dccb4d84d120d383eb40ea82ce546b82a9e1d4828ee54e822d24e681ecc77b81eae5cd814f5d9580125a63
  | 6, 8 => 0xbb341e12bb2183fbbb0e346dbad596d9ba158d73b7e0f0b3b706c3d2b3b99276b334bc0cb2b034a3b26c6766b2338202b21629d8b1c33376b1591820afdcf8fbaf2254e4aef8f693ae59fc0aae341e43acd078f0ac4f88f3ac048e53ab8a8bc5ab750991ab6a3a31ab1126b5aae3d1d6aa7d7eafa9d88a6fa9bb8dcda9a8d379a990041ba967b509a89f6343a86708d8a8307b8da77a2b80a61cb440a4e22ed7a4c1b390a40869bea3e7da8ba3e303fca1ede45ca0f023409faf14b29e6bdce69e4c885a9e49b3ec9dcb14909dbb6e929daac0cd9d1f6fec9d0ef0249cc8bcd79c87bcc99c1f488e9bfab21b9bebc4eb9b96d74d9b0cde449b08c5959a684281
  | 6, 9 => 0xfc80537efa95c269fa4baa84f996c049f904e20ff8d8f5acf76e710ff5ffe320f4ddc75ff337aab9f2e5a437f225bbb7f1bdb5b0f16eff62efb47e92eed4dc10ed369c59eb7e8e9ceb4889e1e660c62de6256e65e4fac21be4337a17e4296e8ce2cb21e3e0d50759dfe1b766df9b2bafddd9cb45dcad02b8dc9f8dc0dc502ae6db1f76efda617257d8966b95d83bbce2d6ad6a45d635f13fd60c2cf2d6057a6dd49ca870d45d1269d1b0c79acc0d623ccaf02a97cae47579ca5ede98ca52b1f7c7c30d31c5b9ceb3c5a11094c0eeca66c0811a67bfe45e91bec18a79bde482a3bccff323bc1dcfc6bba84cd0
  | 7, 0 => 0x1d626ae71c311d641c2d5a561bc5544f1a901e091a7060ed1a053ebc19c45e5418e499a018dc7aaf181c05f817fbc88f17a8273f16d186f8163fe2eb15ba0beb1589951915862d3b1550288014fef9e0148863f31464c7e813567e69129e3671120e828411785a741041971e1036f8d60fd568ce0fbd3f360f0260ba0e72666b0e6d31dd0e6d1e690e5af45c0e310d2b0e1c23b80cc750e90b865eda0b342cee0a435b1709c86300097343b50911589f090c82100874fc7307ff205707e169e4074316e907183097070ab53706b4a15706a72c5f0657c9850620e99a058c315d0564f2f40489176f02ba013b029e0a340259b6e901dfea1000c68e6800591830
  | 7, 1 => 0x4238598041a37f504117d9d840d654c540d17e363dee5dfb3de9876c3d5622633d45a29b3cbe6f403c55fb053bc27ef03a9ef4f83a63065a3a3666343983e33f396d0f6e385ec8e537b9a1d8378eeb79377b0f90373604d835db991834c5507734996d143483af6e34244cd332e1ee1c31591f8f2dd52a4b2db806ed2d2ec19c2cc19fda2c72e1272b7939922b11d46e2acf4e2b2aca779c29dfe903299f5f70295980a828ec0a7028a459e927797ab8271756642654ccfc25f3c55f257f0a422522e772249d6108245bffc0240f300f2344c37d2329e70522e0944b21eb28ab21c69581213b338820ac4b22203987721f67255c1f65d2121dfc70dc1d7b9c64
  | 7, 2 => 0x670c46a4640fd9c66319122062227bba61acb03861a4e52960ad68995fa23d215f5742815f4ab62b5edd3ff35ebcee5f5e63dae35e119dbf5d0e41fb5af908cd5a42a6b55a1c091959f7ac1558f63c6557aeab8f57199daf56c9611c56c48a8d564af92d5599726154a8fd2553f08e0653de039152e18de052825055523241d6519c681a518fca9750fd74fb50d7a08f505612b1501b71054ee98b7b4e066d0d4d0b67864c2eb4744b9dde8f4abbda994ab5f99c4a002b7b49ce25c84989f50f49860ae1495a244b493f3d6248d48d6a48c860c947abd11a4638bc0345ef9790451122b944a5189044a0950f4442ab3143fa8ddf4370c8e142e8a51642ab7d4b
  | 7, 3 => 0xa15648f7a10c80aea0eb1e2ba0863de9a0379c479e27559d9ddfe2209c1bdd469bc0aa1699e6bcf199c2707897e33a6b968af44e961dd611943086d592cc13e392590b09921a1b9991df4387912c7f73907948c58ef90e758dd355718d65df398be91fc38bcce9078b8e71108aef01868a001e73895ee1208902944a8749fe0e8715e09a868989578680d2ba8616d16283f3b09a82fcbece81729c498114018c807c05e37bd9fea57b68356a7a0369e27a007ffe78582beb75d6fcac75b96b53754cefe0748c7dac73f2fc8a7361c2ea721fbe9c715b53097023c50b6fe1fc7f6df8020e6da414f96d7f33c86b848a006b1f38d56993399b698729596890f396
  | 7, 4 => 0xfe95579cfd5a6acffb854e1dfab971d8f87a1212f61500dbf5a25667f3b4f85befa8af33ea88b906e987dfbbe8c92918e7ec2142e515d30ce444800be1e88f52e0842ea5df9b2bafde77c2f7ddc13115dc3b20a1d7bb76b2d6f0947ad6572792d57ca830d579ca03d0b1d339d01a3397cf1251a3ce10085dcdeaa29bcbf582fbcb523ccdca6f9eefc83e44ebc7c30d31c6d05b76c3c051f7c1a9de74c0b515ecbf67a6ecbda93293bc4a4808bad0695abacb92cbb7fd9d69b4a3fd61abb325faa876d14da5a38837a566c7cea4a5e337a3fb27aaa30732c0a25b8bc3a1d413bf
  | 8, 0 => 0xff8168a2ebb17d13b5f0be629113e54389a9dbc07a230fa478f12a1a771306257407ca1a638b81de47833b034638bc0343cbfcf30f0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa785970f678cb26b4695114c7f6a2c530f627da5b1b3b856a946a80a6fafb759963fab745baaa74e9c48a45535a66c4d2e4b6ea3b76764b4b0067263a5ad6a4c
  | 5, 1 => 0x5e954f96172cb568acb06195b69262219a337c950f17545b177bb6b57f5173ae9a
  | 6, 0 => 0x13231d4a20192099020020582a569d199d82971172924b88239401014148799000072d66187a9b020f700e647975563f0a6952250c70882a9b2a340747797549
  | 6, 1 => 0x41101d7980236f00570c76075c9218202508414a6d075c029d7797a2229240520c268e4d4320972042174e89428d2210115201442c02568f456e65062a585653
  | 6, 2 => 0x981c4d012220208e220b69928f008b0734347b7b5617523f661c9333979e6e6918010e2a032618668397345658007e40661a979c425664200a97a13566209820
  | 6, 3 => 0x6440210986521018696f4079664a16602e979a18110707520b0b752c4542443f9b4a012c716d3f6d0f539f2a40202c074d418f8d1044332308582c2c5298944e
  | 6, 4 => 0x316999074a010a07704c02929d070f353410142e583f079d089b0710750256520d5833304a0e7f91202b2f520702310398074d9b225207980718535241520771
  | 6, 5 => 0x9807643f2e8e51070007020a5831412e8e57215844652a34106d66945c02239742072023343f0b948e990d7f8d1669180a34422f1e69468a7f6d8753530b172f
  | 6, 6 => 0x9d2a1a346d2e215821a04108758529989a9a4a5815212e0a6d1822949407690a3423700f2a0301023e202837012c0a07982103071d417e4c017e584f47201598
  | 6, 7 => 0x8c34586469972f585f0a8981463558403466643635711d98072a10026d098471070a250a035a233f987097110f20084d3f7f4f4c9d08411f942e02418e9d089d
  | 6, 8 => 0x3a246e8d408810580a7e2a2140116410207e582309465866880a52970d011775793d7b780342023f015d20205d8a94440919076e0a507058332e2a9d4f0f0764
  | 6, 9 => 0x2c20002c2522221a033f976a250b0b22015d220701321b200b69893222652590780758031764159208311a232d2000975e782233241b23252c2127
  | 7, 0 => 0x2342c050108152538022526013415314429020139253e1f38393808033b06010839050000120a000201070a0a3c0e0208393f10050208033c0125153c004444
  | 7, 1 => 0x1202010000000016380702020e292a341015030e1f031a00150e34390315440e2505390800000a07444438012a3803003b001f1b3814021a08000938033c0225
  | 7, 2 => 0x25050a3825000120253131001f0107022003251507071b1b440202000009293c090e003839253407251500252625003402200900442537124414253c20310907
  | 7, 3 => 0x239443e2903440303390138440115004444180715013c3c2507033f070508150125003929020a313800443c07441500441807001544293944441f261201441a
  | 7, 4 => 0x292529032903053802040203052a15393c323f150102070a39250725022900290702292a15152515153f2500000a2a381515153844011538
  | 8, 0 => 0x505050500050805050805080506
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 1 => checkCutEntry dom_286 roots_286 6 s ws hint
  | 2 => checkCutEntry dom_386 roots_386 6 s ws hint
  | 3 => checkCutEntry dom_507 roots_507 6 s ws hint
  | 4 => checkCutEntry dom_581 roots_581 7 s ws hint
  | 5 => checkCutEntry dom_608 roots_608 8 s ws hint
  | 6 => checkCutEntry dom_609 roots_609 9 s ws hint
  | 7 => checkCutEntry dom_612 roots_612 6 s ws hint
  | 8 => checkCutEntry dom_627 roots_627 7 s ws hint
  | 9 => checkCutEntry dom_631 roots_631 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_632 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_286 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_386 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_507 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_581 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_608 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_609 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_612 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_627 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_631 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_632 == dom_632) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_632 goalM u ys) : RunD dom_632 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_632 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 52 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 52 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 41 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 17 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 41 → Z 7 i = true := (range_split z7_0 z7_24)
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
def RootG (s : Nat) := ((roots_632.map (· &&& dom_632)).sublists.all
  (rootCheck dom_632 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_632 roots_632 goal_632 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_632

theorem low_632 : Lower dom_632 roots_632 goal_632 10 := S_632.noCircuit

def dom_633 : Nat := 0xffffffffffffffff
def goal_633 : Nat := 0x3330aaa833305554
def roots_633 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_633 : Lower dom_633 roots_633 goal_633 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_632

def target (x : Fin 6 → Bool) : Bool := (3688635734206469460 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_633.testBit r.val = true →
    roots_633.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_633.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_633, Avail mask256 roots_633 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_633 hfan 0 roots_633 roots_633 rfl hsup0
  set out := (execN C.gates roots_633).getD C.output 0
  have hout : out &&& dom_633 = goal_633 &&& dom_633 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_633.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_633 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_633 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_633).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_633)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_633).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_633 &&& mask256 = dom_633 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_633 = goal_633 &&& dom_633 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_633, hd63, hout]
  have hncT : ¬ IsConst dom_633 goal_633 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_633 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_633 roots_633 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_633, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_633 roots_633 0 roots_633 from rfl) hwsD
  have hL := low_633 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126819__k11_aux

theorem PEqualNP.Outside.V_meta_126819__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688635734206469460 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688635734206469460 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126819__k11_aux.upper, PEqualNP.Outside.V_meta_126819__k11_aux.lower⟩
