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
namespace PEqualNP.Outside.V_meta_126749__k11_aux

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

def dom_173 : Nat := 0x202020202020202
def goal_173 : Nat := 0x200020200000002
def roots_173 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_173
def pairsG : List (Nat × Nat) := [(9, 41), (49, 57), (25, 57), (9, 1), (17, 1), (49, 33), (9, 57), (17, 57), (25, 41), (9, 33), (17, 33), (49, 41), (25, 1), (49, 1), (17, 41), (25, 33)]
def r1sG : List Nat := [0x9, 0x31, 0x19, 0x9, 0x11, 0x31, 0x9, 0x11, 0x19, 0x9, 0x11, 0x31, 0x19, 0x31, 0x11, 0x19]
def r2sG : List Nat := [0x29, 0x39, 0x39, 0x1, 0x1, 0x21, 0x39, 0x39, 0x29, 0x21, 0x21, 0x29, 0x1, 0x1, 0x29, 0x21]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909010101, 0x111111010101, 0x191919010101]
def goalM : Nat := goal_173 &&& dom_173
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9d5d613c2f7e6ed
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808000000020200000202000080008000800080002000200020002
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2822fdb6934d6cb2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe700c649c7b638
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_173 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_173 goalM u ys) : RunD dom_173 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_173 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_173.map (· &&& dom_173)).sublists.all
  (rootCheck dom_173 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_173 roots_173 goal_173 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_173

theorem low_173 : Lower dom_173 roots_173 goal_173 4 := S_173.noCircuit

def dom_191 : Nat := 0x2222
def goal_191 : Nat := 0x2002
def roots_191 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_191
def pairsG : List (Nat × Nat) := [(5, 13), (9, 13), (9, 1), (5, 1)]
def r1sG : List Nat := [0x5, 0x9, 0x9, 0x5]
def r2sG : List Nat := [0xd, 0xd, 0x1, 0x1]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x50505010101, 0x90909010101]
def goalM : Nat := goal_191 &&& dom_191
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdec87ef9b7f0b3629faa3938
  | 3, 0 => 0xdec87ef9b7f0b3626d9d1279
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
  | 0 => 0x88020200808022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 14 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_191 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_191 == dom_191) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_191 goalM u ys) : RunD dom_191 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_191 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_191.map (· &&& dom_191)).sublists.all
  (rootCheck dom_191 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_191 roots_191 goal_191 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_191

theorem low_191 : Lower dom_191 roots_191 goal_191 4 := S_191.noCircuit

def dom_192 : Nat := 0x222200002222
def goal_192 : Nat := 0x220200002002
def roots_192 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_192 : Lower dom_192 roots_192 goal_192 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x222200000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_191

def dom_195 : Nat := 0x2222222222222222
def goal_195 : Nat := 0x2200220220002002
def roots_195 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_195 : Lower dom_195 roots_195 goal_195 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222000022220000, 1, 17)] (by decide +kernel) (by decide +kernel) low_192

def dom_201 : Nat := 0x22222222
def goal_201 : Nat := 0x20002002
def roots_201 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_201 : Lower dom_201 roots_201 goal_201 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22220000, 1, 17)] (by decide +kernel) (by decide +kernel) low_191

def dom_249 : Nat := 0xa000a000a000a
def goal_249 : Nat := 0x20008000a
def roots_249 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_249
def pairsG : List (Nat × Nat) := [(17, 19), (51, 19), (17, 1), (35, 33), (35, 3), (49, 33), (35, 19), (17, 33), (17, 3), (49, 19), (35, 1), (51, 33), (51, 3), (49, 1), (49, 3), (51, 1)]
def r1sG : List Nat := [0x11, 0x33, 0x11, 0x23, 0x23, 0x31, 0x23, 0x11, 0x11, 0x31, 0x23, 0x33, 0x33, 0x31, 0x31, 0x33]
def r2sG : List Nat := [0x13, 0x13, 0x1, 0x21, 0x3, 0x21, 0x13, 0x21, 0x3, 0x13, 0x1, 0x21, 0x3, 0x1, 0x3, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x111111010101, 0x232323010101, 0x313131010101]
def goalM : Nat := goal_249 &&& dom_249
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xef436491b81ecebe8f7fd5fb63b812ac4f34c37f4987f4ac236d003021bcc1181b33191f093ce230
  | 4, 0 => 0x8f7fd5fb4f34c37f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6543963386538513863365038313875383236303
  | 4, 0 => 0x86538633
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00020002a000a00000000a0008000a0008a0000000a000080008000800088000800000000200020002000220000000200000000a0000000a00000000a000a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffe7afffffba79c5a9c5a63a563a504580185
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xacac08a85353024353530000acac0000fdbcf757
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_249 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_249 goalM u ys) : RunD dom_249 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_249 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_249.map (· &&& dom_249)).sublists.all
  (rootCheck dom_249 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_249 roots_249 goal_249 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_249

theorem low_249 : Lower dom_249 roots_249 goal_249 5 := S_249.noCircuit

def dom_260 : Nat := 0xa0a00000a0a
def goal_260 : Nat := 0xa020000080a
def roots_260 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_260
def pairsG : List (Nat × Nat) := [(9, 41), (9, 11), (35, 43), (9, 1), (35, 33), (35, 3), (9, 43), (35, 41), (9, 33), (35, 11), (9, 3), (35, 1)]
def r1sG : List Nat := [0x9, 0x9, 0x23, 0x9, 0x23, 0x23, 0x9, 0x23, 0x9, 0x23, 0x9, 0x23]
def r2sG : List Nat := [0x29, 0xb, 0x2b, 0x1, 0x21, 0x3, 0x2b, 0x29, 0x21, 0xb, 0x3, 0x1]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x90909010101, 0x232323010101, 0x232323030303]
def goalM : Nat := goal_260 &&& dom_260
def NN : Nat → Nat
  | 2 => 1
  | 3 => 30
  | 4 => 45
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x7248d169
  | 3, 0 => 0xebf3cfd0e4e6d4b0c0edd231b4e28698ad2fc9e4a9bf0c57a6ad218e9c0400989581584289d72068861b14487f986bf268f41060588999b25287b9024efe15f04cd146f946f86fb7445655a24075c76137e74871342f519b2da7d4b42462937d2032722c1c7c0b6809d9fa32095f159805a30978011f682f
  | 4, 0 => 0xe615b6a3c0edd231b37d2a79ad2fc9e4a15178459c0400989b8e1b2f94d7ec4a9435ebbd8da566bf8ba2e03f861b1448843c3720835f3da481c917497d0310547c55a0b67b466ef3794e25f273dea66862a5ed2562222211603666505173dbb84af1336246f86fb74209d7654075c7614073b10a40101d5b3b003a7738ebe55a37f8bfb32d22e717276b1ce224fd5e951cf5390c101e75790e7a75a90e1d718f0bc96fc00b2ad56f05a3097804a82d1902412219
  | 5, 0 => 0x81c917495173dbb846f86fb70b2ad56f05a30978
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7572
  | 3, 0 => 0x8174cd7551385f5ce05d2385740e0486381848de717371728e05c938172ce15ca389730e059235d208e05c43
  | 3, 1 => 0x81a28e05c5380a18e25d0371748d748f371218e15d2385218e058a35ca08ca182381b20e27173
  | 4, 0 => 0x8d7552489748249205d245d240248a07d748174804817488481c5d245d2282481f552481728648605d2481748e40174823812386481f5ca4
  | 4, 1 => 0x817512481f5d2481748d48a05d2481f486481749048e05d148e0552481b5d2485748e481748a481228640205d235d4482402048637d74824
  | 4, 2 => 0x5d20804020286381740e401c5d2381754a40215d23657482481748348174874817486481738a401728235d20814
  | 5, 0 => 0x81f5d2481748a40205d2381748e40174823
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80000000a0a800000008008000000000020200000a0a2020000020a20200000202202000002002000000020000a00000a0a00a0000000a00800000808002000002020020000000200000000a0a00000000a0000000000808
  | 1 => 0xa0800000a08a0800000808a0800000800a0800000000a0200000a02a0200000a00a0000000a0aa0000000a08a0000000a00a0000000200a000000000080800000a0a8080000080a808000008088080000080080800000000
  | 2 => 0xa0a00000a08a0a00000a00a0a00000808a0a00000800a0a00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x54b00000054b54b54b54b54bfffab4ab454b00054b54b000
  | 1 => 0xfffab4ab4ab454b54b54b54b54b54b000fffab4ab4ab4ab4
  | 2 => 0xffffffab4ab4ab4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe6e246044fbbdb9999191081f3ad38622918918e2a202622
  | 1 => 0x6e76e72c70c5bdf3d7eef6e72c70c50c5e6ee6e666246044
  | 2 => 0x7f73d77f73d71d5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 37 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 37 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 37 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 37 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 37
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_260 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_260 == dom_260) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_260 goalM u ys) : RunD dom_260 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_260 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_260.map (· &&& dom_260)).sublists.all
  (rootCheck dom_260 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_260 roots_260 goal_260 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_260

theorem low_260 : Lower dom_260 roots_260 goal_260 6 := S_260.noCircuit

def dom_261 : Nat := 0xa0a0a0a0a0a0a0a
def goal_261 : Nat := 0xa000a020808080a
def roots_261 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_261 : Lower dom_261 roots_261 goal_261 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_260

def dom_265 : Nat := 0xa0a00000a0a0000
def goal_265 : Nat := 0xa00000008080000
def roots_265 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_265
def pairsG : List (Nat × Nat) := [(25, 27), (51, 59), (17, 19), (49, 57), (25, 57), (51, 19), (17, 27), (25, 59), (17, 57), (49, 59), (51, 27), (25, 19), (51, 57), (49, 19), (17, 59), (49, 27)]
def r1sG : List Nat := [0x19, 0x33, 0x11, 0x31, 0x19, 0x33, 0x11, 0x19, 0x11, 0x31, 0x33, 0x19, 0x33, 0x31, 0x11, 0x31]
def r2sG : List Nat := [0x1b, 0x3b, 0x13, 0x39, 0x39, 0x13, 0x1b, 0x3b, 0x39, 0x3b, 0x1b, 0x13, 0x39, 0x13, 0x3b, 0x1b]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x333333131313]
def goalM : Nat := goal_265 &&& dom_265
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc25f67d48eaefc74
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000000a0000000a000000808000008080000202000002020000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb62a08911422ebdd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x539ad7dbeee71118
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_265 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_265 goalM u ys) : RunD dom_265 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_265 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_265.map (· &&& dom_265)).sublists.all
  (rootCheck dom_265 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_265 roots_265 goal_265 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_265

theorem low_265 : Lower dom_265 roots_265 goal_265 4 := S_265.noCircuit

def dom_270 : Nat := 0xa0a0a0a0a0a0a0a
def goal_270 : Nat := 0xa000a020808080a
def roots_270 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_270
def pairsG : List (Nat × Nat) := [(25, 27), (51, 59), (17, 19), (9, 41), (49, 57), (9, 11), (35, 43), (25, 57), (51, 19), (9, 1), (17, 1), (35, 33), (35, 3), (49, 33), (17, 27), (9, 27), (35, 59), (25, 59), (9, 43), (9, 57), (17, 57), (49, 59), (35, 19), (35, 41), (25, 41), (51, 27), (25, 19), (9, 33), (35, 11), (17, 33), (25, 11), (51, 57), (17, 3), (9, 3), (51, 43), (49, 41), (49, 19), (35, 1), (25, 1), (51, 33), (51, 3), (49, 1), (17, 59), (9, 59), (9, 19), (17, 41), (35, 27), (17, 11), (49, 43), (35, 57), (25, 43), (49, 27), (51, 41), (49, 3), (25, 33), (51, 11), (25, 3), (51, 1), (17, 43), (49, 11)]
def r1sG : List Nat := [0x19, 0x33, 0x11, 0x9, 0x31, 0x9, 0x23, 0x19, 0x33, 0x9, 0x11, 0x23, 0x23, 0x31, 0x11, 0x9, 0x23, 0x19, 0x9, 0x9, 0x11, 0x31, 0x23, 0x23, 0x19, 0x33, 0x19, 0x9, 0x23, 0x11, 0x19, 0x33, 0x11, 0x9, 0x33, 0x31, 0x31, 0x23, 0x19, 0x33, 0x33, 0x31, 0x11, 0x9, 0x9, 0x11, 0x23, 0x11, 0x31, 0x23, 0x19, 0x31, 0x33, 0x31, 0x19, 0x33, 0x19, 0x33, 0x11, 0x31]
def r2sG : List Nat := [0x1b, 0x3b, 0x13, 0x29, 0x39, 0xb, 0x2b, 0x39, 0x13, 0x1, 0x1, 0x21, 0x3, 0x21, 0x1b, 0x1b, 0x3b, 0x3b, 0x2b, 0x39, 0x39, 0x3b, 0x13, 0x29, 0x29, 0x1b, 0x13, 0x21, 0xb, 0x21, 0xb, 0x39, 0x3, 0x3, 0x2b, 0x29, 0x13, 0x1, 0x1, 0x21, 0x3, 0x1, 0x3b, 0x3b, 0x13, 0x29, 0x1b, 0xb, 0x2b, 0x39, 0x2b, 0x1b, 0x29, 0x3, 0x21, 0xb, 0x3, 0x1, 0x2b, 0xb]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x90909010101, 0x111111010101, 0x191919010101]
def goalM : Nat := goal_270 &&& dom_270
def NN : Nat → Nat
  | 3 => 1
  | 4 => 90
  | 5 => 169
  | 6 => 31
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xddddd4b
  | 4, 0 => 0xbbb4271dbadd59efbab47375b9875d9eb7b2c0b4b666eea7b127a4a8ac34219daa247ae9aa1fb916a7a4c3808d383df58aec50688801adc185c5793682210c747f509d6d787cd912735ee14d6df4c2466d11c1316773995c67646f9665ed56c065ba73595dcd811b5ce9d1c25bf73e945a1009ac56cc9e524de1e66d4d53cf3c48a6e27a47306d063ffcb39c3e28386c3cc4eb57394e865a31e8a14831c3373f309315132d65cb492b35c3e72abb4bad29dfbaf92988e8522945a89528b09cb726ce97ab2313838f22718302219f29cf1c8923761be0fe0418bedd8e188010f71661734a1550ab54122fdce90a50bdd1096b260508ee897f089d40580528bbe5
  | 4, 1 => 0xf2089289f1db8ab6f05db956ef9e2540ef1255b2edad53c8ea9bdbf8e8088b3ce65605f0e5f0c980e56c3d71dd856459dcc0f9e6d8aee339d3763eb6cf87838ecea69ba2ccb6592bc79b6ff2c6a29eb3c5c6f4c2c463a7adbf91b0b0bf258573be85e3b7bdb4f174
  | 5, 0 => 0x6d25c526674e2f53652f9982604643c16008dd155e20b8bd5c96de1d5b6a90e05af36ef3598a5abf5972b623564557f85502da6752141b8a4e1375404e0b090b4d5729274c8a4e5e4c6217054ade8abe494e16a847fcb82846a31b0a45b36e393fd3f2143f517d0a3e28386c3e03c0663d1a486b3b6fe5523969660d38612d5537b857f03541ee5e325a3bba32288d512a11cde927938a9d270fe578256eb8d024766f9523384bdc1dd5a6831cbab2491c3b45821be0fe041b3af772190c852e18a51cb7159132d413105c6d129ae2b2102876250da7efd40d64358c0c5874e30b13080306d7a6d305e4ed3e043193b60408711803e156b102f3e5d102d63541
  | 5, 1 => 0xc30ea1a8c1c0302dc077487cc0720880bf6f5ba8bea24868b9f8f810b9ed1576b8ff43c1b8367abab7b2c0b4b5d02aaab1933fc9ac152bebaa89d0fba99ddf91a8ec8e81a7ab780fa680be7ca49bf322a4596e9fa37fba5aa1a5a300a16b505a9d3790179cef67aa9cd6d8199a9f64db9a399f08992e7d9898193e3892822fad918236a8916dc8d89106606190a679798fb073138f8ce38e8f49a3d18d83a9948c3538198a77756c8a74f1978a319db08945fb2f880bb09286ddb7c3863c143c836cde818345c41a82595773823aa2aa807e8a0a80115a347f38ea7d7eafec1e7e31da8e7c429a5b768a33d7754c101e738ab90b72a5407f71b207c86dd94b5f
  | 5, 2 => 0xffe885c4ff75c79dfe9d57e6fba707c4fb87e1d9faa66b92fa659c77fa43fcd5f5c3c714f57cdc3bf4b07d87f13f1f31eff38b24ed3db8c8ec7c5cedebf1e6bbea134b72ea113a7be880c665e6a66333e49406ebe2ba3dbbdfaf72fddd3270b4dd2fbb94dcd2efc7dc5ba502dbe293f2dadfd5b6d7029b72d4f536b0d4290ab4d2afae21d1d44c5cd1d3f9cdd0ecd2fecf9b747ecea69ba2ce90530ecd522a8fc7f6889a
  | 6, 0 => 0xf57807b5ed3db8c8e880c665dd367023d261d02dc53b6b27bfffe9abb7e44f87b59c5248b4c3e291b1cd926faad70832a36443739aba91968bd0500c74dc751e701f82bb6dd94b5f6545fb9a50c5ef8645b36e39409e00173c629ee73993692c396c4ec538612d5522075501184535cf12bd68c8083aa635043193b6
  | 7, 0 => 0xa36443732b02ffc9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xc561e3
  | 4, 0 => 0x90c13994909cf074909cf09490ad39e43c5ca864909cf08490cd61e48478a8646a9d1064911d39e4909cf11490f5115492d0f1549094f0844e78c86499223a74
  | 4, 1 => 0x829cf06492d13a2490b0f164909cf194909d21e46c9cf06484a4f0644e8850647c9c30349b31f2749094f194589cf06468a110649078a8a4972138a49921ea74
  | 4, 2 => 0x8ec53a24909cd97490b938e44e88406490f8f154910949e48e9d1064689d10549078a88490a939e49921f1543c54906490d139d4909cf0d43c54706490b129e4
  | 4, 3 => 0x8494f064910939d4909cd19484a510646878a8646898f0649088a8a498f9e2744e78506490b0f15468b938647cc53a247a9d10649078c95468c539e49098f0e4
  | 4, 4 => 0x90a93a2498f938648cc53a2491161274909cf0b4992138a4849cf06490f9382490b1116490d0f144909d1194909d222492d139e47c88a8649108f134909cf184
  | 4, 5 => 0x709cf064910139e4909cf0c4910e127491094a247c9cf064629cf174689d11044e784064970929e4
  | 5, 0 => 0x90d13a21eb2213b4e79404c90f93a4884c139e5689cf1a0cb2162744794034629d1248689cf19598d13a20caeda2744195a294e783280910939e4009cf0e0c8d182744196648689d0acd689cf065
  | 5, 1 => 0x90f939e2cad139f3c1964343c5432c84e88d175909d29e2ea024384e7927c86878aacd90d129e590d13a33ca0243e4e7926484e78bac84e78b9659109a1e2aa024273c211a27447832c868b53a25
  | 5, 2 => 0x909cf170cb21a273c056441689cf2c8849cf085910939e0cb218273c3964424e8902c8689cf1a59b21f2744a01a222a1900484e78ca4f910939e5689cf0604b21a294e7964344e78dacd90d139e5
  | 5, 3 => 0x910939e32a0242744291a274484328090b139e49ad139e34ad13a20c0d65c86878aac84e94f0e59b31a2744b3a4344e896439689d1280849d1064a121a273ca0241e2e5524273c5872809108f154
  | 5, 4 => 0x120f151c921a3044555a273c5832cd90d0f1559921a334ea9d11e2e195db44e7832c84e78706501220a73c8d18273c195a27468832807c9d106497221273cb21a273c0964427e9d1280689cf064
  | 5, 5 => 0x120f1524921a2d4e7964344e787ac868cd39e5689d29e0cb21a1e345565c8689cd2b4529d10656ed139e0cb32434445566b44e8832c88ecd3a2590fda273cb21a314e8964273c5caac876d11155
  | 5, 6 => 0x972139e1cb3da273c1964424e78d2cc90eda275909d1172ca024274421264868c13acc91093a259b2139e2ea024474e8921344e7832c86888f155910982744b364424e79643e669d12c8689cf135
  | 5, 7 => 0x90d14a744b21bb44e7940487a9d124c90f93a259109a253cb21f3c4e896434445432cb689d29e59921a273cb2139e2a3940343c543250910939e591093a23cb21a27468964273c68bac868bd39e5
  | 5, 8 => 0x90d139e38b21a1e2a4d64273c6872c86878a8f5689cf0608b21c27447964344e880a804e78b86490d139e00b21cb44e7964424e8832c8609d10e5010939e0c9364273c3964344e88d2c874d139e5
  | 5, 9 => 0x90cd39e2ea0243e445500488494f2487c9d10650121a1e2a8d139e2a1940486898f24884fd39e590d139e10b21a273c196434649d12c86889095568cd3a20ca024273c2925b44e78328090d17274
  | 5, 10 => 0x4a90d139e59088f172ab21db43c5564346078aac8849d121568cd8a744b222424e7964344e8812c870d139e5
  | 6, 0 => 0x243444550048689d10650001a273c1924344e88f1660121a2744794048689cf1a501324344e89404876d13a2500024273c39004868c13a2501364344e794048689cf1550121a334e89404b90d139e500024273c5d0000910939e4
  | 6, 1 => 0x689d106400024343c550048689cf065013e4344e79404884d139e50121a274a79404d90d13a250121a273c5940484e88f1750121db44e79404868c139e5000243e4e89000090d139e40121a274485400091093a24
  | 7, 0 => 0x90d139e490d13a24
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x20002000200020000a0a00000a0a0000a0a000002020000a0200000a02000080a0000080a000020200000202000000a00000a0a000000a0000000a00000020000000200000000a0a0a0a00000000a080a0800000000a000a000000000080808080000000020202020000000000a000a000000000000a0a
  | 1 => 0x20202020a0a0a0a20202020202020220202020202020020202020202000020202020200020020202020000000020202000202020020202000202000020200000202000020002000200020000a000a000a000a00a000a0002000200a000a0000000000a0000000a0000008000a0008000a00200020a0a0a0a
  | 2 => 0xa020a020a000a00a020a0202020202a020a0200000000a020a000a020a00a020a0002020000a000a020a000a02a000a000a0a0a0aa000a000a080a08a000a000a000a00a000a0002000200a000a0000000000808080a0808080a80808080a0a0a0a808080808080808808080800000000808080008080800
  | 3 => 0xa0a0a0000000000a0a08080a0a0808a0a08080a0a0000a0a080800000000a0a02020a0a0202a0a02020a0a0000a0a020200000000a0a02000a0a0200a0a00000a0a0a0aa0a00000a0a0a00a0a00000a0a0808a0a00000a0a0000a080a080a080a08a080a080a000a00a080a0800000000a020a020a020a02
  | 4 => 0xa0a0a0a0a0a0000a0a0a0a0a080a08a0a0a0a0a000a00a0a0a0a08080808a0a0a0a02020202a0a0a0a02000200a0a0a0a00020002a0a0a0a00000000a0a0a080a0a0a08a0a0a080a0a0000a0a0a0808080808a0a0a020a0a0a02a0a0a0202020202a0a0a000a0a0a00a0a0a000a0a0000a0a0a0002020200
  | 5 => 0xa0a0a0a0a0a0a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc29a61920306414002582218cd9a68002582218cd9a680001802080c8228002402010c118400001802080c8228002582218cd9a68002402010c11840000000000000000544bc436d1ec6ad14418424d0e82a914418424d0e82a9000000000000000544bc436d1ec6ad400a401201044040001802080c8228
  | 1 => 0xd6dbe5b6d3ee6bdd6dbe5b6d3ee6bdd6dbe5b6d3ee6bdd6da6596532649596d1a5a4d2ea2b9829021800202010d6dbe5b6d3ee6bdd6da65965326495d6da6596532649514418424d0e82a9ebbe7bdb2f17d56ebbe7bdb2f17d56abb43bc92e13952eb9a79da230651629241a492c11942d6dbe5b6d3ee6bd
  | 2 => 0x96d1a5a4d2ea2b9d6dbe5b6d3ee6bd829021800202010d6dbe5b6d3ee6bdd6da6596532649514418424d0e82a9544bc436d1ec6ad14418424d0e82a914418424d0e82a914418424d0e82a900000000000000029241a492c119427d6fde7ffdfdfef29241a492c1194229241a492c11942290018482000102
  | 3 => 0xab9039c82202112fffe7fdf7f37dd7fffe7fdf7f37dd7abb43bc92e13952ffdbfdfef3ee7bfffda7dde7326597ab9039c82202112ffdbfdfef3ee7bfffdbfdfef3ee7bfffdbfdfef3ee7bfffda7dde7326597ffda7dde73265973d659e6dfcf9beb3d659e6dfcf9beb29241a492c11942d6dbe5b6d3ee6bd
  | 4 => 0xfffe7fdf7f37dd7bff5bfedfefbbfbbff5bfedfefbbfbabb43bc92e13952fffffffffffffffbff5bfedfefbbfbebbe7bdb2f17d56abb43bc92e13952ffffffffffffffffffe7fdf7f37dd7abb43bc92e13952ffdbfdfef3ee7bfffdbfdfef3ee7bfffdbfdfef3ee7bfffda7dde7326597ffdbfdfef3ee7bf
  | 5 => 0xfffffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x24002e028002e00ff5a3ef79843e6865522ec29842e48ed5a2ec79842e68fe583e778043e6025022e829802e08be083e378003e2036003e328003e0024002e028002e00ba8d3735640d7259a8d1135640d125888c0005200c0219a8d1135640d125200026000000600320137304401704ba0836350001620
  | 1 => 0xbfaf3fbffd8ffbd25222e8a9982e980522088a99828980522088a99828980522088a99828980522088a998289801220088198009801220088198009800200008018009001220088198009836013f32c403f0424002e028002e0004000802800280000010100440010436013f32c403f04be8d3f37e40ff25
  | 2 => 0xcdfec8cfbbfe8fb6572eeca9bf2eda4572c8ca9bf28dac9fec0cd3bfc0fb4172c0c81bf00daedfeeecfbbfeefbfbfff7fd7ffd7ffdbffd1fd7ffd1ffc9fec0cd3bfc0fb4172c0c81bf00da4172c0c81bf00dafeddff77e67ff67faddf775667d767daddd175667d1674050c0400270042c8ddc145667c167
  | 3 => 0x4172c0c81bf00dadafdd17d67fd1f740f5c14867fc1d74070c04803f00d225a7ef8affbef9f05a7c98affbe99f0522c88a9bb289a01a7c1887fbc19fbaadf73d67bd7b788adc10d67bc1b79aadd13d67bd1b700a5c10867bc197dbffd1fd7ffd1ffc9fec0cd3bfc0fb4172c0c81bf00daedfeeecfbbfeefb
  | 4 => 0x45f7c9cafffe9dfdfffd9ffffff9ffcdfec8cfbbfe8fbdfffd9ffffff9ff6572eeca9bf2eda4572c8ca9bf28da6572eeca9bf2eda4572c8ca9bf28dadbffd1fd7ffd1ff41f7c1c87ffc1dfdbffd1fd7ffd1ffedffefcffffefff6572eeca9bf2edac9ffc1cd7ffc1ff41f7c1c87ffc1df4172c0c81bf00da
  | 5 => 0xcdffc9cffffe9ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2040800081010001840c00061020001840400051020001440400041030000840c00021020000840400000040000000c0000002000000040000000
  | 1 => 0x212480c080a2020202480c08062020023440c004d1030013040c004910300124408000e1030002840c000a102000284040009103000244080008103
  | 2 => 0x5102880d30492031212480c48092031113080c44492031102880c38492030e02880c38062030e00880c28062030a01880828022030612480c1802203
  | 3 => 0xd101080f40052039113080e40062039000880e3005202
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
  | 4 => 115
  | 5 => 231
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7e31da8e7db0b2b07b291a7a79479bfa78dddb8777fc75ac76c7fdab74dc751e7390a31171c0d860716cfff26e3185cf6dedf24e6dd94b5f6cce8174674e2f536713a5b1661e0d27636d3e58604643c15d808c485a4e6a7758a6ef0b573daae1564557f852141b8a50c8497d4e0b090b4cbf36fe47a8c1534352e37342061e5641dcb1d44108616e40cde7993f517d0a3dfd0bd73ba5f6a83993692c38d88c2633334fbe307bfb582eea8cca2ccc9d452c3025ff2b0a97522b02ffc927938a9d270930e9270540b025bd5edc23384bdc2096f2c21920f2fe14a1161813a716f3121dc93f1099a9730d64358c0b0b9ad7083aa63505d096e4043193b604087118
  | 4, 1 => 0xfa8d87e3fa5fc423f57807b5f2fadf36f13f1f31f12545c9ed592fafed3db8c8ebf1e6bbe7e50017e6c8dcffe41fed27e395faeae2d1abc1dfaf72fddd2fbb94d9b2d7e0d7ab9416d5a9c561d598da9ad580a2c3d2afae21d097754fc80b4fe3ba0ae1c7b92f2b43b3cee255b33b6928af3246f3ab949368ab5dde1baad70832aab23fe5a8cc4379a74bd074a3935b45a37fba5aa3644373a17fc0f5a01ecd4d9cef67aa9b45d34993fad782918236a8908d45d58ed0d4fd8e00594a8bd0500c8ba72d6e89fcf325836cde81
  | 5, 0 => 0x3d6ee7003c629ee73c1396b13b0ff1a73a6518883993692c396c4ec5373832ef3604484035ae16de33547b9a30e9b74f3062a66c302eda492feb5a8a2fc3f2302f4a34652d67a4a42b02ffc9297a19c028a37bf22789a34326dbf03d2608bb6a258e06762475946f220755012137088a20cd39ee20bb82f420445801200d37e31b99e1401a8e99ff199a45531922bea01920f2fe18b19fca18169a57174f2f6916d47a7516a3f5311688d06d15d8fdca13d3f46f131bd54012bd68c80f14e07c0e9a2b880c8d93860c0cf47b0bab32a40b0b9ad70abfb2f70a73619a0a1b4e0c09d95f00083aa63508014fc407c3a5a3064ea8740552c14a02f2ab5101bdc4dc
  | 5, 1 => 0x8c754d388bd0500c8ba72d6e86c3088a83eb67dd8320f6a182d4a54482af25fc7ee44f057912861278dddb8777f238027793cb8a74dc751e741b1943736595dc7347fa10727cf14770246d0f701f82bb6bd535516b1fa4216acce67268d7286a6890f5e667f72378672f965965ee23b464d52c7963fa6158621eab2461bb1e135fb2731f5ea157c85e099f025c2f124e5b4b0c105a008c8359d769e558f02f33563eeb15562f0f64547b9490544141ea519d1af850c5ef864dd1bd314d9f76f64d95fe8d4cda277d4b8ba52c4af3084a495eec8347a8c1534659e27f46365a64440ed52d437c4c95427fa040420cd2e541ea3e44413002d83f830bdd3e7d7e31
  | 5, 2 => 0xd27d4714d261d02dd238ad8fd15172ddd12de57ed0ab9813d099f7efd033a8caccae2fe6cc889b51cbfed5a5cbecf464ca1e5c96c64bd2e1c53b6b27c4c0b633c2e0b9fec207920dc1322582bfffe9abbde8f993bc36a750b940572eb7e44f87b78a16e0b59c5248b5527433b50660fab4c3e291b1cd926fb0b4128eaeaea1ceae7aac93ae745b88ada777c0ad0d7526abec8b74aba7e00ca9a61157a958d854a82535daa74bd074a4f1db02a3644373a2c9a488a0dfea98a08aaec6a00902429e42b1879d2fef2a9a5c251e99984c3498f8366c97eaa2c09638e7de942c4fdc93abb0d1934ce2fa91ba0a629184024a8fd9628b8fa00c1a8f35be1f8ea784f3
  | 5, 3 => 0xff3287e0ff06e348febb771ffe5a1829fcfdd243fb63c807fa1bad9df8a62aebf7c32965f5b7fd6df57807b5f373f1a7f26ba2c8f1e4e892f1688853f14baffaeaf3ac8ae959da69e7a3b382e7512f75e6f5153fe33411f9e14098e4e1386c14e03b54d7df90da03ddb02deedd367023dca196bddb937fb7d93bd74ed7e41e6fd6cd25d0d66ae2acd5a9c561d5707987d534bae3d319eedfd291c4a0
  | 6, 0 => 0xf373f1a7ddb02deed66ae2acc4c0b633c1322582a9a6115791ba0a628fd9628b8f6261f983cc8ebf790744a9654eea4464d52c7962258ea45f2f3e825e099f025a008c834cda277d4c5f72893f830bdd2b02ffc907c3a5a3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x146780b8418d05e14e3a502c14078671414ea1c0051464c0184326175880302bc17850c514615da721467abd24c737de
  | 4, 1 => 0x1c11638570c80508912370614c0611a3780142714101709484786c2d1c64ea08570b00562725c
  | 5, 0 => 0x10614500600618004f1801945060c915c185194140045700000180305453500186500005705006302046046006501005
  | 5, 1 => 0x19850618614518104000d4c624501614a0001850466c1046713094018501197141707141799146506182194146386046
  | 5, 2 => 0x10678018000124518430514630655a4c000508610218018c08a04104134678614705e14500400018430100640008078f
  | 5, 3 => 0x14500600114019620000618408230609100514619730c191181054246
  | 6, 0 => 0x461860810820860820800020810810c6
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_173 roots_173 4 s ws hint
  | 1 => checkCutEntry dom_249 roots_249 5 s ws hint
  | 2 => checkCutEntry dom_260 roots_260 6 s ws hint
  | 3 => checkCutEntry dom_261 roots_261 7 s ws hint
  | 4 => checkCutEntry dom_265 roots_265 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_270 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_173 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_249 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_260 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_261 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_265 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_270 goalM u ys) : RunD dom_270 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_270 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 90 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 90 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_168 : ∀ i, 168 ≤ i → i < 169 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 169 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_270.map (· &&& dom_270)).sublists.all
  (rootCheck dom_270 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_270 roots_270 goal_270 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_270

theorem low_270 : Lower dom_270 roots_270 goal_270 8 := S_270.noCircuit

def dom_271 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_271 : Nat := 0xaa00aa02a808a80a
def roots_271 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_271 : Lower dom_271 roots_271 goal_271 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 1, 5)] (by decide +kernel) (by decide +kernel) low_270

def dom_274 : Nat := 0xaa00aa00aa00aa
def goal_274 : Nat := 0x20008000a
def roots_274 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_274 : Lower dom_274 roots_274 goal_274 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 1, 5)] (by decide +kernel) (by decide +kernel) low_249

def dom_287 : Nat := 0xaa00aa
def goal_287 : Nat := 0x8000a
def roots_287 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_287
def pairsG : List (Nat × Nat) := [(17, 19), (17, 1), (7, 3), (5, 1), (23, 19), (5, 3), (17, 3), (21, 19), (7, 19), (23, 3), (21, 1), (7, 1), (5, 19), (21, 3), (23, 1)]
def r1sG : List Nat := [0x11, 0x11, 0x7, 0x5, 0x17, 0x5, 0x11, 0x15, 0x7, 0x17, 0x15, 0x7, 0x5, 0x15, 0x17]
def r2sG : List Nat := [0x13, 0x1, 0x3, 0x1, 0x13, 0x3, 0x3, 0x13, 0x13, 0x3, 0x1, 0x1, 0x13, 0x3, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x50505010101, 0x70707010101, 0x111111010101]
def goalM : Nat := goal_287 &&& dom_287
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
  | 0 => 0x19b4ffde4b14
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x464400033f5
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_287 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_287 goalM u ys) : RunD dom_287 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_287 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_287.map (· &&& dom_287)).sublists.all
  (rootCheck dom_287 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_287 roots_287 goal_287 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_287

theorem low_287 : Lower dom_287 roots_287 goal_287 4 := S_287.noCircuit

def dom_301 : Nat := 0xaaaa0000aaaa
def goal_301 : Nat := 0xaa020000a80a
def roots_301 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_301 : Lower dom_301 roots_301 goal_301 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0, 1, 5)] (by decide +kernel) (by decide +kernel) low_260

def dom_303 : Nat := 0xaaaa
def goal_303 : Nat := 0xa80a
def roots_303 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_303 : Lower dom_303 roots_303 goal_303 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888, 9, 11)] (by decide +kernel) (by decide +kernel) low_191

def dom_306 : Nat := 0xaaaa0000aaaa
def goal_306 : Nat := 0xaa020000a80a
def roots_306 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_306
def pairsG : List (Nat × Nat) := [(9, 41), (9, 11), (5, 13), (37, 45), (7, 15), (35, 43), (39, 47), (9, 13), (37, 33), (9, 1), (35, 33), (7, 3), (35, 3), (5, 1), (37, 47), (9, 45), (9, 15), (35, 47), (9, 43), (5, 45), (7, 47), (5, 15), (35, 41), (39, 43), (5, 3), (7, 13), (9, 33), (35, 11), (37, 41), (37, 13), (7, 11), (9, 3), (39, 45), (5, 33), (39, 15), (35, 1), (39, 3), (37, 1), (7, 1), (39, 33), (9, 47), (5, 47), (37, 15), (35, 45), (7, 43), (35, 15), (5, 41), (7, 45), (5, 11), (37, 43), (39, 13), (7, 33), (39, 41), (39, 11), (37, 3), (39, 1), (5, 43), (37, 11), (35, 13), (7, 41)]
def r1sG : List Nat := [0x9, 0x9, 0x5, 0x25, 0x7, 0x23, 0x27, 0x9, 0x25, 0x9, 0x23, 0x7, 0x23, 0x5, 0x25, 0x9, 0x9, 0x23, 0x9, 0x5, 0x7, 0x5, 0x23, 0x27, 0x5, 0x7, 0x9, 0x23, 0x25, 0x25, 0x7, 0x9, 0x27, 0x5, 0x27, 0x23, 0x27, 0x25, 0x7, 0x27, 0x9, 0x5, 0x25, 0x23, 0x7, 0x23, 0x5, 0x7, 0x5, 0x25, 0x27, 0x7, 0x27, 0x27, 0x25, 0x27, 0x5, 0x25, 0x23, 0x7]
def r2sG : List Nat := [0x29, 0xb, 0xd, 0x2d, 0xf, 0x2b, 0x2f, 0xd, 0x21, 0x1, 0x21, 0x3, 0x3, 0x1, 0x2f, 0x2d, 0xf, 0x2f, 0x2b, 0x2d, 0x2f, 0xf, 0x29, 0x2b, 0x3, 0xd, 0x21, 0xb, 0x29, 0xd, 0xb, 0x3, 0x2d, 0x21, 0xf, 0x1, 0x3, 0x1, 0x1, 0x21, 0x2f, 0x2f, 0xf, 0x2d, 0x2b, 0xf, 0x29, 0x2d, 0xb, 0x2b, 0xd, 0x21, 0x29, 0xb, 0x3, 0x1, 0x2b, 0xb, 0xd, 0x29]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x50505010101, 0x70707010101, 0x90909010101]
def goalM : Nat := goal_306 &&& dom_306
def NN : Nat → Nat
  | 3 => 20
  | 4 => 83
  | 5 => 127
  | 6 => 31
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8eaf3ad78accccd881ac2d2f785338826f83c1f26de43fa46ad0bd9758b925db55b190bd513aa36450a05c1f4b1a69863d4770a336db6a3732d48c0432c34cac28551acd255e79010d4191d703950248
  | 4, 0 => 0x938d19588da4c38f81f051d880201abf7e790c7d7dd9cc7e7d8f3e297c5941a97bddf6eb7b826ab17b422b4377f87c5a722695f06fe6ad096cb58c296c0d73b9654f9ef364dbbe1b645d4c1b626c0f745ec451045d38a5b25cd77ef05809fe7f53c9825652c67c3951f3eb154df96d4f4b1c021e48e14d14410cf514408753c33dbe415a3b89cc533b32ddce3a96c8c938478d2137a57661353ee31a32c0fbac2f857602273483dd2717cc632556e915243de211220ccb2421490d931ecfd5ba1e0d41c41afc8a7717924e9916e8f99713f23210129a5bd310bcc10b0fcd8d110d8fe75908aeda190417138c03f2a17603a438380244dd9a007b0c6c007942d2
  | 4, 1 => 0xfb8df353f5e234bcdfc95182d92cf3e4d4c3c417d1c6a287cf06854ec014875db7520b9cad4561a4a96c5a76a3aefc32a0ffd65d9fc16e4e9f0e865f97fb580a9685369a963d301893aa505c
  | 5, 0 => 0x4b1e87114910896d468138024531110a447f86b744529bb54435507c3fb65a773f5839323e62a4a23e620ffd3a832c3f3964888d393b46ba379624a136d77a2835f3f44435ed4332356e52f33523e7be3499362532a5408a30cc18af2f81f1942df5cbb72ddd67d92db21b672d4f87ab2b0f27292ac06e28271919d6255ac40d24394684230609c5216dc62d1f5c2f3a1df178af19baad29195d203f18d4b98b17e90e88163887b915ed2c80144bb5a513b6d4ea11d93a2211697325112ba9140ffc66bf0f99bd9a0f0cc85e0e11eb060bd7331f0b1d6bd60908f01f084d03e2083c595c05eb366f05e3b6e2029d577a027f67d601c37b990163a3350011042c
  | 5, 1 => 0xfb8df353d514f1ded4c7e645cf06854ec6868a0dc600e8bcb42483cbb3022a08ac465bbcaaa773f8a8a8b0f1a5681968a49151f5a3d45ca9a26bcfeba22c60d49e8c57889d6890ec9cbcf1e299e35f3396a51649919cb59d8f1a4eed8ec999718c3c1cfa8bf7317e884223c285e8875f83d3cbd88177f8648019d4c97d24ff707bd4d8787bb9ab607aac0d0879242edd7788be12773d71857315f3a76bd085706b6127a36afb5d8a691c8b47690cf64a684619ca643f8f3e64224f8b63c279d06122a0a55e5069215db3a7115c35e1045b1a24075afef6ef578cacb456858b0a523b86b3510fbc9d50df9d2850c470104edd02294ec62b9f4e33937a
  | 6, 0 => 0xe9497acfe56a026cd8e1fce2b3022a08a112c9179c9c0c9b8c8928936afb5d8a662b543659a6e38a537e3c3b521c4db54ef8febf44825c1543c66fd8426b9e373499362533490f2d332de2152bbe7958289b2a62226f943f1bb3c5f31b36b08516558be611d93a220f06654e0e2034b00df9c1bf0cd00db80c0976d2
  | 7, 0 => 0xf9dfd4ec64149658226f943f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x7ae009b86410e4bd2c6f5c0337ce021d26e48e93d206f508d3a8e091b7242ceabd306f5c3332c4821ca7a10e93d72725eb13
  | 3, 1 => 0xa4f4b9bf7008e4bd3676253d3
  | 4, 0 => 0x56a509248af5a0b4529090947abcb0b4a4f4b144a52dc314a52deb14a4f54a049919eaf40149eb737aa54244525890b47ae1a0b492f54a147ae070b4acf5b8b4
  | 4, 1 => 0xa52109247aa51884b0f5c0b4ab49e96498f57294a4fdeb8484f509a47ae1b04488f548b4a4e0b124529490b4a4f4b124a529eb84a4f5c0c47ae18844a4e10924
  | 4, 2 => 0x98f5c2a498f54a04a4f4b0440125ea13a52dc1247a90c8b499190924a4f4b154991dea44a4f5c024b149c31498f54a549725eb84a4f5c134a4f55244a4f5c084
  | 4, 3 => 0x7a90d094a525eb84528c90b47ae108440148b12390e188b47ae058a4991dea147aa4f8b4014a53d37af1c364a52de964ab4a5bd4ad31eb747ad5a24486f54a14
  | 4, 4 => 0xa4f58964a4f5c1e4a4f5c3047aa52094426890b4b149e964a4f521c4a749e964b349eb84a505e9649af54a1490f50844a8f5c31498a52924a4f549f4a4f1c124
  | 4, 5 => 0x528490b47ae150b400f4b043
  | 5, 0 => 0x529111216b31eba5ea562bd48685acc7ad120b5b0f54a416b31eaf52496624426892cc7a84d9a58b09ea948b41ea9482d662c52849280a4f5c04499154a424b322bd526d5ebc52905abd52904065
  | 5, 1 => 0x9d31ea942b31ea942796629427492bd52845885ad45ea948b15eb8522d663d52903aa948485805a4f5c2416a0294b7ae10052528492009919ea1498e14a124b31ea942496b3d5284ead27aa52085
  | 5, 2 => 0x98f552948a000527a58e63d70a442bd52905855ad31ea942b32429424962c27aa50a809884d124a3314a424b5a63d5ea55eb152905ad77aa520b599154a124b31ea434216acc7aa50abd58a520b5
  | 5, 3 => 0x149ebc708f5c29242d6b517aa50ad17ae148b5529d21216b49ebc5285674c529092cc7aa52005529090b10af521a242d40527ae05a517a90d0b500f54a3168f54a41625693d52845ad290f520b5
  | 5, 4 => 0x98a521b24b59ea4342d6abd70a45abd528458557aa532416b3243d702d643d70905ac07aa520b5a3314a124b314a124455ea442685acc7aa508457aa522108b59eba52856c527aa50abd529058a5
  | 5, 5 => 0xad314a124b31c29242d5c2948485ac87aa508b57ae148b0ea01ea1342d003d528422457aa508b5acf5c2916b31ea94e91404c5284924c7aa508e598f5da948b31ea94201404c5ea4923d70a4b0b5
  | 5, 6 => 0x98f54a438b45ea9422d663d4274d2d798f54a4598f56a942af5c29442d663d76a50ac57aa5209598f54a110b39ea9482d5ea444685acc5290900598f57a916b49ea9427540487ae05a4c7aa508f5
  | 5, 7 => 0x14a1242d14a442485ace529090b500f54a4128f5529482d5eb8522c42cc8cf54a1500f54a116801eaf522d27cc7aa522cc7aa52095a4f54a43cb31ea948156c4c7aa50abd528490b5
  | 6, 0 => 0x26294849005698f54a150131eb8522d403d70a520b59921ea9482d804c7a90d0b5000263d5285000098f57a940131ea9486d404c7ae94a150131ea9424940527aa520b5ad31ea94885805198f54a1598f5c29482d805698f54a45
  | 6, 1 => 0x4c7aa52125014663d5291404c7aa509d50001ea9422d263d529110b60159ea9482d403d529108b500026294249263d529108b60001eb8522d263d529090b60121ea9482d40007a90d0b401314a44249404c7aa509b5
  | 7, 0 => 0x263d5291263d52905a8098f54a14
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2200000022000a0000000a000200000a0a00020000000200000000aaaa00000000aaa000000000aa8800000000aa0000000000a8a8000000008888000000002222000000000a0a000000000a08000000000a0000000000020a0000000000aa
  | 1 => 0x2222000022002222000020202222000000002220000022202200000022000a0a00000a0a020a0000020a020200000a0a02020000020a02020000020202020000000002000000020000aa00000aaa00aa000000aa00aa0000000000a8000008a8
  | 2 => 0xa2a20000a2a2a2a20000a2a0a2a20000a0a0a0aa0000a0aaa0a00000aaaaa0a00000aaa0a0a00000a0a0a0800000aa8888aa000088aa88880000aa888888000088aa888800008888888800008800880000008800222200002222222200002220
  | 3 => 0xaa000000aa0aaa000000aa08aa000000aa00aa000000a000aa0000008800aa0000000000a8a80000a8aaa8a80000a8a8a8a80000a8a0a8a80000a0a0a8a00000aaaaa8a00000a8a0a8000000aa0aa8000000aa00a8000000a800a8000000a000
  | 4 => 0xaaaa00002200aaaa000000aaaaaa00000022aaaa00000000aaa80000aaa8aaa80000a8a8aaa80000a0a0aaa00000aaa0aaa00000a8a0aaa00000a0a0aa880000aa88aa880000a888aa880000a080aa8800000000aa020000aa02aa000000aa88
  | 5 => 0xaaaa0000aaa8aaaa0000aaa0aaaa0000aa88aaaa0000aa00aaaa0000a8a8aaaa0000a8a0aaaa0000a2a2aaaa0000a0a0aaaa00008888aaaa00008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x34346223128610c400280808421420000010084058283000000000000000909d342c73daa97909d342c73daa978089140c6158a93000010084058283909d242433828148089040421008101014302852da287000010084058283000010084058283000010084058283000010084058283909d24243382814
  | 1 => 0x2420520b405c38b34346223128610c2420420300041083434722b52de38f00001008405828340029088c4796a340029088c4796a3000010084058283000010084058283000010084058283000000000000000000010084058283fffffffffffffffffffeff7bfa7d7c6f62cbd38c25568ffffeff7bfa7d7c
  | 2 => 0xbffd7f7f7bdebdfbffd7f7f7bdebdfbffd6f773b8695cffffeff7bfa7d7cbffd7f7f7bdebdfbffd7f7f7bdebdfbffd6f773b8695c8bc91d5c6958ad3ffffeff7bfa7d7ccbcb9ddced79ef3dbdfadf4bfa3c74cbcb8dd4ad21c704b4289d08c214600000000000000003434722b52de38f3434722b52de38f
  | 3 => 0x10084058283000010084058283000010084058283000000000000000000000000000000000000000000000ffffeff7bfa7d7cffffeff7bfa7d7cffffeff7bfa7d7cffffeff7bfa7d7cbffd7f7f7bdebdfbffd6f773b8695c000010084058283000010084058283000000000000000000000000000000
  | 4 => 0x6f62dbdbcc7d7ebffffeff7bfa7d7c7f76ebf39ea756c6f62cbd38c25568fffffffffffffffffffeff7bfa7d7cffffeff7bfa7d7cbffd7f7f7bdebdfbffd6f773b8695cbffd6f773b8695ccbcb9ddced79ef3cbcb8dd4ad21c70cbcb8dd4ad21c704b4289d08c214600000100840582838089140c6158a93
  | 5 => 0xffffffffffffffffffffffffffffffefebdfdfed7dffb6f62dbdbcc7d7ebffffeff7bfa7d7cffffeff7bfa7d7cfffffffffffffffffffeff7bfa7d7cefebcfd7ad25d786f62cbd38c25568
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8800ea040027000c800fa85003f002e900facd003f0208800ea040027006e5247ceb213a9662524046a2100966652414eb21189662524046a2100966652414eb2118962612414c92118124840068220022842e10078c9003a022610010c90018022210000480000020c0007881003a000c0007881003a00
  | 1 => 0xc1cc8833648858dc1cc8833648858d818c88314488509c14c8013248808dc14c8013248808dbfb50faddc43f238d840fa95403f01af940fadd403f038d840fa95403f0189840ea144027018184082144005018104000104000012e900facd003f020c800fa85003f000080082040005002610010c9001802
  | 2 => 0xc9cefef367be7ddc1cef87367bc5ddc1cef87367bc5dd4ccafffa73bffdc6e5af7deb3bfade625af056a3bc0de404af05223bc0dc665af15eb3bd8de3eb37fecdb77f727673714ebb758f63e3377cc9b77a723633714c9b75872323370448b74072323370448b74072c9cc8eb3648a78dc1cc8833648858d
  | 3 => 0xff7ff7dfbfffafff77ff15fbffd8fff37ff057affc0ffd16ff0532ffc0fdb33ff0558ffc07b912db0110dec0697e7bf7debbffafe767bf15ebbfd8fe727bf056abfc0fe506bf0522bfc0fc7e7bf7debbffafe727bf056abfc0fe7e7bf7debbffafe727bf056abfc0fe727bf056abfc0fe506bf0522bfc0fc
  | 4 => 0xd1edb8336dec5ed9dadbfb95deff6999adbeb14dee76991adb8314dec569f77ff15fbffd8fff77ff15fbffd8ffd16ff0532ffc0fdf37ff057affc0fff37ff057affc0ffd16ff0532ffc0fdf77ff15fbffd8fff77ff15fbffd8ffd16ff0532ffc0fd912db0110dec069fbfffef7effe7fff77ff15fbffd8ff
  | 5 => 0xf7fff97ffffddfff3fff877effc5fff7fff97ffffddfff3fff877effc5fff7fff97ffffddfff3fff877effc5ffd9effef36ffe7fdd1eff8736ffc5fdb7bff97ddffdd7bb3bff875cffc57b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1020600000204080000030818000006102000000c20200000184000000028818000005101000000420600000084080000010808000002100000000000600000000080000000008000000000
  | 1 => 0x500440400051348080004051008000806201000011a20400001344080000248810000048100000001c2040000034408000005081800000a102000001420200000284000000048808000009100
  | 2 => 0x68012404005102080800a2011010013449202002681040600120148080022461010003806202000700a404000e008808001a2410080034482000006092402000a0188080014031008002805202
  | 3 => 0x2a9a004981160144d302
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 90 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 26 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 90 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 90 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 90 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 90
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
  | 2 => 1
  | 3 => 12
  | 4 => 88
  | 5 => 234
  | 6 => 41
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x8881ed7e
  | 3, 0 => 0xd3d468dabe72ce797b826ab164fed72d626c0f7439dc502135ed4332293d32e01cb917dc10ceef5d08aeda1900b7cec3
  | 4, 0 => 0x7ad8703a7788be1276c8bd4f7343ee6a71c4ed9d70ccefc67081a339706512086e85b42f6d2238786cfbd7976afb5d8a66b940df643f8f3e631341405cff7eb65be3d6fe5a2bbeb259a6e38a5900de2c587c005357b040615478eb934ef8febf48288fbd48012ab047a6a44245e9ac19430fe79d4278673f426b9e373cebf41c3bc4058f3aeecd5b3964888d3804011037e69fb7374e64e435b2434a35ae13a22f81f1942f20810e2dd227cc2ad4426229d3f9b929be211f297b228928c62348286ab5ae259fbb13226f943f1bb3c5f316b0f0d215ed2c80153ad4f1144bb5a51270677011a0170c0f3a9e180f315e340d2283f708c86d4506f23241029d577a
  | 4, 1 => 0xf9dfd4ece8fb4942d88ee1bcd42d4e91d3b6426dcec5aa2dcca2b8bcba50b6e8b52904f6b49ffbbcb3022a08adb44d1cac465bbca9f519eba3dd299a9fbaab8b9ef7d1bd989f17da9612848e9525bfd690b45908861e5b09854472be7c4e8c1b
  | 5, 0 => 0x226f943f225681e521cabb602150c68a206b0ed71e2d77941d6ad2bf1d51b4de1d375bc21d30f1011cb9b11a1cb7284e1c2f9d2b1bc0cf931bb3c5f31b8c19871b3cd1d41b36b0851a02b5ba19caf9d9194bbe581850bb26184af99318043ba017ff18f517618c3817267a9216a2e1bf16558be614c9c8d713e0fefa1387f042133533141334463c12eb871811d3c94c11a0170c119dbbc311511b5610de34bc0e442e2f0df9c1bf0d90496d0d70aa6a0d2c9df90c7b43570c0976d20bbc153a0abe07b70a5f95f40a15813709afbd68097c0fbe0871c0840831ad4c073df37306f2324106d662e9067659f304c89e9a0450d43404256fc8025a77ed0174f7f6
  | 5, 1 => 0x5810521e56bb977156a06a5956830e9755c85d9e55ad308653e5f5b1521c4db55013f4b250134e8f4ef8febf4de7dd5c4dc458394b6719404b4bec284a00c141495feac349549e5b48bda18048288fbd44825c1543c66fd8434a6da7426b9e37426942ee40e4d35840e07a793fb639e53f89e48f3dc68dc93c8da3723beb0e14381c5bea375d963036de07ab365195de346c36543425c7a733ae991c334dc70a33490f2d332de2153246692131dfbea731d2f34c31c0c5653185b3bf2fafe58f2ceb00402a7165662a1480a029be518929abc760299a4d1a289b2a6227e8cdaf27250e8126ad2d0b267b7fb925581e09251d40e424966f2d246ec7bc23f45b08
  | 5, 2 => 0x94c82e44943b49c59217571692078dbf905bd162900318718fb19fa98c8928938b2374138af983be8af50c398928176088cdd3db86cef66f85cd5a47854472be8437330e841e65a1834e693181a15134804b9ef37f412c7a7e8953937e7a32957e73cf857d6907a87d196bce7c2631fb777959db773aec74761cda9575e3c42a74e76005749b9c26747e19cd72a049eb726f4b3a72458ccc71c7e22471c4ed9d71b293de71784d3070f9897a6de3e7546d592a9d6b8a22e26b6ef5ca6b0c13d86a3a57c8682aed9a67fe76ca66b6d9df6537bd7f64e56d816414965863525f39603e14885fb243dd5f82284b5ee69e615cee10055cba14615c9690ed59a6e38a
  | 5, 3 => 0xfe895a83f9dfd4ecf3e4f502f3311040f172f667e9497acfe56a026cdf2a638add53f78fd8e1fce2d0d4a059d0639918c9f3ec5cc8e1d4f7c8bc52c7c6ff98d0c2b73b39c189b7ecbf1b5b0cbe6668f6ba53ab6fb5e4f3e8b5aa58bfb15706acade44aa7add00ed9adc386caaae8b0a2aa954b83a9f09676a8ff316fa7f99049a6e821afa6cb0067a57205cea4d1a3e2a271fc4ca1fc86c89c9c0c9b9c5521cc9673a6a795eeab83
  | 6, 0 => 0xf9dfd4ecf0c8a635c189b7ecbe6668f6b268fb6da4d1a3e2a4b20a2a86cef66f8693e4c97e73cf857a2b71ee763e383e71c7e2246d592a9d6537bd7f6414965863525f39629e7a776055f4fa5f6dc6fe5e3f371c4f9ec3d84b4ee0af426942ee40420a903ed9e9223cf2060d3cd95dc43ac29fe638f4c58936de07ab2a1480a01d4d6e631c0b6e9119c9091b17b24b3d17267a9216790498146246ba039b7f2b0184c14d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x24
  | 3, 0 => 0x924949931c102eb8d0
  | 4, 0 => 0x91d4834dd74924a49f85c4d23c39c591d068be14001095107534857001eb71386a00b41c0c51ad0dc60716049c0d5893
  | 4, 1 => 0x922de61db2149099e752b9300a241569043
  | 5, 0 => 0x1a10d30d30034151534d21490c00130d040915d4d31d38404934832d34cd14040a0c76d24d02c700a1c02c74c4541743
  | 5, 1 => 0x51454d30130004c51d34d50404c32800144c340700a0083e13952454dd4d31440054c314300d5404d21004810404c4
  | 5, 2 => 0x2cb4834411521498482854810452c73400086931532431411d30ca1c01530d314b0051454c30030c85c52950012c5153
  | 5, 3 => 0x4427520145802c048300514b2d90cc70a0400cb5404914ca1cb61a0010c0700
  | 6, 0 => 0x20c10400401430410c50030c50050010c54c00c51410000004c0003141000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 39 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_192 roots_192 5 s ws hint
  | 1 => checkCutEntry dom_260 roots_260 6 s ws hint
  | 2 => checkCutEntry dom_301 roots_301 7 s ws hint
  | 3 => checkCutEntry dom_303 roots_303 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_306 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_192 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_260 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_301 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_303 _ hc
  · contradiction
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 20 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 20 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 83 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 83 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 127 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 127 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_306.map (· &&& dom_306)).sublists.all
  (rootCheck dom_306 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_306 roots_306 goal_306 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_306

theorem low_306 : Lower dom_306 roots_306 goal_306 8 := S_306.noCircuit

def dom_310 : Nat := 0xaaaa0000aaaa0000
def goal_310 : Nat := 0xaa000000a8080000
def roots_310 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_310 : Lower dom_310 roots_310 goal_310 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000, 19, 23)] (by decide +kernel) (by decide +kernel) low_265

def dom_314 : Nat := 0xaaaa0000
def goal_314 : Nat := 0xa8080000
def roots_314 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_314
def pairsG : List (Nat × Nat) := [(25, 27), (23, 31), (17, 19), (25, 29), (21, 29), (23, 19), (17, 27), (21, 31), (17, 29), (25, 31), (25, 19), (21, 19), (23, 29), (23, 27), (17, 31), (21, 27)]
def r1sG : List Nat := [0x19, 0x17, 0x11, 0x19, 0x15, 0x17, 0x11, 0x15, 0x11, 0x19, 0x19, 0x15, 0x17, 0x17, 0x11, 0x15]
def r2sG : List Nat := [0x1b, 0x1f, 0x13, 0x1d, 0x1d, 0x13, 0x1b, 0x1f, 0x1d, 0x1f, 0x13, 0x13, 0x1d, 0x1b, 0x1f, 0x1b]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x171717131313]
def goalM : Nat := goal_314 &&& dom_314
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaa8ddde87e823349
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000a0a000008888000022220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x609b8b23022cfdd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3db539aeee71118
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_314 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_314 goalM u ys) : RunD dom_314 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_314 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_314.map (· &&& dom_314)).sublists.all
  (rootCheck dom_314 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_314 roots_314 goal_314 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_314

theorem low_314 : Lower dom_314 roots_314 goal_314 4 := S_314.noCircuit

def dom_316 : Nat := 0xaaaaaaaa
def goal_316 : Nat := 0xa808a80a
def roots_316 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_316 : Lower dom_316 roots_316 goal_316 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 9, 11)] (by decide +kernel) (by decide +kernel) low_201

def dom_317 : Nat := 0xaaaaaaaa
def goal_317 : Nat := 0xa808a80a
def roots_317 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_317
def pairsG : List (Nat × Nat) := [(25, 27), (23, 31), (17, 19), (9, 11), (25, 29), (5, 13), (7, 15), (9, 13), (21, 29), (9, 1), (17, 1), (7, 3), (5, 1), (23, 19), (17, 27), (9, 27), (7, 31), (9, 15), (9, 29), (21, 31), (17, 29), (5, 15), (25, 31), (5, 29), (5, 3), (7, 13), (25, 19), (21, 13), (25, 11), (23, 15), (17, 3), (7, 11), (21, 19), (9, 3), (23, 29), (23, 27), (7, 19), (25, 13), (25, 1), (23, 3), (21, 1), (7, 1), (5, 31), (17, 31), (9, 31), (9, 19), (25, 15), (17, 11), (21, 27), (5, 19), (7, 29), (7, 27), (21, 15), (5, 11), (17, 13), (21, 3), (23, 13), (25, 3), (23, 11), (23, 1), (17, 15), (5, 27), (21, 11)]
def r1sG : List Nat := [0x19, 0x17, 0x11, 0x9, 0x19, 0x5, 0x7, 0x9, 0x15, 0x9, 0x11, 0x7, 0x5, 0x17, 0x11, 0x9, 0x7, 0x9, 0x9, 0x15, 0x11, 0x5, 0x19, 0x5, 0x5, 0x7, 0x19, 0x15, 0x19, 0x17, 0x11, 0x7, 0x15, 0x9, 0x17, 0x17, 0x7, 0x19, 0x19, 0x17, 0x15, 0x7, 0x5, 0x11, 0x9, 0x9, 0x19, 0x11, 0x15, 0x5, 0x7, 0x7, 0x15, 0x5, 0x11, 0x15, 0x17, 0x19, 0x17, 0x17, 0x11, 0x5, 0x15]
def r2sG : List Nat := [0x1b, 0x1f, 0x13, 0xb, 0x1d, 0xd, 0xf, 0xd, 0x1d, 0x1, 0x1, 0x3, 0x1, 0x13, 0x1b, 0x1b, 0x1f, 0xf, 0x1d, 0x1f, 0x1d, 0xf, 0x1f, 0x1d, 0x3, 0xd, 0x13, 0xd, 0xb, 0xf, 0x3, 0xb, 0x13, 0x3, 0x1d, 0x1b, 0x13, 0xd, 0x1, 0x3, 0x1, 0x1, 0x1f, 0x1f, 0x1f, 0x13, 0xf, 0xb, 0x1b, 0x13, 0x1d, 0x1b, 0xf, 0xb, 0xd, 0x3, 0xd, 0x3, 0xb, 0x1, 0xf, 0x1b, 0xb]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x50505010101, 0x70707010101, 0x90909010101]
def goalM : Nat := goal_317 &&& dom_317
def NN : Nat → Nat
  | 3 => 3
  | 4 => 19
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x873424d97a3d79cb15d48470
  | 4, 0 => 0xfbe4acadf7649acaf02ac766ef7daeb3e2393ec0d0bbe1febbd0938fa22525a29ab725fa8388562079f5bcf16fd06a746fc0f1576ede4b6b582ccd065615836a4f2e224943743d0214f7c010
  | 5, 0 => 0xcf21da35cc8fb037831237fd80800dff79463a9b5f9accae50af99ea0ca3c955049ff7b200e9e40e
  | 6, 0 => 0x8a055743
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xb498d6521b0e43
  | 4, 0 => 0x59c83492d4947356a482d04492d04472c82472921459c8047ad27482ce448ad49472d22492ce4472d4447208149ad274
  | 4, 1 => 0x82d49471c814825014
  | 5, 0 => 0x1cb4a08a072d04472d272281cb3910105a508092d284735694281cb5251cd5a4ea0725014
  | 6, 0 => 0x72d284
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaaa000aaaa0000aaa0aaa0aa0aaa00aa00aa00a8a8a8a8a0a0a0a0888888882222222222222220222222000a0a0a0a0a0a00000202020200aa00aa0000aaaa
  | 1 => 0xaaaaaaa0aaaaaa00aaaaa8a8aaaaa0a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbfa393daf8b0ca2f7f4727b5f161945f7dfbbffdff7ddfd9240f8625456c69d0400e0c4288d0533b6fc1e76aea4e58b6df83ced5d49cb10d0c029ca2012842e5e7fac6bbfdaf7bcbcff58d77fb5ef6968fcb1ae2f63ce9240f8625456c69d248190c0a8a0882a4903e189515b1a77effc7cef5dcbeb3202e361283a79ae8
  | 1 => 0xffffffffffffffff7f47e7bdf17b9e7ffffe7fefffcbebbffffcffdfff97d77
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x62bef87a5dffc3ee803cf0741377845fabeee165d7fe0fdf57ffc3dbeffe1ffeafbb85975ff83f7dffff2ffffffa7fc8aa2e12157f80f976bbfc9bf56be84f128806c815282f60051000902a5006c00a20012054a00d86eaba3dbd500fe0d401640320801c00a20000d000000580054111e9a2801f025ff0c3e2fb221ee8
  | 1 => 0xeafff87b7dffc3ffd5fff0f6fbff87ffbfffe5ffffff4ffb15f7c3d2effe1f7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1244005081091000c2081840830800510204208084081080000040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 20 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 0 = true)
def wireS (i : Nat) := if i < 20 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 20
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
  | 4 => 29
  | 5 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa5f9300f902f7f7f1948102ec3fd959d67f5979d4eec0c0cc8fb037c6055f29c414d580b4da41d6b04df849acf355bf8a05574380800dff7b187c3c70d80a8a686dcc01610762485f1cca5457a5d8264d41c63247b64db246be48653df5b50b3b8d50eb341ed9f62d369863138b2a7606197847
  | 5, 0 => 0xfba2d681f43a18afea6db433ea054d15e5e8545be517ddb3d059df28cb190020bfc1524fb6a67d209ad2bbd296a285878a055743837b063574f301eb5f0415b54df2b6213f0f3c543df5b50b2f48d92925e3730d168477900dbd509e0ab76d3e0433ef710419f397
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xd20c1dba1906459e533e5357a5ce8
  | 5, 0 => 0x2020022002042000000010001
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_201 roots_201 5 s ws hint
  | 1 => checkCutEntry dom_287 roots_287 4 s ws hint
  | 2 => checkCutEntry dom_303 roots_303 5 s ws hint
  | 3 => checkCutEntry dom_314 roots_314 4 s ws hint
  | 4 => checkCutEntry dom_316 roots_316 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_317 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_201 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_287 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_303 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_314 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_316 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_317 goalM u ys) : RunD dom_317 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_317 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
def RootG (s : Nat) := ((roots_317.map (· &&& dom_317)).sublists.all
  (rootCheck dom_317 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_317 roots_317 goal_317 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_317

theorem low_317 : Lower dom_317 roots_317 goal_317 7 := S_317.noCircuit

def dom_320 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_320 : Nat := 0xaa00aa02a808a80a
def roots_320 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_320
def pairsG : List (Nat × Nat) := [(25, 27), (51, 59), (23, 31), (17, 19), (9, 41), (49, 57), (9, 11), (25, 29), (5, 13), (37, 45), (7, 15), (35, 43), (55, 63), (25, 57), (39, 47), (9, 13), (21, 29), (53, 61), (51, 19), (37, 33), (9, 1), (17, 1), (35, 33), (7, 3), (35, 3), (5, 1), (49, 33), (23, 19), (17, 27), (37, 47), (9, 45), (9, 27), (21, 61), (35, 59), (25, 59), (51, 63), (7, 31), (9, 15), (35, 47), (9, 29), (21, 31), (53, 63), (17, 29), (49, 61), (9, 43), (25, 61), (5, 45), (9, 57), (7, 47), (17, 57), (39, 63), (5, 15), (49, 59), (23, 63), (25, 31), (5, 29), (37, 61), (35, 19), (35, 41), (53, 29), (25, 41), (39, 43), (51, 27), (5, 3), (7, 13), (25, 19), (55, 61), (9, 33), (35, 11), (55, 31), (17, 33), (37, 41), (21, 13), (53, 45), (25, 11), (55, 59), (51, 57), (23, 15), (37, 13), (17, 3), (7, 11), (21, 19), (9, 3), (23, 29), (39, 45), (51, 43), (5, 33), (23, 27), (49, 41), (49, 19), (53, 57), (55, 47), (7, 19), (25, 13), (39, 15), (35, 1), (39, 3), (53, 33), (25, 1), (37, 1), (23, 3), (51, 33), (51, 3), (55, 19), (21, 1), (49, 1), (7, 1), (39, 33), (25, 63), (5, 61), (17, 59), (9, 59), (35, 63), (9, 47), (5, 31), (37, 63), (9, 61), (21, 63), (17, 61), (7, 63), (17, 31), (49, 63), (5, 47), (9, 31), (25, 45), (37, 29), (53, 47), (9, 19)]
def r1sG : List Nat := [0x19, 0x33, 0x17, 0x11, 0x9, 0x31, 0x9, 0x19, 0x5, 0x25, 0x7, 0x23, 0x37, 0x19, 0x27, 0x9, 0x15, 0x35, 0x33, 0x25, 0x9, 0x11, 0x23, 0x7, 0x23, 0x5, 0x31, 0x17, 0x11, 0x25, 0x9, 0x9, 0x15, 0x23, 0x19, 0x33, 0x7, 0x9, 0x23, 0x9, 0x15, 0x35, 0x11, 0x31, 0x9, 0x19, 0x5, 0x9, 0x7, 0x11, 0x27, 0x5, 0x31, 0x17, 0x19, 0x5, 0x25, 0x23, 0x23, 0x35, 0x19, 0x27, 0x33, 0x5, 0x7, 0x19, 0x37, 0x9, 0x23, 0x37, 0x11, 0x25, 0x15, 0x35, 0x19, 0x37, 0x33, 0x17, 0x25, 0x11, 0x7, 0x15, 0x9, 0x17, 0x27, 0x33, 0x5, 0x17, 0x31, 0x31, 0x35, 0x37, 0x7, 0x19, 0x27, 0x23, 0x27, 0x35, 0x19, 0x25, 0x17, 0x33, 0x33, 0x37, 0x15, 0x31, 0x7, 0x27, 0x19, 0x5, 0x11, 0x9, 0x23, 0x9, 0x5, 0x25, 0x9, 0x15, 0x11, 0x7, 0x11, 0x31, 0x5, 0x9, 0x19, 0x25, 0x35, 0x9]
def r2sG : List Nat := [0x1b, 0x3b, 0x1f, 0x13, 0x29, 0x39, 0xb, 0x1d, 0xd, 0x2d, 0xf, 0x2b, 0x3f, 0x39, 0x2f, 0xd, 0x1d, 0x3d, 0x13, 0x21, 0x1, 0x1, 0x21, 0x3, 0x3, 0x1, 0x21, 0x13, 0x1b, 0x2f, 0x2d, 0x1b, 0x3d, 0x3b, 0x3b, 0x3f, 0x1f, 0xf, 0x2f, 0x1d, 0x1f, 0x3f, 0x1d, 0x3d, 0x2b, 0x3d, 0x2d, 0x39, 0x2f, 0x39, 0x3f, 0xf, 0x3b, 0x3f, 0x1f, 0x1d, 0x3d, 0x13, 0x29, 0x1d, 0x29, 0x2b, 0x1b, 0x3, 0xd, 0x13, 0x3d, 0x21, 0xb, 0x1f, 0x21, 0x29, 0xd, 0x2d, 0xb, 0x3b, 0x39, 0xf, 0xd, 0x3, 0xb, 0x13, 0x3, 0x1d, 0x2d, 0x2b, 0x21, 0x1b, 0x29, 0x13, 0x39, 0x2f, 0x13, 0xd, 0xf, 0x1, 0x3, 0x21, 0x1, 0x1, 0x3, 0x21, 0x3, 0x13, 0x1, 0x1, 0x1, 0x21, 0x3f, 0x3d, 0x3b, 0x3b, 0x3f, 0x2f, 0x1f, 0x3f, 0x3d, 0x3f, 0x3d, 0x3f, 0x1f, 0x3f, 0x2f, 0x1f, 0x2d, 0x1d, 0x2f, 0x13]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x50505010101, 0x70707010101, 0x90909010101]
def goalM : Nat := goal_320 &&& dom_320
def NN : Nat → Nat
  | 4 => 19
  | 5 => 138
  | 6 => 189
  | 7 => 68
  | 8 => 11
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfdfac593fd736ab3eba67b3cddc70773dd4d3db2c18c55d7c1128c16bcbf6ccfb970b74d7e197f0668fce5c1480102ca4409affb3cff9d5e374e324e2e0f39511a35772f01c0dab900acba76
  | 5, 0 => 0x5ba2af7e5b844a285b7b55815b28e5bd599d2e90561ec605553360b552d25aea50ab21934d3d05d24c1d8f1e4bd96f3d4a21335d476b6ac246da91904696bb1b463fe62445c61c634541511b3dff3a5b3aece1913836c69835e8b8bf339f205333255692321dc0be315a889531226b6330f5648d30bfdd292c8997d82c0fce172bd25bed29dfdc1228d78ffe289c6f3426b6d096244301c622172dd52209cbe321a9828d201085df1fda92931f3fe7271edcd15a1d1781841aa63708187da5f11466ac5513ece2941154353510f0890310216bf1100baa2c0f8ce2660b978b820b60fafd0b00f3de09df0787075261be034785b8021639f801afba39019c7037
  | 5, 1 => 0xee5bc8f0eca694aaeb72161ce971f1c8e8ae6b19e5c26db1e548a3f0e523e54be4a51d85e358d24be2df088ae149f4b6dfda8424de24db81dcab9aebdc0f3635db956c74d9657a6fd8f303b9d72e7517d6b4ab56d51f5bfad33a9761d0e533efcf9ede4bc31bdc22c1d45bdbbd2934b5ba0d1569b6622fd5b3886bdcab4984dea88d1f67a7c2edada24f96e0a1fe890da13dac4e9b91b943991f21dd95663dab8d78a2dd8c46205c8a034ddd86631a62841f884283ee9ffb837fc61f8283e172828018cf8228e4ba80326e98801ce88d7e8685537e0cbb927351b3226e9cf28b6e6b69bf6e5187b96d22a5806b3de0e76290ddfc6283e3285f0c09975cd57ec7
  | 5, 2 => 0xfdb4aa53fb172ed8f95b3ce5f8e64c87f6d5b230f5a02c0bf4d8c84df3cf5338f086b495f03a91fb
  | 6, 0 => 0x4c41b0774b7844eb4a64fb9247a8dcec4462bc7043aa44ae4366996442eccfa3415d4f50413bbf8b3fe6a6c93fdc109b3f6246da3e4d66543b7a80f63a7a44063a007a453749cf4735291766341cd4be337eb80033452f14322a4eac307b0d012f370bb82e66b0c72ccd70522c5710162c4992412c37d6152bdd46552999ba0d273cb9f0267441bc2578165c25616f5524fe4c9b249cb74c2461e7e522f05de52231f5e021b82c1f206c5dba1ecfca6f1ce1ea491c2e5edc1a5d50531a3bc08e14f44bba147a81f9130478000ff80d610f5ba8ab0cb1ece50c98f2fd07574f1005cc1a8505c6b7f9041ec88502858810016f4b350148db7400e1b2c500454e0f
  | 6, 1 => 0x9c07c94099a5ca67995f8ba698aa5fce98a960399830960d97ddc67196fccf68965fa9eb9600a4089453c69093f6008d937c36cc92dfa7b98e70f8368b337b82898aaed38891b6868817ecc586cbb5cc8651ec0b8421fa0684134c9282f3d5de7f2171ba7ee028217e75f7927e3b6a6f7e19daaa77585f257215822b714bacd170eb30ce6f35c1d36f23b3e26f0d0d586ebbf8126df19ffe6cf601906b32a6f7696c01af69352b3568d614a7666245d76410948262355235622fc9f061f9d6a4615f2b386047b2c15fcbb6cf5e190abc5d8d17565a1ed099592a4da959262f1c57b5353354ece60353cd6f4f5373794652247ed151996fd34ebe65674db6cf93
  | 6, 2 => 0xffcb844efefb295dfeb1f52cfe78175ffddbb2a9fd9b9249fd61e8e8fb957902fb31f6e3f84afc47f72e7b49f69d6be1f492df03f283e258efd87015eaf316daeaac6378e588c450e0a53856de72378ddae064b1d78581bcd753fed8d7145f3fd52c5a7dd4e55745d2693819d203c3cbd077c0d5cf466dc2ce07ba4dcb4c43a9c9606eafc8cbd39ec79c1d77c3ac647bc36aa5d7c083cdc9beddc56ebe63fbadbdfe4314bc34b9c4b95bef2fb7270e54b5bd7375b408aae4b3cf258eb2ffb1a6b2808b35b25efb70b0ff4c80b0bc369cb09a82acb02763f6a95dbc73a52292f1a12b4da8a04a4ebb9dfca4849d7a4bfb9c58775e
  | 7, 0 => 0xe547cb9de347bdb1dba312ddd9fd0a82ce98c07bcb831696c0ff6c32bdc5fcc5b3c9a4e2b142f7f3b0838466b023cbebaf1545a1a3b0fb9aa2666d4ea1eafae09fac5b679ea4da6499d479448c9862898c843fa38a9336bb8a5506e781fb54ac81818aeb759dfc1174bf3df1744992bd744574307085f4d86eecb4635e85de785e25604c5c7c94645c5b049f5afb55af57138fcb5699c60a5599891a4f407da94776552a419386d0411a6d6e40975b703ffaf6ba3f812cf93d513af4301390ce2a7aedbf27a808611c8e90491c5da3521c1576e71b6493231a94383218faf7bd136a415b0b7fb2c0070f37ad05cba88c0575f73802a311da0121d32500a80964
  | 7, 1 => 0xf31e9091ed9cd2a0ed2308dfeadf7c97
  | 8, 0 => 0xe485b15f9d1a99c08fde83057232d4df5cb37c435b1a3bce4341173642c74d751dc256ee1c41183908bc17b4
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
  | 4, 0 => 0x931d2974931d82048ed929748ed9820495263b04ad2101748ed982c48ec129148eddb304aec128b4af0582c498d9825482c12824931d7a548ec12884ad090174
  | 4, 1 => 0x8ed97a546cc12894ad561174
  | 5, 0 => 0x90a12970eb21828401d5db050803ad070a10175b555c3056b158284a196b455080baa84a5ca875aee182532afdb34609566c75080bac76cc142555080e170eb1529a2e1d5cb050942ac56080d075
  | 5, 1 => 0x60a101d0eb423b050956bc160a92acd8a80d17560a12950eb154202e1d66c552a0badaaac140c566c142512ac14274a1d593050943ab050944875b555f3050b566a82e5566c760a01ab86cd17a55
  | 5, 2 => 0x9aa129712b35828402566b464a12ab86cc129259b214202eb566b0505562b668c12ab85094b85570c14200ab354202e556acd64c142cd7ea0b8358ec14250ab566b0502568385094bad070c14205
  | 5, 3 => 0x84a12970eb319b05095683f60a12ac260a100759ac14201caa1017201d66c560a0facd5080e975b555fb034b35828405566b45094aab860a9282596d9a304aac14253a1d66b25094bacd60a13a05
  | 5, 4 => 0x9b0582532b36128405d6bcd82c12ad59ae941758f194252eb1e33050816d557ea0baba5094b8759aa129d2eb6e6b860ad6acd84a0bad89afd41757ec14250aae1bb668c158284a343adaab1d8285
  | 5, 5 => 0x5094b8c0eae101a2e1d63b360b142c05080b87570a54170ea02bc160952d3f60a01ab0508050758ac14250ab363a84a5566c55090bad08ac14255ab3d82818b35a30509d5c3460948adcaafd8285
  | 5, 6 => 0x70d9a3040b1db34609566b054945abf4a68b8757ec101a0eb6aac260a16d587ec142b86094c875ad55fa82eb1d9b04a696abf7ac142d9aafd8285ab3541718afd6282e1d63b0509432cd68c141d5
  | 5, 7 => 0x82c15250eb566bf6ac166c760a0ead57ec14015ab35f9a2eb1d9a84a5d63b360a102bf60a12865acfd4202eb1d4252e1d63b050803ac558a0b8759ac140c06ae1825326140476cc12a386cd12975
  | 5, 8 => 0x26bf4068bac560a540757ea10170ea024c760952d557eb942c98ed18255ab363a82eaa1017281d6acf7ec142cd5094b8f5
  | 6, 0 => 0xfd4252e1d403f60a100750135c304a6540559b1d8285ab35c34505daacd8ed182869ae18b05095a6c560a101d6a6e18284a11a7cd7ec142569ac14252e31a6b460a128c6ab35fa84a5da6b860a101e6011d9b050955c3466a12976
  | 6, 1 => 0x9afd8284a0d80559afd417501363a84a5d6d4d70c15a5601363b050816d4d60a128a69ae1a28405da6c560a129d69b1da284a5da6c768c142069ae18284a01a74d60a128a69ae18284a79adcd70b942568ac1425401da2b050951076
  | 6, 2 => 0xb555c305081ad4d60a128c69ae1a30500dad4d7cc1425600f18284a1d66b05aa128c67ec1425181d804d82c152557ed19b050959fb05094b8767ed18284a1daacd8aa12976a135c305095adcd70c14236ab362b05081a6c560a12816
  | 6, 3 => 0x135fb0500d5c3460a128568ac1425141d805070c14255a0e1a305095aacd7ec140c6bb35fa84a5daecd7ec142069b15425405da6c550951176ab35fb0505d80455094b8750115828401d6acd7ed182860135fa8405d6d5570a12976
  | 6, 4 => 0x1358284a256d3860a1283670c1425241da6b460a128967ec16a84a1da2b466c142569afd4252e31ad4d70a101768ad18284a1da6bf60a101769afda284a5d804d76c142059b158284a0da6b0509d28a600e18284a15404d5094b955
  | 6, 5 => 0x9b158284029af4d8aa1297670c1420361daacd7ec16a86bd362b05081804d60a101d58efd8284a1da6b85080b926b555fb05095aacd8ad1828601358284a55404d8aa101759ac98284a319c3360a1292601358284e95404d64c14255
  | 6, 6 => 0x1358284a756d4d7ea12976b535fb05081a6b85094b9269ae18284049a6c760a129269afd82d5081a6bf68b54256a9362b05095803860a92875ab363bf60a1a6c568c142069b15a305089ad5570d18286b5363b05095aacd70c14126
  | 6, 7 => 0x9ae14252e5980478cc142559f358284a31adcd70a129769ae18284a11adcd70c142068f158284a1dadd59afd82868f19a305095adcd8ec14256b5562b05095a6c77ea129769b1dfb05081aacd70d17286016aabf60a1683860a12926
  | 6, 8 => 0xe18284a116acd70d58256b5362b05081a6b0509500a69ac142544298030509450750135d284a5d6ab860a12816ab358284a31aacd8f15828601362b05091404d60a128d59ae182a4a65abcd70c15256ab358284a29a8cd70a12976
  | 6, 9 => 0x9ae18284005ad5570c142369ae18284c959c284a5c98769d362b05095adcd7ec1425600c1425181d6acd7ec1728670a12a02e1da6c78aa129769b1e2b05081ad5570b942569afd4252e55805770c152559ae18284a59a6bf60a12926
  | 6, 10 => 0xb7362b05095a6b460a128a6ab363b05095804d5094b8c500e14202e1d66c560a12926ab362305095aacd70a0b9360135828402966bf60a129569afdeb0509580559ac140c5a535c305081accd7ec14256ab35c28405da6bf64c14256
  | 6, 11 => 0x1c3466c1420670c14202e1da6bf60a12816011d8284a1d5c345094b8768ed19b050959c3460a100769b158284e95a3b460a128769ae14252e0d80386cd18255ab35fb0500da6c586c14256
  | 7, 0 => 0x1566b868c143000135c28405d40559afd8284ad6a6b860a128179ae18284a80bb8070d19b05095803860a12970ec01c3460a128760135c3050941b009ae14252e4daacd70c14252ee0004d60a128c5ab35c3460a12b809ae1425405d800070a12970ea0003860a10075
  | 7, 1 => 0xb7566b860a12b809b158284a81804d8ac142544c0004560a1287500026bf5094ba800135fb05081405aaae18284ad6a6b860a12a0701566c560a12b0001566bf60a1404d70c14202ec0004d8ec142550135c345094bb009ae1a305081804d8ed18284ac0003f60a12875
  | 7, 2 => 0x135fb05aa12b4d70d18284a49c04d8ad18284ad6a6b868c1425701362b0509453559ae182e5095c05e9b158284ac0004d8aa1297500026c560a102800135e305095405a9ae14252ec026bf60a128c6016a6b860a103009afd8284a5d804d7ed18284ac02ecd7ec14256
  | 7, 3 => 0xb76a6b860a12bda9ae18284a8dc03860a12a00ec026c78ac14256016a6c560a12b00014dc30509540009ae182a4ab566b860a12837016e6b860a12b009ae1828406dadcd70d18284ae029cd70c1425601363bf60a12b00b535fb05095803860a12a10ec026b860a12926
  | 7, 4 => 0x26b050945280ab35c284a5d80559ae182840c026b860a12816
  | 8, 0 => 0x26b860a12a1601362b050956d4d70c142560135fb0509566b860a129769ae1a305095804d70a129750135c30508166b860a12a0600e18284a1d6acd70c14256
  | 9, 0 => 0x4d70c14255
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa220000aa22000088aa000088aa000022aa000022aa00002222000022220000020a0000020a000000aa000000aa0000002200000022000000020a0a0a0a00000000aaaaaaaa00000000aaaaaa8800000000aa88aa880000000022aa22aa000000002222222200000000020a020a0000000000aa00aa0000000000220022
  | 1 => 0x222222222222220022222222220022002222220022222200222200002222000022002200220022000a0a0a0a0a0a0a0a020a020a020a020a020a020a0000000000aa00aa00aa00aa00aa00aa0088008800aa008800aa008800aa000000aa000000880088008800880022002200220022000200020a0a0a0a0000aaaa0000aaaa
  | 2 => 0xaa00aa00a000a000aa00aa0088008800aa008800aa008800a8a8a8a8a8a8a8a8a8a8a8a8a8a0a8a0a8a0a8a0a8a0a8a0a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a0888888aa888888aa8888888888aa88aa888888888888888888888888888888008888888888008800888888008888880088008800880088002222222222222222
  | 3 => 0xaaaa8888aaaa8888aaaa8888aaaa8800aaaa8888aa008800aaaa8800aaaa8800aaaa2200aaaa2200aaaa0088aaaa0088aaaa0000aaaaaa88aaaa0000aaaa0000aaa8aaa8a8a8a8a8aaa8aaa8a0a0a0a0aaa0aaa0a8a0a8a0aa88aa88aa88aa88aa88aa8800000000aa00aa22aa00aa22aa00aa00aa22aa22aa00aa00aa00aa00
  | 4 => 0xaaaaaaaa00002222aaaaaaaa000000aaaaaaaaaa00000000aaaaaaa8aaaaaaa8aaaaaaa8aaaaa0a0aaaaaaa8a8a8a8a8aaaaaaa8a0a0a0a0aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa8800000000aaaaaa00aaaaaa00aaaaaa00aaaa8800aaaaaa0088888800aaaaa8a8aaaaa8a8aaaaa8a0aaaaa8a0aaaaa0a0aaaaa0a0
  | 5 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaa8888aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa008800aaaaaaaaa8a8a8a8aaaaaaaaa8a0a8a0aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa88888800aaaaaaaa88008800aaaaaaaa22002200aaaaaaaa00880088aaaaaaaa00220022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xac1ea008004440888188d0a0e2188350248d2c09d0514091a78d405223c84f00ac9fac09d0554099a78dd0f2e3d8cf50ac1ea008004440888188d0a0e21883508813800080040018060090e2c1508850248d2c09d0514091a78d405223c84f00240c20080040408081884000220803009952d0042004844a1042b4a4d030a0d99df6f51430cfa54b90ebf5b5dab1a5dd99f2d514308fa54b1063b5b5d8b1a4dd98929414308d240b1061b0b4c890a4d59df6f51430cfa54b90ebf5b5dab1a5dd9d76f1042046854a90caf5a5d231a1d99952d0042004844a1042b4a4d030a0d905e4651010cba14180ab45111aa1050c0564610000428140808a450112210108
  | 1 => 0xfb7ad30e2706c7ca1952bfa5f43ba2f9fa1a920e2704468a1950baa4e41aa2f1db72d3062706874a1852bfa5d433a0f9536053062702874218522f05142320a9981290042004040a1040b0a4c010a0d19b53d264a324945a5652bceed574a8fb9b53d264a324945a5652bceed574a8fb02010260832010104610084a0544082267ed6ffbdffbfbf5efbf4f5b3fef5f2e62890efbdfb97ab56f350a5a2dce5e2643e14ff3dfbbbb756e370f5b1de75c2e436043f20faabb6448320f091c27102e00810cf1d8b938356625005a09c45c06676c630a0742c3c0899a4f01362b03289b52d2042304844a1052bca4d430a0f9ac9fac09d0554099a78dd0f2e3d8cf50
  | 2 => 0x1000100420000402104020040000208164ad2dfbdcfb7bb5efad435b2bcf5f0664ad2dfbdcfb7bb5efad435b2bcf5f0664ac2d9b5cdb6ba5a9ad43112a8b5704fffeff9f7fdfefefb9ffffb5febbf7fd64ac2d9b5cdb6ba5a9ad43112a8b5704248d2cf9d8f978b5e7ad405a2bcc5f0605e56df1d8fbb975e6af455b1be55d0e00810cf1d8b938356625005a09c45c06000108f1c8b838346624004a09445806000108e1c83018346604004a01445802000000f008a83824402000080804100600000000000000000000000000000000ff7ef30e2746c7ca99daffa5f63ba3f9
  | 3 => 0x53e15ff7ffbbbf777e772f5f1de77caf53615bf7efbabf767e762f4f1d6778af52011ae7ef301e367e542a4e054678a3536053f62faabf6658722f0d1c2730afdb72d3f62faebf6e5872bfaddc37b0ff53e15ff7ffbbbf777e772f5f1de77cafdbf2d7f63fafbf6f5873bfbddcb7b4ff536053f62faabf6658722f0d1c2730af64ad2dfbdcfb7bb5efad435b2bcf5f0664ad2dfbdcfb7bb5efad435b2bcf5f0664ac2d9b5cdb6ba5a9ad43112a8b570498939cf5f8bd3c3f7665b0fec9d4fcd7000108e1c83018346604004a01445802bc1eb00c2044448a91c8f0a4e218a3d19d76f1042046854a90caf5a5d231a1d9981290042004040a1040b0a4c010a0d1
  | 4 => 0xee1faaebcf745abcef9cdaeae75edb72668d2eebdf715ab5ef9d4a5a27ce5f2262090aebcf305ab46f140a4a254e5a22ffffffffffffffffffffffffffffffff77ed7ffffffbfff7ffff6f5f3fef7faf66ad2ffbdffb7bb5efbd4b5b2fcf5f2666ad2ffbdffb7bb5efbd4b5b2fcf5f26fffeffff7fffffeff9ffffbdfebff7ffdbf3dff7ffbfbf7f7e77bfffddf7fcff42010ae3cf301a346e140a4a05465822db72d3f62faebf6e5872bfaddc37b0ff536053f62faabf6658722f0d1c2730af420002f20fa83a2448300a080c06102677ed7ffffffbfff7ffff6f5f3fef7faf77ec7fff7ffbffe7f9ff6f1d3eaf77af77ec7fff7ffbffe7f9ff6f1d3eaf77af
  | 5 => 0xfb7bdbffefbefffe7f76bfeffd7ffaff73e95fffffbbfff77f772f5f3def7eaffebfbfffffff7fbffffdfbffefdffff7fa9b9effffbd7ebf7f75bafeeddefef7fa1b9aefef345ebe7f54baeee55efaf372091aefef305eb67f542a4e254e7aa366ad2ffbdffb7bb5efbd4b5b2fcf5f2666ad2ffbdffb7bb5efbd4b5b2fcf5f2666ad2ffbdffb7bb5efbd4b5b2fcf5f2662890efbdfb97ab56f350a5a2dce5e2662090afbcfb87ab46f340a4a2d4e5a2662090aebcf305ab46f140a4a254e5a22fa1b9aefef345ebe7f54baeee55efaf362890efbdfb97ab56f350a5a2dce5e26676d6bebcf72dbf4ef9e4f4b376f5b2a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x54020f2ee97167d9340950606678cf5044020f7fc865a458a009106027f84c4010000f7fa154c3c99400400047f8831010000f2ea15043c9140040004678831000000f7f814480c89400000007f8001000000f7f804480488000000007f8000000000f2e80400048000000000678000080000fff92c7845ac20000009ffc0049a90407ddf28fe533cac805b09bb585cda90400d1728fe533cac805b0998585cda90400d1728fe533cac805b0998585cda00007ddb20ec1038a8004800bb581882000070ca00841010880048002318180800007dd92068002820000000bb40008800007dd92068002820000000bb400080000070c800000000000000002300000
  | 1 => 0x30502822255853cd1d82ec81444ba3b030502822255853cd1d82ec81444ba3b030502000251853851d82ec814003a3b020502000040810040982ac81000320a030502000251853851d82ec814003a3b08000cfff97e79cdaf61290069ffc287b80000fff974690ca960280000ffc203800000822054010c8140280000448203080000fff9246804a820000000ffc0008800008f31246804a820000000dcc0008800000d112068002820000000984000880000080120200020200000008040008800000d112068002820000000984000800000f2e80400048000000000678000080000fff92c7845ac20000009ffc004954020f7fe975e7d9b409506067f8cf50
  | 2 => 0x7ffff0006d387ba53dffffff6003ffb65ffff0004db13eb4757ffb7ff0027e776ffff0004ca93c3469ffbfffb0037ce7fffff0d17abfef37ebfd7ffff987dfcf7ffff00068b96f3569fd7ffff003dfc77ffff00068b96f3569fd7ffff003dfc77fff3f2eed5873ed1defeff9667bf7b47fff30006818632509ed6ff96003d784cfafdfffdae7ac7ae27d137ebffc5c4fcfafd7dddaa7ac32e27d137ebbb45c4fcfafd0d15aa7ac32e27d137eb9845c4fcfafd0805aa32c32627d137eb8045c4f4fafd00048a12c30607d137eb0005c47cfafd0805aa32c32627d137eb8045c4f4fafd00048a12c30607d137eb0005c4730502f2ea55853cd1d82ec81467ba3b0
  | 3 => 0xeffff0d15eafbc36ebffbfffb9877cefeffff0805eab3c366bffbfffb8077cef6ffff0004ca93c3469ffbfffb0037ce7effff0805eab3c366bffbfffb8077cefbbfdf080379a5ba75ff6ef9fd807b3bfabfdf0d1168e9826cbf6af9f998730afabfdf0d1768ffd37cbfeafbf9987b5efabfdf080168a18264bf6af9f980730affffff0d17fbfffb7fffffffff987ffff7ffff0006d387ba53dffffff6003ffb67ffff0006db97fb57dfffffff003fff7fffff0d17fbfffb7fffffffff987ffff56fbf0000d301a843537fa4f60027a327fffff2eedf97ffd7dfffffff67bfff77ffff70cedb97fb57dfffffff233fff77ffff0006db97fb57dfffffff003fff7
  | 4 => 0x56fbff2ead705bcd3537fa4f667afb3256fbff7f8d749accb537fa4f67fa7a3256fbf8220d701acc3537fa4f644a7a32fffff0d17fbfffb7fffffffff987fffffffff0807fba7ba77ffffffff807ffbffffff0d17fbfffb7fffffffff987ffff7ffff0006d387ba53dffffff6003ffb6fffff0807fbb7fb77ffffffff807fffffffff0d17fbfffb7fffffffff987ffff56fbf0000d301a843537fa4f60027a32fffff0807fbb7fb77ffffffff807fffffffff0805fbb3eb67ffffffff8077effdffff0805fb33eb6777ffb7ff8067e7ffffff0d17ebfff37ebfffffff987ffeffffff0807ebb7f376bfffffff807ffeffffff0807e9a7b274bffeffff807f7af
  | 5 => 0xfffff8a27ffb7fff7ffffffffc4ffffffffff8f35fffbefefffffffffdcf7eff7ffff8226df97ffd7dfffffff44bfff7fffff8f37ffffffffffffffffdcfffff7ffff8226df97ffd7dfffffff44bfff77ffff8224df93efc7dfffffff44b7ef7fffff8f37ffffffffffffffffdcfffff7ffff8226df97ffd7dfffffff44bfff77ffff8226d787bed3dffffff644bffb6dffff8f35ff7befef77ffb7ffdce7e7fdffff8a25ff33efe777ffb7ffc4e7e7f5ffff8224df13efc757ffb7ff44a7e7776fbf8222d785bcd3db7fecf644bfbb2d6fbf8f31f769aceb737fa4f6dce7a3a56fbff2e8d701acc3537fa4f667a7a32
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3080000000144040000008202000000210600000010820000000840c00000042040000002101000000108000000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x5083000000284100000014206000000a1020000005080000000244180000012208000000910300000048810000002440400000122000000008106000000408200000020408000000c2060000006101
  | 2 => 0x260800000012440c00000922020000049100000000908100000044408000001c208000000e103000000708080000038400000001a20c000000d104000000688100000034404000001a200000000c103
  | 3 => 0xc04900800060148040003004402000144920100004269008000212480400010124080000809201000040290080000244408000011a20c000008d104000004688100000134414000009a206000004d101
  | 4 => 0x14469030000a234810000511a404000280d20600014069020000a0348080005012408000280220600014011020000a008808000489a40200024052010001202100800061348040003092402000180d201
  | 5 => 0x1c031008000e014804000700840200038022040001c011008000d134804000689240200034092040001a049008000d024800000681040400034052010001a011030000d00881000068044040003402201
  | 6 => 0x240110100011230810000889a402000444c2000002224900800110348080008814408000408d206000202490080010028810000800c40200038492010001c051020000e02481000070124020003808204
  | 7 => 0x284890100014028808000911a40c000488d2040002446901000121348040009092402000480d206000240690200012034808000901a402000480a202000240490200012024804000900a4020004804201
  | 8 => 0xa20410300051020810002801240200140022010009a249018004d1248040024808402000588d2020002c0690100016024808000b01040400054902020002a4690100015048808000a81c404000540a202
  | 9 => 0x12a0690100095008808004a0224040025002202001220290080091010804004880440800240022040011a069020008d020808004680440c00234022040011a011010005502080800288184060014409201
  | 10 => 0x1a805101000d400880800688924020034409206001a204902000d1024804006881040c0034408204001a202100800d002881000680124080034005201001a00110200095048808004a820404002540e202
  | 11 => 0xb0120698085809018c042a0911a60c15048493010a1a22498080115234808008a81a404004540a2020022a0490100115020808008a804404004500a202002280490100114008808006a8124040035408202
  | 12 => 0xc9204698106490034c083248014604190588d3020c81c091810640e028c08308a91a60416344083040b1a20218085891010c042c28810608161240e3010b0920118085811124c042c06812602160240e301
  | 13 => 0x4a9a002980a5450008c052a0800c602950140e3014a80a06980a5405018c052a02804602950100e3012a9a00498215412024c04aa0401c6081a450093020d1aa0498106514234c08326a0146041924091302
  | 14 => 0x6c02c049813600a048c09b005004604d8008123026c0040518135451020c11aa09012608d5048053016a80824980b5404024c05a808898602d4044493014c9a80118126416034c0932070246049903802302
  | 15 => 0x8c8100518146408024c0a3204004605190080d3028a11a011834508d008c12280701260914038053018a00c04980c5002124c05b24a004604d90500a3026c8120918136409044c09b204814604d902402302
  | 16 => 0x5640e024c0ab0468046055804809302ac0140698146416024c0a320411a605190200d302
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
  | 3 => 3
  | 4 => 17
  | 5 => 330
  | 6 => 1054
  | 7 => 376
  | 8 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x66de96714aa3e4d52348fff2
  | 4, 0 => 0xdcab9aebdc3e7891d68e33c4bd508f4e93f545948696f4cd8072742f7ff8aa6e6ed9fcaf62815d8b60017c9d5388e3ea477f17cc3f5af1a4367cc43819ae1c4f079e1451
  | 5, 0 => 0x27a8086126d6f09526bce3432578165c24fe4c9b249eac992496952f2469f34d2434000123995495238d135a22f6873922c94321204e0c3c1f45ee601ee0948d1eaab39f1e66cacc1e1362c71d0d8f8b1b80488b1aa970b719f5f9a819046ec718da43c3185f72ec17e5a92b175de720171c3c8d15ada2a3155bc7ed14e1fe2c1486898113f192231200b13610f88ec40ff80d610ff0f8f00f68620d0f2861440eee984c0e7bd9d40e0c79a80dc125910bfd950d0bccabdb0b5a667f0b342a240b2473330a89c7c70a43f8c20a3d540c0a226c6609e30649077731a505cba88c041ea1a9039dae0b0367babf02cd0f530275e34a0121d32500e1b2c500a80964
  | 5, 1 => 0x5afb55af5ac9d34a59e6d32b591aaec2587d76ab58585cb257138fcb5699c60a55768eff54c1ac8c53d021ab526d309b5239e30c522a1ab751beb576512ce7d14fc5dc644ebe65674e4d2f804db6cf934bc4d8304a55ea3749c9421e4845cb2d47e653c947cc016c47a8dcec4779edf2471084dc4660c7cf4566c9c9429931c34262905a41cbe24041aa527b419386d040975b703d39179e3b9345ad3b13ae823b12c98a3a366263390e5d0638e989e73854343237570c87369570d335ee974935615db534c34e0b34a77c2032b54b623295249d31c996d2302bc95b301390ce2d44a0602c5aa8de2b103e042af892ee29f1f0e429a687fc28c18c6e27ece3d7
  | 5, 2 => 0x918438eb909e2e138fb4ca278f4662698c1fcfb38c1a47938bbcb9088a14172f898aaed386b77565861dddaf860c089485e68dd885923ed38569e259844dd9ff839a79b581fb54ac8196a79581818aeb80b01e4b801aadbf7fa0e3fe7f03abe77e56f70c7c328c0679ad2eab7642d441759dfc1174940e34733975dd732d900e72f65ff972b3c64d71201fac707e6fa16f0c881b6eaa03976df19ffe6d039fad6a9aa4c46a8503566a4c560669067c5868d614a767c47cfe675cbc4e67456af166d0377365f69df1651a489663e16b5163c0e30d636577056347194c6314183263034ee0622fc9f061f9d6a461914746615f2b385fa5a2385e605c4a5bdff3c4
  | 5, 3 => 0xc66d1e10c615ffe1c589baa8c5884724c54bfbe0c4aae1dcc4173139c1411d49c0ff6c32c0b240bcbf54671cbd9a6597bc663ca8ba6d9a2fb922a9f0b83edea1b799974ab66216ceb6466166b62f4a66b4725c1bb368e7e6b224b1e4b063d182b021fec2afea07c1afbcc5a3afb59eb2afa83501aeb6411cae816d7cace68cd5ab4dd8fcaad40f3baa7af126a9ef384fa87f0608a81355a6a6e1e102a631b221a52292f1a38ffc27a258c6e5a09efe2c9fe5fb7a9e3caa1b9dc2e05a9afcef3a9aa1f5c799ef9a7899bfab1998e965d0986f9c0f976683da9641097795e0076c956cc837952327c793d70007933a69ba930de6c5930d166c92f0143b92b2a0b6
  | 5, 4 => 0xf6fde3eef6e16c22f672d8c8f63d2adff5e51220f5b8e15df56c4d06f482b956f44861caf31e9091f2fe096ff2c2e85af0fafd4af0339d06f02c4982efe49be2ef7629d6ef24b3aeed41eca1e9cae24be916c107e8c95eace7f25fb6e7b23fb9e73875f8e4df0101e454fdabe450cbf3e0b33499df558f2bde1fcc86dd6215cbdb1ac53adb112feadb09c3a3dac5cd0cda8ff9e2d88a2ca6d822e97dd6b3a6ecd5f740a4d5c780efd510abc2d507a2b8d4ec9c1bd4444562d23236bed1e8f11cd165a67ad1012662d02f69f7cf1354a3cea2b2ebce28e92acdd8c950cd83fc8fcd82ba59cd2e67c4cbdb7bb0cb8b13e7cb831696c7db2379c768b0b9c6e5fa77
  | 5, 5 => 0xff1061e2fe78175ffc9e15d5fb2689c2f967446df933e13cf8162ca5f7e532ecf76b692bf72f68f4
  | 6, 0 => 0xe35f2bb0db357ba0d462aa70d0ed6030c65e1900c3fddc00bd1f2840bc613ff0b96443e0b7fb2c00b67a8380b2515840b05e8ff0ae1ca470ac900e60a3d540c0a1531b70a13169a09f7bca609e6724b09b7dd0409b07e8708bc17b408b1ad3708ae621908abbd630823b498080ef65007b07b0707a6e00007372c0e0687694c0652fb9a063b00ae05e6818505cf011105aeb70c05a730f30585a12e0557111905057d3604c3a6be04aefb650461a8820449dcfd03cdb02d03b3fd23038b6e8b03694df5035496cb033a33620311a4ca02d184cd02a311da023b5a6e0235201701f6515c01c190ad01bb5656018b6403010e462b00f58174003e2c5a0003f2f8
  | 6, 1 => 0x1c669a671c4118391c3d6b481c00f0e41b23380c1b013b761aed95511aa970b71a9438321a2e581b1a16ffff19c641a819b09167194db928193e691c18d3ef6718cd65491843097e18317c62181f6d55181750f217f9ffdb17d3b27717c93fbd17ba5756171de189170f351a170be02c1702a69c16bc66a716b9f9d816ac8fc016758a6f16429ce6162d220c15d741c115b776d814b446231488f89114532e5f1415524113c61da713b6c19a13b14674133da0ea13145f0b12fc6f031280fc95127c11cc124eae08120f4dd711f3d8f311d64474111efe6210e9a0c2105a987e0fc6a6900fa1fe6a0f68620d0f5e5e9d0f4cdccf0f03ab230ef492500e9deae8
  | 6, 2 => 0x2b9c807b2b25f13b2b22d2db2b063c2e2aebb7d92acc82da2aac277a2a87a7212a2cac6629cf019028dac71a28a53d82289f9dfd288f2b1c27abdd3327aa500d2792ffbc2731138d27228425269ef7d424c7782724afd73c24acf274247cc5f0245fa6972402fc2f23a80525236938c7233feed5229676b9227daa3f21d8f9a821d5421c21188fac210ea6db20cc82b220c007d520b9cda02061d342204333f61ff9b77b1f80ed961f7ced9d1f522b551f4c47991ef1b8c71eec51421ec898a01ec1c3381eb6bdc11e96d9ae1e952dfc1e66cacc1de9da801ddd27331dc256ee1d742f4c1d7010bf1d635d721d357f0c1d1ceff81cf480fe1ce451e81cb73509
  | 6, 3 => 0x3683bc1a367f9d8d35ee974935aedc323535f1b834fff6b534fcf69834de66f0349fa1e534832cd73473529834619d12343de52834015b8b33f988d733ebf0b8337fa376330b797932c01e3532a5bacc329ff9e0327d2c34326671cb325308ad3226301f31eca80a31ad943a31956de73194cf83313502ae312d18173126ddc03107301e30ef688d30e5a05930ce466630bb38ed30b8e16530860338307b845d3004d78d3001ba9c300101532ffa5c2e2fc756842fae61162f9420cf2f85f1692f7d56632f1a570e2e96dd4b2e7477002e6dfbd52e1520a12df223be2de690692dd1c8972d784ba02d62f02b2d14ecb72cea65092c08e5d62bd8573a2bc2eb02
  | 6, 4 => 0x45ae24504566c9c94547f874451edfb544fec4e044357e0943f47ffb43d4516943bbb448437ab63a4358defb4341173643070fea42ff15d342c74d7542ae194e42a21c374205a66a42049e1f418ad45e413fc3a1411a6d6e411a3f8240f3ae9040c1f5ca40975b70405dd8863fe390ab3fc50e7c3fa5a11f3f9c0b043f8fe6a03f88ce613f19758d3eea7b693ec93eba3e99b9e43e2e9fca3e0f34173d956a563d6ac30a3d6859c63d513af43d3672e93cfae6423c811c813c19184b3b6dbda03b5d949c3b4ef7923b425d5f3b09ad9c3af3f3df3a7170693a6b8cad3a0100c739ffd9a139e1084c3971be6f3801b59937d8256e3737531b370370a336f9674e
  | 6, 5 => 0x597ea22c594e75a8594e687a592388fb58d5e42e58b083e85899cff458585cb2583fe23056bcdf4756b28ac15685f06656320e9e562a7107561c9fee560c26a5560a97bc55ee010f553788fd548ec14e536c6a455353a58e5320faad529c7f785293a2145222b5b751a86bab5191b0065187a61e510ddc5d50cf008d508329bc5028da5a4f60fc564ebe69004e4b68a84e4185a24e24995a4de5b7a54d5a359d4d15467c4cdb98294c8f30444c4c77304c3914924c1ed66a4bc777244b4dad634b29907f4b15976f4acda62a4a39f0364a0b16ea49ac72564925815f491dbb5e48eca97748d6f7f64835c2d647ec042a47dc45df4724c14746ae738646258142
  | 6, 6 => 0x6ba5c5946b5b279c6b2bfbd36ad4dfa66aa37efd6a13d3a968d2272d688ad35b68585d6c67624b22672934a066ff451065eb24f7657aa1dc64e8c5a864e8873264a096ab6444c673642dcacb6425243d641134ff6380dd7663651041633cf40d62a52797627eec41626d504d61f3f2dc61e684c46191b78961582f746137eff8610edb5d60ffd89e60ae1b6b60860edd60673d886066a4935edfa2a15edc320b5ed92ed65e85de785e60bf9d5e605c4a5e3b2b0c5e32d4555dddbe845db90a945d8d7fad5d64f1155d3fee615cf441715cb37c435c7c94645c14dcf85c0ea2a15bd72d6e5b8d24615b757e4c5b1a3bce5a7eb6fd5a6d94825a651b445a04ed3c
  | 6, 7 => 0x7c0caf977c004c5d7bbeec067b6aee9d7ab934cd7a723dab7943e5a679123c6878fad22677c35d0a77849d0b76c1f492762731ae7603ce3f75e6e2a375ded20075c55e4875523f9274e5dfb374b37fde744992bd7413fc3774010e1e73f11c0a737d21507339138f7311ad8b725df5487257db957232d4df71e0e59f71b7d4da71aa60d171876d5371671bde7164fa8f714f6efe713e0b1970f65bc87095e9317085f4d8703f699f7006a4966fabb69b6f9fbd566f877e256f448cea6f25f3956edc44dc6e627b1b6e5f14fe6e5d5d606e2cb0e96e10e1f86e0487da6dfb363f6deed4cb6dbbc48c6db8bcb06cf7dff16cf0fab16c9990a86beca3eb6bbb9a5c
  | 6, 8 => 0x8c4d60b28c40df838c3ff4558c37f0a38bfa94d88bf0fda18b4518248b2efdee8b2a39e78b267e9d8ae5113a8acafbaf8abcc2b78a5506e78a2d7ddd8a06609f89b3b41c8990f9728987e3a08893fa9e884995668841ea948817832b87f8db5387e6b4ae8747283a86ea894e86cd5e79865d25fb8617458e85ade7c5856b9b1a853318bd8515f814848d1653845ac2e9843ddcc68400431083ea253783705b768327a7118305ccd9829fdd54827651ca823496208211e05f817a266a811fb35880e9e275806166d6802387f8801d9c6a7fd4aae47fa9be377f4d0fdf7f307a137eb534307ea29c0a7e84b8827e467fbc7e41b8ae7d8ac0b97d10f6f87c15b475
  | 6, 9 => 0x9c492d209c3733df9c1987f39bde20a99bcad7699b6db9b99b39f2d39b10ef749af6ad619ae951c69a9cbabc9a97833d9a8782379a6328459a396f679a0db876984500aa983e0a169832b7899818d79a97f65ac597f3d25797e48fcd97c3e4d6977c91049757fadb972e9f67972bf4ab96d468cc96c76f2f96c489e796aa51e2964da56e964cd7fa963088219625f2929623b2df95d30e3995a001d59593dd7195563786950486d794ab4b3d948c74ac948abd16940a19269396fa709389b078931e8a6d92ec9c20925d00189204359890d2e9d8909a08e58fde83058fd2c4f28f0ab6bb8e4cd5228e2a299c8dd6a3658dbd3ff38da0f3728c843fa38c797c6a
  | 6, 10 => 0xad19a5f4aced96dbac7c7e62abcdae69abb94df9ab99a75dab7d8e8fab03c4ceaa705a73aa12975daa123652aa042afca9deed53a998cd9ca986eef4a8d7f0dda8c03886a8804ee8a84d19d0a77c979aa7554154a74a1a21a7398ca7a72464f0a71c22cca6ed2213a620327da5eb8fc6a5e0271ea5a0f9aea58453dea571c605a5665d5da534423ca5335c43a46c9222a410f5f5a3244b76a3235c35a3178299a2f32a51a2beeb03a292e4d3a28fb740a1ee5df0a1eafae0a14fdd94a12a8fdaa10eab04a0af06e9a0353d28a0123b659f9b44bf9f173e059e419bfa9ddd3c3a9dc318ef9dc1f38f9dbf22689d66bda99d4829ce9d2791d99d1a99c09cecf3e8
  | 6, 11 => 0xbdb229e7bd9797e2bd1dce21bd0da304bd004904bcd30d36bcd2773ebca8737ebc94ddeabc5cf162bc3e112fbc021c4dbbfdbf37bbf129efbbab4a3abaf7f681ba68dbd8ba368319ba301b82b9ec9b1db9a40d15b972d15cb8cd4a78b86406c6b84daa85b742df57b734589cb70d2cc6b680c70bb638e5e3b5b1ee75b5ab9985b59b1827b5735a45b558b9eeb4d82576b4aa4f4fb40f1fc9b407b5bdb3c9a4e2b3797b67b2dbe2e0b2780944b2453115b1c996f6b1bcc1b4b1b06f23b142f7f3b11a1dd6b0b3b319b090f86fb063d182b01df276b0172eaeafea07c1afe1f92bafd6fbfdaf5d323caf1545a1aef6451bae87a63cae1eeae2adcd5d76ad9d446d
  | 6, 12 => 0xcb831696cb6f4dcacb4143d6ca59a629ca2979a5c9ff02e6c9e77ee0c9d6368fc9a2e4d6c980093cc9066f09c8eba07bc8e44eb9c892e2ddc8611a3bc84e828ac83cf61ac805d1e9c7f5777dc7e08c27c7d4b8c9c7b8dbe5c6bcb085c69a26d1c68edebfc66d1e10c62f8acfc6205d10c5b92cd8c5a36b13c59c0f8bc57f481ec53e95a3c5317b66c52da330c518363dc5157088c4dd3b37c49e6c7cc45bd8e2c4254359c3f64480c37ef5c8c35fad82c35bfc82c326fd94c31c671cc2e232c1c2aba9b7c26455e5c1ef23c4c1849a1fc164c160c10db773c09a4906bf64e692bf528c2bbf18d697beeb1cd1be57f9d8be426be8bdfc7464bdb94bb6bdb7562c
  | 6, 13 => 0xde4e472fddc3a7c1dd9ebc80dd38e4e0dcce618fdc3357dbdbb98e1adba312dddb9fa46bdb35211adac9be0cdaa9aa4dda6f4c38da5eb9bada3173a5d9fd0a82d9dbe1ddd8676479d81c6395d81a4f60d7ff4b7dd7da57e0d7644343d709fcefd6f4c3dcd6be8ba5d67afa1bd5da4115d5c26045d5b7ecc1d5a46ab8d570bc7ad5607754d4d1e4c7d3a58a4ed3886d01d3874138d37c7d5fd37c6458d2b1a4c4d2ac1ae5d22305c2d1e2a1f6d1ba208dd1b0a8acd18174e9d165a67ad14afd4ad0d2a4f0d0986b8ecfe00618cfdd1569cfc03783cf5ed8b4cf3a9ca1cf03f90ecf01b95bcec0d2e0ce62ad54cddbfd19cdb9dc1dccdc06c8cc634676cbe97cb5
  | 6, 14 => 0xec3fac2bec3e94a0ebc4cadfebb7b0a2eb70d9ceeaef7ce0eaed5530eac54514eabe235fea5f5f5eea4509fdea3299b7ea15a837e9e231bee9c1f7ffe9259349e922813ee91c69d2e8e43945e8de58c6e8c899ade8abc988e87b8690e85ba9aee82c23e0e7b25a1fe6f0b27ce67bd783e65abf2be5c2887ae582681ae5553fa6e548beb9e53fdec3e53bf3abe5249317e4dee1afe4db75e5e48fe17ae485b15fe47fb3c3e46517eee41dcd1ee41be642e414f814e35cf05fe318ccb4e2f11f4be2be423de2a44cefe2053f8be1cb2df2e1a96885e168dad5e1565d02e12f9ec4e120aac4e058fdb8e0377b51dfff80c1df558f2bdeef7a9edec8b9a6debf1f0f
  | 6, 15 => 0xfa888973f9c52d93f9b8db5bf9b1a3c1f995010ff961d445f95801d0f946c39cf937da00f91b374ef8dbda56f8ba1f8af88173e6f8815adff8664e23f85829f4f7d13286f7076d35f6dd2836f6bfd4c5f62908b7f5ffa9c5f5c3a965f49528bcf467ce1df409f3e6f398fd5cf2f39987f2e97bb2f2ac98bcf27e71e1f27d92edf24dba2bf247300df21eb225f206e9a5f1cd664cf171b08af13fd6abf10821f1f0a0f1b9f0a0b18df083d46cf0265a84f005d070effd3569efeb9f78efea1d52efe6a3ebef758b72ef71d5b7eede0961ee9adcd3ee56a43bee02c355edbc1497ed88f994ed532f62ed41eca1ed155344ed12ae8eecc74cd8ecb5171cec9a3537
  | 6, 16 => 0xfff95614fff3c293ffd7c64fffc46299ffb9a9a8ff8b6451ff7442bfff53ef1eff2b55e1fe91d148fe644240fdea787ffdc8e8bafd918032fd90322bfd013d51fccf556cfc986d8dfc70bb77fc6939cafc311532fbf6f1b6fbe36188fbc35126fbb74b71fb9ab4c4fb4b56adfb3614f7faf148b8fac4da4a
  | 7, 0 => 0x2ae5eba42ad8df3d2944321727f4ef94275f22d4269ef7d4265baf1f25687c59253476cb250987da24f217cd233feed52277ace41fe2ebd21fdd4e0d1f80ed961eeda5a01ed342371ed19bda1eaab39f1dc256ee1da9d4e91d5a9f821d54652b1b5d716e1ac464b61a7c3672198387541929410018ea2dbd1790008b17505a461733c3991603d81a14d0e8d514b4462313d9649e13a0b8fa12a6d5170fb51e2f0ee7b3d60e828a870e1bddba0e08c0c60d6675210ca130c60c4770990b0ae48c0aa3471e0a2fa0ce09220869075dd9b40750bf770644876a05de18d205a3df70057b4093050176d20444d85d03e7dec1034b68f400e1cd8e007484ba00054878
  | 7, 1 => 0x5b1ff6565a624d8f59e883ce596d5bc7592e792b581a2b56580e4169568d02b4566ec2c2551bb314540c486553039b905218ac6251a86bab5187a61e505536cc501c3bac4f9297ac4f0f45924dd8d92b4dbf3ef44d85b6df4c5447c24c3f98b64b9ac9714acda62a4ab365e3499ee2ae49946c7348ce810147fb2bfe4724c1474645364f4308022f42e024f13f9c0b043ec9c3173e887ddb3b8118563b8045083a3a3e6f39091f9438fc6c4737d67a1d3649210035b64bcb34e38d47346cfe3c3466741e33ecaa5d33624e92325ff449325308ad32459e9531dbabbb3194cf83314c672030a628a630220766301706cb2fa83da52f7273732f3497552b504045
  | 7, 2 => 0x8e5858a38e31a2fe8db04dee8d48edf48d002ab38cd719ee8c40411f8c3e016c8b8469c68b44c5708abf026a89fb89f089944514891a7b53870722a386c50aa885f3957a8525054884dfe71084be35258423e23083f16c4183aa186f8103dfed7deb60717d8d01b17d18f02c7d1337f07cbf73357c1f1db27c004c5d7b3046a17a536c5679b0b634795219697842aeba773a01e574bcea9773de408373d4b29c72510343723b722771cb881a71a5357a6dbbc48c6d915c176ca6eb326bee45a16afa0b2b674e037166e6bc386607b215641584cc63a09bbc60ee9ef360e1074960860edd5fb6ab5d5f54c31d5f13c50f5ea521e85e605c4a5d23e3335cb37c43
  | 7, 3 => 0xbdde3017bdaefc54bbce4bfdbbbdb9a0bb318079b8e138a3b8a46e02b88602bdb7280600b5a6c74bb56f92fcb3d718ebb3ae0fecb35d4f2ab3159fd9b2ed5bc3b2c7ae3cb24de47bb214cf77b1e6b443b1c996f6b1bf0167b16c1d0eb14537a6afc724b0ac3317baab8da8d2ab3d88f8aa29fbcfa8f49b7aa7246903a6ffb95ea6ce01a6a6bfdabca6640a84a54cc2f1a4b72a7da3e7ac03a306aa21a221c6c6a16d69aca0fb761ca08aa900a0353d289f096a4b9de71c899d96473d9c3ef86c9bfd06c89b6db9b99b42cd0c9a3baadf9a2b448299c1e11e98d9399098aa05cd97fcac909787534b96ff66be96876998962c89f29566264991c7c26c8ee16cc9
  | 7, 4 => 0xe13f90e3e0c2b027e0377b51dffc804bdfe25d00df7bce55dee2e83ade7b4196ddfd64badde28de0dca6c648dc3357dbdc2cfc87da842ba6da381babd9773eecd94b38bcd91c69d7d8b6dcf6d86c1c0bd7f2524ad79e58b5d7832962d71d044bd6ca8f4ed631b0e3d5ab0e47d50be031d3fd8b05d1c5bfb5d166a18fd10c691ad0c3f8dad0c14dffd0929f59d0496dadcd497df8ccdc06c8cc4cc1eecc3a1349cbd2f82dcbb03d83cb316674caf64111caa0d2d4ca2a6d80c99825ffc9666c4bc8eca28ac81e1258c7cd2bd6c7525ccec6ecf37dc69cd3a3c6096948c5a57cc7c58f9f87c531dc71c10ad4dac043c832bfaa04cabf303b09be2bf3a8bdfadab4
  | 7, 5 => 0xfffe26c3ffb6dbf3ff651a0bff3d1232ff34ed87fe7c3573fe5c6d36fe21605efd9bad12fcec0009fcc8ad99fc881fe9fbc35126fba6e7b8fb52bf94f9e1749cf85829f4f7e17249f7529ceff642b922f6192b55f5c8ef61f5a5bce8f59d07e4f50f214df4fb26f1f47feae0f3e119a1f21408f0f1de8118f0f98629f04540a3eed46e17ee9bc273edb8eb6eec6bb3c5ec317a63ebf1ea04eba63305ea7ece27ea59e1b5e903ca3fe8e58db2e7828b8ae6d916aee5f2b4fee5c2887ae5bf26fbe548beb9e4aefb51e425e686e3799afce36dc79ee2ffd13be2d8d158e1b96be5
  | 8, 0 => 0xffce4065fe98e010f7c60b5cf38b611fec2bae2ee76c0702e128ae5cdac949decef65dffcde6f350ccde467bb55aeff3a4b38a289f43274498ac46c5758192a35e605c4a4f85b9324b414c7a29a1cf9b209a85a71ad621071161fe36078af8d900e1cd8e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x3edf6bd
  | 4, 0 => 0xd76fb9516e97322cacfb6bb1dc8bd73a9464fb
  | 5, 0 => 0x2301c58f17832158bc6b309c8ac14975466359bb0009821a817e0b240a04c4c7b3785c157b801eef8793dddcde2e305ba687dbd978f86b309ef0129ba09887742f1acc2029d14a6f
  | 5, 1 => 0x3da9dbadc14bf0945163b6c32c417374222c0241177037b3183c4c3414e04d134a65d6c66f254d06a5883d9ae4262f5d2ac0535d58ed0184548f653371ec7629b45eef6753d84ce8
  | 5, 2 => 0x5e0948ecb47af9b0be82a951c1d6006c0a2962935589361b69b20b5fc1976c7582fd884f6ea5548c77a82e0a186db383cac81b5d76c16c01d806c143184cc034331c4fb69be804e4
  | 5, 3 => 0x779e06ae363b500aa749371f22823815b6e9621719478381f54eff263f576e929800c6be0f02c52e353971580564b4122286e0c4422c12ab18628132fd84636783d7cc36b1e18226
  | 5, 4 => 0x603dda4ea12b61821e722215828563d9f0046abddfc787419890da6c81498c46cc018647188109e4c4ab858a8f630a1ae476c225b69a4082c4c476d36558a714885e86e5b099f0da
  | 5, 5 => 0x1c0f36f015eeac188440e0f
  | 6, 0 => 0x2e1b43e77538fc3038019f8cc2500149340326078e6004816454aa130180a00550b04a2c01ab0c2a8160e8ce3513104020f1d15cbe1f4d0f4b60c359183e3e018306e16030007e3f
  | 6, 1 => 0x128aca6591f8949ea03a00000661f8fc5a381e97c74a922238b45b00094c29a1207c143a078308435391d87a10078f0347246014c073000e0b43f538048e4420810c6061d04cb60f
  | 6, 2 => 0x131042c182083c742946970c6255495c700435a900a7e138b46a4f55a5400414b0955098520102871552a08e7c002d46a0f0f80c009a140e8f2672e1083c09390ec1664559840a4c
  | 6, 3 => 0x390ec8e79238009e1335a54be68129e4b6a8568147e610f89480b806141088e289084a441d014ce641d95d1e4e022500a3b1203c9664471484a573a800f224029acf4030282c16ad
  | 6, 4 => 0x1291c1445019047e5d1d0e0e21c000f01205160d4be5b001191a1f162c4fa044d068f62c12868303d0f8d47e3803035623a0f83150635394878142e0000ca8148a0f2034d0d41e42
  | 6, 5 => 0x1a8a14e624782c6a004829d084112834e63a1680cdaa80d000060f1d0016ca75782c8e900311cf2a72480cbe03051155a5e2e1c82008029c53c0347168be6b162346aa732248e418
  | 6, 6 => 0xf80018792c18c843d1d810300b2283550042e89c307101a3cc2573ea681a4746894ae8e3c8794eae050115a5d23ae4e2021612c0052320d4726d0e24c6a3c02a94f81701a311c00
  | 6, 7 => 0x31a00b66b0b0783a5c07a280061509b4f2000f9e01e18438691e034611c4aa70008cc6630d2a4b81e48170c235251b5143d319e4a85c208e8780116860283d16215188c53a9c4aa8
  | 6, 8 => 0x3d238b2015286c6a0631a380008142e8c61e2e18858723c95c5ea72b8a0d6262b9c84c04149203035001dcbe5b359380657392b4d64b3c800922c050e430030191c28ac5397cb666
  | 6, 9 => 0x3c9ac346416134d65839018082531969445c0311c0c5b1fa6cd6451c16c90631a901500f2817c00470516cfa055200c5279001e8e4183c9780a944511c6c1820190c0ac5387d1035
  | 6, 10 => 0x3d194c23d0589c3e0c1e900be2c16940ba500fa9cf00d3d1c8e465019dcfa63018b4ce5c002a8e4541e8111413060f48e5f0fa186a165407d6447018fc0a5b148fc063f1c2a06638
  | 6, 11 => 0x2397cb606358f548a73a96cf05f0fa683c722f059343e130dcf0a735a6c7e044d0981825220f4f27532810a6b70198402063f80c8e9c1291c9203560e40025201413e7235a601e34
  | 6, 12 => 0x5b1e04a0c241044a03000580c64410b42041001c8ca471d000584c100112e532b87c00353097c1603000f4145714000066b2f8640a5b450e814140d11c9010018f4103d0295c0057
  | 6, 13 => 0x191480f2fad0186f001786a48129f450831f830d6040f290c85f2f95cb61e35974ea5e05800a8000f0fc166403030065b1c185020c1e8f4ea050f95c9e0b4c254d69a32a70c65c
  | 6, 14 => 0x20fc703d060943c1a2b9147a0b160f4d63e3ca5cb244078dc301a0f830a89b469d1584e3798400a91fa501412130e07a13128f5580501a9cd60c0f0f8300b140153a7900254ae9b
  | 6, 15 => 0x1a894f241261711ca51d14c343d1f82d34550616852571a8012025168615835239c82c033097c0a9a2d87834952c878586426028822607898740301858be062d89c0626061c8a804
  | 6, 16 => 0x58aa160e0069b128141808208e8ce251e80c7a3a1f190203725ac0100a470dc0c05
  | 7, 0 => 0x16834681e0b000320d128c006031a0b444000809c2606048c00c0e0b018002d080d01c010180c5a2504058601f04078340b138d4602d040004e160800c2010080201c00030ac681a
  | 7, 1 => 0x1a04010030b01816290984c2813180003c0b1a89c441003088600e1a0004822080c01c00168900c350a0b41613030c00825000641016080204e06018b40c001800c203404004000b
  | 7, 2 => 0x580c1a0c148a4160011040522d080202806068884413080c0103009878680b18010060c0183448061202c1a10068381a2d0004c080b0f0340213040381a03058905a16040084e1c
  | 7, 3 => 0x409c0c06058580c16058a4601e0f02c2c080f8303222000784e0b09878100611090483005834022908000202407034100c1388820240700c321e0402c10270c8503c22058644800
  | 7, 4 => 0x180608020400027168383c1f0580410080f0404e10040781c06020c01a0e120381a10060c010130f00c3c1f058643c220d0d0320300000000404018201e04088520c080203c0b
  | 7, 5 => 0xb0400c080f82068100d078080e000343222000880c1f0f0303e2212058320013840080e040580210080201a101a82c1c291a0183e1e06040321e1682c0625
  | 8, 0 => 0x1020100201020040204030100801008100202008040801008180206
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_195 roots_195 6 s ws hint
  | 1 => checkCutEntry dom_270 roots_270 8 s ws hint
  | 2 => checkCutEntry dom_271 roots_271 9 s ws hint
  | 3 => checkCutEntry dom_274 roots_274 6 s ws hint
  | 4 => checkCutEntry dom_306 roots_306 8 s ws hint
  | 5 => checkCutEntry dom_310 roots_310 5 s ws hint
  | 6 => checkCutEntry dom_317 roots_317 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_320 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_270 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_271 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_274 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_306 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_310 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_317 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_320 goalM u ys) : RunD dom_320 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_320 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 138 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 138 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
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
private theorem z6_168 : ∀ i, 168 ≤ i → i < 189 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 21 168 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 189 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 z6_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 68 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 20 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 68 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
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
def RootG (s : Nat) := ((roots_320.map (· &&& dom_320)).sublists.all
  (rootCheck dom_320 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_320 roots_320 goal_320 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_320

theorem low_320 : Lower dom_320 roots_320 goal_320 10 := S_320.noCircuit

def dom_321 : Nat := 0xffffffffffffffff
def goal_321 : Nat := 0xaa00aa03ac0cac0f
def roots_321 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_321 : Lower dom_321 roots_321 goal_321 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 12, 13)] (by decide +kernel) (by decide +kernel) low_320

def target (x : Fin 6 → Bool) : Bool := (12249977919195884559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 1]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_321.testBit r.val = true →
    roots_321.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_321.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_321, Avail mask256 roots_321 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_321 hfan 0 roots_321 roots_321 rfl hsup0
  set out := (execN C.gates roots_321).getD C.output 0
  have hout : out &&& dom_321 = goal_321 &&& dom_321 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_321.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_321 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_321 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_321).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_321)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_321).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_321 &&& mask256 = dom_321 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_321 = goal_321 &&& dom_321 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_321, hd63, hout]
  have hncT : ¬ IsConst dom_321 goal_321 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_321 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_321 roots_321 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_321, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_321 roots_321 0 roots_321 from rfl) hwsD
  have hL := low_321 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126749__k11_aux

theorem PEqualNP.Outside.V_meta_126749__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977919195884559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977919195884559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126749__k11_aux.upper, PEqualNP.Outside.V_meta_126749__k11_aux.lower⟩
