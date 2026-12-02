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
namespace PEqualNP.Outside.V_meta_126711__k11_aux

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

def dom_45 : Nat := 0x111100001111
def goal_45 : Nat := 0x1100001010
def roots_45 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_45
def pairsG : List (Nat × Nat) := [(0, 32), (8, 12), (0, 4), (44, 36), (40, 32), (44, 12), (0, 36), (0, 12), (8, 4), (40, 12), (8, 32), (40, 36), (44, 32), (44, 4), (8, 36), (40, 4)]
def r1sG : List Nat := [0x0, 0x8, 0x0, 0x2c, 0x28, 0x2c, 0x0, 0x0, 0x8, 0x28, 0x8, 0x28, 0x2c, 0x2c, 0x8, 0x28]
def r2sG : List Nat := [0x20, 0xc, 0x4, 0x24, 0x20, 0xc, 0x24, 0xc, 0x4, 0xc, 0x20, 0x24, 0x20, 0x4, 0x24, 0x4]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c040404, 0x2c2c2c0c0c0c, 0x282828202020]
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd2ecd3e785c1e5a4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800000004400000044020200000202010100000101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xba38ff3a3028cfd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5c5902a2ebee1411
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 45 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_45.map (· &&& dom_45)).sublists.all
  (rootCheck dom_45 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_45 roots_45 goal_45 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 4 := S_45.noCircuit

def dom_46 : Nat := 0x1111111111111111
def goal_46 : Nat := 0x11001100111010
def roots_46 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111000011110000, 0, 16)] (by decide +kernel) (by decide +kernel) low_45

def dom_113 : Nat := 0x50005
def goal_113 : Nat := 0x10004
def roots_113 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_113
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (18, 2), (18, 16)]
def r1sG : List Nat := [0x0, 0x0, 0x12, 0x12]
def r2sG : List Nat := [0x2, 0x10, 0x2, 0x10]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x121212020202, 0x121212101010]
def goalM : Nat := goal_113 &&& dom_113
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
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_113 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_113 == dom_113) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_113 goalM u ys) : RunD dom_113 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_113 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_113.map (· &&& dom_113)).sublists.all
  (rootCheck dom_113 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_113 roots_113 goal_113 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_113

theorem low_113 : Lower dom_113 roots_113 goal_113 4 := S_113.noCircuit

def dom_114 : Nat := 0x5000500050005
def goal_114 : Nat := 0x1000500010004
def roots_114 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_113

def dom_117 : Nat := 0x505050505050505
def goal_117 : Nat := 0x1040500010404
def roots_117 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 16, 24)] (by decide +kernel) (by decide +kernel) low_114

def dom_136 : Nat := 0x5050505
def goal_136 : Nat := 0x10404
def roots_136 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_136 : Lower dom_136 roots_136 goal_136 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500, 16, 24)] (by decide +kernel) (by decide +kernel) low_113

def dom_140 : Nat := 0x505050500000000
def goal_140 : Nat := 0x1040500000000
def roots_140 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_140
def pairsG : List (Nat × Nat) := [(40, 42), (58, 42), (56, 48), (50, 34), (50, 48), (40, 32), (40, 34), (50, 42), (40, 48), (56, 42), (50, 32), (58, 34), (58, 48), (56, 32), (56, 34), (58, 32)]
def r1sG : List Nat := [0x28, 0x3a, 0x38, 0x32, 0x32, 0x28, 0x28, 0x32, 0x28, 0x38, 0x32, 0x3a, 0x3a, 0x38, 0x38, 0x3a]
def r2sG : List Nat := [0x2a, 0x2a, 0x30, 0x22, 0x30, 0x20, 0x22, 0x2a, 0x30, 0x2a, 0x20, 0x22, 0x30, 0x20, 0x22, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x282828202020, 0x323232202020, 0x383838202020]
def goalM : Nat := goal_140 &&& dom_140
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd818b979c4e40fc2acb0ed48a990c469825c4635679ca21e53a1e0ce4f9919ee406823ea0da4f7a3
  | 4, 0 => 0x825c4635406823ea
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8323875365436303863365039633831386538513
  | 4, 0 => 0x86338653
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x282808080000000505000000000000a080a08000000014001400000000020202020000000040400000000000020202020000000040004000000000002800280000000000050500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffe9efffffb679c9a9c9a6365636504980161
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb53411144acb02834acb0000b5340000fd7ceeeb
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_140 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_140 goalM u ys) : RunD dom_140 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_140 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_140.map (· &&& dom_140)).sublists.all
  (rootCheck dom_140 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_140 roots_140 goal_140 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_140

theorem low_140 : Lower dom_140 roots_140 goal_140 5 := S_140.noCircuit

def dom_141 : Nat := 0x505050505050505
def goal_141 : Nat := 0x1040500010404
def roots_141 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_141
def pairsG : List (Nat × Nat) := [(0, 32), (0, 2), (40, 42), (0, 16), (8, 10), (26, 10), (18, 2), (58, 42), (24, 16), (56, 48), (50, 34), (18, 16), (50, 48), (40, 32), (0, 10), (0, 34), (8, 42), (0, 48), (18, 10), (40, 34), (50, 42), (24, 48), (8, 16), (40, 48), (26, 42), (8, 2), (56, 42), (18, 48), (18, 34), (24, 10), (8, 32), (40, 10), (50, 32), (58, 10), (26, 2), (56, 16), (50, 2), (58, 34), (50, 16), (26, 16), (58, 48), (56, 32), (0, 42), (8, 48), (8, 34), (18, 42), (24, 42), (18, 32), (50, 10), (40, 16), (56, 34), (26, 48), (24, 2), (40, 2), (26, 34), (24, 32), (56, 10), (58, 32), (58, 2), (58, 16), (24, 34), (26, 32), (56, 2)]
def r1sG : List Nat := [0x0, 0x0, 0x28, 0x0, 0x8, 0x1a, 0x12, 0x3a, 0x18, 0x38, 0x32, 0x12, 0x32, 0x28, 0x0, 0x0, 0x8, 0x0, 0x12, 0x28, 0x32, 0x18, 0x8, 0x28, 0x1a, 0x8, 0x38, 0x12, 0x12, 0x18, 0x8, 0x28, 0x32, 0x3a, 0x1a, 0x38, 0x32, 0x3a, 0x32, 0x1a, 0x3a, 0x38, 0x0, 0x8, 0x8, 0x12, 0x18, 0x12, 0x32, 0x28, 0x38, 0x1a, 0x18, 0x28, 0x1a, 0x18, 0x38, 0x3a, 0x3a, 0x3a, 0x18, 0x1a, 0x38]
def r2sG : List Nat := [0x20, 0x2, 0x2a, 0x10, 0xa, 0xa, 0x2, 0x2a, 0x10, 0x30, 0x22, 0x10, 0x30, 0x20, 0xa, 0x22, 0x2a, 0x30, 0xa, 0x22, 0x2a, 0x30, 0x10, 0x30, 0x2a, 0x2, 0x2a, 0x30, 0x22, 0xa, 0x20, 0xa, 0x20, 0xa, 0x2, 0x10, 0x2, 0x22, 0x10, 0x10, 0x30, 0x20, 0x2a, 0x30, 0x22, 0x2a, 0x2a, 0x20, 0xa, 0x10, 0x22, 0x30, 0x2, 0x2, 0x22, 0x20, 0xa, 0x20, 0x2, 0x10, 0x22, 0x20, 0x2]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x121212020202, 0x1a1a1a020202, 0x323232020202]
def goalM : Nat := goal_141 &&& dom_141
def NN : Nat → Nat
  | 2 => 1
  | 3 => 15
  | 4 => 58
  | 5 => 40
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa7ed13b
  | 3, 0 => 0xdc8e8895dc2fa145b364ecfc9190879b917bdd68905d6b398ebae68678fa7d7a718bff2c57ecaaf05712cbfa4862af75455f6a3f23b0147e16a89e23
  | 4, 0 => 0xf89db58cf78c20e6f73d3551ed56f880e9272a83e0cfca75d4debe3dd27fb20ccf7465d5c7167acbc3f10dabc2883e40c18d0767b2bf159db2176223ad34b73aa7b5d0cba746b4e0a68705fba4b803b7a23a7d0d9ee49ed197f6c811936f690f926183ba89e0bd437cb53eb177007177760b38516a98beff690309ae67d00d8b6727782462469a275fb9093a5b89050157c9a0d756d28e2653f8efb450a96d744b0a34d4439bb686401637b53c9601f53434fa5031f6906831c61f4c24d1fcc7221d97151d7db3061b3a39f71a7266cf14bb08400f67a8380cea218e0b6140a408faeeba05550a5c
  | 5, 0 => 0xf73d3551e794ad1ae2f4c90bd9446077d7bb23d4d2613793d0d856a9c99bd840c94cecabc5da6d8ac2883e40c0294cc3b46862b9b2df81cfb2ce0e85b1109969b05881c0a48f696697f6c81191dc83e587ff544581e510197e4eebb179fdf3376cbdcae56a067f6b6612986f645bb4d657d899bf4ec4f60b4c3906574662dffc39dfc4e536e70f1f2c9e8e2922b924ce0ea5b94f0d863f3a0b274dbd013b055d
  | 6, 0 => 0xd2fd553f87ff54456a067f6b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 28
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7182
  | 3, 0 => 0x1c4d0301b48e301b388301c4ce3019446301b409301d4cd301b60e302475830193873013382301960c301b389381e184401a4063
  | 4, 0 => 0x799600465838b48593894919388481e604481960149133844818404464e200465340c465338d4810184480e20444ce100464e2c946501854
  | 4, 1 => 0x89960e464e2c844ce103495e658401b4ce385960e44ce2c448d960e465340d48195ce49133ce491e65846502c9481d65846d340e491d4d04
  | 4, 2 => 0x919389481338448de658491840f46544ce464e24046d94ce489338448195d048594064859388480e244481960e481e616485338448193864
  | 4, 3 => 0x91d4ce491960e481e6584858404481e646465838048194064818384465338c485e6584
  | 5, 0 => 0x22653392065340e581955339408193894021653392265340e58194d0116065038958594d039606533ce50194ce2d207594d0565340e2d4081340448194d029606533845
  | 5, 1 => 0x81e65341606584ce50204ce112065338a581940e21594d0380502165841206554d0581f65339604d03845020658392065840f5020653392065340f581e653396065840e5
  | 5, 2 => 0x2079961009194ce40206584120799610581d653394081938840194ce012465340e5
  | 6, 0 => 0x8194d04020653392065340e5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000008080000404040404040404808080808080001010101010001002020202000000004040000040400008000800080008000500050005000500a000a000a0000004000400040004008000800000000000505000005050000a0a0000000000010100000141400008080000080800000005050505
  | 1 => 0xa0a0a000a0a0a0141410101414101282808082828080d05010105050100a0a02020a0a000141400041414000282800002828000504050405040504a080a000a080a0141000001410000280828082808280d01050105000500a000a000a000a0140004001400000202820282020202404040404040404
  | 2 => 0x282828282828202505050505050000a0a0a0a0a080a0941414141400140282828282020202505050500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5c9343ee322839c146d978239baf8c7e8db21045254118251b65a08e6e92314824c0411091044094651082090800c028db2d047374918a0001a4511816dc4b000340a23028388000001000000b002c00000000000000000221c00c2cbe01f004400010110400800007001090f006c0110e006165f00fb0d8fc847b67c97b
  | 1 => 0xfffff7fffffa7fe9ff778ffcf4d07f83ffffffffffffffffffffbfffffd3ff4ffffc7ff7b787fc9ff778ffcf4d07f83feef1ff9e9a0ff07ffffbfffffd3ff4fffff7fffffa7fe9ff778ffcf4d07f83fff2fd773f5f1dffffe5baee7e923b4fffcb75dcfd24769fff90eba96a08e91724d0fb8c8a0e702e49a1f719141ce0
  | 2 => 0x3ffff1ffdede1ff27fffe3ffbdbc3fe4fffff7fffffa7fe9fffd6fff9fe4ded37b7d1ffcece1f724f27037b84983684
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xaa2a2f252388ec2554545e4a4711d84a2888b0148a2320145111602914464022028272023886c200000000000000007efe9bfd5aeabf4b759d37d2b1d57e12aa2a2f252388ec251444580a4511900f7f5f637f71de4f76589ec42aa33490b55d5d0dadc7713d91404100a0001000cd3300dea244497a
  | 1 => 0x1216db955beeb77975fdf7faffff7ff954545e4a4711d84aa8a8bc948e23b095515179291c47612aa2a2f252388ec2440504e404710d8455757436b71dc4f60202c8054a2a816800000000000000015c5f7e5f6fbbddea389ef03edb772b50202c8054a2a81680000000000000003bfeff9bffdffb7bd5757436b71dc4f6
  | 2 => 0x3fffffffffffffffbaceffe95dfbbf8deffbfe6fff7fedeecf37fc8ff6ffdad7bfeff9bffdffb7bb2ccff215dbbb685
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x9100081030610206101061000510305102051010210302102021010210000003000020000100000
  | 1 => 0x8d1014d101491000e1010d1010a1030a1020a1010a100
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 38 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 6 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 38 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 38 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 38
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
  | 3 => 2
  | 4 => 76
  | 5 => 38
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb4010aa8690309ae
  | 4, 0 => 0xd5d14675d3ad7817d2fd553fd2613793d23f0256d0d856a9c1fe7271c109394bbf268034b7bbcbdfb71fae33b2ce0e85b24c1548b225791eaf59b5d0ad449b21a2d69ab9a2c7a1d194182c709202011587ff5445879402ef86804f507f32fb4a779c8f2376d9451974287f3a6d7f586b6d1b980f6cbdcae569ca721b669ea7c4645bb4d663ed633761a0cd0057e8228857d899bf565f419e565052b9524f265b51a95934491a2b7647d3ae1547d16ff94658deed428a21e03bbb05733b824e563292ae1430916bb52c9e8e292bcdcb6f1d5f388d1d3d03501bd657a31ba0a6ca1a3f54d40eef0ea50d863f3a0d418a0e0ce463850b2da3ef06ab583a0586debb
  | 4, 1 => 0xfd4a1642fcd36efffb5addf3f832b834f244b5dae9e29fcbe9ce66fae7c85031e794ad1ae5936abbe2f4c90bdd5f84b4
  | 5, 0 => 0xfbfc4ca6fb5682baf11d8868e3ab8e9fdd3d5b49dc385742d2fd553fd0ae69b3cf89cd3dc9ff9e27ba082a5bb7bbcbdfb6f26b97b0fe4bacaf59b5d0a2d69ab9a036152698ad8da5923f5a4f779c8f2373562fac6f0a29616bf46a9d5ed914ca5538142c4b42de063c1b8962372dcc083292ae1428582eb22736583c1d5f388d1bd657a31bac6aad1a87ce3713db13d010d86e840044dd0c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x46
  | 4, 0 => 0x21824319b205c8a3c80aa38062a44f11c84990032114b3c947190c01a8e6c08c960aa73da2a200e7
  | 4, 1 => 0x190f05ac4639913
  | 5, 0 => 0x4038807090e91004600c4620806380c0028641004019004
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 2 => checkCutEntry dom_136 roots_136 5 s ws hint
  | 3 => checkCutEntry dom_140 roots_140 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_141 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_136 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_140 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_141 goalM u ys) : RunD dom_141 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_141 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 58 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 58 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 40 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 40 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_141.map (· &&& dom_141)).sublists.all
  (rootCheck dom_141 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_141 roots_141 goal_141 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_141

theorem low_141 : Lower dom_141 roots_141 goal_141 7 := S_141.noCircuit

def dom_184 : Nat := 0x5500000055
def goal_184 : Nat := 0x1500000054
def roots_184 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_184
def pairsG : List (Nat × Nat) := [(0, 32), (0, 2), (0, 4), (38, 34), (38, 36), (38, 6), (0, 36), (0, 6), (0, 34), (38, 4), (38, 32), (38, 2)]
def r1sG : List Nat := [0x0, 0x0, 0x0, 0x26, 0x26, 0x26, 0x0, 0x0, 0x0, 0x26, 0x26, 0x26]
def r2sG : List Nat := [0x20, 0x2, 0x4, 0x22, 0x24, 0x6, 0x24, 0x6, 0x22, 0x4, 0x20, 0x2]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x262626020202, 0x262626040404, 0x262626060606]
def goalM : Nat := goal_184 &&& dom_184
def NN : Nat → Nat
  | 3 => 14
  | 4 => 20
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x83a7b5de6ee07fe669ecf1226858e80b38fe970638ddb73a32a8a360299b658326c5b61824056f0120a5ca96195c41e30f9b59e60aa7cb22
  | 4, 0 => 0x88b72b9e69ecf12261e48c504cc5bbd04a18b5f73e186dcf366cfcc336609bf33584cf75336817f124bac9f024056f011f743c711d1223c119b03c920fce3b170aa7cb22061698920349a220029f6650
  | 5, 0 => 0x69ecf1220aa7cb2206169892
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xc309c18a3a41478718e9151e1443bc12747a8e0b09d0c33ac146a404d8a19d1433
  | 4, 0 => 0xa28624a4e064a41aa4c51434a28614b520a4a4e0a4050c33a40c34bd1434a41404a4a064051433a41434a41c64a28e34
  | 4, 1 => 0xa414540520a3a41474b52064
  | 5, 0 => 0x520a3051433a41434
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000214000000002280000022c50000000088000000a9100000011220000000040000000508000000080440000004488000000005000000550a0000000a140000000000000002a8000000044
  | 1 => 0x5500000050aa000000895400000046a800000025500000000a8000000a944000001468800000285000000050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe38e38fffe38e38e38e38e38e381c70001c71c70001c7000
  | 1 => 0xe38e38fffe38e38e38fffe38e38
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x254050dab509bae9aa1082a40a0655451fafd0b509aa68a2
  | 1 => 0x7fddfb75dd5b559bfe6f56f52f4
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 39 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 25 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 25 0 = true)
def wireS (i : Nat) := if i < 25 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 25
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_184 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcccccccc, 30)], [(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_184 == dom_184) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_184 goalM u ys) : RunD dom_184 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_184 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 14 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 20 0 = true)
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
def RootG (s : Nat) := ((roots_184.map (· &&& dom_184)).sublists.all
  (rootCheck dom_184 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_184 roots_184 goal_184 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_184

theorem low_184 : Lower dom_184 roots_184 goal_184 6 := S_184.noCircuit

def dom_185 : Nat := 0x55005500550055
def goal_185 : Nat := 0x11001500110054
def roots_185 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_185 : Lower dom_185 roots_185 goal_185 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55000000550000, 0, 16)] (by decide +kernel) (by decide +kernel) low_184

def dom_191 : Nat := 0x550055
def goal_191 : Nat := 0x110054
def roots_191 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_191 : Lower dom_191 roots_191 goal_191 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050, 0, 4)] (by decide +kernel) (by decide +kernel) low_113

def dom_194 : Nat := 0x55005500550055
def goal_194 : Nat := 0x11001500110054
def roots_194 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_194
def pairsG : List (Nat × Nat) := [(0, 32), (0, 2), (0, 16), (0, 4), (38, 34), (54, 52), (18, 2), (50, 34), (38, 36), (18, 16), (50, 48), (38, 6), (22, 20), (22, 6), (0, 36), (0, 6), (0, 20), (0, 34), (0, 48), (38, 52), (22, 52), (18, 20), (18, 6), (50, 52), (18, 48), (18, 34), (54, 34), (50, 32), (22, 16), (54, 48), (22, 4), (50, 2), (38, 4), (54, 36), (50, 16), (38, 32), (22, 2), (54, 6), (38, 2), (54, 20), (0, 52), (18, 52), (50, 36), (18, 32), (22, 48), (38, 48), (22, 34), (50, 6), (50, 20), (22, 36), (18, 4), (38, 20), (54, 16), (54, 4), (54, 32), (54, 2), (18, 36), (38, 16), (22, 32), (50, 4)]
def r1sG : List Nat := [0x0, 0x0, 0x0, 0x0, 0x26, 0x36, 0x12, 0x32, 0x26, 0x12, 0x32, 0x26, 0x16, 0x16, 0x0, 0x0, 0x0, 0x0, 0x0, 0x26, 0x16, 0x12, 0x12, 0x32, 0x12, 0x12, 0x36, 0x32, 0x16, 0x36, 0x16, 0x32, 0x26, 0x36, 0x32, 0x26, 0x16, 0x36, 0x26, 0x36, 0x0, 0x12, 0x32, 0x12, 0x16, 0x26, 0x16, 0x32, 0x32, 0x16, 0x12, 0x26, 0x36, 0x36, 0x36, 0x36, 0x12, 0x26, 0x16, 0x32]
def r2sG : List Nat := [0x20, 0x2, 0x10, 0x4, 0x22, 0x34, 0x2, 0x22, 0x24, 0x10, 0x30, 0x6, 0x14, 0x6, 0x24, 0x6, 0x14, 0x22, 0x30, 0x34, 0x34, 0x14, 0x6, 0x34, 0x30, 0x22, 0x22, 0x20, 0x10, 0x30, 0x4, 0x2, 0x4, 0x24, 0x10, 0x20, 0x2, 0x6, 0x2, 0x14, 0x34, 0x34, 0x24, 0x20, 0x30, 0x30, 0x22, 0x6, 0x14, 0x24, 0x4, 0x14, 0x10, 0x4, 0x20, 0x2, 0x24, 0x10, 0x20, 0x4]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x121212020202, 0x161616020202, 0x262626020202]
def goalM : Nat := goal_194 &&& dom_194
def NN : Nat → Nat
  | 2 => 2
  | 3 => 21
  | 4 => 93
  | 5 => 146
  | 6 => 39
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe749b2633895fa67
  | 3, 0 => 0xfa1a8a99e793858ce41718bdcfa5cae4b5da7cae9f5e14cd96473d88959681d98f7396c2700d16526b3585686496d2c65676ecb04f24130f4b66d29d3e274ebe3ac05c30356360c11f5648fc0666fd810516a81b
  | 4, 0 => 0x7bf94f7c78aa806d78a8f51878774bef76838de974ec34ac74cc6ff3746ef91a74246501721fed5e72076f456e745e056e5841af67c9a7ef6029ee3c5fa645535bd7b9c15b36b2db599472ea596a9d78543a418752631a994fba29cf4ec447d14a6feb1047a214104720480e4477365f3ae8258338ebced737c4ea4e33c607fc2ef0b3fe2d615fdc2d21a2832bf01ebd2bd60b26296966a428a733dc285e9d01261198bf2283662a20d3a55a208b6f2f1d0bf9ab1d0ac2721ba4ae741b4c876e1a3f1d9f167d5feb11accdcc10d3cbce0fc682310f13126e0dd687a30c7a656f0c5585ac0ae3859c09ea6ad707712ab504e1a2ef04b6dcdd036ace0900b99ef5
  | 4, 1 => 0xebcd276fe615d941d64d4363cf86fea3ce4fe0dbcaaf6db9c9f6c871c5bb411ebf02a636bb2e1d6bb1763640b033a370af0c69ccaae0baeeaac4b00fa845d3e6a69ed866a59746209efe498f9ca402069a3a44819781989997192f498fc44389897c22d98644027d820c6045803cfc027d3c66c1
  | 5, 0 => 0x35e32b4f3526a37f342b62a23375d3b8311dd3fa30794873306646512fbc27ee2f2e85312f17a9802f13d8292e8d99252dc9c92c2bd60b262b6f6c452ac1a3ae293da13d2847689e2810eed5277c99752766d0722470c3d5243c7a4f226c4c3222679a8420d7d2522045ac521ed44cec1e9663901e856a1a1a3cfac21957423f181b667314e7eb9311a69dda10fa4ca610c00ac80f4a22160ea428b10e86521d0de057820dd85baa0d92ee1f0c9294170bf184be0be0900a0b891b6e0af9fcf80a7aafd808641918084b254b0719c4c20601b56805d4c3ef05bda28e056c9c0c04c27da9048608fa046853a503dbea97017bfb45015d5e6d01023543001fd911
  | 5, 1 => 0xadaeba35a8d7294ba3d5e3929ff398359e2911189e0a598f9aa99b949938c2178f9019fe8d8c1d278908768087880cc085264a0284926c8381c1f32d81086ff28063f184800557807f51f8ec7f1ec46e7d22532a7b82b9167a29ed5c79f54b0878620013722a1c38719923586e48a6186df07f126a7b10f76739d00b64a8fe1e631b0ef962e79b90626a79d5624694aa607a7f4760206e675e94271c57859a93569f07815528329b528e38754ea750314e3029dd4e12af994881184c4854e27e47e1b142458fc19242f6d06b41d8adcb412e8f683ed4cc1d3eaef9033e3882cb3ca0481f3c340b283a3c159639732b7637e6b0b537bc2e7c375edd8236da3a4f
  | 5, 2 => 0xfa23714ff400d1c7ddc79025db39876bd4f7595ad09e40f0cf3fef46cd4a1b8ccccf011ac9ae4817bc192170bbc758fbb886180fb73fbb03b717d114b5b3e24bb4887bebaed3910d
  | 6, 0 => 0xecae0dafc2e56b5ca6cf10f6a3d5e39296d42558908c04a884926c83836a5702813190c9804afdb77dbd7afa7790ae4971488d9962e79b9061ee19ba610786a85d3dccc2541ff2e94e3029dd4de0b8d243a42481359d7af434dc7bda347141ab2eecb2ce2e9d41c32c7132f62a2b7122277c997523b77d2423680c19165a03e5152dca9c0ee9ea8c0d2dbbe70bf184be0b24ce3b0a7aafd803e5f12b
  | 7, 0 => 0x86e9c2f8359d7af4165a03e5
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
  | 2, 0 => 0x78589e1d2
  | 3, 0 => 0x94e4b1b23c58e5ba2c6b529d39ce0b1b82c04d1161065848037258a1b83a54d6a52c725c163627ce9bb3a48e5b92c719c963
  | 3, 1 => 0xe0b1536478e9b13e58e396146ecb113
  | 4, 0 => 0x94cd11c49901d16494b549d476b5116480e989645a90e92480e8b0046688e80484b5516480e9a96494f9d16480c4b114951dd1648cb4f9649511d1d494d161d4
  | 4, 1 => 0x5aa1116494e8f16486b511d480b4b0f45a58887494e8e1648901c9d47688e9649488c1645a88e9a480c1516494e1116494ccb1149500b0947474b00494e90164
  | 4, 2 => 0x94e9516494f9d1d45a78b15494e8b00482b5116486e969645a5848745a7cb14488b539d400ed116394e9616494b5096400e8b0038088b0b49b29d1648488b0c4
  | 4, 3 => 0x80e999348eb5316480f569648e78b0c42c44607476a9116480b5496480c9116480e9816480c151d45a88b0445a8cb07494cce9149901d1d494e8b13484e96964
  | 4, 4 => 0x5a78e9545ab0c0745eb4b0749d29d1645a90b11494b4f9649cdd696492b4f1648ee1696494e9c16494e8b96494e8b0748ce111644888b0c45aa111d480b4e8f4
  | 4, 5 => 0x5c88b0048ce161d48088b0a49cb4f164011dc1635a78b0148eb531d480c911d494e8b1246688b00494e8e93496c111648ee0e964
  | 5, 0 => 0x89016a23aab511d0e0940222c303a4074b4b07599296a23ab116a23a5159ad44743aca8cb5116595116a22cb1a0222c3156a22c1c1ac48088b0c5012a03a2c91969d221d602f5a74b28094cd11d4
  | 5, 1 => 0x5a9111d2cae969d2c1d652d445892c07cb511658088b1218a0253a3a59202d447482c75a78e9658f116a23ab0169d2e3563223a6462ad3a5888758f016a22cb296a2325965407488b2c04464b0c5
  | 5, 2 => 0x80b539d2cb1202d3e7563405a588aad5888e875890169622b01d2d2c45674074b4b2c05aa8e91580fdd2d2cb2602d3a5d40405eb4b22d445cb07580b511d36b01a2d4459603a5a60b2ca7488e965
  | 5, 3 => 0x5a88b110eb01d334475403a5a583a4580b511658cb4e9922b016a23859634074b4b2c480e969658f016aa2cb016a22c09603a5a749a800129d163011d69e2c801696221d202d445872c074b551d5
  | 5, 4 => 0x9ab511d32b196ac3c75602d5878b2c65a88b07588b51160eb3602d445956a23a343aba5a88b07580e969624ab55223a1d56a22c1c2ac674b4e995930169d22b016a22c55402d4888b24074b4c965
  | 5, 5 => 0x8f016972cb016aa445960315a88b2c07cb511d580b511600b19aad447556a23a1c32ca8eb511658f0111618b120223a31602d4e88b2c880b5116580b56222cab5116241d40405a9cb24074b4b095
  | 5, 6 => 0x80b511d04b296a23c59602d4c88b2c04478b0c500b4e910e901b33445963c05a588ac06288e96593016a22cab111d181d632d4464b2ad4474b00594b51202cb1a22d4459602d44589aad54911165
  | 5, 7 => 0x9d016a22cb016a22c0540405a588a4880b511d580e16a22cae96ac3a1d60335a588a8080c5116494cd11d2ca016a22c01202d4474aac07ce969657eb511d0eb0169d2c4565406688b2c480e969d5
  | 5, 8 => 0x80e969626b01116181d40407088b2405a9911d58074b1118b016a2365960366688eac980b511d580d969622b1a22d4475602d44749ac05aad11655a88b0704b01c223a59622d4458a28094cd1164
  | 5, 9 => 0x202d44740aae5ab111d5
  | 6, 0 => 0x1016a23c59602d5888e96680d96a23a59804066b5116580b56223a65802d5888e8758d016ac4475a3406cb511d601016a23a59602d4478e96600016a23a1d20335a88e966011e02d4459404680b511d5011202d447540405a88b145
  | 6, 1 => 0x8d016a23a45800094b5116400020222c31004066b511d580b511d2e59a02d4474b07601016aa4459404a5a88e965010111d2c31404780b511d5012a02d445940405ab111650101b2d4459602d5488e966000202d445925405a88e966
  | 6, 2 => 0x23c05a88e96601196a23a65602d4474b126000202d2c4500405a88b96501016a22c1d40405a74b115
  | 7, 0 => 0x202d447500405a88b2405a88e965
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000200021000100010001008000800080008000550000005500008a0000008a0000140000015400002800000028000040000005500000000aa00aa000000015001500000000280028000000004500450000000088008800000000440044000000002800280000000000055
  | 1 => 0xa000a00020002140014000000002200220022002244004400440000880088008000811001100044004620022000000004400400044004080008000800080440044004400448800880080008110011000000002200200022002040004000400040280028002800285000500040004
  | 2 => 0xaa000a00aa000b54000001540156a8000002a800054005400540054a800a80088008944014401440146880288028802851005100510000a200a200a000a144014400440046880288008000851005100000000a000a000a800a940014001400142800280028000850005000500000
  | 3 => 0xaa00a800aa00a954014401540146a8028802a802855005100550010aa00a200aa000154014001540142a8028002a800855005000550000aa00a00000000154011001540112a8022002a800055004000550040aa002200aa002354004401540042a8008802a800055001000550010
  | 4 => 0x154015401540142a802a802a802255005500550011aa00aa00aa002154015401540002a802a802a002a55005500510051aa00aa00a000a154015401100112a802a8020002055005500110011aa00aa0022002154015400400042a802a8002000255005500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x80185048887c48f9058e048be006c000001000007c00f2082149000fc91f2082149000fc91f00001000007c00f00001000007c00f00001000007c00f5065b105377f24f5065a10537032404025010501030005065b105377f24f5065a105370324000001000007c00f1040b000367c24f00001000007c00f
  | 1 => 0x2f820eb240809302f820eb24080930ffffefffff83ff0ffffefffff83ff0efbf4fffc983db0af9a5efac8fcdbfaf9a4efac880db0ffffefffff83ff06fa70fb7418393000001000007c00f0000000000000000000000000000000000000000000000000000000000009058f048be7c6cf9058e048be006c0
  | 2 => 0xdf7dfb6fff7f6efdf7dfb6fff7f6efdf7deb6fff036e0ffffefffff83ff0ffffefffff83ff06fa71fb741ff93f6fa70fb741839306fa70fb741839306fa70fb741839302f821eb240fc93f2f820eb240809302f820eb240809307fe7afb77783b706fa70fb741839306fa70fb741839306fa70fb74183930
  | 3 => 0xffffefffff83ff0fffffffffffffffffffefffff83ff0ffffefffff83ff0ffffefffff83ff0ffffefffff83ff0ffffefffff83ff0ffffefffff83ff0af9a4efac880db0ffffefffff83ff0ffffefffff83ff0ffffefffff83ff0df7dfb6fff7f6efdf7deb6fff036e0df7deb6fff036e0df7deb6fff036e0
  | 4 => 0xffffefffff83ff0ffffefffff83ff0fffffffffffffffffffefffff83ff0ffffefffff83ff0ffffefffff83ff0efbf5fffc9ffdbfefbf4fffc983db0ffffefffff83ff0efbf4fffc983db0af9a5efac8fcdbfaf9a4efac880db0af9a4efac880db0bfdaeefafe80ff0af9a4efac880db0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x650780c3f0606950804050860200d2650380c39040605de6cc7bce42e9db4c0c8788e42a8d3ce4c879ce42a8db4c048588e0200d38a4c071c642a8daabd80f5d061ba4e8ad80f1c061b84a82d80a14061b80829080749040aa4608080708040a842a3d00855021120c2900054900002468a48071c040a84a
  | 1 => 0x92f078340b95128102070200984120080c0708642a8d2000400006020090000c0200642a890a3d40855623129c00040000602009000080200040a80000080200040a800f7f3f8f79bd572dd6f3f8b69bd55295423f0a299c4521b3f378771bd572c92f078340b951286d0785cbf0606d74c07858af0604d3
  | 2 => 0x6d97bdcbfbf16f7abdb3f5f1fdbe6e219338431bd16249afc7f3c6fbf9fa182c77286dae9f2f7fbfaf79fdff2df7fbfaf79fdff2d75b3f8e39bd5725d6fbfab69fdfd29f7f3f8f79bd572dd6f3f8b69bd55295423f0a299c45219af87f3c0f9f96a92f87a340f9f92892f078340b9512810b078200b95120
  | 3 => 0xbbff7f7f7fffffef7fbfaf79fdff2df7fbfaf79fdff2df7f3f8f79bd572d75b3f8e39bd5725b3fb7a771fdff2cb3f378771bd572c31b378631bd57241023702219c4520299f3f4b7ffbef6219738437bf16b4219b3a431fdbe24f7f3f8f79bd572df7f3f8f79bd572d75b3f8e39bd5725b3f378771bd572c
  | 4 => 0xf7fffaf7fffffbd7dbfffebffffff7f7f7f8f7fbf57bdf7f7f8f7fbf57bd75b7f8e3fbf57b5deffffbeffffdfbf7fffaf7fffffbdd6fffab6ffffdb95c2ff7aafdeedf3542ff2a2fdeedb1f7f7f8f7fbf57bdf7f7f8f7fbf57bdd6f7f8b6fbf55b95c27f5aaf9e45f35427f0a2f9e45b1
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x9101000000910000000081020000006103000000610100000061000000005103000000510100000021030000002102000000210100000021000000000003000000000200000000010000000000
  | 1 => 0x1404201000008d102000004d102000004c1020000049103000004910200000491010000049100000000e102000000d102000000c102000000a103000000a102000000a101000000a1000000009102
  | 2 => 0x2444c202002440620200234082020023402202001344c202001248d2020004849202000380620200028062020002806201000280220200028022010002408201000188d20200018022020001802201
  | 3 => 0x951304d3021623449302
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 79 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 15 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 79 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 79 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 79 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 79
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
  | 3 => 11
  | 4 => 95
  | 5 => 182
  | 6 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xce4fe0dba526e69298ee5c148c346d878c0ca43467e539c84c579b3347a214102e8d99251f9c28df0f7c1c2e
  | 4, 0 => 0x7d22532a7a0de20e74667ce37191f4566e5b56aa6df5491c6af32f156786652166a2384c5d4297535b5f46425b433f475750edd7560324e154f20f2752c84349516f361050f95f384ee2eceb49a68b7c4881184c44cd1e23432fc1f840b6416b3fcfae593a64cd3d3a177c2a39abed6a37c07e75375edd8236191ff0359d7af4342b62a2303865f32dc9c92c2cb6a35226ff283b2643a15e22c4887b219db5752138e9ab2045ac521c51d8be1bfbb5bd1bb4f0be19d373de19064a3f1424a42713bef229126784fe104eee3a0fe0df180f4a22160ee9ea8c0e11e3f60c7d7a6a084b254b06e53dff0419dd4103a5c72300af9af40041b56d0022ee0c001fd911
  | 4, 1 => 0xf04a9193eb868c85e6cfc1abe6168594deec1defd7aed4d7d7a7ffc8d4f7595ad358a849cd23a792c8975702c7cfd5edc51e26aec249db6cbf419120ba89316caed3910dac8f874ba3d5e392a13e42fb9938c21795c37e638c763e8388ab258686e9c2f886541a5b813190c9804afdb77fd9e1297f1611307e1947b6
  | 5, 0 => 0x34ae0507347141ab344af0a332c3007532b83f3d30c2160530ae52382fcb55c22f10a6452c7132f62afc7a622a52cc7b2a4bf76c2a2d293427e44213238e63f3234fad291ff693541de444a61d3c12401c4340031af5afa719e6d93018f39a1e175ed00917206e2516c98e83165a03e5160a31fb14fe69e314edd31014b95c7513f48ee113a4a38b1367d38c12c395a91198c2390ee9ea8c0db4da7f0d96aff70d6569740cf2d6500c2576970bd921420bd5a0d00b24ce3b0b0e14bd0a4d3fa20a1aa87f09016617088c03070784a33b05d76d8605c0b789050c8df603e5f12b01cc710c018e450e01512e2f00e5ddfa00b82b4c00a3eb980022ee0c00221863
  | 5, 1 => 0x86e9c2f886db5a4e85bd89af859738a7850b3be6840f487981b28e55813190c9804afdb77f1611307dc08ff57dbd7afa7cbbb4497aa88985780548cb771eb5b971acaafe7191f456702094f06f2450fc6e10bae769a5e33c6781384e6719265563ec67b462f2e5de620c52cc61ee19ba610786a86096aacd5db1e9825d3dccc25b9987a655d250fe55b49ba9555c9206541ff2e952c4784752b90a44526933ef520473505010b54a4fd746654f34f6014e11ff554de0b8d24d0331a34b89641b4b85bb2d497cb57546600af0445de66d40b6416b3fcfae593d4540973cec07d23ba163783977261137cee3eb370a32d2365cac9235d857ad359d7af43529b87a
  | 5, 2 => 0xfefb0239f7bf50e3f23e850fe524070ae48c0fa9e1d84cacdf620a34dc492385d8e0e130d87bd9d4d3cb2011d27dd8cdd19745bbcf3ecf81cf0cd7f9ccd21615cbdf138ccb763560c954a5cac95190cfc86afdbdc2e56b5cc24a2302baf22b40b8ce607bb8656e59b7b51e13aed5d05fac9b9c7da8d1e297a7eb4f85a7af8eafa410c04ba2a9aa49a0da9d269f5ef79d9f2d00d69f2095b99e8d51ed9974cea7988e3b95988b3519979de87c96d425589510cb4a908c04a8902114218e384fd68dec90238d7e81018cedab7c8b1113388ac36e1588ab2586
  | 6, 0 => 0xe1d84cacd27dd8cdd19745bbcf0cd7f99f2d00d69ac8fd798ac36e1586e9c2f885bd89af7dc08ff55e7d18e65347e33c4e11ff55497cb575397726113870716c2ece88462a393e661ff693541a33af02175ed0091198c2390784a33b00b31c45
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x47c3c0e15b1c5c5b
  | 4, 0 => 0xa0b1ee80580514510510e0eab470261c51229c08042470c690311116f7c31e01d1105a473a0605157124904907907145
  | 4, 1 => 0x183a08c71231141049874811450611c76050c23ac96aae0
  | 5, 0 => 0x1041051400470050048c11c53000042401640071c62034840cb15255700b2c300505600700b01a0641071470451cf143
  | 5, 1 => 0x847001413c514014500014514b4643841c511828514715d0cf0e014414500c1401452c71450002cb2c514504e480185
  | 5, 2 => 0x64514511714e14511e4c43451401451430401058071596600041514071451441441473c5005045043
  | 6, 0 => 0xc104104104200514f145141145005003040
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_184 roots_184 6 s ws hint
  | 2 => checkCutEntry dom_185 roots_185 7 s ws hint
  | 3 => checkCutEntry dom_191 roots_191 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_194 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_184 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_185 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_191 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_194 == dom_194) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_194 goalM u ys) : RunD dom_194 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_194 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 21 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 21 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 93 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 93 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 146 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 146 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 39 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 39 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_194.map (· &&& dom_194)).sublists.all
  (rootCheck dom_194 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_194 roots_194 goal_194 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_194

theorem low_194 : Lower dom_194 roots_194 goal_194 8 := S_194.noCircuit

def dom_195 : Nat := 0x5555555555555555
def goal_195 : Nat := 0x11041500115454
def roots_195 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_195 : Lower dom_195 roots_195 goal_195 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 16, 24)] (by decide +kernel) (by decide +kernel) low_194

def dom_203 : Nat := 0x550000005500
def goal_203 : Nat := 0x40000005400
def roots_203 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_203
def pairsG : List (Nat × Nat) := [(8, 12), (40, 42), (8, 10), (46, 14), (46, 42), (44, 12), (8, 42), (8, 14), (44, 42), (44, 14), (40, 12), (40, 10), (46, 12), (46, 10), (40, 14), (44, 10)]
def r1sG : List Nat := [0x8, 0x28, 0x8, 0x2e, 0x2e, 0x2c, 0x8, 0x8, 0x2c, 0x2c, 0x28, 0x28, 0x2e, 0x2e, 0x28, 0x2c]
def r2sG : List Nat := [0xc, 0x2a, 0xa, 0xe, 0x2a, 0xc, 0x2a, 0xe, 0x2a, 0xe, 0xc, 0xa, 0xc, 0xa, 0xe, 0xa]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2e2e2e0a0a0a, 0x2c2c2c0c0c0c, 0x2e2e2e0c0c0c]
def goalM : Nat := goal_203 &&& dom_203
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x56160f35314ae6a4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000140000001400220000002200110000001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3ab3383018cfe7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x15256a9ebde1421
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_203 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_203 goalM u ys) : RunD dom_203 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_203 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_203.map (· &&& dom_203)).sublists.all
  (rootCheck dom_203 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_203 roots_203 goal_203 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_203

theorem low_203 : Lower dom_203 roots_203 goal_203 4 := S_203.noCircuit

def dom_204 : Nat := 0x5500550055005500
def goal_204 : Nat := 0x40000005400
def roots_204 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_204 : Lower dom_204 roots_204 goal_204 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500000055000000, 10, 26)] (by decide +kernel) (by decide +kernel) low_203

def dom_211 : Nat := 0x555500005555
def goal_211 : Nat := 0x41500005454
def roots_211 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_211 : Lower dom_211 roots_211 goal_211 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500, 32, 40)] (by decide +kernel) (by decide +kernel) low_184

def dom_216 : Nat := 0x555500000000
def goal_216 : Nat := 0x41500000000
def roots_216 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_216
def pairsG : List (Nat × Nat) := [(40, 42), (38, 34), (44, 36), (38, 36), (46, 42), (40, 32), (44, 42), (40, 34), (38, 42), (40, 36), (46, 34), (44, 32), (46, 36), (38, 32), (44, 34), (46, 32)]
def r1sG : List Nat := [0x28, 0x26, 0x2c, 0x26, 0x2e, 0x28, 0x2c, 0x28, 0x26, 0x28, 0x2e, 0x2c, 0x2e, 0x26, 0x2c, 0x2e]
def r2sG : List Nat := [0x2a, 0x22, 0x24, 0x24, 0x2a, 0x20, 0x2a, 0x22, 0x2a, 0x24, 0x22, 0x20, 0x24, 0x20, 0x22, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x262626202020, 0x282828202020, 0x2c2c2c202020]
def goalM : Nat := goal_216 &&& dom_216
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfd174c95efc16826e54abf3dc519ec218b6f60926b5323e2668209915c0b60a84d4a97d8023001fd
  | 4, 0 => 0xefc1682666820991
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8543863363038733831363238653650396538513
  | 4, 0 => 0x86338653
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2aa200000000550000000000a2a2000000014140000000022220000000040400000000022220000000044000000000028280000000005500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffdef5fffffd5eb51ab51a4ae54ae502a1210a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x45d30151ba2c120c45d30000ba2c0000edf3feae
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_216 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_216 goalM u ys) : RunD dom_216 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_216 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_216.map (· &&& dom_216)).sublists.all
  (rootCheck dom_216 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_216 roots_216 goal_216 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_216

theorem low_216 : Lower dom_216 roots_216 goal_216 5 := S_216.noCircuit

def dom_217 : Nat := 0x555500005555
def goal_217 : Nat := 0x41500005454
def roots_217 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_217
def pairsG : List (Nat × Nat) := [(0, 32), (8, 12), (0, 2), (40, 42), (8, 10), (0, 4), (38, 34), (44, 36), (46, 14), (38, 36), (46, 42), (38, 6), (40, 32), (44, 12), (0, 36), (0, 10), (0, 6), (0, 34), (8, 42), (0, 12), (8, 14), (44, 42), (8, 4), (40, 34), (44, 14), (40, 12), (38, 14), (8, 2), (38, 42), (8, 32), (40, 36), (40, 10), (46, 34), (46, 12), (44, 32), (38, 4), (46, 36), (46, 10), (44, 4), (38, 32), (46, 6), (38, 2), (0, 14), (0, 42), (8, 34), (8, 6), (40, 14), (8, 36), (44, 6), (38, 12), (40, 4), (44, 10), (38, 10), (40, 2), (44, 34), (46, 4), (46, 32), (46, 2), (40, 6), (44, 2)]
def r1sG : List Nat := [0x0, 0x8, 0x0, 0x28, 0x8, 0x0, 0x26, 0x2c, 0x2e, 0x26, 0x2e, 0x26, 0x28, 0x2c, 0x0, 0x0, 0x0, 0x0, 0x8, 0x0, 0x8, 0x2c, 0x8, 0x28, 0x2c, 0x28, 0x26, 0x8, 0x26, 0x8, 0x28, 0x28, 0x2e, 0x2e, 0x2c, 0x26, 0x2e, 0x2e, 0x2c, 0x26, 0x2e, 0x26, 0x0, 0x0, 0x8, 0x8, 0x28, 0x8, 0x2c, 0x26, 0x28, 0x2c, 0x26, 0x28, 0x2c, 0x2e, 0x2e, 0x2e, 0x28, 0x2c]
def r2sG : List Nat := [0x20, 0xc, 0x2, 0x2a, 0xa, 0x4, 0x22, 0x24, 0xe, 0x24, 0x2a, 0x6, 0x20, 0xc, 0x24, 0xa, 0x6, 0x22, 0x2a, 0xc, 0xe, 0x2a, 0x4, 0x22, 0xe, 0xc, 0xe, 0x2, 0x2a, 0x20, 0x24, 0xa, 0x22, 0xc, 0x20, 0x4, 0x24, 0xa, 0x4, 0x20, 0x6, 0x2, 0xe, 0x2a, 0x22, 0x6, 0xe, 0x24, 0x6, 0xc, 0x4, 0xa, 0xa, 0x2, 0x22, 0x4, 0x20, 0x2, 0x6, 0x2]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x262626020202, 0x2e2e2e020202, 0x262626040404]
def goalM : Nat := goal_217 &&& dom_217
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 149
  | 5 => 269
  | 6 => 56
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x196f825
  | 3, 0 => 0xf807f8189e45149185e5fa0a704a488e27d395840bb1ebc706d107f501ae67ea
  | 4, 0 => 0x7fa415e87a74a2c179bdff4e7974952079269a1078005d1674f3e1db70025a1c6d7aa95b6c948cb96c2137ae66caaf1265caa1716456696763c8141461fb66196149ee2c60bcde236059f0045fa7323d5bff21985bd80c235a6e2ba25543d0e4550ccfc4539f415850577624501e20654fe877e74f0135c44e5792e44d8ff3d94d12ea744ce876d24caffc554abe1d2948acede746c437f345d1c269425ceefe4237e5384199dd35410012703f3758f73c16caa13b849c7339e6002a36a221dd2e8df1892af63128299f564c222c1be21c52a9351542a9a51287c891105881820f02f4c20ee57fd60e8228330dd681c4090fc69a038c2b71034893310198b5f6
  | 4, 1 => 0xdbba4c6fda777fd3da2fa1d0d9fe4205d9eebc0dd9e32318d9d002ccd9caf44dd9938f1fd8563a85d82f2510d08b6c3ecf454092ca649747c81058c0c762d834c6cd8c24c6544e56c300ebedc2c63b5ec1daaef3be6c548abcdd2479b7a300e1b754fb38b686e246b65a70aeb4a14860b4594469b0563b33af2f3ea7ae9d1079ad2f2b05aac260dbaa7d01cba94d3c04a93da7baa9094d86a8e23811a8556878a74d4a15a5a33d76a45cc3e89f3a23dd9e8399cb9e5c84569e0ea52e9d81727a9c1fa8209593b40b955f59d79538446294ab74c9942c6dec91f949c78fefb7ce8f76b7e88e64deb88d2f09e68c3006b3861d9d0983ac4dcb803e80687fcb2b5d
  | 4, 2 => 0xffbdbc17fbd03c24fb590113f725c093f544114bf318c9fef2bc89eef2a51a29ed8d16c7eb18d11ce85deba8e836d633e8264875e5c4d299e50a3e44e4746fc8e0931d61df9892d7df6ed64fdefb267ade68bdfd
  | 5, 0 => 0x3c934cd93c8d784939e6002a3728be8c35fbd11535e7bad834f322f933c1e6a7325e7eab30e663022e9aeafa2da060702b9fdc632a7f449e2a6d6f3e298a2fbc2972e4b4293c7802275ecb792729c1e725f7efa325df24c2235b33912251dd66223dc72921c2f18d20db4068208024f11d9575d11d2fd1db1c52a9351bb2a8851b53a6021a65be1b1945b75717f5e8b4167c81f9135909be124dfbf412353113112cf4ca112826ac10a5f6ce0ffca7fd0d465fda0d314cb90bc4109f0bac9398093e063408e557e208a8b5860748fa3c05aace7a0560fa02048eafdf0474f9a803a486d60261ba3a0189bd89017d52be01137ccf008fdfb10061342300477dec
  | 5, 1 => 0x81d6c5bb7da4f1107c53c810790b341978b285c777a7cc1d77a723e5777a780076254a97757a2e407573a83b756f168874c1835e737eb6c27379a82970897978705d0d966baa5bde6a5a76ce6732141a669df659662cfb1266248dda6603c5bd64dd88c36377059f631e574d6124a82360867f72602dd1205fd4c3135ac8df1c59ab2e0458dd469f5898a3925800682f57738b795720b1b752812030527a9a2b51bd6f9551234c195113f9a950905a8c4fcd11f04fac76904f74639e4d8ff3d94cdc8bc34c9afdfc4b18aec14ad2b23b4a4463a3476bda5647132c0446013a55453352f04376be084244dea93f771cee3ebdb3d33e29384d3ce66bb13c972be7
  | 5, 2 => 0xc004f4a4bff24828bfb5e6fbbe97019cbd7dee72bd6897ebbc90455fbbca2f5db9dcabf9b7c142c9b47cd070b4531eb9b4441dd9b3a3e120b34f7c1db2ce6598b0af36f1affedfb7af86fed2ae30bb44ae2ed411ac0bf34caaed0deda8e651b0a828bacfa7ef9591a69b828da5792bfca4cfd3cba3a92056a3640df39fa5886e9f2471e99e0ea52e9d09035d9d0543429cbcd8eb9c54ec089a84e06299b01c5998db87a198004df7978275fd972ed88b96595d5a95bf63be95717ad99445a1e2939898f78f8db1158f6b1d3b8e1baaec8cb527c88c5c79768bcd6aec89cf3e46891d9bea8912e53c87b03ed1852facbf84565a488407014582af69ab82002bbb
  | 5, 3 => 0xf5941285f45753a8f2e39f63f2bc89eef1c9e76ef1b70653f1942d14f16d179ff10c0b26ef7d8f53ef464cd8edd8af04eb34377feb18d11ce97fda4be7d523c5e7b720d2e6972ac8e6568ef1e54b0a4de4083db1e2ad6c46e243bacae21f31a5e0ab78c6e0931d61df68ac2adf39abb4df12963fde7a0f1ede69a8f7de1ff3bfddc323f0dd77e686dc7825fddbd39ba4db36d77fda2ebb55d9182742d76edd6dd7095bc3d4ec9c55d42b3016d1a1169ed127e221d05e4a02cf12357acf037897cd869fa8cbbeb87bcbb11798cb6b3678cad01b6fc7fd1268c74dd4cfc72e67a9c6472586c6082aafc35d80e1c35b9f67c330f281c300ebedc219a9cac1daaef3
  | 5, 4 => 0xfe5fa427fd7e32fdfd29cdfafcfc031ffbe0206ffb611481fac8b2d7f99c6c2bf884cf64f81a1cf0f8029fe9f7111b1ff6ea05aa
  | 6, 0 => 0xeac4a684e6972ac8dd72ead4dc237885d96802f2d9456f18d7f5fcc9d68f79a5d636cb53d2ed3719cfde9354cde15322cbb11798c5af99b6c2e585f6c28cd7a4c1821dfaba375f73b42c5b73affedfb79c54ec08939898f78f6b1d3b8a9ef98086717dc47bc1298c79a7a9fc7791fd55757a2e40736481996b9d436a6a5a76ce676fc7ae662cfb1261d03a915b4e2d735720b1b756ae9bec52830763528120304f1b4a684e4f4b854aedceac4a21cfc94376be083ed72c8139209eb534f322f931af75a22a7ff396265277da21492f4a1e0581f3102177630cc8905f0bf3fba7
  | 7, 0 => 0xdd72ead4d9456f18c59b7b69
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x1089053
  | 3, 0 => 0x141ead3b708a054016e8bd3016e9bd30145e3830141ea33018283e301421123
  | 4, 0 => 0xb6f5dad4ab099804b715194486f1c234888ca004a0e119f4b711c2b4b7111954b7511944b745f38486f1c2d4b6e11844bf41c234b7561344b9111944a0e169f4
  | 4, 1 => 0x88e16904b711523478e168c4b7321384b6e118a49ee16804b709c06470d11884b6f5da34b731c2d4b755c0d4b754a0e4ace11804708ce804b711ead4b73e1334
  | 4, 2 => 0xb719694488e1190478e118c4b73a1384b7099834b74213349ee11804b731c234b6e11824b7116ab4b6e1186488f5e2d49f09c004868ca004b7521384b711ea34
  | 4, 3 => 0xa0e11804708ce004b7560384c111e234b73e1144aa8ca004b7191944b73d6944ab08a004b70dead470b4180470b4e004c111e2d4aab4a00488f5e234b6e118b4
  | 4, 4 => 0xb73e1344b755ead4b6b4a034b7416944b71168f4b6e17a3488f16944b7111934b745c1f4708c400446506004b6d518c4b76a1334b73d1944b70dea34708c1804
  | 4, 5 => 0xb711c254b6f568c4466ca004b7561114b755ea34b68ca034b7411944b71118f4aaf9c00488f11944c16eabe4b7561124b708a034b7421144b7561334b755c1e4
  | 4, 6 => 0x88f56804b7116a64b73e1384b6e11874aae11804b6f518c4b74a1384b68ca084ab09c0048a8ca004a2e11804b75598d48ae1a234b7561174b759c234b6e119d4
  | 4, 7 => 0xb6f519b488f51804b755c224b7113234c1421384b6e169c488a91804b735c234b73dc0d4b6f9c034b741f384b755f144b73613848909a1f4b6f569b4b749c234
  | 4, 8 => 0x78e9c234b741c234b6e11854b6e119c4b7551944b709c034b7421384b6f569a4a8e11804b7110144c141c234b7561144b745194478e9c2d4b6e16854b7561324
  | 4, 9 => 0xb6e11894b6f519a4b7516944b754a0d4c1561344
  | 5, 0 => 0xb70df3846b6e1b8528d40445a50025b8f111945b6e16a310b6dc233e6962b85a8c02db5a8ca0c5b6e1a2336b11c3446016dc484e14280b6e11884bf6e22328b6e1b8588d4045708c0200b68ca0c4
  | 5, 1 => 0x16e23546802dd57ce12dc384e11adb88d16945b71623846b6623846016dc470b4c2db9311c2d5b76aac270b6e23846496dc47ae11adb88e19a35b71119f28b6dc2d32316dc44e8ca2dbaae11995
  | 5, 2 => 0x16e8b846911c2d32016dd584e14adb97121385b711c2330b6e4c4708d6dc45aa46adb88fdc2d5b7120385ab6d6a336516db8466462c45a8ca005016d19b2896eab8460140444650025bb555c235
  | 5, 3 => 0xb711f383eb6e1385231405b88f56a5b88f1c2d5b711fb846b6e240708d405baae11a5b7ce168c5b6e118c00b8add5708d6dd584e16adba2e16a35b711a2328b6dc2d3665405bab09c261b7111945
  | 5, 4 => 0xc16e23e5ab6e242707d6dc484e13adb88f1c235bd6dc2318b6df3846316db8528c62db88e169e5016ea385a96e2385a7d6dd584e11adb87096a95b6e162318b6dc2336656238466402dbb3111945
  | 5, 5 => 0xb711c233ca02dd4708d224270a402dbaae19ad5b709c2318b6e238467d6dc4708ca2db88b4c945b711ead46b6e3c4708d6dca88e11adb88e5c23588f9c2d00b6dc23360162385aa40280b711ea34
  | 5, 6 => 0xb7116ac28b6eab8668d62385a8c02e088e1a235b711c3746a0223846012dc44664a2db9f121385ab11c2300b11f3846016238528c02dbab09c335c16e23e46b82dc4528d624270b402c470b11805
  | 5, 7 => 0xb71212928b6e12d52316dd788e11adb88f96945b7116a928b6e22328016dc570b51ae0b7561385b70dc2d3eb6e238688d6dc468b4cadb88e11815b709c2336b121384601405b8ae11a5b9f11c235
  | 5, 8 => 0xb7116a328b7adc44651405b888ca25bab111945b711f2328b6e22946516fc470d11adb86e119f5b711a2332b6e2425a5162385c8c02db86e1194588e1a2d3eb6e22c46516dc470b512e0b755c235
  | 5, 9 => 0xb755c2d3ea02dd584cd21b85a8c02db8905c2d5b71212328b6e2385a656dd570b4a2c484b54805010dc2300911c34467d6dc888e11ae0b6e118c5b711c2344b6e844708d6dc47ce0cadb88c16945
  | 5, 10 => 0xb7120b846b6e23846656dc470b4b280aae16804b755c2328b6e24268b565c470b402db88e16a15b70dc3446b6e23046516fdbaae11adb8909c195b71213452b6eac2705162c4708c02db88b4a0d5
  | 5, 11 => 0xb76a23846b6e7c270a56dc484d11acb88e11805b755c345ab6eac47ce16dc4708d0adfb6e118c5016e7b85a96e23d5a7d705b708cdadb70b4f8c5c311c3446b6e22d28496dc446506adbaae119f5
  | 5, 12 => 0x16e7b846911c2d28016dc484e14adb88f519f5b711c315ab6dc233e316dc4465092db9f09c2d5b70d6a328b55c2d46016db8465062db8909c2c5b711c232ca02dcf84e1005b868ca200aae11804
  | 5, 13 => 0xb7568385ab11cb84601705b888ca28088f1c2d470b518c00b11c2d48016fdb708cda80b755694400e118c0096e2386c8d6dcb88b4a2db70b4f9b5b755c3446b11c2d3e0170dbaae11adb86e16995
  | 5, 14 => 0xb7116941cb6e242708d6db8688c62db708cf9b588e119f00b6e1b846656dc470a46adbb355c235b6e119b28a02dd58451223846500280b6e16834016e8385a96e238628d6dc470d51adb88e182d5
  | 5, 15 => 0xb70df385aa01c233601005b708c1a00b741c234b711c3046b6dc2d3e696dd5708c1adbab41c235b76223846a0223c708d2dd55a8ca2c470911805bb6e22328a02dd546512dc470b46adb97111945
  | 5, 16 => 0x5b8709c295b711c2d24b6e23846356dc47ae16adba911c235b7111941cb6e2385c8d6dc45a7ca2b85a8cd805b7116a728b6eab85a656db85a8c1adba0e16a35
  | 6, 0 => 0xbf6e2385a8d805b70b518c5017edc4708d4000b6e118c4016e2385a7d405b88e16945016eab85a8d4000b755c234016e5c4708d705b88e16a360182dc4708d4000b755c2d4016e5c470b5405b86e16a35016e2425aa54000b70dc234
  | 6, 1 => 0x16ecc4708d4000b7116944b711c345a8db0db88e16a36016e238688d4061b711c235016dc2d466d404470b518050002db8466d000088e11804016e23868b56dc470b519f6016e238467d6dc470b5194600022385a01005b88e11945
  | 6, 2 => 0x16e238528d405b8909c2d5b7121385aa5805b88e16235016e24270a56dc470b51806016e23e70b5405b88e16a95016e2384601405b88e16ac5b711c2d4665805b88e11995016e2385a65405b88b519450002dc446512dd988e16a36
  | 6, 3 => 0xb7121385a8d805b8909c235016e2385a8d6dd588e16a36017adc4708d4000b711c234016eac4708d405b88f9c235
  | 7, 0 => 0x16e2385a8d405b88e11a00b711c2d4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000a0a1010000010100808000008080550000005500aa000000a001540000011002a8000000880550000000000a2000000a200540000005400880002aaa80110000005500220000002200440000000000280000002800000005555
  | 1 => 0x22220000000044400000444088000002aaa910000001111220000002200440000000000808000008081010000000000a2a00000a2a141400015554282800022a28505000005050a0a0000020214140000000028200000282040400005555
  | 2 => 0x88aa0000888911100001555622200002222444400000000828200008283010000014142020000020204040000000002a2a00002a2a545400001414a0a00000a0a11110000555522220000222244440000440088880000808111100000101
  | 3 => 0xa8a8000000014544000145468a880002828515100000000a2000000a00144000000000282800002aaad05000005050a0a00000a00141400001010282800000808505000000000a0800000a08141000000000280800002808454500004545
  | 4 => 0xaa800000aa81550000015402aa000002020554000000000aa220000aa23544400015402a8880000000551000005510aa0a0000aa0b541000015412a8000002aaad50000005500aa0000000001515000015152a2a00002828545400004444
  | 5 => 0xaaaa00008889555400004446aaa80000282d55500000404aaaa00000001555000015552aa800002aa8555000005500aaa000000001551000015556aa200002aa2554400005500aa880000a889551000014102aa200002222554400000000
  | 6 => 0x1555400015512aaa80002a80555500005050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbc00285fc037000000000000000424fc00eadfd03f0120e88140bca65012028814000a40012028814000a400120e88140bca65012028814000a400120e88140bca650000c00000bc025000bc00285fc0370000c00000bc0250000c00000bc0250000000000000000000c00000bc025000bc00285fc037
  | 1 => 0xc6d4044c3a03088c6df044ebf4309ac6dfc44ebfff0bfc6dfc44ebfff0bfc6df044ebf4309ac6d4044c3a03088849004401202080849004401202080424fc00eadfd03f424fc00eadfd03f424fc00eadfd03f424fc00eadfd03f424fc00eadfd03f4244000c2801008424f000ead4101a000bc00285fc037
  | 2 => 0x39203bb14000f40392bfbb3c5fcf7739203bb14000f4039203bb14000f407b6ffbbfedfdf7f39203bb14000f4039203bb14000f4039203bb14000f40c6dfc44ebfff0bfc6dfc44ebfff0bf849004401202080c6dfc44ebfff0bfc6dfc44ebfff0bfc6df044ebf4309ac6d4044c3a03088c6dfc44ebfff0bf
  | 3 => 0xbdb03ff15202fc0ffffffffffffffffff43ffd7a03fc8fff43ffd7a03fc8fed4177c3a03588fed4177c3a03588bdbbfff3d7feff7bdb03ff15202fc0bdb03ff15202fc0bdb03ff15202fc0bdb03ff15202fc0bdb03ff15202fc0bdb03ff15202fc0bdb03ff15202fc0bc90177012025807b6ffbbfedfdf7f
  | 4 => 0xffff3fffff43fdaffff3fffff43fdafff43ffd7a03fc8fff43ffd7a03fc8fedfd77ebfff5bffedf177ebf4359afed4177c3a03588fedf177ebf4359afedfd77ebfff5bffedf177ebf4359afedfd77ebfff5bffedf177ebf4359afed4177c3a03588bdb03ff15202fc0bdb03ff15202fc0bdb03ff15202fc0
  | 5 => 0xfff43ffd7a03fc8fffffffffffffffffffffffffffffffff43ffd7a03fc8fff43ffd7a03fc8ffff3fffff43fdaffff3fffff43fdaffff3fffff43fdafff43ffd7a03fc8fffffffffffffffffff3fffff43fdaffff3fffff43fdafff43ffd7a03fc8fff43ffd7a03fc8fff43ffd7a03fc8fff43ffd7a03fc8
  | 6 => 0xffff3fffff43fdaffff3fffff43fdafff43ffd7a03fc8
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa781a2198a6845ca781a2198a6845c100008420001001fe5b3dd68c35ae55c5b1dd60c35ae1f61b39568835ac51c490dd60c252e11409095608252c1585a1dc60415aa1be492dd68c252e5fbfe7feef59fbb7fa5a3dc68415aa518480dc604052a1100809460005281b60128528821045ebf676a8f59a936
  | 1 => 0x100809460005281086805a424862a2ebf676a8f59a936086004a02482022002000202082002000000000000000086805a424862a2000801040004280bfc9afdf8e6d6fdfff7fefbfffbd7ff797fa5bdb79d5db781aa5b8a6945d140188530a61449140188530a61449a781a2198a6845ceff7f6b9fffad7e
  | 2 => 0xf79ffb5fdb7dfddeff7f6b9fffad7ee797f219db78d5c040180110a60448501658425111901487654a07592922401650005110900000000000000000bfe9afffaeef6ffb789ab5f8a6d6ddafe9a7bdaeee6fefbfe7feef59fbb718680de624872a310280966208728318680de624872a3100809460005281
  | 3 => 0x40981150a646c8587e5de67597ba3587e5de67597ba3100809460005281002440207182102000000000000000ebfe77acf59ebb6487e55a47596ba2002c41247186382401e51045114b80086805a424862a2000801040004280403650207192902000000000000000086c45a475863a2f797fa5bdb79d5d
  | 4 => 0x41b6d22973dad1a01a4c22973ca51a4016d0015350d0800008001024040819eccfef77cf7bb11accb6f73cf79b10088947024568909ecc7ad77ce7bab7a5ea7bfbeb55fa7a5e239fbea55eebf6f6a9f7dad3e01a4c22973ca51a000080010240408effff7bdfffeffe4c7fd5b57ff6feae79ff31ddb7cfdc
  | 5 => 0xf79ffb5fdb7dfdd1c698df72ee76ebb789ab5f8a6d6ddb789ab5f8a6d6dd140989570a656c9effff7bdfffeffe49fed7ad77defba01acc32d73ce79a000881050244688eff7f6b9fffad7ee7b7f239fbfad5e05a5c2397bea55ae7b7f239fbfad5e4437d0317bf2d4ae797f219db78d5c040180110a60448
  | 6 => 0xf7bffb7ffbfffdf15adcb7f7bef7db5c7fddf77ff7feb
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1841000061030001840400051030001440400041040001040c00041010000841000021030000840400000040000000c0000002000000040000000
  | 1 => 0x13440c004c1030012440c004910100120404000e1030003440c000c10300028410000a1030002840400091040002440c00091010002040c0008101
  | 2 => 0xe02480c38062030e00880c28062030a01880428022030a00880424062030901480c24022030623080c18022030600880414042010023440c008c103
  | 3 => 0xd002880f40092039103880e440c2039101080e40022038c00880c48092031123080c440a2030e23080c380a203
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
def idxH (s h : Nat) := bsr (htAt s) h 10 0 (NN s)
def CN : Nat → Nat
  | 4 => 132
  | 5 => 329
  | 6 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x798516377668543173dbc3b47379a8296bfa223969e99f9b676fc7ae662cfb1265f0b76964a176d662de976462be60825fcfb47a5dce2edd59aa9f0858dd469f563fabec53c5d3ff528307634e48e5f44e0232914a243b2e4a21cfc9453352f04260f14d4162dc153e4fe1c13dd9c5b93dab65863d3b9e193cff8d103cad82753a0d26cd37814f8534f322f9309dde562a6d6f3e2a0171d72972e4b4286cd6f227f5df16260f545f254a95f421492f4a1d9575d11b53a6021a65be1b15c8f105146d435d0da9e7850d78873d0c39625e0c1204190bf3fba70bb73bab09eb822208a8b58607a9b253046e94170320fcfd017d52be00c34fae0061342300477dec
  | 4, 1 => 0xf84a07f8f565d2ebf45753a8f3614c3cf2e39f63f24c8458f032d4f0ef9e9f82ef7d8f53edd5eba0edd35f0fecb74074ec9d8a3deb9c2178e9230538e0ad5ff9df39abb4df12963fdce0a9c3dc7c5829dbd39ba4db3071eed9456f18d76edd6dd7095bc3d6ca9db4d34d638fd21adeead1ce692dd0ca7c19d059e67dcded6077cd869fa8c936b614c8d2647ac6f4b2c7c59b7b69c3cf95a8c35f6814c219a9caba436cc8b9dcabf9b2f93acab2738235b13d0a3baf1c47afae6fb61bae30bb44a97dfe98a83b31fca3ac0751a2dcee979fa6765a9afe930e9a91737f96d30e1c8f6b1d3b8bfc82ab8911aad48785b76387549f5f853193f27da7e7e97bc1298c
  | 4, 2 => 0xff461527fa2c8e15f9fff3d6f8abb79b
  | 5, 0 => 0x319172af2f3dca0f2b13c0242a889133298f070328ed3838284070ef27b2434b278a610e2664a505265277da23ef1c1d21892206216bc324216495ad21492f4a20cb32602072840e1f950f771f089df51e9339d71e3a8b851e0581f31d3c6f531c26fae81b93d6601b7639dc18dd0146172210c416de9d8415e5135415e03c0d155c8d3f149bd65a132cfacf12a8842b11d763411160ddc91045286e102177630fbe8d2c0ddaf1d30da9e7850d213eb10cc8905f0c168f810c0f71440bf3fba70aa489580a72a17e09eb82220985de2c087d07390808b4d606c2d9e4059bc3a805330d970522ee820422736b03b1bcf7018eda2f0109c0ef00f1e2ab004c0d93
  | 5, 1 => 0x590104695622be20559e627c53e867d953c5d3ff5388206b52a59b3d52830763527661b051728feb51339514510fde8c50b40e824ed587774e4f4b854e48e5f44e0046d94d792aa94d472f5b4c83dd714b05389d4aedceac4a21cfc9498d2a1348d25d7a471eeb6d46b385344615bdcd45909d39453b665e43c997ca42a13650428609784278ca7141f46ecd405451f13fd397343f6bd6263ed72c813ed719eb3e3aa2893d79586a3d6a05fa3c26d6353c0282e13bea649e3bde61713b3454bd3a0e98b43a0d26cd39cf36fa39209eb53743dafd369a6ff43677dc1a3515b6d3350e895c33693855333f03263307628232b291a4323d2d8631e47f3431af75a2
  | 5, 2 => 0x908932fe8fba1a448fa0640d8f93123a8ee1e2a48d5d29838c83a2078c6a931a8c3027888bb3331f8aeb7df0884084fc8785b76386717dc483d8824e83b039c97f5b070b7d9c5b3b7cef55427c8ce3817c88d5547be3bd667bc1298c7a71b73d7a0c359379b335d478d9ae587823773d74064b2273dbc3b47364819972c78a157185b9106fd0612e6e56380c6cbd25436b9d436a68e2efd268dee1a56876444067925b88676fc7ae666241e4664f8eec6620555f651c839a64b9d23b646123e9645e023163fdd86e61d03a9161aa3a8861178faf60f1230a5fba8dea5f5f70d85f2874d95ea1fc755e936f9a5d371dc25cdf85c95c0babb85bb6570b59bfb17c
  | 5, 3 => 0xd1b98483d08a9c1fd075a6f1cde15322cdb34e22cd70490ecd3272e6cd018517ccd82582cb48830fca77fbe3c9cdf2d7c93b3226c8ce324ec5be0f43c59b7b69c56e3393c44c091ac35f6814c2e585f6c28cd7a4c1821dfac0984fa1c0268f20bfd9ce38bea4f943bc255609bba96675ba375f73ba095a73b9d76b1ab9200a53b8b2e9c9b6ce0834b62c7791b353ee44b33a03d4b0f1a1e0b0b951cdafb38d32aef6d577ae6fb61badd82a4badcf35c9acee5bf2ac7c9b71ac5b00f5a87b625aa7010d4fa62d776ba6130e28a3c532d7a34a57bca28bd653a0d2dcc1a09a2a2aa01486c9975a2d7895e67933947ec720935719a09304faba92f18ede909948f1
  | 5, 4 => 0xf6c8adcff53b6433f430aa89f39f068df318e635f178fad3f14bbfc4f06772d9effa9327efd4931eefbb3f9eeeb7c68bede4e680edc7c8aeedc0c510eda8ed08ed86592eed698920ed653605ed24a999ece5ec02ecc799e0ecb74074ec9d8a3debc7405eea32e74fe9da38fde980c837e932bf97e8442efae8362cc0e71ebf28e6cad2c4e6554135e588e348e5637832e440e24ae4348fcee41f9aa0e0ad5ff9df29b005def276beddea3965dd72ead4dd621777dcbd7f2adc114befdab92400d96802f2d9456f18d91da631d7f5fcc9d7d55aa6d78a43d0d68f79a5d688f3a0d636cb53d630454ed5d6d488d538af21d320df15d2ed3719d2ac9b42d2ab4d86
  | 5, 5 => 0xffaf160fff71340dff244b13fd36f8adfbee22a9f86c9bd2f8657d95f84a07f8f74dde75
  | 6, 0 => 0xf84a07f8f6c8adcff1522555f007c948ed24a999dd957eaedabcf561da64470fd97ab5ead20ecedec5be0f43c59b7b69c44c091ab3245133aef6d577add82a4b9b4ce1c872c78a155fba8dea53c5d3ff3743dafd3677dc1a35dcf15e336b45cb2f3dca0f1b93d66012a8842b0ea01d3a0a72a17e07df38b303b1bcf7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xae9047505dad140055e631400766811cdab88820008c18821409809cd1540002d38c7033a452050351cdb843401551e3
  | 4, 1 => 0x814a4d1638cf029ef9b04155d3a1470151a8a470148d40450011290e3c2307700514296f0078cf8e9a6b90d00557100e
  | 4, 2 => 0x1c2ca3
  | 5, 0 => 0x540500d1040011c515411300010d0001541511c500100d14515f14704514514000700514535404214b0471c5140047
  | 5, 1 => 0x1c700004411a04d54014514104000a1471411441441402c014400514738514d085547a401450006575801c81e28c0005
  | 5, 2 => 0x15534714015500514014509510754514f38da4004410115d34550514104000554716300014f7852c08451458852001c7
  | 5, 3 => 0x34400014b28d1c10041cf1034935402478c7145a406058c51401001c714d14d6873442d51cd1408c571ba6915b107529
  | 5, 4 => 0x481cd1440406c51c404514714f14540010d1000051c04040071631400151450866c01001c60051cf00000004700c6c4
  | 5, 5 => 0x151c5000100805
  | 6, 0 => 0x10450450000010040c1145101041044040145044145145
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 4 s ws hint
  | 1 => checkCutEntry dom_184 roots_184 6 s ws hint
  | 2 => checkCutEntry dom_203 roots_203 4 s ws hint
  | 3 => checkCutEntry dom_211 roots_211 7 s ws hint
  | 4 => checkCutEntry dom_216 roots_216 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_217 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_184 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_211 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_216 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_217 goalM u ys) : RunD dom_217 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_217 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
private theorem z4_144 : ∀ i, 144 ≤ i → i < 149 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 149 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split (range_split z4_72 z4_96) (range_split z4_120 z4_144)))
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
private theorem z5_264 : ∀ i, 264 ≤ i → i < 269 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 264 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 269 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120))) (range_split (range_split z5_144 (range_split z5_168 z5_192)) (range_split z5_216 (range_split z5_240 z5_264))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 56 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 56 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
def RootG (s : Nat) := ((roots_217.map (· &&& dom_217)).sublists.all
  (rootCheck dom_217 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_217 roots_217 goal_217 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_217

theorem low_217 : Lower dom_217 roots_217 goal_217 8 := S_217.noCircuit

def dom_226 : Nat := 0x55555555
def goal_226 : Nat := 0x115454
def roots_226 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_226 : Lower dom_226 roots_226 goal_226 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 0, 4)] (by decide +kernel) (by decide +kernel) low_136

def dom_230 : Nat := 0x5555555500000000
def goal_230 : Nat := 0x11041500000000
def roots_230 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_230 : Lower dom_230 roots_230 goal_230 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_140

def dom_231 : Nat := 0x5555555555555555
def goal_231 : Nat := 0x11041500115454
def roots_231 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_231
def pairsG : List (Nat × Nat) := [(0, 32), (8, 12), (0, 2), (40, 42), (0, 16), (8, 10), (0, 4), (38, 34), (28, 20), (26, 10), (54, 52), (44, 36), (18, 2), (58, 42), (24, 16), (56, 48), (46, 14), (50, 34), (38, 36), (30, 14), (18, 16), (50, 48), (28, 12), (46, 42), (38, 6), (60, 52), (22, 20), (40, 32), (44, 12), (22, 6), (0, 36), (0, 10), (0, 6), (0, 20), (0, 34), (8, 42), (0, 12), (0, 48), (8, 14), (38, 52), (44, 42), (18, 10), (8, 4), (26, 14), (22, 52), (24, 12), (40, 34), (44, 14), (50, 42), (24, 48), (18, 20), (56, 52), (8, 16), (40, 48), (40, 12), (18, 6), (28, 14), (26, 42), (38, 14), (8, 2), (56, 42), (50, 52), (24, 20), (18, 48), (22, 14), (18, 34), (38, 42), (44, 52), (24, 10), (8, 32), (40, 36), (40, 10), (28, 52), (46, 34), (30, 12), (62, 52), (54, 34), (50, 32), (60, 20), (22, 16), (54, 48), (58, 10), (46, 12), (60, 36), (22, 4), (26, 2), (56, 16), (44, 32), (50, 2), (38, 4), (28, 4), (54, 36), (58, 34), (46, 36), (30, 10), (62, 14), (50, 16), (46, 10), (44, 4), (26, 16), (58, 48), (38, 32), (46, 6), (30, 20), (22, 2), (62, 42), (54, 6), (38, 2), (56, 32), (60, 12), (28, 16), (30, 6), (60, 48), (54, 20), (0, 14), (0, 42), (0, 52), (18, 14), (8, 48), (40, 52), (8, 34), (18, 42), (24, 52), (8, 20), (8, 6), (24, 42), (18, 52), (40, 14)]
def r1sG : List Nat := [0x0, 0x8, 0x0, 0x28, 0x0, 0x8, 0x0, 0x26, 0x1c, 0x1a, 0x36, 0x2c, 0x12, 0x3a, 0x18, 0x38, 0x2e, 0x32, 0x26, 0x1e, 0x12, 0x32, 0x1c, 0x2e, 0x26, 0x3c, 0x16, 0x28, 0x2c, 0x16, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8, 0x0, 0x0, 0x8, 0x26, 0x2c, 0x12, 0x8, 0x1a, 0x16, 0x18, 0x28, 0x2c, 0x32, 0x18, 0x12, 0x38, 0x8, 0x28, 0x28, 0x12, 0x1c, 0x1a, 0x26, 0x8, 0x38, 0x32, 0x18, 0x12, 0x16, 0x12, 0x26, 0x2c, 0x18, 0x8, 0x28, 0x28, 0x1c, 0x2e, 0x1e, 0x3e, 0x36, 0x32, 0x3c, 0x16, 0x36, 0x3a, 0x2e, 0x3c, 0x16, 0x1a, 0x38, 0x2c, 0x32, 0x26, 0x1c, 0x36, 0x3a, 0x2e, 0x1e, 0x3e, 0x32, 0x2e, 0x2c, 0x1a, 0x3a, 0x26, 0x2e, 0x1e, 0x16, 0x3e, 0x36, 0x26, 0x38, 0x3c, 0x1c, 0x1e, 0x3c, 0x36, 0x0, 0x0, 0x0, 0x12, 0x8, 0x28, 0x8, 0x12, 0x18, 0x8, 0x8, 0x18, 0x12, 0x28]
def r2sG : List Nat := [0x20, 0xc, 0x2, 0x2a, 0x10, 0xa, 0x4, 0x22, 0x14, 0xa, 0x34, 0x24, 0x2, 0x2a, 0x10, 0x30, 0xe, 0x22, 0x24, 0xe, 0x10, 0x30, 0xc, 0x2a, 0x6, 0x34, 0x14, 0x20, 0xc, 0x6, 0x24, 0xa, 0x6, 0x14, 0x22, 0x2a, 0xc, 0x30, 0xe, 0x34, 0x2a, 0xa, 0x4, 0xe, 0x34, 0xc, 0x22, 0xe, 0x2a, 0x30, 0x14, 0x34, 0x10, 0x30, 0xc, 0x6, 0xe, 0x2a, 0xe, 0x2, 0x2a, 0x34, 0x14, 0x30, 0xe, 0x22, 0x2a, 0x34, 0xa, 0x20, 0x24, 0xa, 0x34, 0x22, 0xc, 0x34, 0x22, 0x20, 0x14, 0x10, 0x30, 0xa, 0xc, 0x24, 0x4, 0x2, 0x10, 0x20, 0x2, 0x4, 0x4, 0x24, 0x22, 0x24, 0xa, 0xe, 0x10, 0xa, 0x4, 0x10, 0x30, 0x20, 0x6, 0x14, 0x2, 0x2a, 0x6, 0x2, 0x20, 0xc, 0x10, 0x6, 0x30, 0x14, 0xe, 0x2a, 0x34, 0xe, 0x30, 0x34, 0x22, 0x2a, 0x34, 0x14, 0x6, 0x2a, 0x34, 0xe]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x121212020202, 0x161616020202, 0x1a1a1a020202]
def goalM : Nat := goal_231 &&& dom_231
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 41
  | 6 => 83
  | 7 => 49
  | 8 => 10
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xed2202e0cf14e1bc
  | 4, 0 => 0xb6c7b810b0b09e68a3b431fb9b98594078b1ac9759a3667d569b34103dc89b012480651b
  | 5, 0 => 0xfe0aaa5df4a7c461eea7a1e2ee261a4bd53b7ab9d1e51914c6d008bbc178eb40bbf2cf02b04c5f8aaf6bc116ad31fbb4a3bfb0709d63e36a9236049788145ea38786089e870d77f97bdf9926660042e863639bcb603e1a9d5bafe37c43085e1e3fda410a3e14787e3858622536f9fdda33ed1b8f3024147a2f0b1b272e42b6bc2d31eb492cb1f2ad28f559aa25ae2db21afe31b918394590162ec0060cf65f2a077b3776
  | 6, 0 => 0xba5e7585b624d368b37715eaafba7ce7ad485bb3ab74d76fa941a11ba66a4e0ca1821a649fce67f79e91a5229e8ad9819d5ea52396f1f042953141929494dbd3930e45b792eb35aa8e5bd4038c83f8ac891bcf988723194186e09c93813c84b47cb7da4676523c35712617846f1eafcf6c43defb6b288d3f66697d62649e403464904d845f821dc75bc584c4506dd66e4f97a7cb4d8d22414a6a54594a3dfcec496552ff45bdda75456f19533ed999b13ca6435f3a176afd37d75f0534eda69a306fb5762f4107442c00a5b42a3daaa11e09178f184ee6d815e6269215b9cf251339f8f711eda1400f550dcd08b6546b0889fcfe00d35b1000d1855000970be6
  | 6, 1 => 0xfce38d86f9c9c9aaf672afa5f16e7cd5edf2208ced28d75dea7cef9fe7033ddae46fda14e045a510db181164d35a8fe7cb28ecefcaa24306c9cd815bc70e7d79c188829bbf1d8562bcab642e
  | 7, 0 => 0xfc7971e2f89ee378f67be79deff19a92ead57825ea4e3e79e718df22e2d339aad72cca32d5e93bbcd0c273b1cbf33e0ebf3326aab89ae6efb3db7854b38cb732a3a241369e8d53559bfca26f985b48809409aec993dd575c8c26b56e87271ee18176b975800b3f1f7ccd7b8e76d3f24a76a79add6440fcf65520dbb954dc1ebb4a7d49104a70dfc041782dc64014b6a63fe85f393b0dd74537f56e2136c831cd3441efc12d3b234121db51da1dd81ac61992754e13281ecd10b5fd990caf43010781af55
  | 8, 0 => 0xef945754b88e7d9fa92b7524a4e5cfac9e7b792b8145bcac4a8681083ee0119002274ca801faf53b
  | 9, 0 => 0xc99170a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | 9 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xb221ceb6c43
  | 4, 0 => 0x9625874b1c4cf495b5044b6c74f47533c14ad34844da888b4b133c64b1d4874
  | 5, 0 => 0xbe774f2d624cf0c05be56d511769623cb502c7533d2f9625cf59544d211658984c0589b4c3016f88f2c35be548b156f9533c559624c7016f9e24cf5bed9dd3d6f9626075
  | 5, 1 => 0xaa589b016695d3cb5a6588b016f7533c259522c4016696248b594f30b01669624cf595b4c401669626d35cef962616f9626d5574f2c3016588f2c058922c3016f9531c45
  | 5, 2 => 0x289624c0594f2c6016fa2588b595d5921d6f95d3ca5be574f256f9603cb5ba5893016a9623c05
  | 6, 0 => 0xcaf95d3cb6cef95d60f6964893480602f9604cf5be57503cb6be58934876ce589e4d26ca589e4d26caf96248b6be59224cf602f9614d25cef9624cf6caf9624cf6be589240b60254d21005d2f9626d36
  | 6, 1 => 0x95d61348069626d34806be58923cb6d6f96248b695d4d21c06be775348f6cef9534846caf9534846be57534886d6f9624cf6be589b4cf6be57584876be58e24d26d6f9626d36be54d2404602f96048b5
  | 6, 2 => 0x95d48f2c06be589e6d36be575a4cf6be574f34b602f9534855be56d34846c6f95d3cb602f962613595d6d33c06be57533ce6be589a4d26be589f4d2602f9624c759624d23c06be575748f6be58933cd6
  | 6, 3 => 0x2f95d5cf5be58922c0602589b4c0502f9623cb5be58922c46be58933c06be589e48b6d257594d2602f9dd4cf5be589b4c06be589e4cf6be589b4c76cef95d6126be589b4c46ca575240b6be589b6536
  | 6, 4 => 0x2f9522c45be58954d26be54d21006be589b4d0602574f2c05be575348e6be5793484602f95b4c45be574f2c06be57574cf6be581b4d260258922c05c2f9534846be555348460258933c059624d21006
  | 6, 5 => 0xcaf9626d360257564cf595d6133c06
  | 7, 0 => 0x95d4cf0140be57522c06cef95d4d23df2be575348f7000be574f2d74be575b4d2702f95d4cf01b2be575b4d270009624d2016f95d6d34907000be58922d40be58934806000be58933d40be5893484602f962793498002f9626d35
  | 7, 1 => 0x32be57522daf95d4d23cd7000be58134940cef95d4cf6032be57533d80be575240b602f95d4d24580be575340f602f96489349af95d6d348f7033be58934980caf9624d2602f9624d241800257522c05000be54d21140be57584cf6
  | 7, 2 => 0x3295d4d2418095d4d23c0602f95d4cf358095d6d34806031be57533d80be57523cb6be575348f01ef95d6d34807be575b4d21dc0be575b4cf6be575b65349c0be589348f602f95d6134980d6f9624d2602f9626d34980be57534876
  | 7, 3 => 0xbe575a4d26
  | 8, 0 => 0xbe57534906025753480502f95d48b5be5753480602f95d4cf502f9624d25be575348f6be575b4d26cef95d4d26caf95d4d26
  | 9, 0 => 0x2f95d4d25
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2222222222222222444444444040404088888888000000011001100110011000a0a0a0a0a0a0a0a14141414040404042020202028282828101010105050505020202020202020201540154015401540088008802a802a80110011001100110000aaaa0000aaaa0001111000015554000020200002aaa8000000055555555
  | 1 => 0xaa88aa88a080a0815511551000000002a802a802a802a805500510055000000a8a8a8a8a8a8a8a95151515141414142a2a2a2a000000005151515151515151a2a2a2a2a0a0a0a14545454400000002828a828a828a828d051505100000000a0a0a0a0a0a0a0a111111111111111122222222202020204444444400000000
  | 2 => 0xaaaaaaaa000000015555515155555152aaaa8a8aaaaa8285555515155550000aaaaa0a2aaaa00015555414155554142aaaa2222aaaa2225555111155551111aaaa2222aaaa00015554000155555556aaa80002aaa80005554555455545554aaa8aaa8a0a0a0a15511551155115512aa22aa22aa02aa05544554455005500
  | 3 => 0x15555555555540002aaaaaaaaaa22aa25555555554545454aaaaaaaaa0a0a0a15555555511111112aaaaaaa88888888d555555500110011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbddd700404c841f8597ae57fda40c97f8081700404c841c81168c1001a4089088081300400c840c81068c1001a008808bdc1700404c841f8597ae5481a40c92afffc1019116220f2faff6e7fc832f27fbddc1011114220f0787b647fc822e07f7f7c001911222032ea972e7fc0327277fffc1008006000f2dafe6e7fc810d27fbddc1000004000f0587a647fc800c07f423e0d210b11b007a48512b7e53614d5423c01000010800380841237e4101055001c00000000000000000037c000005599dc0866228402ec0c70c5ffd98508ff195c0862220402240c1004ffc18500f7195c0000000000200810047fc00000777f7cc18844308533cb963e7fe4585377
  | 1 => 0x8083fff7ffdfffcd3569d1803fefad8880833e77bbcf7acc3469c1801ba7ac88bdc1f2def4ee4ff85b7aed481ac9eb2aa481f2def4ee4fd8536ae9001ac9eb084223efffffbfff0fa7859b8037ff3f800003eff7ff9fff0d2501918037ef2d8000032e77bb8f7a0c2401818013a72c80bddfffe6eedddffd5d7af5ffffcdcdff8083ffe6eedddfcd1568d1803fcd8d8880833e66aacd5acc1468c1801b858c88001fefe6ee9ddf0d050091b7f7cd0dd500032e66aa8d5a0c0400818013850c800003efe6ee9ddf0d0500918037cd0d8042228ffbfb37be07a6851a8025bf368000028ff3fb17be052401108025af248000020e73bb073a042401008001a72480
  | 2 => 0x80833e77bbcf7acc3469c1801ba7ac886623ffffffffff1ff78fbb8037ffff80e6a3ffffffffffdff7effb803fffff88e6a3ffffffffffdff7effb803fffff886623ffffffffff1ff78fbb8037ffff806623ffffffffff1ff78fbb8037ffff806623fffbff7fff17f78f3a8027fff780fffff79dddfbfdfbfbffff7ffe7aff7fe6a3f79dddfbfddbf3effb003e7aff087f7ff799dd7bfd33fb9f3e7fe67af7776623f799dd7bfd13f38f3a00267af700ffe3ffffffffffffffffffc83fffffaa8083fff7ffdfffcd3569d1803fefad88ffe3ffffffffffffffffffc83fffffaabdc3fffffffffffd7f7bfdc83fefefaabdc3feffffef7ffc7f7bedc81befefaa
  | 3 => 0xe6a3ffffffffffdff7effb803fffff88ffe3ffffffffffffffffffc83fffffaac2a3ffffffffffcfb7eddb803fffbf888083fff7ffdfffcd3569d1803fefad88c2a3bffffbfffecfb6eddb803fbfbe88bddf7e77bfcf7bfc7d7be5ffdbe7edff809f3e77bbcf7acc3469c1b7dba7acdd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4cd370bd2edded68e07e34b25e74cd534cd330b42e9d6d68e06e34b25e648d4344d1103028892968a02a10a04a248c010000200000040400004020101040000223495b3b51e3b2b69a33432c88b2f2bd2349523910c1b2269233412c08b2e09923084b0b516292961a11430c809272bc0041593b41e3a0b0883202208830d2350041503900c1a020803200200830c0115dd3ddfd3ff9fb6ae8be54a76f36ddd55cd3ddfd2ff9e968e8be14a36f34dd554cd350bd2ed9e968e03e14a24e34cd51b32cbf66ffbe36f71fc1ef5df9cf3aefb32caf46d73616971fc1ef5db1cb32eeb32caf46d73616971fc1ef5db1cb32ee9826edcfc776c4914dd4ae53b5595376
  | 1 => 0xb32ca6409004160717c1e95d31cb208a23080200100012061201410c00822088a22c2202c00604951741ab5890c9222a00000000000000000000000000000000ffbeafc6ff3e5fdf7fcdffdff7cf3feeffbea6c4be1c5f4f77cdfddf77cf2dca6798020038081b4e3209518c42862c88dcf7f4fdaedded69e5febcf37f7dcd53dcf7b4f4ae9d6d69e5eebcf37f6d8d4344d1103028892968a02a10a04a248c01dcf7f4fdaedded69e5febcf37f7dcd5344d1103028892968a02a10a04a248c01dcb6a4c4ae1c4d4965ccbcd3774d0d42b32c8f42d12212971f81cb4da18b32acb32c8640900012071781c94d218b208823080200100012061201410c00822088
  | 2 => 0x67d9123038893b6eb22b51ac4aa6ac89ffffefdfff7fdfdffffffffff7fffffedcf7f4fdaedded69e5febcf37f7dcd534cd350b928c9e968e03e10a24e34cd114cd350b928c9e968e03e10a24e34cd11dcf7e4ddae5dcd49e5febcf3777dcd52ffffcfdbd163db9fffbfdbefa7bbf7bc4cd370bd2edded68e07e34b25e74cd534cd350b928c9e968e03e10a24e34cd11dcf7eddfc777cd99edfebef3b779d7764cd340990041c908e03e10a20630c510ffbeafc6ff3e5fdf7fcdffdff7cf3feeffbea6c4be1c5f4f77cdfddf77cf2dcab32caf42d12616971fc1eb5db1cb32aeb32ca642d006169717c1eb5db1cb22aaa32c2202d00616971741eb5c90cb22aa
  | 3 => 0x6fdb52b938c9fb6ef23f51ae4eb6ed99f7fdbf72f9af3fffbfebfbfdfbefbeafffffbff6ffbf7fffffefffffffefbfefffffb6f4be9d7f6ff7effdff7fefadcbf7fd9f72f9ab3bffbfabdbedebafbead6fdb72bd3eddff6ef27f75be5ef6eddb6fdb52bd3ed9fb6ef23f55ae4eb6edd9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x208180000010408000000420e000000210600000010828000000840c00000042040000002101000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x608080000028418000001220e000000910600000048828000002440c000000c20e000000610600000030828000001840c000000c204000000510600000028828000001440c000000a2040000005101
  | 2 => 0x4029008000023440000000a2206000004d10500000268810000004840c00000222060000010103000000708280000038408000001c202000000d105000000688100000034404000001820a000000c102
  | 3 => 0x120290300009014814000480a4060002402205000120110180006030814000301840400018022050000c0110180006008808000281c402000080e201000040610280002030808000100a40a0000805202
  | 4 => 0x1c011028000e008808000681840a000340c2020001a049028000d018814000680c40400034052010001a011028000d0088080006804402000244d205000120810180009030814000480c40a0002406203
  | 5 => 0x24049028001202480c000900c40600048052050002402901000120148040009004406000444c202000220110180010134814000809a40400038092050001c031028000e018808000700a40a0003805202
  | 6 => 0xa2011010005001480c002800440400140022010009a011028004d008808002600a40400058112030002c081018001602480c000a8a0406000540a2030002a031018001414480c000a00c406000480d201
  | 7 => 0x1a004902800d0008814006800440400340022010012a081018009400880c004881840a0015410203000aa049018005500880c002a004406001440c205000a20610100051030804002881240a0014402205
  | 8 => 0xc00c0498185891030c142c0481c60a16024063050b0120298285805024c14008a81240600454052030022a021018011500880c008a00a4060045002203001a204902800d1014804006880440a0034402202
  | 9 => 0x6a0a20118126002048c0d300100c60695340023024a9a001180a5410134c152a0600c60a95030023052ca280118196402024c0caa6800460a55340023022a8040498286450024c0c32050246061902806303
  | 10 => 0x46055008c0db28a004606d414402305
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 55 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 23 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 55 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 55 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 55 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 55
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
  | 4 => 6
  | 5 => 150
  | 6 => 714
  | 7 => 345
  | 8 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd1353543d01dcfecccb672949e41b25971e3501f54f73a0e
  | 5, 0 => 0x65b72eee6345366b61dcdb655f4ab00c5f0116f45b6f964e5aac54ad5a0b6cee599f9e685757846556e67a1f565ed6795520dbb954dc1ebb54d2e6c35452ee27532224b0500974044d7780f94cab25bd4c6320f44a70dfc04a3c95ed4932851f4801ec544438979e42933b2d3f8c99f43e91142d3b0dd745397b87f23511362d3399524833325f7a2ee6560b2d3b23412aede674297e2649287c1364276aa01e2712f44125b4b90c1fc60ca61e9cef3e1dd81ac61dcee2ce1da118fb1c9ae00d15acc604155acdab13281ecd0f9fb8430e3e10800dd241fa0d4e6e400c99170a0c2a576d09efbdf108d63d150781af55076e5031056f235c0256ac5b00fd8da5
  | 5, 1 => 0xdf7abad9de8d87dede120cb8dc8ad533dc1ef80ed81acf33d7ed5b04d676d5d1d6331136d4d2f72ecc77a5baca4a49f2c98d342dc93a088cc802fc0cbb4a7462ba5e7585b9204542b741dff5b6d61ebdb30cca07b0b0d90caf26a0ebae704949ae28835dabe76be7a3788764a2b907d0a1b34d1aa1376fee9f7987f89adaea73985b4880982608a1965c27c4959100769387ac7592b3e7718f6b7b0e8f3523438b6bce8d8ab87dec89e2f260888fea9085f119388350def68145bcac813c84b47e11ce547a0c62137a0ae36777c9b70677aa6f7e763fb08775a11b7d7304a66d70d380996f1b2b846aa959986980ba75696e75696919289b67e767896653dc1a
  | 5, 2 => 0xffc9a4a4fe6f397ffda6cef0fcec79c0fbd51f99fa776177f9c9c9aaf825112cf69f134af631fc82f1377b0af0767da3effdc732ec4a48d2eb820089e919e6bae8c8dc40e57ebbbee435ffa9e33fbcaee1d4728fe0e30d2f
  | 6, 0 => 0x1521705f14561a1613e9376e13d59fb31397d12f1366506412d962fc12a146701295a8a611bac9bd11962543110ed3d1110625aa10faba9710b5fd99109f9d9a105954161036638b0ffd686d0fcf02680efa62fd0eac80ce0e58e92a0d8b47390d63118a0d448b8c0d38eaeb0d18341f0c99170a0c8c108c0bd496ec0b59bd890a1df8690a0cec210a049f0609e0b102098fe0db09848ca1094534ad08e53935086ddb35064abe9e064731c8064369ff05ae739b05a9581d05822ae80561923104a05ba2046142ed0456f8f5043dddc704206e2403fc84d5030ac9e40238f43f02274ca801faf53b01a8ac2d0192db44013c951f011bf35300ce35480061fba4
  | 6, 1 => 0x2be9d1d12be23d4d2b8ea5a92a2c0b242a106ce12957f7c7294ebfcf27d4dfde27cacab6275c296d2742a8a0269f15002606041d25f050932440901223c4ced523b97cfb23a8ab0d234c314a232494f222c958df22c72bd022bff1fd22ad7109229d01722287da3e22599ba021e6644420f8cee720c7dfd71f9f9ad51e7626251e0f89491e03f1c71dd9dabb1db6ba431d895ef51d15026b1cdd1df91ca7495d1c9d9d391c8de7281bc1fa9d1a9e1ee91a7efe6119c3a80419aa5ef61992754e19098102183c4d7118172fd7180ff60417e8e6e417c83018175ff165173c0c8516d91d1416c23c9a1669384f1667beee1615ea5a15fa534e158384ab15706ef3
  | 6, 2 => 0x4542147544c30f88446cb8544450af154365c5524236b408422d7c104224afd741782dc64164a37e40349f503fff155e3fd2bdf13f8c99f43f1c20c33ee011903e4ef0c73dfba2d23d9b4ec83ccd85973cc0757d3c84a7053bbd5b343b4545c83adae44b398f139f386e036d38409914381c1c03380e16fc37bf55da372806df36f9648336c831cd362c8e3535e61fde35980e713584a35735690c98351acf9234ee7825339d7b6d334ba6d9333381d4331c857632af39c5323ff2e93210798431d5c3b231ade79b3128c96830d5410e30a80122309c0ce32fe6ff8a2ea292302e8438402dd531bd2d6c200a2d478c912d1655172cc793f52cc2cad32c41571c
  | 6, 3 => 0x599f9e6858b5c9d8586bdc58583577ed5821cf97581566475810a0ca57fff7c256824709559d74af552d450954f5125954d8ceb3543eb9965435275e53d43e0f53a1a12e53624ab452edac9c5291ffa3521543c851b1685b5104a64750f6c76e5084eb3b50790f26501f154c4ff924524f8e32e34f6d0dd34f413d3c4f2cc5764f1cb44d4eec0cc34ec8aaed4e7e7c934e5e85e74db1f9424c89cfa04c6e8fc74c2faa974bd84eaf4bb9f4bf4aed78b64a8681084a82b9ea4a7d49104a3c95ed49fd507449fa03fe4948266748c5bbcb48b25dcc47ca7f3147a5774f475292b04746296045f6f07545f541c145bf9dfc45b81e0445b084c345a1aa1d455e36cf
  | 6, 4 => 0x7454483f7424393a73a93bea737ce47d73476e4872e91fab720e8b3271d9c03b71d3947a71abb266719aff78716ae3dd70a579786fcfbd976fc7bc226fb6c4606faace356f506ea46e80dd216e2c83ed6dfa3c5a6d54d1cb6d4b891a6c21c9426bf9cc2c6bb439126b4b7dca6b17aabb6a90c1b569a44c46698416b169656716693fc9ea692c775568f17cbe67e7678967a26a9a672fc07d65eb53236440fcf6641054e863891b3c636fb97862c56240627bdfc5620f562461dcdb656176687c61164696607f7a1e6053bbe5601d232e5fd0dee95efae41b5e8fcdf15e1246ad5e0f38715c8ae1e35c0b3a4a5bb4a2405bb3340b5b8951055a386ca35a0c1536
  | 6, 5 => 0x8dbd38b48dbd26b18d9075128c62fb908bb44dfd8b816fd58b5f5f428ac4e73c8a81459989f0da5c89e315a4892fae8888f2e983884d673a8829ffeb8771da638767d63f874dec1287271ee18663a45a864a8c5485ea1fc4854ca25b851f67c984e3cd4384dc4bdd8486d62e846114ee83fc688183b43a8f83b20f8283786b8a836b1fcb8304813282c85b9d829c0a61828ed1ab8145bcac80bc8c1880ac108a8082a451800e7cbe800b3f1f7f604e8f7e4c03157d991ba47d7c00757ce088bf7c1adfd67b5688ca7abfeb387aa9ae6b7a5b193d79c09e6278ea5ebf78dc7fe6780ba00a7705250076d8cd9376d1c53b7664350b75b44ea5752d116074b8a491
  | 6, 6 => 0xa181dde3a0ccd7a4a0bc6e61a0792932a0778ad69ffe181c9fc48e2a9f429f839f1ccfad9e8eac7e9e7b792b9dc513f69d40fb9e9d3d1e8a9d0a80149cfb98929ce929d89be701279aa366279a1b218f99cb3bf599ac4388994062ee990bcffc980d32f5979de8129790d5bc978d0866975abd75973ff2ad9712f78996f1318b9643a50e953d60079530922094e89c4194cba568943ae17f940e8a1293dd575c93d3a2d693ad2cc49376603592fd633392cd521192c988b992b8a63592259b8b9169cf299102bb5b90e1e1a990def86990b2a0fc90364a40901098f69002adc68fdf97088f5c14c58f4ac48b8f1b3ffc8e620b7b8df05f1f8df030768de97e1e
  | 6, 7 => 0xb7540012b6e359aab5d61797b581688bb570308fb51a293db4de84d9b448b408b427bc99b40cab0ab3db7854b3711837b3520403b33dfb61b1b2ae18b1a3da30b146c7bdb10acb23b0b0c1f4b06200d2b0588846b0424db6b0030e90aff9ee68afce7564af96aa89af33a48aadaa37d3ad9e12c2ad97d34aad479cfcacf0904eac80810aac6c8ea6ac401158ac389fffac31d9dcab97c7faab261b9ea9f29b7ca9cccba6a92b7524a8dcebcea8a2080aa86ed877a7660ec5a6be253ea6760004a5fb098aa5cb998fa4e5cfaca4cb1d88a483a891a4140d6fa39960d9a3583023a3386d71a30c1604a2b6cfaca2985fbaa297a103a237d849a20ab96ea1ae3550
  | 6, 8 => 0xd087c082d07df535cf841910ceafe7b8ce9d17fdce5bb87cce16fb7ecd97bd51cd85bc38cd1881facce4e326cb7175c0cb2c56d9ca7d597bc9e179d8c872a6b1c86b84cdc869bdf0c85ee1aac74b6eb9c693857ec67464f6c63f6d76c612a84dc5aacc6ec586afeac5660f70c4d85ad8c3b825d3c3abbc83c2b50c7ec27d2582c20fe5d6c18e8c88c084f451bf812085bf6d94c8bf4075edbf3326aabf317ddfbf29eeb2bee46ad9be96ad05bdc126debdaee5b1bd8aabb2bd790ed4bcaaa577bc0e6d45bc08704abbcf9721bbc468fdbafad075bab30a89baa76d7fba7e453fb972ba21b92fd421b8a4a996b89ae6efb88e7d9fb8817721b7e8663eb7d2b2b4
  | 6, 9 => 0xecc6e432eb97a1d1eb8e69d9eb820089ea9ac4f6ea8d572eea5607f8ea4e3e79e8bbef26e8739b9ee802214ee7aac1c5e7238819e718df22e70fa72ae6be80dce69588cfe6211bb7e554adf0e5512bcce49c87b9e4905defe4537835e44ba0f1e4166314e33fbcaee1faf88ae19b9b5ae0d0cf9be025acc1dff13259dfeac8fddf7667f8df3735cadee6e7b6dec44907dec31757de66fa38ddf8a6e2dd7bd9b9dcca1503dcb6dd04dca2bb14dc1ef80edbc130ccdb4ce7b3da97f8c5da176a0bd9e061f6d980993cd90ebd63d8377f3bd7d95296d6eb9f61d6d7ea33d648b27ed637cffad57d8bc2d4191629d2bbde13d2b7250ad27afaefd2170171d11134d3
  | 6, 10 => 0xfd647821fd0fe4f3fcf6efa7fc7971e2fbe74edafbd3c483fb6678d2fb0690f2fae17358fada3985fac8bea9fab19638faa44f26faa1968bfa60b367f9d87793f98c801bf94ebb82f94a3a3ef9461be2f90bca98f8d74d7bf8d5b6f3f882a432f879feacf856155df7f2c500f7cdb544f6e7b623f6e2df4bf6c9e178f67be79df6235f17f5a3a67df5742d18f53d5327f4fe3a72f4bd65a9f41a77f2f40f3f36f40a3418f3781b6af358ca9df351313df2f83bcbf29945e9f1d2df89f14d1c52f045b3aff040df62f022cd48f013bd5af00ecf0deff9e7adeff19a92efe277a0efb0b76eef945754ef56540deea04230ee9a3e45ee2c1a9dee25bafaecca297e
  | 6, 11 => 0xffdf45ecffb5ef4cffb0a390ff975a82ff30b509ff20593afe204ba5fdd6f5e2fd962119fd857366
  | 7, 0 => 0x2deafb612d8b32a72d81c1522d70dece2d5e13cc2d4f1bbe2bcc83902b68965329e206dc29186e54275849e8267fab5422ae17d3226651e71f7c0f2b1ee62d651eb9d5f81e20ac6f1dec13431bb1da701b5608241a9e1ee919b565d919a66dcb1943b97d17b655ee16bfa5e916463ad9163958e91619e36c156fc061133c174a12a1467011b6feb810b53ee20fda308c0fcbd32f0fc70db20f9f7bc20f9ab6450f1004450f0569e00e1bb5fb0de22c090d603d620d3a6d8c0c99170a0c5338110b5e997d0b281df3083b58230838bf6e080f00b6080324a10718dce906605fe605ae739b059b0b8a05785b5403b34585036994cd02587f5e022c27f10043396a
  | 7, 1 => 0x5dce554d5da4eeb55d844b105cb7dc245c4358d95b9ef24d5a55580958aaf50d586bdc58582b078f5826421256f90c6b56ccb4fe54c0ecfc5494958f52feffc15242a5305157cf37509a8c834eaee8914e0866dc4dc79a8a4d54d3a94ce1e6e64c8498174c7fd29a4bd84eaf4ad47ae34a868108490f2e3147fdffd5475bcaa845093d4044f41d0b4466171742a4d7b04236b408422df7a840d4c2e940c995974003d4223fd77cb53f8c99f43f2ed2b23ea55e613da594033bb55b303b5ae7103a6b1b713a5fb8e938eb2da8389af75a370f05cb3490b0e3346e472e345551e23430462c33f5626832c4db0d328a33f032261acc31c95a622fb477982ea29230
  | 7, 2 => 0x8f4fdf338f166cc68ee57db68d99ad0a8c8569708c218fa68b32a04a8b03fdee8973a6038863088287e10ff686b9d3308659eb508634cdb6862d93e3861b12ef850e409184dfda7984a4a26481b7988c80f700db80241e067f28e16c7f03d98a7e1b064c7deca0477d1800dc7cbc990a7cb5547f7b62296b7b5688ca7b4d420b7b35d1fe7aa9ae6b7878e1b376e7eac776bb935a74685c7d73c6f5fc731bbd6f72b13d5d728c1fc37284e5f0721a22b46dce416f6db4f8616d4e52e86a04ecb9696f52e968cf341767f61572674561c566a0421165eb53236505540265007d2a64aa37056454f5736304fc6860bfae8a601e48095ea56f395e17858c5e0f3871
  | 7, 3 => 0xbb1071bdb9f5ec8eb9d7929eb90b1695b904bdddb81aee53b6e1c6c4b6cffbabb563c73fb41dda91b3a0afafb29a675cb28a5633b28590b6af93ea70af84222caf6a0245af57cabfae1cb33dadf05bd0adaa37d3ad39bea2ac1fffb2ac1b3a35ab6e3632aaf9db27a962e3a7a650ab2da62ee4aba62453c0a5170262a4e5cfaca48f84a6a403bdbda2c7f440a1bc92ada1bb194ca16944b8a02e17639f7764109f5840cb9eb9aac29e049d699d20215c9cf12cd89b89bde99b50c2cb9a74054a9a47addd99ffdb2c99ac438897a135e59774de7896cb22e99659465695ba35b49560467f93bdb5d993b1d1539196cede9179b1e4916e546f916a777190cb0ee8
  | 7, 4 => 0xeeafdf8deeafd16bee8379feec69a0f4ec3ce714eb97a1d1e9c6e66ce99a8effe7de3c41e707fc9ee5228cf2e4f63585e3097015e2c25726e106bd8ae068bd5ce02c2911e0006a45df8881bcdf74b22cdef91588deccbe1bdde55a01dc5800a5dc4a21ccdc1cdc17db726faada3f6721d9f6033ed9d1d6f1d7c1ea25d78304f5d733f118d70f1a9dd54d5e5cd459facdd4191629cf600c8fceb91fb0ce4f93c6ccad6bd0cc662034cb871708c7611001c6b0cfe5c6847878c6330426c62e3ea9c4193c32c401fdd4c3c15dcbc312b038c283c206c1a4b069c17fe893bf471f27bf456216bf224426bea2891abe012b86bdd4d419bd4a6355bc7c23c6bb3a59e8
  | 7, 5 => 0xfefc9648fed03edbfdfd34e7fd38dddbfd34185efc0dce55fb3ca939fb1051ccfab9f06efa80996ff9b78f6ff7e3568cf7892ad9f77f7000f68850edf66b0519f5a862cff4d7710ff490117bf34d38eef2fbb2b0f2cf5b43f1cfad61f19c03f3f115197f
  | 8, 0 => 0xfd6d7d12f9219bcdf438b0cee96adfead1229a47c872f5e8b9f5ec8eb0c2758fa21300479c08994090cbb5b285d3f3cd8159b5297d2307bf616ad6cd5f32b75e4a759e842957f7c720b8053b1a3d9d911a38d81412ad22850c99170a096e60aa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2e3f9ba0959b
  | 5, 0 => 0x1099648b0c941c159e0260935d666f8b7d350c06a0599d262f2f9c7a9537361e9592805e0982975a987e8c7c402f264e0c343ba115918e039a952f3d9f938e2e
  | 5, 1 => 0x20c2f009d9c8b580c8c6d3f948d941d97998f5a5a9c9c98997298009b008a9f7b0c7c729a4e043535260e9a8e361a96938d6c0c5a3f8ca0092e8c10268aa20c
  | 5, 2 => 0x35908d081093a235a0524e8a48489e8b0d8a8d693618
  | 6, 0 => 0x3e08003025104f68251079045f5266543a1c3c0b4e411c5f1f6b0c47030c0c56735406531b7f07791f4e114c88331c3a54073e714e3c7f5a2d29145241091c56
  | 6, 1 => 0x5380c36540f085c79224f06380210201f2236041d184a361d3225446a3c7007540c010253085c6f1079096e1735525e006b0c47184a051802383c544b353e38
  | 6, 2 => 0x9054e063c7508085d5a080d0d7a6b12384a5a7052203e4f544e3c5f18833e2534591b3606084f6a464f4701074e1c4e705f105306082f4035790c00833e7d5f
  | 6, 3 => 0x265f86066f4e4f10555208311c062010040b04103c5f3c424e0d10521c000136521c101d084f6f1d4137344e0a1976153135022f363e42704f265371725f063e
  | 6, 4 => 0x197e444b5b090c4d30025a320953084f220881330808000c000d3854650d0238527e360601345d43518171525f806407420b38071d004e17844104411025444b
  | 6, 5 => 0x70066f3c3e10806f005f0079744f3604251d62101c7f731b72101b0656063c531c521008101a3e740834770833157971397b1d671d38383a3e1048182574791c
  | 6, 6 => 0x4626831d5c08084e3c540a5430024e3e090c874e3985791f4d630d4e3c83413e0d72795f55084557530b3e5354095f09157d7f6b471f563c360c103241540906
  | 6, 7 => 0x5010531b707210380782895b415108075b04833e0d014f023608197a141c41100817062649384f524116103c06061d5479002a520d1008012b2306093c10416a
  | 6, 8 => 0x3807117005535f311d1d4a4e02385201026f194f25536f0853225f0b704f5408203e2f1008383b4e004f077e0d000254363c274f4f536f3a81541c762a0c3809
  | 6, 9 => 0x7e7a6f4e533c5f8680421b51813708090c0c4d5a5f533e5f091054155f25114f10363e31023001427f081b36491035004f255f1f4e095c007918751c0b1b0846
  | 6, 10 => 0x221054782f0009441c4b1d335018170b4174527100511508503e8034364e255900544d4119365f10101d0d4f0c1b070910107c7f443c844b0b281c614e250927
  | 6, 11 => 0x101b2f364f7d3c0c7d0d
  | 7, 0 => 0xb0100211726070127270b110b170901222715130b011726270b1b2b2723270907011b052b2c2324090b0101261b031f11262b262307220907271b2011012202
  | 7, 1 => 0x5062c260201091b07090b2b232b231125260911270b1513111308010a26270b02112009012005212c2409231711130b2327061708230127010b091109271310
  | 7, 2 => 0xb2b1b09260601080b0b06092c06240921172b27270813211b052613072c060b2406062b232621132c06241b1015271026210508012515261b20092621091b06
  | 7, 3 => 0xb16252626132415272011092627010113220707022c090b2026272b2523252a09152c0b2724261f090110091f060b060617062c242400272720112c11252415
  | 7, 4 => 0x901222101092b231717060611270221060b20062c24010b211f01060b0707172015251308070b132621090b2b23262706200b1320250509211b262b23150108
  | 7, 5 => 0x2c24152021020707111b260807260027200226092c241b2b09
  | 8, 0 => 0x50102050202010205050505020502020501020205020305
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 1 => checkCutEntry dom_141 roots_141 7 s ws hint
  | 2 => checkCutEntry dom_194 roots_194 8 s ws hint
  | 3 => checkCutEntry dom_195 roots_195 9 s ws hint
  | 4 => checkCutEntry dom_204 roots_204 5 s ws hint
  | 5 => checkCutEntry dom_217 roots_217 8 s ws hint
  | 6 => checkCutEntry dom_226 roots_226 6 s ws hint
  | 7 => checkCutEntry dom_230 roots_230 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_231 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_141 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_194 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_204 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_217 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_226 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_231 goalM u ys) : RunD dom_231 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_231 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 41 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 41 → Z 5 i = true := (range_split z5_0 z5_24)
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 83 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 83 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 49 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 49 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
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
def RootG (s : Nat) := ((roots_231.map (· &&& dom_231)).sublists.all
  (rootCheck dom_231 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_231 roots_231 goal_231 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_231

theorem low_231 : Lower dom_231 roots_231 goal_231 10 := S_231.noCircuit

def dom_232 : Nat := 0xffffffffffffffff
def goal_232 : Nat := 0x330c3f00335c7e
def roots_232 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_232 : Lower dom_232 roots_232 goal_232 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_231

def target (x : Fin 6 → Bool) : Bool := (14368688538082430 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_232.testBit r.val = true →
    roots_232.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_232.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_232, Avail mask256 roots_232 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_232 hfan 0 roots_232 roots_232 rfl hsup0
  set out := (execN C.gates roots_232).getD C.output 0
  have hout : out &&& dom_232 = goal_232 &&& dom_232 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_232.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_232 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_232 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_232).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_232)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_232).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_232 &&& mask256 = dom_232 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_232 = goal_232 &&& dom_232 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_232, hd63, hout]
  have hncT : ¬ IsConst dom_232 goal_232 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_232 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_232 roots_232 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_232, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_232 roots_232 0 roots_232 from rfl) hwsD
  have hL := low_232 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126711__k11_aux

theorem PEqualNP.Outside.V_meta_126711__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14368688538082430 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14368688538082430 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126711__k11_aux.upper, PEqualNP.Outside.V_meta_126711__k11_aux.lower⟩
