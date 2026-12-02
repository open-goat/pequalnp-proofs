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
namespace PEqualNP.Outside.V_meta_126775__k11_aux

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

def dom_162 : Nat := 0xa0a00000a0a
def goal_162 : Nat := 0x8000000080a
def roots_162 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_162
def pairsG : List (Nat × Nat) := [(9, 11), (41, 43), (35, 43), (9, 1), (35, 3), (33, 1), (33, 43), (9, 43), (35, 11), (33, 3), (41, 11), (9, 3), (35, 1), (41, 1), (33, 11), (41, 3)]
def r1sG : List Nat := [0x9, 0x29, 0x23, 0x9, 0x23, 0x21, 0x21, 0x9, 0x23, 0x21, 0x29, 0x9, 0x23, 0x29, 0x21, 0x29]
def r2sG : List Nat := [0xb, 0x2b, 0x2b, 0x1, 0x3, 0x1, 0x2b, 0x2b, 0xb, 0x3, 0xb, 0x3, 0x1, 0x1, 0xb, 0x3]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909010101, 0x212121010101, 0x232323010101]
def goalM : Nat := goal_162 &&& dom_162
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
  | 0 => 0xf776ac8b1114eeeb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc645c7cfd73028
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

def dom_163 : Nat := 0xa0a0a0a0a0a0a0a
def goal_163 : Nat := 0xa0a08000a0a080a
def roots_163 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_163 : Lower dom_163 roots_163 goal_163 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0000, 9, 25)] (by decide +kernel) (by decide +kernel) low_162

def dom_201 : Nat := 0xaa000000aa
def goal_201 : Nat := 0x200000002a
def roots_201 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_201
def pairsG : List (Nat × Nat) := [(33, 37), (7, 3), (39, 37), (35, 3), (7, 5), (33, 1), (35, 37), (33, 3), (33, 5), (7, 37), (35, 1), (39, 3), (39, 5), (7, 1), (35, 5), (39, 1)]
def r1sG : List Nat := [0x21, 0x7, 0x27, 0x23, 0x7, 0x21, 0x23, 0x21, 0x21, 0x7, 0x23, 0x27, 0x27, 0x7, 0x23, 0x27]
def r2sG : List Nat := [0x25, 0x3, 0x25, 0x3, 0x5, 0x1, 0x25, 0x3, 0x5, 0x25, 0x1, 0x3, 0x5, 0x1, 0x5, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x70707010101, 0x212121010101, 0x232323010101]
def goalM : Nat := goal_201 &&& dom_201
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd0626d11c55a56dfb52dbf267062b2d0689f4a7713c41b88
  | 4, 0 => 0xb52dbf26
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3427ab3d61ea8fd87603
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000a0aa00000000a0000000a08800000088800000008022000000220a0000000a00000000aa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffddedba16fe5eba1601a145e92212
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x535502455355088a0000f775acaafdba
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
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
def RootG (s : Nat) := ((roots_201.map (· &&& dom_201)).sublists.all
  (rootCheck dom_201 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_201 roots_201 goal_201 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_201

theorem low_201 : Lower dom_201 roots_201 goal_201 5 := S_201.noCircuit

def dom_224 : Nat := 0xaaaa
def goal_224 : Nat := 0xa82a
def roots_224 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_224
def pairsG : List (Nat × Nat) := [(9, 11), (7, 15), (9, 13), (9, 1), (7, 3), (7, 5), (9, 15), (9, 5), (7, 13), (7, 11), (9, 3), (7, 1)]
def r1sG : List Nat := [0x9, 0x7, 0x9, 0x9, 0x7, 0x7, 0x9, 0x9, 0x7, 0x7, 0x9, 0x7]
def r2sG : List Nat := [0xb, 0xf, 0xd, 0x1, 0x3, 0x5, 0xf, 0x5, 0xd, 0xb, 0x3, 0x1]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x70707010101, 0x90909010101, 0x70707030303]
def goalM : Nat := goal_224 &&& dom_224
def NN : Nat → Nat
  | 3 => 19
  | 4 => 28
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe613bf55d711fadaa8b9d076a87edacd97ca331c88b20c057146b3756098ca2a5faa86255179e4ad460adddd457b8b2440ff69e43f99a6e135137eec2536a0ac1ef80b7d0ed2b6850e4363cc
  | 4, 0 => 0xdda0b8a7b8f4e0d5b7477e6fa87edacd9f1671e49d4f40cc97ca331c92c383398d4d913f8cdc917484aeb98b7dcb3679783e88db7146b375615a988b5d304a57561569e74d76923346930f21457b8b24427bb025410661832dc0af1f2a2271331bf8307e166360c414d8dfff0e4363cc
  | 5, 0 => 0x97ca331c427bb0250e4363cc
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6940726a8e5029b5403935273508e5051b9a53914474504ead51ca273944c65100dcd51c9423
  | 3, 1 => 0x12690e4911c96a3
  | 4, 0 => 0x934e5403540393da54a494249358a4935434bc9aa4048a2393545493547494542493daa46a8a04935414934a04049423
  | 4, 1 => 0x935404928a24945aa4034a03935054b49aa4049aa3c49a54935854928414934a34bc9a54
  | 5, 0 => 0x49aa3935454049423
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa2a2a200a0a0a0008a0a88888880880080802a2a2222222020200a0a0a0000aa
  | 1 => 0xaaa0aa88aa22aa20aa0aaa08aa00a8a8a8a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfff4cdb320004cdb32b32000b324cd4cd4cd0004cd4cdb32
  | 1 => 0xffffff4cd4cd4cd4cd4cdb32b32
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9ee1461e6146e5b653243243042fbd9ac1a41a4e19201cb8
  | 1 => 0x3e7757bef3e7f5f7573477f73e7
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_224 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_224 == dom_224) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_224 goalM u ys) : RunD dom_224 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_224 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 19 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_24)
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
def RootG (s : Nat) := ((roots_224.map (· &&& dom_224)).sublists.all
  (rootCheck dom_224 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_224 roots_224 goal_224 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_224

theorem low_224 : Lower dom_224 roots_224 goal_224 6 := S_224.noCircuit

def dom_225 : Nat := 0xaaaa0000aaaa
def goal_225 : Nat := 0xa8200000a82a
def roots_225 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_225 : Lower dom_225 roots_225 goal_225 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_224

def dom_229 : Nat := 0xaaaa00000000
def goal_229 : Nat := 0xa82000000000
def roots_229 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_229
def pairsG : List (Nat × Nat) := [(41, 43), (35, 43), (33, 37), (39, 47), (41, 45), (39, 37), (35, 47), (33, 43), (41, 47), (33, 45), (35, 37), (39, 43), (39, 45), (41, 37), (33, 47), (35, 45)]
def r1sG : List Nat := [0x29, 0x23, 0x21, 0x27, 0x29, 0x27, 0x23, 0x21, 0x29, 0x21, 0x23, 0x27, 0x27, 0x29, 0x21, 0x23]
def r2sG : List Nat := [0x2b, 0x2b, 0x25, 0x2f, 0x2d, 0x25, 0x2f, 0x2b, 0x2f, 0x2d, 0x25, 0x2b, 0x2d, 0x25, 0x2f, 0x2d]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727252525]
def goalM : Nat := goal_229 &&& dom_229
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
  | 0 => 0x211118289c6a6395
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbdbf77c49cbb634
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_229 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_229 goalM u ys) : RunD dom_229 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_229 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_229.map (· &&& dom_229)).sublists.all
  (rootCheck dom_229 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_229 roots_229 goal_229 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_229

theorem low_229 : Lower dom_229 roots_229 goal_229 4 := S_229.noCircuit

def dom_230 : Nat := 0xaaaa0000aaaa
def goal_230 : Nat := 0xa8200000a82a
def roots_230 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_230
def pairsG : List (Nat × Nat) := [(9, 11), (41, 43), (7, 15), (35, 43), (33, 37), (39, 47), (9, 13), (41, 45), (9, 1), (7, 3), (39, 37), (35, 3), (7, 5), (33, 1), (9, 45), (9, 15), (35, 47), (33, 43), (41, 47), (9, 43), (7, 47), (33, 45), (35, 37), (9, 5), (41, 13), (39, 43), (7, 13), (35, 11), (33, 3), (41, 11), (7, 11), (9, 3), (39, 45), (41, 37), (33, 5), (7, 37), (39, 15), (35, 1), (39, 3), (39, 5), (41, 1), (7, 1), (9, 47), (33, 47), (33, 13), (9, 37), (35, 45), (7, 43), (35, 15), (33, 11), (41, 15), (7, 45), (35, 5), (39, 13), (41, 3), (39, 11), (41, 5), (39, 1), (33, 15), (35, 13)]
def r1sG : List Nat := [0x9, 0x29, 0x7, 0x23, 0x21, 0x27, 0x9, 0x29, 0x9, 0x7, 0x27, 0x23, 0x7, 0x21, 0x9, 0x9, 0x23, 0x21, 0x29, 0x9, 0x7, 0x21, 0x23, 0x9, 0x29, 0x27, 0x7, 0x23, 0x21, 0x29, 0x7, 0x9, 0x27, 0x29, 0x21, 0x7, 0x27, 0x23, 0x27, 0x27, 0x29, 0x7, 0x9, 0x21, 0x21, 0x9, 0x23, 0x7, 0x23, 0x21, 0x29, 0x7, 0x23, 0x27, 0x29, 0x27, 0x29, 0x27, 0x21, 0x23]
def r2sG : List Nat := [0xb, 0x2b, 0xf, 0x2b, 0x25, 0x2f, 0xd, 0x2d, 0x1, 0x3, 0x25, 0x3, 0x5, 0x1, 0x2d, 0xf, 0x2f, 0x2b, 0x2f, 0x2b, 0x2f, 0x2d, 0x25, 0x5, 0xd, 0x2b, 0xd, 0xb, 0x3, 0xb, 0xb, 0x3, 0x2d, 0x25, 0x5, 0x25, 0xf, 0x1, 0x3, 0x5, 0x1, 0x1, 0x2f, 0x2f, 0xd, 0x25, 0x2d, 0x2b, 0xf, 0xb, 0xf, 0x2d, 0x5, 0xd, 0x3, 0xb, 0x5, 0x1, 0xf, 0xd]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x70707010101, 0x90909010101, 0x212121010101]
def goalM : Nat := goal_230 &&& dom_230
def NN : Nat → Nat
  | 3 => 1
  | 4 => 123
  | 5 => 192
  | 6 => 29
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9c0c6375
  | 4, 0 => 0x773d718576037eca73c05c617397313f7347698b7067ff106fd076ea6fcb7ff1680967d7662905bd64dbbe1b5e9185bb5d22d4995c28a31b5afc30bb5a5c17715937f81257b0406157905b6c568e7aca5665f986563f4c08532a8231503a92c34e3376444c1270eb459bc50b412d7d073d1fef1a3bc4058f3804011036a5cdaf344fc9c133769b80326c71682f81f1942f0d41862e8e0fc12cad42e82c0ae6612af940cf2a9ac2de259fbb13246228142403471e1f7d9e8c15ed2c801365ea6012bdfa511270677011312b9410b092ff0fcd8d110f7441bd0d5dc7a70c9e5ae20bc00a6e0a4a1df50991bbaa05fe506e05f2a4fa041d8395012cd88c0011eebd
  | 4, 1 => 0xffa43374f65ffb5cf6401667f425cca5f1ee03e6ef6afdf0ed69fe59ea3c501de4269fd6e37f1d16db47f410da73c08ad8593ed2d7c987aad72fb772d6f6fb7ad6440c6fcfcdb0c0cd144fccca323106c8a56249c5a53519c014875dbfc93ad0be1b9bb2bdfa05a5bbbe1a4bbba261f5b8ac60afb7862572b5024bffb2b834bdb1e40137af39c857add43211ac45906caaa4ffe2aa851aed9f5ed4d39f179b9b9d63345e9c501bb49b2236119a5b9aaf97397b7d94411830932e5af891e7f73f914c2cf68eb8c5108ea3ee278d2bf65384b8626e8499e72e83b5d1198044ae557f8a6a777af28a9d77510f9c
  | 5, 0 => 0x6721e05666564d1c66142ed4653afd4464e56d81629bf6e35cee10055cba14615af70a82578a15765651fa14537884eb535de1b950df9d284fb4cdd44ec62b9f4eadb2324de7dd5c4dad00374d8d1b424ce9bcfd4ae087084869ca2744825c1544529bb54203860140e07a79408ccbf43dc68dc93cf2060d3beb0e14363637c1362008c0347e090d3425c7a7334dc70a32a5408a3246692131c0c5652f81f1942f7e2dba2dc23ac12d676fdc2ceb00402a1480a027d8f34326ad2d0b25e995432358b254230609c522a0ed821f7d9e8c1dca83d11d44eff41cf239f417618c3815ed2c80127067700e442e2f097c0fbe084d03e206f23241045b40ed0184c14d
  | 5, 1 => 0xbaa71669b9c15888b2ca7b92b10482c1aea00b49ae6b3a6dae5d199aadd43211adb44d1cac72f570a6e861c0a6cb0067a48d7fa1a3d45ca9a382d3cda2bb3141a26bcfeba1a271b3a0cd900da02c93749e73837d9bff62f59b03a93d9833805796c6ad5f9673a6a795eeab83956045ee950b463592bc047291e7f73f91dc1406904f45498ea3ee278c6ca7358bb3feb98928176087765db486cef66f86104bf685cd5a47841e65a183e3361d8019d4c97e7a32957d24ff707d196bce7aac0d0878995b107788be12773d7185747169a772a049eb7273e9ea6dbfd5176c7b86e26b8a22e26afb5d8a695837ec694c54b3691c8b47684619ca682e68bb6741c54b
  | 5, 2 => 0xff311d25fe3d52adfe1d6db8fd0ffbc0fbd16c1efb8df353f99507a8f91fca2ff7e55d3cf6eddf39f53ac47ef4a79c6ff425cca5f3e4f502f171944af13ff884ef8f5823eeb83eceee9b14aaed621f00ed5d6d2dec94dfd4ec129313eb46fa8ceb271597ea19773fe9e0a81de6f62849e2835ddee25117dbdf8b051bdc5bd2ecdbc78f92db42a784db22c28fd6faf9c0d65fce2cd5ad935ad5064f96d45905a1d3ba0315d337334bcf5abfbacdf7d8bbcd616335cb960d52cb2b0b9fcabc2027ca8c461bca6c6126ca323106c8bc52c7c8a59e14c8a56249c4e4e11fc4052081c3b5b00dc1fb4efcc07d26d4bf566cb2bccb0918bc6bf146bbbe1a4bbae06792
  | 6, 0 => 0xfbf692caf751825cf53ac47eea19773fe6f62849cd616335c189b7ecbe6668f6b9f39e8bb3022a08a7038ed8a4d1a3e2a2bb3141a29b4c4c8b2e39ca86cef66f6afb5d8a63525f395e3f371c5af70a8243c66fd8426b9e373499362532674b2f2a1480a0226f943f1dca83d1146246ba11d93a22
  | 7, 0 => 0xf9dfd4ec226f943f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x105cb03
  | 4, 0 => 0xa6a8d8e48ad551b482a8b8e482e951b49ad551a49ad518f482d55244a6d551a482a918a49ad541b4a2d551b46aad523492d59234a0e55234a0d5517484a8d8e4
  | 4, 1 => 0x82a8d8a4a6d552048aa918e4826ca0e482e551f46aad51b4a0e551b4546c70d4a6ed51b46a8ca01492d551b46aa8d8449ad59214a0d4d9449aa8d8e482e55164
  | 4, 2 => 0x6aa8b8646a6ca8246ac91824a0a8d89482d551c49cd551b46a6ca01482d5014482f96aa482ed519492a918e49ad151b4365070c46a6ca0249ad4d8f49ad55204
  | 4, 3 => 0x6aa8d8248ed551746a8ca1349ad551749ad539b4a6d551746ed4d944a0d58a34a06ca0e4a6d5194482d551a49ad529b46aa8d83472a918648aa8d8e48ced51b4
  | 4, 4 => 0x82e55174548c70249af5ab24a0ed52349ad4d94458a8d8e4a6d4d9446aa8d81482d4b94472a8d864a0ed51946cd55234a0ecd9449ae4d95494d5520496d4d944
  | 4, 5 => 0x9ae951b482e4d94484d551b4a0ed7aa4a2e552349a8ca0e46aa919349ad4d9546cd551b4a6d4d954a6d592346aa8d8049ae551b4a0d551a46a6ca13486d4d944
  | 4, 6 => 0x9a6ca0e49ad56aa46aa8d934546c70148ad4d9449ad591b48ed551b49ad4b154a6d551b482d55174365090e436507064546c70248cd4d9446ab55064a0ed51b4
  | 4, 7 => 0x98d551b49a6ca8e49ac918e482e551b482d5694476a8d81482e57aa46aa8d8548ae551b46aa8d8d4a2e551b4
  | 5, 0 => 0x82edaaf54b05aaa3661683e6aa8da80a0d4d94482d57aa36b05ab246795aaa365092b5546ca065013551b1c8022b5546d26b55498dad282d551b582d4d9628a020a3283920b5548c7ac176d55235
  | 5, 1 => 0x9b21aaa36b41aaa466d60b536508ab5546ca86582f951b1cb120b5365166b5546ca280826ca0e482d56aa36b41aaf548d40416ab552416aa8d8f582edaaa36b05aa6365160b564bcdad06aa8d995
  | 5, 2 => 0xd552304905aaa362d66b5546caacd6ac95235a0d55233cb05f3b546d60b5465082c1548cd8e59ad59aa36b4a835546d67cd6aa8dac16aa9187582bd5231cb05aaa3c6d60c06aa91ac16abd51e5
  | 5, 3 => 0x82d592328b057aa36394035548c0a416aa91a059af5aaa46b41db5546d60aa467872c16a74d9450141aaa36905aaa462168355ea8dac16aa929b582f9aaa40b05aaa360964416a6ca2d39ad551b5
  | 5, 4 => 0xa8d8e18801a9b28190035546c124172a8d95582ed51b1cb05cb5548d62416aa8dacd7cd552359b05a9b28a020aa3639004d6a8ca2537cd5523582d551b0eb05aaa360560b5549cdac16a6ca945
  | 5, 5 => 0x82f9aaa2ea01aaa360525c16aa8da8082d5520482f5ab254b360b5365560b5546ca2c17cd519456abd5230cb05f2a4c6d60b5548c82c16aa8d88582f5aa328b420aa363940353650923e6aa8d865
  | 5, 6 => 0x6aa8d8e0ca029b5548d2835546c0acd6abd523582d552936b05aaf545560b96aa8dac16aa8e9b5a0d552328b0551b1c2d67c16aa8dad082ed51b59af9aaa36b15aaa3655404d6a6ca2537cd551b5
  | 5, 7 => 0x76d551b0cb05aaf4651404b6aa8da4178d5523582f9a9b28b41aaa528d5aaf546c32809ad4d9540135ab246905aaa364166b5548cdac1548ca0e582ed51b2cb4e0b5546d4050546c72416aa8d955
  | 5, 8 => 0x82f9a9b2ab05f35648d40536aa8da4d6abd51b582a8d8e10a020b5545d20b5546c4ac17ed55235a121aaa36b05aaa2c5560b5466ca2d06aa8d9459ad551b1cb05c353651405076a8da506aa91a25
  | 5, 9 => 0x82f5aaf54b41aaa3655683564a91ad06aa949b582d4d941cb05aaf465566bb6aa8dab5546cb065910551b1cb1a0b5546d60aa365072cd6aa8d9850135aaa368020b9548d20b564a8dac16aa8d975
  | 5, 10 => 0x9b0551b1cb35aaa365960bb6a6ca2c16aa8d99501355231c905fb5546d62c16aa8dac1546ca8e582c95231cb05f35546d40456aa91a0082d4d94482f5aaa36b05aaf3651684d6aa8dad3a0d551b5
  | 5, 11 => 0x82d552836b05aaf365560b564bd1a8092d552349ad551b04a0151b1c1900466aa8da5082d4d94582e1aaa36a02835465120b55ea91acd6aa91a150105caa368d5526361960b536507ac16ab951b5
  | 6, 0 => 0x105ab2548d404882d551b50105aaa3651400082a8d8e40105aaa4c6d40416aa919450002835546d00416aa8d96500020aa4639005082d551b50002835548d004176d551b500020b5546d00416abd51b50105aaa467940416aa8d8e5
  | 6, 1 => 0x416aa919b582d57aa466d80416abd52350105f35546d400082d4d94400026b5546d00417cd5523500020b5465100417ad552350001aaa3619004d82d551b500026b5548d00416aa8d955
  | 7, 0 => 0x82d5523482d551b4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2020000020200aa000000aa00aa000000a000aa0000000000a0000000a0008a0000008a008800000088002200000022000a0000000a00000000aaaa000000008a8a0000000088aa000000000aaa000000000a0a0000000000aa00000000000a
  | 1 => 0x8800000088008080000080802a2a00002a2a222a0000222a2222000022222222000022202222000022002222000020202220000022202200000022002020000020200a0a00000a0a0a0a00000a000a0a000000000a0000000a00080800000808
  | 2 => 0xa2a20000a2a2a2a00000a2a0a2220000a222a0aa0000a0a0a0a00000a0aaa0a00000a0a0a0a00000a000a0a000002020a0200000a020a0000000a0008a8a00008a8a888a0000888a888800008888888800008800888800008080888000008880
  | 3 => 0xaaa20000aaa2aaa00000aaa0aa880000aa88aa800000aa80aa220000aa22aa220000aa20aa200000aa20aa0a0000aa0aaa0a0000aa00aa000000aa0aaa000000aa00aa000000a200aa000000a000a8a80000a8a8a8a80000a8a0a8a00000a8a0
  | 4 => 0xaaaa0000a2a2aaaa0000a2a0aaaa0000a0a0aaaa0000a020aaaa0000a000aaaa00008880aaaa00008080aaaa00002222aaaa00002220aaaa00002200aaaa00002020aaaa00000a0aaaaa00000a00aaaa000000a0aaaa00000000aaa80000aaa8
  | 5 => 0xaaaa0000aaa0aaaa0000aa22aaaa0000aa20aaaa0000aa00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5463d06b1aee1d3ebbdafd5e733e3cebbdafd5e733e3ceb358f51a632c382a882d946101624ebbdafd5e733e3cab9c2f94e511e2c402180410222010c13582418632818008a608c498d345008a608c498d345008820844101204008a608c498d34500024008088c141008820844101204000000000000000
  | 1 => 0x2a882d946101624d577d26b9efe9dbd577d26b9efe9db5463d06b1aee1d35463d06b1aee1d35463d06b1aee1d35461906312620921442502a18cc1c31442502a18cc1c3000000000000000d577d26b9efe9dbd577d26b9efe9dbd5759263967289a1442502a18cc1c3811402008410808
  | 2 => 0x7eebfdff7bef7f73eca7dbe79cd7e75463d06b1aee1d3ebbdafd5e733e3c2a882d9461016242a882d9461016242a000d1020004202a000d102000420000000000000000000000000000000fffffffffffffffebbdafd5e733e3cab9c2f94e511e2cab140f10a410c28ab9c2f94e511e2c2a882d946101624
  | 3 => 0x7eebfdff7bef7f73eca7dbe79cd7e7bfde7fbefdddfef3eca7dbe79cd7e75463d06b1aee1d35463d06b1aee1d31442502a18cc1c3d577d26b9efe9dbd577d26b9efe9db1442502a18cc1c31442502a18cc1c31442502a18cc1c3144010221040082ab9c2f94e511e2cab9c2f94e511e2c2a882d946101624
  | 4 => 0xfffffffffffffffffffffffffffffffffdbff7f773ebeff759f73b672cbaff759f73b672cbafffdbff7f773ebefffdbff7f773ebeff77df7bbefedfbff77df7bbefedfbff77df7bbefedfbff759f73b672cbaff77df7bbefedfbff77df7bbefedfbfffdbff7f773ebeff759f73b672cbabfde7fbefdddfef
  | 5 => 0xfffffffffffffffff77df7bbefedfbff77df7bbefedfbff77df7bbefedfb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x20003200000210035023ee90c03f10110208e00c01410000200a00400410110208e00c01410240036090002b00040004090000a0031023ae00c03510240036090002b00ff713f4fd80bb456c70370f800ab057d703f4f880bb053d203e4f8803b012c20360f8002b0135003e490803b00240036090002b00
  | 1 => 0x4878c106a1f802f4050c1000158024bfaf3efffea7fdbb7873ef95e07fd0b3873af05e075d0938708f05e054d0828700b056044d0938708f05e054d0938708f05e054d08285001052040c0938708f05e054d02c28360fa0a2b0b08280006a0a000b0008000020a000a08280006a0a000b0c28040fa0a0a0b
  | 2 => 0xf3d7fbf05f5f5f4d3d7c9f05f5d4f4f3d7fbf05f5f5f4d3d7c9f05f5d4f4f7d7fff95f5fff4d3d7c9f05f5d4f4c2d7c1b0575c4f49387c8f05f554f0d3d7c9f05f5d4f4c2d5c110535c0e46c78f70fa1fab2f6c78f70fa1fab2f4c78c50fa1f8a2f4878c106a1f802f4058c10021f802e4878c106a1f802f
  | 3 => 0xfbfffbf6ffff5ffdbffc9f6fffd4ffcefdc51ff3fcaefcafdc116f3fc0effbfffbf6ffff5ffdbffc9f6fffd4ffdbffc9f6fffd4ffeefdf71ff3febefcafdc116f3fc0efeefdf71ff3febefcafdc116f3fc0efc2ddc11073fc0eec2ddc11073fc0eedfffcdfffffdeffdbffc9f6fffd4ffdbffc9f6fffd4ff
  | 4 => 0xf3dffbf07fff5fed3dfc9f07ffd4fed3dfc9f07ffd4fed3dfc9f07ffd4fec2dfc1b077fc4fe48fec1b6a7fc4bf40dec1b027fc4beb38ffaf07ff75fa938fc8f07ff54fa828fc0b077f44fa938fc8f07ff54fa2caef6bfa7f6fbb08aec0b6a7f44bb118ec8f02ff54ba008ec0b027f44badfffcdfffffdeff
  | 5 => 0xdbffc9f6fffd4fffbfffbf6ffff5ffdbffc9f6fffd4ffcaffc1b6f7fc4ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840c00061020001840400051030001440800041030001040800041010000840c00021020000840400000040000000c0000002000000040000000
  | 1 => 0x613480c18022030213480c080a20202018808008d1030013440c00491030012440800491010012040c000e1030002840c000a102000284040009102
  | 2 => 0x5103880d44082031223480c484d2031112080c40492030e02880c38062030e00880c30492020a23480c284d2030a01880c28062020a00880c188d203
  | 3 => 0x34449203d112080f400a203d001880e440e2038d02080e3402203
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
  | 4 => 117
  | 5 => 196
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9aca86279a080c839784c80a963bae11901ca15c8d0e35608bb3feb98a3abc3f854472be842bde958429c60b82c43a9f811b88397d196bce7b567ff67af3147a78995b107788be1276cf15807687dc4875fe63e775f3392774be44e46c3f488e6afb5d8a695837ec66142ed465eee61f65e963536418b33c5af70a825489ac7b533e67e4518f90e450099bbd4ef8febf4eadb232426b9e374220d0f33f79a8843b88f3e937c2c7da3601c66835b1536733afea4d32674b2f300d91c52ec91f492d676fdc226f943f1f9eeb8a1e0d41c41c469482197fb5d714902fc71334463c110dfa630ab29e990983149906f23241037b270e011ea10f00e5df4400e22817
  | 4, 1 => 0xfc3484fbfb8df353fb5644ddfb28740af9dfd4ecf99507a8f6eddf39f49425cff11760a9eff6f4b1ed5d6d2dea2e3afee9e0a81de91e60d0e6f62849e222df46e101fc57dc563c7bd88ee1bcd85268c4d5817879d43fc804d2fe3400d280ab77d1054855cf3932a3cd616335cb960d52c887a156c43b74fcc1ac90cac1968fcabe6668f6ba3ca4ecb9b07487b99cf970b892d7c4b6cfebecb3022a08b2ca7b92ae9ff81fae673c27acf1b926a9ab478ca8f33d9ba4d1a3e2a3dd299aa382d3cda1a271b3a162cf499d4e04379d1575c69b595713
  | 5, 0 => 0x50099bbd4ef8febf4edd02294be1aa544a8634544a60b065495feac349549e5b470f744a453015c44435507c43c66fd842fa638f426b9e3740420a903fb639e53f89e48f3c0f5f443ac29fe6379624a1364e762e34993625332de21532674b2f300d91c52e2bd81e2df5cbb72ae8c59829abc760289b2a6226366c4c253498e624394684226f943f21d0f11221cabb60216dc62d1f7737a81f5c2f3a1d6ad2bf1cb9b11a1bc2dc621bc0cf931b36b0851aebe34117926d8e16558be6146246ba11d93a22116973250df9c1bf0dbeb6db0c7b43570c0976d20b9608540ab29e990a15813709b6a9ce09afbd68093106120871c08406d662e905e3b6e2027f67d6
  | 5, 1 => 0x9d6890ec9d1f859e9cbcf1e29bd9d57c9960ccbf95e8e9f0943b49c5940e878193f0e6f693dc31f39344d6029235036791c3ec1c900318718ca455ab8c8928938c5239238b9d07628b2e39ca8b2374138a726ab589386410875678bf83d3cbd881a15134809e0b457e73cf857c4de61b7b449d567af3147a7a2b71ee783dd0ba77d97aee74e76005734a162971c7e2246fa3c1046f9f339d6f657dee6e4a3ad66de3e7546d5eec306cc50fcf6af902416a2c451f69a5441467fe76ca63525f39629e7a776293b4c0603e14885f6dc6fe5ee155315e3f371c5db3a7115b8ea64e57aa0e1356bb977156830e975489ac7b523b86b3521c4db5512ae9b55013f4b2
  | 5, 2 => 0xfa112e2ff9dfd4ecf4d51596f4627aa1f3ad468cf27b14cef16fc850ef6f59a2eed1cce5e9497acfe5e631d6e5b46edce4e0eb17e3eb8404e396bf8fe1cfd6a1de3a1812dd53f78fdc38df47dadc1ff0d8e8dac4d8e1fce2d6b22763d5817879d5446825d5301ef6d382d1f3d341accbd2fe3400d0900adccf559de9ca349433c887a156c6ff98d0c52bcbeec382d3c0c189b7ecc1475adcbfe5f739bf5415b0be6668f6bd57ed97bd567283bbd49555ba53ab6fb892d7c4b5aa58bfb3ecf0eeb3cc1399b3022a08b24c609db0523d8fadd00ed9aca05fa3abde2884aa954b83aa4f5867a9f09676a97b2979a92dca98a7038ed8a4f4dc83a4d1a3e2a29b4c4c
  | 5, 3 => 0xff4933f0fe895a83fbf692cafb649bb5
  | 6, 0 => 0xf9dfd4ecedc5cc93e9497acfe56a026cd8e1fce28ca455ab8a726ab57e73cf8571c7e22464149658493822d13ac29fe636de07ab17b24b3d16558be60c0976d2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1b88500dab500418549b6e571b10018508685fb456dbc33705d28b1314d39600819a18114721c98188e18622359c146
  | 4, 1 => 0x117051831606c512458011ec84192086229ac16dd03120400f1821061a715202f70666e176186886
  | 5, 0 => 0x48e18040500504e4853931861865466c62da18e48048e10214704270518119618114018a14618e19a34604e180146141
  | 5, 1 => 0x6c14051465821400864821861401855012c61826455c100420604600504504414600218518148570f18105b18e7176c1
  | 5, 2 => 0x4300e14114039315604201614139b00624611c18448e0050521846061403c504670604110638235214618e10618964c
  | 5, 3 => 0x34b1cd
  | 6, 0 => 0xc2042186082182081042182
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_162 roots_162 4 s ws hint
  | 1 => checkCutEntry dom_201 roots_201 5 s ws hint
  | 2 => checkCutEntry dom_224 roots_224 6 s ws hint
  | 3 => checkCutEntry dom_225 roots_225 7 s ws hint
  | 4 => checkCutEntry dom_229 roots_229 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_230 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_162 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_201 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_229 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_230 goalM u ys) : RunD dom_230 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_230 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 123 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 123 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120)))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 192 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 29 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 29 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_230.map (· &&& dom_230)).sublists.all
  (rootCheck dom_230 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_230 roots_230 goal_230 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_230

theorem low_230 : Lower dom_230 roots_230 goal_230 8 := S_230.noCircuit

def dom_231 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_231 : Nat := 0xaaaaa820aaaaa82a
def roots_231 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_231 : Lower dom_231 roots_231 goal_231 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000, 7, 23)] (by decide +kernel) (by decide +kernel) low_230

def dom_234 : Nat := 0xaaaaaaaa
def goal_234 : Nat := 0xaaaaa82a
def roots_234 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_234 : Lower dom_234 roots_234 goal_234 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000, 7, 23)] (by decide +kernel) (by decide +kernel) low_224

def dom_239 : Nat := 0xaaaaaaaa00000000
def goal_239 : Nat := 0xaaaaa82000000000
def roots_239 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_239 : Lower dom_239 roots_239 goal_239 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa000000000000, 33, 49)] (by decide +kernel) (by decide +kernel) low_229

def dom_240 : Nat := 0xffffffffffffffff
def goal_240 : Nat := 0xfafaf870fafff87f
def roots_240 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_240 : Lower dom_240 roots_240 goal_240 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 6, 7)] (by decide +kernel) (by decide +kernel) low_231

def dom_319 : Nat := 0xc0c00000c0c
def goal_319 : Nat := 0x8000000080c
def roots_319 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_319
def pairsG : List (Nat × Nat) := [(10, 11), (42, 43), (35, 43), (10, 2), (34, 2), (35, 3), (34, 43), (10, 43), (35, 11), (42, 11), (10, 3), (34, 3), (35, 2), (42, 2), (34, 11), (42, 3)]
def r1sG : List Nat := [0xa, 0x2a, 0x23, 0xa, 0x22, 0x23, 0x22, 0xa, 0x23, 0x2a, 0xa, 0x22, 0x23, 0x2a, 0x22, 0x2a]
def r2sG : List Nat := [0xb, 0x2b, 0x2b, 0x2, 0x2, 0x3, 0x2b, 0x2b, 0xb, 0xb, 0x3, 0x3, 0x2, 0x2, 0xb, 0x3]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xa0a0a020202, 0x222222020202, 0x232323020202]
def goalM : Nat := goal_319 &&& dom_319
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb1e229df93d4bff4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000000c0000000c008080000080840400000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfb76a68b1124eedb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc643c7cfe73018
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

def dom_363 : Nat := 0xcc000000cc
def goal_363 : Nat := 0x400000004c
def roots_363 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_363
def pairsG : List (Nat × Nat) := [(34, 38), (34, 2), (7, 3), (7, 6), (35, 3), (39, 38), (34, 6), (35, 38), (7, 38), (34, 3), (39, 3), (35, 2), (7, 2), (39, 6), (35, 6), (39, 2)]
def r1sG : List Nat := [0x22, 0x22, 0x7, 0x7, 0x23, 0x27, 0x22, 0x23, 0x7, 0x22, 0x27, 0x23, 0x7, 0x27, 0x23, 0x27]
def r2sG : List Nat := [0x26, 0x2, 0x3, 0x6, 0x3, 0x26, 0x6, 0x26, 0x26, 0x3, 0x3, 0x2, 0x2, 0x6, 0x6, 0x2]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x70707020202, 0x222222020202, 0x232323020202]
def goalM : Nat := goal_363 &&& dom_363
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf55d71f3c1d88739b27a08dcb1abef8098b90556188c8205
  | 4, 0 => 0xb1abef80
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3d87ab3d51eb0ec07a13
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000c0cc00000000c0000000c08800000088800000008044000000440c0000000c00000000cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffeef3b52cfdbcb52c02434ad3110c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61e901a161e906140000f9eb9e16fe5e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_363 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_363 goalM u ys) : RunD dom_363 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_363 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_363.map (· &&& dom_363)).sublists.all
  (rootCheck dom_363 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_363 roots_363 goal_363 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_363

theorem low_363 : Lower dom_363 roots_363 goal_363 5 := S_363.noCircuit

def dom_364 : Nat := 0xcc00cc00cc00cc
def goal_364 : Nat := 0xc8004000cc004c
def roots_364 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_364 : Lower dom_364 roots_364 goal_364 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc0000, 7, 23)] (by decide +kernel) (by decide +kernel) low_363

def dom_373 : Nat := 0xcc00cc00000000
def goal_373 : Nat := 0xc8004000000000
def roots_373 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_373
def pairsG : List (Nat × Nat) := [(50, 54), (50, 51), (35, 51), (34, 38), (39, 55), (39, 38), (35, 55), (34, 54), (50, 55), (34, 51), (35, 38), (50, 38), (39, 54), (39, 51), (34, 55), (35, 54)]
def r1sG : List Nat := [0x32, 0x32, 0x23, 0x22, 0x27, 0x27, 0x23, 0x22, 0x32, 0x22, 0x23, 0x32, 0x27, 0x27, 0x22, 0x23]
def r2sG : List Nat := [0x36, 0x33, 0x33, 0x26, 0x37, 0x26, 0x37, 0x36, 0x37, 0x33, 0x26, 0x26, 0x36, 0x33, 0x37, 0x36]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727262626]
def goalM : Nat := goal_373 &&& dom_373
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4bae933741145c6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000c000c0000000008800880000000044004400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9033030b4744b8b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3d7ddf963569ca9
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_373 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_373 goalM u ys) : RunD dom_373 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_373 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_373.map (· &&& dom_373)).sublists.all
  (rootCheck dom_373 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_373 roots_373 goal_373 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_373

theorem low_373 : Lower dom_373 roots_373 goal_373 4 := S_373.noCircuit

def dom_374 : Nat := 0xcc00cc00cc00cc
def goal_374 : Nat := 0xc8004000cc004c
def roots_374 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_374
def pairsG : List (Nat × Nat) := [(50, 54), (50, 51), (35, 51), (34, 38), (39, 55), (7, 23), (50, 18), (34, 2), (7, 3), (7, 6), (35, 3), (39, 38), (35, 55), (34, 54), (50, 55), (34, 51), (7, 55), (35, 19), (34, 18), (50, 19), (7, 22), (34, 6), (35, 38), (50, 38), (39, 23), (7, 38), (34, 3), (39, 54), (7, 19), (39, 51), (50, 22), (39, 3), (35, 2), (50, 2), (7, 2), (39, 6), (34, 55), (50, 23), (35, 23), (34, 19), (35, 54), (7, 51), (7, 54), (34, 22), (35, 18), (50, 6), (39, 22), (35, 6), (39, 19), (50, 3), (7, 18), (39, 2), (34, 23), (35, 22), (39, 18)]
def r1sG : List Nat := [0x32, 0x32, 0x23, 0x22, 0x27, 0x7, 0x32, 0x22, 0x7, 0x7, 0x23, 0x27, 0x23, 0x22, 0x32, 0x22, 0x7, 0x23, 0x22, 0x32, 0x7, 0x22, 0x23, 0x32, 0x27, 0x7, 0x22, 0x27, 0x7, 0x27, 0x32, 0x27, 0x23, 0x32, 0x7, 0x27, 0x22, 0x32, 0x23, 0x22, 0x23, 0x7, 0x7, 0x22, 0x23, 0x32, 0x27, 0x23, 0x27, 0x32, 0x7, 0x27, 0x22, 0x23, 0x27]
def r2sG : List Nat := [0x36, 0x33, 0x33, 0x26, 0x37, 0x17, 0x12, 0x2, 0x3, 0x6, 0x3, 0x26, 0x37, 0x36, 0x37, 0x33, 0x37, 0x13, 0x12, 0x13, 0x16, 0x6, 0x26, 0x26, 0x17, 0x26, 0x3, 0x36, 0x13, 0x33, 0x16, 0x3, 0x2, 0x2, 0x2, 0x6, 0x37, 0x17, 0x17, 0x13, 0x36, 0x33, 0x36, 0x16, 0x12, 0x6, 0x16, 0x6, 0x13, 0x3, 0x12, 0x2, 0x17, 0x16, 0x12]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x70707020202, 0x222222020202, 0x232323020202]
def goalM : Nat := goal_374 &&& dom_374
def NN : Nat → Nat
  | 4 => 36
  | 5 => 27
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfcaadd03f3fc218ef2c41bded873eb2bcf312abbc79d2243b30ac47eb2108082a8d38817a726ec4ea2267305a028d1a99d21f5a69c27b1aa9a8cd71792d036a98a4002d1897c56b783a9c4438189949971c2156a690098295cfd3ace5b26a0d042a8b3693535e59025ae2309212ad81d1d474cbe19fc909813c674300b42094508aceab60814e1bf04c95f57020ecc0f
  | 5, 0 => 0xfe7852c1d5cdb3a9c02f9debbebc56efb7c0ca06b5acd9cdb30ac47eb2108082ac555ecca92de6e0a028d1a99d2eec669b0ebcbc9992931b90aff97987aae44266d3247d508e29794b1eb4684801a3963ea67aa03535e5902f83b62f2df969af2566f5eb1cb7f829135d4ff2
  | 6, 0 => 0x4b1eb46832a0c701
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xab4a14ed5e94d61e84d59ea4d59ed4d55454ebd434abd444ac1ea4ee1ea47a8614aa8a44abda44c3d414ac1ed4d55e94
  | 4, 1 => 0xd622f4ed1ea4d61ea4ed5ea4d28a34d564d4d3d424abd414d61454ed5454d61ed4ed5464aa8a14d5dea4ed5a54ed66d4
  | 4, 2 => 0xabd404dd5ea4ab4a44d55e74
  | 5, 0 => 0xd55ed2aeab37b541dabda9aabdcd5055ed0a6b357a97baabd4a0d55ea4d562f52eaaf50541aaa8a9aac5ed5d55ed62fb557a941aab4a9aabdaa5
  | 5, 1 => 0x6b157a97557a90bcd55ea5069ea1a6aaf6ad7557a8aa0d61ea4076af526aaf5197557b94a0abd414
  | 6, 0 => 0xd55ea4d55ed4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000c000c0c000c00000000088008800880088880088000000008000800080008044004400440044440044004000404400440000000044004000440040400040004000400c000c000c000c0c000c000000000000cc000000cc0000880000008800000000cc00cc000000000c000c
  | 1 => 0xcc00cc00cc0000cc00cc00c000c0cc00cc00440044cc00cc00400040cc00cc00000000cc00c000cc00c0cc004400cc0044cc004400cc0000cc004000cc0040cc000000cc0000cc000000c00000c800c800c800c8c800c800c000c0c400c400c400c4c000c000cc00cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9a8c1976221661250022a40020436eba6dda98f9a69d149a9421c149a8c197622166048a2c912b3832c91459225670659228b244ace0cb044044811080860000000000000195cf9a2777a67b2b9f344eef4cffbbfbb7eef7f79b75d36ed4c7cd0203020908819000000000000000
  | 1 => 0x1efe7efb7bbf37fffffffffffffffbf9fbedeefcdff7f3f7dbddf9bfefe7efb7bbf37e7b3177dcca5b99228b244ace0cb2451648959c1960880890221010c110112044202182202240884043dbae9b76a63e69b75d36ed4c7cd2fb75f7fdef5fdcd460cbb110b30
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61daf097e2f4720014402b05e064981785a85ea9b0002102001d0162000e00202a061b3f43d2bd0ab2507684257815048005000ac02809c9fa1095e8549283b4212bc0a82678943da0742e30002002000800615401f0dc01f1008000210001403ffc77ea9f03f04f1087940e05c0
  | 1 => 0x1d57fc1ef7fe1fd877bc35f8fd1fecff1f6af5fadf41de30d5e3f43e001c40ab07e07fafffc3dfffd3ffdffff7bfffaffeabfe0f7bff0ffd7ffe1efffe9ffaaff83c8ff83bb04f706911f03767dff1fff7fe7ec3bde1afc7e8ffe7ebfa5fabd7cfffdffdfff7ff9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x4d101922003840450808a1000c202184002080021010420000008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 31 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 31 0 = true)
def wireS (i : Nat) := if i < 31 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 31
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
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb4886c9e42cef9cde6b2edadb7e3427cc838001c650bd28bebc56efba347db1af1f34dca63e69889992931b90559ab08ff7502787aae442619093e860ab56294b1eb4683547e6fe345aca3b32a0c7011cb7f82911a34c840d3035a2
  | 5, 0 => 0xf1abf7cbdd2f0abbd671c875c4b11d54c2e6f103bdf3db0ea63e69889341c969777962c04e55371638103c1235d0b83d32a0c70126288d3912fab91d0ce908840a29e532
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x82b28230b9c63a63425173b
  | 5, 0 => 0x3300003002212003
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_363 roots_363 5 s ws hint
  | 1 => checkCutEntry dom_364 roots_364 6 s ws hint
  | 2 => checkCutEntry dom_373 roots_373 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_374 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_363 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_364 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_373 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_374 goalM u ys) : RunD dom_374 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_374 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 27 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 27 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_374.map (· &&& dom_374)).sublists.all
  (rootCheck dom_374 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_374 roots_374 goal_374 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_374

theorem low_374 : Lower dom_374 roots_374 goal_374 7 := S_374.noCircuit

def dom_391 : Nat := 0xcccc
def goal_391 : Nat := 0xc84c
def roots_391 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_391
def pairsG : List (Nat × Nat) := [(10, 14), (10, 11), (7, 15), (10, 2), (7, 3), (7, 6), (10, 15), (10, 6), (10, 3), (7, 11), (7, 14), (7, 2)]
def r1sG : List Nat := [0xa, 0xa, 0x7, 0xa, 0x7, 0x7, 0xa, 0xa, 0xa, 0x7, 0x7, 0x7]
def r2sG : List Nat := [0xe, 0xb, 0xf, 0x2, 0x3, 0x6, 0xf, 0x6, 0x3, 0xb, 0xe, 0x2]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x70707020202, 0xa0a0a020202, 0x70707030303]
def goalM : Nat := goal_391 &&& dom_391
def NN : Nat → Nat
  | 3 => 19
  | 4 => 28
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe950206dbc55948eba9e54ebab197f47984b74d183c027727db5d5b8735fc6c56f64756e6a78821c677c1b123fd927313e21e78e36e95cc82e9d11ea2aee7f2625ad47811548d9000c590e97
  | 4, 0 => 0xcee975e8ce78dfafce31b6a0ab197f47a8adc4d499b79f128af3685a8835b31f5ee8fabf5b7e78ea4b65e3454af54d0c4aae23fd44c403b33fd927313a14276036e95cc82e9d11ea26df1fd625ad4781252a32311e92d4f81d3b31b51766c56615a30a8f0f0fbf150e76fafd061ff4ac
  | 5, 0 => 0x2e9d11ea25ad478115a30a8f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xa1887448ce9339d5c93a3dc74890eee31d92234900746a4dc901d1243a49274724d4921b9493
  | 3, 1 => 0x149a0cc401d1a63
  | 4, 0 => 0xa38c04a2d244024803a41c94039203051243724c04051c93d51c64a24c44c51c94a31244a39264a24814a39894a39214
  | 4, 1 => 0xa39284a4dc94a39204050c43d51c94c51c64a39864a39224cd1c64a38c54a39064a4dc64
  | 5, 0 => 0x51243051c93a39264
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc444c0c0c080c0008c8c8c00888880804c4c444444000c0c0c080c00080800cc
  | 1 => 0xccc0cc88cc44cc40cc0ccc08cc00c8c8c8c0c888c4c4
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1cbe34e34000fff1cbe34e341cb1cb1cb1cb1cb1cb000e34
  | 1 => 0xffffff1cb1cb1cb1cb1cbe34e34e34fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xced4e5445445b5e246356044fbbca9401b1a3122023129b8
  | 1 => 0x6e7757eef6e7f5f7576477f76e7757ced
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 27 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 27 0 = true)
def wireS (i : Nat) := if i < 27 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 27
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_391 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_391 == dom_391) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_391 goalM u ys) : RunD dom_391 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_391 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 19 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_24)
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
def RootG (s : Nat) := ((roots_391.map (· &&& dom_391)).sublists.all
  (rootCheck dom_391 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_391 roots_391 goal_391 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_391

theorem low_391 : Lower dom_391 roots_391 goal_391 6 := S_391.noCircuit

def dom_392 : Nat := 0xcccc0000cccc
def goal_392 : Nat := 0xc8400000c84c
def roots_392 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_392 : Lower dom_392 roots_392 goal_392 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_391

def dom_396 : Nat := 0xcccc00000000
def goal_396 : Nat := 0xc84000000000
def roots_396 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_396
def pairsG : List (Nat × Nat) := [(42, 46), (34, 38), (42, 43), (35, 43), (39, 47), (39, 38), (34, 46), (35, 47), (42, 47), (34, 43), (39, 43), (35, 38), (42, 38), (39, 46), (34, 47), (35, 46)]
def r1sG : List Nat := [0x2a, 0x22, 0x2a, 0x23, 0x27, 0x27, 0x22, 0x23, 0x2a, 0x22, 0x27, 0x23, 0x2a, 0x27, 0x22, 0x23]
def r2sG : List Nat := [0x2e, 0x26, 0x2b, 0x2b, 0x2f, 0x26, 0x2e, 0x2f, 0x2f, 0x2b, 0x2b, 0x26, 0x26, 0x2e, 0x2f, 0x2e]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727262626]
def goalM : Nat := goal_396 &&& dom_396
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcee0398ea5a9a747
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc0000000000c0c000000000888800000000444400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x11052430acb85347
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7ddf9f3479cb863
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

def dom_397 : Nat := 0xcccc0000cccc
def goal_397 : Nat := 0xc8400000c84c
def roots_397 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_397
def pairsG : List (Nat × Nat) := [(10, 14), (42, 46), (10, 11), (34, 38), (42, 43), (7, 15), (35, 43), (39, 47), (10, 2), (34, 2), (7, 3), (7, 6), (35, 3), (39, 38), (10, 46), (34, 46), (35, 47), (10, 15), (42, 47), (34, 43), (10, 43), (7, 47), (42, 14), (39, 43), (34, 6), (35, 38), (35, 11), (10, 6), (42, 38), (42, 11), (39, 46), (10, 3), (7, 11), (7, 38), (34, 3), (7, 14), (39, 15), (39, 3), (35, 2), (42, 2), (7, 2), (39, 6), (10, 47), (34, 47), (34, 14), (35, 46), (10, 38), (42, 15), (7, 43), (35, 15), (34, 11), (7, 46), (42, 6), (35, 6), (39, 14), (42, 3), (39, 11), (39, 2), (34, 15), (35, 14)]
def r1sG : List Nat := [0xa, 0x2a, 0xa, 0x22, 0x2a, 0x7, 0x23, 0x27, 0xa, 0x22, 0x7, 0x7, 0x23, 0x27, 0xa, 0x22, 0x23, 0xa, 0x2a, 0x22, 0xa, 0x7, 0x2a, 0x27, 0x22, 0x23, 0x23, 0xa, 0x2a, 0x2a, 0x27, 0xa, 0x7, 0x7, 0x22, 0x7, 0x27, 0x27, 0x23, 0x2a, 0x7, 0x27, 0xa, 0x22, 0x22, 0x23, 0xa, 0x2a, 0x7, 0x23, 0x22, 0x7, 0x2a, 0x23, 0x27, 0x2a, 0x27, 0x27, 0x22, 0x23]
def r2sG : List Nat := [0xe, 0x2e, 0xb, 0x26, 0x2b, 0xf, 0x2b, 0x2f, 0x2, 0x2, 0x3, 0x6, 0x3, 0x26, 0x2e, 0x2e, 0x2f, 0xf, 0x2f, 0x2b, 0x2b, 0x2f, 0xe, 0x2b, 0x6, 0x26, 0xb, 0x6, 0x26, 0xb, 0x2e, 0x3, 0xb, 0x26, 0x3, 0xe, 0xf, 0x3, 0x2, 0x2, 0x2, 0x6, 0x2f, 0x2f, 0xe, 0x2e, 0x26, 0xf, 0x2b, 0xf, 0xb, 0x2e, 0x6, 0x6, 0xe, 0x3, 0xb, 0x2, 0xf, 0xe]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x70707020202, 0xa0a0a020202, 0x222222020202]
def goalM : Nat := goal_397 &&& dom_397
def NN : Nat → Nat
  | 3 => 1
  | 4 => 123
  | 5 => 192
  | 6 => 29
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3449e2af
  | 4, 0 => 0x84aebaf3826ec905817764947cf8312d7c37003f7c056e9a7b76fb3079a7a4aa7923c66573b4f0ef6faa60eb6d2fcfd96a603d6068a8e371668ce5b3654526fc628b602862671bf361f9a2a961b719aa6124b00a6062f9a160324eea5c5daf3952b18c4d4c1816b8412db6044043788e3d6864e13c0789fb3b91c2943ae439ec382a731833c03da93397300e33918f9b32f10e2132c23d6f320bfdce2965373c28bad8492729139e26bd1371265d6f6f22f89b2722da4a0320518d40203c293f1d0066a01c7f59c819cfcef9170783cb1310bdbd128216090e9b62ac0c6133a50bbe84ed09fed32f09649ad10919c0780748c33a0622917d04d157c703fc6528
  | 4, 1 => 0xff356457fab4c3a8f8521df6f4fe97ecf36d69d4f090eecbf012b4efef2951c8ed2d1301ea68e69ce76811f6e74a2754e2b6a34ce25e05ffe02216fce01567a5dba01773db7c144cd955e7f7d64c1147d48ee726d27fba8dd18dfccad0fe3db4d00e4677cd0060bfcc3cec5ac28695d0c22e7c30c03acf52bf8f66d5bcd5a001bc1cfb8ab8a239afb3c481e4b0f99a42b047ff8bafde7df3af590777ad20105baa3d35bba7b7dab2a6e2e8e1a657c083a38333f8a1256781a0dedf509c1ecbb397d64d0a9787feff9594522195319e8d94179f2f91767e598caf19278c5d96db8c3917748b3d4f9a8886d3e4
  | 5, 0 => 0x4dc817ac4c2882a54b8c43b845b6f7be456861594503e3ba3d2b7a303b4ec5233af9ffed3ae439ec39a5e6f237d59627367e32d936034aa535b2d1b3357243f23489b6df33c67046327dfa783229840b3214664431b732082c71386729173643284e7dca280b0f1c27113c292608927e22b698f322a4a38e22424067213eccb9206c9f0e1de688631ca64cf71bcfce751ac1e42819cfcef919a80fd9190a760718f32ae01841c26b1783678d16ee9e7015ca849112bbe0cc11cb1ba6109f99be103dbcbb0f36bb2f0d1fed5c0c8a12c30c1e61a50bbbf9670b0c5482090fbde007cdd7e70765809d06f3e64905d232260436b5db0373ca70029e34ce0157f2d9
  | 5, 1 => 0xaccb336aab6ca51eaa96269ca9fb57aea563cd9aa41b89d6a31c27929cee0eb99ba37f15997004a6985605489772d7dd95e3ac0b94e8e9a491f75c2991e72f9e91d3c4e28fdb84928dfbbc7e8d220ee88a9ab1d38960d5ba889550f086e9d575866d361783c91e558296fa597fb561497ccd566d79a7a4aa78ead76d76ceffd67632c0e970fd01e46faa60eb6ee507f96e1cd7ef6dbe85496bc2df886b3d2eda6aba616f6985d316668ce5b3663808c26412625d61f9a2a96124b00a609c1552605883335ffae5055e160c455c5daf395b8f1f8359ddaafc57f07d2857b2ddd15717b598564d53a752b18c4d51b7b95a50c5b0ab5095b4b64f0127794e445a3c
  | 5, 2 => 0xfbfa5642fa1d19a5f9b04de6f9482706f79bc336f5c621ddf4fe97ecf4812635f396fa02f34a0db8f3400b32f259e96ff203b5aaf1ffcfc6ef51831cef1fa70bec681861ec65e037ebeacfd0eaeeffd3e9d284b7e7d76a4ae5a56030e2c3322ae1e39592e1bb5322e003fa84dfd83fc1ded1baf5dd49045ed8cd4d3fd613224fd53ca3cdd4d5b55bd314e531d19ba562d0745923cf768078ced702cecbeeeb61cbeabcd3cbaf0be9ca581abbc90dbad8c8a39087c5ca5d8cc4c59a75c36ba887bf8f66d5bd5a99ccbcc5eb91b8a239afb802e7fdb705f5deb668d944b55d7d53b2a2872db1f345f5b1d43f66aff7a034afd9d72faf61c7e1aef030c7acda3f2c
  | 6, 0 => 0xfe70b912f6984f88ef1fa70beb240760e177e474dc1178e6d613224fc47929dac13aad3fbf3f077eafd9d72faf9a20daadedfb8dab6ca51ea1443fa2853359fe7632c0e96946ac87663808c2609c15525922a12442cdab1235f59821291736432851dd5122f2a86e15ca84910c1e61a50a028a0e
  | 7, 0 => 0x6946ac873ea02f56
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x105cb03
  | 4, 0 => 0x9ad591b4546c7014a0ed51b482d501449ad55174a06ca0e492d592349ad541b4a6d4d95496d4d94482a8b8e46a8ca1346aa8b864a6d4d9449a6ca8e48aa8d8e4
  | 4, 1 => 0x82e551746a6ca1349ae4d95482e951b49ad56aa48ae551b492d551b484d551b49ad551a46ab55064a6d55204a0d551746cd551b49cd551b482ed51946aa8d834
  | 4, 2 => 0x8ed55174a6a8d8e49ad4d95482a918a48ad551b4a0ecd944365090e49ad4d944826ca0e46ed4d9446a6ca8248cd4d9446aa8d804a0d551a46a6ca02482e551b4
  | 4, 3 => 0x82d551c4a0ed7aa482e4d9449ad5520482d551a4365070c49af5ab246aa8d814546c70d482e551f4a0d4d944548c702476a8d8149ad5921482d551748ed551b4
  | 4, 4 => 0x9ad518f482e57aa49ad529b458a8d8e4a6d59234546c7024a2e552346a8ca0149ac918e49ad539b46aad523482e5516482a8d8a494d5520482d552446aa8d844
  | 4, 5 => 0x6aa91934a2e551b46a6ca014a6d551b4a6d551746aad51b49aa8d8e49ad4b15472a91864a6ed51b498d551b4a0a8d89482d4b94492a918e48ad4d944a0d58a34
  | 4, 6 => 0x6aa8d85486d4d9449ad151b4a0ed51949ae951b472a8d864a6d519448aa918e46aa8d8d49a8ca0e4a6d551a46ac918249ad4d8f4a0e5523482d5694484a8d8e4
  | 4, 7 => 0x9a6ca0e4a0e551b46cd552346aa8d82436507064a2d551b482f96aa4a0ed52346aa8d9348ced51b49ae551b4
  | 5, 0 => 0x105caa46905aa3284166b5546ca2c16aa8d885010551b1c905aaa362560be6a8ca2c1546ca8e5a105a9b28a024b5548d1aaa365432c16a6cb145a735aaa36b0551b28396835548cdab5546ca065
  | 5, 1 => 0xa0d551b28b05aaa361d60b55e6ca2c16a6ca0f5a6f9aaa46a0283b546d22416a6ca2c176a8d8e5a0d55233cb05aaa366169d06aa8dabb6aa8d8650135aaa36935aaa365560b5546c0ac16aa941b5
  | 5, 2 => 0x82f5aaf54b05aaa366560b86a6ca2cd6acd51b582d4d9422a026b5465120b96aa91a80a0d551b482d4e9b28a020a32839283554a51ad06aa8d9559aedaaa36b05aa6365160b55e6caac16ac951b5
  | 5, 3 => 0x9af5aaa46ad57aa461960bb6aa91ac17ca931b5a6f9aaa36a02835465120b5648ca2c17cd4d9559ad552342a020b9546d26b5546c12c172a8d9550115aaa46941db5546d60be6a6ca280546c70c4
  | 5, 4 => 0x82d59233cad551b2c1962b5546caa809ad4d9449705aaa36b0551b1c2d66b55ea91ad382d551b582e5aaa36b05f3554814041365072506aa949b59b0551b1ca01a9b28190035548c0a415ea918e5
  | 5, 5 => 0x82edaaa36b35f35548d40506a6ca2416a6ca0e56aa8d9424b426b5546d66b5546cb2d06abd523582d551b2eb220b5365140416aa8ba416aa8d955a10551b1ca026b5365500456aa8da416aa8d945
  | 5, 6 => 0x8d05aaa36af9aaa3619404d548c72416aa8d82582d56aa36b05aa3365166b55498dad06aa91a250105aad54905aaa3c6d66b55ea8dac17ad592a56aa931b0ca01aaa360520af546c72b55ea8d865
  | 5, 7 => 0x82d4d9528b05aaf548d60b5548c7ac16aa91a0582d552536b05aae546d66b564a91ac180d552359af9aaa36b0592a463960b5549cdacf9ad551b5a0d57aa36a029b5548d20be546c72c16aa949b5
  | 5, 8 => 0x14daaa36801a9b284920bb6a6ca2809aa8d8e482d55162ab05aaa362d683564a91ac17ed5523582d592f46b420bb546d69506aa8dac176a8d9650105a9b2890551b1c21683e6aa8da80546c7064
  | 5, 9 => 0x82d551b1eb35aaa363962416aa8dad06aa8d8150105aaa40936435546d60b55ea8aa80a0a8d8e482f5aaa36b05f35648d4035548c1235546c706582d552320b220aa363966b5546cc28096d551b4
  | 5, 10 => 0x82d57aa3cb05f35545d60b86aa8dacf82d551b582f1aaa46b05eb5465160aa466c72d090d551b582d552310b05aaa3a6d60bf6aa8dac17ced51b582edaaf54b05ab25e6d60aa465072c16abd51b5
  | 5, 11 => 0x82a919e1cb360b5365540466aa8da4582d551b582d57a32ab41aaa46514035546c124d82d4d945a0d551b32b05aaa364160b5548c3a809ad59234a505aaa36b05aaf465166b5548cdac17cd551b5
  | 6, 0 => 0x105aaf548d40417ad5523500020b54651004176d551b500020b5546d00416aa8d9550105aaa365140416aa919e50105aaa466d40416aa919450002835546d00416aa8d8e501220b5546d40009ad551b400020aa363900006aa8d864
  | 6, 1 => 0xa0d552340105ab2548d40417cd551b500026b5548d000082a918e40105aaa4c6d40416abd51b50105f35548d405082d551b50105aaa3659400082d4d94482d57aa466d804d82d551b5
  | 7, 0 => 0x82d551b482d55234
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4040000040400cc000000cc00cc000000c000cc0000000000c0000000c0008c0000008c008800000088004400000044000c0000000c00000000cccc000000008c8c0000000088cc000000000ccc000000000c0c0000000000cc00000000000c
  | 1 => 0x8800000088008080000080804c4c00004c4c444c0000444c4444000044444444000044404444000044004444000040404440000044404400000044004040000040400c0c00000c0c0c0c00000c000c0c000000000c0000000c00080800000808
  | 2 => 0xc4c40000c4c4c4c00000c4c0c4440000c444c0cc0000c0c0c0c00000c0ccc0c00000c0c0c0c00000c000c0c000004040c0400000c040c0000000c0008c8c00008c8c888c0000888c888800008888888800008800888800008080888000008880
  | 3 => 0xccc40000ccc4ccc00000ccc0cc880000cc88cc800000cc80cc440000cc44cc440000cc40cc400000cc40cc0c0000cc0ccc0c0000cc00cc000000cc0ccc000000cc00cc000000c400cc000000c000c8c80000c8c8c8c80000c8c0c8c00000c8c0
  | 4 => 0xcccc0000c4c4cccc0000c4c0cccc0000c0c0cccc0000c040cccc0000c000cccc00008880cccc00008080cccc00004444cccc00004440cccc00004400cccc00004040cccc00000c0ccccc00000c00cccc000000c0cccc00000000ccc80000ccc8
  | 5 => 0xcccc0000ccc0cccc0000cc44cccc0000cc40cccc0000cc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x494dc84b95ec31ff6f3b7f47a9bee8f6f3b7f47a9bee8f663a744789b2c8349033b40a02ca0f6f3b7f47a9bee8b6b237b46a13ce0404180401088208c26384407099248009450b88324d25009450b88324d25009010b00200c20009450b88324d25000440088124105009010b00200c20000000000000000
  | 1 => 0x349033b40a02ca0cb6fcc4bf5fd35fcb6fcc4bf5fd35f494dc84b95ec31f494dc84b95ec31f494dc84b95ec31f4949884314c821a090c480b8564117090c480b8564117000000000000000cb6fcc4bf5fd35fcb6fcc4bf5fd35fcb6b8c4374d925a090c480b8564117822204006011040
  | 2 => 0x7dddfbff9feefbf3d9c7bbf8f66db7494dc84b95ec31ff6f3b7f47a9bee8349033b40a02ca0349033b40a02ca0340023040802080340023040802080000000000000000000000000000000ffffffffffffffff6f3b7f47a9bee8b6b237b46a13ce0b622270468130c0b6b237b46a13ce0349033b40a02ca0
  | 3 => 0x7dddfbff9feefbf3d9c7bbf8f66db7bfbe7fbfef77df73d9c7bbf8f66db7494dc84b95ec31f494dc84b95ec31f090c480b8564117cb6fcc4bf5fd35fcb6fcc4bf5fd35f090c480b8564117090c480b8564117090c480b8564117090808030440012b6b237b46a13ce0b6b237b46a13ce0349033b40a02ca0
  | 4 => 0xfffffffffffffffffffffffffffffffffbbff77edbefaff6baf477cdb2daff6baf477cdb2dafffbbff77edbefafffbbff77edbefaff6fef4ffdff3dfff6fef4ffdff3dfff6fef4ffdff3dfff6baf477cdb2daff6fef4ffdff3dfff6fef4ffdff3dffffbbff77edbefaff6baf477cdb2dabfbe7fbfef77df7
  | 5 => 0xfffffffffffffffff6fef4ffdff3dfff6fef4ffdff3dfff6fef4ffdff3df
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x20001c0000003002b043e69b003f0803042021b00280800040021200200803042021b00280828001e48000170008000248000140023043c21b002b0828001e480001700ff693fdad421f2578681f5a40217247b683f5ad021f243b403e5ad001f0438401e5a40017042b003e489001f0028001e480001700
  | 1 => 0x5078c1124bf00f44028c10002700a0bfd73efffd8ff5faf873eedb40ff0ba7873ca5b40eb0b878720a5b40e80b848700a5240e00b878720a5b40e80b878720a5b40e80b84830084040c003878720a5b40e80b38501e5a49817541050001249800540010000009800501050001249800541850025a4981454
  | 2 => 0xe7affda5b67ebabc7afe1a5b67e8abe7affda5b67ebabc7afe1a5b67e8abefafffedb67ffabc7afe1a5b67e8abc4afc1a5267e0ab8787e0a5b65e88bc7afe1a5b67e8abc4abc184067c0a37878df5a4bf17f47878df5a4bf17f45878c35a4bf14f45078c1124bf00f44038c1000bf00f05078c1124bf00f4
  | 3 => 0xf7fffdb7fffebffd7ffe1b7fffe8ffdcfbc3de4ffd4f7d4fbc1964ffc0f7f7fffdb7fffebffd7ffe1b7fffe8ffd7ffe1b7fffe8fffcfbdfde4ffd7f7d4fbc1964ffc0f7fcfbdfde4ffd7f7d4fbc1964ffc0f7c4bbc1840ffc0f3c4bbc1840ffc0f3dfffe3ffffffcffd7ffe1b7fffe8ffd7ffe1b7fffe8ff
  | 4 => 0xe7bffda5bffebfbc7bfe1a5bffe8fbc7bfe1a5bffe8fbc7bfe1a5bffe8fbc4bfc1a52ffe0fb50fec1376bfe0fe40bec1252bfe0faa797fca5bfdebdb8797e0a5bfde8db8497c0a52fde0db8797e0a5bfde8db38d6de7f6bdf7de10d6c0376bde0de0396e025bbde8da0096c0252bde0dadfffe3ffffffcff
  | 5 => 0xd7ffe1b7fffe8fff7fffdb7fffebffd7ffe1b7fffe8ffd4ffc1b76ffe0ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840c00061020001840400051030001440800041030001040800041010000840c00021020000840400000040000000c0000002000000040000000
  | 1 => 0x613480c180220306008808088d2030213480c008d1030013440c00491030012440800491010012040c000e1030002840c000a102000284040009102
  | 2 => 0x5102080c488d2031213480c44482031012480c380a2030e01880c38022030c124808288d2030a13480c28062030a01880828022030a008808188d203
  | 3 => 0x34449203d112080f400a203d001880e440e2038d02080d440e203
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
  | 4 => 117
  | 5 => 196
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x845320278233c1fb7eb7f9907d115d817ca207e07772568676c76f24767eea50734c0e417179e102713036aa6fcbde8c6946ac8766a73b6666435da565ce9acd61bf6f286036e3685e4010415d1bf66b56d0e763515ef1695095b4b64f0127794e7d49344df8ab4549e1ed56463dbfd3461830e44503e3ba42c1c4a83ea02f563c3353d537c09ec237532578367e32d936393c7b35da2df5358bd1b9357243f23275793a31b732082ae6b65a2944eb3529173643280b0f1c25ef37851f3b70251e79994d19c801a9199f244215ca849112c1e7b010eb4563103dbcbb0d2722630cc4fd040c1e61a50b92bf4a0acbc6c10aac80070a028a0e08503cb600403929
  | 4, 1 => 0xfff3ab89fe70b912fa64eda7f9b04de6f1d8dc97f101074eeef8a711eeaede62eb240760ea28edc6e7db98d8e177e474e00602d6dda6b872d92db97cd334d701d0745923d0351aa9cf9a9cfacf09d0b5ce5b13e0ce077da2cdbe6b78cbeeeb61ca581abbc8c6eca3c5ea719ac36ba887c1bd120ec14ae7e2bd5a99ccbcc194c5bca3aa23bc795810b737a9cdb5b3a0b7afd9d72facda3f2ca58e9d78a3af2113a1801c0fa1486e309c88030498c52b5694e8e9a492b41c9b929a8ed49044e2df8dfbbc7e8c912c9c866d36178647a728853359fe
  | 5, 0 => 0x557e10c853f3ca4751a5bf9e5004bb714fa8a8dd4ea9d9144dcb0a1b4c20f1f344fdb628444d36fc443e8ac8441bf4c043765abe42cdab1242001d2941fc6bb63ea02f563b918b913b6eebd13793c2cb36374b14363674e635f5982134180dfa33b54e0b336f8f14333c1360321731252fd0a23e2f372dcb2d0c60a02ae6b65a2ad793972abe05d02851dd5128223a1f261f337a25ef378524ee220622f2a86e21e7f26b1f3b70251db31a4d1b107a8d1a5738f71a02ad38136110bc10484dbb0eff69c10eeae6200d8beb080d2f18f60acbc6c10a66689b0a028a0e07d77d47078306da076de91305a6792e0575a81f04bb73d6034807eb00ba45af007923e0
  | 5, 1 => 0xa801da2ba6f52831a644df46a551bf3ca475bb39a305d04fa2ef3dbda226010aa14ae3e6a1486e309fb5cbcc9f88f7999f24b6989c10aeb39be202a298788aff97542d0f9694300e9633fb7895fb4aee94988a4d92b41c9b929a8ed48fd530598ecd6c698e1ad6678a7d606b8985accf871922d88681b81685a5ac01853359fe8449b39683ed315483477e5c8233c1fb8048a3b87f6b157c7f0f913a7ee92e047abd506979b682f476c76f247638fb1d716a3182713b85716f3c20ab6ef3b42d6c8cd8316ab435ea698a14536946ac876750def86669d1426535076163c60add6216bc9c61f68ac66114c95e5deed3bf5de290915d1bf66b5cbdae565922a124
  | 5, 2 => 0xf9de7eabf9380276f84c2b3df7fe265df6984f88ef0192a8ecdcea5ceb813b9ceb240760e9b0236ee8b92bb2e822670de5a1d08ae543e0ede44468efe3898899e2e56dd7e279702be177e474df5c0cdddde06acfdd275ab6dcc00238dc1178e6d99038aad8cee1ebd8a80143d8a18abad6b175a8d5d2a6afd2a8575ccea1a9d5cdf8be7acd95baeeca0fd623c9daa904c9b52313c7fda024c47929dac3ae85f5c2318cbdc20ef6b5c1507b11c144529fc13aad3fc0dabe6bc04882a2bf3f077ebe12ae81bd7be9dcbcd8e514bc99d558baa15961b9e5f938b973e99ab714d5f1b16afbb5b1283547adedfb8dac4945e7abe685f8aaef20e9aa2f382aa86e6800
  | 5, 3 => 0xff4a5ac5fe70b912fdab6020f9f84d1c
  | 6, 0 => 0xfdab6020df5c0cddc9b52313b9e5f938b16afbb5a226010a9f0ea5e29694300e8f3f7c0783477e5c7b9e6215777f83d95de290915c72a5a73ea02f56097190c9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1aa14018418021d9d11c614d18804602376e5801451a0143bd60001858e1c1f185724a7115d85b10e0010a20b41a8772
  | 4, 1 => 0x2168415219201910d4c2b1d1ab74604622116d8c414611d00422159e84e746985d76cc622548518f
  | 5, 0 => 0x74514e1461828413413874050c00401853c61400921415c638615648e18600118148019d10614048618058d00604585d
  | 5, 1 => 0x48414074e4861810091461442da10604e1860822c618114f0416520861450061860810858450470465c614605618684a
  | 5, 2 => 0x24518d30e10564b7453810860404d418e18510240138e14406118e18560634100018110538100814618054519204658e
  | 5, 3 => 0x49a4c6
  | 6, 0 => 0x421860460820820421820c2
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_319 roots_319 4 s ws hint
  | 1 => checkCutEntry dom_363 roots_363 5 s ws hint
  | 2 => checkCutEntry dom_391 roots_391 6 s ws hint
  | 3 => checkCutEntry dom_392 roots_392 7 s ws hint
  | 4 => checkCutEntry dom_396 roots_396 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_397 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_319 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_363 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_391 _ hc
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 123 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 123 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120)))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 192 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 29 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 29 → Z 6 i = true := (range_split z6_0 z6_24)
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

def dom_398 : Nat := 0xcccccccccccccccc
def goal_398 : Nat := 0xc8c8c840c8ccc84c
def roots_398 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_398 : Lower dom_398 roots_398 goal_398 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 7, 23)] (by decide +kernel) (by decide +kernel) low_397

def dom_407 : Nat := 0xcccccccc
def goal_407 : Nat := 0xc8ccc84c
def roots_407 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_407 : Lower dom_407 roots_407 goal_407 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000, 7, 23)] (by decide +kernel) (by decide +kernel) low_391

def dom_412 : Nat := 0xcccccccc00000000
def goal_412 : Nat := 0xc8c8c84000000000
def roots_412 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_412 : Lower dom_412 roots_412 goal_412 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc0000000000, 35, 43)] (by decide +kernel) (by decide +kernel) low_373

def dom_415 : Nat := 0xf0f0f0f0f0f0f0f
def goal_415 : Nat := 0xa0a08000a0f080f
def roots_415 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_415 : Lower dom_415 roots_415 goal_415 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 10, 11)] (by decide +kernel) (by decide +kernel) low_163

def dom_476 : Nat := 0xff00ff00ff00ff
def goal_476 : Nat := 0xfa007000ff007f
def roots_476 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_476 : Lower dom_476 roots_476 goal_476 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 5, 7)] (by decide +kernel) (by decide +kernel) low_374

def dom_491 : Nat := 0xff00ff00000000
def goal_491 : Nat := 0xfa007000000000
def roots_491 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_491 : Lower dom_491 roots_491 goal_491 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00000000, 37, 39)] (by decide +kernel) (by decide +kernel) low_373

def dom_509 : Nat := 0xffff0000ffff
def goal_509 : Nat := 0xf8700000f87f
def roots_509 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_509 : Lower dom_509 roots_509 goal_509 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 6, 7)] (by decide +kernel) (by decide +kernel) low_230

def dom_512 : Nat := 0xffff
def goal_512 : Nat := 0xf87f
def roots_512 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_512 : Lower dom_512 roots_512 goal_512 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 6, 7)] (by decide +kernel) (by decide +kernel) low_224

def dom_514 : Nat := 0xffff00000000
def goal_514 : Nat := 0xf87000000000
def roots_514 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_514 : Lower dom_514 roots_514 goal_514 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 38, 39)] (by decide +kernel) (by decide +kernel) low_229

def dom_522 : Nat := 0xffffffff
def goal_522 : Nat := 0xfafff87f
def roots_522 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_522 : Lower dom_522 roots_522 goal_522 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 6, 7)] (by decide +kernel) (by decide +kernel) low_234

def dom_523 : Nat := 0xffffffff
def goal_523 : Nat := 0xfafff87f
def roots_523 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_523
def pairsG : List (Nat × Nat) := [(26, 27), (10, 14), (10, 11), (8, 12), (9, 11), (24, 25), (9, 25), (26, 30), (7, 15), (7, 23), (24, 28), (9, 13), (26, 18), (9, 1), (10, 2), (7, 3), (24, 16), (7, 6), (7, 5), (8, 0), (9, 27), (8, 13), (10, 27), (7, 31), (9, 15), (24, 30), (10, 15), (9, 29), (8, 25), (8, 11), (10, 30), (24, 29), (26, 31), (8, 28), (8, 14), (24, 27), (9, 5), (26, 28), (8, 4), (26, 19), (24, 17), (10, 18), (26, 14), (7, 13), (7, 22), (24, 12), (26, 11), (10, 6), (8, 16), (7, 21), (8, 2), (10, 12), (24, 20), (10, 3), (7, 11), (26, 25), (9, 12), (9, 3), (26, 22), (8, 1), (7, 14), (9, 17), (7, 19), (24, 18), (9, 0), (10, 0), (7, 4), (26, 2), (7, 2), (26, 16), (7, 1), (24, 0), (24, 31), (8, 30), (8, 29), (8, 15), (10, 31), (9, 31), (8, 27), (9, 14), (10, 28), (10, 19), (24, 13), (24, 22), (9, 28), (9, 19), (8, 17), (26, 23), (24, 21), (8, 3), (26, 29), (26, 15), (7, 30), (8, 20), (24, 11), (10, 25), (7, 29), (8, 6), (9, 21), (10, 22), (10, 13), (24, 19), (7, 27), (8, 5), (24, 14), (8, 18), (24, 4), (10, 1), (7, 17), (26, 20), (9, 2), (26, 6), (7, 12), (9, 16), (26, 12), (26, 3), (24, 2), (10, 16), (7, 20), (24, 1), (10, 4), (7, 18), (26, 17), (9, 4), (26, 0), (7, 0), (8, 31), (9, 23)]
def r1sG : List Nat := [0x1a, 0xa, 0xa, 0x8, 0x9, 0x18, 0x9, 0x1a, 0x7, 0x7, 0x18, 0x9, 0x1a, 0x9, 0xa, 0x7, 0x18, 0x7, 0x7, 0x8, 0x9, 0x8, 0xa, 0x7, 0x9, 0x18, 0xa, 0x9, 0x8, 0x8, 0xa, 0x18, 0x1a, 0x8, 0x8, 0x18, 0x9, 0x1a, 0x8, 0x1a, 0x18, 0xa, 0x1a, 0x7, 0x7, 0x18, 0x1a, 0xa, 0x8, 0x7, 0x8, 0xa, 0x18, 0xa, 0x7, 0x1a, 0x9, 0x9, 0x1a, 0x8, 0x7, 0x9, 0x7, 0x18, 0x9, 0xa, 0x7, 0x1a, 0x7, 0x1a, 0x7, 0x18, 0x18, 0x8, 0x8, 0x8, 0xa, 0x9, 0x8, 0x9, 0xa, 0xa, 0x18, 0x18, 0x9, 0x9, 0x8, 0x1a, 0x18, 0x8, 0x1a, 0x1a, 0x7, 0x8, 0x18, 0xa, 0x7, 0x8, 0x9, 0xa, 0xa, 0x18, 0x7, 0x8, 0x18, 0x8, 0x18, 0xa, 0x7, 0x1a, 0x9, 0x1a, 0x7, 0x9, 0x1a, 0x1a, 0x18, 0xa, 0x7, 0x18, 0xa, 0x7, 0x1a, 0x9, 0x1a, 0x7, 0x8, 0x9]
def r2sG : List Nat := [0x1b, 0xe, 0xb, 0xc, 0xb, 0x19, 0x19, 0x1e, 0xf, 0x17, 0x1c, 0xd, 0x12, 0x1, 0x2, 0x3, 0x10, 0x6, 0x5, 0x0, 0x1b, 0xd, 0x1b, 0x1f, 0xf, 0x1e, 0xf, 0x1d, 0x19, 0xb, 0x1e, 0x1d, 0x1f, 0x1c, 0xe, 0x1b, 0x5, 0x1c, 0x4, 0x13, 0x11, 0x12, 0xe, 0xd, 0x16, 0xc, 0xb, 0x6, 0x10, 0x15, 0x2, 0xc, 0x14, 0x3, 0xb, 0x19, 0xc, 0x3, 0x16, 0x1, 0xe, 0x11, 0x13, 0x12, 0x0, 0x0, 0x4, 0x2, 0x2, 0x10, 0x1, 0x0, 0x1f, 0x1e, 0x1d, 0xf, 0x1f, 0x1f, 0x1b, 0xe, 0x1c, 0x13, 0xd, 0x16, 0x1c, 0x13, 0x11, 0x17, 0x15, 0x3, 0x1d, 0xf, 0x1e, 0x14, 0xb, 0x19, 0x1d, 0x6, 0x15, 0x16, 0xd, 0x13, 0x1b, 0x5, 0xe, 0x12, 0x4, 0x1, 0x11, 0x14, 0x2, 0x6, 0xc, 0x10, 0xc, 0x3, 0x2, 0x10, 0x14, 0x1, 0x4, 0x12, 0x11, 0x4, 0x0, 0x0, 0x1f, 0x17]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x70707000000, 0x80808000000, 0x90909000000]
def goalM : Nat := goal_523 &&& dom_523
def NN : Nat → Nat
  | 4 => 20
  | 5 => 137
  | 6 => 149
  | 7 => 21
  | 8 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa5a4824e373f058de0ae93fd9d86855b4f3ec1bb01d8f89a11f9443925068d58b027bad86a883496896f98264647898638a5e8860ad6ba03fc0bb563890e3b931fa3d4c25917f460f4efe370a004fba
  | 5, 0 => 0x7bea33bf7b906cb9789877d5765dc353743b0d6572ee0832724e72ec720a3b4170413f2f6fe3a0e36bb0bc0e6ba01b0a67d5829f63c40a8e61e4fecc60acf9d95da443315987d1f158f770b1580ab8e457300ed350a275e94f2149114f14f8e34f11c80c4ec2b80f493498df458bf57a450217f54480d80c42d2052641aeb4dc414b0afd3c3f77b53a0aa48f36c34bec36348a5034fe4b0c33ed05452e84aa012d4a7d982bffd1ae28e6ad1b22f369fc210e649b206110721e9185a61da52d2e1a267ebf19e0f134191381bc17f9fa73161cc44414fa9c5114eb106d14aaa41712eacb0c0ff96cf80fac38920eb8ff550de4950409e1216f05e5a1510420c90b
  | 5, 1 => 0xeb3923a1ea9def17e8fefd24e5abb718e30d408ee2ba40ffe23ab98ee115f701e02bd42cd9a10926d6e13e5fd3c64966d1dea120cfaaf9becf3358e9cd411603c808760fc8003ccbc76b7f75c630b1ffc576411cc49538cec4118fb5c39b9a4ec30c5d61c2b29f8fbea8889cbe791588bc1b7b75ba7607b2b39b9d85afe6ce8baf7e944cac2886dfab4b3375aac6f0d4aa07c5fca8ee3eb3a5903e4aa5404610a2be6d55a1f3ce3d9f7dbef69f7720b09d5c142b9d51fb179c05ce629b5b85a89b32ab7e9b0b8d6e95918b7895150d4b9293e7f78fc660d08f6ccc328ee365ce8e7f07338d9d41668d4d33d782b7cab481f686cc81bd33a07e14b34f7dc4bb15
  | 5, 2 => 0xffac68cdfca5004ef58b835ff4cb9092f2c0a7a0f2686155f23ead85efe06fbaeb3f480c
  | 6, 0 => 0x59c0120a580fb533577b86cb5600a1d6555f6b0d54e71a8d54b1cb125431170a53f9558e53178fc1528be3cb520014714eb239ba4d2fc3374d04593d4bba0b6f4b36cd4d4a7d127049c7400e4770d527473cff1746995043468ab83243e3189343932059433f09703fd2a7043dad1d9b39ae5ff1395e67b738584ab2324491b2315e8b56312b0a692fbee86e2faf67692e0794482d3640172a51d5e5289e87ba27bebc302746b1bb2729d2b42515df972447539923f75b5f23d2dba62216817521c6893b1fa0c2631d8a038e1d85073f1b8933b41ae126f51aa843ec17e1c8d31791d0991434b78c11f3001b10f82fb00de81cf50974d4bb086945a3084c5381
  | 6, 1 => 0xde8dd017de1698dfdd7448cedb1c88f3d82ff951d7e00117d6b836bdd4876499d3e33b88d3e1e03dd30600b2ce1e91c9ca52abf7c99b1766c93a6d6dc305114ec005b32cbfb5baf2b982c026b83af5fbb4830305b2b16c8faf4e0784a8091ed2a690455ca62f18d1a532d82b9f5f58909c99eb1f9c5b8cba9b4b8e40993121a7952a9fee94393ce293de5da893173b5d91223d35901c33a98aa56559898bde1086ed849385268809835c0cb281c2b0bc8014c00d7a3466c275611ce672769650724fc85370c581d070317b696dead3346c10cd336be43cfb6ad94e756aba946b68d4455763556a1162446dd561af845960a495d36085dbc95f12d6095c34cd13
  | 6, 2 => 0xff401c19fe96cb13f9b12119f9818a2df89799d0f5983baef588afcaf5484374f4823c03f4621271f43243c9ef7ce289ef4cd18bef08b4aaec2950bbeadbca4ae73776aae46cd8a6e16d7a84e11d824ae08cb219
  | 7, 0 => 0xfed8b612ecc10016ea902df2e05b7550ceef2316c4ba6a74bf2b6f74be11e82bb9ac9224a9e72701a096d74e9d5a4f729398e024887f5fa9599be9b2569c8b90564c93564f6731104c67d2ee4c17dab4090d6eb4
  | 8, 0 => 0x1f16380d14e17f6b
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x94dd31b49515c9b49ae53194950931c494e531a4c329eb9498e531b47ce531b4b529caa4950531b494e541b4950dc9b4a72a12449515ca0494e549b494fdca64
  | 4, 1 => 0xa6e511a44c6c789498e532047ce53204
  | 5, 0 => 0xb729cac36b5253968b16526406c7a809498d8f4ad29cb42ab29cb64c6d66ca729902ca7298d8f5b14dc9512b8a5392a456a4a72d0aad372d12895a749e3968b4e539583569ca90f1cae6c328a8f5
  | 5, 1 => 0xa72a0ac36b7dcb42a2565407298dad3a4e511b5a6e582c12b72d4a72b169b94480cae3b529cac594e531b30b4dcb02a256fca72b8aad39ce511b5c7625392ab6a9b958255cac36242aca72d0a835
  | 5, 2 => 0xa729eb968b6a9ca729d69cb68b072ca2a447855a72a33c72b5a5342a3d65394c6ccad994e5620594e531d36b4e5b42a3969cc72b0dae294e561b5a6f9cac36b29cb42a1169ca78d07ae0a729c955
  | 5, 3 => 0xa729e3922b4e539546d69d194e4aadfa4e5a155c5865392ab4e542587169ca88e4dae272d16095c35e5392ab4e5396ad169ca446c7ad394e561a5c4e5a1512b4e5394a7d69ca72acdad394e4d8a5
  | 5, 4 => 0xa728d8f14b4e5302a3d69ca6eb0dae6c2e4a895a729cb42cb8a53c72d16d5394b07ad394e58255a65488f12b2961b1e1565394c6c4aca7298f1b5b14e5151eb4e6b9586569ca6cd12ad394d128f5
  | 5, 5 => 0x9501ca640b8a93968b16fca68547ae1af28a8f5729901b12a01ca6362529ca6cc162d394c160f594e532030b8a939685572e294e4aacd94e531b5a729ca136b29e39681569ca72ccaad394d98155
  | 5, 6 => 0xa729ca336b6a9ca7289694a7298daca7288d855a729c9524b29ca6406569ac363c4ad394e5a0b5a6e9a1510b4e5394e6d69cc72b102d37288d995c329cb82ab4df395881674a7298dab42a3c4855
  | 5, 7 => 0xc929e3968b4e53f72b15c9522242aca72d0a825a729db92ab76539685569ca7294dae294d160f5c34e53c72b66539586d714a68547ad378e5a095a129cb02ab4e53958497361a4e4aad374d16085
  | 5, 8 => 0x5394e4a8d5a6e511b12b29cb02a1569ca726cbae1a65478959509ca636b865392a01653968b012e29519c955
  | 6, 0 => 0xa6e5a2c1e25afd394e5a156a72e5396855804a72548855cf4e5396855805368547895a72a039586da9b96cd0a896a6e5a151e25b35394e4a916a729cb46255b1d394e4a916a729cac3661a9ca68b07896a729cb42a1d805394f1cb45
  | 6, 1 => 0xa729cb45839805394e511b5a729cac3665a9ca72b0e9b6a729cb45821a9d294e5a256a729cb45a55a53968bca856a72e53968b18061a728a8f5a729cb42a39805368b07895c34e5396c55b0d394e4a8f6a729cb42a21a9b96cd16096
  | 6, 2 => 0xc54e5396855a9d294e58156cd4e539586d8058a729c955af4e5396855a9ca92e5a156c74e539586da9d294d9a2c6a74a534583d805394e5a255a729e396cd1a9ca72d0a946a74a5366855a9d294d0a8f6a729c952225a9ca728901b6
  | 6, 3 => 0x94e5a151215a9cb94d0a8f6a729cb42a05ad5394e56206a73e5396855805aa729cac5a74a53960b1a5395880d856014dc952225404a72b0d855a729cb42a4da9d272d9a15694e5a2e2a15a9ca72d18156b94e539586da9ca72bd7156
  | 6, 4 => 0xa72a3b96855805f94e5a155a5425396855a9ca72b0d896cd4dcb42a25a9ca68b078e6a6e9cb45825805394e582c5c74dcb42a25a9ca72b0f1b6a72e534583da9ca685478e6a6e9cb42a25805394e58155a6e5a2f2a25a9d272d9a2c6
  | 6, 5 => 0xa729d396855a9ce94e561b6a529cb42a15a9ca72e1a156a729b34583da9ca80e56206a6e56203625805372b0d895a729b342a3da9b968b8a896a729cac4061abd394d0a8f6a736539586db36394e5a15600e5a15121569d294e4a916
  | 6, 6 => 0xa729cb62a45a9ca725488f6a729cb458418061a6e4a895a729cb42a31aad372d0a896a729cb42a41a9d294e561b6018a53968b17353a4e5a156a729cac4065a9ca74e5a2c6c34e5392a25806294e5a155a72a3396c55a9d272d17956
  | 6, 7 => 0x129ca6406d714a72d9a2c600025394c6d335394d0a8f6c74e5366855b1d394d0a8f6c34e94a7255a9d272d16096a6e5a15121db14a72d9a156a72a139586da9ca68bca8f6a749cb42a258066c329c955a729cb42a018053945488f5
  | 6, 8 => 0xa729cb6586da9cd94e56206a729cac363da9ca6cd17156a729cb42a19a9ca68b8a8f6bf29cb45e55a9b968544886a729a151e31af5394e5a156a729cb46455aad394e5a1560129a151e1565396cd0a85694e5a151e15ad5394e561b6
  | 6, 9 => 0x29ca68547896a729cb45819a9ca5880d8f6a6e5a2c1221805394b0d8f5
  | 7, 0 => 0xa729cb42a25a9ca72b101b6014e539586d69ca72d171560129cb42a15735394e5a156c74e5396855a9ca72d17956014e5392a45405394d160f5a729cb668b1a9ca72d160f6014e5342a3d69ca72d9a156a729cb42a3da9d294e5a2c6
  | 7, 1 => 0x29d294e5a15601869ca7255405372d16095014dcb42a2569ca72d16096
  | 8, 0 => 0x29ca72d162d394e5a155
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0f0f0f000f000ccc0ccc0c0c0c0c0aaa0aaa0a0a0a0a00ff00ff00f000f000cc00cc000f000f0000ffff0000fff0000033ff00000fff00000f0f000000ff
  | 1 => 0x8880888088008800808080807f7f7f7f7777777777707770770077007070707055ff55ff555f555f555555553f3f3f3f33ff33ff333f333f333333330fff0fff
  | 2 => 0xcc00cc00c0c0c0c0c000c000aaaaaaaaaaaaaa00aaaaa0a0aaaaa000aaaa8800aaaa2222aaaa0000aaa0aaa0aa80aa80aa22aa22aa00aa00a2a2a2a288888888
  | 3 => 0xf777f777f700f700f5f5f555f555f555f333f333f0fff0fff0f0f0f0f0f0f000f080f080f000f000d555d555ccccccccccccccc0cccccc00ccccc0c0ccc0ccc0
  | 4 => 0xffc0ffc0ff88ff88ff77ff77ff70ff70ff0fff0fff00ff00ff00f000fdddfdddfcf0fcf0fcccfcccfafa7070faf0faf0faaaf000f8f8f8f8f8f0f8f0f7f7f7f7
  | 5 => 0xffffcc00ffffc0c0ffffc000ffff8888ffff8800ffff7777ffff7070ffff3333ffff0f0fffff0c0cffff00ffffff000fffff0000fff0fff0fff0ccc0fff00000
  | 6 => 0xfffffff0ffffff00fffffcccfffff555fffff0f0fffff000ffffccccffffccc0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xddbeefbeefffffabafbde7ffff797cffddbeefbeefffffabafbde7ffff797cff376db8599c83107e54eadea144c6d387152ca8188c83102a04a8c6a144405087aa4350451030a055734218100996ab50880240040030a001230000100910285022411041100000545042180000868300224110411000005450421800008683002241104110000054504218000086830000000000000000000000000000000000eb635adfb273fe577b6f9a567dfeeb5eeb635adfb273fe577b6f9a567dfeeb5eea4352c73270ee557b47185639beab58eb635adfb273fe577b6f9a567dfeeb5ec9224a9ea273fe032b2d82567d78685e22411041100000545042180000868300
  | 1 => 0x224110411000005450421800008683000000000000000000000000000000000022411041100000545042180000868300ddbeefbeefffffabafbde7ffff797cffddbeefbeefffffabafbde7ffff797cffddbeefbeefffffabafbde7ffff797cffddbeefbeefffffabafbde7ffff797cff0000000000000000000000000000000077fdbffbffcf5ffedcffffeff6efd7af55bcafbaefcf5faa8cbde7eff66954af55bcafbaefcf5faa8cbde7eff66954afddbeefbeefffffabafbde7ffff797cffead357e7737cefd5fb57395ebbbfaf78c89247a6637cef81ab15215ebb392c78c89247a6637cef81ab15215ebb392c78ffffffffffffffffffffffffffffffff
  | 2 => 0x152ca8188c83102a04a8c6a1444050872241104110000054504218000086830000000000000000000000000000000000aa4350451030a055734218100996ab50880240040030a0012300001009102850224110411000005450421800008683000000000000000000000000000000000000000000000000000000000000000000880240040030a001230000100910285000000000000000000000000000000000aa4350451030a055734218100996ab50aa4350451030a055734218100996ab50880240040030a0012300001009102850880240040030a0012300001009102850aa4350451030a055734218100996ab5022411041100000545042180000868300
  | 3 => 0xddbeefbeefffffabafbde7ffff797cffddbeefbeefffffabafbde7ffff797cff55bcafbaefcf5faa8cbde7eff66954af55bcafbaefcf5faa8cbde7eff66954afc89247a6637cef81ab15215ebb392c78224110411000005450421800008683002241104110000054504218000086830000000000000000000000000000000000224110411000005450421800008683000000000000000000000000000000000055bcafbaefcf5faa8cbde7eff66954af376db8599c83107e54eadea144c6d387376db8599c83107e54eadea144c6d387152ca8188c83102a04a8c6a144405087364db0411c80007c54c25ca100869381376db8599c83107e54eadea144c6d387
  | 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffddbeefbeefffffabafbde7ffff797cffddbeefbeefffffabafbde7ffff797cffddbeefbeefffffabafbde7ffff797cffddbeefbeefffffabafbde7ffff797cff149ca5204d8c01a8849065a9820114a177fdbffbffcf5ffedcffffeff6efd7af376db8599c83107e54eadea144c6d387376db8599c83107e54eadea144c6d38700000000000000000000000000000000aa4350451030a055734218100996ab50000000000000000000000000000000002241104110000054504218000086830022411041100000545042180000868300ffffffffffffffffffffffffffffffff
  | 5 => 0x15bcad38cd8f11aa84b8e7a9c64154a736ddb5615d8c01fcd4d27da9828797a1149ca5204d8c01a8849065a9820114a136ddb5615d8c01fcd4d27da9828797a1149ca5204d8c01a8849065a9820114a1ddbeefbeefffffabafbde7ffff797cff149ca5204d8c01a8849065a9820114a1dc9ee7a66ffcefa9af9565ffbb393cf9ddbeefbeefffffabafbde7ffff797cff15bcad38cd8f11aa84b8e7a9c64154a736ddb5615d8c01fcd4d27da9828797a1149ca5204d8c01a8849065a9820114a1149ca5204d8c01a8849065a9820114a1ffffffffffffffffffffffffffffffff37fdbd79dd8f11fed4faffa9c6c7d7a7149ca5204d8c01a8849065a9820114a1
  | 6 => 0xffffffffffffffffffffffffffffffffddbeefbeefffffabafbde7ffff797cff37fdbd79dd8f11fed4faffa9c6c7d7a755bcafbaefcf5faa8cbde7eff66954af36ddb5615d8c01fcd4d27da9828797a1149ca5204d8c01a8849065a9820114a137fdbd79dd8f11fed4faffa9c6c7d7a737fdbd79dd8f11fed4faffa9c6c7d7a7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x36ba5a60c26240fbeae543883059f07500000040c000400000c04008305000758218c26a42aa4018c664d2882052d2150218426042224018c26442882050d015848818e4c3e240406ae241983054a27504881860c26240406ae041883050a075bffafeae23ea00ffee3793d0000ff2008940a48e2188000404129050000602008218c22a02aa0018c62492800002d20036ba5a20026200fbea2503800009f000399dcd924a0488df1b6cec54252ee91e09058592480488041148ec542526091e399dcc92020400df0b2ca850002ee8083998cc82420000df0a64c050200ee01430984800420000db0a6440002008e0143998cc82020000df0a248050000ee000
  | 1 => 0xc0000040488079000040400925d0031540000040480079000040400925d00115c00000000880390000000001058003003ffffffff77fc6fffffffffefa7ffcff3ff7ff9fb55d86ffbd9fbf76da2f7cea0945a59fb51d8604159abc76da260cea000501119415860011882c26da200cea0945a59f351d8604151abc76ca260c8abfffffae33fb82ffff3fb7f6420ff68a3fffff2a327b82ffff3db7e6420bf48a3b77e70a301982bf951db666420b548a3fff7ef5e77744ffebff6bfab87dfc7dbffffebfa7ff04ffefbfbbf2982ffe683fff7eb5a77704ffebbf2bf2982dfc683de73c95a55504e7299b2972982d2c68bffafeeee3ea40ffeef7d3d8305ff275
  | 2 => 0x400001405800fb001040440d67d00197c000810a1888bb001400940547820382400001001800bb001000040547800182c48818f5cfe67d406ae24999bdf4ab75c4001075cde67d0060c24989bdf00b75c40010f58de67d00608209999df40b61c40010758de67d00608209899df00b61c4001065cde27d0060c24189bdd00375c48018f585e675406882099998f42a61c400106585e275006082018998d00261c00000d5cd847d0000c24819bdf40b75c0000051cc847d0000c04809bdf00b75448018d5cd447d4028c24919bdf4297540000051cc047d0000c04809bdf00975c48018958dc43d40288209119da42b60c00800604aa279004260408925d08315
  | 3 => 0x7ff7ff9fbd5dbfffbd9fbf77dfaf7dea400501119c15bf0011882c27dfa00deafb77e71f3d9dbfbf951fbe67cfab5f8a7b77e71b3c1dbfbf951dbe67cfab5d8a7de73d95bd55bfe7399b2d77dfad2deaffffffbf3fffbfffff3fbff7cfafff8ac945a59f3d9dbf04151abc77cfa60f8ac045211d3d9dbf00151a3c27cfa00f8ac00501111c95bf0011082c27cfa00f8a400501111c15bf0011082c27cfa00d8a7b77e70a3819bbbf951db667478b558ac218c36a5aaafb18d664d68d67d2d397c200836a58aafb00d440d68d67d21397c200036858aafb00d440568d67d01397c200836a18aafb00d400968d47d21383c000814a5888fb001440d40d67d20397
  | 4 => 0xc005815bdc9dff0015c8fc2ffff20fffc00d0171deb7ff0053e86caffff08fff7ff7ffdffd5dffffbddfff7fffff7dff4945a5dffd1dff0415dafc7ffff60dff76bf5b71de77fffbfbed6faffff9fdff40050151dc15ff0011c86c2ffff00dff400501519c15ff0011882c2fdff00debfb7fe77b7ebfffbfd77dfeefeffbdf9fc945a5df7d9dff04155afc7feff60f9fc21dc37b5ebfff18d76cfeafeff2df9fcd45b5ffb5fff704759abdffdaf60eebc945a5dffd9dff0415dafc7ffff60fffc40511759df7ff00718a2dafdff00febc94da5ff7fbfff04577afcffeff68f9fc945a5df7d9dff04155afc7feff60f9ffff7ff9fbdddbfffbd9fbf77dfaf7fea
  | 5 => 0xc662336dfdfbff20f4d357afffd117f7c662b36fbdfbff20f49397afdfd317e3c662336dbdfbff20f49317afdfd117e3c66a326dfffb7f20e6f353abffd197f5c662326dfdfb7f20e4d353abffd117f5fff7ffffb5fff7fffd9fbfffdaff7eebcf67b7ffb5fff724f59bbfffdaf71eebffe73efdb5ff77e7ed9b3bfbdafd3ee9f6fa7a6df7fb77fbeef753abfad9f6f5c67a726df7fb7738e6f753abfad1d6f5fffafeefb7fb77ffeeb793fbdadff6e1f6fa7a6db7fb77fbeeb713abdad9f6e1c662326db5fb7720e49313abdad116e1c945a5dffd9dff0415dafc7ffff60fffc040a14ffd99ff0014d2d42fffd207f7c040204db59977000492102bdad006e1
  | 6 => 0xcf67b7fffdffff24f5dbfffffff71fffc667337dfdffff20f5db7faffff11fffc67ff37fffffff38f7ffffaffff3dfffff77f77fbdffffbff59fbfefdffb5febcf67b7ffbdffff24f59bbfffdff71febc667337dbdffff20f59b3fafdff11febc67af36ffffbff38f6f7d7afffd3d7f7c662b36ffdfbff20f4d3d7afffd317f7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x40800000001840c000000c2020000006100000000208180000010408000000820200000041000000001081800000084080000004202000000210000000000018000000000800000000020000000000
  | 1 => 0x248800000012040c0000090202000004810000000090818000003840c000001c204000000e1010000007080000000344000000018202000000a10300000050810000002840400000142000000008101
  | 2 => 0x407101800020388080001018402000080620300004031010000034440c0000122206000008d1030000046881000002344000000118206000008c10200000288818000013440000000982060000049101
  | 3 => 0x14021018000a00880c0005004404000280220100014011000000604880c000301c406000180d2000000c01100800060088000002020406000100c203000080490180002234804000109a4000000812203
  | 4 => 0x2046901000101248040008092400000400e2000001c051000000e018800000700840600038022010001c011000000a04880c000501c406000280e20200014069000000a01880c000500c4020002806200
  | 5 => 0x1a201100000d01248000068008402002444c2000011a069000005423480c00289a2406001440e203000a2051018005100880c002811a40400140092000002c021018001203880c00090084060004804202
  | 6 => 0x114234043026a804269802544c034c003402020606160100e3020b008051810011523080c008a8984060045406203001a224100800d112080000688104000034402201
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 104 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 8 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 104 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 104 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 104 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 104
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
  | 3 => 1
  | 4 => 26
  | 5 => 206
  | 6 => 349
  | 7 => 46
  | 8 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x9f113277
  | 4, 0 => 0xf6b22099f247cdd3ee78135edd7448ced6c39ffdcf66ed39c867d2d5b71740a8aecf2cd59c71b89d8d6dea307cd3de1674497b30727e458d6cea11c36357597f50f03e39449e1193447508743fc371153ddbc2923d1d663027d8b583268776331e622e70037289cd
  | 5, 0 => 0x4f6731104f56ff554ea477904d409d914c015e9d4bfdf4b14be36d7e4ba6b5644b6faff74ab261eb48e2d71f48a5027b4472058c42d7cb65414641e73f9b392b3d7c65cc3bbe3d6539857f723973e94439121b3138f705f438268f4c37f893e837c305fe371692353621194a35af8bf634e6641133eeac9d337de7673264601e3248e3cb317b6a5d30a245bb2f6aad822f5d93572f3f30a22c9e66522958944b28afa06b28142b2927b9bfe12515df972324bbc322f8089121fbe75521f7f3161f16380d1e87f1ab1b1e8a1b1ae126f51a2e259a1803b1a716caec7416c3554212d4bf5d12d003e81188419a0ba19d6e0b200d9d0a236ed20a156eab067e218f
  | 5, 1 => 0xa8b7a662a87fa504a69efa26a690455ca5e5a650a4e77caaa3226f0a9e4aec629e2390289c5b8cba9c1451dd9bc637d89abfa8a098b3bfd59203c451916661368a91aa63887f5fa98743c488832a81ab8093fd5a7f95d5887f57256e7c7bdd467afa3a727a6ebe507a1499d8796b690478fb128f78ee2b60773cc04e7663764475abbc337563027974497b3070c581d06e0b898d6ca2a4576c66b9e06bcf4e116aba946b694d37c36929a0b16874b6b865ed18d565a0038e650354d96335521061d889046116ec806085dbc95e2e0e305e19c56d5ccd44bb5ca41fc45be8f3495afc7248599be9b257c97f4654e8566752e8388b51b43aa751a58dc95042507a
  | 5, 2 => 0xf5c25a89f57400aef4299650f10e6830f08f3559eea19148ee62e12eee41ad5dedab0c00ecc10016ec83ba42ea902df2e9ecc223e6f9b17ee463620ee39aa792e05b7550de8dd017dc767cbddc1359c2db13f34bd98e7947d844b106d77e5d47d68a04f4d56649ccd40f1099d3cfd008d23a8627d0e444c4cd39c9f0ccb281a5cb1bf2eacaf4af09ca038e01c8d6d803c88b7f7ec861f376c6d53b06c47eb9fec40533fec3831637c26fae9dc19689fbc0bff667bf84d2cdbf4e0c3abe11e82bbdb54801bc4c5951baffe537ba7b6bb7ba1b872db97afd34b6dce9aeb497cec7b477c6ceb2f02b95b0024a55ab950907ab1ede68a9e72701a9b27798a8e80405
  | 5, 3 => 0xffef12bcffc03c01feffcdcdfed4756bfd96e897fd83361bfcf56042fcc39251fa417c03f9d82500f8cae253f7dfc4a2f7ce4f8bf7157fc2
  | 6, 0 => 0x352f2a303515855534868e873385d7e8325ff708321cf2b231d61796317b6a5d31499c6c30a1e83f3005b71f2ed0faa52ec7861e2e7c0c3b2e71161b2e2c14012d4a72622bee805f2be4164f2b00d0ed2a4864a429c927b429bbdef928afa06b2749068226f90e48267c5f2425bdec56243c5d79221a68b11f8726571f16380d1edbe74e1e8bef141e2551cb1d7d0e8f1ceeb5ef1c9ff0f71b7fbb9918805d771830653d16f24c1216dbe4e8151f252714e17f6b1424f7351406f3c513f0992912b9fd4d129dfe45105d54730be223f90b04c0d00aea6c850a2eeead09ec53e7090d6eb40736c06206c0904206289bd101f2d054019d2ee601388bc0002ac174
  | 6, 1 => 0x62c36fa26011f9b35fcc59ea5e2e0e305e1489535c7e0bea5c2e13b05ba44ac45b4f406c5ab570fb5aa3dacd599be9b258c2679458af9784588eb700588a30a457a41dad577e12ac57647bd9569c8b90565ea0cd564c935655dd4111556b85ef522a38b651aefe8d5171b7b950b0460f506f222b4f6731104e7adee24dde99e54c6898454c67d2ee4c17dab44bd22be64ad7f59e4a346a5749a52f4247dfadaf46f7e27b46261df4460e4bb54539d3b24535ec6644686d62428d03544188c1e541790f1f417549534172a76a40a33cfc3f7076a03f4a3df73f40ca6a3e8516a93d36732d3d3469ca3c6b41e53b49ff043a490d1238d448ec36233901359c7ee4
  | 6, 2 => 0x8f5b40ab8f42715a8e878f0f8d6910aa8c4f89618bf7695e8a84cfe289f9085989c874a886b042d1863a44c28508766b84c85a9582dce69482b2d6b181c6a7ac8164b468810f415b80abcf997ff5ba127f95d5887e1120277cab4ef27b975abd7b780ae27a66340b79d9cce8796a729a790be505787657f9783b8306770f4e3f764585d57539d01d752a84957529471774d352ec731bcd3c7308fdf972f94ceb71724203712a8d656fd0091f6f367d346e9a9d966e8003116e7a13b86e57fd7d6e0b898d6df9f35f6b7860cf6b0c2b6b6abc33316a4e82cf69762fd469478eab6937535966f5d4c366bb13366432baff63fc720b63f4caac63c53abd634a252d
  | 6, 3 => 0xbb3ca8e4bb02a347b9e3b15eb9968efbb644fed4b5affb01b4f6b6d2b41bdfa3b3dd2f89b1d1db1cb084cadfb063d173b05d3702b013cc53afaef8bcaf803354af19960bade2fa2fad6508b7ac73ffd9ac6dc52bab95585aab303c00aacb8ff0a8fc8faca8de6bdba87d017ca876491ba7e69052a7e004aca7b89cd3a7b6aa4fa78f0814a6cea3c1a6319f7ca58046e2a4e4dd69a3ae418da3826ad7a365da49a1f2bacda15198b3a0990c23a08e387c9f9b9e089f66b86a9f1172df9eb86ca49e13164a9dcd98c69d7cd1db99895ef4992ad461971ce011965e931f95bfd2c3956a02a7948dc5b89348193992b4184b9223d5e3918c12cf90d2f4fd906efd64
  | 6, 4 => 0xee0a1515ed92bcb1ed2257f0eba9b53beba23326eb523aeceab30e08ea902df2e9a3dbc4e99cf978e88fbcf9e88eeaf7e77635b0e6d18551e5c07ab4e567d70be5514195e50174b2e35ec2f1e2c67b84e264b1f3e21a3f52e214b9b9e1a48a4fe0f83345e0ecef5fe05b7550df6f2322de17f42adb13ea21d9b9e9a6d8d3f1efd8534a6bd829a178d55cb1a2d3ac7badd1cf2b62d1b3e341d09a5bf8ceef2316cd39c9f0cc6047d2cb49f85bcb3111afcaf1409bca5afc2cca3a6bcec9ea7394c91a9387c91126ecc79a72c0c5375be9c4ba6a74c3e14ac6c395a59bc2779b01c26fae9dc10578c8c0baba4dc0a41229bf2b6f74beb7bba7bce62531bbe5be1a
  | 6, 5 => 0xffbd0d8eff8ee1d6feffcdcdfed8b612feb6f4a5fe66fc6bfe5bdfcff9d2e8e6f99168d0f93d6d4cf904c419f7af5776f7687644f6f5b8b8f61c9416f60565f7f5e8ac2cf5b56dbdf58854ecf414322bf350ee37f2c3a399f1e8a254f16c2f4cf1063df3efcacb4eef362d54eea19148ee1c9916
  | 7, 0 => 0xf6f5b8b8efc2b2ffe4063d6fe39fa026e269044ae0fa09f4dc6c9a6dd96ae784d8344ba8d5d7a2cecba2ea2cc3e14ac6be7f1274b98e8086b762f0afb41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b8fd54a878d14c11b863508a87f5dffb975ff193a752947176d5a5307648bc13a62f7203658c2679434b0cb8f3414ebf13385d7e82c356191258c480e21a8620b202fbf561f16380d1e29e5df1b578f6c162a946a14e17f6b13f52d3d0d59fc0a09e2bbbd
  | 8, 0 => 0xb762f0af0d59fc0a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x6b
  | 4, 0 => 0x3415c1a56d0a0c73eb18b6fe7cf43650d1a2ee7b7a88e8
  | 5, 0 => 0x7caddaea02aae1777e3b21819bcd20f6012a004ad00b416b2b6ba850035ded02cf26c70815d45a045b060742740c616fd0c42495b6f36805
  | 5, 1 => 0xa035a66991e6b76789e48010466264b03041b49dc7ca02847a00315ba1428617eda84ab4e2806a1221b687326b90d428199a5345b6abb24b
  | 5, 2 => 0x818dddf0b19b500d58b9aa1019325e115d5317e785a045c5978e212e084c05ea3433c0a816c2e7b7e5538ef7136881a74f62ef0950ac3184
  | 5, 3 => 0x28559299ddc832e1ab900b14f
  | 6, 0 => 0xa18e8b0c10b0d2e188842c74c8d0a15304181068438302a75d21b83383069f263061c18300190e102b77a489a62eba40050142bda048311
  | 6, 1 => 0x24347922c7060622300942e35e0408010250851ba4224498c0a31e962e7062b249810c44000960a30900227ce3c0c0958a1e14b113e44086
  | 6, 2 => 0x2458250a04c01108003112e44286a010604321501f4c9c2862e191113218b84a010c862e0400c1814791180429c18000120c1460c0c64288
  | 6, 3 => 0x2218691641421b08186279019b9124642910044baa0c1031f22302a2524829d78b83204464e0c221860c4e8499638b8b050c21e8e2e14882
  | 6, 4 => 0x2c18891484e81a241020608f0f9f2614886480099108808ae2430f911a108841a1429a1aac2843e30e8d2f41b82227840024146040834c96
  | 6, 5 => 0x132244f9d1a142171a308bc4618e4818f46160430c920004991
  | 7, 0 => 0x80000410000143020c04000000810202040800a000800a000020c00000000400006042800018000
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_234 roots_234 7 s ws hint
  | 1 => checkCutEntry dom_407 roots_407 7 s ws hint
  | 2 => checkCutEntry dom_512 roots_512 7 s ws hint
  | 3 => checkCutEntry dom_522 roots_522 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_523 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_234 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_407 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_512 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_522 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_523 goalM u ys) : RunD dom_523 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_523 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 20 0 = true)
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 137 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 137 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 149 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 149 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 2 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 0 = true)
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
def RootG (s : Nat) := ((roots_523.map (· &&& dom_523)).sublists.all
  (rootCheck dom_523 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_523 roots_523 goal_523 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_523

theorem low_523 : Lower dom_523 roots_523 goal_523 9 := S_523.noCircuit

def dom_525 : Nat := 0xffffffff00000000
def goal_525 : Nat := 0xfafaf87000000000
def roots_525 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_525 : Lower dom_525 roots_525 goal_525 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000, 38, 39)] (by decide +kernel) (by decide +kernel) low_239

def dom_526 : Nat := 0xffffffff00000000
def goal_526 : Nat := 0xfafaf87000000000
def roots_526 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_526
def pairsG : List (Nat × Nat) := [(50, 54), (40, 44), (33, 49), (58, 59), (42, 46), (48, 49), (48, 52), (41, 57), (50, 51), (41, 43), (35, 51), (34, 38), (56, 57), (42, 43), (39, 55), (56, 60), (35, 43), (33, 37), (58, 62), (39, 47), (32, 36), (41, 45), (39, 37), (39, 38), (58, 63), (35, 55), (56, 62), (32, 49), (34, 54), (48, 53), (35, 59), (34, 46), (32, 44), (50, 59), (50, 55), (33, 53), (42, 59), (34, 51), (35, 47), (40, 43), (33, 57), (56, 61), (42, 47), (48, 57), (41, 61), (40, 57), (33, 43), (32, 52), (41, 47), (40, 60), (48, 51), (48, 60), (34, 43), (32, 38), (33, 51), (39, 63), (50, 62), (41, 59), (48, 54), (42, 62), (32, 37), (40, 45), (40, 46), (56, 59), (33, 45), (35, 37), (58, 54), (56, 44), (34, 36), (41, 49), (56, 49), (39, 43), (58, 46), (41, 44), (35, 38), (58, 60), (56, 52), (58, 51), (42, 38), (39, 53), (50, 38), (39, 46), (58, 43), (50, 52), (58, 57), (39, 45), (39, 54), (41, 37), (35, 49), (48, 36), (42, 44), (40, 36), (39, 51), (50, 49), (33, 36), (39, 36), (50, 63), (42, 63), (40, 62), (48, 62), (34, 55), (32, 53), (35, 63), (34, 59), (48, 61), (40, 61), (32, 57), (34, 47), (33, 61), (32, 43), (33, 47), (40, 47), (32, 51), (32, 60), (33, 55), (56, 63), (34, 62), (33, 59), (32, 46), (32, 45), (32, 54), (48, 55), (41, 63), (48, 59), (40, 59), (35, 46), (56, 53), (42, 54)]
def r1sG : List Nat := [0x32, 0x28, 0x21, 0x3a, 0x2a, 0x30, 0x30, 0x29, 0x32, 0x29, 0x23, 0x22, 0x38, 0x2a, 0x27, 0x38, 0x23, 0x21, 0x3a, 0x27, 0x20, 0x29, 0x27, 0x27, 0x3a, 0x23, 0x38, 0x20, 0x22, 0x30, 0x23, 0x22, 0x20, 0x32, 0x32, 0x21, 0x2a, 0x22, 0x23, 0x28, 0x21, 0x38, 0x2a, 0x30, 0x29, 0x28, 0x21, 0x20, 0x29, 0x28, 0x30, 0x30, 0x22, 0x20, 0x21, 0x27, 0x32, 0x29, 0x30, 0x2a, 0x20, 0x28, 0x28, 0x38, 0x21, 0x23, 0x3a, 0x38, 0x22, 0x29, 0x38, 0x27, 0x3a, 0x29, 0x23, 0x3a, 0x38, 0x3a, 0x2a, 0x27, 0x32, 0x27, 0x3a, 0x32, 0x3a, 0x27, 0x27, 0x29, 0x23, 0x30, 0x2a, 0x28, 0x27, 0x32, 0x21, 0x27, 0x32, 0x2a, 0x28, 0x30, 0x22, 0x20, 0x23, 0x22, 0x30, 0x28, 0x20, 0x22, 0x21, 0x20, 0x21, 0x28, 0x20, 0x20, 0x21, 0x38, 0x22, 0x21, 0x20, 0x20, 0x20, 0x30, 0x29, 0x30, 0x28, 0x23, 0x38, 0x2a]
def r2sG : List Nat := [0x36, 0x2c, 0x31, 0x3b, 0x2e, 0x31, 0x34, 0x39, 0x33, 0x2b, 0x33, 0x26, 0x39, 0x2b, 0x37, 0x3c, 0x2b, 0x25, 0x3e, 0x2f, 0x24, 0x2d, 0x25, 0x26, 0x3f, 0x37, 0x3e, 0x31, 0x36, 0x35, 0x3b, 0x2e, 0x2c, 0x3b, 0x37, 0x35, 0x3b, 0x33, 0x2f, 0x2b, 0x39, 0x3d, 0x2f, 0x39, 0x3d, 0x39, 0x2b, 0x34, 0x2f, 0x3c, 0x33, 0x3c, 0x2b, 0x26, 0x33, 0x3f, 0x3e, 0x3b, 0x36, 0x3e, 0x25, 0x2d, 0x2e, 0x3b, 0x2d, 0x25, 0x36, 0x2c, 0x24, 0x31, 0x31, 0x2b, 0x2e, 0x2c, 0x26, 0x3c, 0x34, 0x33, 0x26, 0x35, 0x26, 0x2e, 0x2b, 0x34, 0x39, 0x2d, 0x36, 0x25, 0x31, 0x24, 0x2c, 0x24, 0x33, 0x31, 0x24, 0x24, 0x3f, 0x3f, 0x3e, 0x3e, 0x37, 0x35, 0x3f, 0x3b, 0x3d, 0x3d, 0x39, 0x2f, 0x3d, 0x2b, 0x2f, 0x2f, 0x33, 0x3c, 0x37, 0x3f, 0x3e, 0x3b, 0x2e, 0x2d, 0x36, 0x37, 0x3f, 0x3b, 0x3b, 0x2e, 0x35, 0x36]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x272727242424, 0x272727252525, 0x272727262626]
def goalM : Nat := goal_526 &&& dom_526
def NN : Nat → Nat
  | 4 => 3
  | 5 => 9
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7e33299763ca4e4431f42729
  | 5, 0 => 0xdbed3bd2bbea86bd9679e0107ecc4d656f61021d5ab3510e0854d8be022c882d009e3c06
  | 6, 0 => 0xc5ee96e7be37fa2f
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xda944fea44ba654
  | 5, 0 => 0xcba435ba9405ca9415ecba45cba755fca945cb9425ca9845cb9725
  | 6, 0 => 0xcba945cba975
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xffffff0000000000ffffcccc00000000ffffcc0000000000ffff000000000000ff00ff0000000000f0f0f0f000000000cccccccc00000000cc00cc0000000000aaaaaaaa00000000aaaa0000000000007777777700000000555555550000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xde08830f2e9d7b6cef0f3e962524b3fbea1809dbb77ffdde8d9c0e76f7cdfd79ca08010b261d794c8d0c0e162504b1794a080109221d394c850c0a0625049169d40882060c947b6cea0336900524b29a00000000906280800080000000c84000a01008d3b57fed9609900476d3cd6d198000000204146904080004100104201824245040d1e286a302c1514842eb468400000000000000000000000000000000dfffffbf6e9d7b7dff7fffbfbd36bbffdbdbafbf2e1d795cfd3eaeb7bd14b97b5feff72c4a801269f66ffb892c3292e6ffffffff6f9d7f7fff7fffffff37bfff2bf77df9f36b849315fcc96ffadb4d65b5f7fef6dde2c6b37af3f5f9dafb6e96
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffffffff357ebbedefdfffffff2df7ffff7fffff315ffde4cffffffeff8dfffdff7fffff315eb9e4cfdffffeff0df7fddf3f17ff3158b8648fcebb3e7f04d5ed3cfaffcf04360b89eb9b7fd3c52db29ae7dedb7fceebdf1f7dab964db7fec853bf7de8df10476584cff544f6d78d6f193c78e8cf00060180cb9144d2c50d22185eadfff331b4a0e3b2d57ffe6b6b77ac5e2d17f33110a06082c43b3e6b0055ace1d2172ceffbdf7f7d2abb09bcf698f7a152000cce4b5f1c4d2a80019494885340821720efb89a7b300abb09287290e618212480311420e0825469b2480137acc3050030fbc9f4761464802c3ad24d6520c0e800cea7479b703144c180fb2a12
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x4688
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 16 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 16 0 = true)
def wireS (i : Nat) := if i < 16 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 16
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
  | 5 => 14
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa75eb75d4369f1ad0460a58c5ee96e7be37fa2fb433ea0599d3b75f8ec3435880e69d887715b0ad656bd49052fcb45639e8634f0be42015
  | 6, 0 => 0xc3c729e0aa8f4c3c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x90230810c0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 3 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_239 roots_239 5 s ws hint
  | 1 => checkCutEntry dom_412 roots_412 5 s ws hint
  | 2 => checkCutEntry dom_491 roots_491 5 s ws hint
  | 3 => checkCutEntry dom_514 roots_514 5 s ws hint
  | 4 => checkCutEntry dom_525 roots_525 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_526 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_239 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_412 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_491 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_514 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_525 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_526 goalM u ys) : RunD dom_526 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_526 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
def RootG (s : Nat) := ((roots_526.map (· &&& dom_526)).sublists.all
  (rootCheck dom_526 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_526 roots_526 goal_526 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_526

theorem low_526 : Lower dom_526 roots_526 goal_526 7 := S_526.noCircuit

def dom_527 : Nat := 0xffffffffffffffff
def goal_527 : Nat := 0xfafaf870fafff87f
def roots_527 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_527
def pairsG : List (Nat × Nat) := [(50, 54), (40, 44), (33, 49), (26, 27), (58, 59), (10, 14), (42, 46), (48, 49), (48, 52), (10, 11), (41, 57), (8, 12), (50, 51), (9, 11), (41, 43), (35, 51), (34, 38), (24, 25), (56, 57), (42, 43), (9, 25), (39, 55), (26, 30), (7, 15), (56, 60), (35, 43), (33, 37), (7, 23), (58, 62), (39, 47), (24, 28), (32, 36), (9, 13), (41, 45), (50, 18), (26, 18), (9, 1), (48, 16), (10, 2), (34, 2), (7, 3), (24, 16), (39, 37), (7, 6), (35, 3), (7, 5), (33, 1), (39, 38), (32, 0), (8, 0), (58, 63), (35, 55), (26, 59), (56, 62), (10, 46), (32, 49), (9, 45), (9, 27), (34, 54), (8, 13), (48, 53), (35, 59), (34, 46), (32, 44), (50, 59), (50, 55), (33, 53), (8, 44), (10, 27), (42, 59), (7, 31), (9, 15), (34, 51), (24, 30), (35, 47), (40, 43), (33, 57), (24, 57), (56, 61), (10, 15), (42, 47), (48, 57), (9, 29), (41, 61), (8, 25), (40, 57), (33, 43), (32, 52), (41, 47), (9, 43), (40, 60), (8, 11), (48, 51), (48, 60), (34, 43), (32, 38), (10, 30), (24, 29), (33, 51), (10, 43), (9, 57), (7, 47), (24, 60), (39, 63), (50, 62), (26, 31), (8, 28), (41, 59), (48, 54), (42, 62), (32, 37), (40, 45), (7, 55), (8, 14), (40, 46), (26, 62), (24, 27), (56, 59), (33, 45), (35, 37), (58, 54), (32, 4), (56, 44), (58, 27), (35, 19), (42, 14), (9, 5), (41, 13)]
def r1sG : List Nat := [0x32, 0x28, 0x21, 0x1a, 0x3a, 0xa, 0x2a, 0x30, 0x30, 0xa, 0x29, 0x8, 0x32, 0x9, 0x29, 0x23, 0x22, 0x18, 0x38, 0x2a, 0x9, 0x27, 0x1a, 0x7, 0x38, 0x23, 0x21, 0x7, 0x3a, 0x27, 0x18, 0x20, 0x9, 0x29, 0x32, 0x1a, 0x9, 0x30, 0xa, 0x22, 0x7, 0x18, 0x27, 0x7, 0x23, 0x7, 0x21, 0x27, 0x20, 0x8, 0x3a, 0x23, 0x1a, 0x38, 0xa, 0x20, 0x9, 0x9, 0x22, 0x8, 0x30, 0x23, 0x22, 0x20, 0x32, 0x32, 0x21, 0x8, 0xa, 0x2a, 0x7, 0x9, 0x22, 0x18, 0x23, 0x28, 0x21, 0x18, 0x38, 0xa, 0x2a, 0x30, 0x9, 0x29, 0x8, 0x28, 0x21, 0x20, 0x29, 0x9, 0x28, 0x8, 0x30, 0x30, 0x22, 0x20, 0xa, 0x18, 0x21, 0xa, 0x9, 0x7, 0x18, 0x27, 0x32, 0x1a, 0x8, 0x29, 0x30, 0x2a, 0x20, 0x28, 0x7, 0x8, 0x28, 0x1a, 0x18, 0x38, 0x21, 0x23, 0x3a, 0x20, 0x38, 0x3a, 0x23, 0x2a, 0x9, 0x29]
def r2sG : List Nat := [0x36, 0x2c, 0x31, 0x1b, 0x3b, 0xe, 0x2e, 0x31, 0x34, 0xb, 0x39, 0xc, 0x33, 0xb, 0x2b, 0x33, 0x26, 0x19, 0x39, 0x2b, 0x19, 0x37, 0x1e, 0xf, 0x3c, 0x2b, 0x25, 0x17, 0x3e, 0x2f, 0x1c, 0x24, 0xd, 0x2d, 0x12, 0x12, 0x1, 0x10, 0x2, 0x2, 0x3, 0x10, 0x25, 0x6, 0x3, 0x5, 0x1, 0x26, 0x0, 0x0, 0x3f, 0x37, 0x3b, 0x3e, 0x2e, 0x31, 0x2d, 0x1b, 0x36, 0xd, 0x35, 0x3b, 0x2e, 0x2c, 0x3b, 0x37, 0x35, 0x2c, 0x1b, 0x3b, 0x1f, 0xf, 0x33, 0x1e, 0x2f, 0x2b, 0x39, 0x39, 0x3d, 0xf, 0x2f, 0x39, 0x1d, 0x3d, 0x19, 0x39, 0x2b, 0x34, 0x2f, 0x2b, 0x3c, 0xb, 0x33, 0x3c, 0x2b, 0x26, 0x1e, 0x1d, 0x33, 0x2b, 0x39, 0x2f, 0x3c, 0x3f, 0x3e, 0x1f, 0x1c, 0x3b, 0x36, 0x3e, 0x25, 0x2d, 0x37, 0xe, 0x2e, 0x3e, 0x1b, 0x3b, 0x2d, 0x25, 0x36, 0x4, 0x2c, 0x1b, 0x13, 0xe, 0x5, 0xd]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x70707000000, 0x80808000000, 0x90909000000]
def goalM : Nat := goal_527 &&& dom_527
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 26
  | 7 => 38
  | 8 => 21
  | 9 => 6
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1681ebc4
  | 5, 0 => 0xfd74f749cd494bb86c645a924efaedc34844a37e
  | 6, 0 => 0xf72d733add511354d215ea13cf7b0b33cb073168c8aab6f1bf40087db3f8a25eb01f1d7fae60134ca87a668ea4ab4cb1a01e7eba95c9915c78c435b077b2171e6972bd5d5f80c647591e1344526850f936f48e1035aa446932c22e8d2f37af0319490e2911bcf51a
  | 7, 0 => 0xfe85d264f864dc77f5ad2c0ef03be62bed78d8feed2a2a1ad4861306c0f0d71cbcda590cb573943bae9ed653a7381182a29a0af99abebe1d954343d8941aa5cc8c833b6489d328a3845c63d27dab38cc7b81fc206c3c01d45e7af2565e007f1b5954abc0582310d4563b9aa75495d0a743afc99d42d071d137efd323357446e42d0ce1942b4cdf842a7f6c961005d7ca0611eb7303e8aec7
  | 8, 0 => 0xf7d668baf542c7dce2760958c98e47ffc5eaeea0c0a2a7ae9b67b39d993e76f18dbaa4a18b02f438684ad96a60c081b760a42f025fecffb25a0f56b14b43cfa04ac95c65480017ee3c8dd9ac2eb8b4e819b22bfc
  | 9, 0 => 0xf61649e1d43a869f8d2c30e477cbd1825b40b6ca3d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 52
  | 9 => 46
  | 10 => 40
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x9e26104
  | 5, 0 => 0x277da610594f38819657d120659da60f35678a06135
  | 6, 0 => 0x9df69851269da6144c4691f6944c867dd6d859369564cf20669de69851367da6144c269df6984cb695f58c20669da6144cf691f6984cb69df6984cd69df69850c69e07da613695f6944c867da6144c06
  | 6, 1 => 0x8df6932c869e27d8513695f4ca20667da6144c369564c818469df6944c867da6564c8695f4ce206695f6984cb69617d32066
  | 7, 0 => 0x8df69851321c09df69851368df6985132dc07da59320767dd69859309c07da658593691f75a6144dc07db698593699f6985931dc091f69851369df69859315c07da59320168df71859315e77da6164c8795f75a59321e37dd6944c87
  | 7, 1 => 0x1f6164c6099f698593207795f75a6144de77dd6964c870257da6144d809df6964c8699f6964c81de37dd6984cb79df75a61649df69859320170237da6132da77dd69855370257d64c819a57da6164c578df69851315e77dd6985137
  | 7, 2 => 0x7dd69859301e67da5d64c870237da51321a67da6164c9701f6985931da57d85932067
  | 8, 0 => 0x7da6164c160257dd69859370237dd69851370267da61759370008df69851368df75a6164c580008df59320660257da6164c870237dc6964c870237da6164c578df75a6164c880277dd69859370007da6164c260009df69859360267da6164c8700095f6164c66
  | 8, 1 => 0x95f6964c860237dc69859370237dd6964c870237d8593206700099f6964c86
  | 9, 0 => 0x237d859319808df6964c860257da6164da37dd69859370267da6164da37da6164c87
  | 10, 0 => 0x8df6985936
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaa0000aaaa0000888888888888888888808880888088805555555555555555333f333f333f333f33333333333333330f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f000f0000ff00ff00ff00ff000f000f000f000f0000ffff0000ffff00000000333f333f000000000f0f0f0f0000000000ff00ff00000000000f000f
  | 1 => 0xffff0000ffff0000ffff0000fff00000fff0fff0fff0fff0ff0fff0fff0fff0fff00ff00ff0fff0fff00ff00ff00ff00f0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f000f000ccccccccccccccccccccccccccc0ccc0ccc0ccc0ccc0ccc0aaaaaaaaaaaaaaaaaaaaaaaaaaa0aaa0aaaa8888aaaa8888aaaa8880aaaa8880
  | 2 => 0xfffffffffff0fff0ffffffffff00ff00fffffffff0f0f0f0ffffffffccc0ccc0ffffffff00000000ffffff00ffffff00ffffccccffffccccffffccc0ffffccc0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x108100a0000004402008bd002aa08000000100a0000000400000ad0028a000002f3ef74bfcb3eb3bdcf702ecd14f1bfbd6f6dd56fffe7f8fffab52b7c717fd87c676dc56bffe7a8c9ba34233c5166d86ffffff7fffffffffffff7bffdfdffffffffeff5fffffffbfffff52ffd75ffffffffeff5fffffffbfffff52ffd75fffff12c151a4f0c21547f489fda4aea1918512c05104f0c21507f48950a486019185f2c7ecbdcffd9dfcefcbfdd3aeb9ee66401204520a1422880b02021140122800401a065b0a14a2980b52025940522a280001002000000040000029000880000000000000000000000000000000000000
  | 1 => 0xd381342300262031034022c514611990d381342300262031034022c51461199ed3faefb0f3deaf80b76af5b79fe6e7afffeff5fffffffbfffff52ffd75fffffed3eae5b0f3deab80b76025b515e6e7aed3eae5b0f3deab80b76025b515e6e7a000100a0000000400000ad0028a00000000100a0000000400000ad0028a0000000000080000000000000840020200000398923a940018573645cbdcc3ae99279398923a940018573645cbdcc3ae99279290922a9000180700054ad4838e80278d0c108b4034c14c42308fd132eb0e404d0c108b4034c14c42308fd132eb0e404108100a0000004402008bd002aa08000000100a0000000400000ad0028a00000
  | 2 => 0xfffffffffffffffffffffffffffffffffffeffdfffffffbfffffd6fff77fffffbfe5f9a4f5eb5d67f4adfda6bfadd5d7bfedfbadf5ebdd77f4fdfdeebfedd7ffbfe4f984f5eb5d27f4add4a6b72dd5d7ed3ebf5b3f3feabb1b76027f515e7ffb3db933eb7003e773747cbfec7bef93f92d3933eb3003e2731074af6c79ee13f9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x18310a96103e7177329c00000836949c18310aac5b418df3221c11002aa8f21808310aa84b418cf3221c00002aa86218270e3541a4800208c4638aecd1410963d6c0c45634be710c998377ffc5169d86c6c0c45224be700c99836633c5160d865a30081c5a72393122937bfc0a1ef69c1830081c5a723931229353fc021ef69c0830081c5a72393122900000021ef69c5381500490800106148bfffc8c2191851000000410000100008353fc00009084e6c6c028cb418c88c943fdd3a6896a62d200040200140000080373fd401208001810000008100010020353fc00122208520000000000000000037bfc080000001000000000000000000353fc00000000
  | 1 => 0x19393fd734be737736bc022c5976959d09393fd734be737736bc00005976959deffffffbeffffeffff7cac03ffff6f7bbc7eafff7f7ffff9ebf753ff73defefebc7eaffb6f7ffef9eb7753ff73de6e7aac7eaffb6f7ffef9eb74000373de6e7af7cff7e3a58dc6cedd6ffffffde10963e7cff7e3a58dc6cedd6cac03fde10963a5cff7e3a58dc6cedd6c8403f5e10963393f3baddb418ff3667c99cc3ae9f279293f3baddb418ff3667c88003ae9f279293f3ba9cb418ef3667c88003ae96279d8f1cabe5b7ffdf73b9c75132ebef69cc8f1cabe5b7ffdf73b9c24032ebef69c18310abe5b7ffdf7329c11002abef69c18310abe5b7ffdf7329c00002abef69c
  | 2 => 0xeffffffffffffffffffcac03ffffffffadfffffffffffffffffc8403f7ffffffe7effffff7efffeffdfcac03ffedddf72dfffbfdffebfffff7fc8c02bfedf7ff05edf9fcf7eb7d2ff5fc8402b72dd5d7bd7fbfff7ffffffffffc022f7bfeffff393f3ffffffffff776fc9bec7bfff7fd393f3ffffffffff776fc8a2c7bfff7fd
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x5083000000284140000014208000000a102000000508080000028400000000c2040000006100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x4808200000234418000011a20a000008d10100000460808000014440800000a220000000491020000024880000001204100000024208000000e107000000708300000038414000001c202000000a107
  | 2 => 0x14071028000a038804000500c40400028062000000c489010000614480800030a240000018492020000c249000000035440400001a220a000009510100000488828000024441000001222040000091100
  | 3 => 0x2c2890000016124808000b092400000584820400028249000000a35480400051a240a000289520100014489028000a244810000511a40c000288d20500014289010000a1448000005090408000280e206
  | 4 => 0xa84890100054244800002a11a40c001508d205000a22490100051124800000d1aa40200068952010002c6890280016244814000b12240800058912020002c4890000016234818000b11a40a0005851202
  | 5 => 0x1aa0510280099354804004c82c402002640e201001300710080095048810004a81c40c002540e2010012a0310100095018800004a1a240a002448d205001222410200091038814004880c400001608d201
  | 6 => 0xd0282498006049144c00302480c600005648d201002b00510080115234814008a89240400454492000022a2410200114028810006c92a4020036416201001b205100800d8028804006a918402003540a206
  | 7 => 0x4c824241821741a234c04b20b12260459058913002c11a489829608d028c18b04681460a1e264d53010d1a20518286891038c14344880c6041a244063000d0a84698306854234c1434288146041a1440a300
  | 8 => 0xac00c489814648d028c16322a11a60b19124063028c8920318046414124c02300b09260518028483046eab005180b7416028c05b20b12260a9d068d53014e82c07180a6416344c15320b0a26049905851300
  | 9 => 0x33a4682c6039c2540e301ce11a03180e700a354c06ba468146035c0688d301ae01407180d6412124c0ab04880c60158028d1305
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
def CN : Nat → Nat
  | 5 => 4
  | 6 => 154
  | 7 => 624
  | 8 => 301
  | 9 => 42
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe7ac7cf5a61db82512c4fbc30d3aafce
  | 6, 0 => 0x71f7ad1a718c02e66f45d10a6e1699fc6e098bd66cd4214b6cc96d3769f9140b69904ec96651888d6539bec46144ead6600a72e35e007f1b5af487815ae91e10582310d455508efe5495d0a74de987784dd32b9b4c8ae2b24ba8dadd48fda285480017ee465d31f0430ea0fd42800f5342602d743f304adc3c8dd9ac3c57f9a43b325f3f3b24d16b373843af35fcbf1d349a21b33423a69433be0c9a2ce4c04629dc18c229578019294855652688a5bb223f99471fb4b1621d15178a1bb968751b30e09c19b22bfc195abcd31909367c17922143177c8878166ed1321105b1e8105d8bc90d1e0c320a35f65609a96fd406ab76cc0568136104225192000e8ef6
  | 6, 1 => 0xd6d4500ed3e664e0d32e08fad13bc0fccf566ce9cd56f15ccaca0e13ca6edb80c8ede4e4c7276a8cc7236effc6e45bf6c5eaeea0c23a8870c1fa41fcc0e9a985c0a2a7aebc3080faba858105b90539d9b7d2da9cb65312b3b2c5d286b06f2fbdaf51d989ad7aa9a7aa9d73bda947c278a7381182a5dc9715a306a831a24f56e89fae04fb9ecdde6a9b9fe3609b409e3d93f28d3b92e6956f925560699089f8128b02f438897ce163897b3f67894f68798851737487bf4f6086489ba184320f33836085c5823327268226c04e80eb0d427fd6063b7e9980217e33a3657cd04ac37c1f147a7bf9c0f47a2fa29279fed416790665c574bcc57d7453a7aa726cb05d
  | 6, 2 => 0xffb89cf4fe89c280fa038d18f9d70e96f8dfd5f6f7d668baf64279b8f549a3e9f4f197c3f3f9a04ff1b1f8f5f06c6022f04a4fabf015426aede2df18ed78d8feea867a33ea14fdece75d940fe641ddc0e4a90bece1e0aadce11bcbbfdf66fd53db4335cbd773a50d
  | 7, 0 => 0x1c8311b51c0e6cb21c02e4e51bf4b44a1b78160c1b5aa7ce1b4e194a1ab847d61a409fb91a141c8518dea9f7188f0b2a18054bf517ed39d917bb9a571788ef501788e3251747ce40173acac316a2410f1430b4c613a474e11332ca01132809e313181fe312ca7d2a12a7ef4f121247e411f0541311cd59051159fa1d1158bc8d114f891e1148cdc7109959ad10873aff103915950f856abc0ea1de430e5c2def0e19fdda0db34ce60daeef0b0d0b38da0c95bc360c79b8d20bd8f1a00b19a1d30aa2c7e60a62d623097d9607095f4a0808a8fb0e086b05f40777a26e07656877074d7544063d77d2046ebbb0046d45eb037a645a029a3e05007de607004c3e86
  | 7, 1 => 0x3af694ca3adbcc2e3ac9ad8039f2dbb639172b0f38a459d7382d8f7737f1618c378255a2373e431836dc39d83622fc1e35fdbf9935a62ada358231293565de743515066c34aeaf24345871ff33286112326960213152907e30f5ab8a302f8f992f7e29e22f22655a2f0cc4032ed106232eb8b4e82e14eb032cbfb75d2991341c2920d6ee290b947c27edaeb52772a74626f670d725c4720924df0668241af07f239a85c1235f781b232086c622fb216722e56fa722a39c5a227d2f8d225735b921da18342096603c202df90d2009c0211f8b0bd71f4677561ed2a98d1e3f84e71e0058df1dd17f9f1dc0ed751d9d28b51d6292551d03e1491cda810e1cc1c760
  | 7, 2 => 0x513f899f50e8874550b0fb605067a05650402a7e4fb750c94f93a52c4eef5b634e77288f4e6e8bcf4e3c11704e10be834dd32b9b4da171e74d28a2c64d21c7fb4c7de44c4c2a04e94bbfbeb24ac95c654a5e652c494e6a88488dbb29483be7674834c39b4821a6fa472f49f7470ee00b465d31f045bf65e7459d1a4f458feefb4561370c453b82d945303bb24458f2cf43b5db7642fc4e1d42a809fe4266f78e426118cd41c699194118691c40a60b37401b48293ff33be73fad42e13f9ec7003f312e433ef617243e8136503e5233833e40a1a23e2424c43e098a5f3dc46bba3d1fd1763d084ce73ce72ca13c8dd9ac3c67e9cc3c1fe1e43bed95723bbb8b30
  | 7, 3 => 0x6954d60168eb047d684bfce067adb0e3679b2929676bb23d6734a07f66f87fdc66918926666254656643ec1965df9c0164993ea4647af46864195644632afeaa62f6f5d962ddcc1362acb9866288f091627c5413626faee7621ee9a361c69d9161c17e1b61727cfb611c84f460a42f02605cf9925fecffb25fc4a3aa5f13a1b05e54f3745db6caca5d16f8cf5c7937295c3a24205c0eae545b60eb4b5b40b6ca5b04eb6c5aacd4df5a486b3759fda14059d8d2e558bc6462570229de563f71af56003eb955e1205e55afe7485588717055285395550c00e054d0e9c15498b4a95454d1905431b23f53c86a0552e1023b5281da565270e9b8519d67b3516fa747
  | 7, 4 => 0x7e4c98d37d6b8e997cb35c397c94dce27c8a058f7c723b297b97a5ea7b861d0e7b85016e7b3ccdc57a659af17a1a79087a0d21147a06cd1a79c53e6078fa5a257860e63977cbd182779c567a773a9c7c7720d11376f1fb2d7683297675c3d9a975c3c69675a42d477563827e754cffbc74ee7fdf74cd0bdf74bcc57d745d9d987440f11773ff25777369c58b72d95bf472a6dec17275780a7203c76870e83c3f70827fab707b7fa4704a4f117029630f6fa3a98d6f07c7836efc04706ed2a6bb6eb6de856e69341b6e0026636dfb2ed36d9115026d1b550a6c2a18386b8144326a8fd3f16a75a6d96a697e6b6a3a5f1d69acb95069904ec9696dcfbc69658b74
  | 7, 5 => 0x99885ab3993e76f198b76a5d989031fa9882e2a69811ba8397fef33797394b4896f77cf196d0bba09605221595b99e2f9564572093a6cc559325fcc193183aab92b6ac45917429fb905cc04390406d8e9032bced8fcf857b8fc876348f946e5c8f893e3e8ec451bd8eaae5848e3ad9088da648cf8d6b31b08d452c1b8d2c30e48d1c9ae08ce8b6c78ca6ef548b67488a8b1addd68af6ef678aeedef28ac431318aa7de7c8a475fed89f0af2c89ab953d89a4a62e87cc9a78879b61628773eb8a87299de48707c11f86bb989c85a1ba9e845637f2842e27318413062b8388e1cd8338a74282930f558222767f81c8c2f4808514b77f6ac6167ef04ed37eb3423b
  | 7, 6 => 0xba52c07eb9baf8dcb8f04debb83f5890b83b37d1b7be541bb758a4ccb737b8cab6c7113fb61f6ec1b5a9bb0bb50a798cb4b7ad7cb42a6de6b3562109b34d471eb2e61f3db2cbded0b2aa4fc4b28f99edb28e70d0b2708ed1b177d426b16c1065b0fe0b1dae7a07f8ae5db543ae094921ada685f3a97724a4a94faecca8f95e44a86ea390a7c8dcf2a7af40b0a7916477a77d7de0a76b4f4da74efc98a6ae84b7a699bdbfa697cd48a5ea9f91a4fa98f5a4c4d60ea4755945a34e91ada2ab898aa14a4ecda10bf6fba0e5f819a0ba24479f190a979ecb85e19e983b039e4ff7719cf6d7539c0207db9b9db1279b77c2189b4d69079abddb8b9aac9e129a7d97af
  | 7, 7 => 0xd579ee5dd53a0bc7d4f48f2ad4657237d456f126d44c5213d43a869fd4267159d41e742ed3ff0dd7d3b5450fd3953c53d379eceed335c8e7d2d17233d2cb527ed257e8b9d1b8de81d1adc1ced0b2fbe9cf9403e9cf43767acede2a67cd8357a1cd38e321cd19e6bdccd81dcccc98182ccc52d254cc2b5c7ccc247446cb03f229ca8f4463ca19f09eca04774ec9ea6d51c9ae3a29c98e47ffc98b03f2c9240959c913d4c4c8cea817c748c8efc6a09950c68acfd0c5c197f6c595eb9fc56b6317c4cca2acc4b98e87c4628c2dc08b5834bf033fcebdf619ddbdb1cb17bd56e32dbd53855abc83116dbbfcd59abbde6de5bbaec883bb6bf353bb3eb000ba6bf53c
  | 7, 8 => 0xec72facaec66b1a2ec540acdec3e3a98ebeaa680ebe60585eb496e81eb319ee3eaa65728eaa21083e9aa99bae99a86a9e97c4700e96f829be92139dee87b7b15e836ca65e8336057e7fd753fe7a1d2c5e7a19b88e70bc3dbe6f32fdde69febe0e69dbe93e69551c9e5ae65d4e542f83be4b758eae46f7636e33f4fa2e2f73a11e21be6e1e2128133e1e4d452e19b174de1909ee4dffb111edfe94487df66fd53df5d53addeeb28edde937b4ede91cd35dd8fb99fdd22f5f6dc851221db95469fdb742ae2da150cbbd97cde91d96c09f3d95feaead87f7bb1d8646927d7fdd228d7d5d77dd7c51096d7bcbfb8d7b6e0f7d79d9abed74f577dd74112a8d6dddb36
  | 7, 9 => 0xfffea3a6fec397e6fbcb785cfbc7748afbc60337fb99b443fb90b143fb359f15fae284f3fa8f86eef997b57cf92a868bf880c6d4f833943df7d8efe4f76e78d0f769155bf727ffc3f6724d1ef61649e1f6144ec5f5e5e62cf5c74da0f5872d2cf542c7dcf5118c29f4ee8542f4ad3575f391f779f31c9585f276d24ef1bbfcddf1af0ba7f0f34fdbf0eeb9e8f0b6b375f091b573f0857a5ff05e0487f04a4fabf03ee63af0029d09efee9e1aef14a663ee73db6eee28e0f9ee213bcaec817a3e
  | 8, 0 => 0x313507a630cd8a4230a3313130797d6f3002663c2fd35fd92ee5f83b2de5fa242d6782ad2d54bb612c4d451b2b5379482ad2a9b429e93d1727a4a97827928aca26c74c0625e0085925b2886d24f1d90e24ba3ed6241a19e721f40ce021a9023c20bd10b42070a6002019f95b1eb180c41eaec2be1cf1298c1cc9b3b41c7f660e1c1160c61c02e4e51af782c81ae554351a6beff41a51558f1a28899f1983ef5b1867ad141803566015dadce114755aa713a260fd126ac74e11c9fc590f1c517e0ecd7e060e50224f0db6ae630cf6d6570cd29d6b0b8bbf6b0b19a1d30b198ec00954eda10907828d082f241e07cb40340790ca2a076954520451cc9a03d6c52b
  | 8, 1 => 0x6b3d020a69904ec9697c39836952e2d969415288690b0d39688b911168273a5d67af13ba670bfc616608c4136430b85d63ff7f4763d8096f63716914630363cc628eab4b61ede0565f40357b5c6c86d75b17602058bcfd23567ab1f456713ef9555e780a5514da2a545907f8532b31af52e1023b52c6dafb52652dd551529dc450c1bb7d509cfade4fa888a84d2e4be94cae6cf64c8d80f44b36c4a049dfd61948a30f4847e5621747c656fb46f3f1d646cd9c5045d1eda1449d41de43cfd02243cb072842a809fe40fd5c893d084ce73d0508da3cc117773b4067bb3a1a9e3837a8b67b36a016f73661bf25363bc04336209e153265f79931b30d7c31701ec5
  | 8, 2 => 0xa99d0106a8fc3611a8fa3d0ba888922ba768100ea69e95f1a64e8b36a5ef21d7a5dd0329a38fee89a3091510a304b735a2729855a1eb8460a1cf80fca039bc459fb89e4d9f574e1a9e34edaf9dc6e8679a80d3c49a02cdee97b3be8395d3ae3195546bd094213f9093a06ffc913e368f911bcb618f95124e8ed4acb68dbf9f568cbedd858b1d15ca8adcf5568ac1d328877f470c8704d3d18644821285e77d9d85db428985b3ccb18544664484d2c17584d0ab2d84135e9584013fe783b31a7d824ebd7681a9d2f7819402c2813bcdaf8128f3f37cf79aef7a98c065779b444e74b31bd7745985b37278be2070e422b06ca48b736c96dad26c33a3606bf88c41
  | 8, 3 => 0xd4c65289d3d6fe7ad35f5289d277431ed20f18d0d175aa0ed111535acee4c42bcedaf033ce63f497cd52d7cdcccd458fcca5cfb7cb78c448cb5387c3cad7f953ca5896e9c8bac5fac8a2587dc88323f1c7bf284bc7abb727c634e73dc58557c3c4782d84c4628c2dc242cba7c2157f87c18ac36bc11b76cfbf942fc8be769f18be2c3e52bcc86f70bbaec883bb32f41db970b8a9b96ac126b8f04debb8db3bf4b83b37d1b7f96484b7d2f7b7b72fe05eb6c414e4b5ec2866b5e0fc76b3954d11b32747c9b25ec8e9b259a973b1d8d9dfb19e29acb1838f47b158ad0fb14a7c74b0b06ff8af99e6ccaf359018af1d0a4eae9fb3e9abf80939aba7945fab75d046
  | 8, 4 => 0xfee14d72febb539efe96364ffe3e3619fc4e4806faa3a2ccfa359d84f8efc2edf7a272fef71c65bbf7174645f46969daf42e45c1f05ab396ef2e9b0fedacebaceda087bdece124ddeccf062feb1c83beeb05af72eade399aea7e1bbfea26b1ebe9f6ba3be9877a69e91e322fe836ca65e7d7a280e7c6b1e2e7baf5ffe50d18f3e445238de3c453f9dde38353dc64a835db27b5cbdb152e11dae5b725dab6ff36da914b03d7fdd228d5fbd361d544585fd4f48f2a
  | 9, 0 => 0xfe971ab2f9554771f92dd199ee12c54deab44034e5f2c308c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e18795992c8d559437159c9393fe438ff96af68f8b65ae8302b3d669904ec962a89ff75df820a75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8988927f
  | 6, 0 => 0x77914d309881901a018f366f8f691074967584869491917c487e8c3082305e798f538099699036918a7c878e717491977658693c808f7c73668a8a4d8d8b7074
  | 6, 1 => 0x8b82728c456d696d707d75793a91678e4953734d30917c1091607770958f6e7d83908b82876610815074858f13916e7c6e318f6f7b7d3c458d8b7a6675937a80
  | 6, 2 => 0x53715a697238907b8c8f107d786f8e96536d3110669159939090
  | 7, 0 => 0x39072e300f2c43541f3f034c32694416682d47514e2b095d0d336827694d432c68292c2f2f4d6844320d2f5539282049605152695213184d476a0746513f394f
  | 7, 1 => 0x163b4c224c21304c394b3e2d30692c2918560d1f373368283b2b0f3d3a682c4f344c2229691656511040513f0d34294a2a513b4d685743375f294d15402b253f
  | 7, 2 => 0xd140744442f4e2a3d370d30062c13430d4f0d6c0f32290330510d2b022a3b2a2c3940323357622d0f4440275247323668223742552d3019220b2b5e3f2d5f2c
  | 7, 3 => 0x4074d2f3333683569183600066a6a086a093b684e5668342b3f353852633b2c51443b444c1e2f260f0e454b2d2b3b6a68252b2b2c293618562d376b290d0d47
  | 7, 4 => 0x280416063b2b07695543684c2907602a2d1c3f606a2251105152396022691332303922393f39403b4143524a3b070d2a47463b3f470568331a4c320457013727
  | 7, 5 => 0x22503f29692d5168394d444043696a13436a2c29524a45225630464d3b1668243f51222c366a162d2a69573d32232a2a2f072c29220d3e036a464e0d513b0619
  | 7, 6 => 0x5144653d614f2f274d183b4323445f2f03510f2d4c292c4c3b2d2a3957333368293e292b322f370a065f3745373b2b3f2b2851414030462c0644432a2b68512b
  | 7, 7 => 0x4d2a585557320b0d3e0d0d100c2a29162f684c2c070f15132a56392969691a4a2b6a5629042e3240223f3b521b084c4b5c0d48392b2c694e336a0d6a6b2c0d32
  | 7, 8 => 0xd6839294e514347446a560f6a0d4b4d6b3d163740470d69430d3b302960642c1854604c0f424c30513060424c305b544f432a4c4143696213402d0640222f27
  | 7, 9 => 0x3537060d0e2221470d224a2c00023f3b51681e11463e3051633346322d07370210692a12512d2d0743052b3332204622
  | 8, 0 => 0xd1a2109202108190c2025090e08171d0e1d0a081d1309080a220c0f091a1a120a0d190e090f00040908200f180908080e1a0c171e0907202508252518180408
  | 8, 1 => 0x180104170f041a1908090a0509090e081a191917000f0808091e21180f170f040a0f201812170917120c19020a0e180c170d060b191223230e21182009170f08
  | 8, 2 => 0x90821021719080a121e041217251808201d1d170f0d08251e090e17050e0808201320090f071a200c0c21080d080e0e0e2519200e23130e2009131808121704
  | 8, 3 => 0x42313170f0c0a180e1d0909090c130a1d03081723091d1821071e0a0f08041d09190f0f200f0708041d191a18200923191d2125090f11130a0908180e200f0d
  | 8, 4 => 0x8171e091e0e0818081d210a1e060c0808080e0e21210a220e0c230619040f121a2319210e1a1a0a2504171e22
  | 9, 0 => 0x60202060206060400020505000206040505020000020500000102000200060200020000000000050505
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_231 roots_231 9 s ws hint
  | 1 => checkCutEntry dom_240 roots_240 10 s ws hint
  | 2 => checkCutEntry dom_398 roots_398 9 s ws hint
  | 3 => checkCutEntry dom_415 roots_415 6 s ws hint
  | 4 => checkCutEntry dom_476 roots_476 8 s ws hint
  | 5 => checkCutEntry dom_509 roots_509 9 s ws hint
  | 6 => checkCutEntry dom_523 roots_523 9 s ws hint
  | 7 => checkCutEntry dom_526 roots_526 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_527 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_240 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_398 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_415 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_476 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_509 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_523 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_526 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_527 goalM u ys) : RunD dom_527 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_527 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 26 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 26 → Z 6 i = true := (range_split z6_0 z6_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 38 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 38 → Z 7 i = true := (range_split z7_0 z7_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 21 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 6 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 0 = true)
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
def RootG (s : Nat) := ((roots_527.map (· &&& dom_527)).sublists.all
  (rootCheck dom_527 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_527 roots_527 goal_527 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_527

theorem low_527 : Lower dom_527 roots_527 goal_527 11 := S_527.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18085040417790752895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_527.testBit r.val = true →
    roots_527.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_527.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_527, Avail mask256 roots_527 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_527 hfan 0 roots_527 roots_527 rfl hsup0
  set out := (execN C.gates roots_527).getD C.output 0
  have hout : out &&& dom_527 = goal_527 &&& dom_527 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_527.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_527 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_527 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_527).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_527)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_527).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_527 &&& mask256 = dom_527 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_527 = goal_527 &&& dom_527 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_527, hd63, hout]
  have hncT : ¬ IsConst dom_527 goal_527 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_527 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_527 roots_527 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_527, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_527 roots_527 0 roots_527 from rfl) hwsD
  have hL := low_527 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126775__k11_aux

theorem PEqualNP.Outside.V_meta_126775__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085040417790752895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085040417790752895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126775__k11_aux.upper, PEqualNP.Outside.V_meta_126775__k11_aux.lower⟩
