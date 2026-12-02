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
namespace PEqualNP.Outside.V_meta_126921__k11_aux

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

def dom_250 : Nat := 0xaa00
def goal_250 : Nat := 0x2800
def roots_250 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_250
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (15, 13), (15, 11)]
def r1sG : List Nat := [0x9, 0x9, 0xf, 0xf]
def r2sG : List Nat := [0xb, 0xd, 0xd, 0xb]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xf0f0f0b0b0b, 0xf0f0f0d0d0d]
def goalM : Nat := goal_250 &&& dom_250
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa7b54d8a8e5f4e3b4ead4518
  | 3, 0 => 0x8e5f4e3b4ead45180cf87be3
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0xe220b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000880022000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_250 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_250 == dom_250) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_250 goalM u ys) : RunD dom_250 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_250 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_250.map (· &&& dom_250)).sublists.all
  (rootCheck dom_250 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_250 roots_250 goal_250 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_250

theorem low_250 : Lower dom_250 roots_250 goal_250 4 := S_250.noCircuit

def dom_251 : Nat := 0xaa000000aa00
def goal_251 : Nat := 0x2a0000002800
def roots_251 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_251 : Lower dom_251 roots_251 goal_251 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa0000000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_250

def dom_269 : Nat := 0xaaaa0000aaaa
def goal_269 : Nat := 0x2a2000002820
def roots_269 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_269 : Lower dom_269 roots_269 goal_269 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa00, 3, 11)] (by decide +kernel) (by decide +kernel) low_251

def dom_272 : Nat := 0xaaaa
def goal_272 : Nat := 0x2820
def roots_272 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_272 : Lower dom_272 roots_272 goal_272 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00, 3, 11)] (by decide +kernel) (by decide +kernel) low_250

def dom_276 : Nat := 0xaaaa00000000
def goal_276 : Nat := 0x2a2000000000
def roots_276 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_276
def pairsG : List (Nat × Nat) := [(35, 43), (33, 37), (33, 41), (47, 43), (39, 37), (47, 45), (33, 43), (33, 45), (35, 37), (35, 41), (39, 43), (39, 45), (47, 37), (47, 41), (35, 45), (39, 41)]
def r1sG : List Nat := [0x23, 0x21, 0x21, 0x2f, 0x27, 0x2f, 0x21, 0x21, 0x23, 0x23, 0x27, 0x27, 0x2f, 0x2f, 0x23, 0x27]
def r2sG : List Nat := [0x2b, 0x25, 0x29, 0x2b, 0x25, 0x2d, 0x2b, 0x2d, 0x25, 0x29, 0x2b, 0x2d, 0x25, 0x29, 0x2d, 0x29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727252525, 0x2f2f2f252525, 0x2f2f2f292929]
def goalM : Nat := goal_276 &&& dom_276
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_276 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_276 goalM u ys) : RunD dom_276 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_276 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_276.map (· &&& dom_276)).sublists.all
  (rootCheck dom_276 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_276 roots_276 goal_276 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_276

theorem low_276 : Lower dom_276 roots_276 goal_276 4 := S_276.noCircuit

def dom_345 : Nat := 0x330000003300
def goal_345 : Nat := 0x220000003000
def roots_345 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_345
def pairsG : List (Nat × Nat) := [(9, 41), (44, 45), (8, 12), (9, 13), (40, 41), (44, 12), (9, 45), (8, 13), (8, 41), (40, 45), (40, 12), (44, 41), (44, 13), (9, 12), (8, 45), (40, 13)]
def r1sG : List Nat := [0x9, 0x2c, 0x8, 0x9, 0x28, 0x2c, 0x9, 0x8, 0x8, 0x28, 0x28, 0x2c, 0x2c, 0x9, 0x8, 0x28]
def r2sG : List Nat := [0x29, 0x2d, 0xc, 0xd, 0x29, 0xc, 0x2d, 0xd, 0x29, 0x2d, 0xc, 0x29, 0xd, 0xc, 0x2d, 0xd]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c0c0c0c]
def goalM : Nat := goal_345 &&& dom_345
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_345 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_345 goalM u ys) : RunD dom_345 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_345 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_353 : Nat := 0x333300003333
def goal_353 : Nat := 0x223000003030
def roots_353 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_353 : Lower dom_353 roots_353 goal_353 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x330000003300, 33, 41)] (by decide +kernel) (by decide +kernel) low_345

def dom_356 : Nat := 0x333300000000
def goal_356 : Nat := 0x223000000000
def roots_356 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_356
def pairsG : List (Nat × Nat) := [(44, 45), (33, 37), (33, 41), (32, 36), (40, 41), (44, 36), (32, 41), (32, 37), (40, 45), (33, 45), (44, 37), (44, 41), (40, 36), (33, 36), (32, 45), (40, 37)]
def r1sG : List Nat := [0x2c, 0x21, 0x21, 0x20, 0x28, 0x2c, 0x20, 0x20, 0x28, 0x21, 0x2c, 0x2c, 0x28, 0x21, 0x20, 0x28]
def r2sG : List Nat := [0x2d, 0x25, 0x29, 0x24, 0x29, 0x24, 0x29, 0x25, 0x2d, 0x2d, 0x25, 0x29, 0x24, 0x24, 0x2d, 0x25]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c242424]
def goalM : Nat := goal_356 &&& dom_356
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6f0cc14ae59a610
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00000000030300000000088880000000111100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9d310c212206ddf9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4b55f7abcfd73028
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_356 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_356 goalM u ys) : RunD dom_356 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_356 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_356.map (· &&& dom_356)).sublists.all
  (rootCheck dom_356 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_356 roots_356 goal_356 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_356

theorem low_356 : Lower dom_356 roots_356 goal_356 4 := S_356.noCircuit

def dom_442 : Nat := 0xcccc
def goal_442 : Nat := 0x840
def roots_442 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_442
def pairsG : List (Nat × Nat) := [(3, 11), (10, 11), (2, 6), (7, 6), (15, 11), (14, 6), (2, 11), (3, 6), (10, 6), (7, 11), (14, 11), (15, 6)]
def r1sG : List Nat := [0x3, 0xa, 0x2, 0x7, 0xf, 0xe, 0x2, 0x3, 0xa, 0x7, 0xe, 0xf]
def r2sG : List Nat := [0xb, 0xb, 0x6, 0x6, 0xb, 0x6, 0xb, 0x6, 0x6, 0xb, 0xb, 0x6]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x70707060606, 0xe0e0e060606, 0xf0f0f060606]
def goalM : Nat := goal_442 &&& dom_442
def NN : Nat → Nat
  | 2 => 1
  | 3 => 30
  | 4 => 45
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe0052711
  | 3, 0 => 0xee7bde8fbf19fccebc55948eb365ca25a7bef5499c52aa8b7805ed6077f4230577b0c04c735fc6c571fd9a95673db395578f22b1522cce8048a7b3353fd927313fb7e8cc3eeab66336e95cc8347c1d14313a8e5e2efd74602e9d11ea2887467425ad4781230ff05813f2ca9808867fda04e2a6c204678011
  | 4, 0 => 0xf5c15ef1ee7bde8fe26c8d62d70042a4b365ca25b19d8f3da8adc4d499b79f1293a23a6a8af3685a892a40998533de61717c5be2699aeeea69597ced61f534405ee8fabf5cc9761e5b7e78ea5ac4bf294f3e5e814af54d0c4988a9e23fd927313fb7e8cc3a14276036fe5b4336e95cc8304920142e9d11ea2b8437a726df1fd625ad4781252a32311fb310441f0d0acd1e92d4f81d3b31b517becfdf1766c56615a30a8f14df01e60e76fafd06fd7438043bb865
  | 5, 0 => 0xa8adc4d436e95cc825ad478115a30a8f0e76fafd
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7562
  | 3, 0 => 0x8921cd21c4389648e0549359210e0689371638e048f38121cd6480381648e358b38d644e2591381618dc4873
  | 3, 1 => 0x81644d8482324710d624438d640e2590381748dc589379610e065638164ce058a35920ce47963
  | 4, 0 => 0x20487381640e459224440205923920589459448448164824812247486059248e07d648144874816489481648548165124592404481f58e4
  | 4, 1 => 0x960592481648c481649148e0589481f48e481624845921c4481e594481f589481648740121c43022592381b592492048e401648435921024
  | 4, 2 => 0x816490402059138e059248a05924016244392048749205924860589481648d48165094616484481648149205914
  | 5, 0 => 0x92059240164843020592381648948165124
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80c0808080004c4c44cc444c444444000c0c0888040400cc00c800c00088004c
  | 1 => 0xc8c8c888c880c800c4c4c4c0c444c0ccc0c8c0c0c040c000888c888888808800
  | 2 => 0xccc8ccc0cc88cc80cc44cc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa18a188105e77ef5e75665221c72891462cd2892082890c5
  | 1 => 0xeb9eb9e38c30f7ef3ad76efdeb9e38c30c30adda99a18810
  | 2 => 0xfbbf3afbbf3ad76d32
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9ac000000fff9ac9ac9ac0006536530009ac9ac9ac0009ac
  | 1 => 0xfff6536536539ac9ac9ac9ac9ac9ac9ac000653653653653
  | 2 => 0xffffff653653fff653
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_442 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_442 == dom_442) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_442 goalM u ys) : RunD dom_442 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_442 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_442.map (· &&& dom_442)).sublists.all
  (rootCheck dom_442 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_442 roots_442 goal_442 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_442

theorem low_442 : Lower dom_442 roots_442 goal_442 6 := S_442.noCircuit

def dom_445 : Nat := 0xcccc00000000
def goal_445 : Nat := 0x84000000000
def roots_445 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_445
def pairsG : List (Nat × Nat) := [(34, 38), (42, 43), (35, 43), (47, 43), (39, 38), (46, 38), (34, 43), (46, 43), (39, 43), (35, 38), (42, 38), (47, 38)]
def r1sG : List Nat := [0x22, 0x2a, 0x23, 0x2f, 0x27, 0x2e, 0x22, 0x2e, 0x27, 0x23, 0x2a, 0x2f]
def r2sG : List Nat := [0x26, 0x2b, 0x2b, 0x2b, 0x26, 0x26, 0x2b, 0x2b, 0x2b, 0x26, 0x26, 0x26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x272727262626, 0x2e2e2e262626, 0x2f2f2f262626]
def goalM : Nat := goal_445 &&& dom_445
def NN : Nat → Nat
  | 2 => 1
  | 3 => 30
  | 4 => 45
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf23544ee
  | 3, 0 => 0xd4e0ed1acee0398ec775ecfbc3c904989425d50a9123127b84ee093383831984833e2bf1771d4d0e71ac1c7c6d08bb866c767db95bb776ec45b16c2a332e5c6b302f15b72fe91c4b2b98ebc72b20aad0242b1fe223e5267621186adc16146a5109fe066506b28a040375fa460311dfa502fcd9ae01862bab
  | 4, 0 => 0xff7c2ae3cee0398ec42529eebe13d90baf876d699bb4de409123127b905792d78b8f9ea284ee09338016595e7f63c35c771aea1b74847327735fcd87729a45d4690eec23689cdc8567ea468361f4a23760850da057a301ed55b1ec0b511af5ce4b4de0e0402726533fd859dc33f6407e31245ba32fe91c4b2fa9632a2e6c6fa62485005523e5267621cd00c21e5ae09f19249cb118810a80109050261088adf00df8f8e406b28a040672d0e301aa3bba01862bab
  | 5, 0 => 0xcee0398e905792d7690eec232fe91c4b1e5ae09f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7582
  | 3, 0 => 0x71314e17d837980cd84c334cf0cd84c1381e14e04c5381824e0653389844d8283389c60e260c381810e16133
  | 3, 1 => 0x81b1ce0613371828e1612381850e061234c50ce060b38174cd94c3361340dc60e385844ca1433
  | 4, 0 => 0x184c338184c8481844a461328340204c538184c6481f61346130c2481328546154c3481b61346984c34018283381828848184c740216133
  | 4, 1 => 0x8184c5481f4c5481858a48184ce48e04ce481f4ce486061348984c348184d148184cd481c613481828547dc613481838a48184c048a07d84
  | 4, 2 => 0x8a0613402061336164d14813385481855348584ce402061238184c348d8593401314338d84c347d84c349206134
  | 5, 0 => 0x2061338184c348184ce40184c3381f6134
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80c00000000080800000000080000000000044cc00000000444c000000004444000000004440000000004400000000004040000000000ccc000000000c0c0000000008880000000000cc0000000000c000000000004c00000000000c00000000
  | 1 => 0xc8c800000000c88800000000c88000000000c80000000000c4c400000000c0cc00000000c0c800000000c0c000000000c04000000000c0000000000088cc00000000888c0000000088880000000088800000000088000000000080cc00000000
  | 2 => 0xccc800000000ccc000000000cc8800000000cc8000000000cc0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9189188087f76e74e34a24a20a0757647314355110245245
  | 1 => 0xbbcbbc9b88a8dfbbfdbbc9b88a88a8b5db5db1c918808b5d
  | 2 => 0xfbedbafbedbacaa
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe31000000e31e31e31e31000e31fff1ce1cee31e31e31000
  | 1 => 0xfff1ce1ce1cee31e31e31e31e31000fff1ce1ce1ce1cee31
  | 2 => 0xffffff1ce1ce1ce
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_445 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_445 == dom_445) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_445 goalM u ys) : RunD dom_445 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_445 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_445.map (· &&& dom_445)).sublists.all
  (rootCheck dom_445 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_445 roots_445 goal_445 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_445

theorem low_445 : Lower dom_445 roots_445 goal_445 6 := S_445.noCircuit

def dom_446 : Nat := 0xcccc0000cccc
def goal_446 : Nat := 0x84000000840
def roots_446 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_446
def pairsG : List (Nat × Nat) := [(3, 11), (10, 11), (2, 6), (34, 38), (42, 43), (35, 43), (47, 43), (7, 6), (15, 11), (39, 38), (14, 6), (46, 38), (2, 38), (2, 11), (34, 43), (10, 43), (3, 43), (46, 43), (3, 6), (39, 43), (15, 43), (34, 6), (35, 38), (35, 11), (10, 6), (42, 38), (42, 11), (7, 11), (7, 38), (14, 11), (14, 38), (15, 6), (47, 11), (46, 6), (47, 38), (39, 6), (2, 43), (14, 43), (3, 38), (10, 38), (7, 43), (34, 11), (42, 6), (35, 6), (15, 38), (39, 11), (46, 11), (47, 6)]
def r1sG : List Nat := [0x3, 0xa, 0x2, 0x22, 0x2a, 0x23, 0x2f, 0x7, 0xf, 0x27, 0xe, 0x2e, 0x2, 0x2, 0x22, 0xa, 0x3, 0x2e, 0x3, 0x27, 0xf, 0x22, 0x23, 0x23, 0xa, 0x2a, 0x2a, 0x7, 0x7, 0xe, 0xe, 0xf, 0x2f, 0x2e, 0x2f, 0x27, 0x2, 0xe, 0x3, 0xa, 0x7, 0x22, 0x2a, 0x23, 0xf, 0x27, 0x2e, 0x2f]
def r2sG : List Nat := [0xb, 0xb, 0x6, 0x26, 0x2b, 0x2b, 0x2b, 0x6, 0xb, 0x26, 0x6, 0x26, 0x26, 0xb, 0x2b, 0x2b, 0x2b, 0x2b, 0x6, 0x2b, 0x2b, 0x6, 0x26, 0xb, 0x6, 0x26, 0xb, 0xb, 0x26, 0xb, 0x26, 0x6, 0xb, 0x6, 0x26, 0x6, 0x2b, 0x2b, 0x26, 0x26, 0x2b, 0xb, 0x6, 0x6, 0x26, 0xb, 0xb, 0x6]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0x70707060606, 0xe0e0e060606, 0xf0f0f060606]
def goalM : Nat := goal_446 &&& dom_446
def NN : Nat → Nat
  | 2 => 1
  | 3 => 22
  | 4 => 36
  | 5 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8c6f45b8
  | 3, 0 => 0xdb289745bcbde662ba8e1551ad647d639435ad9d8ee832da7ee40ccf7c0ebcb778a493ae664df88960220f405439aac74d35d849494458804813129047de59823e50336c32c7f492308f578628b3d14524c9d2f813ecb3b6
  | 4, 0 => 0xc8350c37bc1f39d7ac1b13cca36e14959713b6cf891b55bd82ed039173faeaa972e8dd8672c6477e70eb59de6d2b41dd4ffe03dd4d81e93448f2053a43ee01ea40a9d6433defab533850e22735d5477e357b920f33c745d7271b908224765e5c207d66c81f0a40011ef15ef517b6603313c30efc13492e221272afa011d7e0b20e21684a079254d004ca97bd014c8daa
  | 5, 0 => 0x6587e92449546d782c55b2de194784b9
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7982
  | 3, 0 => 0x8531ce3507361444df61238d828df758361430e460b365410d8503391d60d4404385b50da502385750e38183
  | 3, 1 => 0x61310d8506328710d8500389850d85933
  | 4, 0 => 0x23614392160a4858289485848f4860594485f614485850d40212873615504485c61448585054858513485848a48543c749a161448185044
  | 4, 1 => 0x614102486060a49585944018284396150749646144858554481d61448d850f46142844858501485858a46141c4485c60a4021613385850e4
  | 4, 2 => 0x86050f461650448541c448585084
  | 5, 0 => 0x8585044018504396161448585944
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080000080808000000080004c4c00004c4c4c0000004c0044cc000044cc4444000044444400000044004040000040400c0c00000c0c04cc000004cc04040000040400cc000000cc00c8000000c800c0000000c0008800000088004c0000004c
  | 1 => 0xc8880000c888c8800000c880c8000000c800c4c40000c4c4c4c00000c4c0c0cc0000c0ccc0c80000c0c8c0c00000c0c0c0400000c040c0000000c00088cc000088cc88880000888888800000888088000000880080cc000080cc80c0000080c0
  | 2 => 0xccc80000ccc8ccc00000ccc0cc880000cc88cc800000cc80cc040000cc04cc000000cc00c8c80000c8c8
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb10d981803c09005801001404ef267e7fc3f44a267028c126ffa7feffebf46b26722fc1e44a267028c12402260020c000ed007e5f03f2fd81fedf2bf06900720f01e2b5818ed72ad294818cd02a1210818080280294818cd02a10a5000e5702d
  | 1 => 0xf96ff8df0fe1f12ff81a0fc0d027e0120d40f7bfff3affdef5afff1a8fd2fb7ff8ff7fedf96ff8df0fe1f12ff81a0fc0d027e0120d40d027e0120d40bb5d98fd73edb94d98dd03e1b10d981803c0900580100140bb5d98fd73edb10d981803c0
  | 2 => 0xfdefffdf8ff3f5afff1a8fd2fdefffdf8ff3f5afff1a8fd2d6b7e732fd5ed4a7e7128d52f96ff8df0fe1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffffffffffff63312c9be1739cced3641e8c9cced3641e8c0000000000009cced3641e8c63312c9be1739cced3641e8c0000000000009cced3641e8c9cced3641e8c9cced3641e8c0000000000009cced3641e8c
  | 1 => 0x63312c9be17363312c9be17363312c9be1739cced3641e8c9cced3641e8c9cced3641e8c9cced3641e8c9cced3641e8c9cced3641e8c000000000000ffffffffffff63312c9be17363312c9be17363312c9be1739cced3641e8c9cced3641e8c
  | 2 => 0xffffffffffffffffffffffff63312c9be17363312c9be17363312c9be17363312c9be173ffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x234042000c124800000a100000184000000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 39 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 39 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 39 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 39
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
  | 4 => 3
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xed0fe302a67cb85a49546d783850e227357b920f
  | 4, 0 => 0xa67cb85a6587e9243ea02f56
  | 5, 0 => 0xa67cb85a3ea02f56
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x109c
  | 4, 0 => 0x10
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_442 roots_442 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_446 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_442 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_446 == dom_446) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_446 goalM u ys) : RunD dom_446 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_446 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 22 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 22 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 36 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 36 → Z 4 i = true := (range_split z4_0 z4_24)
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
def RootG (s : Nat) := ((roots_446.map (· &&& dom_446)).sublists.all
  (rootCheck dom_446 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_446 roots_446 goal_446 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_446

theorem low_446 : Lower dom_446 roots_446 goal_446 6 := S_446.noCircuit

def dom_514 : Nat := 0xf0000000f000
def goal_514 : Nat := 0x200000003000
def roots_514 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_514
def pairsG : List (Nat × Nat) := [(44, 45), (14, 12), (15, 13), (47, 45), (44, 12), (14, 13), (46, 45), (44, 13), (15, 45), (46, 12), (47, 13), (15, 12), (14, 45), (46, 13), (47, 12)]
def r1sG : List Nat := [0x2c, 0xe, 0xf, 0x2f, 0x2c, 0xe, 0x2e, 0x2c, 0xf, 0x2e, 0x2f, 0xf, 0xe, 0x2e, 0x2f]
def r2sG : List Nat := [0x2d, 0xc, 0xd, 0x2d, 0xc, 0xd, 0x2d, 0xd, 0x2d, 0xc, 0xd, 0xc, 0x2d, 0xd, 0xc]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0xf0f0f0c0c0c, 0x2c2c2c0c0c0c]
def goalM : Nat := goal_514 &&& dom_514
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
  | 0 => 0x19b67fb74d0c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x452400035ed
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_514 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_514 goalM u ys) : RunD dom_514 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_514 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_514.map (· &&& dom_514)).sublists.all
  (rootCheck dom_514 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_514 roots_514 goal_514 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_514

theorem low_514 : Lower dom_514 roots_514 goal_514 4 := S_514.noCircuit

def dom_535 : Nat := 0xf0f000000000
def goal_535 : Nat := 0x207000000000
def roots_535 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_535
def pairsG : List (Nat × Nat) := [(44, 45), (44, 36), (39, 37), (47, 45), (39, 38), (46, 38), (44, 38), (44, 37), (46, 45), (39, 45), (47, 37), (46, 36), (39, 36), (47, 38), (46, 37), (47, 36)]
def r1sG : List Nat := [0x2c, 0x2c, 0x27, 0x2f, 0x27, 0x2e, 0x2c, 0x2c, 0x2e, 0x27, 0x2f, 0x2e, 0x27, 0x2f, 0x2e, 0x2f]
def r2sG : List Nat := [0x2d, 0x24, 0x25, 0x2d, 0x26, 0x26, 0x26, 0x25, 0x2d, 0x2d, 0x25, 0x24, 0x24, 0x26, 0x25, 0x24]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727242424, 0x2c2c2c242424, 0x2e2e2e242424]
def goalM : Nat := goal_535 &&& dom_535
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd641621ad083151fb924285b9cfc66c599af5b668964f0d7501ff5822fb597a91d5f86620cbb6c07
  | 4, 0 => 0x9cfc66c5501ff582
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8313650396538633854385138653632363038733
  | 4, 0 => 0x86338653
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0a000000000f00000000000d0d000000000c0c000000000a0a00000000080800000000050500000000050000000000030300000000000f000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffedebffffff3cb61cb61c49e349e300c31214
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x478d0309b8722070478d0000b8720000df8ffcf6
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_535 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_535 goalM u ys) : RunD dom_535 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_535 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_535.map (· &&& dom_535)).sublists.all
  (rootCheck dom_535 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_535 roots_535 goal_535 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_535

theorem low_535 : Lower dom_535 roots_535 goal_535 5 := S_535.noCircuit

def dom_536 : Nat := 0xf0f00000f0f0
def goal_536 : Nat := 0x207000003070
def roots_536 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_536 : Lower dom_536 roots_536 goal_536 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000, 12, 44)] (by decide +kernel) (by decide +kernel) low_535

def dom_584 : Nat := 0xff000000ff00
def goal_584 : Nat := 0x2a0000003800
def roots_584 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_584 : Lower dom_584 roots_584 goal_584 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa00, 10, 11)] (by decide +kernel) (by decide +kernel) low_251

def dom_587 : Nat := 0xff00
def goal_587 : Nat := 0x3800
def roots_587 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_587 : Lower dom_587 roots_587 goal_587 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00, 10, 11)] (by decide +kernel) (by decide +kernel) low_250

def dom_590 : Nat := 0xff000000ff00
def goal_590 : Nat := 0x2a0000003800
def roots_590 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_590
def pairsG : List (Nat × Nat) := [(9, 41), (10, 11), (44, 45), (8, 12), (9, 11), (42, 43), (9, 13), (40, 41), (14, 12), (47, 43), (15, 13), (15, 11), (47, 45), (44, 12), (9, 45), (8, 13), (40, 43), (9, 43), (8, 11), (10, 43), (8, 41), (40, 45), (46, 43), (42, 41), (15, 43), (14, 13), (42, 11), (40, 12), (44, 41), (46, 45), (10, 12), (44, 13), (9, 12), (14, 11), (15, 45), (46, 12), (47, 13), (15, 12), (47, 41), (47, 11), (8, 43), (8, 45), (42, 45), (10, 41), (14, 43), (40, 13), (40, 11), (14, 45), (44, 43), (10, 13), (46, 13), (46, 41), (42, 12), (46, 11), (15, 41), (47, 12), (10, 45), (44, 11), (14, 41), (42, 13)]
def r1sG : List Nat := [0x9, 0xa, 0x2c, 0x8, 0x9, 0x2a, 0x9, 0x28, 0xe, 0x2f, 0xf, 0xf, 0x2f, 0x2c, 0x9, 0x8, 0x28, 0x9, 0x8, 0xa, 0x8, 0x28, 0x2e, 0x2a, 0xf, 0xe, 0x2a, 0x28, 0x2c, 0x2e, 0xa, 0x2c, 0x9, 0xe, 0xf, 0x2e, 0x2f, 0xf, 0x2f, 0x2f, 0x8, 0x8, 0x2a, 0xa, 0xe, 0x28, 0x28, 0xe, 0x2c, 0xa, 0x2e, 0x2e, 0x2a, 0x2e, 0xf, 0x2f, 0xa, 0x2c, 0xe, 0x2a]
def r2sG : List Nat := [0x29, 0xb, 0x2d, 0xc, 0xb, 0x2b, 0xd, 0x29, 0xc, 0x2b, 0xd, 0xb, 0x2d, 0xc, 0x2d, 0xd, 0x2b, 0x2b, 0xb, 0x2b, 0x29, 0x2d, 0x2b, 0x29, 0x2b, 0xd, 0xb, 0xc, 0x29, 0x2d, 0xc, 0xd, 0xc, 0xb, 0x2d, 0xc, 0xd, 0xc, 0x29, 0xb, 0x2b, 0x2d, 0x2d, 0x29, 0x2b, 0xd, 0xb, 0x2d, 0x2b, 0xd, 0xd, 0x29, 0xc, 0xb, 0x29, 0xc, 0x2d, 0xb, 0x29, 0xd]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xf0f0f0b0b0b, 0x2f2f2f0b0b0b, 0xe0e0e0c0c0c]
def goalM : Nat := goal_590 &&& dom_590
def NN : Nat → Nat
  | 3 => 2
  | 4 => 80
  | 5 => 138
  | 6 => 20
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc5c654572c317e64
  | 4, 0 => 0xd2752605cc19c740c3835e3dbd6b47f4bb445d91b972d2bcb7ffed38b67d839ab597cff4b48c14acb2662d28b14b0c78b05519c1a7c28935a7566e86a037e77798b2b87d919b761590c95e338dc0734d8b5ff2548ad15140846daa54838fb007821e5b3680361e8c7bd5626c7a9058b2788b617374be20047132519a70e31d3c6c5c45a26b369e166a8d5cbe69dce22769535abc675b9b4e66b259f662096a275cf3a5c159eabadb4eff9d884d9c3e13433070353f556d6d368fac0233f689bf2b77087e279c05b627270c211d54b76f1768680c171933ae15c4f4ef1478f69a13ac8e3b1323f42911e9f22710a3a355065c550e05cf79b9048b7517031cc4da
  | 4, 1 => 0xff1de28af8e79edef7348840f55bd074f50c9c16f28a1714eb688903e97efefde832c6c8e6d8dd75e6bd5775e24234e0de1439b5db979665d7e53937d523ffbf
  | 5, 0 => 0x6ea913a86de01c396bb731426ba11b7f6ace10e0675a1a8d65e46cef63f31a2063b5c25962b7e0a262096a275ed7c75b5d44fb2c5bcc4f68575a0e7a55e07f6648545e8f47aa842a4727a0a646d86c4844d516ef44795bc7441eb5c043cf81623f9528ed3e23023c3e1a95583e0d10483cc9464d3af064ec3a47ff743a320d8039d767793988331b37d18c87347c167530014a3a2f576fd52b77087e2994332c279c05b622b7d2dc21ee11a32186f95a2145ac2b212fba371e130edb1da3ebcd1d6aa9631d54b76f19c4db1718cb6dab16fef6f1161cd45b15c4f4ef14aad0201323f4291241d1930eaa351a0884a611067f7872065c550e04a9a34900b99fb5
  | 5, 1 => 0xe7655ac0e187029fdfde7c41dfd63247db9813bad7e8a2b1d65028cdd40d9fe9d3b2f9e2ca20ec66c98d3152c81d970dc68fd3a0c65b8e86c64c3b44c3a48dfabfbff5bfbf9af293be54ed29bd153d88bc04ecfdbb626938bb1f2aeeb57d595bb540d2cdb46bc672b35dc660b24113ecaf82c398ad3a31a6abfef828aaf98486a1b5d4aba08102209f5553b29efbb1479c13edc99805a974978e706194a460fb919b76159057ac1a8c47cc7a8aec515e8937298988b3816288127f3a8552914e8527b2f884d87e9a8437709e8435fad58217e89b7eefdb427ee6c0387e8c1a317e3ce5d37d48bc1a7aa7bb5478b2c99378659cc9781e4a0d76b64d7a75155f27
  | 5, 2 => 0xfe53c2a6fc282826f93f7e4af91f3d40f5a7e1d1f58c8f5ff22e79f3f1ccdf09f0411b95efae373e
  | 6, 0 => 0xf4c5f8c2f41c1e5df0eaf5faf0904ff3f0411b95d7e8a2b1d40d9fe9a590d77382c1c30072bdd5776790c52161b26d0048545e8f3ecb67b43e0d104835a8c3bc31c42b812561fc222186f95a128537e2
  | 7, 0 => 0xf4c5f8c2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xeaa90fabe43
  | 4, 0 => 0xc5a3084c4e3084eaa5d34eaa38c4e2a94e4e2a38c4aa06804f7a71a4c6a7174a8e30b4aa03804c605c84eaa8174d606884eaa80f4ffa71a4
  | 4, 1 => 0xa9c6804eaa68a468c2c84eaa89a481a2004eaa38a438c2c84a8e3054eaa7174ea05c84e6a80e4aa06c04eaa6894eaa3894a9a4c04e2a80e4
  | 4, 2 => 0xc6a9204ea06884eaa70e4ea03884e206884aea38c4eaa8ce480e2c84daa68c4eaa34c4c6a90c4d6a8174c6a8164e9a3084ea53884e8e3084
  | 4, 3 => 0x80e2054c605884aa98174ea26884c6a80f468c2054eaa74e4f2a81a438c2054aa06824e9a4c84eaa48e4aa06834c6c38c4dea81a4c6a5cc4
  | 4, 4 => 0xc6f9204a9a3004eaf70e4aa53804a8e3004da06884eaeaa54eaa5cc4e9c6884b0e30b4eaa8194aa06814aa05c04aa138c4a9138c4c6f74e4
  | 5, 0 => 0xc6a38c2940eaa38c4d71aa06971a9a50c502a68c2d31aa0689502a81a013ec6a80e502a38c2d31aa03895c6a80e2171bea68c5db1aa06940eaa8174c6fa8e3174aa03855
  | 5, 1 => 0xeaa960397aaa038c5038aa06931a9e38c502a80e2d2a80e30b503168c213fc6a80e503138c2133c6a38c5f71a9a3171bea80e5c6a68c2940eaa68c4f71a8e3140eaa94e4
  | 5, 2 => 0x3181a213181a3085c6a95c3971a9c38c5c6ea8e3140c603884c6580e217180e3085cf1aa03971aa068a5c6a80e1d40eaa81a4c6a8a0697dc6a80e5c6a80e2940eaa80e4
  | 5, 3 => 0xeafaa0697ac6a8175c6a81a617bc6a80e5eafaa03971a9238c502a68c1531aa06975c6a81c3971aa981a502a38c1500eaa6934c6a80e117aaa06885c6a8e03974c6a38c5
  | 5, 4 => 0xeb1aa5397ac6a38c5c6a8123971aa738c5aa068c157aaa0694502a80e152a9603855aa038c1571aa06805c6a38c2d71aa03865c6aa203971bea70e5ffaaa06971be03885
  | 5, 5 => 0xeb1aa0396a81a2055e31aa06940daa81a4c6f81a5171aa06955c6da8e3140eaa71a403a81a21318a06885cb1aa06971aa074e5c60694217ac6a68c5f7aaa0697181a4c85
  | 5, 6 => 0xaa06931571c2a80e5c6eaa58140c6a8174eb4aa03974aa780e5c6071a217dc606945c6e80e2171b6a80e5bea81a1540d6a81a4bea80e157aaa06975eaaa60697abaa80e5
  | 5, 7 => 0xf7181c697dc6e80e5daa81a5172c606885c6a81f3940c6a68c40206881500c6a38c4c6a94e3171be070e5c6a38c1571bee80e5eaa81a017ac6a6935d3180e216a81a5055
  | 5, 8 => 0xc6a81a417ac6a71a5c6a68c257ac606885c6a68c216a81c6855c6a9a06971a8e3085c6a80e316eaa03855
  | 6, 0 => 0xc6a80e3140c6a68c4031a8e313ac6a81a502a81a1534c6a80e5c6a81c6971baa80e503181a213dc6a81a503aaa06931aa06945c6a81a4d71bea81a5c6faa03971aa06885
  | 6, 1 => 0x31aa06931aa068c5031aa03931aa580e5
  | 7, 0 => 0xc6a81a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5500000077005500000055005500000044003300000033003300000000003000000030002200000022000f0000000f000a0000000a0003000000030000000000ff0000000000aa00000000007700000000005f00000000003f00000000003300
  | 1 => 0xcc0000004400cc0000000000c4000000c400c0000000c000aa000000bb00aa000000aa00aa000000a800aa000000a000aa0000008800aa0000000a00a8000000a800a0000000a0008800000088007700000077007700000000005f0000005f00
  | 2 => 0xfc000000fc00f5000000f500f3000000f300f3000000f000f30000000000f0000000f000f0000000c000f00000005000f00000000000ec000000ec00dd000000dd00d5000000d500d0000000d000cf000000cf00cc000000ff00cc000000cc00
  | 3 => 0xff000000fc00ff000000f500ff000000f000ff000000ec00ff000000dd00ff000000cc00ff000000c400ff000000c000ff000000a800ff000000a000ff0000008800ff0000005500ff0000003300ff0000000f00ff0000000000fd000000fd00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf3fff0bfeffe1fff3fff0afefda1aef3ffc0afee921a620163019837e0dd2016000982120842010000900020040000001000240519126f014cbfc0fb00000010002405100063010837c0d95429b27431ecd5b040002501024c515029b03421ec15b5029b03421ec15b1020b01401ec05b00003010016c059
  | 1 => 0xdbe9cda66c813228bc04d824c01220dfe9cfe67c81f224ec90fe23401f000c003f50116de590c000f501025e510c000f401001e000c000f401001e000c000f401001e0008000d1000252510c000f401001e000c000f401001e000c000f401001e00f3fff0bfeffe1ffa3d6408bce120a4f3fff0bfeffe1ff
  | 2 => 0xfff9cfef7c83f26ffffffefffdbfae6edf3ffbb77ffdd6edf0febb613f842ad60d8b86132846ed90feb3403f046ed90feb3403f046ad90dab24033042ad00d8b0403204dfe9cfe67c81f22ffffffefffdbfaeffffffefffdbfae6ed90feb3403f04dfeffff6fffdffbdfe9fff67dedf7bdfe9cfe67c81f22
  | 3 => 0xffffcfeffe93fa6ffffffefffdbfaeefdf4febfe13fa4ffffcfeffe93fa6ffffffefffdbfaeffffcfeffe93fa6ffffcfeffe93fa6efdf4febfe13fa4afd64fcbde13ea4afd64fcbde13ea4afd64fcbde13ea4fbfffdafefdb3aeabd67d9bcf7f2fdbbf6fd9fcfff2ffabd64d8bce132a4ffffffefffdbfae
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8962039ca00a548090002948002108000000000000000ddeae7dfab0f5cd5488e4430b05085996a63dea20f54cd4eae54b2b0d4c566959c215df0ab366959c215df0ab3448084010900081ab660bbce04ad5aa26609286048c528962039ca00a5482b040ab4c04291aab660bbce04ad5a8962039ca00a548
  | 1 => 0x11100014b02200011100014b0220000000000000000000000000000000ffffffffffffffff6fffd6b7ffdef7f6fffd6b7ffdef7d4fbf54b3fbd6e5769dfc635ff5ab7769dfc635ff5ab7b27f796a76fde76906a614a220d4442215182054f0a32ddeae7dfab0f5cd5488e4430b050856f959eb5ddf2bbb
  | 2 => 0xbb7f7bfef6fff7e996a63dea20f54cddeae7dfab0f5cdddeae7dfab0f5cd5488e4430b05085996a63dea20f54c100860420205004190862d6820710c100860420205004b27f796a76fde762b151ab4d4f2b3a09000294800210809000294800210866959c215df0ab3ab771bbcf4faf7a2215182054f0a32
  | 3 => 0xfffffffffffffffddfbf7dfbfbf7edddfbf7dfbfbf7edf6fffd6b7ffdef77f9dfef7dff7bbf769dfc635ff5ab75499f4431fb52a55499f4431fb52a5f6fffd6b7ffdef7d4fbf54b3fbd6e5769dfc635ff5ab75d99f6d79fb73adddfbf7dfbfbf7ed769dfc635ff5ab75499f4431fb52a5bb7f7bfef6fff7e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x142082840c5080091000c2081840c308004104042080840c1080000040000600008000080000
  | 1 => 0x13440e48800e103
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
private theorem wireChecked : ∀ i, 0 ≤ i → i < 64 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 64 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 64 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 64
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
  | 3 => 1
  | 4 => 72
  | 5 => 143
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc7eb2a90
  | 4, 0 => 0xdecb7704d7e8a2b1d77d3a76d65028cdd40d9fe9c873b007c498ad3fbd153d88b5260f40b24113ecb13223c0ae661124acb1c803abdfe26aa7aea7519efbb1479dffdc369d13749d9b20ae7f971cd80a965bc9029563bddb94a460fb90e752438cfc5df8876ab2cf82c1c30080f36965808552ea7ee6c03875e4596c689f36ea65e46cef6389d7ae5ed7c75b5afcc493589c439a575018475648b89453cc5d174fde550b4b1107c648545e8f456d7a4c44795bc73e3894163e0d10483a320d8037d18c8736ef070633dc4d0230014a3a2c9d41e6217eee95212fba371da3ebcd1af4367616fef6f1112ec3c80d01a10e0b0015db08d8649f05b9d14903b63386
  | 4, 1 => 0xfc4fef3efb0f8b08f874ec76f4c5f8c2f4c28f48f0eaf5faeab3e03ddf72992d
  | 5, 0 => 0x7b0b43077aeb7c8178f061ef770087d77698d83f72bdd57768e9da026790c521658d6fc861b26d005e4f8ca65c61edfb5767a50f55346f4e51596c864f9790374ab36f104959bf5848dbb7d6481f22ef46e350f143702bb541f598203ecb67b43dd3eff83d6335e33c3a56363b94a2ff3857193d35a8c3bc33dc4d02338ca1b13332729d31f307ef31cdc0f431c42b812de928b92d6f35f42bfe61c52b41ccde2a552f3e2a3c7c6d2a05fae028e85c602692d5a425c49cd02561fc2224c2e94d2218286021e364d41cfa93981b5743d91a0a1cd815c2e37414e6d57012b34551128537e211e7e0ac1124f83c0fdb90d00e65c3c708d3882e053ad24f0012a7d2
  | 5, 1 => 0xe9cbd253e91be10fe8abf069e66a8763e5d57ef0e2e0a638e10fea18e0eb74abde3f7916d6d78214d61aed2dd559f693cdfbef2ecd68341acce5b1a4ccc731f2cbce9a58ca8eeda4c96c2dcbc69c5c59c1ede18cc1b6974fbf8da97dbab70689b846c93ab771b00eb2055bb3b0d7dca7ac8ed7baabedd592aa9c58e6aa699e9ca9bf0648a8c2d51ba590d773a56c6206a4ee53aea385d11aa11350e69e7b86d49c6a1da39bad88bc9b6973299b60142d998f5d5397c8d292978511659583fded94d6a8fc9460f98f9259cd819222cf5c91663a75885b7c34881273668810fd9d876ffb75841e87e682c1c3007ecc46907e82be1c7d88c1217c8dcc5b7bf94cd5
  | 5, 2 => 0xfe79edc8fc4fef3ef87cb97bf4c5f8c2f46b52bbf41c1e5df2fe3abff1cf80a7f0eaf5faf0904ff3ef3f46abef1bc832ee356b34eb57385fea458a2b
  | 6, 0 => 0xea458a2be8abf069c96c2dcbc69c5c59a4ee53ae97c8d29255346f4e48dbb7d6481f22ef46e350f11b5743d9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0x282f290e80b02c8a0f1232240042423e046358b5818c085807a1cd4864c094870302c0ac0048507
  | 4, 1 => 0x204e33996b
  | 5, 0 => 0x9441000010000f210e40b00000444785e05808409000008a5004a90b44401d202102c11c20210a0
  | 5, 1 => 0x2000710180035a00ac045880001002080e12c4212bc80200e44a424000e26804c6042b2048859042
  | 5, 2 => 0x148f180252000121124
  | 6, 0 => 0x10800100400000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_251 roots_251 5 s ws hint
  | 1 => checkCutEntry dom_345 roots_345 4 s ws hint
  | 2 => checkCutEntry dom_514 roots_514 4 s ws hint
  | 3 => checkCutEntry dom_584 roots_584 6 s ws hint
  | 4 => checkCutEntry dom_587 roots_587 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_590 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_251 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_345 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_514 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_584 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_587 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_590 goalM u ys) : RunD dom_590 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_590 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 80 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 20 0 = true)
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
def RootG (s : Nat) := ((roots_590.map (· &&& dom_590)).sublists.all
  (rootCheck dom_590 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_590 roots_590 goal_590 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_590

theorem low_590 : Lower dom_590 roots_590 goal_590 8 := S_590.noCircuit

def dom_608 : Nat := 0xffff0000ffff
def goal_608 : Nat := 0x2a7000003870
def roots_608 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_608 : Lower dom_608 roots_608 goal_608 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 3, 11)] (by decide +kernel) (by decide +kernel) low_590

def dom_612 : Nat := 0xffff
def goal_612 : Nat := 0x3870
def roots_612 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_612 : Lower dom_612 roots_612 goal_612 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 5, 7)] (by decide +kernel) (by decide +kernel) low_442

def dom_613 : Nat := 0xffff
def goal_613 : Nat := 0x3870
def roots_613 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_613
def pairsG : List (Nat × Nat) := [(1, 5), (3, 11), (10, 11), (8, 12), (9, 11), (2, 6), (0, 4), (9, 13), (14, 12), (15, 13), (7, 6), (15, 11), (7, 5), (14, 6), (0, 5), (8, 13), (2, 11), (0, 6), (1, 11), (8, 11), (0, 12), (1, 13), (9, 5), (3, 6), (8, 4), (7, 13), (3, 5), (14, 13), (10, 6), (10, 12), (7, 11), (9, 12), (14, 11), (2, 4), (1, 4), (7, 4), (14, 4), (15, 12), (15, 6), (15, 5), (0, 11), (0, 13), (2, 5), (1, 6), (2, 12), (8, 6), (1, 12), (3, 13), (10, 13), (8, 5), (7, 12), (14, 5), (3, 4), (10, 4), (9, 4), (15, 4), (2, 13), (10, 5), (9, 6), (3, 12)]
def r1sG : List Nat := [0x1, 0x3, 0xa, 0x8, 0x9, 0x2, 0x0, 0x9, 0xe, 0xf, 0x7, 0xf, 0x7, 0xe, 0x0, 0x8, 0x2, 0x0, 0x1, 0x8, 0x0, 0x1, 0x9, 0x3, 0x8, 0x7, 0x3, 0xe, 0xa, 0xa, 0x7, 0x9, 0xe, 0x2, 0x1, 0x7, 0xe, 0xf, 0xf, 0xf, 0x0, 0x0, 0x2, 0x1, 0x2, 0x8, 0x1, 0x3, 0xa, 0x8, 0x7, 0xe, 0x3, 0xa, 0x9, 0xf, 0x2, 0xa, 0x9, 0x3]
def r2sG : List Nat := [0x5, 0xb, 0xb, 0xc, 0xb, 0x6, 0x4, 0xd, 0xc, 0xd, 0x6, 0xb, 0x5, 0x6, 0x5, 0xd, 0xb, 0x6, 0xb, 0xb, 0xc, 0xd, 0x5, 0x6, 0x4, 0xd, 0x5, 0xd, 0x6, 0xc, 0xb, 0xc, 0xb, 0x4, 0x4, 0x4, 0x4, 0xc, 0x6, 0x5, 0xb, 0xd, 0x5, 0x6, 0xc, 0x6, 0xc, 0xd, 0xd, 0x5, 0xc, 0x5, 0x4, 0x4, 0x4, 0x4, 0xd, 0x5, 0x6, 0xc]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x70707040404, 0xe0e0e040404, 0xf0f0f040404]
def goalM : Nat := goal_613 &&& dom_613
def NN : Nat → Nat
  | 3 => 24
  | 4 => 135
  | 5 => 171
  | 6 => 35
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee426bf8d59f22becafb3424ae689b36ab33ae97a9473b22a70942429e8ab5969c078e57937cd00971de025f69dd8fb6676658344d2205ba40aa1ff12b2fd3e329cdc0002903b9592780ea70162a4df7147e9b3013fa65ab0d53248c0149853e
  | 4, 0 => 0x41db33313f314eca3f068ca13db659053c61ec303bb865ab3b0c648c396353dc3806ceca3771e1b03676fec736256a65339e28573364bfeb31f61fc62fc96ca62d8eda5527e9d38f27e0093d27c5fe2227b8dd172227986c21b3201f2174f8fb1fa174e11eca19a51daf2e611c0241f51bed698d1b54f91b19fc82d019ec819d19d67b4318cb85b418a11137180ef8c715e0f042130e2b6d10d85e0210d6ae960fe63b500d3e0b3d0cf800640cf226410c4e6e960c3a79e40b9af12f0b65ffc60ad93f6509f34efc08d72790081bb48e07b612d207b038af06d78456068eea4006796b560659c8a004faa53f0486fcb904505548029b7d7002047e4101b4a4eb
  | 4, 1 => 0xcce1d6efc4ecc2b3c48a3d02c1e28794c105a494bdb89c89bd393c40baa294afb24afac2a8452132a7c60df3a799e608a6b978f7a4b7b9649de321fb9ae3023f99a28b5a97f109d8965137a0955bdb7193a49ec692e072ef912d8fc18fee08398e0d7c518d58ab938b8f244389ef744886a271aa85e558788557e30b82fc66117f594f1a7e1bf5c17b64d7047a960e327a89f7437a17618878aeea0a7833ba616f794e976c2d529e643afbeb6424596d633c3b8d61e08fd760c928125a0d0a5f5867515557ca7b92571baaae56b4fc7f545e86a8529fbe2150c8761a4bd6be204ba8d3bb49fb1a9249ef073f4986fb384962926a450e4c26448e31354427b5e2
  | 4, 2 => 0xe950085ae693b4aedb35ca76d7df9a20d46b8ac1cfec2387cfe8cc07
  | 5, 0 => 0x3293ba1f31f98e5331b0cbf9314f652930d1f0732fee52ea2fab61ce2f5377eb2f36074a2ddb7e3d2d67c3b42bbea3752b82f5842b715a4c2b271f32291aa70328c0d93d273f037526a67b4d227dbd7021734015216c16fe20f0a511203edcb2200ce9f61f26a9f51e311cea1dd4e1771d61e7081d1050c91c2d08dd1b420d331ab5d00e1a45ced319ac83911885c88618504d6f180ef8c716aa139c162f0a7b152448d8150a4d1b146a1acf1253030c11ffefaf112c74670d936ac00d8e8a300d8061020beded900ad08ab4099db7a1089226f5083e73700661108304b14ba2045bca0f03e5d6bb02cce419029b7d70023fdf7f020e0803011f22f1011e647d
  | 5, 1 => 0x8661ca497f27ef8d7e6ac9e37d22d46b7d10fe8f7c8199287c29055d7b4393f974a90c6474213426734e0a487196a67b6c4ab38f6c2171e56b5325e968fe141a68e64e6967a18f0865c02aa36533260963a460d7629bcbee60eeb05a607e3d115ff819185ec3515b5d9ccfd35c9d37fd5ad326f85a0ffe1c59359c2e58ec3e79564aec3f562f22c955913966549d31cb503b46f74f405e734e585ff34db81db44cbbf5f84c5a6ba449d96229497b129549713b8147c8a1054787b3ea452d393243cdc4ef421ae1c1420ed3d93fb0af133f5fefb93bce45783a9892aa3a6ec18139b675e137b0356236f8ce9f3530407c34b2cbc63495657d33c93b2f338c3d21
  | 5, 2 => 0xe6325e3bdd0a7983d75f251fd7415f7fd050727dce04f017cd79ab5ac85ef8b3c63d2030c4829310c3f58e76beb574a2be915829be2f6c48bc1f6e86b7c5eff9b6b800f5b2ca02fdb24ab761afb0b5b7aa91a335a7ce1c2ca5ffd896a4962e35a34b9f969d4d0ba59d475d54976f5b7b9662a8899615134e94c51dbf9436f7f19357cdea93373a38932c364e932486f191fdc3548d5fe1b18c5bc9c08b46172389f5db0688f09edc8897dc97
  | 6, 0 => 0xf4797094db2daeb8c43dd8e2b4665a5ab1e66574b14b8a75aa91a3359a7ddb1094c51dbf8f869cba8f0928048de2995f8a44af287fb617637b9564e86d341afe67cd1eb462e8833359359c2e4ed6c912496516d74245c65831a8c841272859aa2001c48e1e9b1bc61a03309d1885c88616bd3049158155f714c664a111013a8e0fdaabe90ae8b1660a64965c
  | 7, 0 => 0x57e3d3b016bd30490c3cc1b2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xa4fd21d25860f1d280690b0c38ab061d2868ceaac2074a0163a6b0b1d25844e9385870d58c3a30d21d22e08e9464a7529403
  | 3, 1 => 0xa52561d27e9ce92c2a7729483803011d28618edd28c76e9403
  | 4, 0 => 0x14a1c0384d46024a50d20c4a53e4334a520f9d4a474b014cb4a1274b74a12c4bd4a1a74a50d62b486b0b0c4a50d9ab4cb6a4214cb629484cb4a408486b06024
  | 4, 1 => 0xa4b0b104a4d4c964cb48e94490746024a51e1ab4a50de354a521a924a51579d4a50da8a4cb49d24490d4f8c46a586014cb4a548490746014c74a6c84b74a41d4
  | 4, 2 => 0xcb4a39b4014a00239b2218c4cb4a39c4a53e4254c70ddb34c73ddb54a5219964d14a1a44a4b0c824a53a41d4cb4a224490dda9649074b0c4bd4a3434b72160c4
  | 4, 3 => 0xc1206024cb4a0b54cb0d20c4cb4a8404a50da944a50d9ac4c6eda964a4f16024a50d6264c70da994a50d621486e960c4b54a1ac4a4f1a964a52192c4b54a1a44
  | 4, 4 => 0xcb79d2c4a94a1ac4a521c354bb6e9484cb0960c4a521d334a4d5216486eda904c70d60c486eda834a4b0b004010d20c3bced6024a50d61a4a52e19d490304024
  | 4, 5 => 0x76d4b0c4a5321ac4a5161ac4a50d2024cb49e2c4a4ece964b749dac4cb7a9464a50d3a4476d4b104c1489824a51da964a5216294a521aa84a5220024a4b12164
  | 4, 6 => 0xa4e56164c1529484a50d5244cb49fac4a4b13964014a1ab3c74a1ab4a5096024cb49eac4a5156274cb5a9484a509a964a5361bb4cb6240c476b06024a51a1a44
  | 4, 7 => 0xbd4a1a44a5364164c74a1a44c94a1ac4c70d7ac43a4c6024cb4a09d4bd0d6274c70d6274cb629134a50d6044a52218f4a52191d4d54a1a44a519a964a5421a44
  | 4, 8 => 0xa50d222401492163a50d60e4a5216054a5097824a4e96024a50d5274
  | 5, 0 => 0x90d560c04b9694c90d5694886d472e590d46075cd9691d26b4a42c3a096435683012e6a52219d5cb4a41d0eb969486ac1694874d4b280cb629484a521a9d2ca0293b5809294868741280a5221b34
  | 5, 1 => 0x18e1bb6a996cd290b164351a3012e5a520e8c5c74a4352ca0241d180934d290d57ae5a521aae5a521a9e04b8e9486a094065a490e265b320e8c5cb4a4345eb9642f3a3172d29074cae590746025
  | 5, 2 => 0xa4d5a1304b4a4436a0d6f5290b012d4a520e825c7221ba6ab4a848687569436a580ae5a520e0c501969473a99641d182d72d290d592e5a521a8b5bd4a43504b4a1ba6ab140529090125290e9aaa5
  | 5, 3 => 0xc74a1b558b969509091715290bc12c886d46025b34a4433ab9691d2609694886bcead2910ce965cb4a1ac48b968483a3172d290a922d2992219d5cb4a43540b9693b587569486a5872d2910da905
  | 5, 4 => 0x14a3c36a98e94786d57352a120ea806a4c6024019693b489ab2d2909169486a241280a4749824014a1ac489ab2c83a3172d290b562e56a4c6025cb6691d26b221b52c317365b34a42e5a4bce935
  | 5, 5 => 0xcb4a4353cbaa948867572d290746a80a4d56164cb4a81d26b96943767572e1a520eae8cb7a9485a52179d04b4a848867572dea4ed62e3a521d355a521a9620b4a443547572c86ad062d290d43825
  | 5, 6 => 0xcb5243518b4a4436a99644374d462c886d4e8c5cb529483ab4a42c1809406590706252910dd1d590d460b04b96cd290bd72d29721aad290d4b0c5cb21a8d18bab2d23a4d406590746265a52239d5
  | 5, 7 => 0xa521aa404b969484e75405286b01265bd4242c5cb20e8c12b4a43d6a0972d284d412e3910da8c5a5221b534b9643b3a31405286b13a5290d58825cb4a43e6ab9f2d29091694886d59ad290f1a825
  | 5, 8 => 0xab4a4436ab4a4351a0972d7a520ea80a520e824cb4a42e3ab4a1bb6a597052a12012d29078e825cb21aaf18b969483809694d910dd2d290d16025cb5293526b9694c9075405290740a5fa521a825
  | 5, 9 => 0xcb4a43a3aa03052900932d23a4c62eacb4a41c5ab4a4352cba32d290916cd2910daae5a54241c5a521d9d04b96950907572d286b0eae5a52151d5014a6c88680242c180900486a58625eb74a42c5
  | 5, 10 => 0x19b2c83a3169486ac812d290746025cb6295090b970d290d564366a3012e5a52221d5018e943588000528690e94376e9aad286eda9d5
  | 6, 0 => 0xcb4a43518098065a52161d501969486875405290eda825cb4a43b6a098000a5216024d5969486a758000a521a96401969483a314000a521a8240196948580972d2a121a9d60196cd290d54065a521aaf500029486a050065a5216275
  | 6, 1 => 0x1ab2d290754065a4d49825014a4436a594065a54241d501969486a314000a520e824019643518094065b34a41d501969485e754065a520e825cb4a43558098000cb48e934019694886754065bd4a42c5019b2d290754000cb20e8c4
  | 6, 2 => 0x32d290d4e82600032c86a310065a521ab45
  | 7, 0 => 0x32d290d5005290d41265a521a825
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2aaa22aa0fff0f0f0f000ccc0c0c0aaa0a0a088807ff0707030f00ff00cc0088
  | 1 => 0x5f0055ff5555444444403fff3f3f37ff377733ff337f333f333332fa30f830f0
  | 2 => 0xa0a0a00088ff88888880880080ff80cc8080800077ff77777770770070705f5f
  | 3 => 0xc800c4c4c0ffc0ccc0c0c000bbffb3ffb0f0afafaaaaaa00a8a0a0ffa0f0a0aa
  | 4 => 0xeeaaeca0eaaadd55d5d5d555cf07ccccccc0cc88cc80cc44cc00c8c8c8c0c888
  | 5 => 0xfa00f8f8f888f880f800f7f7f5f5f555f500f444f3fff0fff0f8f0f0f070f000
  | 6 => 0xfff0ffa0ff88ff77ff55ff00fcf8fcf0fafafaf0faaa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc54c80cc6e41493c54c80cc6e41493f77ff0ef7ffd4fff73ff06b5ffc0ff6632000b148809cb35940a76811426b31940234810026c54c80cc6e41493c50c80484e40093814800846801402f77ff0ef7ffd4ff7637f06b17fc0fdd52ff0685ffc0fb914df0e46b75463914940a46811422814800846801402
  | 1 => 0x66b2011b948a19cb3fff1f7fbff56f32b3713391be16c329141338012124229001138002104f77ff0ef7ffd4fff73ff06b5ffc0fff77ff0ef7ffd4ff7637f06b17fc0fdd56ff0ec7ffd4fbd52ff0685ffc0fbd52ff0685ffc0fb4426b04817ec0d9c54c80cc6e41493814800846801402004000842001400
  | 2 => 0x8400e842001e0008000e000000a00994dfee46b75e6389480e846801e0208400e842001e0008000e000000a00994dfee46b75e6399494ea46811e2208400e842001e0008000e000000a00f7fff1ffffff5ff76b7f17b97fe1fd66b2011b948a19c66b2011b948a19c008001108002100f7bff17bdffe1ff
  | 3 => 0x8800f108002b003ad14fb7a013f2499cdfff4eb77f6399c94fb4e813f2208c00f94a003f0008800f108002b00dd6ffeec7ffdefbdd6ffeec7ffdefb08400e842001e00ff7ffeef7ffdeffcd4c8ecc6e41e934c000e080400a9008400e842001e00994dfee46b75e6308400e842001e00894c8ec46a41e03
  | 4 => 0xefdc8fdfee43f972ad00f97a003f04cdcc8fdcee43f933ab37f3391beb6c3af37fb7b1bff6c3ab37f3391beb6c7eb7ff7b97febfdbbd94fb7e813f262ad00f97a003f04abd80f97e803f062ad00f97a003f043a914f338012b242a900f138002b0489c80f94e803f0208c00f94a003f0089c80f94e803f02
  | 5 => 0x4c800f188402b9089c80f94e803f0289c80f94e803f0208c00f94a003f0008800f108002b007ef7ffffb7ffffd3af37fb7b1bff6c3ab37f3391beb6c2ab20f13908ab0c3a914f338012b24ddeffffcffffffb99cdfff4eb77f6389c80f94e803f0208c00f94a003f0008800f108002b0008800f108002b00
  | 6 => 0x6ef20f9fb48bf9c6ef20f9fb48bf9ceffa0f9ffc8bf9e7eb7ff7b97febfd7eb37f3b95bebfc6eb20f1b948ab9cabd80f97e803f062ad00f97a003f04cdcc8fdcee43f934cc00f9ca403f90cdcc8fdcee43f93
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x30b87814e6dda9730b86800e60d2816fa2ddf55cf7c770000101400d08160000101400d08164002941508f2c360000101400d081620a0581444d58170000101400d08160000101400d08166fa2cde15c274610000000000000000000000000000006fa2cde15c27461400284010822420000000000000000
  | 1 => 0x8045121e01d091eefe7cfeb5d27569cf4787eb1922568400284010822420400284010822420fffffffffffffffbffd7bfef7ddbdfffffefebff2f7e9ffffefebff2f7e9ffffefebff2f7e9ffffefebff2f7e9bffd6beaf70d3c9bffd6beaf70d3c9ffffefebff2f7e9ffffefebff2f7e9ffffefebff2f7e9
  | 2 => 0x30b86800e60d28110182000a2082806fa2ddf55cf7c770000101400d08160000101400d08160000101400d08166fa2cde15c27461400284010822420000000000000000000000000000000ffffefebff2f7e9ffffefebff2f7e9ffffefebff2f7e9905d220aa308388ffffefebff2f7e9cf4797ff19f2d7e
  | 3 => 0x101400d08164002840108224206fa2cde15c27461400284010822420400284010822420000000000000000fffffffffffffffffffefebff2f7e9ffffefebff2f7e930b87814e6dda9730b87814e6dda9710183014a2d8a9630b87814e6dda977fbaede1fe2f6e17fbaede1fe2f6e130b86800e60d281
  | 4 => 0x30b87814e6dda9730b87814e6dda9730b87814e6dda97cf4797ff19f2d7ecf4787eb1922568cf4787eb19225680000101400d08164002941508f2c364002941508f2c360000101400d08160000101400d08164002941508f2c360000101400d08164002941508f2c364002941508f2c360000101400d0816
  | 5 => 0x905d321ea3d8b9efffffffffffffff905d321ea3d8b9e905d321ea3d8b9e905d321ea3d8b9effffefebff2f7e9ffffefebff2f7e9df5fa7ebbb2a7e8905d220aa308388d05fa60bab2a7a8ffffefebff2f7e9ffffefebff2f7e9ffffefebff2f7e9ffffefebff2f7e9ffffefebff2f7e9905d220aa308388
  | 6 => 0xfffffffffffffffb0fd7a1ee7ddb9f905d321ea3d8b9efffffffffffffffdf5fb7ffbbfaffe905d321ea3d8b9effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb0fd7a1ee7ddb9f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x10200000001840c0000030810000006101000000c20000000144040000020818000004102000000820200000084080000010808000002100000000000600000000080000000008000000000
  | 1 => 0x101c406000201880c000024880800004910000000902060000120404000007081800000c10300000142060000028408000005080800000a100000001220600000244080000040818000008101
  | 2 => 0x2801c406004c024808002426101800408d2030007008406000d12080400182490080030492000005098406000a01880c0014031008002802203000500440200060088040008261018001048203
  | 3 => 0x2a02246181960104c3030068810406008d010804011802900801408d203
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 107 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 11 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 107 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 107 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 107 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 107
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
  | 2 => 1
  | 3 => 13
  | 4 => 112
  | 5 => 254
  | 6 => 41
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x8469bb71
  | 3, 0 => 0xc63d2030b8575ef8aceb143a9a2bb9fe92e072ef691076f6576efd2d4d5bb6e940b73eeb29f7eb8727e9d38f1c1554ac0ad93f65
  | 4, 0 => 0x60eeb05a60d87f295eb33b635b514ae259cbb28459359c2e57e3d3b055304fd453620c3e5246dc0b4edb33044b00a5014acb15004a3fd1f748f5435845d804d143c160264334ab6a42f6af6740aa72fa4012cb3b3fb0af133f522e5a3db4c1d53db2a9db3c4c4a573a6ec1813a46339b39f2bcdb39b675e1377d1f5736c5c06c34469d4d2e9a429e2e6605ae2b8e774f2b4addb12ac1a3162aaa108329f6ff03299872c1261404372263aafb21739dbd213abddf2053de7c200ce9f62001c48e1ff792e71fe5a00d1cfbd1af1ab5d00e1a03309d19e70c1c18fe31f0183ed68016bd304911544855105889fa0ae8b1660698541c04b1616a03f9679802b778c9
  | 4, 1 => 0xdb2daeb8d7237091d7183319cc05ba30cbbfc772ca11dbe1c826e257be915829b2bcd946b1703b09b1455773b074907bafe0b2b4adf3eb8ba3e1b5eca371db7aa34b9f96a2821f1ea204fc809ec15e619c9bc5059b88b188969d311495ce062295b456e894c51dbf91df9b3790a9b3088f668a608c9760c688f09edc88b25c6d881d2e558301d69882664fbb80d7527a7cf677277b9564e87a609c5c794bf6dc76469c96750e00d1736e3d6872c240056eed84546b8aa3b06b4697fe624b3813
  | 5, 0 => 0x1c2ef1cf1bc246b11b76bd5c191f402e19041964183ed68016bd304915fa337e1584bd8a158155f715153a6f14b7d57f145b3d11142d45ab13e45a3713491d69130c296512ddbec012dd4b3412759a9a113897bc11013a8e1045002a101cf3950fdaabe90fd34cdd0f2b937e0ecaefa10eaef1280ea417f70e072fd70d76c2760d5d28aa0c7044790c3cc1b20ae8b1660a4fe6b309f4002309e9a5ec09acd714094d85be08523463077a3da107724ec706b2f3570664792804c6e03d044874b2043cf02804182840033f1ef802fd500602920bba02575dbe02504ae6023d59960230613501becfbd01a812d3013e4d360120021700c8c57900b71cb2007b8562
  | 5, 1 => 0x4d9bcde04d496f524cfd43664cc852984abb150f4a0d44ea49feda8448c6e9cb4898f22e478b1c8f45905b264580d9ba44e60e7843e1b5f44328cce1428b7a704245c65840277ed23f8321aa3d498cde3cd54b583c46a37f3bdca4893aed5c863a180ea837be947337750329372fd70e364422f1360d9a1535ce4a0434eec89534b2912d3468b1c933b72b82339427d63263479e31ede97c31d0061831a8c84131094da12f5015d72b8d2b7e2ac06fcf2aaa108329b31ec428c6199527f7eb2026d121ca266721112646e1f125d4495e25c4f29625155893240d5c862347c4e221c1dfcc2175341e2029a1ec2001c48e1f3844161dbc04741d5e2d571c834c2f
  | 5, 2 => 0x834e791482c0d8038193eec98165e3cb80d7527a7cf677277ce0a9e17cc8a4327c0bf2157bbf36117b9564e87b3eb20f7b27d2597643c72974ed2f2a7405c261735c2064734e160472cf6ba87295ca64702184fa6ff62d966f281b526dd086196d341afe6d3211726a6f484669e77ca4680fa05567aa4ca367149cd06705067a66ead9bc6634b7346606a15165d84a19638965066350178262e8833362e6f66461f6a2a2617b372b612867f55f9cde175eb8f99a5eb33b635c11a6fc598f9fc857e3d3b056f52e37563d81da55aec4755581e07854bb1e5f5432cccc53daf8d753af2de353952491514396fc511e2b034f73dbc84ed89efa4ea704694e611cbe
  | 5, 3 => 0xff091119fd8d7772f61946b0e3f02c0cdf9d1b5cdb2daeb8d8611142d5c071beceaca976ce93ab6bcb5d2961c9bc1011c97e7790c43dd8e2c34bb216c1906352bfa22212bf90794bbf419f68bc2dcd97b9b6a6fdb74a1e66b5844fabb474b96bb4665a5ab3e5fc06b301602bb1e66574b14b8a75ac2d5ecba85f339ba6056f10a221b4769a7ddb109a5f2f8c997eaad29733d86296c23c309680fce095dc6cc195b456e8959bad8b931d27e591510adf90a703b28f869cba8f0928048de2995f8d7c864e8cc16d878be1b8768b6516208a4a46ed8a44af28881ff35d8792eec386a95e2c8508595b842873bf83fca33a83b21dd78389feb6
  | 6, 0 => 0xfd8d7772e0e2a3c1df9d1b5ccb5d2961c97e7790c6eb7fbbbf419f68bb5959e7b474b96bb3e5fc06a3851b8aa31d460999f5616391cb5f67909a7f2f8508595b842873bf7896c6e472cf6ba8683eea08612867f557e3d3b05213473d49d1dcc843b8af213e46884a366ccbf533b338fc301645a02bf55e032515589322bb9408206e8a7f1ea97ad7129291b90fd34cdd0d5207750c3cc1b20af842ea07006be5006842cf
  | 7, 0 => 0x22bb9408
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x28
  | 3, 0 => 0x34208a29d68308a14baa
  | 4, 0 => 0x882cd50240c8200063a2a9403e094d1652230b18cf50504f86370271516920f214a821ab3e5c9db653056628ef8943e2
  | 4, 1 => 0x5d4515a615544ac5084a222e94bc1554b54405f16300c8d454b8a69de3cf04f2c01060ae
  | 5, 0 => 0x54604714064f0952c05552cb0855420000424402cf88000a04565550a0150621a550808250550554014d8c101d1c0480
  | 5, 1 => 0x504b5150043081403e351600c08658c15556210b10269515408f3c00953c608015551014b15505389519515500014f
  | 5, 2 => 0x14000530c08508c1411821553e36c50881151450901451450954081550225002630820840d514f04009455d085514302
  | 5, 3 => 0x30e30d1570155012460180165125453151c51803d55472cc05700514014b0402cb316000545005306685085545585
  | 6, 0 => 0x10850400825450020020001550810810c2141081000140055140000085042
  | 7, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 39 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_272 roots_272 5 s ws hint
  | 1 => checkCutEntry dom_442 roots_442 6 s ws hint
  | 2 => checkCutEntry dom_587 roots_587 5 s ws hint
  | 3 => checkCutEntry dom_612 roots_612 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_613 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_272 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_442 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_587 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_612 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_613 == dom_613) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_613 goalM u ys) : RunD dom_613 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_613 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 24 0 = true)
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
private theorem z4_120 : ∀ i, 120 ≤ i → i < 135 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 135 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120)))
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
private theorem z5_168 : ∀ i, 168 ≤ i → i < 171 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 171 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 35 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 35 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_613.map (· &&& dom_613)).sublists.all
  (rootCheck dom_613 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_613 roots_613 goal_613 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_613

theorem low_613 : Lower dom_613 roots_613 goal_613 8 := S_613.noCircuit

def dom_617 : Nat := 0xffff00000000
def goal_617 : Nat := 0x2a7000000000
def roots_617 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_617 : Lower dom_617 roots_617 goal_617 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 37, 39)] (by decide +kernel) (by decide +kernel) low_445

def dom_618 : Nat := 0xffff00000000
def goal_618 : Nat := 0x2a7000000000
def roots_618 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_618
def pairsG : List (Nat × Nat) := [(44, 45), (34, 38), (42, 43), (35, 43), (33, 37), (33, 41), (32, 36), (40, 41), (47, 43), (44, 36), (39, 37), (47, 45), (39, 38), (46, 38), (40, 43), (33, 43), (34, 43), (32, 38), (32, 41), (32, 37), (40, 45), (33, 45), (35, 37), (46, 43), (34, 36), (35, 41), (44, 38), (39, 43), (42, 41), (35, 38), (42, 38), (44, 37), (44, 41), (46, 45), (39, 45), (40, 36), (33, 36), (47, 37), (47, 41), (46, 36), (39, 36), (47, 38), (32, 43), (32, 45), (42, 45), (34, 37), (35, 45), (34, 41), (33, 38), (40, 38), (44, 43), (40, 37), (42, 36), (35, 36), (39, 41), (46, 37), (46, 41), (47, 36), (34, 45), (42, 37)]
def r1sG : List Nat := [0x2c, 0x22, 0x2a, 0x23, 0x21, 0x21, 0x20, 0x28, 0x2f, 0x2c, 0x27, 0x2f, 0x27, 0x2e, 0x28, 0x21, 0x22, 0x20, 0x20, 0x20, 0x28, 0x21, 0x23, 0x2e, 0x22, 0x23, 0x2c, 0x27, 0x2a, 0x23, 0x2a, 0x2c, 0x2c, 0x2e, 0x27, 0x28, 0x21, 0x2f, 0x2f, 0x2e, 0x27, 0x2f, 0x20, 0x20, 0x2a, 0x22, 0x23, 0x22, 0x21, 0x28, 0x2c, 0x28, 0x2a, 0x23, 0x27, 0x2e, 0x2e, 0x2f, 0x22, 0x2a]
def r2sG : List Nat := [0x2d, 0x26, 0x2b, 0x2b, 0x25, 0x29, 0x24, 0x29, 0x2b, 0x24, 0x25, 0x2d, 0x26, 0x26, 0x2b, 0x2b, 0x2b, 0x26, 0x29, 0x25, 0x2d, 0x2d, 0x25, 0x2b, 0x24, 0x29, 0x26, 0x2b, 0x29, 0x26, 0x26, 0x25, 0x29, 0x2d, 0x2d, 0x24, 0x24, 0x25, 0x29, 0x24, 0x24, 0x26, 0x2b, 0x2d, 0x2d, 0x25, 0x2d, 0x29, 0x26, 0x26, 0x2b, 0x25, 0x24, 0x24, 0x29, 0x25, 0x29, 0x24, 0x2d, 0x25]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x272727242424, 0x2c2c2c242424, 0x2e2e2e242424]
def goalM : Nat := goal_618 &&& dom_618
def NN : Nat → Nat
  | 3 => 1
  | 4 => 90
  | 5 => 178
  | 6 => 33
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa3f21f70
  | 4, 0 => 0xc42a122fc250ba08c236b7e7c118631ebdb349d5b9f586aeb637c734b2f038acb22851c9a62731b6a4891eaaa311f200a20dafc8a037e5e69fa0ebe89f15e9f09ad1ce0e98f6b009980093ce957741078cabcd8b89aba3e98939944b87d118a384273b6d83f57db482b2ba957d5046cb7d151fef7ab4cb9a70c2bc516cc6b441661c981465edcd1a628f3ec860710cf45d797d105bafcb685791bfa55756868e56decd89518812884e170c704cb522a84b40a1d04774b7654403b14d43e9af2c422cc78a3fe2da503921f5463831c0a730b76fa72ff8128b2ee0d7972bcc29832b2a476127da28fb21eadd2b205ab88318e90444171c33d10d5b206e0af8d646
  | 4, 1 => 0xff033e10f96aa92bf7f62853f664c245f65e80c7f5d2199af3c1c329ef6fa248ed1ef895eb0d9dbeea00ccd8e7f55148e6a7e12fe604aea9e447ff38e442360de4132dbae40286f1dd36d3ccd28f89ebcce959cccbfd2ce1cb022b63c927aeaac833bf40c791254b
  | 5, 0 => 0x62d153eb6249f332622981375fb49c475eef305d5d773c3659c7b1dc56f34847537cc29a529784274fa28ac14de8d77145eeba8145de2e064590e7d54418baf943edd08e4362ce963ff1c87e3f8926d63f0bb85f3d12ba8a3caf9d6f3a6c0ae138b3955f375c34893751a8b836bd00183473b47633f4f37b334bfa00319e44c03095b8fd3067b5492ef85c582945d7b92878650b27d9abed21f1ee8221cf1ae5205a9a0d1f40ce641f1e1c8e1f096e6f1dedf4a31dd828281d62f2ab1bbc63101b2b72f619f1ec9318fc6f64183071fc181353fb0e8dd09d0d832a200d26369007f8aca406e364fa0699b11b0487a68c041596ee0206ed8c01bb48bd003033d3
  | 5, 1 => 0xc0beafa4bec5b1cfbdd62f91ba97bee3b626abbbb5a93d44b4b00178b26b8ca7b21aac8eb1f7ab56b19902bbaad1f9d7a792e074a6e13493a626b4a8a0f83679a0d113d3a0bc65b4a03ef73d9f6026cc9f15e9f09ed524d49c6a8baa9c390dea9c2530e39b641ebc9726b50c9443657b93c506e792a7277d902559b88ffc2c368f9361548db445398cdad9588c24ecf589aba3e98837231184e6b9d683eb3ed98158292080d164be800851787fe3a8487f4202687f2e50447cf369457c974b607a60631f7905ce0d76baa6ee7446abce729a54a9713a836a6f7c73cf6d7220dd6d648d5c6ce71ee56a9139446a4ba4eb697618cd69358cf764f61d1862d279a6
  | 5, 2 => 0xffa531dbff033e10fe555b9efd8f0b23fc342bc3fae4541bf9238a96f717287ff590ce3df3941836f12f6b14f09143eef00641f6efa352f2ef251822ee9a162aebb19617eb13bcfce8553e1ee7d39a9ee7c32188e636ab30e48570ebe3f8a497e3d25c44e3856757e29b3993e158f345e0c9cfbdde29d22fdbc444f1da390cebd93889a0d8a63f8cd8557fb3d52bd644d26dc248d1bad02cd1784519d12fce34cf32f9e0cc64152bcbd2675fca1a477fc964ef7bc791254bc5cbb23ec3ddf090c22adb70c21a5f89
  | 6, 0 => 0xfc342bc3e8408fffe7c32188e4118f9ad12fce34c0cabd24bef4bd9cbe3ed139b7009e1aac7a4763a35467ae9cab1d88983ef54e82d4af477a81347e6ae24499697618cd668d98ba62af9d415007d8e74f7cd6ef4c0bd0d74484703c4318447040a7b4e138b3955f25adfc7a21bd373619f1ec9319b127770b015c5b0a6f63f70487a68c
  | 7, 0 => 0xca58d9924c0bd0d7
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x135a953
  | 4, 0 => 0x8ed4a8648f05c1148f04e9248e9900648ec5406482a500548f120bc48f05b3349b05e1548f04d1548f04a8848f19aa8482cca05482b0a854a0aca8548ea0e864
  | 4, 1 => 0x8f05d1546854305482cd41748f05b95478543054911d5954565430548f0531d48280a85482a0f8548f04f95482547054a11ca8e456a028448eaca8448274a854
  | 4, 2 => 0x66a120549905320482a108548e5470648e74a86482aca85482c8a8548f05016482e0a8548f04e154a11dc1548f05c2848f058a6482b4a8549b0542049b059954
  | 4, 3 => 0x8f04f1548ead404482a0e854971e0b848f04a89482cd40148f14a8a482f93204665ca8648f0541a48f04a8b4508030548f19a9548f0540848e80a86466543054
  | 4, 4 => 0x8f04a8d482c540548f0531f49b0582848f05b2b482ccb9548acca8548f055a7482cd42548ed519548ee0a8648f04d95482a07054565428448f0559348f04a8e4
  | 4, 5 => 0x8f05c15482d4a854a11da954a0aca9242a2830548eccc1548f05d954829900549b0541f48f04a0a4
  | 5, 0 => 0x9d1e0ab50a023b32a1923c166a8aac782aca8e5a11e09514b1d995201963c166541ac78705995501055a80a905f33509963b32a182a808f055954011e0b22a92e3c1669960b32a1422c782f94205
  | 5, 1 => 0x9d1d9a80cb2e0be66a16841665492c78d05e1550104a8a0a92e3c1785565c782acaac166aca855a11d9ab2ab1e0b32a3167c782ad42c782ad4115011d4200c9263c16655403350182a4782a119f5
  | 5, 2 => 0x8f0542640b059a84c1563c16698aac7825488a5971e0a814a023c1507523c150802acd82cd42358f059950ab2e3b32a1963c156547ac166a028258ecd4110cb1e0b34c8d63c1665412c166b8a855
  | 5, 3 => 0x11e0b15091e09514196447665432c782cca8e5011e2b32a91e0b32c5563c1788caac782cd40758f05f1514b363c166a163c170acaac782d54155a1059950aa023c15039254782ccaac166a08055
  | 5, 4 => 0x8ecd7150cb1e095242963c156a132808f05a9548f059af2aa02395141923c156a02acb8f05420582cca910ab2e0b3501563b3565432808f053204971e0b32ab05e282a1563c15cacaac782cd4195
  | 5, 5 => 0x105e150a91e0b35a5563b3504032c766a1306501055950a802847565523b350182ac166a5405582f99950ab1e0b34c4560b3501422d08ef999558f05fb32ab423c17855674782cd32c782cca845
  | 5, 6 => 0x9f1e0ab2ab1e0ab2a4565c782ad42c782a11a0500cca860a9059a8461560b32a1402c782cd9155931e0b350b1e0b3465563c170ccaac88f059955011e0b3289059950a0d60b32a182ac782545055
  | 5, 7 => 0x971e09514a023c13a5523c1504452c782f9e1558ecca910cb2e3b3501963c17cacaac76664a8659705f332ab1de282a1963c166a012c166a0a8558f1a0bc50b05995241565c782f142c782e59955
  | 5, 8 => 0x11de150c8020a840150047565432008f0501548f055aa2aa020b32a1523c15aa0aa808f0541f48f120b32ab1df332a1963c1785432808f04a8e482cca900ab2a3c166a163c6825452c782f55a85
  | 5, 9 => 0x9f1e0b32ab3a0b3501565c782cd42cc8f0542058f059992ab1e0b3508965c782cc92c783019a8582ccb150ab0a0b32a1540476854324782ad41558f059a82cb1e0ab2a4963c1669882c782cca875
  | 5, 10 => 0x8f05e262ab1e0bf66a163c17cccaac782cd40458f0559520b1e0bc2a15404782b4aa4766a0a8658f055950ab1e3414055634166542ac766549065971e0a02ab2e0b32a1560b350442a809b059a84
  | 5, 11 => 0x20be66a02a808f05c154
  | 6, 0 => 0x11e0b35045404e8f059a8500023c15081000082cd405400023c1665523c682cd4156971e0b35055804782cca905011e0b32a15404782cd4155011e0b32a4940008ecca864011e0b3508d404782cca86500023c1785500008f055954
  | 6, 1 => 0x11e0b32a45404b8f059a85011e0bc5055400082cca85401423c16655404782cd4105011e0b35099404782cd4055011e0b35c5540008f04a8a4011e0b3565540008ecd406400023c156a1004782f99a85011e3416655404b8f059955
  | 6, 2 => 0x4782f99955
  | 7, 0 => 0x8f059a848f059954
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4040000000003f3f000000003b3b0000000033ff00000000333f000000003333000000002f2f000000002a2a000000000fff000000000f0f0000000000ff0000000000f00000000000cc0000000000aa00000000005f00000000005500000000
  | 1 => 0x8080000000007f7f000000007777000000007733000000007373000000007070000000005f5f000000005f0f000000005f000000000055ff00000000555500000000555000000000554000000000550000000000505000000000444400000000
  | 2 => 0xcc4400000000cc0000000000c4c400000000c0cc00000000c0c000000000c00000000000aaff00000000aaaa00000000aa8000000000aa0000000000a0ff00000000a0f000000000a0a000000000a0000000000088cc00000000888800000000
  | 3 => 0xf05000000000f00000000000eaea00000000dddd00000000ddd500000000ddd000000000dd5500000000d5d500000000d5c000000000d55500000000d0d000000000cfcf00000000cccc00000000ccc000000000cc8800000000cc8000000000
  | 4 => 0xffc000000000ffaa00000000ffa000000000ff8800000000ff5500000000ff5000000000ff4400000000ff0f00000000ff0000000000f5f500000000f5f000000000f55500000000f50000000000f0ff00000000f0f000000000f0a000000000
  | 5 => 0xfff000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x180008200802000c3ffc19f77fc2ff02f4c19a67ec2f946fed1daf7fd6fb42fec19a77fc2fb00f0c19843ec2f1c3bfc18737fc0fe021401022608038c7bfd1c7b7fd4fec3bfc18737fc0fe461ed142b6f947a040010408001400460e1042b41140a06141142a609438421ec10236f807a400ac00010f0042
  | 1 => 0x240036408001d00dbffc9bf7ffe2ffd9fbc9bd5bfe2f799f1c9bd4bee2f518f0c9b84bee2f1184008384802201dbffc9bf7ffe2ffdbffc9bf7ffe2ff99e108bd4906285dfffd9ffffff6ffd9ebc8bd59f62c799e108bd490628599e108bd490628599e108bd4906285184008384802201d90b08251812006
  | 2 => 0xf90b2e251812906b9012e250802904fd0b3e659813d067e0e3e62bc13d0a3c003e608803d0038002e200802900661ef742b6f9d7a26143742a609d38240036408001d00200026000000900661ef742b6f9d7a240036408001d00240036408001d00200026000000900660e3642b411d0a26043642a401d08
  | 3 => 0x38402e384802b0138402e384802b013e143f62ae0bd38ffeffefffdf7fcffdebfefdd9f7fc7bde13efdc907f85f9ebeebd59f6bc7fdebfefdd9f7fc7bde13efdc907f85f9ebeebd59f6bc73c403e78c803f01ffbfffe7bfffdfeff0f3e67bc13d0ebd013e658803d04bf053e67ac03d0cbd013e658803d04
  | 4 => 0xbde13efdc907f85bff53fffef0ffbdbde13efdc907f85bfe53effed07f8df9ebeebd59f6bc7b9e12ebd4906b85f9eb2ebd5916b87fbffefbf7ffebffb9e12ebd4906b85fdebfefdd9f7fc7bde13efdc907f85f9ebeebd59f6bc7b9e12ebd4906b857e5eff7afefbf7b3c403e78c803f013c403e78c803f01
  | 5 => 0xbde13efdc907f85
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3020064023002ffcfdff9bfdcffdffcfdff9bfdcffdffbfbfff77e3ef3ff8f9ff937c0ef1ff8f9ff937c0ef1dccfc679afdcdbddccfc679afdcdbdbffa7f9ffcff7fe14484411a85c1acabb23b8e54a3652abb23b8e54a3652003020064023002888202080480410233039865023242233039865023242
  | 1 => 0xfffffffffffffffffbfbfff77e3ef3ff8f9ff937c0ef1ffbfbfff77e3ef3ebb7bbee57a3e5337787d97f87f3ee14484411a85c1ac14484411a85c1acabb23b8e54a3652233039865023242233039865023242003020064023002000000000000000233039865023242003020064023002
  | 2 => 0x706006c83f10e00404000881c10c003020064023002003020064023002003020064023002000000000000000fffffffffffffffdccfc679afdcdbd544dc471ab5c9ad544dc471ab5c9adebb7bbee57a3e53ebb7bbee57a3e53c88782680780c1140058060030080100706006c83f10e00404000881c10c
  | 3 => 0x6335b9e65323a43400580600300801dcffe67fefffdbf23707986d83f34e23707986d83f34e23707986d83f34e23707986d83f34e23303986502324200302006402300223303986502324223303986502324214786417e87f1ae00706006c83f10e00706006c83f10e00404000881c10c00404000881c10c
  | 4 => 0x547de477eb7f9afdccfc679afdcdbddccfc679afdcdbd544dc471ab5c9ad777dfdf7fb7fbef777dfdf7fb7fbef547de477eb7f9af544dc471ab5c9ad544dc471ab5c9adebb7bbee57a3e53ebb7bbee57a3e536335b9e65323a43400580600300801ebb7bbee57a3e53ebb7bbee57a3e53c88782680780c11
  | 5 => 0xfffffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2040800061040001840c00061020001441000041040001040c00041020000841000021030000840800000040000000c0000002000000040000000
  | 1 => 0x6008808100220400234410008c10400130410004810400120408000e10400034410000c10400028410000a1030002840800091040002440c0009102
  | 2 => 0x4802881120022041212081048042041023481040062040e120810380a2040e01881038022040c01081028062040a01880828022040a0088081802204
  | 3 => 0x34408204d002481240062049001081234482048d010809440a20451008811408d204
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
  | 4 => 119
  | 5 => 246
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x93c506e78f9361548ba829298ae7cb848837231182d4af4782629fa979404ac27916043174ab89827446abce73ddd6f8727390ea713a836a6d36084b6a4ba4eb68aa423b61ab22a36065fd895f16d8785efa73295eef305d56a2886e52289a0750bacb03501391b05007d8e74f7cd6ef4c40dc9c4c1713a34c0bd0d74a4a359c495cf3f745de2e0644cb8ab9444d20f4440b251042771aea425c53d33dcca1e13d12ba8a3840de3a37ab1def37572850374fe6092878650b1e74e6901d62f2ab1d52c37d19f1ec9319e2f78a176b061213c449c212e3b4010fb7e98b0de06a0f0bb2bd9d0a6f63f7085ff5a407f8aca406842bcc04d1c7d20487a68c041596ee
  | 4, 1 => 0xfdf00432fcf8cfc8fc096c5afb7d4071f590ce3df293b489f1337d98ef878c25ef7ebfdbeee8ff90edff298aecc14de5eb13bcfcea5d3980e8a7cb39e4844b30e43ad5d5e0c9cfbddeb30644dd3c3918dac25d07d8557fb3d5dec860d308db76d26dc248d1fbb2aad1bad02cd12fce34cff05921ce0c6399ccecb760cc64152bca58d992c98daa8bc549cb3fc376e9f9c2f09f3ebec5b1cfbc19aa9cb8f9d8b8b873fc55b843553cb5f826aaad30a295aad4152ea6c56dc6a6a8666da38f92b1a35467ae9e5093b89d5c7eca9ae537199a4a30e7983ef54e9807b15e
  | 5, 0 => 0x3fb602d23f17c5df3ee8e4c23de32ee73dcca1e13bfc84b43bd99c153b77deaa3b67d2d138d48f4938c8605536839e4534a096bc32fd0a3330fda6e42fdebef52e43b66b2dff7bff2d38afb42b22032e2ac7501e2841da4827b6d85025adfc7a24f12bda235e1a4e21bd373621a17069212faa4d20dfe3ae1d0361dc1af8264318961e0c17468e4d163d5473160793f915876810146741ff14055c0312e3b401123188ca11a686d210f43038109455eb0f08e5f90efd646b0e7262730e4934f10e3580ba0d9c1e8e0d3a65620b015c5b0a6f63f7096f50e5095dfa660883f3340804647606a0d0ff06842bcc05f9c15b03c2de3a026f1be70238abb701e8792f
  | 5, 1 => 0x82d4af47807a38c1803581ea7ed5d3037cf693517c11e36c7bf2d7477a81347e794692d978ed46b978d4833b7881d12f7770935176e56efd71c5682f70f9be4e7078f6af6feac2636fe3801c6d4f4d406ae244996addda836a5ac27e69de472869c5023368822e3c675d1b98668d98ba656d53c364878c2762af9d41629cd376606c63ac60196043600a30495fa5fc005f16d8785ebed7fd5e6dd3115c34f5e85b0eb0a85ae530db5aafbb3959842f7455f0c0bc531ba1f151d4a42750bacb034ffea0254fc54dd44f7cd6ef4f151cfa4c96d55c4c0bd0d749ee83194867503a46b6f4cc4667eceb44fe5f2a44a3bcf143fcee2141fa1d5b41ca3acb40a7b4e1
  | 5, 2 => 0xc4c6c534c43bc33cc37d3210c168fa17c0e1cc9ac0cabd24c09bdc07c0472616bf96262cbef4bd9cbe3ed139bbd13fffbb03f858ba87868eb9f83418b7009e1ab6116b9fb4ec6a62b2ed9f77afeb4d7bae31bfa2ae2bc7b0acd4fa73ac90bf26ac7a4763ac4c84baabc1e0d9ab5cfbcfab072afda6c56dc6a6a4231fa51d4087a35467aea3004574a2c627a6a292daf3a020baaea01c23a0a00a3ff19d60a3fc9cab1d889b209c549ab993689a491551983ef54e97f04bb89749781f967d7ab795b853489593970894549cb4900341778eed5ca78ee15ea68eb0d8e08d55eeb48c8289758bd032db894e651688bc6cb287bc59a087ab03218446ca1683ee886b
  | 5, 3 => 0xff0b4801fec7417cfe30b103fda5ce8cfd22dbbefb28179afaf4cae7f8ad6bdaf7939b94f73a4f74f53277b8f3f3b45ff1b00a70f1647af3f1079668f0e75d64f01270eaef878c25ef1a29cfef11cdbdee91c11eeca16ad2ec3c980feacb6792ea368b7ce92f4d54e85e9c96e8408fffe8120aeee7974333e58c1a33e4629486e4118f9ae21f5af1e1bd278ee07689f2e020ca56dd3c3918db22f201da81fea3d8caa146d811ae18d7a3b801d22cfd2cd1d93f85d1c9cb55ce4ba8e0cc9913dacae3de17cacdb5eaca58d992c503fd87c4da002fc4d676d7
  | 6, 0 => 0xf6ced9eaeca16ad2e92f4d54e82b4fe3ca58d992c1e2bba2b9c4e765a292daf38c828975894e651688bc6cb27c3506967881d12f6aee738d3fb602d23f17c5df3b77deaa2ac7501e21a1706920dfe3ae1af826431a49e084
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1a150019ac0602314315f4e50867f2006300bc92981801c102d7c9041cc5b1f7d10e11a80221463050137f1169d37b86
  | 4, 1 => 0x616144608692184307816a0237cc0eb7d440619e986042d443411a11764467cc1409c6460085849561
  | 5, 0 => 0x2dd4cc14614514c1860031401861406c584700600e14205a0001403c64c52544c514951318c0061467c60c50c014f0c5
  | 5, 1 => 0x6800801434dc19f1850458487d10d31851451402400885c00c609430000614114500f18318160600714315f0c01450c5
  | 5, 2 => 0x25418514684218558601f4183050131430031431801530051450051530031451405456418400020021824935420cc006
  | 5, 3 => 0x1400e100040c0cc0851831814cc0001850030430000831401461430030830450031990c00051024c0
  | 6, 0 => 0x850c21000850c3085142083142082080
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_276 roots_276 4 s ws hint
  | 1 => checkCutEntry dom_356 roots_356 4 s ws hint
  | 2 => checkCutEntry dom_445 roots_445 6 s ws hint
  | 3 => checkCutEntry dom_535 roots_535 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_276 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_356 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_445 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_535 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_617 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_618 goalM u ys) : RunD dom_618 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_618 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_168 : ∀ i, 168 ≤ i → i < 178 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 178 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 z6_24)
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

def dom_619 : Nat := 0xffff0000ffff
def goal_619 : Nat := 0x2a7000003870
def roots_619 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_619
def pairsG : List (Nat × Nat) := [(1, 5), (3, 11), (9, 41), (10, 11), (44, 45), (8, 12), (9, 11), (2, 6), (34, 38), (42, 43), (35, 43), (33, 37), (33, 41), (0, 4), (32, 36), (9, 13), (40, 41), (14, 12), (47, 43), (15, 13), (44, 36), (39, 37), (7, 6), (15, 11), (47, 45), (7, 5), (39, 38), (14, 6), (46, 38), (44, 12), (0, 36), (9, 45), (0, 5), (8, 13), (1, 37), (1, 41), (2, 38), (40, 43), (2, 11), (0, 6), (1, 11), (33, 43), (9, 43), (8, 11), (34, 43), (32, 38), (10, 43), (0, 12), (32, 41), (3, 43), (8, 41), (32, 37), (40, 45), (1, 13), (33, 45), (35, 37), (46, 43), (32, 4), (9, 5), (3, 6), (34, 36), (8, 4), (35, 41), (44, 38), (39, 43), (42, 41), (7, 13), (3, 5), (15, 43), (34, 6), (35, 38), (35, 11), (14, 13), (10, 6), (42, 38), (42, 11), (44, 37), (40, 12), (44, 41), (46, 45), (10, 12), (7, 11), (7, 38), (44, 13), (9, 12), (39, 45), (14, 11), (14, 38), (15, 45), (2, 4), (40, 36), (33, 5), (7, 37), (1, 4), (33, 36), (7, 4), (46, 12), (47, 13), (14, 4), (15, 12), (15, 6), (47, 37), (47, 41), (46, 36), (39, 5), (44, 4), (39, 36), (47, 11), (46, 6), (47, 38), (15, 5), (39, 6), (1, 45), (0, 41), (0, 37), (8, 43), (0, 11), (32, 43), (0, 38), (1, 43), (2, 43), (0, 13), (32, 45), (8, 45), (42, 45), (10, 41), (33, 13), (1, 36)]
def r1sG : List Nat := [0x1, 0x3, 0x9, 0xa, 0x2c, 0x8, 0x9, 0x2, 0x22, 0x2a, 0x23, 0x21, 0x21, 0x0, 0x20, 0x9, 0x28, 0xe, 0x2f, 0xf, 0x2c, 0x27, 0x7, 0xf, 0x2f, 0x7, 0x27, 0xe, 0x2e, 0x2c, 0x0, 0x9, 0x0, 0x8, 0x1, 0x1, 0x2, 0x28, 0x2, 0x0, 0x1, 0x21, 0x9, 0x8, 0x22, 0x20, 0xa, 0x0, 0x20, 0x3, 0x8, 0x20, 0x28, 0x1, 0x21, 0x23, 0x2e, 0x20, 0x9, 0x3, 0x22, 0x8, 0x23, 0x2c, 0x27, 0x2a, 0x7, 0x3, 0xf, 0x22, 0x23, 0x23, 0xe, 0xa, 0x2a, 0x2a, 0x2c, 0x28, 0x2c, 0x2e, 0xa, 0x7, 0x7, 0x2c, 0x9, 0x27, 0xe, 0xe, 0xf, 0x2, 0x28, 0x21, 0x7, 0x1, 0x21, 0x7, 0x2e, 0x2f, 0xe, 0xf, 0xf, 0x2f, 0x2f, 0x2e, 0x27, 0x2c, 0x27, 0x2f, 0x2e, 0x2f, 0xf, 0x27, 0x1, 0x0, 0x0, 0x8, 0x0, 0x20, 0x0, 0x1, 0x2, 0x0, 0x20, 0x8, 0x2a, 0xa, 0x21, 0x1]
def r2sG : List Nat := [0x5, 0xb, 0x29, 0xb, 0x2d, 0xc, 0xb, 0x6, 0x26, 0x2b, 0x2b, 0x25, 0x29, 0x4, 0x24, 0xd, 0x29, 0xc, 0x2b, 0xd, 0x24, 0x25, 0x6, 0xb, 0x2d, 0x5, 0x26, 0x6, 0x26, 0xc, 0x24, 0x2d, 0x5, 0xd, 0x25, 0x29, 0x26, 0x2b, 0xb, 0x6, 0xb, 0x2b, 0x2b, 0xb, 0x2b, 0x26, 0x2b, 0xc, 0x29, 0x2b, 0x29, 0x25, 0x2d, 0xd, 0x2d, 0x25, 0x2b, 0x4, 0x5, 0x6, 0x24, 0x4, 0x29, 0x26, 0x2b, 0x29, 0xd, 0x5, 0x2b, 0x6, 0x26, 0xb, 0xd, 0x6, 0x26, 0xb, 0x25, 0xc, 0x29, 0x2d, 0xc, 0xb, 0x26, 0xd, 0xc, 0x2d, 0xb, 0x26, 0x2d, 0x4, 0x24, 0x5, 0x25, 0x4, 0x24, 0x4, 0xc, 0xd, 0x4, 0xc, 0x6, 0x25, 0x29, 0x24, 0x5, 0x4, 0x24, 0xb, 0x6, 0x26, 0x5, 0x6, 0x2d, 0x29, 0x25, 0x2b, 0xb, 0x2b, 0x26, 0x2b, 0x2b, 0xd, 0x2d, 0x2d, 0x2d, 0x29, 0xd, 0x24]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x70707040404, 0xe0e0e040404, 0xf0f0f040404]
def goalM : Nat := goal_619 &&& dom_619
def NN : Nat → Nat
  | 4 => 2
  | 5 => 10
  | 6 => 62
  | 7 => 53
  | 8 => 12
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf064916ec79fd106
  | 5, 0 => 0xe1ac1016d8c7360ebbab7bffa0ca8db19b42a5077c277b60779fc605455cc2b20e8ec0220a70d07e
  | 6, 0 => 0xffcad281f6d951c1f09626f3e94453a3e8d00f99e5efe1c4d98186facea30211ce68187ccc751239c9978009c733d069c00b4f31bde62241bbcdf3e0ba2ab198b4591d8cb11b5a91af21df34ae4b5bc5ac054cbfab8622a0a59a76aea4c2fa4b9ce595d498a08e6895a70fa991cd0be19065cdd98a1fdd497b84d4597b244cc67aca836d77d9f84377398d447281564c725c5a2d6728f69660435e785e6a2e5a5c0581cd4fefb5604ba6bac149bc95e43ba6b5dd38d325e724c565e921074a23201256331f9e12291f15fa291d8a50a51afd1aec16afde9311245d8e0f2a314a0adf02e809d09c0607baffa20633712f057104a105361b0c
  | 7, 0 => 0xfcfb5a7dfb1f86a4f5b2ae6df3adac55f34f8eabe57737f9e412e5d9e366e958e1ccd6d3df1b7ab2df16e2f0dad67346d8bda17ad628af5ad4bc95c9d2ad1fe8c5ac41f6b83c4765b6522288b4b73b2aa848e060a568b28ba16a22ab9c21b05498fa57c1958f6af29480ddad915af28d8d9cd6c78bf27ac2819395d97f841ff86e9aaffb643bcb1260d0de4359dec8c055d9e04755659c3d51eabfb34c7768a74617139e3b388eb53afda5203752c90a2feb7fd12ca0dbd51bb76bd814bc681a115886ef0fdb77810f49110e097b2278023c9c4d
  | 8, 0 => 0xec19ac9cdb303c9fd0d157b6cec1e1d5cb56f506983672418151f4be7bde9db23f42ac8c14de6d040bf0396e058fe465
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | 9 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xc502434c5b2434
  | 5, 0 => 0xd326c90d737cb2435ce85cb1973a171825cb02460d732460c15c891830173a1f2c95cdf5cb0d74c902435
  | 6, 0 => 0xcf26971836cf291f5c36cf2a1f3c96cf2a102466033ca85c75cf27d74c36ce87d750b6cf2a091836cf2a265cf6cf25c81836cf27d74836cf28174036cf2a0e2466033b285c65cf2a1f2486cf2a1f3096
  | 6, 1 => 0xcf2a173066033a1f5cb5ce87d730b6cf26171836cf2a175466cf27d02436cf2a1f7096cf2a1f5ca6033a1f5c25cefb287d76cf2a227c96cf2a217c96cf28df2436cf27db2436cf2aa82466cf27d42436
  | 6, 2 => 0xcf2a1f5c46cf2a195c66ceca1f5c26cf2a1f5c56cf25d41836cf2a1f5896cf2a682466cf2a1f5cd6cf2a236c96cf25c91836cf27c91836cf27cc2436cf26d74036cf2a227d76cf27d73836cf2a1f5d36
  | 6, 3 => 0xcf27d74436cf2a1b2466ceca1f7576cf27d73c36cf25d01836cf2a142466033c891835cf27d72036cf27d73036cf2a1b4096ceca1f5c66cf2a1f3896cf26d71836cf281f2436
  | 7, 0 => 0x33ca85d019b3ca89df5c37033ca85c60d80033ca82465033ca87d72180cf2a1f5cc6033c9f6170d80033ca87975033ca86d71980cf2a175066033ca77d70d80cf2a172466cf2a1f5c60dc0033c971835033ca87c91980cf2a1b5d06
  | 7, 1 => 0x33ca87d425b3ca87d72437cf2b687d719c0033c9f2435033caea1f25b3ca895f6d77033ca86971980cf2a247d76cf2a1f6d751f3ca87db5c97033c9f6d70d80cf27d75036033c9f5c90db3caea1f5c97cf2a267d751c0cf2a1f5cf6
  | 7, 2 => 0xcf2a1f5d00dc0cf2a1f5d66cf2ae87d741c0cf2a685c66cf2a1f5d419c0cf2a1f4096cf2a1f5d431c0cf2b685c66033ca87c90db3ca87d72467033c9f5c60d80033b287d75033ca88df2580cf2a1f6c96cf2a1f5d441c0cf27d74036
  | 7, 3 => 0xcf2a1f5ce6033caaa1f25b3ca87d750f7033ca07d70d80cf2a1f7976
  | 8, 0 => 0xcf2a1f6d76cf2a1f5d46cf2a1f5c96033c9f5c35cf2ba87d76cf2b687d76cf2a277d76033ca85c65cf2a1f5c66cf2a1f5d06cf2a1f5c36033ca87c95
  | 9, 0 => 0x33ca87d75
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080000080807777000077777070000070705f5f00005f5f5f0000005f005757000057575555000055553f3f00003f3f3737000037373333000033332a2a00002a2a1f1f00001f1f0f0f00000f0f05ff000005ff00ff000000ff00000000ffff
  | 1 => 0xcccc0000ccccc8c80000c8c8c8000000c800c4c40000c4c4c0c00000c0c0bbbb0000bbbbb0b00000b0b0afaf0000afafaaaa0000aaaaa8a80000a8a8a2a20000a2a2a0a00000a0a08f8f00008f8f8c8c00008c8c8a8a00008a8a888800008888
  | 2 => 0xfecc0000feccfcfc0000fcfcfafa0000fafafa000000fa00f8f80000f8f8f5f50000f5f5f3f30000f3f3f0f00000f0f0eeee0000eeeeecec0000ececeaea0000eaeae0e00000e0e0dddd0000ddddd5d50000d5d5d0d00000d0d0cfcf0000cfcf
  | 3 => 0xffff0000ccccffff00000000ff000000ff00ff000000cc00ff0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xed7a912600150000000007ec0000ffff12856ed9ff22b77dfffff813fbfd0000128500c8d1008100000038120010ffff12856ed9ffeafffffffff813ffff3808128504d9ff02a5144c22b813827cffff12856ed9ff22b77dfffff813fbfd3f7e128506c9ff22b31df8f3781363b8ffff02006e197eeafeffffffe011ffffffff02006e197e22b67dffffe011fbfdceff02006c187000a67dafafe011f875c0810000681000c84ce2070c80009c47ffff02006e197eeafeffffffe011ffffffff00006e112eea7effffffc001ffefffff8500fe272eef7afffbff46617fabc7f78500fa2600ed5aebb3dd46607d83abdf401cb3d7031c2c26cddfcacaa0ef
  | 1 => 0x3100fdff93e78fff598250501fee078a0000fdff91e681dd498200001fee0402000078ff01c0811001000000198e00003100fdff93e78f37110050501fee03880000fdff91e68115010000001fee0000ceffef7afd3e70ddeeffafafe7fdfc770000ef7a912e50158000000027fc0010ffffed7aff372eff7effffffc7edffefc081ed7af93600dd4ce2070c87ec9c470000ed7a912600dd4882000007ec0402c081ed7af93600150460070c87ec98450000ed7a912600150000000007ec0000ffffed7aff372eff7effffffc7edffef3100ed7a93270eff5882505007ec078ac081ed7af93600dd4ce2070c87ec9c470000ed7a912600dd4882000007ec0402
  | 2 => 0x3100ffff93ffdfffdd825450bffe87de3100ffff93efdfffd98250503ffe079ac081fffff9fed1ddcde2070cbffe9c5700007aff01d8d11085000400b99e80540000ffff91eed1ddc98200003ffe04123f7effff97efff37b31df8f37fff63b8cefffffffdfef115a77dafaffffff8750000ffff91eed115810000003ffe0010f181fdfffbf78fff5de2575c9fee9fcf3100fdff93e78fff598250501fee078ac081fdfff9f681dd4de2070c9fee9c470000fdff91e68115010000001fee00003f7effff97effffffb9ff8f37fff67ba3f7effff97efff37b31df8f37fff63b80000ffff91eed115810000003ffe0010fffffdfffff7afff7fffffffdfefffef
  | 3 => 0x7520ffffdfefffffdbdb72703fff5f9a5420bfe34c28fce3d3d9322035355f1038087aff05d9ff12a5144c22b99f827c30007aff05c9ff1281104020399f021810003ae30408fc028110002031150210
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfe47f7ffffbdf76efefda09fff7bf9b5de45f7bfffbdb76cbef8a097ff7ae9b1a1fabedde6d76ef3fb07fff87cd777ee21ba0849005368934107df682087166ea042b6dde6956662fa05a0987c5371a48040b69de6952660ba00a0907c5261a0ffbf4fefff7bf99f77ffdf6fe3bffe7ffe0747efff39f10e76fd800fe33bf835fe0747efff39f10e76fd800fe33bf8357fbf4962196ad99f45ff5f6f83ad9e5fa1ba0ecde65368937307df686097766e21ba08400042489341075f680085164e8044f7b4fe841668be8820955e7069818044f7b4fe841668be8820955e7069814210db1faa5b2bac2e2089c32acaa0eb
  | 1 => 0x1f8b81000c60ef189027ff01cc407ca01f8b81000c60ef189027ff01cc407ca01b808000042089101025f600084064a0040b01000840660880020901c4001800040b01000840660880020901c400180ffbf4fefff7bf99f77ffdf6fe3bffe7fde0547afff39b10c36f88007e33ae8317fbf4962196ad99f45ff5f6f83ad9e5f7fbf4962196ad99f45ff5f6f83ad9e5f5fbd4922196a999d05fa5f6783ac8e5b7e0741621928d10e44fd000f832998155e0541221928910c04f800078328881121ba08400042489341075f680085164e01b808000042089101025f600084064a21ba08400042489341075f680085164e01b808000042089101025f600084064a
  | 2 => 0x7ffbb85b01ffeff7c977fffabdcf97fedffdffbfffffbffdbffafff7fffeeffbffffffffffffffffffffffffffffffff7fbb084b017be9974177df6aa18f967edffdffbfffffbffdbffafff7fffeeffbde45f7bfffbdb76cbef8a097ff7ae9b1fe47f7ffffbdf76efefda09fff7bf9b5de45f7bfffbdb76cbef8a097ff7ae9b17ffff97219eedfffcdff7fff9fed9fdf5ffdf93219ee9ffd8dfa7ff79fec8fdb7ffff97219eedfffcdff7fff9fed9fdf5e45f13219ac976c8cf820979f68899181f8be9de6d72ef1bb02fff07cd667ea8040b69de6952660ba00a0907c5261a08040b69de6952660ba00a0907c5261a021fab85000c64ef3c9077ff81cc517ce
  | 3 => 0xbdffbcf055e6def3d9df7ffcddf55fdebdef24e055a4d453d1df763cd5355f147fbb084b017be9974177df6aa18f967e3dbb08400162c89341575f688185165e3dab00400120c0134157562881051614
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x20820000000841c000000420c000000210500000010820000000840c00000042040000002100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x408280000020410000000c20e0000006106000000308280000018410000000c206000000610200000030800000001441c000000a20c000000510500000028820000001041c000000820c0000004105
  | 2 => 0x2408380000120418000009020a0000048104000000508380000028418000001420a000000a104000000508180000028400000001220e0000009106000000488280000024410000001020e0000008106
  | 3 => 0xc0110100004120818000200c40e0001006204000080110380004008810000109240c0000848206000040410300002018818000100c40a0000804206000002488380000124418000009220a0000049104
  | 4 => 0x14011020000901881c000480c408000200a20700010051020000801881c000400c4080002004207000100110380008008810000309040c00018092060000c0410300006010818000300440e0001802204
  | 5 => 0x20249020000a120818000501040c000280620700014031030000a018814000500c408000280520700014029030000a014810000500840e000280420600014021020000a00881c000500440c0002802205
  | 6 => 0x242410300012120810000901040e000480820600024041020001201081c000900840c000480420400022241038001102881c000881440c000440a204000220310300011018810000809240e0004049206
  | 7 => 0x90021020004800881c002400440800058492050002c2410280016024814000b01040a00058052050002c0210280015120814000a81440a0005406205000282490280014028814000a00c40a0004848207
  | 8 => 0xa2011038005100881800288044080014009207000a00490300050024810002801040e0014008206000920110380049008810002401440e001200a20400090041038004801881c002400c4080012004207
  | 9 => 0x1200290300090014810004800840e0024004204000aa0510280055020814002a80440a001500a205000a80490280054020814002a00440a001440a207000a20510300051028810002881040e0014408204
  | 10 => 0x1a804902800d002481c006801240c00254062050012a0210280095008814004a00c40a0025005205001280110280091018818004880c408002440420700122011038009100881800488044080024005207
  | 11 => 0x4a0080118396009028c14b00480460a55028023072a8040518395091008c1ca80881460e16340093070b1a00498305850024c182c2801260816120023070b0080518385051028c1c280909060e0035408205
  | 12 => 0x159038083058a89001183c540a018c1e2a0500860f15018023078a0980498335012020c1da80901060cd4024063076a0120318325051008c1d280900860e940100a307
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 53 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 21 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 53 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 53 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 53 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 53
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
  | 5 => 104
  | 6 => 779
  | 7 => 439
  | 8 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa2ce7d1aa2147a4a9d607ed39c4574ff9a8024ce9a3275d2999de48b98fa57c198ba742c97ba4cb38e97cc2e8bb14eb7842475e28133cdd5800f4c4b7d2f33607595b3b5737606b7736804d4701be5466e9594a86ddb43bc6aaa933b66927c436577726f6186fa3b60febc8560bc8a245f74b4745f234a9b5c7d6ac557c9c99e55d59c734fdcd5e4490ad4c34758a7324617139e43759cd23d63db5e3ca804273b576e79360ffb2e34dab94d34d5100633dc90ab2feb7fd12a7bd46429ee879429bc861328dcccfd2855480b24316b8123e3bc85232aebaf22a10ca8220f577b19428bd10f55a6ab0f49110e0f0ccf8f0e1b78620a4bd45f03a0d3d1026d7d7c
  | 5, 1 => 0xfe619d83fa23f5bdf84e023ff846db5bf3f4fbfff3add1d4ef28b922e94e7015e7df2f92e39634f3e2a3bc76e1efc3b4e0d71836dacacc04d74d75d2d677d5d2d51bd009d152ae27d14e275ed1007862d06be71bcda2f7c8c640d33dc5ac41f6c355f32dc1bbee8fc178d8cbbd343934bb96e784baf27872ba7e9844b80e6b92b801d065b579cad7b2806d85ab31c274aa69426ba6e9e7d6a6095c3aa451b03a
  | 6, 0 => 0x1726ba4a16c52f60169a0e671581008514de6d04138fd071130e81c812ef325112e1a015123608d911e5f15511a5ab94115fceec115886ef1140a461110bb437109d549f105f43381047ecf110345bfb102112420ffa72b80fa4accf0f218f5a0e9f36a90e3886b40cb8ef060bf0396e0bc014940ba6c83b0b5c12cf0abb33b809dfeacd098dab74098d2a1f0988474d097b227809727e5c092d16930923517c07d831ab07d4066807b89eda07a6a2430715b17206e1bf7806c80276069e79d90692cc3b058fe465057e6b8d056137be05353e5e04e60a00039c696c028140a0025a0a1d018b3ef60180eee401184d3200bc3b9700844ac6007e1eec005880d6
  | 6, 1 => 0x2e8b00b22e0e656f2e00a8f42dbd3bfb2db49c162d08502e2c7057df2bbb15d22b7c8cba2b763b882b505de72adf57cb2acc5ba02a7baee52a1704bd294187fd28f9de4e28bba05c280bc35d279f064626efd9e425fce91f251e7d0d24f0433624d9a154249a1512246658272445cec323e4002023e1f4f4236c323023625ab6234f23852301f354228b45be2267062f222a145e221b0c0221b05b8f20ffcb0220faef991fe04fd21fb93f411f612e861ee177821e1a2fba1da25f031d6a01011d6753d01d43eef41cc906401c56849d1c1f2c001b0c39401a7abc6b1a6a4a2b1a4d739c1a2ad3771983100b186b468a184a1d88179afe54178ca3f417739a2a
  | 6, 2 => 0x41453e0540385a923fd834593fbbd1853f84ea353f666ee53f5f6e2a3f42ac8c3ef4a0a73e084d953dc4c75f3d8289b63d6e2c573c88efb73c46bd563bfd31913ba04c273b6818073b576e793b388eb53b133f053afda5203ad429363aad7dcd3a6a6bfc39685de53848cab438355f5837e64fc23752c90a37268366371896cc3689a143365ce25e362be7c535f894c03583217134f9426a34b01af634a85e033434db8e34112a863400e6f333d6bde433d0a50a33ada9fd32ff9e0732acd74432596b613205e4bd317c38663176498e315fcfa53143d5c5311dcebd310205843101b1fb30e710b8309ce17b305bce083052174f3042cb2d2feb7fd12f793198
  | 6, 3 => 0x565a8670562f311655d9e04755cac74f55abc88355999e235543975354e8324a549c52a654706193532edde45329f9375324872d531c109a523f566b515b7e6650d3c35450d083c5502bc1974f5df4d44f4a8af24f4222d84f39491a4f0135614f0039e94ea317b74e419cba4e11a79c4d706df64ca6b55c4c7d19274c7768a74c4f03154c1efb7d4b4df22b4aeed4c64a671a064a448f5a4a371942493063fe48d60bdc48a92a29489758be482dd17c480ea6f147fd92ed472d45c846ea479546c875484672af5f46671f6b4634c66d456d393944ef5f5e44e5385d4498653e441f0b1543e3027643d931834386f196428e172442480dfd418cae3441893648
  | 6, 4 => 0x6b2d61ab6b0cce656a9c9a1a6a09fe6d69ef469567a8f7616762ccde6729d09866f6b30566d1c9ba66ac32736667505f664ca8b26641537665b3d081659d6e706585101c657ecc5b6560d08d64ceab84643bcb126438246863edc54f63ca810163c6548f634917dd632b3114631274f763045665624a8f4a6216095361d226a76117e7fb605e4048604338f95ecbf8cd5dee83095dcfb8f25c16ee815c105ab65c086b765bbe45c65bb5adc85ba9b3515b9368795b262b335b01eba45ae23bcb5ad564ce5abb75ce5aae514f5a3a34c059f8f59559ab46995916b55258f816ee58f275c358c54306584ee38957efe34557d54cb357c73ac1575088ff56730fb0
  | 6, 5 => 0x7ecb957d7ddb7ec47d66b22b7d3521fb7bde9db27bbfbdee7baff10b7b6395e07b56638a7b506fd779fd657279b0646178eab20578cea3c0785ab0c47813409577cfa83177b46d71777d5935772912e6770af4e477065d227703116076dbe08576ccd8397689d415767fc3f9766e8019766628aa76575b6b764a408a75f707cf75e6061675b076507553144e75374a2f744e2b7e7446ee6573cc67fa73a8733e7356f2477334067d729c836471e5cd3971e1419571ccea3671c4bba5716e3ff171095d1870cb5ef3704d4524700ff1266fc260496f29e8a66f0270236ef5b34a6ebbc7d96e20cb9a6cf75bd46cac0ffb6c8a615a6c8a1e8e6c2814d66b7e1d86
  | 6, 6 => 0x95710ded94ead4af946e3df59407fb8793b60d1d93989ec49396c108938c039793412b5492a6521691d7e4ca91cbeb60916dcdb6915af28d912c068190c6f825909c2ce990798cc490794929904fc08c8fe4b7e28fdd1b498fc078538fb6409a8f8672588f6c6a408f36994c8ea3d6e38e89fa008e2041d98e09bda98da2289f8d9cd6c78d73b00d8cca83998c3ae6ca8c1199e38bd521648b9d26878b3f08dd8b2281d78ad2158a8a09c78989f7fbc78926020a883566a186cfcaf886ba020786b8da3f8472cb39843e708683e549a782ed9a3b82741b08823124e4821bf4bb81bcd756816e44d58151f4be81073200800c196e7feb15de7f91d1e87f6626e2
  | 6, 7 => 0xa6a0d09ca5d403e6a5d072b3a589ca69a4f21c9ba4e290b3a3e855aea3bfc678a38df4e0a36dbae0a343de46a334a163a2f61766a16c3686a16a9caaa145a79aa13deaa7a0f4ebbfa0d800fda0ca6832a0721d4fa05adb589fc7d1c89fbbaadf9fb6d0a99fae21f39fa14ee39f5697069f4e6d999f48979b9f3340819f0f00f29e041d209dc57b0a9d4a5e299d27d37d9c525fce9b1999889a7ebf879a439ccb9a1089eb99b1140399abb96b999ddcd2993dc5af9910a1f1987f61ab9845a4779836724197e9cd67976f46fc96f435c096c6469996bc75a696916d06968c17c196841438967caba496610f809653a0bb96512e2c96450ceb9620cd5c95f58311
  | 6, 8 => 0xbfa500d9bf8f541ebebc788abe5d603ebe2defa8bd9dcd88bd880497bd3900e2bd364348bce0a4b1bcc168acbbde0667bba30b7bba37939aba05fa9ab9d5aae3b8dcd071b855fa5fb83c4765b7e37ecfb7d7ef95b7625c80b6bbb1beb6b996e1b6a998b2b626eda6b56eca62b52dd36db510acb8b4931f91b3fe7b55b3cc1514b37579e9b2f1a31eb2daa725b294cff3b27df39bb1ef0574b13e9bacb12d6953b1068606b07e66f1af76c5faaf55dfa6af42f712aed9a988aea94d19adf71576ad9adac9ad9546d3ad675019ad54fc4fad4d82f6acd85a90ac2116deac0841a8aaf71750a93d90cba91eb107a7caf1b3a7996183a76c880aa76429e3a71b47b4
  | 6, 9 => 0xd2917437d21458ffd20cff13d1e44f91d1711522d10a2f1bd0d89fb3d0d157b6d0a61bdcd088ee0dd070b7e9d028ea4bcff45cc6cfc44df7cf46d03bcec1e1d5cea3e91dce3e9c92ce240600ce180770ce09bedccde73395cd944929cd8a7836cc9b3597cc7dea63cc0a4118cba9b110cb56f506cb3c4085cb36eb97cb196045cabf1ae0cab2ec54caaffd9dca4432e0ca410111ca2c1150c9ee3907c96d1838c8bc95dac8303d1ac80ef6cdc76a2f79c756fa31c6c27420c5e709e4c565690ec55acfaac4d157c7c4c9115cc4c485b8c4856fe9c45f5642c4518414c4452a89c3fdba5ac355f32dc29dbc62c1e64e43c0e5507cc02b3da5bfeb065ebfaf4f20
  | 6, 10 => 0xe610f9a2e5fb03b0e5a9c9c7e46f84e7e43e36b0e43552a9e412e5d9e3be9f8ae27a0903e1dfd6f6e1ccd6d3e18695f3e17c019ae0c386e5e0c3450be0adbdf4e06e05bbe03dffe2df625a0ddf2b0703def4de06dee1c810de971f2bde3a8a9addde831bdddb6fa5ddd90594dda39986dd7889e5dd38391bdcdb3feadcb171eadc369764db6200c2db51547ddb303c9fdb045742dad7a904d9f8bd70d979ea61d956cdc0d9530fb2d91be42bd897c3c4d8538ccad852b0e2d821aed1d733c09ad70e1a5bd6c95c69d67d8627d628af5ad6169a2bd586210ed5710815d41b93ffd41860b9d3f49e32d3d71f83d3d10e8dd32808e7d319a4fcd2ef5d91d2ad1fe8
  | 6, 11 => 0xfc495cb3fc2a3ab4fb9713ecfb1f86a4faaf9492fa8d29d3fa23f5bdfa1c5924f9f57e75f9e18f3bf99d597df98414bff913e717f905b447f8c3769ef87fd4adf86aae08f80b90a3f7cc09e0f78ba577f753d51ff73e1a16f61f026df5f2c7b9f5ee6ab5f5d95b89f524a83ff51a4ecaf4fbf238f44f7aa9f44de0cdf4070372f40445d8f3f81f52f3adac55f383db48f2739e2bf1e63184f1ac9ddef174442ef105962af0fb1453f0e2f3fef0ba0286ef1d5d0deea96a11ee61f9e2ee03d179edd5f5a6edc95a79ecf4f036ec9fd383ec945826ec19ac9cea95a7b2ea5989c6e9a5ab94e919ed6ee8f05fd3e8eb3cb1e8bd0804e7340502e6bd360de6995140
  | 6, 12 => 0xffe5ed26ffbb9eb3feb51ee1fe73fc25fe6d716efe24fcc1fd59b9f1fcfb5a7dfcf9acc2fce54d30fcbec32d
  | 7, 0 => 0x2a888a842a156ae129ce8d8629cbcfec29af788e2835f8ce282fd1562823b51a26cd203e26aa7e1223f7e924233f255622bc7a4a228b45be21c36011212ac2e4208b28801f7033c91f1124c81e8492181d13697a1c8c6d131c1307991bd883b619fcdcbd19898e1c19756bba18e4d82f18c9ab1717e3da9316cbddfb167dd83815f49f2e158fceae14b23fdf140214ae12a2c9fe1172235911517b4b0f37dd2f0d8a78630d066b980ca19b180bf0396e0bde243f0ba2fd1609dfeacd09bd6021097385df094cab30084d284806fa6a9606a6168f069c1e6a0641460f05eddccc0514ee4f049d523e035bd33d0352024a0345a23902a510990144182d0103ca99
  | 7, 1 => 0x47e3055c47971c9c476d35a846266215460f770545e89c5645512d7b44e9196e431312cb42b403ca41596a6a40a89afb4058deb63ff40e363f84ea353f42ac8c3f144ed93eeadb903e98d2273d9fbbbf3d6e2c573d3837b33cb8f94d3c62f9e53b576e793b28c1d23adc66a73aad9414399bc38338551ee1380f406737bdd50337ba6765374878f83683c5ab3654b14c3645a9003602a4dc35ad773a33ec86d53321440532dabc3132d8cb4c32b0e35532acd744321432e1315e9e00315a125c3111e8b030e710b830dc03ee3059e93d30521c542ffa94c52fda8cfa2f60ded22f41e4922eaeba5f2db05b7e2d532f8b2c267a9e2c24e0c22ba0e59d2ac37c4c
  | 7, 2 => 0x6fb56d036eef96c16dfce96c6dadd9d66d6cc8776d13ab906cee0d7a6ce020e06ccdcd166c512b576bf371d96b4aab856b2fc32c6b0cda836a6fe8176975341168f4ceb268cf3d3667cd6ed16743c27a66e558d16619a163637a6c02626ee82d62674b94624070e560e5074d60e36d71604338f9603106125ee478fb5ec168625c83587a5b7628385af420615ad8f3495a60222459f7904e5929e4ca5916ad9958bf552d58808c9957be753e5580c95554bf0167539d73c7532edde4529090545224739151dc9fc350d3c354502e92735014fdb04ff25d8b4fd121974caa10e14b8a6aaa4b82ce114b5bf3624b0f74944ae581bd4970cc8e494c888f48f8b064
  | 7, 3 => 0x9185cfda9082ffe29001bed48f977ff88f6d2d8d8ebfa1028eb098a68db76d598d4355498d1813138cca83998bf6bb2a8aafbc5e8a37eba789bd03a78945e20989202c7388ec114186e30040853d32d18500d32e843d2398840926ce837dbab6832394b582a57ae6826826e882168d29820e19378203566881454d017fa40e6c7ec1478a7df55b907dd631057cf4cfdc7cb1d1a97c8fff5c7c62342f7c3a39737c1933297b34c34d794e7baa7946e4da7857196b7855a13877af344e7750c05c759fbe6d748120a374126c6673d4318673774c1c737400997353b39b726164867234d19e71f6c46271d89de471bd70cc7167d63b70aa25dc704f9b9e7031f610
  | 7, 4 => 0xb51efb52b4d26842b49d7906b4931f91b469ededb37fd439b2fcac0fb2ce1606b1c4b535b0b497b9ae962dd4ae223ad8addacaa9ad1c22b5ad01e400accde736ac6dc0fdac515e29abc90794aba98c89aa738359aa585641aa0e7879a91e7c5ba892be35a8640d78a835d8cba7a8cba9a79e3fb0a6c673b7a56115f2a53a3b43a530e5ada4f920a9a4ddf391a413b06aa3e855aea3ae2370a30461a0a145a79a9fb6d0a99db35b619d85706a9cf15aac9befbffb9b0231099adb565a9a9635989a099c70994ca46b9929642998f2bb2898e7d3eb98cbe0799812195e9774e46f96ac9161963188df9587ce599560f3aa93e75aab935188d792f78934929275c3
  | 7, 5 => 0xdca57dcadc466ec9dc175a6adbe19e49db97fcc7db51547dd7c2ee4fd7662388d73226bed721471ed70574bbd69f8b11d6825908d62112c1d5fa3812d4fed372d4ab1eebd3975d0cd1e789e0d182b960d0d157b6d08351f3cfd813ffcfc0bdb8cf99e309cf73437fcf423319cdb1577bcc6d2730cc3fac67cc0856b0cae5c4f2c8a932b8c8a5e75ac7510272c68e8239c660f9f5c640d33dc6174aa0c5bbd83fc5acfdc7c5a0ab27c5880267c532dce7c400a038c2ce5cd8c1e0c77ec1d923f7c095c867bfd1519dbfbf85dbbd52b618bcb27791bc6664cebbbc499cba05fa9ab9e02942b8b5244fb7e37ecfb784616ab6cca5e6b64a85efb623ab40b56b9880
  | 7, 6 => 0xffba396cff34a24cfe6d716efd811e5cfd31b98dfcffa936fc9b85adfbf2f866fbc9b57dfae0e8cefa8c0fccfa4cf9fdf7ccf55ef763b84bf75095aff72122fdf6af1dfef69f542df389fb4df365579cf07ad64bf004eaafee8098a7ee03d179edb8d4bbed329c60ed2fdec6ed04d362eccb0e46ec8120f5ec4c3155ebfaccd8eaf55d81ea312f18e8d5bbe9e8457dafe78a70b2e69c076fe645f105e6208924e5926511e3be9f8ae36264dde35cd0e7e1e8a0f2df3c9290df321008df0f4657dee86ba8de5a4849de30f886dd60eb97dd291c64dce2d1c8dcbcbfbb
  | 8, 0 => 0xfd188c86e9475e4de2354b11ddfd62dfd975ad84d37ae575bcaa8a54a7be4e76a2db35a496aaf7857f3856a26bca2ef067219c70578aea253c6da0a33c08d0233b576e792c66de4114f99a1c058847cc05616d1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xb90eb4415c591950c7b20b5185c08f5bae0dad551cc50dca5cc4520e5bc8b728bcc3b1ae35c1cc2a0506273f2a97262bcb00b3524f3f2bc9c5ad5a9d41ba36c3
  | 5, 1 => 0xb7bd940dcb275208c2bb51b8b5195cc6c5c64140082bb0afbeb52ab6b87e220ebfc91936b63b06c3
  | 6, 0 => 0x3c926b28108f51640017007e18354b8d3e5b409136594b7d59595d2953006985ab8bad4235000809401903091d4f1a19000c034f8d4055005117375347034f5b
  | 6, 1 => 0x2065c2a6c59679f59a6001702092a030a008103004f282b20020d085b83280d4f18af44845608ae8b00362a402a5e3d0044345b1a000d184f517e2a409c1a85
  | 6, 2 => 0x84554f5b9561a51b081c08017154884f4f08057b59791c693b1c00863a75365138218600369f034f184e620109390198040d529c9304513c8baa8a4b469e9763
  | 6, 3 => 0x8e0d9668032a180d8b38785b36620301743c8f9e046c0d94068c7e1a1848925a0b8a185319084b8b51006f094617364f4046540640906b022a1d08373a2f847e
  | 6, 4 => 0x4f125c530aad0246008c0621658a7f8a00174341501e28ad42094f085140698e008b9b0208ad0d170e0e8a1c0800368d8a4f170b2b28037d5b036a51002186a3
  | 6, 5 => 0x255341b01594da4938d286f4f7d7d430903174a3b2c445936080302a145220003591903518b193419514a401c4f19045b55589e192867180062410322190a
  | 6, 6 => 0x1d6a596e08600188a26617938b746d0e595b0b0a002236ad080207030a041889a88097020818948c0106513628025b035fa509530a3e60093a18140008a6088b
  | 6, 7 => 0x495f0b09117f7500a58c0421083641ac0b283a02063e0f63720468a6ad18004218a103178a694d03511c4f59a202571c234f8a622b176170073e01926d035b8a
  | 6, 8 => 0x65268492a3600595ea1496902599a433c00997c8256ad4f5459924f8a7a40010346572a40598a9d9d0b366418079c0040515b190045409d59066f5c365b023b
  | 6, 9 => 0x8a001da40359180c0b1a03024d008129685b02598b200e000a1c1c0131401c17455d9c1a801a4c5102028b405bad6b0003024c4f0d04037f7f031aad1736035f
  | 6, 10 => 0x9540308173673760124ac63a0459c030219011c179c5f366e8a7f6b491a5112ad02a91f638564596f5b6c688400221c018a56500906650a0a2b02067040175a
  | 6, 11 => 0x20247aa0102008a8b000b4b6400099c023c63394903ad368e1744080d51524038889b42601a8a02406e872f59818199079d403a2a2d5b014240a05b4001a617
  | 6, 12 => 0xb5e5b03a7360a776e0a6b
  | 7, 0 => 0x202b1a2e280313281a3313111a000b002a15201a2e2e1e021c22151c022c0013110f0d1c2a000232042a2829022003001a1c2c1e0d010b111522070003130d1a
  | 7, 1 => 0x21e2f221a1c112c131e020f1c1a001b22021a1a020b2e2a0528221a240b003028202124280d041c03302c110302210b0f0303241c2e1e01131c00320d0e0306
  | 7, 2 => 0x1c0d300f2c0b1c2a032e301c031a28320d03062b2a1e320022240d0e02002c031e1a150024220628112c061c022c00110b0f0000282a2a30001315150d0d0003
  | 7, 3 => 0x7280402222c132a28300006062e04241e1c0b02062e2f001c1115041e130f0d0b021e1c281a0f1e021a2030280f0b2f2803020b0b282015300b240028000312
  | 7, 4 => 0xf202400220b11281506282c2c1311120b1c031a0d002a110b2a0b1a281a1e200232022a000d0b03030d131e030b0d1d2c240028222a1a00060f303200022c0b
  | 7, 5 => 0x1620241e04020b1c1d20040f01282a0013000d0b0c042a0b0d2802283220302a24000b070004032e30011c15220f0d021a2a1c3203320f022803020f1e2c2e0d
  | 7, 6 => 0x222a00061a2a0b3032002806321e1c30150d251c0f021102131a2e0b2c282201281a131a3022041a2a001a2a1a020d0f110b001c2e1224
  | 8, 0 => 0x40404040606040404070606040406040506060406
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_269 roots_269 6 s ws hint
  | 1 => checkCutEntry dom_353 roots_353 5 s ws hint
  | 2 => checkCutEntry dom_446 roots_446 6 s ws hint
  | 3 => checkCutEntry dom_536 roots_536 6 s ws hint
  | 4 => checkCutEntry dom_590 roots_590 8 s ws hint
  | 5 => checkCutEntry dom_608 roots_608 9 s ws hint
  | 6 => checkCutEntry dom_613 roots_613 8 s ws hint
  | 7 => checkCutEntry dom_618 roots_618 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_619 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_269 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_353 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_446 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_536 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_590 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_608 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_613 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_618 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_619 goalM u ys) : RunD dom_619 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_619 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 62 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 62 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 53 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 53 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 12 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 0 = true)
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
def RootG (s : Nat) := ((roots_619.map (· &&& dom_619)).sublists.all
  (rootCheck dom_619 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_619 roots_619 goal_619 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_619

theorem low_619 : Lower dom_619 roots_619 goal_619 10 := S_619.noCircuit

def dom_620 : Nat := 0xffffffffffffffff
def goal_620 : Nat := 0x2a2a2a702a2a3870
def roots_620 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_620 : Lower dom_620 roots_620 goal_620 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 1, 17)] (by decide +kernel) (by decide +kernel) low_619

def target (x : Fin 6 → Bool) : Bool := (3038287559846934640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_620.testBit r.val = true →
    roots_620.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_620.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_620, Avail mask256 roots_620 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_620 hfan 0 roots_620 roots_620 rfl hsup0
  set out := (execN C.gates roots_620).getD C.output 0
  have hout : out &&& dom_620 = goal_620 &&& dom_620 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_620.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_620 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_620 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_620).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_620)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_620).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_620 &&& mask256 = dom_620 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_620 = goal_620 &&& dom_620 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_620, hd63, hout]
  have hncT : ¬ IsConst dom_620 goal_620 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_620 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_620 roots_620 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_620, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_620 roots_620 0 roots_620 from rfl) hwsD
  have hL := low_620 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126921__k11_aux

theorem PEqualNP.Outside.V_meta_126921__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038287559846934640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3038287559846934640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126921__k11_aux.upper, PEqualNP.Outside.V_meta_126921__k11_aux.lower⟩
