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
namespace PEqualNP.Outside.V_meta_126785__k11_aux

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

def dom_13 : Nat := 0x1010101
def goal_13 : Nat := 0x10100
def roots_13 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_13
def pairsG : List (Nat × Nat) := [(0, 16), (0, 8), (24, 8), (24, 16)]
def r1sG : List Nat := [0x0, 0x0, 0x18, 0x18]
def r2sG : List Nat := [0x10, 0x8, 0x8, 0x10]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x181818080808, 0x181818101010]
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc1b73c7aac9aa05ba4060eae
  | 3, 0 => 0xc1b73c7aa4060eae0166b7a6
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe234b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080004000400020002000101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 25 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_13 == dom_13) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_13.map (· &&& dom_13)).sublists.all
  (rootCheck dom_13 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_13 roots_13 goal_13 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

def dom_14 : Nat := 0x101010101010101
def goal_14 : Nat := 0x101010000010100
def roots_14 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_14 : Lower dom_14 roots_14 goal_14 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x101010100000000, 24, 56)] (by decide +kernel) (by decide +kernel) low_13

def dom_72 : Nat := 0x505050505050505
def goal_72 : Nat := 0x505050400050104
def roots_72 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_72 : Lower dom_72 roots_72 goal_72 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 0, 2)] (by decide +kernel) (by decide +kernel) low_14

def dom_87 : Nat := 0x505
def goal_87 : Nat := 0x104
def roots_87 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_87
def pairsG : List (Nat × Nat) := [(0, 2), (0, 8), (10, 2), (10, 8)]
def r1sG : List Nat := [0x0, 0x0, 0xa, 0xa]
def r2sG : List Nat := [0x2, 0x8, 0x2, 0x8]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xa0a0a020202, 0xa0a0a080808]
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x7efc12002e7e5139099eda29
  | 3, 0 => 0x7efc12006e2dcc652e7e5139
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd2e242
  | 3, 0 => 0xd2e4ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0101080805
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 11 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_87.map (· &&& dom_87)).sublists.all
  (rootCheck dom_87 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_87 roots_87 goal_87 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 4 := S_87.noCircuit

def dom_88 : Nat := 0x50500000505
def goal_88 : Nat := 0x50400000104
def roots_88 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_88 : Lower dom_88 roots_88 goal_88 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50500000000, 10, 42)] (by decide +kernel) (by decide +kernel) low_87

def dom_94 : Nat := 0x5050505
def goal_94 : Nat := 0x50104
def roots_94 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_94 : Lower dom_94 roots_94 goal_94 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404, 0, 2)] (by decide +kernel) (by decide +kernel) low_13

def dom_238 : Nat := 0x303030303030303
def goal_238 : Nat := 0x303030002030300
def roots_238 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_238 : Lower dom_238 roots_238 goal_238 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 24, 25)] (by decide +kernel) (by decide +kernel) low_14

def dom_249 : Nat := 0x3030303
def goal_249 : Nat := 0x2030300
def roots_249 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_249 : Lower dom_249 roots_249 goal_249 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202, 24, 25)] (by decide +kernel) (by decide +kernel) low_13

def dom_350 : Nat := 0xc0c00000c0c
def goal_350 : Nat := 0xc0400000004
def roots_350 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_350
def pairsG : List (Nat × Nat) := [(10, 42), (35, 43), (11, 43), (3, 2), (10, 2), (35, 34), (10, 43), (3, 43), (11, 42), (35, 42), (10, 34), (3, 34), (11, 2), (35, 2), (3, 42), (11, 34)]
def r1sG : List Nat := [0xa, 0x23, 0xb, 0x3, 0xa, 0x23, 0xa, 0x3, 0xb, 0x23, 0xa, 0x3, 0xb, 0x23, 0x3, 0xb]
def r2sG : List Nat := [0x2a, 0x2b, 0x2b, 0x2, 0x2, 0x22, 0x2b, 0x2b, 0x2a, 0x2a, 0x22, 0x22, 0x2, 0x2, 0x2a, 0x22]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303020202, 0xa0a0a020202, 0xb0b0b020202]
def goalM : Nat := goal_350 &&& dom_350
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
  | 0 => 0x22229555fbae0451
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe743c700c6ff39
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_350 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_350 goalM u ys) : RunD dom_350 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_350 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_350.map (· &&& dom_350)).sublists.all
  (rootCheck dom_350 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_350 roots_350 goal_350 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_350

theorem low_350 : Lower dom_350 roots_350 goal_350 4 := S_350.noCircuit

def dom_351 : Nat := 0xc0c0c0c0c0c0c0c
def goal_351 : Nat := 0xc0c0c04080c0004
def roots_351 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_351 : Lower dom_351 roots_351 goal_351 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c0000, 3, 19)] (by decide +kernel) (by decide +kernel) low_350

def dom_359 : Nat := 0xc0c0c0c
def goal_359 : Nat := 0x80c0004
def roots_359 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_359
def pairsG : List (Nat × Nat) := [(26, 27), (11, 27), (3, 19), (26, 18), (3, 2), (10, 2), (10, 27), (3, 27), (26, 19), (10, 18), (3, 18), (11, 19), (11, 2), (26, 2), (10, 19), (11, 18)]
def r1sG : List Nat := [0x1a, 0xb, 0x3, 0x1a, 0x3, 0xa, 0xa, 0x3, 0x1a, 0xa, 0x3, 0xb, 0xb, 0x1a, 0xa, 0xb]
def r2sG : List Nat := [0x1b, 0x1b, 0x13, 0x12, 0x2, 0x2, 0x1b, 0x1b, 0x13, 0x12, 0x12, 0x13, 0x2, 0x2, 0x13, 0x12]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303020202, 0xa0a0a020202, 0xb0b0b020202]
def goalM : Nat := goal_359 &&& dom_359
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x902642eb5a4cf9db
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000c000c0080808084040404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2109fb6b9c966369
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfcf00c349c7b638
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_359 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_359 goalM u ys) : RunD dom_359 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_359 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_359.map (· &&& dom_359)).sublists.all
  (rootCheck dom_359 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_359 roots_359 goal_359 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_359

theorem low_359 : Lower dom_359 roots_359 goal_359 4 := S_359.noCircuit

def dom_363 : Nat := 0xc0c0c0c0c0c0c0c
def goal_363 : Nat := 0xc0c0c04080c0004
def roots_363 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_363
def pairsG : List (Nat × Nat) := [(26, 27), (11, 27), (3, 19), (35, 51), (10, 42), (35, 43), (11, 43), (26, 58), (26, 18), (3, 2), (10, 2), (35, 34), (26, 59), (3, 51), (35, 59), (10, 27), (3, 27), (11, 59), (10, 43), (3, 43), (10, 58), (26, 50), (35, 19), (11, 42), (26, 19), (35, 50), (10, 18), (3, 18), (35, 42), (11, 19), (26, 42), (10, 34), (3, 34), (11, 2), (35, 2), (26, 2), (10, 59), (3, 59), (3, 42), (10, 19), (11, 51), (10, 50), (35, 27), (26, 51), (3, 50), (26, 43), (11, 58), (35, 58), (35, 18), (11, 18), (26, 34), (11, 34), (10, 51), (3, 58), (11, 50)]
def r1sG : List Nat := [0x1a, 0xb, 0x3, 0x23, 0xa, 0x23, 0xb, 0x1a, 0x1a, 0x3, 0xa, 0x23, 0x1a, 0x3, 0x23, 0xa, 0x3, 0xb, 0xa, 0x3, 0xa, 0x1a, 0x23, 0xb, 0x1a, 0x23, 0xa, 0x3, 0x23, 0xb, 0x1a, 0xa, 0x3, 0xb, 0x23, 0x1a, 0xa, 0x3, 0x3, 0xa, 0xb, 0xa, 0x23, 0x1a, 0x3, 0x1a, 0xb, 0x23, 0x23, 0xb, 0x1a, 0xb, 0xa, 0x3, 0xb]
def r2sG : List Nat := [0x1b, 0x1b, 0x13, 0x33, 0x2a, 0x2b, 0x2b, 0x3a, 0x12, 0x2, 0x2, 0x22, 0x3b, 0x33, 0x3b, 0x1b, 0x1b, 0x3b, 0x2b, 0x2b, 0x3a, 0x32, 0x13, 0x2a, 0x13, 0x32, 0x12, 0x12, 0x2a, 0x13, 0x2a, 0x22, 0x22, 0x2, 0x2, 0x2, 0x3b, 0x3b, 0x2a, 0x13, 0x33, 0x32, 0x1b, 0x33, 0x32, 0x2b, 0x3a, 0x3a, 0x12, 0x12, 0x22, 0x22, 0x33, 0x3a, 0x32]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x30303020202, 0xa0a0a020202, 0xb0b0b020202]
def goalM : Nat := goal_363 &&& dom_363
def NN : Nat → Nat
  | 4 => 9
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa5822508990663ff98fb1b024de2b88c4d502f07488ea5ba18aaaff413e926a7086805cd
  | 5, 0 => 0xfb44649f4de2b88c193d3979
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x87634a731487304a8734a8324a9734a8524a9754a7434
  | 5, 0 => 0xa875350a87340a8754
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0c00000000c0c04040c0c0404c0c00000c0c0000c000c000c000c00c000c000000000080808080808080880800000808000040404040404040400c000c000c000c0000c0c00000c0c00000000c0c0c0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x61010490120a0a154c629a4ac884280841201181bcd735cb6d2ba6000000000000035eab39d65b537000000000000002855318a692b228651946925a8b3debfbdf6ff73f7e7bfbedbfb7d7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1f3edc74af9e3e3feffffff9ffcff3dfb02f73f18f41c8e0a13fa1e68381c1427943c0816d810a7f837900db02143f00fdfa49fbd601f217c6e3ebd80bc3061027e846073803048e2d418707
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
  | 4, 0 => 0xd3c286ba70dca5f56460e4ec64559bef193d3979
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x89
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_350 roots_350 4 s ws hint
  | 1 => checkCutEntry dom_351 roots_351 5 s ws hint
  | 2 => checkCutEntry dom_359 roots_359 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_363 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_350 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_351 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_359 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_363 goalM u ys) : RunD dom_363 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_363 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_363.map (· &&& dom_363)).sublists.all
  (rootCheck dom_363 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_363 roots_363 goal_363 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_363

theorem low_363 : Lower dom_363 roots_363 goal_363 6 := S_363.noCircuit

def dom_457 : Nat := 0xf000f00
def goal_457 : Nat := 0xa000300
def roots_457 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_457
def pairsG : List (Nat × Nat) := [(26, 27), (11, 27), (24, 25), (24, 8), (11, 9), (10, 8), (10, 27), (24, 27), (10, 9), (26, 25), (11, 25), (24, 9), (11, 8), (26, 8), (10, 25), (26, 9)]
def r1sG : List Nat := [0x1a, 0xb, 0x18, 0x18, 0xb, 0xa, 0xa, 0x18, 0xa, 0x1a, 0xb, 0x18, 0xb, 0x1a, 0xa, 0x1a]
def r2sG : List Nat := [0x1b, 0x1b, 0x19, 0x8, 0x9, 0x8, 0x1b, 0x1b, 0x9, 0x19, 0x19, 0x9, 0x8, 0x8, 0x19, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xa0a0a080808, 0xb0b0b080808, 0x181818080808]
def goalM : Nat := goal_457 &&& dom_457
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd96d8bcf808ff553
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000c000c00a000a005000500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xaa8df7731412ebed
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x46c700c3cfd73028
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_457 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_457 goalM u ys) : RunD dom_457 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_457 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_457.map (· &&& dom_457)).sublists.all
  (rootCheck dom_457 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_457 roots_457 goal_457 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_457

theorem low_457 : Lower dom_457 roots_457 goal_457 4 := S_457.noCircuit

def dom_458 : Nat := 0xf000f000f000f00
def goal_458 : Nat := 0xf000f000a000300
def roots_458 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_458 : Lower dom_458 roots_458 goal_458 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0000000000, 10, 42)] (by decide +kernel) (by decide +kernel) low_457

def dom_460 : Nat := 0xf0f00000f0f
def goal_460 : Nat := 0xf0400000304
def roots_460 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_460 : Lower dom_460 roots_460 goal_460 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 2, 3)] (by decide +kernel) (by decide +kernel) low_88

def dom_462 : Nat := 0xf0f
def goal_462 : Nat := 0x304
def roots_462 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_462 : Lower dom_462 roots_462 goal_462 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a, 2, 3)] (by decide +kernel) (by decide +kernel) low_87

def dom_466 : Nat := 0xf0f00000f0f
def goal_466 : Nat := 0xf0400000304
def roots_466 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_466
def pairsG : List (Nat × Nat) := [(32, 40), (1, 9), (10, 42), (0, 2), (32, 34), (35, 43), (11, 43), (0, 8), (33, 41), (3, 2), (10, 2), (11, 9), (35, 34), (10, 8), (0, 9), (1, 41), (33, 43), (0, 34), (10, 43), (32, 42), (32, 41), (3, 43), (0, 40), (11, 42), (33, 40), (35, 41), (32, 8), (10, 9), (3, 9), (35, 42), (1, 2), (33, 34), (11, 41), (32, 2), (10, 34), (3, 34), (1, 8), (10, 40), (33, 9), (11, 2), (35, 2), (11, 8), (0, 41), (0, 42), (32, 43), (1, 43), (3, 42), (10, 41), (3, 41), (1, 34), (33, 42), (32, 9), (1, 40), (33, 8), (35, 9), (33, 2), (3, 8), (11, 40), (11, 34), (35, 40), (0, 43), (1, 42), (3, 40), (35, 8)]
def r1sG : List Nat := [0x20, 0x1, 0xa, 0x0, 0x20, 0x23, 0xb, 0x0, 0x21, 0x3, 0xa, 0xb, 0x23, 0xa, 0x0, 0x1, 0x21, 0x0, 0xa, 0x20, 0x20, 0x3, 0x0, 0xb, 0x21, 0x23, 0x20, 0xa, 0x3, 0x23, 0x1, 0x21, 0xb, 0x20, 0xa, 0x3, 0x1, 0xa, 0x21, 0xb, 0x23, 0xb, 0x0, 0x0, 0x20, 0x1, 0x3, 0xa, 0x3, 0x1, 0x21, 0x20, 0x1, 0x21, 0x23, 0x21, 0x3, 0xb, 0xb, 0x23, 0x0, 0x1, 0x3, 0x23]
def r2sG : List Nat := [0x28, 0x9, 0x2a, 0x2, 0x22, 0x2b, 0x2b, 0x8, 0x29, 0x2, 0x2, 0x9, 0x22, 0x8, 0x9, 0x29, 0x2b, 0x22, 0x2b, 0x2a, 0x29, 0x2b, 0x28, 0x2a, 0x28, 0x29, 0x8, 0x9, 0x9, 0x2a, 0x2, 0x22, 0x29, 0x2, 0x22, 0x22, 0x8, 0x28, 0x9, 0x2, 0x2, 0x8, 0x29, 0x2a, 0x2b, 0x2b, 0x2a, 0x29, 0x29, 0x22, 0x2a, 0x9, 0x28, 0x8, 0x9, 0x2, 0x8, 0x28, 0x22, 0x28, 0x2b, 0x2a, 0x28, 0x8]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x30303020202, 0xa0a0a020202, 0xb0b0b020202]
def goalM : Nat := goal_466 &&& dom_466
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x79d52a11
  | 4, 0 => 0xbbba077aa65ceb928b0515457033dadf575ad51c55749f6c352f07361221f280
  | 5, 0 => 0xbda03d2abaa424b48ceb4af554429f0f36835fef
  | 6, 0 => 0x3869959f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xb9734
  | 4, 0 => 0xb4214b9874ba714b9704c9744c7414b9764ba924
  | 5, 0 => 0xb9424b975450ba974b974150b7414
  | 6, 0 => 0xb9744
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0000000ff0f00000000f0a00000f0af0000000f00e0a00000e0ac0c00000c0cc0800000c08c0000000c00a0a00000a0a307000003073030000030300f0000000f00500000005
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf9ff7d5af77bd3bb88ec1142a7191131eff7e3fdfba5bf66060082a508842c44eff7e3fdfba5bf66cf41c3ad3aa43e64cf41c3ad3aa43e64060082a508842c44eff763d9f3a19b6230be3c52c55bc19b30be3c52c55bc19bf9ff7d5af77bd3bb10081c02045a4099
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7e97fdafe3ff977d7e17fc2da3ff9175fb7dfe713ffde9e7fb7dfe713ffde9e7304dfc413abdc9663486798ee0af167c3004780020ad00643004780020ad00641049b4411a35c962cffb87ffdf52ff9bcb7986711f50e9830482018ec00216180482018ec0021618
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa10391036103610021000003000200010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 4 => 19
  | 5 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd812239e2034eddd27c8c12ba27dbcba3d018118b9b63d77399f90a5c275ef04b5faed74144b9063869959f2906bf9c1d320e041ab72a7718d0f4c712b84112108fc6d10df9d63f07cffc57
  | 5, 0 => 0xf14aad25de0dcf38c26cf6d0bc0e117bb9e75b0cb4f5a5f5b1a546b7a82f04c78d81998788bebc24859934fd7b039cff5e0d94a04f517d914d45e4874c77250b43046dbc3869959f1f1843b41ecaff54126ce0d7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x7748187556218056731
  | 5, 0 => 0x30331003303000302301
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 16 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_88 roots_88 5 s ws hint
  | 1 => checkCutEntry dom_350 roots_350 4 s ws hint
  | 2 => checkCutEntry dom_460 roots_460 6 s ws hint
  | 3 => checkCutEntry dom_462 roots_462 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_466 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_88 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_350 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_460 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_462 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_466 goalM u ys) : RunD dom_466 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_466 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
def RootG (s : Nat) := ((roots_466.map (· &&& dom_466)).sublists.all
  (rootCheck dom_466 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_466 roots_466 goal_466 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_466

theorem low_466 : Lower dom_466 roots_466 goal_466 7 := S_466.noCircuit

def dom_473 : Nat := 0xf0f0f0f
def goal_473 : Nat := 0xa0f0304
def roots_473 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_473 : Lower dom_473 roots_473 goal_473 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 2, 3)] (by decide +kernel) (by decide +kernel) low_94

def dom_474 : Nat := 0xf0f0f0f
def goal_474 : Nat := 0xa0f0304
def roots_474 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_474
def pairsG : List (Nat × Nat) := [(1, 9), (26, 27), (11, 27), (3, 19), (0, 2), (24, 25), (0, 16), (0, 8), (1, 17), (24, 8), (26, 18), (3, 2), (10, 2), (11, 9), (24, 16), (10, 8), (0, 9), (0, 18), (1, 19), (10, 27), (3, 27), (1, 25), (0, 17), (24, 27), (26, 19), (24, 17), (10, 18), (10, 9), (3, 9), (3, 18), (1, 2), (11, 19), (1, 16), (3, 17), (26, 25), (11, 25), (1, 8), (24, 9), (24, 18), (11, 2), (26, 2), (11, 8), (26, 16), (26, 8), (1, 27), (0, 19), (0, 25), (10, 19), (1, 18), (10, 25), (3, 25), (24, 19), (26, 9), (11, 18), (3, 8), (24, 2), (11, 17), (10, 16), (3, 16), (26, 17), (0, 27), (10, 17), (11, 16)]
def r1sG : List Nat := [0x1, 0x1a, 0xb, 0x3, 0x0, 0x18, 0x0, 0x0, 0x1, 0x18, 0x1a, 0x3, 0xa, 0xb, 0x18, 0xa, 0x0, 0x0, 0x1, 0xa, 0x3, 0x1, 0x0, 0x18, 0x1a, 0x18, 0xa, 0xa, 0x3, 0x3, 0x1, 0xb, 0x1, 0x3, 0x1a, 0xb, 0x1, 0x18, 0x18, 0xb, 0x1a, 0xb, 0x1a, 0x1a, 0x1, 0x0, 0x0, 0xa, 0x1, 0xa, 0x3, 0x18, 0x1a, 0xb, 0x3, 0x18, 0xb, 0xa, 0x3, 0x1a, 0x0, 0xa, 0xb]
def r2sG : List Nat := [0x9, 0x1b, 0x1b, 0x13, 0x2, 0x19, 0x10, 0x8, 0x11, 0x8, 0x12, 0x2, 0x2, 0x9, 0x10, 0x8, 0x9, 0x12, 0x13, 0x1b, 0x1b, 0x19, 0x11, 0x1b, 0x13, 0x11, 0x12, 0x9, 0x9, 0x12, 0x2, 0x13, 0x10, 0x11, 0x19, 0x19, 0x8, 0x9, 0x12, 0x2, 0x2, 0x8, 0x10, 0x8, 0x1b, 0x13, 0x19, 0x13, 0x12, 0x19, 0x19, 0x13, 0x9, 0x12, 0x8, 0x2, 0x11, 0x10, 0x10, 0x11, 0x1b, 0x11, 0x10]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x30303020202, 0xa0a0a020202, 0xb0b0b020202]
def goalM : Nat := goal_474 &&& dom_474
def NN : Nat → Nat
  | 4 => 65
  | 5 => 244
  | 6 => 75
  | 7 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff164495fd4b3255fcd2fa8afb1e8bd7f9cbf821f7b4e376f0266261efae2a96d958fc63d74f1ea3d4242eeec356adc0c06a8ab5bc8ab60cb3d8c3aab1e4ec7bad3cf3f0ab676ff7a899a02aa6c5c872a459ae249dfd79d59c19addb9883fd7c92331bdb8fe899538ef4dde78123be28789fafb476b5d92a736ae23f6f8ed7a96ad0620f6951ed98680a256c63f09f73609476eb5fb13e065f6b5b985f5a431c5cc466a75c26a032545fff8d5413326753ad7edd533547124991071047e0921047e0537b3bb1864a3892915f34741add2fd51ab22eabff5f2c75eb1922ee22a420c4138b2056ae6a1ca082651856d12c132ebcae0c98f4710c20bca608e9c607
  | 4, 1 => 0xffa5ca55
  | 5, 0 => 0x496bd90b45f67cf145f4b12d4583193c439e0ab04285cbf541f9bb4e41779fed4107e19b3fe2a98f3f32d56f3e6bee803df3b6b53825c2a436c1d104365f6d593640ba3e361cb3863521bda6351601c333c1bb25335b798732a66a4031d49f753113f6092fbb998d2f2f4ca42e3b17962bbd06df259e8aef247f016d22ee22a42275ead92141adfa1db437351cbe447e1b5ef2fe19de71071920f43b190c3bf418ba1a3518a11b4413f194c20ebdbab30ea4bbc20e536d410e4582e80e2c83f70c20bca60a16dee60837854806f027f706d8ae6e06d8a0f205b80918055e0261055d574d04c44dac03eb76650397ad1603733e9a03025eec02c7b3fa00f068fd
  | 5, 1 => 0x87adabf18799b46a86d00f6986a17dbe86753f2086420787862945f385fd0755844e30587faeac917d41c56c7c58c7537bcf39707adbafc37ac475f67aab77057a97bdb679b34d8a78a02fde73a69fe573151e0c72bf8fee728167d971ddc24671bbcfe66ff231a86f8151fa6b44d33e6aba8db76a5fbd6e69526dc2680aa59667926dcb662beab865f5d22665be859765b5a8ba657d9a5b63dbb64c629d6111628359d061a9b5ac60f90961603e98425f49f9565efa73cf5d5f29575cf7424c59dfbfcb54105d3b53ad7edd538736e5533a9250533547125321935f5235db2d513d3f98500e19a34efee7354d7da0b74d5388104bebe38a4a0519bd49ec1acc
  | 5, 2 => 0xd20857c1cc83e72acbf9eef3cb9141e8cb190a1dca15f843c99dc078c90f4680c72cf800c3b4de4ac33ca67fc28fa63ec2176e73c1e8dcc8c1bc9e2ac025cf5abe7baa4ebc18401cbc14d4e6b5d54b97b1fb6c70b00985afaf5837bbaedffff0ae28cd8bae007691ac5f95a3abf76d79abc24040ab676ff7aaae4adfaa72a9c3aa361314a97d996da8f7b914a636db48a465fc1ea340c412a2e57a27a2b9f1eba13d3130a0bd5839a0b8ae719c19addb9ad1e5af99c7d6ba98ca01cf987d68fd9851ca049790f1d39718ba0896c0f8b79648c0ec95bc9e10935c372e9342b609928dec2492331bdb90fdf47b8ff307d28ef4dde78b12ffe38a31ddfe890ca5f2
  | 5, 3 => 0xff4ba76dfc0b19f8f9d80cdbf8351419f53c8864f4743a83f3fc02b8f36fb5cff3611033f34f0277f2d6caacf27bfa63f1971095f09f2fe9f083f2e9ee9a1c5fee5db01beb34c86deaf8e117eaba5f10ea9f96c5e9c5f2a1e9c18551e84cdfbbe6bd3897e6a083ede5f5a9e9e598008be4acacbee22f94ede13630cde0feada9ddd99531dd615d66dd3a6a06dbd8c12adbbf7957db8bacfedb3dd054d98d88b5d9597c8dd878ba20d74f9ecdd694fd11d56fc505d5507080d542ec62d4dea50dd41160d9d3f0392cd2d850ddd27bba6d
  | 6, 0 => 0xd3086e76cb91c212cb198a47c60a764cc54fa0c6c3c5b4bec1bc9e2abd66dc47ad8c3639ad733748acfa44f8ab3fbcbca58b0952a4febc69a2b9f1eba249123d9d824dfa9d277db19342b60992b6692091c2341286753f2085fd07558589e859834665fe804560fa7ca810b76ef7917e6b3345ac6abb0de16a5fbd6e6910b26768e473c967ddc20666897b68662339ca628359d05f4265f4551e2d114e52f1df4e26b3414bd3fc3749e0d09e497cc665486a36194380ad9139a0613537987d55365f6d59358f743d29dfafa5273bfac626c3c2fb2616c2ba259e8aef256ff9442543baa62256ecf81b2507471a9db4f609ab2f6f08a47dac06d9211c04c44dac
  | 6, 1 => 0xfe59022bfde0ca60f27bfa63eedc9529e7d674dde550c1bfe4c32cb3e0c836d4dd3a6a06d72dbc61d6088455
  | 7, 0 => 0xc60a764c9d277db16a603d982543baa605d02eb9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x78ace08490f159b478acc88490b0f8f496f0f884787c4014a335e1f4787ca884a305fa64a31a1a4498f1597490f0e0143e3c405490f0e154a321e1c490acd8f4
  | 4, 1 => 0x90f179c490acc8f44c54788490f0f8a49720f8f498f159c4907c78149111e184a321322478acf844a2f1306491120a64907ca8f4a320f8f4a32128f4a30d20f4
  | 4, 2 => 0x90f1499490f159c4a2f0e08498acf8f4a335e26490f1598490f159945699108490f0f814a3053084567c788490f13a1490ace0f4907c785490f159e490f1d1c4
  | 4, 3 => 0x5698608490f0c954a321e19490f0f92496f0f81490f100143e547884a27c7884a320e0f490987814a321e1e4a32130c4a331e1c490f149c49110f8f490bcf8f4
  | 4, 4 => 0x91053014
  | 5, 0 => 0x14643c3880243c4c05243c5aacfad6a321e1f590f15972ca015a61e2128c882f132c990acf8f59ef159f10b21e2b3e3d6a48787caac860ad30f5a94643c3eb45e264221642b3e5c7ac878e95a65
  | 5, 1 => 0x145e1f109221bc4855642b3e3c72ce78ad308590d559f1eb4e43c567d5e2b4c3c42c8569880f5a9221ab3eb5242b4c5d643c68ad32c886f0f95590f13172ab21e2b4c8968c886f0fad190f13175
  | 5, 2 => 0x78ad3080cb3e42b3e3d643c3e5482c8567c7885a3213211eb215aa3e3d643d78acfac878acf81590ad41f1ead55a61e2140415698425378ad30859111e263eb4643c567d68c8787cb280787ca884
  | 5, 3 => 0x90f159f00a01e1f1015243c6e7caac88ef159f590f9e2b3eb2159f1e3567c87898aac178ad3085a121e354cb4243c567d6a3c567c42c88cf0f955a32233c3eb2643c567d68c878a4fac878c15a65
  | 5, 4 => 0x8ef15a610b2233c566540483e547a4880f15a65911a1ab3ea028c83e3d24465698bac882dd5a65a321e2638b21e1f3455643c70ad32ce90ad30f590b55a61eb21e1f2a4d61bc567c42bc5698b885
  | 5, 5 => 0xa2f131f10b220bf5699643c3e547ac88d0d5a4590acf8f16b4643c3e3d643c56a0fa8090ad30c478d55a610b4643c7499644372ad32bc567cb08590f1aa93eb4e42b4c3d643c567c12c878a53105
  | 5, 6 => 0xa74643c3eb19e2b3e21643c567ce2bc6aa5308590f1cab3eb21e2642055e2b527c42cd90f159f578ad30804b5242b3e3d55a6423c42c878ad31d5a3215a61ea0242b4c3d243c567ccabc4c7ca885
  | 5, 7 => 0x78acf880eb21b2b4c3d68c8787caac886f131550121e1f2a92223c567d68c886f13280a321e1f490f17ab3eb3243c567d64c856987a80a321e254a921e262ab21e2b4c0d6443567c7ac85698b8f5
  | 5, 8 => 0xa32131f1eb21e304c5568c878c132c8787cb955a321e1f2eb2213c567d404b90f0fa486aad30f5a321e1f02a0243c3e05242b3e587ad590f159f500acf8f108f131f1015643c74d532c878e959f5
  | 5, 9 => 0xa3221bc46a0243c3e15242b50987ad690f159f590d54a61eb215a93e3d69c878a532d490f159f578acf8f10b5242b3e5d643c56988a8090f1599400f131510921e2b4c1964263e547ac878acf8b5
  | 5, 10 => 0x90f182b3eb51e37567d642b3e687ac88af159f590dd59f1eb2643c5699643c6a7caad190f1a9f590f18ab3eb3e42b4c3d644360ad32cf90f15975a321e2b38a0243c56712443788caac88cacf8f5
  | 5, 11 => 0x78acf9710b215a8423d643c567c4a809098a8f401464261e93e43c3e5568cf90f0fac8787ca8859111e2642af1aa62a2168bc6a9842bc567ca885a2f159f10b0de2b4c21403c567c424878acd165
  | 5, 12 => 0x90f15a84cb215a6443d6446567cba8098f159f4a321e1f38b2e43c4c7d643c4c7c0ac86ab530f590b559f1eb220ab4c21643c569812d290f15a655698f8f10b21e2b3e415e30569842c8787ca945
  | 5, 13 => 0x78d559f10b4643c747d66c878ad32bc5698808578d53080aa02444787d21bc568c42bc567c40550121e2f3e921e33567d643c5698cad19d21e26590f13151eb4643c4c3d644678acfac878ed5a65
  | 5, 14 => 0x90f172b3eb21aa62a3d68c86a987a80a3220a6490f159f3ab2159f2a3d68c8567c7a8090acf8f48cf15a610b221bc565d643c5698e2c87898f8559119e293eb21e2b3e1d643c72ad32c878acf935
  | 5, 15 => 0x90f15a842a0242b4c891e2b3e2012ca90f15a65
  | 6, 0 => 0x121e305699404878acf97590f1bab4c7d804878d53155014643c6a99404878acf955014643c567d404886f15a65000243c567d244678ad31f690f15a94c7d805490f15a659f21e355699a43c6aad308600f15a63e21404878acf8f5
  | 6, 1 => 0x13e43c567d404878acf885014643c4c85404878ad51f500f1aab4c21643c6ac15a66012233c5699644378d55a660121e35567d404878ad310590f15a63e3d804886f15a3590f15a64221aa4878d55a660001e2b4c2100485698f8f5
  | 6, 2 => 0x14643c5699400090f15a640121aab4c3d400091055a64014e43c5699400090f0f95400028c8787d243c6ed55a66a921e2b4c85804e90f15a650121e2b4c3d643c6ac95a6690f15a63e55a8c878ad31f6000242b4c3d27c886f15a66
  | 6, 3 => 0x1215a6423d40487898f955014643c4c7d404878d55a6590f1bab4c85804878acf9650001e2b3e2100488ef15a6501221bc567d404878ad317590f15a63e21a43c56a931f690f1aab4c3d804882f15a65015243c567d403c56990885
  | 6, 4 => 0x90f1315400028c87899000090acf8f40121e2b3e696a4878ad31f690f15a6423d804878dd59f5013e43c569940488cf159f50121e355299404878ad49f5
  | 7, 0 => 0x4878d55a650121e2b4c921e2b4c7d404878acfa4878ad3215
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000f00f000000c000c00700070050005003030300300030000f0f0000f000000e0e0000c0c0000b0b000070700005050000303000000f
  | 1 => 0x5050505505050450505005050404505000550500005040504504040450005004040404303030330300003000300202030310f010f1010101
  | 2 => 0xd0d0c0cd0c0d0cc0f0c0fc0f0c0cc0c0c0cc0c0000c000c00a0f0a0fa0a0b0ba0a0a0aa0a0808a0a0000a000a0080f080f80808085050707
  | 3 => 0xf080000f050f00f040f04f000f00f000e00f000c00f000a00f000800f000000e0f0e0fe0e0e0ee0e0e00e0e0a0ae0e0000e0a0e0ae000e00
  | 4 => 0xf0f0a0af0f0808f0f0500f0f0404f0f0303f0f0101f0f000ff0f0000f0e0f0ef0c0f0cf0c0f00f0c0c0cf0a0f0af0a0a0af080f08f080808
  | 5 => 0xf0f0f0cf0f0f0af0f0f00f0f0e0ef0f0e00f0f0c0cf0f0c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x288ae026e0ee13b2000000000000000022200011808040410017011406701d12000c000008601a04005c045019c0744800b808a03380e8f767f29bfc7fb9ddc6450511181160099d9e4a6ff0f2e4373b341455e0c5c065565729bf07729dd6407e02298df23a2c80b8000312e4340800b808a03380e894457013707709d9
  | 1 => 0x7535dac81f97ade4aa6a35903e23588954d46b207c46b112a9a8d640f88d6223130dac807868de4226035900e01188954d46b207c46b112a9a8d640f88d62255351ac81f11ac44a84a341034225008844b838a173a1f88088006002804220011000c0050084404005c045019c0744a66b839b97ba5fc9088606002c342f0
  | 2 => 0xdffd1fdd7f31fc5dbffa3fbafe63f8bbfbbffcffebfdeefef768f8ebd18bc0edeed1f1d7a31781c204034100400100b59947c646845a035565729bf07729ddaacae537e0ee53bb15944a6fc0d0a4362b2014558081406000000000000000082400511000040095595ca6fc1dca7762b20145580814063a9bfd754fefd7f3
  | 3 => 0x11301ac807008c45aeea3fb23e23d89b5dd47f647c47b136bba8fec8f88f626d7751fd91f11ec4daeea3fb23e23d89a4dc07f641c0331349b80fec8380662611301ac807008c45fddffe7ff5fef77f7bbcfcffe9e5e87eb328f8c8d08b4069aea3f3fe2685a1e204034100400100b7bbcfcffe9e5e87eb328f8c8d08b406
  | 4 => 0x9bfa3fffe768de5f37f03fbace41b8b954d46b207c46b112a9a8d640f88d6223132faea87ce8fe66261b5900f0d1bc8e6ebebbb9fba7fd88980d6403804622dfff3fffff79fe5fbffa3fbafe63f8bb5dd47f647c47b136ffe8feebf98fe2edfff3fffff79fe5f37f47fffced1bcbf7ff47f75fcc7f174dfc0feeb3906e2e
  | 5 => 0x1bffa3fbafe63f8bb7ffcfffffde7f97ebba8fec8f88f626dfff3fffff79fe5faeea3fb23e23d89b7ff47f75fcc7f176bba8fec8f88f626
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdf534b87ce8cbab1bca6910e9d191520054d0e072830e0c6fa105c366425d508d420b82c804b8a1bd4038cc69078f077800201812020a000d00bb05801ba9100a0146030034502024006816004e04404000c020000c0800500a301801a28101a01760b003752203002e4100026a4002805180c00d1408080018040001810
  | 1 => 0x8dc21fa2c805bda11b843f45900b7b4233087289201636046a105c164025c508d420b82c804b8a1188411049009110007085e832014f4800a101c064021c10008014200001050002840701900870437ab271f8d30f1f0ef06440f0260416000ac947830434542a55928f869868e877f4d7e9f3a36fec46400e110000c2c0
  | 2 => 0xad536b83cb3cb8bc43a6ef43967a7a7bfd4dae1f3ef2eaf7fa9b5c3e7de5d5e21536381cb3c383c40a6c102967810388000800004c00037fbff5efffff7d7f72bdf47d37fb475ee47bc0ba6ff484bdc87780741fe0097390ef00e83fc012e202ca0583172404ffea6d70f9f797578804580040ce000746f10ff17c03fed1
  | 3 => 0x201de0190378005d59dd79f4f2ef9b9c87badfe3e5ddf5b90565a3c18b9a2a7202ca0583172404e4019403002e0009880b28160c5c90139006500c00b80026200ca0180170004dfeffd7bffffdf5fdcdff8f77fff9e9fb93ff06ebfff252f727fe0dd7ffe4a5ee4bfc13a9ff814b9c8f78174dfe90979016502c18b92027
  | 4 => 0xfe7fe8df7ffecadffcbfd13e9ff915bbfb7ff2fd3ff63f77faff5cfe7fe5d7efefffcff7fffcfdffdbff97e9ffb1fbbfd7fae7f3ff2ebf7f2ff44fa7fe456e73fff7fdffff7f7e43ffeff3f6fefafc83ffd3e5edfd35790aff1cce5be1c3e72bdf47d37fb475ee47bc0ba6ff484bc82f7d1e4cded157900ef00c81bc002e
  | 5 => 0x1fffffffffffffffffbfff3fdffff3f7ff7ffe7fbfffe7efff7febdffffefafffcffd1befffd95bffd7fae7f3ff2ebf7f2ff44fa7fe456e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1841400061040001840400061000001041000041010000841400021040000840400021000000001400000040000000c0000002000000040000000
  | 1 => 0x8d010810380920006024800004d10500038414000a10500028410000a101000284000009104000244000008101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 87 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 23 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 87 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 87 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 87 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 87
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
  | 4 => 134
  | 5 => 458
  | 6 => 69
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf424d6b5e7eec22fb7d5ba2038cb9b9a
  | 4, 0 => 0x83196771812590428116d1dd7f7900e97e3372c77c58c7537b8bf2c47ab2384b7aa85253746e9d6571e7b2c271afbb2c6e56196b6a5fbd6e6791eda1673e9c4e65e55e4863e504da63dc55305e8446f85e5e1be55d3c9e725c906fc95c18d9c55837fd4f51714bc045f67cf145bc4bf843db56c043b26e383e705a273abf0d2f3a46d56439a06135383253af35c1f3f734a98a8231baf2a32d87509d2d56995c2d0b45212cff70062840c7852543baa6250bf1ef247de7c62275ead921615c7820c95b801f5e5ab81ad2a61518d5dd6918d1aad716f047e7161698200e4bec620cb361b40ba0330a0b3ffa390a16dee609330ed206d8a0f204b4996f03b745da
  | 4, 1 => 0xf8f93000f774d0a1f5fc0804f295fb56f27bfa63ee019b3ded95e39becd08b40eb7ecef0eab99e06eab0cecae8d7ba61e7eec22fe6f849c6e6a083ede502ff49e4acacbee11dfe6fd98d88b5d87839f6cf5a6c42ce33d627cde50173cbceab2dcb9141e8cb190a1dc9cf7ce0c3cee58bc1bc9e2abdda3ffcb81c90bab8185e28b74b8999b5f456a5b3692b6bb2cd3cecb28f7ba4b22a986faa15b040a97d996da6ed10d1a68fc26aa4e333119fa49baf9ed3d3139d277db19ad1e5af9a59ade493d4f1d4935c372e92b669209060d11e8e0fe60b8cd0d6648c31e1d48b127fb98ac5824188f7598888c8feab888edbd986753f2085fd0755854c8ef9842756ed
  | 4, 2 => 0xfe59022bfde0ca60fd3d914dfd20304cfabf905afa371578
  | 5, 0 => 0x22566cce20c95b801fe30f9d1f6fed721e9860c11e6199251e2028f61e1a9e531dc16daa1d30bcdc1bfa4aed1b9f7aa41b24871d1b03bc421afee4b31ae591361ad2a6151a9db4f61a8264941a63c6261a130e601854ea8b16b5062215740b741501da1d14db29a51439c5cd1385c8591383fa8c134cd8a01230bcb510612c08102ca0650da0611b0d9cccbc0c13024d0b3ffa390a71af2f0a12a2e00986d5fb0964c71b095cbd540933a2e008e1b78608619def07d6cadd07153ddd06d9211c0650cdc4063040e305d02eb904d503f504b519990454341203b0c7f4037a96b703393bb8032bb82b02aa1631029c1d4e01ca6b9a0129aba400acc1b600a5338e
  | 5, 1 => 0x4385d2db437b32cf43595b1741818383414d9bc040f3098b407ad1c03fe1f6ef3f9eeca53f467a323ece42673ec049843ce942793c3fdad23ba977c93a9573553a73694939fb317e39a06135397c1c1b39390864384ea2253840a94237fdd28337987d55377c59b2376ae143373a08cf36874325358f743d346df9293439f2f03422f2d433fc032733f897f13369726a32fdbac832f9d781304f477f2fd70fb42f0b078a2d56995c2d1af95e2c1a0bf22be397fe2b8a873e2ae5ee3d2a654f3229df2f7b298fba51294006b4281acea827e888f427c3d0ac273bfac62726bdbd26c3c2fb2682f1042616c2ba260c9096258d9c41256ff9442543baa624f73938
  | 5, 2 => 0x65b9ba8365448e6564b3cb0063fe3e5162914d4960bbfd96605f524d5fef29075f63c72b5f3a1a415f262c865d7bc3965ca6efbe5c92f2fc5c49e3775c1866d75ba54a765b24ab6b5b0887c85ac961805ab049375aa92fb05a1357f859eb9b6f56aff32d55b63c2c551e2d1153b3c38f537cfc3852b94fae50fb4833507bf7784ff110af4f95e1d84ef219e44e9ae5ff4e26b3414dec47604dcfaf814dca6fa84d95aef34cccbdde4caa77754bd3fc374b1caace4aad18804a5f7d784a4455134a32e8f14a1c709c4991873a497cc665491f1d0748483b1d47733e98464d889c461498e345c13656457c7962451deb4f44acaca3445678a643fe0aa643ddb1fe
  | 5, 3 => 0x8f11a3ba8b5578ad8a9f1c048a9648898a0a0d8089a8e95487673f93860f87e6820c1ff6813c10378137d4f5801b48537f4569b07ef900e87ed3eb027d9a2adc7d411a587ce430df7ca810b77c50f60e7bb6e06c7b6867107b5701a57b29cb247a8dd93c780f82cd7624331e754d8c3874e5b45a739760a272731c4e7236fc2671d73cc9715cee37714a35f3709cff496ff4e0996f602a4d6da89eb26d204b6f6c0dfb2d6b96a6896b32c5826a749fc96a65275a6a603d986a03835f69ecef8f69bb442368e473c968d8773e6864dd0a68106a1e67ddc2066782523e670a1a7366ccaf6a66c0583466897b68664173266631f24e663132ad662339ca65e5de72
  | 5, 4 => 0xb716987ab6cee41fb64fb18bb5f255b5b5d779c0b43648e7b415c05db004c5e9af42fab2aea5940fae458741adba056dad8c3639ad733748ad0580b1acf9c4ceac8d48e6ab4d3575ab3f3c92a9ec50d5a9b86280a9442c5da8330a8aa7bad2bfa7461d5da6cde592a61ff5faa5ddaa9fa5cfd666a5ac8664a53bbfeea4d4b83ca4522e1ba346bc27a2c9b148a249123da1795158a0250aba9f06f4189dfa85c59d824dfa9d715f4c9d277db19cdafc439c62c4789c5602c29ba2054e9ba037819a59ade498ad1e8b986d2eae97d7fdac97c6d2a897010b859668c68596455c309597fa40948e2b68942f3f42938971349311396991c23412914fdfd5909ddd40
  | 5, 5 => 0xd395e844d3890d81d37bfd15d3086e76d238ad91d1ceb45bd0ff655ecf1dc305ce8a225cce69c591ce30d5d8cd99ff37cd212953ccc8e998cb91c212cb7ddda1cb60bf43cb5dc364cb1e555bcb198a47c90b898ac8970eb5c85fba83c7fe33e4c7f1dcaec7d4d3bac779a4e3c762b727c754be44c72822bec6ea7f5cc6dc8679c67ea90ac655df5ec60a764cc5937c1cc48e3a80c45c17c7c3cfa695c3c5b4bec1754a45c14f9c16c100ccbcc06adf1ac05ce637c01a0f78c0102980bf9896a7bee4b469bea3801abdda3ffcbdd87438bd66dc47bd603c6dbc19ea14bbe1cdb1bbbf19cbbb9961bbbb6995e6ba698f00ba6174adb9e0f04cb9d18a46b93ef168
  | 5, 6 => 0xf484b7b2f3e7ed9af39aa377f2f3b88cf2a83901f281644ff27b80c1f21fc054f1a6520bf08119fff02ca713ef9e8f33ef265768ef1df028eedc9529eea5b85ded314f43ec17a0cdebdf971ceb7b23adea652ae4e9fd7297e996a462e940b142e8d83a8be86a9fe4e7d5f4b3e501785be4c32cb3e4a21266e3942e2ae37a6994e2cc862ce28d7c67e1acfcaae176e574e0c836d4e0bc3a49dfc18511dea7c59ade15b559de06fcd5dd9d7d8edd996bc5dcd6f8dddc0dc970dad58ca3d9424348d93cc901d8225b4dd7478a36d72dbc61d71ddd4cd70e56d9d70be4a9d66be29dd6572243d6088455d5e6ac9dd5b1ebe8d5922040d4e8fad3d476b607d4426730
  | 5, 7 => 0xff916efcfebd5dedfeb3d274fe59022bfde0ca60fbdfb933fb5f1a28f7292cbbf7153b97f5a9efbe
  | 6, 0 => 0xe649d4e2e58ce1e7e2cc862ce131a7a1dfc18511de14f5b8de06fcd5d3898dabd308eea0cf1dc305c6dd7e60c6654695bdc6de19baa52cadb694f868ae00f6bbab4db59fa5c7297aa0705ef59dfa85c5934336338f11a3ba8e9949578e6d0ab98e18aa4c8dec6bae7e0125ac7ce430df7c50f60e7aabf72f7888f69976cf3ffb74b6f4d271dc53e86ef97ecc6a603d986701b33366c05834663132ad629894095ca6efbe5ab049374dec47604a1cf0c64970e7dc4701861046afaddd461498e33ba977c933f9181b2f33c65f2eb3275429dcfbda27e9091e143a45f70da76d710933a2e008e237b006e9f57006a336cd0650cdc4062aff0205d02eb905006dd4
  | 6, 1 => 0xfb5f1a28f9efe301f2a8b92be996a462e8ee1202
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xd4731
  | 4, 0 => 0x42091046318c6348dabacc6240b6239c511068078de3116c008eb2911d0188002584116002e45727
  | 4, 1 => 0x4411664e08b0ec8a1118b22d8eeba6d66d9d0539c6829c6678bb538968489c148e475031023458c
  | 4, 2 => 0x1f861d91
  | 5, 0 => 0x1c501100422444068400010009b0609998c0540319001088404080d00d1300400880142026804480
  | 5, 1 => 0x884245b88101a2198408a108344420644070006d092ac388d1180111ce73a882760821150e138007
  | 5, 2 => 0x89184002200441424d91632310442a01820000484208800421204e20042123220380e023100008c2
  | 5, 3 => 0x2071080540202299040200603808099c0719c035010421d8204da330011301819a0d138221300f1
  | 5, 4 => 0x234201440c3850400055131b2100d1711083cc4b00a739c461084a10b1802449321e60a88e108803
  | 5, 5 => 0xb08c60c0018106000c00447102087710863b22824c0209c2088c91380111808e110860022d10008
  | 5, 6 => 0x4221984009e66898110a041a0000040714009301001030803062310811050018a02c01ce801e64
  | 5, 7 => 0x800848004d80
  | 6, 0 => 0x10000200200002208820000010000000040000011000009000200200002408000000000002100400
  | 6, 1 => 0x20
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 5 s ws hint
  | 1 => checkCutEntry dom_249 roots_249 5 s ws hint
  | 2 => checkCutEntry dom_359 roots_359 4 s ws hint
  | 3 => checkCutEntry dom_457 roots_457 4 s ws hint
  | 4 => checkCutEntry dom_462 roots_462 5 s ws hint
  | 5 => checkCutEntry dom_473 roots_473 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_474 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_249 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_359 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_457 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_462 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_473 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_474 goalM u ys) : RunD dom_474 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_474 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 244 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 244 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 (range_split z5_144 z5_168)) (range_split z5_192 (range_split z5_216 z5_240))))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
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
def RootG (s : Nat) := ((roots_474.map (· &&& dom_474)).sublists.all
  (rootCheck dom_474 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_474 roots_474 goal_474 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_474

theorem low_474 : Lower dom_474 roots_474 goal_474 8 := S_474.noCircuit

def dom_475 : Nat := 0xf0f0f0f0f0f0f0f
def goal_475 : Nat := 0xf0f0f040a0f0304
def roots_475 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_475 : Lower dom_475 roots_475 goal_475 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f00000000, 10, 42)] (by decide +kernel) (by decide +kernel) low_474

def dom_479 : Nat := 0xf0f0f0f0f0f0f0f
def goal_479 : Nat := 0xf0f0f040a0f0304
def roots_479 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_479
def pairsG : List (Nat × Nat) := [(32, 40), (33, 49), (1, 9), (26, 27), (32, 48), (11, 27), (3, 19), (35, 51), (10, 42), (0, 2), (32, 34), (24, 25), (0, 16), (24, 56), (35, 43), (11, 43), (0, 8), (26, 58), (1, 17), (33, 41), (24, 8), (26, 18), (3, 2), (10, 2), (11, 9), (24, 16), (35, 34), (10, 8), (0, 9), (0, 18), (24, 58), (26, 59), (3, 51), (32, 49), (35, 59), (1, 19), (10, 27), (1, 41), (33, 57), (24, 57), (3, 27), (33, 43), (11, 59), (1, 25), (0, 34), (32, 56), (33, 51), (10, 43), (0, 48), (32, 42), (32, 41), (32, 50), (0, 17), (3, 43), (10, 58), (0, 40), (24, 27), (1, 49), (24, 40), (26, 50), (35, 19), (11, 42), (33, 40), (35, 41), (26, 19), (35, 50), (24, 17), (32, 8), (10, 18), (33, 17), (10, 9), (33, 48), (24, 48), (3, 9), (26, 56), (3, 18), (35, 42), (1, 2), (33, 34), (11, 19), (32, 16), (11, 41), (26, 42), (1, 16), (32, 2), (3, 17), (10, 34), (26, 25), (11, 25), (3, 34), (35, 49), (1, 8), (10, 40), (24, 9), (24, 18), (33, 9), (11, 2), (35, 2), (26, 2), (11, 8), (26, 16), (26, 8), (32, 58), (10, 59), (1, 27), (0, 41), (0, 50), (0, 19), (1, 51), (32, 57), (0, 42), (32, 43), (0, 56), (3, 59), (1, 43), (0, 25), (1, 57), (32, 51), (24, 59), (33, 59), (0, 49), (24, 49), (3, 42), (10, 19), (11, 51), (10, 50), (10, 41), (1, 18)]
def r1sG : List Nat := [0x20, 0x21, 0x1, 0x1a, 0x20, 0xb, 0x3, 0x23, 0xa, 0x0, 0x20, 0x18, 0x0, 0x18, 0x23, 0xb, 0x0, 0x1a, 0x1, 0x21, 0x18, 0x1a, 0x3, 0xa, 0xb, 0x18, 0x23, 0xa, 0x0, 0x0, 0x18, 0x1a, 0x3, 0x20, 0x23, 0x1, 0xa, 0x1, 0x21, 0x18, 0x3, 0x21, 0xb, 0x1, 0x0, 0x20, 0x21, 0xa, 0x0, 0x20, 0x20, 0x20, 0x0, 0x3, 0xa, 0x0, 0x18, 0x1, 0x18, 0x1a, 0x23, 0xb, 0x21, 0x23, 0x1a, 0x23, 0x18, 0x20, 0xa, 0x21, 0xa, 0x21, 0x18, 0x3, 0x1a, 0x3, 0x23, 0x1, 0x21, 0xb, 0x20, 0xb, 0x1a, 0x1, 0x20, 0x3, 0xa, 0x1a, 0xb, 0x3, 0x23, 0x1, 0xa, 0x18, 0x18, 0x21, 0xb, 0x23, 0x1a, 0xb, 0x1a, 0x1a, 0x20, 0xa, 0x1, 0x0, 0x0, 0x0, 0x1, 0x20, 0x0, 0x20, 0x0, 0x3, 0x1, 0x0, 0x1, 0x20, 0x18, 0x21, 0x0, 0x18, 0x3, 0xa, 0xb, 0xa, 0xa, 0x1]
def r2sG : List Nat := [0x28, 0x31, 0x9, 0x1b, 0x30, 0x1b, 0x13, 0x33, 0x2a, 0x2, 0x22, 0x19, 0x10, 0x38, 0x2b, 0x2b, 0x8, 0x3a, 0x11, 0x29, 0x8, 0x12, 0x2, 0x2, 0x9, 0x10, 0x22, 0x8, 0x9, 0x12, 0x3a, 0x3b, 0x33, 0x31, 0x3b, 0x13, 0x1b, 0x29, 0x39, 0x39, 0x1b, 0x2b, 0x3b, 0x19, 0x22, 0x38, 0x33, 0x2b, 0x30, 0x2a, 0x29, 0x32, 0x11, 0x2b, 0x3a, 0x28, 0x1b, 0x31, 0x28, 0x32, 0x13, 0x2a, 0x28, 0x29, 0x13, 0x32, 0x11, 0x8, 0x12, 0x11, 0x9, 0x30, 0x30, 0x9, 0x38, 0x12, 0x2a, 0x2, 0x22, 0x13, 0x10, 0x29, 0x2a, 0x10, 0x2, 0x11, 0x22, 0x19, 0x19, 0x22, 0x31, 0x8, 0x28, 0x9, 0x12, 0x9, 0x2, 0x2, 0x2, 0x8, 0x10, 0x8, 0x3a, 0x3b, 0x1b, 0x29, 0x32, 0x13, 0x33, 0x39, 0x2a, 0x2b, 0x38, 0x3b, 0x2b, 0x19, 0x39, 0x33, 0x3b, 0x3b, 0x31, 0x31, 0x2a, 0x13, 0x33, 0x32, 0x29, 0x12]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303020202, 0xa0a0a020202, 0xb0b0b020202]
def goalM : Nat := goal_479 &&& dom_479
def NN : Nat → Nat
  | 5 => 89
  | 6 => 266
  | 7 => 128
  | 8 => 17
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb793d0edb6351ca8b3bce31cb15d7ef4b140a674afe3a5d5adcb99c6ac301588a4a3c11ca1eb41099b5649049a828c7f9418a66c93c870ca9233dd0f9200212b909216dd8da78e058820ec6c8813fb1a87517981827d58247ea10e9b7d288c0e7867610f743577ca72b52bdc7052af656a17f69867f79888676d8c7a6380dfe257018066559afeef53416af751ed40ca508fa339505ce7004f025ddb4cd784e44bc967b2475813e846ace5764622285d401e82e23b3c369c39fd0044375fed1335f4eb3035824c6431f52a5e31ab5e932a1e90ff2a00242f248084371cdcd23b1b7ef29e1944c47b1411a5b41382dfff120721e30bb0fa2e0602769101762787
  | 5, 1 => 0xff6bc3eefe456fb5fe0663f2fd44d995fb2fcc47f5e1afe8f4cfd225f428ff06f0c4c120ee412adcec756516e976c2e2e20e0e58df535618d9a7fc8fd7964f3cd3897a66d113e264cddaec3bcad019e8cac6005bc9699871be0cfe59bc6e79a6b7bfd13c
  | 6, 0 => 0x3fd9b56d3f4142c23e2f8cac3aca70dd39e4556b375b8e35362305b235ae4cb3350faa343396f5bd337dec3432a64c3c320c41293161ae49304eb6472e5c6a142cf5e89d2bf97fc227882bf824c7c3de238d974c22521c33222715d521b99f9d21994e851f4f0e911edfc0371ed770c41cf4ffd41c047c1d1ad4fb30196db55719639bca18fa7ae318f62592187107f6177e431f17796c9015dfc6a115df77e2156358d6146df2b714691c2812de679412d8e15b128acd4e120399f310975659104d0b310fbc65b40dfaa44c0d595f530caa99c80c3d23900a98214d0a5434940a4f965b0a4ea90f08edb31d060f67e30551f82603af9b2e0342942a00f85500
  | 6, 1 => 0x7ee6d0777ea2cc317e9c5ff47e8cbbf27e3555f978c1b7f378bc2c6e784eb6367788b5fc775b367c76cd6f2c7393c563715fb2876ce157bb6a63e08d6a444fac69a2abab69933dbb67e25fea67beedf56671aa266608e9cc6578a331627c153d61deba6f6149136560a4bd52606827d55ffc89cf5e4579465e40a2b75d404ae25c6442a35a21b393588459cb578e2cb95764dbae5744d0bd571dd854567653e156190bcd5587bbaa528111af4ffc27244eb76bfc4d92854a4cdd79ff4c6505174c2c72734b4921824a0f375948a3479347c3ced54767d2aa4675fbde464382994586913d42cbd59542c69a754259243d41a15c4740fa42334016a7b34006c7f9
  | 6, 2 => 0xbe705761be10d69ebd0d2cfcbcb07981bc1deffcbb5f0ee0b8348a3bb74c2e4db73c607db69533f7b627fae1b627bdbfb620c9ffb4f372a5b460e920b3b99276b249d523b1ed2c06af6eb04eaf5029c0ad9591b3ab441eb1ab1126b5aaf6186baae46414a77bb334a59f1bd5a5255340a3e303fca3aad30ea160931a9e3d16699e1600a69d4e7ae09ce67fb99bd5e2dd9a67032199f98ce997d7089b975c30ce95f88d8495f5af579588391f956cbe969567e8079560084d93a9ea4591752b199013bde58daae12b8ca9a5d68b1e06998a96d33e89ceed6c89b9d02089935205877dd29586dc2e9481310fa18130fb40809ed45e7fe38c407fa29d8e7f737010
  | 6, 3 => 0xf7d77389f7346fcef72f993ff5a4e4abf3f9d188f3713710f35dd370f3223190f23739f3f223f341ee1020edebf51ee6ebb43034eb574f7ee85bb688e5af5832e5ad696ce55c07f1e38fb40be0755f6ce06a90b4e056fdcfe0522740e007e934df378edcdf04e371deb19772dd35d46edb651d93d887d86ad7b047e4d4eb5da4d4929638d485b136d44dbcd3d3f53553d3ca6918d35a4ce8d2d3135dd289a909d22cf58ed19a6c09d12fe66ed0faf1a8d026bddbce9e565ace7e1eb0cdd2c2c5cd5aa60bcb83e8b4c9d5535ec875d549c691c30ac5cddd7ac4faccecc431fe10c2d94399c152c74bc14110b2c0c09abebffb0bf5bf093529bef78abcbed692f9
  | 6, 4 => 0xffe6dcc9ffbb7cebfe814144fe13cb0cfd911905fad33c7cfa6f5757f974dc8bf8def3b5f87e283f
  | 7, 0 => 0x8be91fc3883e11d2883d24868747e981812576f37bd9fea5766ca3b67522eb45751e14b67493c4e0727426a7721fbe9c7025b56a6decaa006d7f33c86aa2178c6a34a15469e39a5d670c46a4634d93e65e63dae35935bcbc58f1d00356fd873c56c48a8d518fca97501b71054c2eb4744bc13e3c49d2c3bb46fc9e733f6af7753e7591563e70bac73de9876c3ce606333a9ef4f8380242eb3483af6e344b04db3416765832f551bc32e1ee1c31a80ded2dd52a4b2d67b4132b7939922adb6a2a28e493e2277fe5282476f5f6245bffc02313ceb72169762d21649f9e1c2b91e019c45e5415c58412134e83c40fb6f6d10f63a6900e02395c090c821002394038
  | 7, 1 => 0xff7f26a1fe8d4fd5fdedc52ffdd207b7fd804ef7fd61eb87fc9147a8fc8adb6bfc34942dfba20aa8f6a95330f6194ea3f5abd86bf18240daeac8395deaba5a9beab2f7e7e88e5102e3c07e07e3671ea8e2ff063edf287904de315142ddc13115d9921e6cd6e04b7ad57ca830d579ca03d50c53cbd4ec02b3cdeaa29bcccf1c41ca1aedeac75f5362c6c04e3ec5dd817cc56b0a9bc5564e21c0b515ecbffd4df6bf8fd7bebf67a6ecb840471ab7d2d0e2b1857134b0e3cd33aeecabddace314b5acde3e26abc163c1a9e7fb39a8d16653a576a76fa30556d4a25b8bc3a162d51b99e6bcf1997946b996e8f65a925c6e2e9257979f907948c58f8041d08e3b86a8
  | 8, 0 => 0xff8168a2ff13f26ae4fac21bcf7e460ec7c13f32bc640ccdbc5f363eb5f0be62a967b5099113e5437d6da2187a230fa47407ca1a5bafac8c43cbfcf33d5622630d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 46
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0x16deb1322d40548cf58a85018a5c6504540628cf58a75018aac67a754055a718e9150119e1d2c45405b8cc4d1150179eb1502d40628cf58a35018a337504540282c445825018a33d6291405bab1dea85017a33d6275405c8cf589d5
  | 5, 1 => 0x18a54650594062505888b5016eac63645403d3a585825016e5c63a45405f8ca0b1150186ac67aa14062ab192115018a33d501140627ac4e8b5018e33d62a1405b8c8cb115018a31d2c456dd58cf540d600f1416222d405bab31e9b5
  | 5, 2 => 0x15633c3a45405c8cf54165016eac63c45405e8cc4e91500c4e9116096dc67ac540d6016e63d626d4066c5658a8500f5e1d2c2d405b3a5888b5018a546628d4055a9194115015631d22094062b31989d5016d8a2222d404662a08815
  | 5, 3 => 0x1523315045405b98f58985018a3314e45405b64a088b5016eacd7a7540629719ea8500f189d222d4062ab18e915016deb13a29405b8cf561b5018a3314645405b8cc4d915018a3314845405d8cf58a85017a33d505940628cf5ba85
  | 5, 4 => 0x156a467aa1405b8c748845016e33d5865405b8cc4c91501823313a45405f62a088b50182ac6504540627aa0b0b50186ac6504540628ca08845018a54662754062ab19ea45018989d222d40628cf4e965017eac65045405b98c4e915
  | 5, 5 => 0x63ab19ea85017aac67aa140463a588825016e33d766d404662a08805016e7cb7aa1406062a088b5018acc65059405bab35ea85
  | 6, 0 => 0xb75633b5045add58cad4116b7158a8222dadc67ac4e996b719e9d2c45adc686f4e966c519eb362a1806295198a85b7198a8221d805bab18e91501898a8222d405bab19e9e5b719eb1506d805f8cc54115cd8a3315045b2e28cc54116
  | 6, 1 => 0xb75633d4845adc670b14116b7563437a91805b8cf589b5b7198ab3e45adc662ace916b7223315045adc682f58a86b715eac502dadb1507c88b6b6c541d222dadbd62a0c0b6b719eb662a1adc65084b116b74233d4259adbd62b0e8b6
  | 6, 2 => 0xb6c55a8222d805b8ca08845016d89d222d6dc67ac54086b72a33d5059add58cf54126b6f5416222dadc37aa0b0b6b719eab5059b1508cf58a86b719eba627580608cc54115b70deb1422db1467ac56286c98a33d62a1adca8cc4e916
  | 6, 3 => 0xb74a33d70a1adca8cf58a36b73e33d5059add68cf58a86b7563435045adc67ac541c6c519eb15099805b98f589d5b76a33d6275adc66274b916b7663315061adcd8cf58a86b719eb1305db14670c54116b73233d6275adca8cc55a86
  | 6, 4 => 0xb7423282c45b1558cf58a86b719e9d3059add18cc54116b719eb13a31add08cc50916b719eb56285add58ca08906017a33d62a16dcb8cf54216b7663282c45add98d0d4166b71a1b13a45805c8cf58a85b71a1bd6261add58cf540c6
  | 6, 5 => 0xb7194162239b1558cf54116b72a34362a1adc676c54116b719eb85875adc67aa0e846b70d8a8222dadd08cf58ab6b7563427aa1adda8ce98a86c519eb160a1adc670c4e916b75633d7675adc78cf58a86b719eb15065adc57ac4e8b6
  | 6, 6 => 0x18aac67aa16dc67ac54126b719eb14645b14662a10916b6f54212c2dadc67ac54056b6e18a8222dadc662a10116c519eb13a45b14662a0b116b719eb14845adc67ac54096016e33d626571467ac541f6c519eb15075adbd62a060b6
  | 6, 7 => 0xcb8a33d62a1adc668c54116b7563284245add58cf4e9b6b71a1b462a1b14a8cf58a86b75633d3a45add58d0de9d6b719ea82c0db13d62a088b6c519eb156a1adcf8cc54116018a33d62756dbd70b140b6016e33d3a116dd58cf4e976
  | 6, 8 => 0x16e5c650456dd58cf55a86c5199b15045adc65074b116b74233d3a59adc67cf589d6b7563407aa1adc67aa0c166b6f589d2e2d80627ac540b5cd8a33d62a1add98cf4e966b719ab15045adc66274b116018a3282c456dc66274c116
  | 6, 9 => 0xc5198ac5045adc67ac54146c98a3315045adb1508488b6b719ea82211adc686f54046b7563284845adca8cf589d6b719ebb6275adbd627488b6b70deb13a2dadc67ac559f6b719eb15675adb1505888b6b71a1bd4259805b8cc51115
  | 6, 10 => 0xb719eb15019adc67ac54156b719eb152a1b1467ae18a86b719eb962a1adc666c4e916b719eba5059805bab192115b6f58ab502d8062b3198a85b72a3282c45add28cc54116b6f5c313a2dadc656a0b116c5423315045805b8c74b115
  | 6, 11 => 0xb74233d6261add58cf541b6b719eb46275adc662b0e916b71989d223dadcb8cf541d6c5198a84c45add58cf5aa86b7563427a91add98cc4e916b73a3315045add98d0d89d6b75633d3a61add58cb14116b756328223d805b505888b5
  | 6, 12 => 0xc5563315045add98cc55a86b71989d2231add58ca088e6b74633d62a1adc67ac4e9b6b71a23d62a1add58cf54106b7198aa5045adca8cc51916b76a33d5059adb362a088b6b7423313a45adc67ad589d6b7198a83045add78cf58a86
  | 6, 13 => 0xc5198b05045adbd6ac540b6b719eb1504dadc67aa0b0c6b6f589d2c2dadbd6274c0b6b76233d5ca1adbd68c540b6b6c5628222dadb1504478b6016eac67a6d6dc680f58a86b719eb1421dadd58d05ea86016e5c67a756dc686a0b116
  | 6, 14 => 0xc519eb15085805b7ac510b5b74a33d6275adc674c54116b719eb15081b14662a0f916c5198a83a45adc686e98a86c519eb15059adbd5074b0b6b719ea84211add58cfdea86016e33250456dd08cc55916b7263315045adc67aa0b076
  | 6, 15 => 0xb719eb13a71add58ca0f916b7563283a45add58cf54186b7663313a6180628cc4e915b75633d5875adcd8cf589d6016e3314845405b7a74b0b5c519ea82c45add58cc4e916018aac650456dc67ac4e836b74a3457aa1adb1504470b6
  | 6, 16 => 0xb71a2bd5875add58d0dea16b72e33d5045adcb8d0dea86018a33d5059714a8cc54116b6fdeb1502d805b8cc51915c5198ab5045adc68ac4e916
  | 7, 0 => 0x2dd58cf522db8cf58ac5075c05b8cfdeb150d6e8468af58a87016e9467ac5435bb319eb1507dedd98cf58a83ae0005b8cf4e965016deb150845b00b75633d5091805b7ac541616c02dc662a088e60002dc67ac51280016e5c67aa1405b8cf541d2cd6e3437ac56a87
  | 7, 1 => 0x16e331507c8b00b7198a83a45805ba119eb13ac02dc67ac54186016e33d62b0eb00b71a2b15045805bb319eb13ad6e33d62a10917016e7467ac54300018a3315045405bab19eac50c0005b7aa0b0b5b719eb150588bdb8d0deb15059c05bab198a822c02dc67ac54036
  | 7, 2 => 0xb71a1bd62b14380b75633d62758000b6c541116b6e3457ac541d7016e33d74c5435b8cf59b15045c05b95198a822c02dc662ad4116b75633d62a0eb80016e3313a45405b7ac562816c02dc67aa0b116016e3437aa0b300016eac65045405b8d0deb142c02dc68af56286
  | 7, 3 => 0x16e2bd62a05b00b719eb1501d8000b75633d3aa02dc67ac540c6016e34362a08b5ba119eb862a1c05b8d15eb13ac02dd58cf541f6016eac67aa0eb00b76a33d62a1add98cf5c3150f6e33d62a109670002dc67ac522dba119eb15045edd08d0deb150f6e33d62b14117
  | 7, 4 => 0xb719eb150748bdba119eb15059c000b719ea808b6ecc67ac542170002dbd62745adbb319eb15095edd98cf58a82ce031467ac54116b75633d62a08bdbab1a1bd62a1c05b8cf5c2c50c02dbd62a0f8b6016deb150745b00b719ea84259805b8ce18a822c02dd58cf5da86
  | 7, 5 => 0x16e8467aa0b35b9519eb15045edd08cf58ae50e02dc662a10916b719eb156a08b80b74233d6285805bb319ea82cc02dc67ac4e916016e3437ac4eb00b7198a82c45805bab19ea822c02dd58d0dea86016e33d6274bb00018a33d62a16dc67ac562842f6e33d62a0f917
  | 7, 6 => 0xb719eb15074b3dba119eb158a1edd98cf58af50e02dbd70c540b6b76a8467ac543dbb319eb158a1edd58cf58a842e0005b8ca0b115b7628467ac54380b72a33d62a1805b8cf5db150c02dbd62a088b6016e1bd62a05b00b719eb156a1805b8cf5c313ad6e8467ae98a87
  | 7, 7 => 0x16e84662a08b00b719eb562a1adc67ae18a822e02dc67ac4e966b71a1bd70c54380b719eb13a61805b8cf5a3150c02dd58cf54216016e33158a08b00b7198a8223dadd08cf58a80ee02dd98cc54116016ecc686c54300b73e33d62a1805b8ccd8a822d6e3457ac54217
  | 8, 0 => 0xb71a1bd62a1805b7ac540b5016e33d6275405bab19ea85b719eb1507dadc67ac541d6b71a2bd62a1add58cf58a86016e33150456dd08cf58a86b719eb158a1add98cf58a86016e33d50596dc67ac54216b719eb15059adc67ae18a86
  | 8, 1 => 0x2dc67ac54116
  | 9, 0 => 0x5b8cf58a85
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000c000c00a000a000a000a0050307000503070050005000500050000f0f00000f0f0000b0b00000b0b000070700000707000050f0000050f000050500000505000050000000500000030f0000030f000030300000303000000f0000000f00000000f0f0f0f00000000f050f0500000000f030f03
  | 1 => 0x80808080808080850507070505070750505050505050550505000505050050504040505040450500050505000550405040504050450005000500050040404040404040430303030303030310f010f010f010f10501050105010500f050f000f050f00f030f000f030f00f000f000f000f00f000c000f000c
  | 2 => 0xc0c0c000c0c0c00c0c08080c0c0808c080c080c080c08c000c000c000c00a0f0a0f0a0f0a0fa0e0a0e0a0e0a0ea0a0a0f0a0a0a0fa0a0a0a0a0a0a0aa0a0a0a0a0a000aa0a0a0a000a000aa0a0a000a0a0a00a0a08080a0a0808a0a000a0a0a000aa080a080a080a08a000a000a000a0080f080f080f080f
  | 3 => 0xf080f080f080f08f040f040f040f04f000f000f000f00f000f0000000000f000c000f000c00f000a000f000a00f0008000f000800e0e0e0e0e0e0e0ee0e0e0e0c0e0c0ee0e0e000e0e0e00e0a0e0a0e0a0e0ae000e000e000e00c0f0c0f0c0f0c0fc0e0c0e0c0e0c0ec0c0c0c0c0c0c0cc0c0c0c000c000c
  | 4 => 0xf0f0a000f0f0a00f0f08080f0f0808f0f05000f0f0500f0f04040f0f0404f0f03030f0f0303f0f000f0f0f000ff0f000c0f0f000cf0f000a0f0f000af0f00050f0f0005f0f00000f0f0000f0c0f0c0f0c0f0cf0c0a080f0c0a08f0a0f0a0f0a0f0af0a0f080f0a0f08f0a0e0a0f0a0e0af0a0c080f0a0c08
  | 5 => 0xf0f0f0f000a000af0f0f0f00050005f0f0f0f0000030ff0f0f0f0000000ff0f0f0f00000000f0f0f0a0f0f0f0af0f0f000f0f0f00f0f0e0e0f0f0e0ef0f0e0a0f0f0e0af0f0e000f0f0e00f0f0c0c0f0f0c0cf0f0c0c000f000cf0f0c0c00000000f0f0c000f0f0c00f0f0a0f0f0f0a0ff0f0a0a0f0f0a0a
  | 6 => 0xf0f0f0f0f0f000ff0f0f0f0c0f0c0ff0f0f0f0a0f0a0ff0f0f0f000f030ff0f0f0f000f000ff0f0f0f000f000cf0f0f0f000c000c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x402000206201a0290200105044040c0849611028e287aa2d2204b6d044c40c681bdff40881960a8429f7a6a300d16170129ee4000110008009f300230011611fdbfffcb9f7bfafaf2ffff7f3dcdd7f795bfff4b8f3bfaaaf2bf7f6f354dd6f7e9bdffc0985960f842dffa7a388d1717edbfffc29e797afad2fffb7f3ccd57d76929eec01051005800dfb012388117116800008010400050004080100880010085bfff428e397aaad2bf7b6f344d56d781bdff40881960a8429f7a6a300d161785bfff428e397aaad2bf7b6f344d56d7ff5f5fbd7beeaf552ff19db9fbf7bb6c7b494ebd71c685552dd19490fbb3bb28fb5d5fbd79cea5552fd19cb8fbb7bb2c
  | 1 => 0x1402000b07229a02b02005050540c0e0ebfdfff4f8dd65fd4fdffafafabf3f1f6b69eef470d5055d0ddfb092fab33f196a4000b470c405550d408090cab229086a4000b470c405550d408090cab229080369ee746095050d0d9f3082f2333e196a4000b470c405550d408090cab229086a4000b470c405550d408090cab22908680000b410c404510840801088a2010883fdff40e81961ac479f7aea721d3e1787ffff42ee397baed7bf7bef765d7ed70369ee406011010c059f308272113e11edbfffc29e797afad2fffb7f3ccd57d785bfff428e397aaad2bf7b6f344d56d785bfff428e397aaad2bf7b6f344d56d70402000206201a0290200105044040c0
  | 2 => 0x780000bd11c684512840841089a281281402003f07a69e03b82005058562c0e87c0200bf17e69e53b86085158de2c1e8780000bd11c684512840841089a2812895bfff4b8f3bfaaaf2bf7f6f354dd6f79496110b8f2afaa2f2204f6d054cc0e695bfff4b8f3bfaaaf2bf7f6f354dd6f79496110b8f2afaa2f2204f6d054cc0e6849611028e287aa2d2204b6d044c40c6849611028e287aa2d2204b6d044c40c6100000090102800020000400010080201402000b07229a02b02005050540c0e0849611028e287aa2d2204b6d044c40c61402000b07229a02b02005050540c0e01000000901028000200004000100802095bfff4b8f3bfaaaf2bf7f6f354dd6f7
  | 3 => 0x7e4200bf77e69f57bd608595cff2e9e87a4000bd71c685552d408490cbb2a9287a4000bd71c685552d408490cbb2a928000000000000000000000000000000007a4000bd71c685552d408490cbb2a9281240003d618685052d000480c332a8281240003d618685052d000480c332a828fc9611bf9feefef3fa60cf7d8deec1eefc9611bf9feefef3fa60cf7d8deec1ee780000bd11c684512840841089a28128fc9611bf9feefef3fa60cf7d8deec1ee780000bd11c684512840841089a28128fdbfffff9ffffefbfaffff7fbdefd7fffc9611bf9feefef3fa60cf7d8deec1ee7c0200bf17e69e53b86085158de2c1e80402000206201a0290200105044040c0
  | 4 => 0x1240003d618685052d000480c332a8281642003f67a69f07bd200585c772e8e86a4000b470c405550d408090cab229086a4000b470c405550d408090cab2290883fdff74e89d65ad4f9f7aeaf23f3e1f87ffff76eebd7fafdfbf7beff67f7edf0642003666a41f079d200185c67268c886d61136eeac7fa7df204bedc67e68ce0369ee746095050d0d9f3082f2333e1902400034608405050d000080c23228087e4200bf77e69f57bd608595cff2e9e81642003f67a69f07bd200585c772e8e8fed611bfffeefff7ff60cffdcffee9ee7e4200bf77e69f57bd608595cff2e9e8fed611bfffeefff7ff60cffdcffee9ee7e4200bf77e69f57bd608595cff2e9e8
  | 5 => 0x84b6b1428e397aaad22e6b6f044c44d701a9ee42841150aad09f72463409569385bfff428e397aaad2bf7b6f344d56d785bfff428e397aaad2bf7b6f344d56d700a0a042841150aad00e624604084493fed611bfffeefff7ff60cffdcffee9ee7a4000bd71c685552d408490cbb2a928fed611bfffeefff7ff60cffdcffee9eefed611bfffeefff7ff60cffdcffee9ee7a4000bd71c685552d408490cbb2a9287e4200bf77e69f57bd608595cff2e9e80402000206201a0290200105044040c0000000020400100290000004040040807a4000bd71c685552d408490cbb2a92897ffff7fefbfffafffbf7feff77ffeff96d6113fefaeffa7ff204fedc77ee8ee
  | 6 => 0x87ffff76eebd7fafdfbf7beff67f7edffdbfffff9ffffefbfaffff7fbdefd7ff95bfff4b8f3bfaaaf2bf7f6f354dd6f785bfff428e397aaad2bf7b6f344d56d785bfff428e397aaad2bf7b6f344d56d704a2a04286315aaad02e6347044844d304a2a04286315aaad02e6347044844d3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb8201c074250e8131808500924e006c01b201800042080251210400b000400c2e000063ffa5b6bdacc8d10203ff91615a0000417425969920809100026e016104404c22fba567248e4a692201dd9c70540048228b8020248c4a482201919c0054400422fba567248e48610201dd907050400402f1a547008648210000cd107010400402f1a547008648210000cd10701040040281804100864820000081101014000022fba526248c48410201dd9060540000228b8020248c48400201919000500000007025060000000100004c006008808093fe9b9aa7d111009183bf51a6c8008013fe9992a58010009103bf11a2c00080138a9a9026c011009101b15182c
  | 1 => 0x18e69980000080011120c71d8000c0e8e401467ffa5f7fdaeccf30207ffb3715a401447f5a5d7d9a6ccb30006ef33711a4014478580d1d9a6ccb20006a333111a4014457425d7d92284b300066e23710a001045742596d920849300066e23610a401446f5a547c1a6cca30006cf32701040140681804140864c2200048132101a400444742547812284a100064e2070043192238bdab07ecc69528e21b1d3817bb211c3f5e79edbf5e99700b2ef536d3a001043f5a596d9a4c8930002ef13611bf205c3f5e7df9bf7e9b500b2ef517d3fb201e3ffe7bebffde9d502b3ffd16d7bb201c174679e9b71a19500b26e416d2bb201c174679e9b71a19500b26e416d2
  | 2 => 0xbce6ddc040049813396ac71de022c1e8b8e69dc0400088131968c71de022c0e81ce6d9c0000490013162c71dc002c1e804c6c1c00004100021628714c002c128fbfebf97e7fbebf79b3ddfffb7ecdefefbfebf87e7f2ea779b3cdfffb5ecceee5bfebb87a7f2e2659334dfff95ccceee5bfebb80a5a282659334cfff910cc8ee5bfebb8005a280259334cfff800cc8ea5bf6ba80042280259234c6ef800cc0c25bfebb80a5a282659334cfff910cc8ee1bfeb98005a080251330cfdf8004c8ea1bfa398005a0802513104ddf800408ea58febb80a18282419124cffd9108c8ec40dea380a182024081248ff49108c82cbbe69d974679e9b71b39d71fa6e4d6fa
  | 3 => 0x5cfffbe8b9869649f5e6effdd91be9ede4dfe7effbd67e5aedeebff4fdfbef2d44dfe3e8b9861648e5e6aff4d91be92d44d7e2c010061400e4e6a6e4c00ae10104dfe1c0018414002162afd4c002e92840dfa3c0a18206408164aff4d10ae82c00dfa1c0018004000160afd4c002e828fffeffc7e7f6fa77bb7edffff5eecfeefff6ffc74676f837bb7ed7ffe4eec7eafffeffc0e5a69a77bb7ecffff12ec9ee5ffefbc0a5a69265b376cfffd10ec9ee44dee3c0a1861240a1668ff4d10ac92cbfe6ddd7467df9b73b7bd71fe6e6d7fabfe6ddc74674f8373b7ad71fe4e6c7eabce6ddc74254f813396ad71de4e2c7e8bce6dcc74254f813386ad60de4e2c7c0
  | 4 => 0xfbffbfd0e5ab8ff79b7deffff32ef8febbffbdd045a98db71b79efdfe226f8fabffb7df85dad9dbf7fdb6ddfea3739fbbffb7dd747fdfdb73b5b7ddfe6e63ffafbfb3ff8fdab8fffdfdd6dfffb3f38ffbbfb3dd747f9edb71b597ddfe6e63efabbfb3dd747f9edb71b597ddfe6e63efabbfb3dd045a98db71b596ddfe22638fabbfb3dd747f9edb71b597ddfe6e63efabbfb3dd045a98db71b596ddfe22638fafcffffeffbd6fe5bfdeefffdfdfbefedf8ffbfc0e1828e53996ceffdf12ae8ec5ffffbe8bda6966df7f6efffd91fe9ef5ffffbe8bda6966df7f6efffd91fe9ef5ffffbc0a5a69665b376efffd10ee9ee1ffff9c005a494253372efdfc006e9ea
  | 5 => 0x7ff7fec01666d5a7fefff6efc40ee5d3f7f7f6d7565f7d92eeeff6e7e6eaf79377f7f6efbe5677caeeeff6e7dddbe79777f7f6c716567582eeeff6e7c4cae79377f7f6c016465582eeeff6e7c40ae593fffffff8fdaf9fffffffeffffb3ff9fffffffff8fdaf9fffffffeffffb3ff9ffffffffd7e7fffff7bb7ffffff7eefffeffffffd0e5af9ff7bb7feffff32ef9feffffffd0e5af9ff7bb7feffff32ef9febffffdd747fdfdb73b7bffdfe6e6fffabff7fcd7467dfdb73a7bf6cfe6e6f7d237f7f4c0064455822a6bf6c7c402e592bffffdd045ad9db73b7befdfe226f9fafbffbfd7e7fbeff79b7dfffff7eefefefbffbfd0e5ab8ff79b7deffff32ef8fe
  | 6 => 0xffffffd757fffdb7ffffffffe6eefffbfff7ffd7567ffdb7fffff7ffe6eef7fbffffffd7f7fffff7fffffffff7eefffffff7fefffe7ffffffefff6effffff7d7fff7fed7567ffdb7fefff6efe6eef7d3fff7fed7567ffdb7fefff6efe6eef7d3fff7fec75656fd93feeff6efe4eae7d3
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2082800000104100000008202000000210600000010828000000841000000042040000002101000000108000000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x488200000024400000001020c0000008105000000408200000020404000000c20c0000006105000000308200000018408000000c2020000006100000000288300000014414000000a2080000004106
  | 2 => 0x2488200000120418000009020a0000048104000000708300000038414000001a20c000000d1050000005083000000284140000014208000000a102000000508080000028400000001220c0000009105
  | 3 => 0xc011030000600881400030044080001448205000044690280002120814000100a40a0000090106000004688300000234414000011820c000008c104000002688300000134414000009220c0000049105
  | 4 => 0x140110200009234814000481040a0002406200000120110280006240818000311a40a000180e2060000c0710280006034814000301440c000180a2050000c051020000602481400030124080001808205
  | 5 => 0x14481030000a234814000511840c000288c20500014241030000a120814000501a40a000280920500014049020000a020818000501040a000280520500014021028000a010810000500440c0002802205
  | 6 => 0x200510280010028810000712040c00038492050001c241028000e028818000701440a00038092050001c041028000e014814000700840a00038022060001c011028000d020818000681040a0003402205
  | 7 => 0x280510300012234814000909a40a000480d205000240490280012024810000901240000048042040002246902800111208140008890408000440a205000204690280010134814000809240a0004049204
  | 8 => 0x2c2690300016124818000b09040c00058092060002c0410300016014818000b00840c000548d2060002a4610300015130818000a89040c000540e2060002a0510300014234818000a09a40c0005049206
  | 9 => 0xa00110280050008810002692040c001348c2060009a241028004d030818002681440c001340a2050009a049028004d020814002680840a00134022060009a0110280049120814002481440a0012402205
  | 10 => 0x1200110280055230818002a81440c0015408206000a84690300054038818002a01a40c001500a206000a80490300054020818002a00440c001440a205000a04690280050028814002801240a0014009204
  | 11 => 0x12a0610300095014818004a80440c002504d206001280910300094038818004a01a40c002500520600128011030009101081400488084080024402204001202690280090034814004800a40a0024002206
  | 12 => 0x1aa24103000d5028818006a81040c0035406206001aa02903000d5008818006a01440c0035002206001a224102800d102881400688144080034408205001a203102800d1010814006801440a002540e206
  | 13 => 0xc82c2698306416124c18306a81460c182544d3060c09a0518306049134c18302481c60c16140093040b09a051828584d008c142c0809a60a143440a3050a09a0518285049038c14282481460a004540a206
  | 14 => 0x4c0240318326012008c192a0809a60a950104d3054a80807182964d4024c18b26a00460c592300a3062c9180118316414028c18b04a80460c580380a3062c01c0118315410028c14326a01460c192500e306
  | 15 => 0x8c814011834540a010c16282680460b14124023056c8a80118336406028c19b20300460cd80244d3066a8a001182b5406028c15aa0300460a99030063064c8180118326012234c19300909a60c980480e306
  | 16 => 0x2b20501860d5813402306ac0920118356012234c1ab00482460d191500a3068c828051834640a134c1a320501c60d1902806306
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 103 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 103 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 103 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 103 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 103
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
  | 4 => 2
  | 5 => 282
  | 6 => 1401
  | 7 => 505
  | 8 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xccfdb29621eb194f
  | 5, 0 => 0x3cc7ee803c1e773e3b2e6b1c362dea5535ae4cb33447b4a53356979232f551bc320953c331a80ded3139863930f933f730d817cc302618602f4672a22e476c392df145d72b20e9df28e493e2287a4c7f26b5aaac25c0e303245bef5f23ac30ef23537b7320bd45a32093381e1fd607a41e9ca6111d76d3481d62969e1c2b91e01afcf35a19bc2fb8194434e8192b552818bb6847189c769e187107f61864230f1755a4b116f2a39416572bb3130bd93312962fc2124541c611ff64a71181249f0f63a6900f0260ba0e02395c0ca800c70ba23e0c0b335f430abf65f40a598b970a11742b099b034a0948549408edb31d08928fd5029c84bb01f1e1230183f177
  | 5, 1 => 0x787aa7c1783a557f77635802761f26c37532675f74b93460732110b172726b73715fb287714145b77068b2d37025b56a6faa330c6deef63c6b9f75bf6b84bc966b3e2fe969a2abab670c46a4660c1f4665d8b56c651e53c864049ee361f9ab0060a2aab6603a91ac603588f45ffc89cf5f891ae45f27a66e5e4f53445cfaedf45bed538959c4d57b5953990a593e2a1458e5a3da5773543c55c1b3dc54c18c7e528ff3df525a052a5200877c518fca975069c5724e04ad004a34099149f08e8749d2c3bb496f6ad8472f56c145c85e2f4525557a415627ee40758c44405c41ee3f9b0d0c3f5e4c813ee485c53df6c88c3df3b3703d371eec3d327e8e3ce2bb3e
  | 5, 2 => 0xb4abb2fdb4174f04b356a275b2a52b5db23ced90b233bb03b0e3cd33af24b7fcaec69343aca9d5a1ac3aced2aaf6186ba9e7fb39a9779876a72847cfa6c2d837a576a76fa558b22ba4bfb951a4768011a34e0da4a1e78c2d9f9107bd9eb475c49e81b3959dfb11009cc5ec3b9c8b21889be102e79bb5ecad9b55b9719acb4db2999b26b2968af21595779a3c9545ce8894a7b44b9013bde58d1cd4728cf9eeaa8c6b10208c52d5b18bc2cd4b883d248686dc2e9485a62af084ced6ff84ae0944839cd241825b9885819e16a580ee79cc80d27d2180a86f9c7fb84a597fa29d8e7e85eb4e7d7414957d6c3e9e7d468a0c7c6129577ad8826e7a6789987918da48
  | 5, 3 => 0xecd41134ecc86dc9ec00dad9ebb43034e8cd39d7e83623eae7e1f941e63ff79de55c07f1e52d3902e4ecbb44e42c3e32e259c3abe1f31a5ae0545ff3e04c95f5e0470a70df0c727ddedb9f27de2276ebdde35281ddde7bf2ddc13115dc1259ebdc07c944d9ed1692d9c01a3cd7d33865d5268256d12fe66ed0163189cf6d3deccf620df4cf124aecce7e1eb0ccc8fe78caddf3c9caa7938bca2d2e16c82f9b54c8228508c79815c6c51c7eeec4a7d1d2c42b8082c410a3d4c3e4b721c313130cc30bc6bcc207330cc1ac9195c083dfabbfddce8dbfc5d758bf440317bf2885c6bbf1ba81bb77d920b7ecff6db74c826bb69245bab54d390db524c170b50b8a3f
  | 5, 4 => 0xffcf15caff8952a5fe873ca7fe785a73fd911905fd7108affb6af0effb0afae5f9e239ebf9b920abf974dc8bf9076653f8407b23f50bbeddf3713710f31613c8f260edbcf23739f3f13e78a2f0e1618ef0a74e5befdd0b6eee6d2b2bee696957ed92c801ed4fb472
  | 6, 0 => 0xd6ebd470cead05c0cb4430d0caf6c7e0ca80ba20c9ce2090c87b5040c251ca80b731f980b0b4fe90abdb1d80a91ce750a8b09b90a7c10cf0a0ed7b90a073c3409d6099f09b148c20963e0b909596e0a0955c69809254cfc091e0dfe090c821008da4f7d08a031c807a6493b079876c7078e201306eae77706d1e9cf0674064f0671c0ff0658a6b005c6423d059db1ef0593b03b055960d80557a227053ff4f804d4520b04caae2804c934dc04618c3e038e1cb103889f9a038420d20365d65903421f0d0327629f032722fd030abf3202e49f8c02989ccf0294f83d020d29ad018b4db801719af301258e3300d3cb8b00cc993000cb771000acd78a002ce2f0
  | 6, 1 => 0x182d5b7c180994a31803003217b577d9179c1e6b1772ceee175753111722b95b1714131216f75cbe16da5d0816bcb693168f115515e9369315c3af9e1573a2c61565c29f1524e2791508aa2314f78c5e14dd986c14a2b631147ef476146641a11440a44b13efdd5113e49e7c13e1e8cd13d6c49913c3010713b9ee25139792b91370a182134e83c4125ffa72125d3a50124ef9f6123a5779122c8d911227ae88121d571611f8a0a411c80b4411b0ae7b114ebebd10d3625710a8cc560fb6f6d10f63a6900f4980990f475f220f46b6b60f0260ba0eed64990e9448c10e817fa00e8092540e5af45c0e572a460e310d2b0e02395c0dfd82790d9ff5990d8b574f
  | 6, 2 => 0x2126912320ed488a209f5dc820895f87207e637520397d00201e227520031cc21fd327d51fcf699a1fcb251c1fc69b7f1fc4dd9d1fc0070e1f892b981f7c90401f61d87a1f5925471f32e3c21f30f4751efd7a611ed941491ec56d8a1eb258871e2d61cf1de8f2771de7205b1d8efdde1d8a274f1d87617d1d828aee1d70b7a61d62969e1d5f1f0b1d3543331d2c64281cf39efd1c5772c21c3c568b1bfaf8f51bb6957f1ba1a5581b74ee211b71f2981b0edbf71b0cca6e1acaa00b1a97ee6d1a6b8eb01a1803f919de084b19851220197221b9194434e8193f66e618f4729e18d0f23418b6cebb189fdbfc189b056d18674ff318533c97184fd066182f5a9a
  | 6, 3 => 0x2edc2a502e7849cb2e5a43312e3ee6f02e26d17a2e2551c32db3f0242d52a3582d108a832cc19fda2c4877812c2bdd7e2bba153d2ba2c2622aa15e862a97012b2a4967b92a29b9a829edc5f629e8ef6729e43b7329d664f229b88ae92970384629329a2828fd76b828e493e228aa4f662840f8fb283685fa281d0f6f27b50cc0276613ed26b767c02681e01426249d3d2601d22825a6cf05251f9baa2518b74924ee49e124d83bcc24d36d4824b153ae248f763f247e8c3624209e6a23c5c68023826cce2375356a2367cd8023181aae2313ceb72306e36c22abc0242229f4022228958c222487af221bee12220431112182a4fe2175934c2161b161212a2181
  | 6, 4 => 0x3b7781ea3b71aca33b5055973b286ba03b117e983affaa473abd998f3a5cae2b3a384ab73a0c6b7339e3e82b3966549739495884389496bb386388c137fc093737c8df0237c874f53778d0ff3775852f3745476736e2134a36ca673136a99903368057fd359ed0993589534f3576ff323545f5b93543178c353afde2351221f134d5a15434b5503c3480c131346ee1de345c3c44344278d833c8943e33656e8432f551bc329adeda329a2e74324f6497324a5239322a617931afced2318372b63180265c31749bf43060454f302b690730146a7a2fd9cc532fd1e49d2f86dec12f85c3f92f7351482f2b822e2f018e2d2ef6aee62eee9dc62eed953e2eea3164
  | 6, 5 => 0x483f204847affa75478385df477a5cdf47772364472ece2146f883ba46edb7ab46e5184e46a6b790469a01d9466450c0465679f14640bbc446379b0e461e16cb45d3458c45d1d68045ab14ba4586417e453da505453894a54521e474447bfe15444d4f88442d42c943cbfcf343bb62fd43986bba43306c3142db62cd424f091341ee819d41778f6041454b46410fb96b40fcf04a40f14c9b40be805f3fdbfbbe3fcc3d4b3f95b07a3f6b74eb3f36f9fb3ef06dd13eaf16353ea163cb3e83b4e83e70bac73e55f1e13e163eb03dffed743db768393db6d7b23d8a7e9e3d8976753d736d403d5622633d3c72e33cef90243ce606333cafd4183c4ce0653c2bb8c8
  | 6, 6 => 0x54b253e85477bade5461b31854582400542e10695413acc353d3e3aa5362afbb5361ed295354783152d8538252d4f05d52c357c25293693c51bda605514b8e6351277a8f510d918c50fa04a850f52e1950e5c95750dc5d0e50b95ac1505e5bb85000fdb34ffaaead4f88e7804f674d0d4f6428aa4e21579c4df8a9804dd92e0b4da4025b4d5dc9fc4d50896b4cd4d1c34c7eecb54c2eb4744c20fcb54c20ef4a4c0a56644b99bbef4b8af25b4b3a9ba74b2ab4b24b1b4ca64b17e9814b1676174b139b904ab779ef4a9186e64a8c264149dda643499d1863496e22d5493e937a48e1dfff48ccc04748cc6f4048b9f72648b2be2848ade79948960f02484f567a
  | 6, 7 => 0x5e3673335e3585e75e30e82c5e119dbf5dae301b5d9b55405d64c1af5d2b39105d23b9485d158a8b5d06a59a5cfaedf45cd34ba35c97c29a5c71bcb25c5a95315c5428f45c39ce4c5c10f2625bfde1b65bd1cdf85bcde4b55bccf7695bc015fe5bbd37d15bafac8c5b6b58315b5a05995b4fc1995b3b780c5b2f70815b08402e5ade58fd5a3a40425a37885d5a2e28bc5a105a915a082f215984d72159092ccc58f1d00358d5ef7b5868ac1b58550ce0580ff8db57d9b7af57d3eb1257d22adb57b17628579fa2da576afdaa5749a74c570fab4e56fd873c5699bb655672378c566d60fd55e3112755e29c2c55af57c2557525f4551ad0d854fbc0e454ed644f
  | 6, 8 => 0x69cd826569aa8c76698d5e1969843edb695a7f9e68de693668d5cf9968c4754468b6b4d4689735c86872a021682e6a1267fe672b67c1cfa36735513066e366c766ae241166ab59c66687703a6635d6ce661f6d8b65ca63f96569e05f6521c88b64ec40df64d756da646c32f3644448326433e80964049ee363ecc7b4639dd3a963831814637d781363141d7a6303636d62af5bb56274c33a6233790d61dc6cb061d22e4b61cb598b61acb03861ac45b26186d271616127b160509b4a603ee37b6037471a601aef2b5f48742a5f3ab2cd5f2cc96a5f16e8875f0d46445efc45c85ef27cb15eee52ea5ed4fa5a5e87feff5e63dae35e61af6f5e569d5e5e493c54
  | 6, 9 => 0x77de6bd977c5aea877744bfb77635802774eaa587713062576d2ef8976c942d876b98cf3765adcbd761d4bd87618ceda7612dec7758ed19b751e14b6751af396750d6dfb74ea148a7493c4e074690ff07407ca1a73e9ccd273afe8eb73264f2b731fcf41731b10697317d14d7307a2bc72edaf2c72a0ca81728038f471ba33bc716adb307162fa98712441c8710ba72b71053fa570b4b3047075b74f70731252706242af702fb8a07025b56a6fd7207b6fc11a896f80445a6f2cf4196efe234c6edf89186eca8d4e6dcb86e56dbcc28b6d7b67fb6d14221e6c9dab936c6c57596c5fa1ff6c131de46bfdce5c6bb2b4ea6b26dd0e6adaada16a963e4969fda5cb
  | 6, 10 => 0x82ce4939827801fb8252acbc8225c3c8817c982881091f0480c3c22a80b969de805236f18031d17d8028296c801b7cc48012ba567fe1f02b7fe05c9a7f5bad667f1409aa7ee8c0f47ebb14a77e6600e87e561b497e2ee9bc7e152c997ddfcf827ddb44da7dd5d5b67dcee7ee7d86d4407d77ce1c7d6da2187d0d91217cdb5c1b7cbb39987c6d7aba7c66d5ea7c27d5d37c03ec477bff22617bf4df697ba6d3ae7b9be9987b85c2767af858007a9628b97a9619937a84557a7a83c4f37a80c62e7a59ca247a230fa479e036cc79dc0d6e7990861f798dabdd7959037179526ff07927fa5a79202cf978ff942178fc630278f38eb778268564781837b077f102bc
  | 6, 11 => 0x8e38a87b8de9fd428dcb32438da572488d84a4218d3d30338c9c8e428c4a65998bd019fd8b9abe3e8b62a3c58b42871b8b22dd288b0f0d078aad39468aa4b7b38a8e49b289f2ee6d8996c1818995157d8990b98389824a4c89659629895ee12088c625e088b8b0e888ade16b88a9b462889c4b4e88326e23874c40ca8747e9818715e09a86dc32b186a981138697179286950f70865e3d5f865966d086312f11862ad23c861a5b4085da949d85c4d67085c2946f85856c5b857c9b8a851c43bb8509103684d36ca984d0bda384cb85c484af8ebd84a1fbd9845e0f8c844410a58440437f843c374b8415758583f0f5a083a5595582e5501482dd1c4082d4b576
  | 6, 12 => 0x984ba60197fabb1c97ef37ec97d52d6f97cb9074974fd54097107e6996d30ce696ad774d967a59a69635e5eb961ea79d9607701d95fb970795f17ba995a9174295a7145e9545ce889539cb0894d4666594cf8fd694c8d87f94b96a75949eeb8494717efb944cfcf79445a72a943b479094393311940542cc93dfc3e1935251c3932cc93292d35d4292ab3ba5927481549257979f9254bd1891de58c891b17c7e91715b769142d0549141bdd1912db88d91234fbb9113e54390fb41f690fa54aa90f5394d90a5cd4a90840a8e906c78e5904291b49032311090216572901295a08fede01e8f9f29f28f58897b8f4fefde8efc54e58ebd52ca8e99398d8e3b86a8
  | 6, 13 => 0xa38c0ee8a38717d5a313949ea2c54868a26effaea245ae1aa1f3eb45a19812b7a18e14c9a178a9e5a162d51ba0f55ee3a09dd9d8a08b4f63a03db8e9a038fe88a026c562a0171103a0134f4ba007cc229f3444fe9eabc11a9e81b3959e7977139e6bbdf79e5be4df9e42a1ed9e3ededf9e3a08509ddbd9a19dd6d8d89dbefabf9db5935f9db2d4f59daac0cd9d8377219d66a6939d54ffad9ccc103a9cc8bcd79caf53bc9c73aa479c08f1e09b9696a99b80fb5d9b686ca59b54ce4b9b5112159b4eaf829b481b8d9b05f7279ade20459ac490019a6842819a6273a99a1ab4d89a15de499991f19299221d29991d032498b91b8298a1e9289874c76a98689c17
  | 6, 14 => 0xaed32463ae8465b0ae6ab6e3ae59fc0aae341e43aded01c8ad6bb3f9ad56dbdaad34ee19aceceeb3acd8acdbacc5fab2ac8e689cac7f787bac4f88f3ac3e3dc0ac048e53abf801fdabf6d5b3abf16d8cab8a8bc5ab750991ab6a3a31ab2d20ffab2c082aaaba63c4aa7d7eafaa411f52a9c8fadfa9c86a58a9bb8dcda99c1144a99b091ba988b4c7a967b509a9573c85a9450e6ca9045c26a8680696a84d81a0a8488ff0a80b6122a8068a93a7ee9fa6a7d30bd6a7833f49a75eb3bda75c10b3a7484e99a6cf0f01a6c5ebfca6887a7fa668c7f6a62f7472a618ebbba60b8ae6a5f7400fa5b6789ea570a438a527af49a50258b2a4ef51a3a415b59aa3e7da8b
  | 6, 15 => 0xbb9567c8bb9563e8bb7e93f7bb259a63bac71d3cba704d6eba59e426ba5837f8b9a07002b9255beab8bb1d8cb85437f9b840471ab83e0519b7eb7bbbb7d428e0b6d6d500b6c6d4c5b6b0616ab6aaf19db690e62fb6891b2ab6765515b6520438b61a55e5b5f0be62b56400a6b5502620b4bc8983b46ed374b463673ab3fe264bb3c18d1bb388b60ab358a598b334bc0cb2eb0cf7b2e322a0b2d65c45b2a23ef6b271c9d8b224e52db2116068b1fe262eb1e36926b1bca760b198634ab1857134b1591820b11ed7f8b0e3cd33b0c56063b08d90bbb0524cbdb0249487b010212eafe4be8eaf91fa99af5b3b27af404625af2801b0af2254e4aee0181aaed82d1b
  | 6, 16 => 0xc6d48c04c69cceeec65ed411c63dd1f1c5f72b73c5dd817cc5ae6543c5aa7e8dc5564e21c51213bdc4dc3322c4bd01d4c4bcc232c4b8ff24c4b42895c4aed68ec47a3ec1c45c9427c42cf53ac425224bc3d97357c3a23c96c3768eaac356cfcfc335e68fc32c207cc3297401c3213df4c319ef88c186e731c17c7bfec0e262c6c03d848ac01171fdbffd4df6bff9fabcbfa3fbc5bf737fcfbf67a6ecbf0e0bb8bf0114adbefe0d53be677f8ebe2d286cbdfaae7bbde482a3bdcc1a04bd230321bd12038bbd0b974ebd0b936abd06c0bfbcd50dd3bcd3013cbcc552a3bcc07c14bcb82261bc965eb8bc8f9b06bc7c70e9bc640ccdbc5f363ebc084dbebbe54403
  | 6, 17 => 0xd2a393dcd2833cccd2722242d23cf821d204ac0ad0c238f3d0836d86d07e6f56d032dc25d01aae4ed0163189cfef02f3cfc6ac60cf7e460ecf4dad23cf3f7905cf30958acef097ceced6d9b0ce450bb3ce3daad7cdd630f8cdc713a4cd400c41cd252019cc965a53cc7e0956cc37459dcc15e9dccc148e31cc11b004cbef2acccba7ce20cba439cccb6ba8d4cb686079cb5fcfbecb4c4573cb2f269bcb1ed8eacae68d00cade44d0cad89c63ca4a10ecc9d52bb8c9ace7e6c999f352c98d3df3c949e98ec90e22fcc89fea0bc85d4f38c8228508c805952ec7c13f32c77aa23bc7766985c75de64fc759d21ec72311b3c719d2d4c701ed41c6efeba3c6d5942d
  | 6, 18 => 0xdd036b40dcc645aadcad02b8dc4139a3dc3275d3dc2d8da2dc295b8adc236fb3dc10b15edbd2ad2fdb8c7f68db466454db1ca8eedb1ab155db07c0eeda93e94dda937dfada669169da52be1ada451a37da4043a8da147ecad9e3af64d9bb4c3ad8f85b78d8966b95d8365ad5d8262176d824b08ad81ca433d7f1c23ad7d33865d784ac17d7844c02d7735298d6fb24b2d6e04b7ad6ba81aed69b2eb5d6893f67d65eded3d6463ff5d6440d53d6416966d635f13fd606e91ed602128fd5ef881ad58e1e51d57ca830d579ca03d5778802d52b1ecad4fe26c5d4ec38ced4ec02b3d4e7623fd4a5227bd48432c7d45d1269d3cff6aed3628076d30ef984d3094c4f
  | 6, 19 => 0xeab155b5ea5bce57e99866e6e95556f5e91f23c7e9123070e8bfa89ae8200fe9e8075f5be806720fe711370ae655ccbbe5eda014e5a7ca1ce5396fcce52190e2e4fac21be4f2db4ae4adb9e3e4abb3dae4a748b1e461a0dae4593f2fe45355bde3fa9abde3b4cbcfe39a48a2e37354a1e3529604e32a59ece2cb21e3e1c14254e1b3c1aae1a27677e1692ddee168c70ae14c3756e1398c4ae11e5682e0eec47ce0ce72e8e09dd72ce05ac0dde00f6a0fdffc7185dfe30ab0dfe1b766dfdc9c1cdfcae827df7e91acdf795fb5df4fa328df353dd1df270f14df1fc684df182a23df09ba00df0656dbde9b0451de2b317cde1ab33bdd40f50add37448ddd0a8d56
  | 6, 20 => 0xf6a54969f6a3a19af6692338f6447e84f6048113f55e3373f54135cbf5155268f4a8dc1cf4a11621f4925bacf439394ef39f06c7f3770f2ff2f05813f2dcc044f2b8d6b8f2428ee6f22bede6f225bbb7f220e528f1f08148f1bdb5b0f1a5d797f19e6462f18240daf15b8343f1098be0f1064318f0c12163f09d9971f04dc9f1f042964ef03e26fcf027082bf00425dfeffc5dfaef5edb58ef498f59ef2fc12eee6432c6ee04d431ed61a48aed4fb472ed428de6ed386197ed369c59eceec67becd554d0ecc45cd5ec6b18efec3674fbec12c2e9ebc2586cebbde573ebb26d4ceb7e8e9ceb7afdfeeb305b7deb28bcf7eb256552ead30ed0eac8395deabb46bf
  | 6, 21 => 0xffea3b20ffe2ae78ff8168a2ff2e20f5ff13f26aff090c75fef176aafedcf543fed321adfe8d4fd5fe80a957fe7d8205fe7bd2c8fe77a239fe32bd06fdd207b7fdc187effd66c216fd61eb87fd36a623fcefcc91fcd1e059fcbe0ad5fcb01184fc9147a8fc7466c5fc50949dfc4496c0fc34942dfc0adc02fbe2aa0dfba20aa8fb665913fb618284fb2b1d68fb22832cfb051340faff53c3faeaaabffad732aefac9d792fab5ebd9f9ffc893f97d5ed7f9248aaef916119cf90c3018f8daae39f8d8f5acf826fd0cf818eb56f7ec4019f7caefdcf714d059f6d09d17f6b243e3f6a865e4
  | 7, 0 => 0x1c4a60561c311d641c2d5a561c2883c71bc5544f1bad76361af627c21a14885b1a0fb1cc1a053ebc17d2f66717575311163fe2eb15ba0beb15862d3b14fef9e0148863f31464c7e813a139f013567e69128d66fb125ffa721227ae8811fc396a11785a7410ed2df110e857620fc692210f0260ba0eb3e30d0e6d1e690e5af45c0e310d2b0deeed580cc750e90c3ceed10bd6e5ff0bbf8ee70bbb60490b865eda0a8b09b90a79df860a625f7c093102920911589f0874fc7307e169e40718309706b4a15706a72c5f0620e99a058c315d0489176f044cb8d60447e24703b10fe6030c6ee302ba013b029e0a340259b6e901dfea1000c68e6800667d7200591830
  | 7, 1 => 0x3aa69dd83a63065a3983e33f396d0f6e385ec8e537b9a1d8378eeb79370b87d33706b14436b7c3eb364a4db3362c809034c5507734996d1433dd8ea331b0089230d9886e309839683060454f2fd1e49d2fab22d72f9373cb2f4793972eb3dbda2dd9fd012d2ec19c2cc6a8922c984e7c2c72e1272c4877812c1b9e9a2b5e33742acf4e2b2aca779c2ab4762929dfe903299f5f70292b7fe5278a8cbb2784bbb7271756642654ccfc2652d62d264dff9e264bdd13264b9d4425f3c55f2571bac024bd8a782474b238246fdba9240f300f2407673223e5bb862329e705231b176621116d4c207b194c203987721fdf87c21f67255c1f65d2121e0163cd1dfc70dc
  | 7, 2 => 0x59092ccc58f63c6558550ce056d22bfd56c9611c56132c0155c1b3dc5599726154a8fd25540a89c653f5649553f08e0653de0391539d138e539120855366037951be722550fd74fb50b6e673505612b14e066d0d4e04ad004db527d74c71e21e4c33872a4c2c264e4c0bcfb04b9dde8f4b3751b44abbda994ab5f99c4ab1230d4a25c1144a002b7b495a244b494e4b3548534c1b451122b944c40fa444a5189044a0950f444d4f884442ab3143e5a6ea42ab7d4b42ab3da942a77a9b42a2a40c429401824268ba3842385980423806914117d9d840d654c540d17e3640bef3c13e9b48293dffed743d5622633d45a29b3c8ad7983c55fb053c342c303bc27ef0
  | 7, 3 => 0x79bb6d707990861f78cfe2db788f6c317797f180775d86a777597b3175b96b53757f62b2754cefe074bf188e74be4a5f748c7dac73f2fc8a734caeea6fe1fc7f6eaf9cda6dc3019c6daaec266d380ad06bac95bf6b3e2fe96b26dd0e6b1f38d56a0f8e0769c0e25169adfebf6993399b69703202696d0a136902bbca68b6b4d46895ca256890f39667920e0d672497d565a324a764a556906486d20264195bca63526a7563191220629c355a62227bba61f7de6b61acb0385fa23d215f90f1ee5f5742815f4ab62b5f4421ba5edd3ff35ebcee5f5dd032dd5d6d0d235d31e4305d0e41fb5d06a59a5cf4d2525cc46df85b25c0045af908cd5a1cbe715a1c0919
  | 7, 4 => 0x9c1bdd469bc0aa169b5112159b069df199132926990e5297985a0a2798551e1796a54a32961dd61195f17ba995d525139552906e949eeb8493b22b1593621e3d92e607d592cc13e3929fdabb92590b0991e1053f91df438791784a87903d756d8fe0d38a8e347da18dd355718dd2c9058da572488d65df398cfcd7c28cf801338bc0cecc8b8e71108a9449448a8f72b58850daf38816384d8749fe0e868989578616d16285c4d6708557603884d4feab8420fad983f3b09a83863a6282fcbece81729c497fad04137f60166a7ebb14a77eb9f2877eb2c7de7e247a307e17e76e7cf787ec7cdff2217bb003667b68356a7b02583c7aac864c7a28e3a87a007ffe
  | 7, 5 => 0xbda93293bda45c04bd59f062bc5f363ebb78fa15bb2aee5abad0695abacb92cbba1a343fb9cc79abb9a07a9fb960281ab8ac1506b7fd9d69b735e428b6520438b5495204b4a3fd61b45d1aefb2a3e9edb2373e51b1596aedb0895a51b038cdb0adbac653ad958a07ad6b8212ac759e7dac70c7eeac2d6267abdca25eabb325faab45afc2ab3e2563aaacdacfaa1a58f5a876d14da7d41196a744ebc3a66fc64aa62f7472a60b8ae6a6025012a5a38837a566c7cea4a5e337a477e773a4705b8ba3f04d9fa3954a7ca332f468a30732c0a17c7881a1738f4da15648f7a10c80aea0863de9a01711039f150c9a9e6661649db9a0939db359149dae82859d1f6fec
  | 7, 6 => 0xe09e1052e0633eb1e021f484df9b2bafde07883cddf6937addbd1ad3dd36efa1dceac13fdc502ae6dc3084fbdc186f85dbc30ec3db9ef9bedb1e1da6d9ec5d2dd9992e40d929f383d82603d4d7d38b32d7bb76b2d7735298d6572792d5fe7452d3d117a3d2dbdfc6d2502e8fd21de9c2d1f6c33cd1d8a209d1b845a8d0c36bd4d0b1d339d01a3397cfacbd5fceac30c8ce1d5439cdef792acdb1a519cd442ee1cba80f32ca6f9eefca0f6ac1c9193029c90664f8c890eb3ec84a408cc83e44ebc75c9e4cc6d05b76c62d9bbfc59e75ecc5700b44c4261685c3c051f7c3999031c1c86a5bc1a9de74c03d848abfbccff6bf660ad7bedfc812be913716be7377f9
  | 7, 7 => 0xff8168a2fef79a7bfe95579cfe6c860cfdf0d62dfc4496c0fb11fd5bfb02aea3fafda435fac9d792faa9b50ffa4b37e8f9248aaef87a1212f8151d1ef7ceb243f76bf9e9f61500dbf4ca8aaaf39a6816f3959187f31a83f6f12da906f128d277f1098be0f0dd32ccf0dc2aa3effdba4befa8af33ef92fa52eec460d1eeaf4520ee6432c6ed2719abecb908c5ead40492eab7ce76ea42dbb7ea1dd9a0ea01995be987dfbbe8c92918e7ec2142e772ba52e75c6b78e5ece2a2e59d0667e57e4783e444800be411d904e2730b78e2496314e233b50fe1f31a5ae194fb80e178226be17805f1
  | 8, 0 => 0xebb17d13df9b2bafdd329d31bb341e129d544d899545ce889374a8b289a9dbc078f12a1a771306256ecbae436cb2dc48638b81de4638bc03104786800f0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4cd8
  | 5, 0 => 0x5a80dc4c57db1406d012121a6fd70ba4a0f50f02902503d35568c502a60aef062b9c4a3f6e079f0f40491210f70f315ec4c023ac2c1e4001998fc0a18da6ee84b80170123bc48655
  | 5, 1 => 0x69bf5ba697d80cf26e7f941408174bb5a41536c08d4436a824881e283158b071124d8aae05ba9ccd44c3f560f52637da65104a742c724c949fa0569061e43d628502c691e93d8a09
  | 5, 2 => 0x2205812796b9b9a06e7082468db478993ce4323793c3d631a428fd0f9d608c50a1704a7a6fbbdee3812be82cf328355ae94809683c984c02206523e905a900293142803318141c9e
  | 5, 3 => 0x220993d021902416fc6cb8d861e7b92828c527ba02c162913c8a323c078145015421306e0a3b5f2691334dac526d00dfa050a01d6ac562a4d8ac182bf18a087b91064500b1d41706
  | 5, 4 => 0xe4431905a00e50b9c07cc56e801fcec7f8f808db68bf5acf60f2782a69
  | 6, 0 => 0x98052a9305a4c1677018084423408281c18051f44a030f810003f160101c7d0b0245404160896a26390602e63008c81290628942c7100028c60149b0c0204190958a250a898d604
  | 6, 1 => 0x5a604a084b808be1b010042c404980ca826070f804440a2d966160c094080a3e8996c0305121944e0a8ecd8a70385c3c254f860e27f4000186b30305c4c7c49af88ec8660082c7b
  | 6, 2 => 0x28078c00224814c672051f04a502913c0e010092c4c44039ec400a1282c9a0e05038003e1285c063c3d8392c0239828140301860880912808d8000481000c504160ca633f05d2659
  | 6, 3 => 0x1010fa500505c721f20ae89044318248e70001c8ca632318d8e260485d02000a3082c160289530b134954c254028001aaa3e8940e02000b088906780c8402278a8162a0e0080401
  | 6, 4 => 0x63910e43b010204c260a0200218391b02c024f80c6416000784ac662878c672599a41602341d0040a0d810c62a681a430012206c04043f0117a7d1200d38030106c1222248900225
  | 6, 5 => 0xb111883c0107c92c502800e21e579404c0e2590c88171330d8c40478003a69019993c15038580698052601c0a011dc4c08008915c98288392e82068048807050644c005b9c96c54
  | 6, 6 => 0x1501028281c878fa001f008445012a6c08c40f0b40e070f80010460a80846174b8001c050a09400720f9146455049843c014c039300a010a9481f5d804a6020a9400a0a07028e415
  | 6, 7 => 0x50293e860f0f808af6331502ae0182946b14b000045a0702814b334865440a34050e8021e9dd300306850288b6702888a92c0b526030285048022220cc00e0507cbc002713c3614
  | 6, 8 => 0x19814981511c7c22569e884001327c5804018001223048b02a0a49854c60016110e2221c87050030a95c88251f0b0d4460bb18061f001c8b217012900e150d87802c75c894ec69
  | 6, 9 => 0x1310e000238d400020101404320b9c928013180510031b8c80600040548e170a07800153900002a4318f82c020101d0208009bce20e590998687599c4d071001104ac36590c7c15
  | 6, 10 => 0x4b168286362a600208190983e95238242e9362979560a0a07836030f02c00180b8a40e161285c0422120007c0b1201002021c8340217020b8aa3e5419cc27105924cc013a0582ec3
  | 6, 11 => 0x128383e7f019382c24128283e980a8780e7e0b90c02930024c2ac028058e4c311898108c42260127d390502847000f95e5f2c8040415010b0ec250b02c3e025b0f47c72578958eb1
  | 6, 12 => 0x1280c000248838b23e0b92c46760b85d3403388e01c954980806c90a0ed869f0a809842a001c936c33200808052386c040a1509c441e070985816278780466010948e3e0aa5ca0bc
  | 6, 13 => 0x39058363b1f12c142f0aa61a0031f0f81a04131902e67490c83e1a24a60d2532807cb091389802e03041941423579c8e41400888009a0d8518a04010e82e0f0591c3e7e0c24cfa00
  | 6, 14 => 0x129783e430bacc4472058944a5a3b00c8e3e0b910d043210b02e7d01ad87c1b010042e980f07066c71e83810a21103814930ba600a72378989a0305a24a08a0b01c049200800d223
  | 6, 15 => 0x349c0a00a1d911841727a6d8c054c8948e020a1d006150482c0880238c4040259b1404054c0080e091308c12250a078020012a6006a5281f9a0264b0001016358000250390881225
  | 6, 16 => 0x1102c2c014895924033106d8a253494ca0724c090c004000040403050995e980480c063a46850a2470024c8a010a0bc2ab20108c0616068782c1e5b0080000128983e03080316c2a
  | 6, 17 => 0x406c8822210904a1e0a06d3072128300404018101298131c8ce4d0b1397e50028b04a266107c4a0112810080a0094008010024c00070080c083d012cc661b0003892090108c1469
  | 6, 18 => 0xa4cc64b0b8592005058b0641a378502c09000540e22111c80600190901c0d4c00d30500f25d4c1f671100a2535838021e4814ca050002f0d425071112a83498b12e772f1384a0a
  | 6, 19 => 0x618f4640e0f28406233e24cf6144983816141580122055902424240b9c84a9b210a08cc6349403c2521838fa5812804d2183824ca075128980ec6633144a14119102e2c3e1d04a25
  | 6, 20 => 0x18b0e4a2129a40008028080000618003c0701009266531828d06c01b3402a5370588e0a200a1261e49008a80b472cc086905058023b070f42801388f81c6c348087425090015a1f
  | 6, 21 => 0x20189c0a21128501c05428000000390207e4f002dc8e010417920b807139005b00845509549800147426810eeac1518c1c5d088b07c046200c042507098780a
  | 7, 0 => 0x190a81e0b100c0060f058600826008c04c280086c603202000021b0203c162c0304808020505c0400100a04c17010c04c32008b42e32058080a02140000028128100436140985a20
  | 7, 1 => 0x20c0540b0c0c8140f058984004000040032028c000041900016051902c081c1b05c1e01000005a17020d86401140b01e0b000b4043202838143205808240e008700830190985e01
  | 7, 2 => 0x8022d008c816040c0981e0b0588000041b0106c02020c8080b190140a040f8b01e0b058100804160705412020086030020a81e0b008c800040883c160b0c0003225130046001
  | 7, 3 => 0x100044c01020480604088d80a0f0c0105402010980812018a80412018000202130a84002070284a1f0e00c060300804602f09094540b020984a200202c0a26020003020020105002
  | 7, 4 => 0x204808180782c081c100a0082d0109424050c0006026090606c01018044c00000801c0a0c0081c0a13048022f190984000178984018010000801028a0061b02000142d0e0d84c04
  | 7, 5 => 0x782c0a0c0c0140000090c82218028606002010a00401000b454180e00840000002c36250f8d864180080830030000806020b81004321507004120e0483002190281600020381418
  | 7, 6 => 0x1907c302b088d80028008104c0410044502d01800642d0080030201b000001c140006c0b020943e2d130044a1f0c05c3832190d84c1c078040418000142e180c0a80200010c8021c
  | 7, 7 => 0x27190b40632000284c02010106c251b0a03802010b41e0b180000001130003601018986c021801460010004830170b8046428028980801168106c2c0c0bc0004
  | 8, 0 => 0x28100804028140a05028100a05028140a06
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_72 roots_72 6 s ws hint
  | 1 => checkCutEntry dom_238 roots_238 6 s ws hint
  | 2 => checkCutEntry dom_363 roots_363 6 s ws hint
  | 3 => checkCutEntry dom_458 roots_458 5 s ws hint
  | 4 => checkCutEntry dom_466 roots_466 7 s ws hint
  | 5 => checkCutEntry dom_474 roots_474 8 s ws hint
  | 6 => checkCutEntry dom_475 roots_475 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_479 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_238 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_363 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_458 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_466 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_474 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_475 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_479 goalM u ys) : RunD dom_479 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_479 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 72 ≤ i → i < 89 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 89 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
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
private theorem z6_264 : ∀ i, 264 ≤ i → i < 266 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 266 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120))) (range_split (range_split z6_144 (range_split z6_168 z6_192)) (range_split z6_216 (range_split z6_240 z6_264))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 17 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 17 0 = true)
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
def RootG (s : Nat) := ((roots_479.map (· &&& dom_479)).sublists.all
  (rootCheck dom_479 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_479 roots_479 goal_479 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_479

theorem low_479 : Lower dom_479 roots_479 goal_479 10 := S_479.noCircuit

def dom_480 : Nat := 0xffffffffffffffff
def goal_480 : Nat := 0xffffff54aaff3354
def roots_480 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_480 : Lower dom_480 roots_480 goal_480 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_479

def target (x : Fin 6 → Bool) : Bool := (18446743337844028244 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [8]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_480.testBit r.val = true →
    roots_480.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_480.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_480, Avail mask256 roots_480 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_480 hfan 0 roots_480 roots_480 rfl hsup0
  set out := (execN C.gates roots_480).getD C.output 0
  have hout : out &&& dom_480 = goal_480 &&& dom_480 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_480.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_480 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_480 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_480).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_480)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_480).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_480 &&& mask256 = dom_480 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_480 = goal_480 &&& dom_480 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_480, hd63, hout]
  have hncT : ¬ IsConst dom_480 goal_480 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_480 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_480 roots_480 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_480, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_480 roots_480 0 roots_480 from rfl) hwsD
  have hL := low_480 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126785__k11_aux

theorem PEqualNP.Outside.V_meta_126785__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743337844028244 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743337844028244 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126785__k11_aux.upper, PEqualNP.Outside.V_meta_126785__k11_aux.lower⟩
