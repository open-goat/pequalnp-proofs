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
namespace PEqualNP.Outside.V_meta_127137__k11_aux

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

def dom_97 : Nat := 0x80800000808
def goal_97 : Nat := 0x800000800
def roots_97 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_97
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (43, 11), (43, 35)]
def r1sG : List Nat := [0x3, 0x3, 0x2b, 0x2b]
def r2sG : List Nat := [0xb, 0x23, 0xb, 0x23]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2b2b2b0b0b0b, 0x2b2b2b232323]
def goalM : Nat := goal_97 &&& dom_97
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf6881bf3a4a512e384ac8cbe
  | 3, 0 => 0xf6881bf3a4a512e39ac1fb86
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe220b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000000800000008000080000000800000000808
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_97 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_97 == dom_97) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_97 goalM u ys) : RunD dom_97 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_97 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_97.map (· &&& dom_97)).sublists.all
  (rootCheck dom_97 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_97 roots_97 goal_97 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_97

theorem low_97 : Lower dom_97 roots_97 goal_97 4 := S_97.noCircuit

def dom_98 : Nat := 0x808080808080808
def goal_98 : Nat := 0x808000800
def roots_98 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_98 : Lower dom_98 roots_98 goal_98 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808000008080000, 35, 51)] (by decide +kernel) (by decide +kernel) low_97

def dom_153 : Nat := 0xa000a000a000a
def goal_153 : Nat := 0xa00020002
def roots_153 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_153
def pairsG : List (Nat × Nat) := [(3, 35), (49, 17), (3, 1), (19, 17), (49, 33), (51, 35), (3, 33), (49, 35), (19, 35), (3, 17), (19, 1), (51, 33), (49, 1), (51, 17), (19, 33), (51, 1)]
def r1sG : List Nat := [0x3, 0x31, 0x3, 0x13, 0x31, 0x33, 0x3, 0x31, 0x13, 0x3, 0x13, 0x33, 0x31, 0x33, 0x13, 0x33]
def r2sG : List Nat := [0x23, 0x11, 0x1, 0x11, 0x21, 0x23, 0x21, 0x23, 0x23, 0x11, 0x1, 0x21, 0x1, 0x11, 0x21, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303010101, 0x131313010101, 0x313131010101]
def goalM : Nat := goal_153 &&& dom_153
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8f7fd5fb63b812ac4f34c37f4987f4ac41e24a0b102dfc22
  | 4, 0 => 0x8f7fd5fb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3567993d51d60f467f53
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00080008a000a00000000a0000000a0000a000000000000800080008000820002000200020000a0000000a00000000a000a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb8b2fdbab8b2ef6d10920245474d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49f149f1220a000001a1fe5eddf5b60e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_153 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_153 goalM u ys) : RunD dom_153 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_153 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_153.map (· &&& dom_153)).sublists.all
  (rootCheck dom_153 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_153 roots_153 goal_153 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_153

theorem low_153 : Lower dom_153 roots_153 goal_153 5 := S_153.noCircuit

def dom_163 : Nat := 0xa0a00000a0a
def goal_163 : Nat := 0x20a00000a02
def roots_163 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_163 : Lower dom_163 roots_163 goal_163 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80800000808, 1, 3)] (by decide +kernel) (by decide +kernel) low_97

def dom_168 : Nat := 0xa0a00000a0a
def goal_168 : Nat := 0x20a00000a02
def roots_168 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_168
def pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (43, 41), (43, 11), (3, 1), (43, 35), (3, 33), (3, 9), (43, 9), (43, 33), (3, 41), (43, 1)]
def r1sG : List Nat := [0x3, 0x3, 0x2b, 0x2b, 0x3, 0x2b, 0x3, 0x3, 0x2b, 0x2b, 0x3, 0x2b]
def r2sG : List Nat := [0xb, 0x23, 0x29, 0xb, 0x1, 0x23, 0x21, 0x9, 0x9, 0x21, 0x29, 0x1]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x30303010101, 0x2b2b2b010101, 0x2b2b2b090909]
def goalM : Nat := goal_168 &&& dom_168
def NN : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff206122f2e07dfd7f986bf2
  | 4, 0 => 0xd5f48ec5861b1448756878a020d96d750e1d718f05a30978
  | 5, 0 => 0x46f86fb7
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x320fc66883
  | 4, 0 => 0xfab41503d584d634d5141583
  | 5, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000a00a0a00000000a0000000a00a0000000000808000008082020000020200a0000000a00000000a0a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb2cb2cb2cb2cfff0004d34d3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7ef66658d40402bfd4a72999
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa10161002101210000010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
  | 3, 0 => 0xdef83534c7707a879e02afec861b14485415274446f86fb705a3097803060e74
  | 4, 0 => 0xc7707a87a5756965956a8d837c55a0b65173dbb8490911dd46f86fb70b2ad56f0988b6ca
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x8d486a
  | 4, 0 => 0x40
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 16 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_97 roots_97 4 s ws hint
  | 1 => checkCutEntry dom_163 roots_163 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_168 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_97 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_163 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_168 == dom_168) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_168 goalM u ys) : RunD dom_168 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_168 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_168.map (· &&& dom_168)).sublists.all
  (rootCheck dom_168 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_168 roots_168 goal_168 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_168

theorem low_168 : Lower dom_168 roots_168 goal_168 6 := S_168.noCircuit

def dom_169 : Nat := 0xa0a0a0a0a0a0a0a
def goal_169 : Nat := 0x20a0a020a02
def roots_169 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_169 : Lower dom_169 roots_169 goal_169 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0000, 33, 49)] (by decide +kernel) (by decide +kernel) low_168

def dom_175 : Nat := 0xa0a00000a0a0000
def goal_175 : Nat := 0xa020000
def roots_175 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_175
def pairsG : List (Nat × Nat) := [(19, 27), (49, 17), (59, 27), (57, 25), (19, 17), (51, 27), (49, 25), (19, 25), (57, 27), (57, 17), (59, 25), (51, 17), (49, 27), (51, 25), (59, 17)]
def r1sG : List Nat := [0x13, 0x31, 0x3b, 0x39, 0x13, 0x33, 0x31, 0x13, 0x39, 0x39, 0x3b, 0x33, 0x31, 0x33, 0x3b]
def r2sG : List Nat := [0x1b, 0x11, 0x1b, 0x19, 0x11, 0x1b, 0x19, 0x19, 0x1b, 0x11, 0x19, 0x11, 0x1b, 0x19, 0x11]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x131313111111, 0x313131111111, 0x333333111111]
def goalM : Nat := goal_175 &&& dom_175
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc25f67d4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000000a0000000a000000808000008080000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fdba3866cb5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1af69125
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_175 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_175 goalM u ys) : RunD dom_175 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_175 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_175.map (· &&& dom_175)).sublists.all
  (rootCheck dom_175 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_175 roots_175 goal_175 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_175

theorem low_175 : Lower dom_175 roots_175 goal_175 4 := S_175.noCircuit

def dom_181 : Nat := 0xa0a0a0a0a0a0a0a
def goal_181 : Nat := 0x20a0a020a02
def roots_181 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_181
def pairsG : List (Nat × Nat) := [(3, 11), (19, 27), (3, 35), (43, 41), (49, 17), (59, 27), (43, 11), (3, 1), (57, 25), (19, 17), (49, 33), (57, 41), (51, 35), (43, 35), (3, 27), (3, 33), (49, 35), (51, 27), (43, 27), (19, 11), (3, 9), (49, 25), (19, 35), (3, 17), (49, 41), (19, 25), (57, 27), (59, 41), (57, 17), (43, 9), (59, 11), (43, 33), (19, 1), (51, 33), (59, 25), (57, 33), (49, 1), (51, 17), (57, 9), (59, 35), (3, 41), (3, 25), (49, 27), (51, 41), (19, 33), (57, 35), (19, 9), (51, 11), (57, 11), (43, 25), (51, 25), (49, 9), (43, 1), (51, 1), (59, 9), (59, 33), (57, 1), (59, 17), (19, 41), (49, 11), (51, 9), (43, 17), (59, 1)]
def r1sG : List Nat := [0x3, 0x13, 0x3, 0x2b, 0x31, 0x3b, 0x2b, 0x3, 0x39, 0x13, 0x31, 0x39, 0x33, 0x2b, 0x3, 0x3, 0x31, 0x33, 0x2b, 0x13, 0x3, 0x31, 0x13, 0x3, 0x31, 0x13, 0x39, 0x3b, 0x39, 0x2b, 0x3b, 0x2b, 0x13, 0x33, 0x3b, 0x39, 0x31, 0x33, 0x39, 0x3b, 0x3, 0x3, 0x31, 0x33, 0x13, 0x39, 0x13, 0x33, 0x39, 0x2b, 0x33, 0x31, 0x2b, 0x33, 0x3b, 0x3b, 0x39, 0x3b, 0x13, 0x31, 0x33, 0x2b, 0x3b]
def r2sG : List Nat := [0xb, 0x1b, 0x23, 0x29, 0x11, 0x1b, 0xb, 0x1, 0x19, 0x11, 0x21, 0x29, 0x23, 0x23, 0x1b, 0x21, 0x23, 0x1b, 0x1b, 0xb, 0x9, 0x19, 0x23, 0x11, 0x29, 0x19, 0x1b, 0x29, 0x11, 0x9, 0xb, 0x21, 0x1, 0x21, 0x19, 0x21, 0x1, 0x11, 0x9, 0x23, 0x29, 0x19, 0x1b, 0x29, 0x21, 0x23, 0x9, 0xb, 0xb, 0x19, 0x19, 0x9, 0x1, 0x1, 0x9, 0x21, 0x1, 0x11, 0x29, 0xb, 0x9, 0x11, 0x1]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x131313010101, 0x2b2b2b010101]
def goalM : Nat := goal_181 &&& dom_181
def NN : Nat → Nat
  | 3 => 2
  | 4 => 51
  | 5 => 104
  | 6 => 21
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf72e64bb70007a9e
  | 4, 0 => 0xfdf37413f38ff3b6efb40cedee9b9ae6ec570830e91eb164e67c78b4e491afbee414af7cdda823dbd94b0d9dd2785ed7cd2fa679c6970dacc5082561c44daf08be04fba2b7b2c0b4a27d92dba111c00c9aa5346b97a4ae65977bbf5b8f7d2d4d8ed2eb798824860585b0bcd379f15a636ed1cdd266fcde906430260a56cc9e5252ec9af24de1e66d4839c21c4466624f4351a1b53d69690b394e865a351b99603315ad8332b6fc5d1ea9a9781e9928e7185a91af1661734a12aeca080f6e7e100ed605b10adef6fd07de70f7
  | 5, 0 => 0x9cd6d8199c87d6a499984c3493abb0d192822fad916dc8d88fb073138d83a9948c3538198b8d639e8a74f1978945fb2f891f5d5a836cde81823aa2aa7f38ea7d7eafec1e7c429a5b7b2eb00c75338b4a7337fef76dd94b5f6b0d7b9b6acce67268a0a59765e99f11652f99825e20b8bd5c96de1d5b6a90e05502da674de589c34c8a4e5e4c62170547fcb8284778fe2245a3b7f844f976244069ef113f517d0a3bacfcae3b6fe55238ac76a838612d553541ee5e32951dd6325a3bba270fe578256eb8d0242692fa200d37e31c3b45821b99e1401867a17013331bef1200e0180c0cf47b08014fc405e4ed3e04f9c8b80408711803c6d86002f2ab5102d63541
  | 5, 1 => 0xfe9d57e6fe5a1829fba707c4f38ff3b6f26ba2c8eda89da8ed3db8c8ec7c5cedeb42240bea113a7be880c665e6a66333e49406ebe1386c14dd3270b4dc5ba502d7029b72d4290ab4d1d44c5cd1d3f9cdd15172ddd0302c7fce90530ec30ea1a8c2207928c1c0302dc10581a8c04b32febe04fba2bad81ed7b9f8f810b8367abab7b2c0b4b6d622e6ac0182f0aaf125a0a8ec8e81a7ab780f9edb1dea9d6a41d0
  | 6, 0 => 0xf69079bcf57807b5ed3db8c8e880c665dd367023d261d02dc53b6b27bfffe9abbeaa556eb4c3e291b1cd926fa36443739aba91967d03f63674dc751e701f82bb6dd94b5f3993692c38612d552207550112bd68c8
  | 7, 0 => 0xa36443732b02ffc9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x79c3cee7913
  | 4, 0 => 0x85210247983cd4b6534c49183444b9e34c49e17044b4d2894b6170f4b5c346485134448d858448584c4460d1844b65592478d304494d3044
  | 4, 1 => 0xb5e44d479c344495c3444bad85149563044b4d3064b6784a4b6685c4b614824be884d484d2844b583484b583474858384434c2444b616134
  | 4, 2 => 0x8562844b6140c485c3c44b6150a47983424b51349470d24449564844b6260d4b6570d4b6b84d4b6558c4b6360d4958344484d3044b616104
  | 4, 3 => 0xbde5cd4b6560d4b5e34a4
  | 5, 0 => 0xbed8573540b6158a4bad7d8356daa134c5b61616556d7985cd502d70d252fb6170d5b6160d0972b6160d585960d116d79c60d5018349112d8564845b616d8356f8583445
  | 5, 1 => 0xb6160d056da6160d5b5c60d254085c34440256161100b58346402d78d31008563044b5e60d116d85960d5b6560d116fb6160d58583cd116fb6a84d5b6134c1171b6134c5
  | 5, 2 => 0xb583491161718344502d958592d79834c5b6c85c35408583444b6171a356d8583cd502d9e1712eb5e60d585859411616161025bad84d316d6173495ced8583540b6144d4
  | 5, 3 => 0xaa160d1140b6134a4b6c858356d8585825b6160d2d6d85a60d58585cd1161658584596160d116fb5e60d5be1616116da2160d50215921100b4d3094bed84d31678583445
  | 5, 4 => 0xb6170d116d96160d501e60d112d958584502560d1130b6170d5b6158c116d60d309502134c1131b6170d5b6a85c356d85c34a5bad60d25718583445b61717356d9e17185
  | 5, 5 => 0x2e798352d8583455b6160d116d85d6165b615943170b6160d5ba160d116d84d30b58583440d6d8585815b6160d016d9a160d5b6160d2940b5e70d4bed60d256d8596165
  | 5, 6 => 0xb6784d316eb678585b6170d3140b6560d4b616163d6fb6060d502d84d312160d3045
  | 6, 0 => 0xb6a858356d8585cd5bed8585940b615924b67858356d85c60d502d858352d858594502d85c3500b6158c4b616161140858344402d60d252fb6160d5b6160d316eb6160d5
  | 6, 1 => 0xb5e60d40216161100b6134c4b6160d1171b6160d5
  | 7, 0 => 0xb6160d4b616164
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x20202020a0a0a0a20202020a020a0220202020202020200a000a000a000a00a000a000000000080008000800080000a0a00000a0a0000a0a00000a000000a0a000002020000a0a00000000000000a0000000a00000000a0a0a0a00000000a000a000000000080808080000000000a000a000000000000a0a
  | 1 => 0xa0a000002020000a0a000000000000a080a080a000a00a020a020a020a02a020a0202020202a020a0200000000a000a000a0a0a0aa000a000a000a00a000a000000000080808080808080880808080800080080808080000000080008000808080880008000800080020a020a020a020a20a020a02020202
  | 2 => 0xa0a0a0a0a000a00a0a0a0a02020202a0a0a0a00000000a0a0a020a0a0a02a0a0a020a000a00a0a0a000a0a0a00a0a0a000a0a0000a0a0a0000000000a0a02020a0a0202a0a020200000000a0a00000a0a0a0aa0a00000a0a0a00a0a00000a0a0808a0a00000a0a000aa0a00000a0a0000a0a00000a000000
  | 3 => 0xa0a0a0a0a0a0a00a0a0a0a0a0a0202a0a0a0a0a0a0000a0a0a0a0a020a02
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1a12eeb22ff39f2e2424916054843440484922c0a9086881c2cdf3303fbd697305918640246282050936c8c0b6b4a1d0090180504a7066a0120000a0042048402400014008409080480002801081200000180004860428400530102d8c287000000000000000010014c040b630a1c2002980816c6143800003000090c085
  | 1 => 0xb7db59fcba463a616fb6b3f9748c74c39fbd4777e031cb46bdb24dcfd252d78d7b649b9fa4a5af1af6c9373f494b5e33e9b9e6ff6e75f7e3d320ccfc042968c7a64199f80852d1dbdb6e9fab7bcbbf97b44537403183472f688a6e8063068cda4a70bd5b9c5df8b480213a01081a0e96ffbd8bfdefcb992dac7a15231d10
  | 2 => 0xf7ff59fdfa4e7af1effeb3fbf49cf5e3dffd67f7e939ebc7ffffcffff6f3f7af7ff59fdfa4e7af1fffff3fffdbcfdebffffe7fffb79fbd7bffacfefd273d78bfdbf9febed63e656fb6b3f9748c74c2ff6ffffaffdefdbdfedfcff5f6b1f32bfdbfffebff7bf6f7fb7fffd7fef7edeff6fe7fafb58f995bedacfe5d231d30
  | 3 => 0xfffff9fffede7ef5fffff3fffdbcfdebffffe7fffb79fbd7bffacfefd273d78
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffffbeffff7d9ff7ffff7dfffefb3fefbff2dbfddd847cc63b030bb90c1b6940100611500836808000082000104c012efcfcedf4acde669cc9f9cae959bc4dabf0f3b752a379181200e62a2506f0320d8184dc020da427b7fc67576be43f3309f8c88cc7c82c6200610011039018f1980018884001485979c051601800c1
  | 1 => 0x440c0448254006200000000000000000e27f7e237bfbcb7ffffdf7fffbecffbeffcb6ff77611f301200642a24023023fbfe7babfdf25fd9c4fcf446f3e496b080012001200101020069201113dc19c400d2402227b833800020800041300410030800881c80c6200610011039018fbff3dffddf8dfce77fe7bffbbf1bf9c
  | 2 => 0x399fff9ddefffadfdff9effeefc6fe702401cc544a0de067fffdf7fffbecffb399fbe9dde7d9ad6f93f3d91fef92ded30307920fd3259d0400090009000808effcbeff7f6d9f741200642a24023023dbfe33abb5f21f9ba4fc66476be4373540f0c48ad5c86e78cd818d45a990ec910303120b5321990006060406264122
  | 3 => 0x7d9fffddfffffeffdff9fffeffdffef93431fd74ff3ff9f7fffffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x5080000002040800000c206000006102000003080000001040c00000820400000210300000108100000084040000042000000000040000000018000000008000000002000000000
  | 1 => 0xc01101800223080c001014404000806202000402101800023440c00011820600004d103000026081800012440c000092204000048100000007081800002840c00001420400000a101
  | 2 => 0x9a01101001201080c00800c40600388c203001c05101800e02080800700c406003802203001805101000c01880800500c406002806202001402101000a00880c003118406001808202
  | 3 => 0x200500860500180830201a005101809103880c046804404014402203
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 52 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 52 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 52 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 52 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 52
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
  | 3 => 3
  | 4 => 103
  | 5 => 208
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xbf0133f75d6bbd0d527615a6
  | 4, 0 => 0xa285291b9ff94e059f7f30659c87d6a49ad1d8459a44eb7097e8dc2e970d3a6695e18d1c927db35390afb2cd8fbf56f88ba72d6e88be3157836cde817e2f36127d03f6367b2eb00c7b291a7a7752c94374dc751e74d4435872e0e061722ee2996fc633806ee321486dd94b5f6c306c14605695085a171b2d58abb3c657cee8d5560fc97053d129bc4de589c34cbc67884bec6b5e48a43dfe4778fe2245a3b7f844f9762444a67ee54069ef113f517d0a3993692c38bfe8e4370b9918368be902324b66892b02ffc9270540b026f780372533b2c8242692fa2320bbb221e3a7c61f4e8313191411ad0e8346810b0b9ad708229ec004a2b28c040871180180a104
  | 4, 1 => 0xfed3658bfecfcb50fd9a3022fa8d87e3f9ace3fff990313ff7eb9833f69079bcf57807b5f158b195f0e2084ced462913ed3db8c8eb42240be14467aadc4b93a3d9ff4062d96d21b1d6ded36cd5844619d580a2c3cf17ba78cc98327acaf05e0bc808ab67c4e1d6cec4c92bc7c40aec4ec405392bc10581a8beaa556ebe49296bbd18c22ebbccdbe0ba55b8b3b30cd474b2fad3baaabf7808a3644373
  | 5, 0 => 0x3e7d7e313d1a486b3c629ee73b0ff1a73a6518883993692c396c4ec53969660d373832ef370b991835ae16de30e9b74f3062a66c2feb5a8a2fc3f2302f4a34652e61e73b2e59cd782d67a4a42b02ffc92a65a24928a37bf22789a34326e3a9a926dbf03d258e0676256160072475946f245a1bc72309b79e2207550120bb82f4204458011f5320fc1b3af772199a4553174f2f6916d47a7515d8fdca13d3f46f132c1ff4131bd54012bd68c811d68bb7102876250f14e07c0e9a2b880cae9a4e0c8d93860c5874e30bab32a40b1308030b1085d00b0b9ad70abfb2f709d95f00098b0d4d07f018da07c3a5a3064ea87404a2b28c02f3e5d101bdc4dc017a851f
  | 5, 1 => 0x9184024a910660618f8ce38e8f49a3d18f35be1f8ea784f38e6395548ba72d6e8a77756c86c3088a83eb67dd8320f6a182af25fc825957737ee44f057e2f36127d03f6367a3176f978d7dace768a33d7754759fe74dc751e741b19437381680b736595dc733f4cd972a5407f727cf147701f82bb6890f5e667f72378672f965965ee23b464d52c7963fa61585fb2731f5ea157c85c2f124e5a008c8359d769e5598a5abf58abb3c6562f0f6454d97b2753a73f50519d1af850c5ef864e1375404dd1bd314d9f76f64d95fe8d4cda277d4af3084a49f4c753495eec8348a43dfe45b36e39440ed52d440e3e95437c4c95427fa040416f8950413002d8402c5624
  | 5, 2 => 0xe04a701ce03b54d7e006c82edfa59c2bdf90da03ddb02deedd367023dcd2efc7dca196bddbe293f2db937fb7dadfd5b6da9b1b89d93bd74ed7e41e6fd66ae2acd5844619d534bae3d44555bcd261d02dd238ad8fd033a8cacc889b51ca1e5c96c808ab67c53b6b27c4c0b633c34bb904c2e0b9fec207920dc1322582bfffe9abbe49296bbde8f993ba33da2cb9726082b7e44f87b74fe0b1b4c3e291b1cd926fb0b4128eb00a956faeaea1ceae7aac93ad0d7526ac152beba9a61157a958d854a82535daa5512b94a3f225cfa3644373a2c9a488a0dfea98a08aaec69ff466b69e6068f69df537f79a9f64db9a5c251e98dfa4829638e7de945c3921942c4fdc
  | 5, 3 => 0xfcfdd243fa1bad9df990313ff8a62aebf87c821ef69079bcf57807b5ede6c7dfec5d1b8be7a3b382e7512f75e6f5153fe46d452be2ba3dbbe1635866e146cc9b
  | 6, 0 => 0xf373f1a7ddb02deed66ae2acc4c0b633c1322582b7e44f87a9a6115791ba0a628f6261f97e2f3612790744a9654eea4464d52c795a008c8350c5ef864cda277d4c5f728945b36e39409e00172b02ffc9184535cf07c3a5a3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x34075
  | 4, 0 => 0x710185bddbd102400badd719c32766340c5c431a273c41ef06f15412c3f21dd7298b16c6bc31ef1ed7518c576573074f
  | 4, 1 => 0x2fbef70702f7933c701fc6f8d41f1ba43f3aa152670f74a1e0be6bf1448
  | 5, 0 => 0x1cf1c60070001c000e1c74510001c30067001c72511c91867003c74111d15400093c67091801cf50c081bc71d1000140
  | 5, 1 => 0x14074e0111471c718f1d90071cf54d4091ce0064c71811da05c41159100754905c20b1817571c14510071d118e1c9
  | 5, 2 => 0x802471871c054b30500c1c705100774518c3061d13074981d057102f1c01ef3020403477411c805d007bc114050c1c1
  | 5, 3 => 0x1c10062474ce00230700fbc1
  | 6, 0 => 0x471c7080042082082082001080003007
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 37 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_98 roots_98 5 s ws hint
  | 1 => checkCutEntry dom_153 roots_153 5 s ws hint
  | 2 => checkCutEntry dom_168 roots_168 6 s ws hint
  | 3 => checkCutEntry dom_169 roots_169 7 s ws hint
  | 4 => checkCutEntry dom_175 roots_175 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_181 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_98 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_168 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_169 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_175 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_181 goalM u ys) : RunD dom_181 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_181 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 51 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 51 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 104 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 21 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 21 0 = true)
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
def RootG (s : Nat) := ((roots_181.map (· &&& dom_181)).sublists.all
  (rootCheck dom_181 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_181 roots_181 goal_181 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_181

theorem low_181 : Lower dom_181 roots_181 goal_181 8 := S_181.noCircuit

def dom_354 : Nat := 0xc0c0c0c0c0c0c0c
def goal_354 : Nat := 0x40004080c000c00
def roots_354 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_354 : Lower dom_354 roots_354 goal_354 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 34, 35)] (by decide +kernel) (by decide +kernel) low_98

def dom_370 : Nat := 0xc0c00000c0c
def goal_370 : Nat := 0x40800000c00
def roots_370 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_370 : Lower dom_370 roots_370 goal_370 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80800000808, 34, 35)] (by decide +kernel) (by decide +kernel) low_97

def dom_373 : Nat := 0xc0c00000000
def goal_373 : Nat := 0x40800000000
def roots_373 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00]
namespace S_373
def pairsG : List (Nat × Nat) := [(34, 42), (34, 35), (43, 42), (43, 35)]
def r1sG : List Nat := [0x22, 0x22, 0x2b, 0x2b]
def r2sG : List Nat := [0x2a, 0x23, 0x2a, 0x23]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2b2b2b232323, 0x2b2b2b2a2a2a]
def goalM : Nat := goal_373 &&& dom_373
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd8d7bc5bc6db825f0847818f
  | 3, 0 => 0xc6db825f2bf1894f0847818f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe2e0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000808000000004040000000000c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_373 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_373 == dom_373) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_373 goalM u ys) : RunD dom_373 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_373 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_380 : Nat := 0xc0c0c0c00000000
def goal_380 : Nat := 0x400040800000000
def roots_380 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_380 : Lower dom_380 roots_380 goal_380 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c000000000000, 35, 51)] (by decide +kernel) (by decide +kernel) low_373

def dom_451 : Nat := 0xf0f0f0f0f0f0f0f
def goal_451 : Nat := 0x400060a0e020e02
def roots_451 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_451 : Lower dom_451 roots_451 goal_451 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_181

def dom_453 : Nat := 0xf000f000f000f
def goal_453 : Nat := 0xa00020002
def roots_453 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_453 : Lower dom_453 roots_453 goal_453 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 0, 1)] (by decide +kernel) (by decide +kernel) low_153

def dom_473 : Nat := 0xf0000000000
def goal_473 : Nat := 0x60000000000
def roots_473 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc]
namespace S_473
def pairsG : List (Nat × Nat) := [(40, 42), (40, 41), (43, 41), (43, 42)]
def r1sG : List Nat := [0x28, 0x28, 0x2b, 0x2b]
def r2sG : List Nat := [0x2a, 0x29, 0x29, 0x2a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2b2b2b292929, 0x2b2b2b2a2a2a]
def goalM : Nat := goal_473 &&& dom_473
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6e66c9e217cb0d9700411702
  | 3, 0 => 0xeb629f716e66c9e217cb0d97
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0x383388d2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000a00000000005000000000030000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_473 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_473 == dom_473) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_473 goalM u ys) : RunD dom_473 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_473 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_473.map (· &&& dom_473)).sublists.all
  (rootCheck dom_473 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_473 roots_473 goal_473 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_473

theorem low_473 : Lower dom_473 roots_473 goal_473 4 := S_473.noCircuit

def dom_474 : Nat := 0xf0000000f00
def goal_474 : Nat := 0x60000000e00
def roots_474 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
theorem low_474 : Lower dom_474 roots_474 goal_474 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000000, 11, 43)] (by decide +kernel) (by decide +kernel) low_473

def dom_475 : Nat := 0xf000f000f000f00
def goal_475 : Nat := 0x40006000e000e00
def roots_475 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_475 : Lower dom_475 roots_475 goal_475 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_474

def dom_482 : Nat := 0xf0000000f000000
def goal_482 : Nat := 0x40000000e000000
def roots_482 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_482
def pairsG : List (Nat × Nat) := [(24, 26), (56, 58), (24, 25), (59, 27), (57, 25), (59, 58), (24, 58), (24, 27), (56, 26), (57, 58), (56, 25), (57, 27), (59, 25), (59, 26), (56, 27), (57, 26)]
def r1sG : List Nat := [0x18, 0x38, 0x18, 0x3b, 0x39, 0x3b, 0x18, 0x18, 0x38, 0x39, 0x38, 0x39, 0x3b, 0x3b, 0x38, 0x39]
def r2sG : List Nat := [0x1a, 0x3a, 0x19, 0x1b, 0x19, 0x3a, 0x3a, 0x1b, 0x1a, 0x3a, 0x19, 0x1b, 0x19, 0x1a, 0x1b, 0x1a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x393939191919, 0x3b3b3b191919, 0x3b3b3b1a1a1a]
def goalM : Nat := goal_482 &&& dom_482
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd7ee84f1297e5a01
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000000c0000000c000000a0000000a000000500000005000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3a3028ba3845c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x262ebeb5c9ca363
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_482 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_482 goalM u ys) : RunD dom_482 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_482 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_482.map (· &&& dom_482)).sublists.all
  (rootCheck dom_482 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_482 roots_482 goal_482 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_482

theorem low_482 : Lower dom_482 roots_482 goal_482 4 := S_482.noCircuit

def dom_489 : Nat := 0xf0f00000f0f
def goal_489 : Nat := 0x60a00000e02
def roots_489 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_489 : Lower dom_489 roots_489 goal_489 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_168

def dom_493 : Nat := 0xf0f
def goal_493 : Nat := 0xe02
def roots_493 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_493
def pairsG : List (Nat × Nat) := [(2, 10), (3, 11), (0, 1), (8, 10), (8, 9), (3, 1), (0, 9), (0, 10), (2, 11), (8, 11), (2, 1), (3, 9), (3, 10), (8, 1), (0, 11), (2, 9)]
def r1sG : List Nat := [0x2, 0x3, 0x0, 0x8, 0x8, 0x3, 0x0, 0x0, 0x2, 0x8, 0x2, 0x3, 0x3, 0x8, 0x0, 0x2]
def r2sG : List Nat := [0xa, 0xb, 0x1, 0xa, 0x9, 0x1, 0x9, 0xa, 0xb, 0xb, 0x1, 0x9, 0xa, 0x1, 0xb, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303010101]
def goalM : Nat := goal_493 &&& dom_493
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x21e7ded9183c7911
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00c0ca0a505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x22189d231822e7dd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbdb538bef761089
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 12 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_493 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_493 goalM u ys) : RunD dom_493 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_493 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_493.map (· &&& dom_493)).sublists.all
  (rootCheck dom_493 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_493 roots_493 goal_493 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_493

theorem low_493 : Lower dom_493 roots_493 goal_493 4 := S_493.noCircuit

def dom_497 : Nat := 0xf0f00000000
def goal_497 : Nat := 0x60a00000000
def roots_497 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_497 : Lower dom_497 roots_497 goal_497 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000000, 40, 42)] (by decide +kernel) (by decide +kernel) low_373

def dom_498 : Nat := 0xf0f00000f0f
def goal_498 : Nat := 0x60a00000e02
def roots_498 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_498
def pairsG : List (Nat × Nat) := [(2, 10), (3, 11), (0, 1), (34, 42), (40, 42), (3, 35), (32, 33), (8, 10), (34, 35), (8, 9), (40, 41), (43, 41), (43, 11), (3, 1), (43, 42), (43, 35), (0, 9), (32, 35), (0, 10), (2, 11), (0, 33), (2, 42), (8, 11), (8, 42), (32, 42), (32, 41), (8, 41), (2, 35), (3, 33), (2, 1), (34, 10), (34, 33), (3, 9), (3, 10), (40, 33), (8, 1), (32, 1), (40, 9), (40, 10), (43, 10), (43, 9), (43, 33), (0, 41), (0, 42), (0, 11), (0, 35), (3, 42), (40, 35), (2, 9), (34, 41), (2, 33), (34, 11), (3, 41), (8, 33), (40, 11), (32, 10), (32, 9), (34, 1), (40, 1), (43, 1), (2, 41), (8, 35), (32, 11), (34, 9)]
def r1sG : List Nat := [0x2, 0x3, 0x0, 0x22, 0x28, 0x3, 0x20, 0x8, 0x22, 0x8, 0x28, 0x2b, 0x2b, 0x3, 0x2b, 0x2b, 0x0, 0x20, 0x0, 0x2, 0x0, 0x2, 0x8, 0x8, 0x20, 0x20, 0x8, 0x2, 0x3, 0x2, 0x22, 0x22, 0x3, 0x3, 0x28, 0x8, 0x20, 0x28, 0x28, 0x2b, 0x2b, 0x2b, 0x0, 0x0, 0x0, 0x0, 0x3, 0x28, 0x2, 0x22, 0x2, 0x22, 0x3, 0x8, 0x28, 0x20, 0x20, 0x22, 0x28, 0x2b, 0x2, 0x8, 0x20, 0x22]
def r2sG : List Nat := [0xa, 0xb, 0x1, 0x2a, 0x2a, 0x23, 0x21, 0xa, 0x23, 0x9, 0x29, 0x29, 0xb, 0x1, 0x2a, 0x23, 0x9, 0x23, 0xa, 0xb, 0x21, 0x2a, 0xb, 0x2a, 0x2a, 0x29, 0x29, 0x23, 0x21, 0x1, 0xa, 0x21, 0x9, 0xa, 0x21, 0x1, 0x1, 0x9, 0xa, 0xa, 0x9, 0x21, 0x29, 0x2a, 0xb, 0x23, 0x2a, 0x23, 0x9, 0x29, 0x21, 0xb, 0x29, 0x21, 0xb, 0xa, 0x9, 0x1, 0x1, 0x1, 0x29, 0x23, 0xb, 0x9]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x2b2b2b010101, 0x2b2b2b090909]
def goalM : Nat := goal_498 &&& dom_498
def NN : Nat → Nat
  | 2 => 1
  | 3 => 20
  | 4 => 147
  | 5 => 326
  | 6 => 102
  | 7 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6ec52e79
  | 3, 0 => 0xf65e5f88f47829d8f41d9c8bdfee644ed96784dbd89f2068d22f6522b7b8739cb023bf2d9e8ba7e399f9347c938b1a1b5538ed865102c5c93cfe829831adacfe2aed17a21b91cbd213696baa066391cc
  | 4, 0 => 0x67cafd1f62ddfbbe5f8a64635e94c2be5ce1b3015bf4702b5885cfdf57a4f304543ad23e510fffa143d7a18a42cad42942aa5d1240ddb9373f5e83563e3ffbb63dd284ed3d10e1ae3ceedb543cc5bfe039d7ae5f38f2069337bcf03c376262ef33a28c33338858f931f764c83165c0b930c06a282ff176382f1a32312cd34d522b7a2c0b2b3484df2abc1947266532f1253a70f82343614f2322fbcd225ac9fe209fde571f51a28e1eac78a71c0be9a31bd73e851b3b6c311b22aa451ac6158f19fdb11c19bac39018d710f61836aefd16a70b591669570d15742b86129e7eea10b58b1b0fad44310bc3d6040a31aa5508401f210550bd8a051c29b3049b8ade
  | 4, 1 => 0xdda75433dda3f1f9dab92dffd8f33ca0d82555c2d1456572d044e205cca72229cbc13de1cad52f58c6e968ccc48b35f3c1fc676bbfe246c4bc58f6a9bb2f3f8eba9c57e3b7450477b72f00edb69c6844b4a106d4b3f82d1ab3593debb209f4ddb1d52958b04585b4ae6be4a8aca91fd7aae4a763a7b76ac0a6438480a2cd0fa79e0a9ca596a3b2d6958f6e049478b4d78e574e4b8c3906ee880353d385f7db7b7f501a547e5d134c7aa0f2217a99bfc07a8c02f87a87152a781e037b77bf02ae7632ae52762c5691758a52a575768256730c3db270ff80616d3bdc8e6d28da4d6b7daf586b55d9876a6dad706a556e9b69b42a2b695d28ce695016026913862a
  | 4, 2 => 0xfd636b25fa0ed872f8333d19f7792036f5555b6df4b8d3f0f03fdacbedd59627edc89bd4ed870b93eb0d860ce94f58d6e813065ce5110a48e3dcde9fe3cb90d0e24a7513e0643f63dfcb3646
  | 5, 0 => 0x3400cb2f33e7fee633e6ebd7320e5cec316ab1b8310067e12f9c5a582ebaffd82e2296602e044f6b2d1aba8f2c6322a92b7f76a229ed4af329d0071b297dcbac294679d82795c6f62752cdad2731639f2509317d2504e2c3248686ba23a905c722d1b297228614072280c335221e1717208961701e86c1e91d320e041cac4b3f1be3e6cc1bdd8bc319a8f9ce19652f9c18bb1196178cd05816418c0f1516937214b4830414a6c63c14145a6712e5767c12c0908c10645dad1045104b0e41376b0d73d8960cf7385a0b7080890a0c174808e9a6d808c7bd8e07577b2907025f6305e9c6a7054356b9045ed7f704498b2d02165b010168ba04000e02030002f323
  | 5, 1 => 0x642dbe6663df53e961e8943561c258a460570e735fc66a715f813aff5f6d3e435de034c15d1dc2765a02d85759c1cf1759a8d03e594d938c58b2371d57656e15562107ee55a03fb65552487254ff9bb554b71b275480d9e65379a789534da9bf5324ef784fcd9c0c4f70d3704f330f7f4e01acd64d7670b94c9c5c384c7a3ef84c0ebde74be1d5804b6be76a48511e8c4802220846d245f04681c13e464700a045bd68ab4574cb85442b3cfc43a06d664245c5da4144b90640707d2c404002553f5e83563f55afd93f38d4803f0fa1833e48a0903dbec0393be9911e3a60d30a3a22a02237fd23e736f7dc07367a50b63652438a35a7287d3565b05834dda6d8
  | 5, 2 => 0x98ec53be986fe29197813ae89775a3b494841c0591e0fc47906f8ded904ed098903d83fb8f701eb18e7458648dfd59578df9b6378cf77d2c8be209598a492a3e896893ad8892f1fe87e9270a87c090cf8699670c868d2e7984e915fc8449b92183bf69d5827db03a81d2a2e280f8a515805df295804348fc80407733803f4a56802cc8f2801a15ff800a7f737fe8047f7c2971ac7b75e2f27b2d149e7887c7667820c5ab77956b7f775cb80676f1e1c076c5e35276a5a9a6768e99fc74f27362743ce1947434ff1f7385f74e722ce55a71b0df91707e0acf6ffc260e6f4b2c7d6db900ce6c89eb1e6bc0ebf66a61ad62698dd2a8694fc1fd68d9162a68d10900
  | 5, 3 => 0xcd877813ccdd7444cb481a37c93de929c8cb054bc87a5ec0c7ebbf2dc7a2c9c6c5f7eae7c5cec3e8c53a0e94c4df522bc418aa1ec2b613aac242b584c1344151c0e64274c0b247d1bee07eefbec54753bbbcfb62bbba077abb03c912ba27dbcbb9f6bf66b92b3a27b62f21b1b53f739bb4ebf897b3bb5f08b33759d6b2aa48b8b2435b25b22bbb64b186917db10a282eb0f27500aef686cdaeb47337aeb1575bad10511daca698fcac94dc66aaedab9baabb2badaa8cc2a1a9e38aa6a9aef4bca9a1b2f2a7356f35a652311ea4bb524aa44c6d99a2f308b1a0c5d7099f9b738b9e09efbd9de805889dbca3099d2e4d409bd66d599b1a37f79a48717c99a0d27b
  | 5, 4 => 0xfb60d2fffab5c5a7fa1972c9f6f543e4f6e7871cf5f66d13f59c64faf4c38b3ef45b3bdcf3eb6ea6f35902d1f2647d39f226107bf17e8a9df103e870f0aaafe3f0872195eff5f365efbbcbd7ee559582ee4aacafedb08b5ced1821e4ecc369d3eb5fe8b5eaac276eea7f0bdae8cd078be7216b7be68a1b7ee586e354e4f7efcfe4b7e28ae4268143e3ea1877e34aa96ce23a955ce1cbb0abe1764eb9df397fe2de6ac066dc279988dba1d6c3dad97250da446be3d8c9ef84d8014743d7dd25dad7b09d1ad5371793d3b7d20dd365a04ed2ef8631d2eb70c3d1d3749fd1adcc96d0f698f6d0c33307d0965662cfc8f42acfc796e6cf3a9bcfcf042ab3cd9a3dec
  | 5, 5 => 0xfe540edafda94112fd2f8771fcf8bf02fc1ee6dbfbb440c2
  | 6, 0 => 0x9d9b0b0c9ce4e5949b5e982199a6c4698fdfebe78eddb2dc89cf5cba869f5c8883b2ff4d82324fff6e7020ce6c47e3126b7408586abf4bda6ab73eb06a8ab5f0691eedf76811306965c58999615373f35f7a32bb5c1801ff4e2ef8c34db4c9384d521d1a4c77250b4b5faed749cb9ab547a39e5b461172ac4526896f44a785e54144b906398e9fc836835fef35cd218733f4929c3008cc10300866162f92ddfa2d65ac522bd380a32b3d6e962a6993dc27492fbf26e846c524bb151d1f1843b41b8f2f7e13d2bdeb12c21d55124a935d0e4ffbc80df563af0caa54bc0acfdc88093db0d907d3c41207cffc570716fa6a051282b30506fe3002254553003a448a
  | 6, 1 => 0xffb26e71fd4708affc9bfb57f4c2ad0bf2ea1e20eefe5794ea1484f2e81c701ae7534393de460040de0dcf38d979469ad67a863cd27c8c12d1adcc96d0ea6063cf80739ccec3a9f4ca5d30fac9d1f4ddc8333c5dc6c587dbc4080e37c33cc47bc31a7701c086c120bea7f9f5be26367dbda03d2abc0e117bbbba077abaa424b4b1c1347cabc9c056ab952a6ca91ba4e5a648cf179fce3b38
  | 7, 0 => 0xe9397943c26cf6d0bda03d2aa82f04c7859934fd4d45e4873869959f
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
  | 2, 0 => 0xa8f2
  | 3, 0 => 0xaa507980563c96901e71591532a3031cf64acc0322a4c900a364acc9b2569cd6ab1e6c168f3705431b25654d92b4a72568d3
  | 3, 1 => 0x8aac79ab1e18ca0f04715aab3
  | 4, 0 => 0xac606364b4b0c48ad97ad470c969a470c8a0248ab4a8c48ab480c4a68078b4b54ca0f48ae16934a65078c470507834acc969945aa860547050706401559143
  | 4, 1 => 0x8aad28c45a3030148ac169e48ae100a48aa940c470b50864aaac6064ab1591445a30302400c8a023b4c969647ae169c4a6c982d4a6e0a0748ac96904aa506064
  | 4, 2 => 0xa6c900b48ac8a024aac96a7492e1696492b460148ab4d0c48aac60648a5060248aaca8c48a50702492a940c49f15c2b470a878b48b0958c45a7860640115c153
  | 4, 3 => 0x705028349250603482c9696470c8b01400c982d370c950b4a6c9691464b538242830303464b50004a65078548acca03470b4f054acc96a045a30303470b51064
  | 4, 4 => 0x8ab468c470d56a4478e169645a38606460b46064a714a8c470d8a0f464b5510470c8a0e488e169648ae0a04464b4f1948b0d58c4a650605470b4b0f48aad38c4
  | 4, 5 => 0x8ad982d4a6c97ad4aae0a06464b5002470b480648a5070c45a8078348ab460a48a5860145aac60648ac982d464b4c8345a3c60347ae18ad470d0a0345a80f0f4
  | 4, 6 => 0x645060346c50606470b550749f1558c492e1681464b4b1045a5860640114a8c370b4d064705030248ae15954b4b550f464b501a45aa878c48ae15a54a72d92d4
  | 4, 7 => 0x92e0a0346cc969948ad96914a6ac60645a3028349cb520c474e0a06464c16aa4a6b4c8f470d8a05470b4b054015568f392b4b0c47ae16a44a6c96904ab14a8c4
  | 4, 8 => 0x8ae150b470b4783470c9690470b4706470c1686470b5509482b550f46cb500f464b500e48ae1599470b4f0f48ae15a7494c96a04ab1568f4aab478645aa87854
  | 4, 9 => 0xc9690384f5c2d470583014
  | 5, 0 => 0x8ae169906b4e4ad180d69c586b462d28ae16965a6b538c0cb4dc32283d5c2d4e181a808ae0a0e4015568c0c915c375aa940535a807a3864b55165b74dc3228b4e4455a3168c570d8a2c570b55105
  | 5, 1 => 0x22ab187562c25a315c2d547832d78ae169e5010592d5494e4ad4e31403664b502538a506035a71592d32b4e2ad1e3162b65aa862d970c96aa5a6b478c0cb4dc2d4819403864b4f25376b50065
  | 5, 2 => 0xa94dc140cae192d549162b85a8012d37ae192d501562ab189156aa2c31404470b552558ab46065b74e29418a022ad180900385aa87a538ab500f500e192d06915cb8280d40386cb43200ab14a0c4
  | 5, 3 => 0x8ad992d40b4e2b05a315c2d4078328070d8a064a6e19315aa022ad3c3122b85a58928078e16aa400e16960c915c325a7940455a300a3b70b55065a6b550c0cae16aa0c0d62b86ab552d38ae17ad5
  | 5, 4 => 0xb460606915c2d4e3969c55aac62d370b550558ae192d06b15c2d4069405aa6c8a2538ae0a085a7256aa18b4e2b85a4940536450624582c96aa5a71568e18b4e5c570b5403864501a4570d96975
  | 5, 5 => 0x139c2d48915c2d2c1969b25a8032c55aa920c58b09c3628b15c2d2c41674570b4b2d370c98945a6b500c0cb362b85a795c2d40181ad384c96a058b11c2d54a022ad180d22bf70d96ac570b550f5
  | 5, 6 => 0x114a0c069562c35a3162c25a301ad58ab538c5a71591418a029ad181529b864b4b2d38ae169858ae191406b15c362819404570b54a538ae16905012568c06915c14180d69c55ab062c578e16aa5
  | 5, 7 => 0x9ce192d54ae16aa181969b25a80f2c270c96aa5a715c2d3eb15c2e5aa962b860b552d384e0a06570b96aa0cb1568c0c0d405392e0a2538afdc2d5b54e2b228b4dc2d401569c570b532d370d99145
  | 5, 8 => 0xb54d92d4eb4e2ad2c3162bd70b552d364b50035014dc2d1e915c365a6562b85a78ead364b538c570c96a706a016aa181924c55a301ab86cb5386570c96aa0cb4e2b86e5169b85a7832da70b55065
  | 5, 9 => 0x8d15c1406a01c2d54151c325aa8f2dba6c96a058ae16a01cb4e0325a9d40495aa862539ae169d5a715b1418b562ad543140455a386259a6e19145a6e192d48b2a2b85a8162b86c501a808ac168c4
  | 5, 10 => 0xab156ab18a029c4705129b85a6432d392e16835a6c96a01ea029b8283d27455aa862db8ae1b14570c96aa38b1612d543169c55a7462d364b50195b715c2d2ca022ad563122b85a741acc8ae169e5
  | 5, 11 => 0x93156aa18a01c36645129c55a906280ab15c14400e192d2c94d92d543169bb705032b864b550350115c2d2094e2b85a3d62ad4e301ad38b0169d5a6e0a0606ae1b2d54196c4570b522c55aa86065
  | 5, 12 => 0xa7422b828ae1b2d401969c588e0a2b864b550f5a715c141ea0192d407922ad547862d38ae169b5b6e192d54ae16aa2c1969c570b51ad7a6c96a05a6e16a30cb5a2b85a655c325a80f2d4a6b46065
  | 5, 13 => 0x8ae192d2ca022b828092d4570b4b2c55aa86035a709c325ab4e2b85cb569c55eb462d38ae182d5a6e172d0cb15c36283962b85a5862d28ae0a035a71568c10ae192d400d40385a78324170b55065
  | 5, 14 => 0xa711c2d4eb1592d407969b85a9c7adb8ab550c58af9c2d4ea029ad181922ad4078628070b430348ab470c06a022b6283122b86cc8a2808ab4b0c4a725c2d54a022b85a6900325a801a5370c96975
  | 5, 15 => 0xa71e2ad18b6a9b8281962ad40301ad39ac96a050125c2d06915c36625169b8283032c570b4f065a715c141cb4e13864516a385aa832d5a6b46065a6c98ad40b4e2bd70b5674570b4f2b85aa92065
  | 5, 16 => 0xa70592d54b4db325a816b4570b502d38ab4b8c5a6e192d38a0192d543122b85a5c1ad38b0968c58ac96a006ae1b325a9d4053283032558ae16a75a70968c0cb4dc325a79403828181a5370c8a065
  | 5, 17 => 0x8ac16aa18a029b8281522b85a8002c570d969d570c98ad54b4e2b8625169b85aa87a80a724a0c4a72612d18b4dc365a196ad38a506280a71558c4a7263ad18b4e2ad50315eb864b55280b4c96aa4
  | 5, 18 => 0x8d1568c06b4e2ad3c31404570c16a538a506065a6e192d32b4de385aa969b85a5832c570503035a715c2d22a02845705122b85a9c12c570b55125a715bad40b4e2c2283169c95aa062c584e0a035
  | 5, 19 => 0x84e16aa0cb4dc2d3a19404570580a00a6c96994014d68f188024b85aa92d4564b552d9a6c96a05a6e191406b4dc325a3d5c3664b552c582e169650115c2d1c915b2d4e3169b86c5032c564b550c5
  | 5, 20 => 0x29ad18181ac580d96a758ae169e32b4e4c528316dc570b4f2d370b500f5
  | 6, 0 => 0x115c2d547969c570b50196b74e2b85a8180538ae16a45a7160385a9d805ba71568c5014dc325aa940538ab538c50115c2d4e0d69c570c96a760002ac55a312d538ae16a760115c2d541969c570b50036a715c2d4e3180538ab46035
  | 6, 1 => 0x22ad180d005b8ae16aa500029b85a19004570b501e500022b86c5100008ae16964af4e2b85a818000a6c96a04014e2ad5431404570b55035a715c365a9da9c570c96aa6014e9457051405370c96a05a715c2d543180008ae1b2d4
  | 6, 2 => 0x14e2b8281969c570d96a060115c2d543140538b09c145a715c2d4e91a9cd8ae16a06014e2b85a5d400070c96aa4014e2b25a8140538b09c2d500029b8281929c570b539d6014e2ad4031404570b5003500029c970b529c570c96a06
  | 6, 3 => 0x16e9c570514000a6e192d4a715c2d4e5da9c584e16a76014e2b8280d404570d96aa5014e2b85a6569c570b501d6014dc2d4e1969d28ae16aa600022ad5431004570d96a750115c325aa940538ae169e5016a2b85aa969c582e16aa6
  | 6, 4 => 0xa715c2d541980528ae16aa50115c2d5491405370b50065a73a2b85aa9ac538ae16a7600029c55a3100008ae1683400029ad181900538ae192d500029b8645100008ae169e401160b85aa9404570d96a05014dc2d5419404570b55165
  | 6, 5 => 0x14dc325a9d4053931568c50001c2d541929c570b50066014e2b86cb540538ab46065a7161385a818000a714a0c4014e2c25a3140008ae0a034014e2b86451405aa715c14500029c95a3100538ae0a0c5a715c2d4e0d8055a71568c5
  | 6, 6 => 0x13a2b85aa9404584e16aa5014e2b85a7569c570b501e6014e2b86c5140538ae16965
  | 7, 0 => 0x22b85aa929c570b50280a71568c4a715c2d54b4e2b85a9d40538ae0a200a715c2d4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x30f0000030f30300000f0f30300000b0b3030000030320a0000020a20200000a0a10f0000030f00f00000f0f00f0000030f00f0000000f00c0000000c00300000f0f00000000f0f00000000c0c00000000a0a00000000808
  | 1 => 0x8080000080080800000000800000008008000000000070f0000070f70700000f0f707000007077000000070050f0000050f50500000f0f50500000d0d5050000050550400000f0c50000000f0040c0000040c40400000c0c
  | 2 => 0xb0300000b03a0f0000000fa0a00000a0aa0a00000a00a0a00000202a0a00000000a0800000000a0200000a02a0000000a00a0000000800a0000000200a000000000080f0000080f80f0000000080a0000000080800000808
  | 3 => 0xe0c00000a00e0c00000000e0a00000c00e0000000c00c0f00000c0fc0f00000000c0c00000f0fc0c00000c0cc0c00000c00c0c00000000c0800000c00c0000000f00c0000000c0cc0000000c00c0000000000b0b00000303
  | 4 => 0xf0a00000f02f0a00000f00f0800000f08f0800000f00f0800000808f0800000000f0300000f03f0300000303f0300000000f0000000f0ff0000000f00f0000000c00f0000000300f0000000000e0e00000c0ce0c00000e0c
  | 5 => 0xf0f00000f00f0f00000c0cf0f00000c00f0f00000a00f0f00000808f0f00000707f0f00000303f0f0000000ff0f00000000f0c00000f0cf0c00000f00f0c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7fffc7fffff27ff75f5fc7f3fff26f765f0fc7f17d726f665e0bc7c07d706d400104003100020220010400310002022f7fffc7fffff27fff3bf7c1bffff23eff3bf7c1bffff23efd39f7c13fb3f216f921f4003f828212b71b57c1b3fff22e730357c0b3cfd22a7101540033828202300104003100020220010400310002022
  | 1 => 0x80003800000d800080003800000d800080003800000d800080003800000d800f7fffc7fffff27fff7fffc7fffff27fff7efbc7cefff07dd2460806c04c00690f7fffc7fffff27fff7fffc7fffff27fff7fffc7fffff27fff7efbc7cefff07ddb67fc06ffce827bb2460806c04c00690921f4003f828212b921f4003f828212b
  | 2 => 0x6de0bffc07d7ded4db9f7f93fb3ff96f081043831000f822080003800000d800080003800000d800080003800000d800080003800000d800080003800000d800080003800000d800080003800000d800080003800000d800080003800000d800db9f7f93fb3ff96fcb8a0390c302d948080003800000d800081043831000f822
  | 3 => 0x8a0a0380c000d9088a0a0380c000d908080003800000d800080003800000d800db9f7f93fb3ff96fcb8a0390c302d948ba3f7f8bfcfdfbaf9a1f4383f828f92b8a0a0380c000d9088a0a0380c000d908080003800000d8002820038804c0da80181543833828f823080003800000d800080003800000d8006de0bffc07d7ded4
  | 4 => 0x2c6083ec04c0de902c6083ec04c0de902c70c3ef14c0feb22c6083ec04c0de900c50c3e71000fc320c4083e40000dc106de0bffc07d7ded46de0bffc07d7ded44dc083f40302dc503c75ffef3cfdfeb72c6083ec04c0de900c4083e40000dc102c6083ec04c0de900c4083e40000dc109a1f4383f828f92b9a1f4383f828f92b
  | 5 => 0xefea83fcc7c2dfd8dfdfc3f7fb2afd7bcfca83f4c302dd58cfca83f4c302dd58cfdac3f7d302fd7affefbffcefffdfddefeabffcc7d7dfdcdfdffff7fb3ffd7fcfca83f4c302dd58be7fc3effce8ffbbae6a83ecc4c0df988e4a83e4c000dd18
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbf37a73dbe13af64dfff17fff65d3ec7df7f173db6593e469f37073db6112e44bf37a73dbe13af64df7f173db6593e46af25a33db813a364efedb3fff85fb3e7af25a33db813a3642e24a21cb812a1642000a00008028120cfed13fff05d32c7cfc911fb604d328740c810c2404c1083cf491139204932064048100000481002
  | 1 => 0x6048b000084a91222000a0000802812040481000004810020000000000000000bfb7efffffb7effddfff5ffff7fd7edf9fb74ffff7b56edd91934de347a54e992ea4eadef9b6e1fdcfc959fb61ed729f40c858c241ec509b008048c241a44099c1c959e341ed529bc1c959e341ed529b2080e8c249a6c1b940c858c241ec509b
  | 2 => 0xdf7f173db6593e463e36a61cbe12ad64ff7fb73dbe5bbf66f17fb7259e5b9f62bf37a73dbe13af643036a6049e128d603012a4000e028d20df7f173db6593e46d15b152106491e02505a140006481c029113052106010e001012040006000c006e6cb21cb85ab1662024a204981281602024a204981281606048b000084a9122
  | 3 => 0xf15bfd210febdf3a3012ec000fa2cd3870fefec6dffeddfb50da5cc247ec5c9b6eecfadef9fef1ff2024ea0499b2c178efc9f9fb69eff3bf60c8f8c249eed1bb60c8f8c249eed1bb2000e80009a2c13860c8f8c249eed1bbc1c959e341ed529b40c858c241ec509b40c858c241ec509b0000480001a04018bf37a73dbe13af64
  | 4 => 0xfffffffffffffffff1ffffe7dfffdffbf1dbfde34fefdfbbf1dbfde34fefdfbb705afc000feadd3a3012ec000fa2cd38dfff5ffff7fd7edf9f374f3db7b16e5c10364e0497b04c58dfdb5dfb67ed7e9fd1db5de347ed5e9b50da5cc247ec5c9b91134d2107a14e1810124c0007a04c1870fefec6dffeddfbf1dbfde34fefdfbb
  | 5 => 0xf1ffffe7dfffdffb70fefec6dffeddfb70fefec6dffeddfbf17fff259ffbdf7a707efe049ffadd7abfb7efffffb7effdbf37ef3dbfb3ef7c3e36ee1cbfb2ed7c3036ee049fb2cd78f1dbfde34fefdfbbf1dbfde34fefdfbb3012ec000fa2cd38
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6101000000610000000051000000004103000000410000000021050000002103000000210200000021010000002100000000000500000000040000000003000000000200000000010000000000
  | 1 => 0x48100000000e103000000c103000000a105000000a103000000a102000000a101000000a10000000091000000008103000000810200000081010000008100000000610500000061030000006102
  | 2 => 0x1048203000084c2030000848203000080a200000080820000008062000000804200000008d103000008c103000004d103000004c10300000491030000049100000004810500000481030000048102
  | 3 => 0x280c20300028062000002804200000280220300024042000002004200000184c2030001848203000180e203000180c203000180a203000180820100018082000001802203000140c2030001408200
  | 4 => 0x12002205000484c2030004848203000480c203000400e20300038482050003848203000380a20300038082010003808200000380420000038022030003048203000300a2000003006200000284c203
  | 5 => 0x10028043001001808300003440620300340492030024406203002404d20300234022000023005200001400e203001400c203001400a20300134482030013402200001304820300130092000012448200
  | 6 => 0xd501848303910080430054038483031434406303
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 92 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 28 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 92 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 92 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 92 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 92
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
  | 2 => 2
  | 3 => 47
  | 4 => 421
  | 5 => 779
  | 6 => 91
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xd89f206803d3266b
  | 3, 0 => 0xfddd7a09fd636b25efbf3bf6e1c46b19df414da3d147643bcbb6a6eecad508f4c70c9e70c2c8b1efbf0bb151bec6e8adbdd496ddbd45b820b6da5806b209f4ddafebf0e79bd8986d9794abec96ad3f4194c70991914e9d478dd6879c8ba652037a1ae8277398959371be01e96b56c1186832889b5ce1b301552b30be43c7f6e1434abd0b2cd34d52271faa0f2539745f2192658b1f51a28e1be3e6cc19fdb11c1977a37e1334e594123fba0d0a7553a605202571049b8ade03d3266b
  | 4, 0 => 0x20b0a072208961701fb9920d1f1843b41f1270e01ee640801eac0a111e9556591dbf209f1da68a1c1d320e041d30e5d21cac4b3f1be3e6cc1b0e7d331a3aa95e19bd164919a6abc6193b26df18bb119617c56ff116cd52d715992b521480b08313f859a713394f97130bbf9a12a5f4ef112589ea10e65ea41045104b0e793e420e47dc050dddaabe0dc999890d7abcd80cf500fd0c5f62f90c376dda0bd192cc0b71f7200aff3c490ad2bbfb0a7553a60a70b2fd09a6a5d008df684807cffc5707820eb907025f630672ae6905e9c6a704981abf045ed7f703f5f26102e1cf0d027771f802455081022e173201f9593201cabc710191f05f00c133f0006d49e2
  | 4, 1 => 0x4117464940dec6b640b1866c402631663fbf492d3e8c54c93dbd5bb13d04437c3cefaf213cec8f9c3cb727ef3be9911e3bc6a09d3b3555e73b0659ec3962d5a23880c7873869959f375d121d3724ae48368d9e1936835fef3565b058350a03b533f4929c33ced0c232a29bc1320e5cec31c6254d310067e13044f4c03008cc102f95aab72f92ddfa2f4307d72efb52a22ebaffd82e36146e2dc1d74a2d97607e2d89a7512d1aba8f2c2218cb2b83e3cc2b1ddaf729693f0f28a0da9c283492c627e80e822732146b271faa0f270d4236265f52cd25dd7c7725215f332509317d248686ba240972a522eb7c6122c4aed42280c335221b8d1f21491e6f212aafc9
  | 4, 2 => 0x6b9bbeb8682dfe4d67eb2df267c7f95d6643e4ca6634f59864e899d7644d22586347f2bb62f0453c6296f27d61eba9ee60eb0ccf60dacc6e607a8c325f94caae5f84ab1e5ed4a11b5e90bfc45e7dee2c5c81f8335c6c10685b5b7d6c5b119a5f5a2f58a55a02d85759e6b746585f8da658008196572ccf3656a16070562107ee55a2cac55546998654371bcc53b02b9552f7bb2152eeae3751e5ca2750aeafb34f2777634e79b1344e01acd64db4c9384d8a9dc04d0f5b064b5faed749c95c5c49b470dc48ac273347ce3b2c470ca1c7466019bc45dcb6c945d07bcd45c474824526896f44c855e743974ec042fee54842c609bd425b958841f709774144b906
  | 4, 3 => 0x92f82d89922ba88890741928903d83fb900963868d6f4d648d003ccc8bbc916c8ba955f48b7f0c3f8a6af84a8a58cc6c8a567ba489cec24a891d369688e7aeb08892f1fe86ae6789868d2e79860229f484f64ee384ed10a384d6e2c7843a20118434e202843035358419abd6839393a983876e7b8380c177829954cc8269c43d81af673281663a0681279b3480db935d80b31f1c8065317e804348fc802e36a5801a15ff7e38663e7deb1c347b2d149e7a3ac2ce7a147b4779077a94775cb806773d81ba75cfe38a758d0bb574f2736273b6a31672a0633a72522dea71b0df9170b08a796fe2cef96f41a0136f0ba78d6e8d5c046e7020ce6c89eb1e6c390d51
  | 4, 4 => 0xb5f8e070b52ebb9bb3f1a763b3ec2365b3bb5f08b34a1ffcb33759d6b22bbb64b1c1347cb163ea4cb079a1b4b00ae8caae936c04ae2fc0d1ad952733acc0bd3dac6b0eafac46db12abc9c056ab264fe0aa6cd2feaa0c604ca9e38aa6a9bd2e45a9606aeda87ef2d5a83860c6a7e41304a7c52788a7193733a60efe6aa5fddd54a5c008fba519d2e3a4d7a9b6a44eeb3fa3abba65a35881c4a2f308b1a288827ca268b58fa2445199a052caeb9fd289f29f0d5b5f9eb099139dfc22039d4f6c7c9d114db59d04630d9ce4e5949cae55cb9bc1ff059b6936cc99dbc95599166ef997fa3e479775a3b496d902fb96cf67eb96ad3f41957bb7d6951f97e494f664e7
  | 4, 5 => 0xdf397fe2df1d5ed1de472e12dc6376c1dbee915adb8c3cf2db804a8ddb0c514edad97250d9fa1143d96dc357d7dd25dad71c71b2d70f0c7cd6a926add6a20fb7d624d5e1d5cfd886d5aee7cbd5651af8d50948f7d4c4fe52d4a77afbd4999726d32f701dd30126a5d27c8c12d12ebe9dd0ea6063d0965662cf4a325bcf042ab3cb95c79fcb439758cb3dd16bca5d30faca1bc283c94309a9c902f57cc8cb054bc897adf0c813a8bec70c9e70c6fcb080c5e82df7c58eedb4c3911662c2cd960dc168f83ebf8e0cfabebfd98ebe62073bbda03d2abcaf5fd4bc0e117bbbba077abba81f2bbb70f5c2ba27dbcbb886b426b81e9d7fb7cf5799b76eac81b6da5806
  | 4, 6 => 0xfef98daafecca2c6fe9743a9fc7b6a3efbf0f3a9fbd93c33fb0ca171f6e7871cf5f66d13f598398bf226107bf14b46ebefbbcbd7ed62fea5ecb974c2eca24875eba9cb6eeb8fa9ceeaac276ee8c5f1bee8a6ffaee7f6e60ce7c7bfabe7966620e7534393e716cdcde6c6b723e6153593e4e7fea1e4cbdd90e4268143e3c7674fe29151d2e143859ae0e04671e0ab1c22e070e77e
  | 5, 0 => 0x13b5ac331336f24e132aec0f130bbf9a127691cb126ce0d7124b6858124a935d1223579711e72ef011784a3f110a9da810276d1b10107a610f0604450e665ef40e15a34a0df7ddd40df563af0d96f4da0d6197a80d14dba40cdf1f9f0caa54bc0c9cb5fd0c0f2dff0be1936a0b5634900b216a460b04496b0acfdc880abc4dc20a8054da0a5f43a60a568d580a10b76b09e9c9ce09aa730109962932093db0d90905cf1408cdcfaf08cd17f708a9fc6007cffc570769bb780735c6cd06e799ff06b450900695e0be064a29460579ad690519432f051282b304830506044d34320443b3fb03daa67c0266fe8201e5c06301e5961d003d4efa003a448a00216135
  | 5, 1 => 0x2b3bac702b2caf8829b31bd129a980c129741ea82855d0ac284ad69c27efa0c727b8147027a622bb27513854273dee9c2726e24527216b72270d423626e846c525efa855259bac5f258484222562fa0f2505716e24738fb0240a20d523e2532d2380ce30221b8d1f2186a3a4213f86e820f8a6902007815b1fac2b701f4419e01f1843b41e96aa421e62ab011e19ffc11dfc8e1a1db72bc21d47d19c1d3fc4721ce4c9a41c79d1b91b8f2f7e1ab2577f19eed19b1970f5ea195f53ee18dc42ca18c4dc0b184e0f5b17c7297917a9822c171438e7166e847d166a35c516225aba162096ac15f447af15ad7553148ebd59148cf027148c2a9f146a2af01401b40a
  | 5, 2 => 0x3e117b7b3ce057a93c57e27c3bd2b0b83bc495ad3b7a6c523af14d243aa73f233a9f405e3a9c12b93a2cae00398e9fc8390ae3f838c643b6389a21d13869959f37a86a18370d854b36dbee4236d5dac9368ff0c336835fef3668cce936002ba635cd218735c59438359138e23549c29334f5b89234d6a13a3482e2f134670bc8341632ed33f4929c33e678aa333ef9e93325d320324c2f47322d81c431e7743530ea2b2f30cbd1f7309c5354307c8d9b3079a27c306b7e6630604cc32feb668b2fe6704b2fd185372f92ddfa2f2a56992f22ceaf2e524c702e4d44d22e4958592e003a9b2d65ac522d4785c32c3c61cc2bf087cf2bd537842bab5eb82b87f324
  | 5, 3 => 0x555fa0ae5522e451550dc4585508a8e554d18a835460922b54429f0f53fa517f5366faba52df619e526825d05256c0fa52250493516df9ef51441c8c4e6aeeb04e4b0e984e21eac54dd59dd54db4c9384d6b47e14d521d1a4d45e4874cfc551d4c77250b4c48c3134c0582b44bc025074b5faed74aa9706f4a90ef5b4a6a03b74a63fe0349b470dc48736c064710bfd046f0b402467ac5ec465703f5461172ac459547ae456810c34526896f44e51af844cc815644c4d846446f2ce244165b7c4398e2124381db1342e501a04291c05f42891f2d4241fb3a41c1bf4e418ee0504166389e4140f2b2411e380c40afcf8b3fdacc3f3e7283583e4322d23e360570
  | 5, 4 => 0x691eedf7688900a168362bda67eb83a467eb2df267e6c9d566ebf0a666d99e886600942565c5899965a3f1d364aad7dc649cb12a6477f88a6408d773634476c3630d6797630b47ab62e5c88f629c02bb62911820625e824b622e6c02621592d861eb7fa361b24b14615373f3612511fb61174b4c60b5cd0b608ef4ab60503bc95f5191de5f4096bd5ef397155e78d4f95e5246185e1db02e5dbf662f5cfcecff5cf9c7185c7fed435c0e71615ba42aa75aedc1945ab78a895aa435875a8650ec5a445fab59e6b74659e3fb3a59d6c95659c5e72958d154d9582522dc5807dae557a54534574b4859572ccf3656b7e9cf566b2f385655956755c5fd1a55b91caa
  | 5, 5 => 0x7d3056f77d127ac27cef8a417cc8a7ac7cc27d587b933f057b039cff7aa1d8817a9daaaf791d674f78eb8ccf7835985177e9cccb77c21777777341657748f54976e830cc768154b075c54a3d75c4007b75a2fcc374ef2901749b1f00747728ef7431d4cc7414d48773ba5f47730f46e272b0ea8c72a2d37072827d6972401906716e02ec7156a4c471310364712a4369712146e871014cdc71005f19704c4d33702d475e6fb4c1ef6f6f2d386f6d6a396f6811696f379db76f1c94ae6f10616f6ef2b6f66ec8aa306e74363c6e7020ce6e25717f6d608b476ce2a5b96c47e3126c47dc2d6bd74a306b7408586b507a0a6abf4bda6ab73eb069dee1f169cdfd07
  | 5, 6 => 0x96115cb395f4753995ef0f399517a3499508300894db9cb893e95b5892697184925628cd9255c39d922b2a0b91d35d889199df8b90b7b1c1908cdc1b8fdfebe78f97cff08f5583148f3bb4428eddb2dc8eac5c418e353ed48d6621cc8cb3b2fa8c4f09248bc47fb48b7fec1c8a4f0a8588bebc248872526187a9c331877f2258863b4f9585cd0b8e85aabe1485aa6d12859934fd85615338855808c0839393a983914af1834c6fb683464f498342666b833e4880829954cc824b672e81ff1f42812431fa812123cf810bad6f805057407ffbee537fa9bed87f9b9ac27f938d987f168ca77f0d0c707f0cf6c87efd0cd67e69c2a47e5a72f57dbf45677d386b6e
  | 5, 7 => 0xa7e41304a7cf0a7fa7b64807a77fbdb1a648cf17a6044c27a5f1b4eea45f8ce5a45f893fa44eeb3fa41ecf35a401a6dfa3fa8eb5a3ba01c4a3aa2e5ea38534c5a2b0ae19a2802aeba239009ba21b712fa21a90c9a186dd56a152d2c9a14e38bea10cd7eba0960921a0345b199fea89e29fce3b389f68030e9f584d229eababa29dd9551f9d8633ed9d6a46289d5207219d4f6c7c9ce4e5949c80bea69bf31f6f9bc1ff059bb4d55c9ba52c089ba4540a9b87082b9ae468969ae2460d9add72a79ab5d0c79a8bf30f9a23159c99dbc955998e696699813cbe988f4e35987be1d29873770c9853f4cc97e0d37397ca4a1497bdd3bd9767c24396db6e2a96d2b15e
  | 5, 8 => 0xbe623a87be02ad9dbdf7f3cdbdaf0343bda03d2abd0cfc4fbc0e117bbbd42d0fbba81f2bbb9fc02cbb8c3166bb45730dbb251dffbaa424b4ba806a1eba0c2d41b9e75b0cb90efe4db8ff5de5b8e9fd2bb8c34ee3b8bdef04b801255cb79b0875b755a61db702c347b5725809b552e8aab4f5a5f5b4aa8a20b3cccd86b39e0fd8b35ddac2b34a1ffcb30f7045b23af433b22e5609b1c1347cb1c05956b11b9bffb110a367b0be9aafb080a2f2b079a1b4b02a54e6afcf8e71afbf1107af67b3d7af4befaeaf2a870aae6a2687ad6bdefbac7fd74aac2d095bac1eee50abc9c056aa46d3aba961dbe1a9447d28a91ba4e5a8ff6ce3a8ce8f12a89ad51aa82f04c7
  | 5, 9 => 0xd381b623d2f5f96dd2b62a51d28706a9d27c8c12d2014b1ed0ea6063d08b25fad02e6b1ed01ba0e7d00bafb9cf80739ccf4a325bcf328ea5cf29eaa0ce17b540cde99406cdb4ad48cdb19c1ccd4a5c50ccef61c3ccc2675fcc3fe512cb93e1eeca5d30faca40d98eca3121f9c9d1f4ddc967b6efc90c8c9fc8ae240cc83b1547c81ba92bc7e41c8bc7611884c7204444c6f866d9c6f07a50c6c587dbc6a8e998c6a44edcc635737bc60e9b07c5318b27c52e58b6c4af72a6c3482306c31a7701c2b1a848c26cf6d0c1b299c5c1568ecbc1095843c10799f2c0c99868c0b113ddc0a60f3ec086c120c0717954c02dd4f6bfd74fc2bf3a26babf364298bf32da7e
  | 5, 10 => 0xe8e9e396e8a6fb19e873f580e855a749e81c701ae7abd1e6e7895647e7534393e69577dce6363a6ae6111543e5d1d3f7e5249195e4b65c4ee3febd01e34e8b26e34774cae29151d2e1d460f3e1c85b8fe17b9f8be173f4dde062c19ee0194047dfee3214dfe973dcdfbcf877df7eecf4de5c0665de0dcf38ddd6c00cdcf1ac45dcc3c806dca37532dbb10a08db7f2580dabd3f82d97f26e1d979469ad970cc87d9675e4bd890247cd8191363d7f95b3ad7f6c5e9d7e71aebd7c64574d7b82a69d7a26ebdd795e0f9d7928909d74b50a8d73c0705d6ffb9abd68ee8add65467c6d5ad05a9d571e714d5631008d50db820d4d89cfbd4193258d3b72e0cd3827bab
  | 5, 11 => 0xfd9a42e3fd4708affc9bfb57fc884d16fc2f927bfbe31238fbd505e4fa25d08cf9c6654bf91b8eecf8f95fb4f8f94172f8df1118f899f86ef87381fff84de09ff6bbb4f0f660eaf4f65cc888f637f467f62d3eaaf62862cef600bebdf5e4275cf5ca5e12f563eee9f513b262f4c5c2c4f49b12fbf3c543b2f3b4e544f38c8af0f358335df2ea1e20f2b30ef4f29732d2f25ec3f4f241aa18f116b101f0c794cff07e551af05b7468f056642aefede63beee15f1feea72340ee981f6aee63c7b6ee31660cedbfa82ced3a0c19ec17258aec104613eb31b31beb233bcbeacac308ea7e1a64ea1484f2e9e5ed23e9aea015e9a3ec10e96f8bf7e950d129e9397943
  | 5, 12 => 0xffff8ab3ff256522ff2325e2fefedc67fef0d3dafe75d78efe6feb35fe3b2b85fe2200befe09b95bfdcc38c1
  | 6, 0 => 0xbc3c9433b9e75b0cb93bdbcdb4f5a5f5b1a546b7b132255eac2d095ba8ce6085a82f04c7a60504e5a401a6dfa21a90c9a1723e6d9c811cef9c7042089bc1ff059a7583e58e906e7c8d6621cc88bebc24859934fd85289c1b84bb8a97821002857b4e0e567b039cff768154b074f57c92733cda747317391470f6971f6bfa9eb262e5c88f62752a5b61101c4d5f9c80355ec3c6bc5ab78a8954429f0f4f517d914ee28acd4dd33e604d45e487456810c343eabc3d43046dbc42e501a03ef907263e7a4c833cbd798e3ba8a7e83869959f36dbee42366918a1323265f82a310c4c29acca34216ab5df20bb0d631ecaff54126ce0d70f9c962e082f7a4100216135
  | 6, 1 => 0xfed4e615fe15c82bfac546c8f8842b4cf55ea425f23c99daf14aad25f08d58f0eac90c27e9397943e1ff75f7df71d8e5da84bb02da1aea53d954dec2d74945b8d5ee5b82d214a0cecf9ae2f8c81ba92bc26cf6d0c1b299c5c1205c6ac0316938bf7111f6bf16ecb9bd0b53af
  | 7, 0 => 0xf14aad25b1a546b74f517d911ecaff54
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1a62
  | 3, 0 => 0x17afe39529a62c57ca148f3e3e28f7e54ac0d23949450a62bf8b134bf1e1146852fe06966fdfc38b114
  | 4, 0 => 0x29249a554ec9100a1e059b250a1426562bb44049c132500b41ee9d0828ec38b28f452920569a2288a0dd5718a0fb3149597b65dd83212306
  | 4, 1 => 0x1ea43842410a1316007bb1648751240e28e046de945cf60b328aca4c30bcc90a218cbba2b2c45741ca220ef4a542861d14a23a1008ae0a3d
  | 4, 2 => 0x7455dac8c114d8165034fa0a4514442ec920cce38b054e10f3800cac2838a1a7468a0a0e18cc32a89e02b22ce3d28add8ab6068be8565637
  | 4, 3 => 0x56522c2a6d0a3b28505bd2b66093a2ee2a28a2c781754ccd2332aed928a83951ecec9482ea8d344e8a192a89559b51e2cd281c388b0d9512
  | 4, 4 => 0x1f14a148c61ec25a718291e8ac95262ab062a659947b4c24b523a13e33088392849d041f647147a3cc570e050d16270707b365d222852cc1
  | 4, 5 => 0xa64a786521a2d92860a3b29442428f7008e8b64a22081991488aaabe26ec25b5800a198cf51070f4e7baa33d9a22260f35165241408e8022
  | 4, 6 => 0x530140a071f647d32938a5974eec59336045194a4a3f28e8a084506c98a2edf00
  | 5, 0 => 0x2a29101149009f3e2c5ac02503041c1c8012a1410b0240a140010300441820708640983004c05024c90f162cf930e381102460808162c900
  | 5, 1 => 0x2428985285071328b03003e4808b0004208262c686080458a0c2c3044a5c098162c9971c089901c0440500180180204c00162c5a30250107
  | 5, 2 => 0x1c6030717650050c040230004c832a00314046c31326110185460714164c087080409844505882a4c0071c6458446043941c18a000e04953
  | 5, 3 => 0x261010b0c04d870204518024c0232854c8b1c2c4824e380991c4c1123e14a00302c09808040980264584a63c323021ac81264c7180218b86
  | 5, 4 => 0x1c0409802082180418c131608a01203809016105a20814f8e16407020c04098265cc14041a99330002010e14207263890b0a4000b140059a
  | 5, 5 => 0x1c28986163cf061670323002030402186863e6150b3000b8e0860a1010387001450c00a6480a0002c31c0c182062860813284c59a265c215
  | 5, 6 => 0x325020b2e2c506041c981242ca18025001316543052a1d5005050f9804502012c00301241858ea6049852616c8b02089971c091903210218
  | 5, 7 => 0x300498b1c503003004e06044ca801c1002a0060095280471330545862a2c0010a842950020081242c380000298e01647150e4c9841600522
  | 5, 8 => 0xa600995227cf04161800b1c856184c28001400878e1c14395226058404147a3102cb84034c381167c7061c1428b0e040931e18c13002c29d
  | 5, 9 => 0x286001a0c04c00041410b045009316380150808693025008604649860c50085b22c098023c2820c1d51f26300950e009d92638b93083c20b
  | 5, 10 => 0x3018593021870e084021302509000860210240458e0c140a230941100808002040080b162c6933e68a0b0364580261038408887070240701
  | 5, 11 => 0xa7c5881c2ecac04049841e6030630180942434205294cc0a0a2c300024c42c0a20a0004207141c38104b2041232480101302c010160071d
  | 5, 12 => 0x200801c2c9861c2c595
  | 6, 0 => 0x8040010000080001430004000800000302000030400143000000280040000208001000410001020008100040030c000000a000000200000
  | 6, 1 => 0x10a0000000140000210000000810002000810204000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_168 roots_168 6 s ws hint
  | 1 => checkCutEntry dom_370 roots_370 5 s ws hint
  | 2 => checkCutEntry dom_474 roots_474 5 s ws hint
  | 3 => checkCutEntry dom_489 roots_489 7 s ws hint
  | 4 => checkCutEntry dom_493 roots_493 4 s ws hint
  | 5 => checkCutEntry dom_497 roots_497 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_498 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_168 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_370 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_474 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_489 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_493 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_497 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_498 goalM u ys) : RunD dom_498 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_498 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 147 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 147 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split (range_split z4_72 z4_96) (range_split z4_120 z4_144)))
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_312 : ∀ i, 312 ≤ i → i < 326 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 312 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 326 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144))) (range_split (range_split z5_168 (range_split z5_192 z5_216)) (range_split (range_split z5_240 z5_264) (range_split z5_288 z5_312))))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 102 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 102 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96)))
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
def RootG (s : Nat) := ((roots_498.map (· &&& dom_498)).sublists.all
  (rootCheck dom_498 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_498 roots_498 goal_498 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_498

theorem low_498 : Lower dom_498 roots_498 goal_498 8 := S_498.noCircuit

def dom_501 : Nat := 0xf0f00000f0f0000
def goal_501 : Nat := 0x40000000e020000
def roots_501 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_501 : Lower dom_501 roots_501 goal_501 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_175

def dom_505 : Nat := 0xf0f0000
def goal_505 : Nat := 0xe020000
def roots_505 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_505
def pairsG : List (Nat × Nat) := [(24, 26), (16, 17), (19, 27), (24, 25), (18, 26), (19, 17), (18, 27), (16, 26), (16, 25), (24, 27), (24, 17), (19, 26), (19, 25), (18, 17), (16, 27), (18, 25)]
def r1sG : List Nat := [0x18, 0x10, 0x13, 0x18, 0x12, 0x13, 0x12, 0x10, 0x10, 0x18, 0x18, 0x13, 0x13, 0x12, 0x10, 0x12]
def r2sG : List Nat := [0x1a, 0x11, 0x1b, 0x19, 0x1a, 0x11, 0x1b, 0x1a, 0x19, 0x1b, 0x11, 0x1a, 0x19, 0x11, 0x1b, 0x19]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313111111]
def goalM : Nat := goal_505 &&& dom_505
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe01ba45fc9f7cbb4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000c0c0000a0a00005050000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x609b8741824e7db
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbdd4ad5f76e0891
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_505 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_505 goalM u ys) : RunD dom_505 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_505 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_505.map (· &&& dom_505)).sublists.all
  (rootCheck dom_505 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_505 roots_505 goal_505 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_505

theorem low_505 : Lower dom_505 roots_505 goal_505 4 := S_505.noCircuit

def dom_509 : Nat := 0xf0f00000f0f0000
def goal_509 : Nat := 0x40000000e020000
def roots_509 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_509
def pairsG : List (Nat × Nat) := [(24, 26), (56, 58), (16, 17), (19, 27), (24, 25), (18, 26), (50, 58), (49, 17), (59, 27), (57, 25), (19, 17), (59, 58), (24, 58), (18, 27), (16, 26), (48, 58), (16, 25), (18, 58), (24, 27), (56, 26), (57, 58), (48, 17), (24, 17), (51, 27), (56, 25), (49, 25), (19, 26), (50, 26), (51, 58), (19, 25), (57, 27), (18, 17), (57, 17), (59, 25), (51, 17), (59, 26), (16, 58), (16, 27), (49, 58), (50, 27), (48, 26), (48, 25), (19, 58), (18, 25), (56, 27), (49, 27), (56, 17), (57, 26), (51, 25), (50, 17), (51, 26), (59, 17), (48, 27), (49, 26), (50, 25)]
def r1sG : List Nat := [0x18, 0x38, 0x10, 0x13, 0x18, 0x12, 0x32, 0x31, 0x3b, 0x39, 0x13, 0x3b, 0x18, 0x12, 0x10, 0x30, 0x10, 0x12, 0x18, 0x38, 0x39, 0x30, 0x18, 0x33, 0x38, 0x31, 0x13, 0x32, 0x33, 0x13, 0x39, 0x12, 0x39, 0x3b, 0x33, 0x3b, 0x10, 0x10, 0x31, 0x32, 0x30, 0x30, 0x13, 0x12, 0x38, 0x31, 0x38, 0x39, 0x33, 0x32, 0x33, 0x3b, 0x30, 0x31, 0x32]
def r2sG : List Nat := [0x1a, 0x3a, 0x11, 0x1b, 0x19, 0x1a, 0x3a, 0x11, 0x1b, 0x19, 0x11, 0x3a, 0x3a, 0x1b, 0x1a, 0x3a, 0x19, 0x3a, 0x1b, 0x1a, 0x3a, 0x11, 0x11, 0x1b, 0x19, 0x19, 0x1a, 0x1a, 0x3a, 0x19, 0x1b, 0x11, 0x11, 0x19, 0x11, 0x1a, 0x3a, 0x1b, 0x3a, 0x1b, 0x1a, 0x19, 0x3a, 0x19, 0x1b, 0x1b, 0x11, 0x1a, 0x19, 0x11, 0x1a, 0x11, 0x1b, 0x1a, 0x19]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x131313111111, 0x313131111111, 0x333333111111]
def goalM : Nat := goal_509 &&& dom_509
def NN : Nat → Nat
  | 3 => 2
  | 4 => 57
  | 5 => 42
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7adb9e7337b0cde0
  | 4, 0 => 0xff09184ffc6e116df97a7eb9f9164dbcea76d052e4b6d12ed9fe0cf0d6e1b4cbd5d0658fcd0f5e9bccf7cb25cb5e8f86cb49adeec8c388a4c22f5268bef5eb9db64fae26b626a028b41fe6e0b25dfa71a4fc1d93a1e479b29f4972d09dcbb2749ac2e3c49490ae928e868da98e4f5e2b8d3e0eef82c5157479f445ac7661a7887388e88172fd8b3e715579056cf09c13697b824a5c75407f5adc04e0585e541655395bd44e7360f741db6fcb3bcc38943946134a347992ed32b1dd0e3161ef0c2d4927ce2a5daf3626a92ace240e23ec0fcbfd760b456e6a03065ddb027b009800d2ee5f
  | 5, 0 => 0xf9164dbcf72fddbbf227c8c7ec26332fea76d052e888305ee7dbc970e204eb17de406600d97ae526d1763b3dcd12413dcae279f7ca4b86ebc7468a33c4e30b39c06ef981bce3f340b8a70cc9b31873339dcbb2748893c31686ad531581a53e2179f445ac74519ca06bfbeeeb6305171c60f3b0975da207a5585e5416528775bd4c61689a49fd6fcc3dccd4cf3d94cbe33b65049d2d4927ce268e908d239afdd91891534d03cf11fa
  | 6, 0 => 0xbce3f3408b142fb74c61689a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x38c41c18a3
  | 4, 0 => 0xdc18b4e59644db8c54d98834db1684b38c047316a4dd9644dddc64730c1472c614728c34ddcc44eed8b4dbdcb4dda2b4
  | 4, 1 => 0x718614e398b4b49464cb9464b38e64db98b4db8c24eed864dbdc64dda264e38c34b2c814dd5cb4db1644db8c34b28c44
  | 4, 2 => 0xe59c94dd5c64db0c44db9654dac834b39604dc1864b41ca4731614e59ca4e58c44db106473146472d434dd8c44ddd644
  | 4, 3 => 0xe39864e39634e59c84b38c14db9864b2d444b18814dda464de5c64
  | 5, 0 => 0xdd96622eece30541cb3969bc59c6506dc61a6ece61941bb3969bb38c45dd9cd32eed071979bb38ca0dd9644db9661aeece4197769b90a0b396a4
  | 5, 1 => 0x72ce326ed072d79bb396bedd9c65b39660aeed47197767186a0dd9c64db98b32eece5a141bb18880b39614dd9cb4af77672d41b731680b39464
  | 5, 2 => 0x1671829bb39265eeece32eed372541b730c9bd59c6506dcb1a6ece62d776728cbbb39645
  | 6, 0 => 0x37671937672cca0dd9cb4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xd0000000d000000c0c00000c0c0000c0c000000000000c0000000c000000a0a00000a0a0000a0a000000000000a0000000a00000080800000808000050500000f0f000050500000505000030f0000030f000030300000303000000f0000000f000000c0000000c000000000000f0f000000000000a0a0000
  | 1 => 0xf0f00000f000000f0f00000c0c0000f0f000005050000f0f000000000000f0c00000f0c0000f0a00000f000000f0500000f050000f0300000f030000f0000000f000000f0000000c000000f00000000000000e0e00000e0e0000e0e00000c0c0000e0c00000e0c0000d0d00000d0d0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x10a014029832273c323af208b5a2780470c4004a008000a000009005b489eed201f10b6813d4a402e0044005a00805800d040e34800d08a4bf615adfe8ff496ec225bfc1dfbfffafffffb7fb0f371437dd297ee5fe97d47c9d91c3212f20891a0006185223ba1e80040024000408
  | 1 => 0x1ffcf3d6ff26f4ffffe7ffdd57f57ffbffdbfffbf7ffe79eb77117853f723ff778fded6f827a9ee0dc9dadbbbc97ffb7771e6f686fbb72e23402d05706c4c46805a08c058108d00b41180b02df599ffd245fd1beb33ffa48bfa27c647fe4917b45f5fbebdeffd7f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x696bf0b93df2d6d2d7e1727be5ac0022808094c2134b5f85c9ef96bb6f54fc7ca4f380000000000000289d5131c2918c1030a040842108fffffffffffffe921560706b618e5a503d1b0834a4b4a07a361069414800b00c0090800000000000003ffdd7f7f6b3dedb7aa7e3e5279c
  | 1 => 0x1d6ffe9fe7fededa5afc2e4f7cb5a485581c1ad8630008a020253085d6ffe9fe7fedefadffd3fcffdbdf5bffa7f9ffb7bffffffffffffffd6ffe9fe7fededa5afc2e4f7cb580045010129842fffffffffffffed2d7e1727be5afadffd3fcffdbdb4b5f85c9ef96b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
  | 4 => 16
  | 5 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe7dbc970d1763b3dbce3f340b9db24908893c31674519ca06947f21460f3b0974c61689a41ab2efa1e9f33ab1dccd3851cbb844912428ace05df1ce203cf11fa
  | 5, 0 => 0xfb492374f2828c76f08d0fd1ed1f7cffd83d2825cd922ca0cd4a4a29c75f26539fa677b49884c7e48b142fb7800a852b7805a5b86dbddb5a6bcbae1a5d0fa1fa59c8fc45546080934fec6edb48bfb2cb4281d9173a8fd26c37e1b0f90907528a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x41c083f4
  | 5, 0 => 0x310c00707400
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_175 roots_175 4 s ws hint
  | 1 => checkCutEntry dom_482 roots_482 4 s ws hint
  | 2 => checkCutEntry dom_501 roots_501 5 s ws hint
  | 3 => checkCutEntry dom_505 roots_505 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_509 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_175 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_482 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_501 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_505 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_509 goalM u ys) : RunD dom_509 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_509 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 57 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 57 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 42 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 42 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_509.map (· &&& dom_509)).sublists.all
  (rootCheck dom_509 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_509 roots_509 goal_509 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_509

theorem low_509 : Lower dom_509 roots_509 goal_509 7 := S_509.noCircuit

def dom_517 : Nat := 0xf0f0f0f00000000
def goal_517 : Nat := 0x400060a00000000
def roots_517 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_517 : Lower dom_517 roots_517 goal_517 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c00000000, 40, 42)] (by decide +kernel) (by decide +kernel) low_380

def dom_518 : Nat := 0xf0f0f0f0f0f0f0f
def goal_518 : Nat := 0x400060a0e020e02
def roots_518 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_518
def pairsG : List (Nat × Nat) := [(2, 10), (24, 26), (56, 58), (3, 11), (0, 1), (16, 17), (34, 42), (19, 27), (24, 25), (40, 42), (3, 35), (32, 33), (8, 10), (34, 35), (18, 26), (50, 58), (8, 9), (40, 41), (43, 41), (49, 17), (59, 27), (43, 11), (3, 1), (43, 42), (57, 25), (19, 17), (49, 33), (57, 41), (59, 58), (51, 35), (43, 35), (0, 9), (24, 58), (32, 35), (18, 27), (8, 26), (40, 58), (0, 10), (16, 26), (48, 58), (2, 11), (0, 33), (3, 27), (16, 25), (2, 42), (8, 25), (8, 11), (8, 42), (32, 42), (32, 41), (18, 58), (0, 17), (8, 41), (24, 27), (2, 26), (34, 58), (2, 35), (56, 26), (3, 33), (2, 1), (57, 58), (18, 10), (48, 17), (24, 17), (34, 10), (49, 35), (51, 27), (43, 27), (19, 11), (34, 33), (50, 42), (56, 25), (3, 9), (3, 10), (49, 25), (40, 33), (19, 35), (19, 26), (48, 33), (56, 42), (3, 17), (8, 1), (50, 26), (50, 35), (51, 58), (16, 1), (49, 41), (24, 10), (32, 1), (40, 9), (19, 25), (43, 58), (40, 10), (57, 27), (18, 17), (24, 9), (56, 41), (59, 41), (43, 10), (57, 17), (43, 9), (59, 11), (43, 33), (19, 1), (51, 33), (59, 42), (59, 25), (57, 33), (49, 1), (51, 17), (57, 9), (59, 35), (59, 26), (32, 58), (8, 58), (16, 58), (0, 41), (2, 27), (0, 42), (0, 11), (0, 25), (0, 26), (0, 35), (2, 58), (16, 27), (8, 27), (49, 58), (3, 42)]
def r1sG : List Nat := [0x2, 0x18, 0x38, 0x3, 0x0, 0x10, 0x22, 0x13, 0x18, 0x28, 0x3, 0x20, 0x8, 0x22, 0x12, 0x32, 0x8, 0x28, 0x2b, 0x31, 0x3b, 0x2b, 0x3, 0x2b, 0x39, 0x13, 0x31, 0x39, 0x3b, 0x33, 0x2b, 0x0, 0x18, 0x20, 0x12, 0x8, 0x28, 0x0, 0x10, 0x30, 0x2, 0x0, 0x3, 0x10, 0x2, 0x8, 0x8, 0x8, 0x20, 0x20, 0x12, 0x0, 0x8, 0x18, 0x2, 0x22, 0x2, 0x38, 0x3, 0x2, 0x39, 0x12, 0x30, 0x18, 0x22, 0x31, 0x33, 0x2b, 0x13, 0x22, 0x32, 0x38, 0x3, 0x3, 0x31, 0x28, 0x13, 0x13, 0x30, 0x38, 0x3, 0x8, 0x32, 0x32, 0x33, 0x10, 0x31, 0x18, 0x20, 0x28, 0x13, 0x2b, 0x28, 0x39, 0x12, 0x18, 0x38, 0x3b, 0x2b, 0x39, 0x2b, 0x3b, 0x2b, 0x13, 0x33, 0x3b, 0x3b, 0x39, 0x31, 0x33, 0x39, 0x3b, 0x3b, 0x20, 0x8, 0x10, 0x0, 0x2, 0x0, 0x0, 0x0, 0x0, 0x0, 0x2, 0x10, 0x8, 0x31, 0x3]
def r2sG : List Nat := [0xa, 0x1a, 0x3a, 0xb, 0x1, 0x11, 0x2a, 0x1b, 0x19, 0x2a, 0x23, 0x21, 0xa, 0x23, 0x1a, 0x3a, 0x9, 0x29, 0x29, 0x11, 0x1b, 0xb, 0x1, 0x2a, 0x19, 0x11, 0x21, 0x29, 0x3a, 0x23, 0x23, 0x9, 0x3a, 0x23, 0x1b, 0x1a, 0x3a, 0xa, 0x1a, 0x3a, 0xb, 0x21, 0x1b, 0x19, 0x2a, 0x19, 0xb, 0x2a, 0x2a, 0x29, 0x3a, 0x11, 0x29, 0x1b, 0x1a, 0x3a, 0x23, 0x1a, 0x21, 0x1, 0x3a, 0xa, 0x11, 0x11, 0xa, 0x23, 0x1b, 0x1b, 0xb, 0x21, 0x2a, 0x19, 0x9, 0xa, 0x19, 0x21, 0x23, 0x1a, 0x21, 0x2a, 0x11, 0x1, 0x1a, 0x23, 0x3a, 0x1, 0x29, 0xa, 0x1, 0x9, 0x19, 0x3a, 0xa, 0x1b, 0x11, 0x9, 0x29, 0x29, 0xa, 0x11, 0x9, 0xb, 0x21, 0x1, 0x21, 0x2a, 0x19, 0x21, 0x1, 0x11, 0x9, 0x23, 0x1a, 0x3a, 0x3a, 0x3a, 0x29, 0x1b, 0x2a, 0xb, 0x19, 0x1a, 0x23, 0x3a, 0x1b, 0x1b, 0x3a, 0x2a]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x131313010101, 0x2b2b2b010101]
def goalM : Nat := goal_518 &&& dom_518
def NN : Nat → Nat
  | 4 => 2
  | 5 => 28
  | 6 => 70
  | 7 => 55
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf81ab846799de123
  | 5, 0 => 0xfe469a86fe0663f2f8de67dfe1bc8f17d7c2a213d19d2a09d12fcb27ca2ba445c6124d49b7999c1bacd8de6a96af34d48e2487018bbbf8838a82ccbc7e01f70878a80af460af312d6039663a5d20fb115615816a4d932f764b70a64748359122458bb3b1277a856c1382dfff111a5181
  | 6, 0 => 0xde27e1b1db0f7688d947eb6cd7024a1fd4581103d1d207a6d10b3c8ec3e64868c007faf2bcb5ec5fb82c25a0b1994eb4b0b4f92cabf801fdabf573d7a6739f0ba659224fa483b5189e7d4cfd99adaf00952c7fa09462ba9d901e14b38f9933608b155641893f709389065c7484efde377ee1329e7b5424d779afb1d2748ec37a7456b7067414ed8673ec282171d3dc80717298307141ef056aec50495fac23e45c5cebf757d04e924ab897bc487f33ce456653f042595e094023f46c3d8a7e9e3807d4253550885e3511f470324a52392699a8ff25f5373e245c96bf23dc654323af95f12367cd801f30f475192975a314f78c5e1073af3f10021b3900e5e3a4
  | 6, 1 => 0xfe7b7823fd6244fefc599b3bf982d9a0f94a811ff3bbadbc
  | 7, 0 => 0xf0dd32ccef6113a7ed2719abe864a89ee59d0667e3c4be77ddc13115d9ec5d2dceac30c8cc7c29d1cbc21dbac84a408cc6d05b76c62be9b5c354cf67c13bfd6cbf67a6ecbb78fa15b960281ab861033db1596aedb038cdb0a15648f79d1f6fec9b069df192e607d58e622ab68dd35571797e9de37738fc96748c7dac6b7ed9ce603ead695f4ab62b5862d817540a89c651d0012b4ed5eb084c2eb4744c2c264e4370c8e142ebe78e385ec8e536b7c3eb34996d142dd52a4b27a96b342767a1b426ce869c252690ae1f65d2121a053ebc15ba0beb0fb40f7e0b2302c0
  | 8, 0 => 0xff8168a2ebb17d13b5f0be629d544d899113e5437a230fa46ecbae436cb2dc48638b81de5bafac8c4638bc033d5622630bb58c45
  | 9, 0 => 0xf0260ba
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
  | 4, 0 => 0x90f1c6491c3474
  | 5, 0 => 0x4901c3055240e1c159984050567616490595230705676124015aa53c71966407181595c40a056a9d240759501c6016971340159a040705644901c1540718305503871815
  | 5, 1 => 0x9502c7056530718159a0610056a95c347599240705684901c1599840b05645901c65952407016540714159101c6056a6124025
  | 6, 0 => 0xaa589845069a37184016baa9524076aa55901c6695c4901c160258101c15aa56174906aa581a407695c4091c16aea9501c66958407181695c6901c16aa54071816026610181595c5901c1602a9d84905
  | 6, 1 => 0xaa57174076b2a9524076aa5612409602aa1240759596101816aa561549060256101415aa56164056aa8612401602a9501c55aa57184046aa57dc61069585901816aa5610141695d61240160254071815
  | 6, 2 => 0xaa561640b6b25616490602a9502c750257134015aa57dc40769607101c1695d7101c16aa54901c160266124015aa579c4076aa56102c16028612401599c610181695c6134016aa86164906aa57185506
  | 6, 3 => 0x2a95c3c750267101c15025818401595c610241695c615401602daa849059585524016aa57102476958592401699c6101c160254901c150256102c15aa5818401695c40718169617184016aa57184086
  | 6, 4 => 0x2daa540b5aa58101c16025614401599c6124016aa56102466aa581e4076
  | 7, 0 => 0x2a961718418095d718401602a9584900580baa95c4076aa571840605c0aa581c4076aa571840719c0aa57185d0602caa56124180b6a95c4906000aa86124140b6a9584066baa95c6101dc09637184016aa571859141c002a9584055
  | 7, 1 => 0x2571840705aa95c698407702a95c40705800267184015b6a95c61019c002a960610502a95c61025aa95c6101c170009584900540aa56164906025718406058002a9524075aa571859019c002a95840b5aa589c61641c0aa57101c66
  | 7, 2 => 0x2571849005aa95c616490702571a61005aa95c616409702a9584060580aa57124076000aa58101d4095c6164016aa571a61641c0aa56101c6600095c4070540aa571a4076000b6a952416a95c612401702a95c5901d80aea95c4076
  | 7, 3 => 0x25610181502571961005aa963718401702eaa56124180aa56164066000aa56d8414002a9501c65
  | 8, 0 => 0xaa57184066baa95c6106aa58dc6106b6a95c610602a9584065aa571849060257184015aa571a6106aa5718590602a95c4075aa57184016aa5718407602a9584905
  | 9, 0 => 0x2a95c6105
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a0a02020202a0a00000a0a000050505050d0d0d0d50505050505050530f030f030f030f30f030f0303030330303030f0f0f0f3030303030f030f30303030303030300f000f000f000f00c000c000c000c00300030f0f0f0f0000f0f00000f0f000030f0f0f0f0f00000000f0f0f0f00000000a0a0a0a
  | 1 => 0xf030f0303030303f030f0300000000f000f000f0f0f0ff000f000f000f00f000f000c000c00f000f0000000000c0c0c0c0f0f0f0fc0c0c0c0c0c0c0cc0c0c0c0c000c00c0c0c0c00000000c000c000f0f0f0fc000c000f000f00c000c000c0c0c0cc000c000c000c00c000c0000000000a0a0a0a0a0a0a0a
  | 2 => 0xf0f0f0f0f000f00f0f0f0f0c0c0c0cf0f0f0f0c000c00f0f0f0f03030303f0f0f0f00000000f0f0c000f0f0c0cf0f0c000f0f0c00f0f0c0000000000f0f00000f0f0f0ff0f00000f0f0000f0f000000000000f0c0f0c0f0c0f0cf0c0f0c0f000f00f0c0f0c00000000f030f030f030f03
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4001ff7e2850040e100000007dbc00004001ffaa24503416100000003f180080bffe0081d7affbf1efffffff8243ffff3ffe0001d3aec8e1ebfffbff8003fb77fffe7989f7fffff7ffffffffaf4bffff77de7909b3fecce7d2bbeafbad0bbb76fffe5889f7e3ff92ff7fffff8f4b5fbffffe5889f7e3ff92ff7fffff8f4b5fbf77de5809b3e2cc82d23beafb8d0b1b36dffa3180457d77776dcf1fe6a648ecf988202180441d33752dc415042240e4c9fffe1080c5e37712ed7fffef86495dbbaff600541b030b290ddbf73ac0e73e59bffe0080d7a33b31adffff7f82437ffbbffc0080c4a33310ad7cff6d824155bb80000080040133100400040002400488
  | 1 => 0x77dfde7fbbe2cc8ad23beafbddbf1b364003de7f3b40cc8a520300925dbe0a04bffdcefffea3bb98bf7cff7ddbf757bf2005ce7fba8288889230e01959b713060001ce7f3a0088881200001059b602040001ce7f3a0088881200001059b60204bffda7f6ccbf337dadfcff6df2f5f5fb8821a7f64c1d337d2dc4150472f4e4c90001a776081c006d0080000070b4a0400001a776081c006d0080000070b4a040bffd86f6cca33318ad7cff6dd2f555bb20058676888200088030e00950b51102882186f64c0133182d44150452f4448900018676080000080000000050b4000000018676080000080000000050b40000c001fffe2c51371e140004007ffc0488
  | 2 => 0x6007ff7fbbdeccefd2b3e09b7dbfbb46c823ffff7f5dffff7fc715967ffeeecd4003ff7f3b5cccef528300927dbeaa4477dfff7fbbfeccefd2bbeafbfdbfbb764003ff7f3b5cccef528300927dbeaa44d829ffffecfdf7deff641dc57ffcc5af5009ffffecfcf4def22408c57fbcc1a64001ff7f285cc4ce520000807dbc8004fffdffabe4fff7d6ff7cffedbf59d5bf5009ffabe4fcf4d6f22408c53f18c1a64001ff2b205cc4c6520000803d188004a825effffe9fbbfdbff4f51d7bf7f7cf2005ef7fba9e88ed92b0e01979b7b3460001ef7f3a1c88ed1280001079b6a24477dfde7fbbe2cc8ad23beafbddbf1b36
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x510fddbc76b5da2cd1a2a02ef4f2d30312024086401048cc0282c04031801a0faef02243894a25d32e5d5fd10b0d2cfca4f02041894a24132c590f91080d2470510fddbc76b5da2cd1a2a02ef4f2d300510fddbc76b5da2cd1a2a02ef4f2d3033b17dfff7e76fbdee7a6f6c8f7f59bb01107ddbc7634da0cc1a2a008f4f093001107ddbc7634da0cc1a2a008f4f09300400b9c8412b5822cd08020266482c300400800000081002010000026000240033a17dfcf7a76fbdee686f6c877959bb84d0dbf793eadb732d13d322ece73e5937b1fdfff7ef7fbfef7a6f6eef7f7dbb33a174bcf7a7279dea686d6c837951bb31a074b8e723059cc8286d04837901b8
  | 1 => 0xc95e7fdbcf73cde0dc9fba919fcf8b74c85e0b430850c860149792911c868a44fbff76bffff7a7ddfafffdfd9bffd3fffbff4637bed4a7dd32f7fdfd99b7d3cffaff022738d4a25d32f7d5fd18b6d2cfc85e0203085080401097909118868244ffeff6bcffbfb7dffbedfdfff3f9f7fffeef8224389cb25f33e5d5ff70b0f6cffeef8224389cb25f33e5d5ff70b0f6cfcc4e820008189042118590937080a644fbef76bcffb7a7ddfaedfdfd93f9d3fffbef4634be94a7dd32e5fdfd91b1d3cffaef02243894a25d32e5d5fd10b0d2cffaef02243894a25d32e5d5fd10b0d2cfc84e020008108040108590911080824435b0fdfbe76b5dbecd3a6f06ef7f2db8
  | 2 => 0xffffcf77bedcffff37f7fffffdb7ffcffeff8b6738dcfa7f37f7d7ff7cb6fecffeff8b6738dcfa7f37f7d7ff7cb6fecfcd5effdbcf7bdde2dd9fba93ffcfaf74cc5e8b430858d862159792937c86ae44fbef262c7c95a6ddf2edfdfd13b8d3effbef262c7c95a6ddf2edfdfd13b8d3efc84e02000810804010859091108082447baf74bcffb7279dfaec6dfd9379d1bf7b2f24086c15248cd2ec2cdd1318c1a6480e0000081000001084009110008004ffffc637bedcb7df33f7fdfff9b7f7cfffffc637bedcb7df33f7fdfff9b7f7cfcc5e820308589042119790937886a644fbff7ffffff7effdfefffffd9fffdbff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x30820000001840c000000c204000000610100000030800000001440000000082000000002100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x708300000038414000001c208000000e103000000708080000038400000001a200000000c10100000060800000002841c000001420c000000a10500000050810000001841c000000c20c0000006105
  | 2 => 0x2808100000134414000009a206000004d100000002608300000130414000009820000000491060000024882800001244080000092202000004810700000240830000012041400000902040000012102
  | 3 => 0xc07102800060348000003018400000180a2050000c0510100006008800000109a400000084c2000000406100000020108000000122204000009010200000468828000023041400001182060000051102
  | 4 => 0x1c031030000e018800000700a40000038042000001c011000000d0108000006008400000284c20500014091010000a018818000311a40a000188c2050000c261028000612081400030904040001812202
  | 5 => 0x2424103000121208140009090404000480c200000240210000011038800000809a40000040062000001c461028000e130814000709840000038492050001c241030000e1208140007018400000380a205
  | 6 => 0xa00510300050028814002689040c00134482050009a051028004d010800002609040a00120062060002c4890100016240808000b0a240400058502020002c2490100016120808000909840a0004848207
  | 7 => 0x1220210000090134814004809840a0023448205001182610280055240808002a8244040015091202000a809101000540288080028890404001440e205000a20710000051008800002811a40a001400d200
  | 8 => 0x1a224102800d101881400688084000034402200001a024902800d0120814006800a40000254502020012a0910100095018808004a0a2404002444c205001220710280091038800004880c40c0024406205
  | 9 => 0xb0902618285848038c142c0201c600160100d3000a1a20318285051038c00280301c60014018023000022a2410100115018808008a09240400450482020022803101000d5120808006a8244040034448207
  | 10 => 0x2c02c2418116012120c08b005024604550080e3002a1220718295011038c00a80509860a540280e3052a0140318286851120c08342402460418454063020b1a0249828584c120c142c2601460a161204d305
  | 11 => 0x6c8240518136412018c09aa0301460ad4244043004ca280318126406048c09302a82460495038063004a81c021802540e008c012a0301c60a950100e3004a8080698025404008c01282881c60a5825412302
  | 12 => 0x2b268090605590180a3028a80c07182c5406028c162a03004600d904848302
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 47 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 15 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 47 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 47 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 47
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
  | 3 => 1
  | 4 => 3
  | 5 => 192
  | 6 => 946
  | 7 => 480
  | 8 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8a831285
  | 4, 0 => 0xf2a1c079e773e3a78d78fc78
  | 5, 0 => 0x51d0012b50ab14734d76417d4b913b95491064044906e70d48a41eda48964b3847fd28414700588a456bc38b452aeb53445322eb42eaebfa41b7ba4340e4b1aa409fc40c3e7c232c3e3a745b3df12f3a3d887eea3a80fe4239e46177391ee41636afbe1236978d0233db5ee7324fc1d4319b552f2fd3fbbe2dc8aff32b68359d2b6021752b4c08b82ae21e822ab97f3325f5373e25b582d7252690ae20e7ae801ff8d1041e59d6e81d5390651c69db5f1bf017ae1bbf3389184c33e617ec7c8c150e49c614c722bb1498b5f213c68711129981200fcb0eee0f3c9c3c0f0260ba0dcbacc90d0753b10befc7c70bcd7a2d0b2302c00a3fc2e402674e41008aa9c4
  | 5, 1 => 0x9df1cfdf9d109e019c904db29b8b5bdc99c3d0c099adaf0099151a5698fb7dea984058b49660da8b95ec7b119543970a92d605e0924decfa917a95df912bd32b8f3a5cf48e622ab68ad5ce288aab6c0b8926b7428791b01585c48ba28529219781624ef77fce1c057d5484f07d3ca4f57b4628ff797e9de378d277f277f9548a760933bd755f5641750c74ec7475ae5e7297ac4672153408720d1fe071667d9e710e8b9e70fc936870a99d516fa610616f945c776f05e9c56dc9d7ef6d3d81e36bb915506b7ed9ce6b2a022e6aec504969430a94638be98262c2247f5ef932515e44c5ac5bc79a745a299454591b1b255862d81757cfef0856d08c7d5525805a
  | 5, 2 => 0xfd57ad88fc599b3bfbed989ffb0abbd8fb07ee12f9c7fbb3f9850a21f78d75f0f0dd32ccead3f94ee8f59e31e72e1315e6711c92e5c26628e3219e71e299e9c8df9cee1edf347d3bddc13115dab7b0b9da3ab015d947eb6cd5071b31d4e9fe7ed473d984d251fc9cd20b4b06d0ef9493cfe96e1ecf7f0062cca119e0cb0a531dc9b09a08c7e4f94cc71eae5ec62be9b5c161c8f8bf7f765dbf770d10bf0783afbef75d77bcd5808fbb78fa15bb491f8cba54a8feb9442b73b861033db7ee5166b5d027bfb53254bcb4c8f795b4204312b3faba88b1994eb4b0aa61b6b07f3286af9b53b4af404ccdad915a9cacd7be4fa793d6a9a42050eaa1b5e5699e7d4cfd
  | 6, 0 => 0x124be67f1218802011fcc6d211a94aa7119ffdaa10a4a8c3101fc5600fd568ce0fa48da90f90abc10f1a4ea20f0260ba0ef7901a0ea71dca0e8ca0470e572a460cead05c0cea24610cb3d9820caa99c80ca80ba20c6dcfb80c6828860bee9bc80bd286200bb58c450b2302c00b205d680b1418d30a91ce7509e3a67e09bab836099dfbe7098f5f4d08293ff707d83a2c07d08ab2079bad1506d7502205e42e1d05bfad9b059db1ef056cd5c0048b65b7046f30c003ecae35038420d203791aaf0367cce2034264f0032586150311055d0310b7d002f8d6f6023467a101d5ad0701d0d06801225c4b011f96800101f05e00e6f55100d52aed00cb771000957d07
  | 6, 1 => 0x23a033942392ed3b238d974c23899f8022acad782268cc20224fcc9d222715d5222487af21994e8521868fa120d3c9f520ba92bd207e63752071a8a82006d21320003da21fc69b7f1fbe87571fbbf9311f9077f21f872d7c1f17e5151e82c0e11e7cb65c1e2d61cf1dfddf8e1d8b37671d666c9d1cb9fd9e1cb90b291c43a37d1afb19c01af43be31acaa00b1ab50ad91a7369dc19692a42191d1ff018e448ef18e085e118debd6b18dbaf5218787fda1853e7a0182a50c617f5d2b717b0972617a7676e17238c7817009bc416f75cbe16ec6363167bba71162b4c2816117ecb15622bcc14f751a114b17fc91496961e13e3f232128acd4e126d3776124ef9f6
  | 6, 2 => 0x33087e4332da890e323f97fa314c989f313a0ded311ae3b430ba0f1a30b568dd30720a493054c72a3049e5e2301ab3152eb606b82e98dd2d2e7f1d842e5b39782e3c8f202e1ddba52e03ae502de6a1c22cf0728d2cb15c732c2bdd7e2bfabf222bf9e3a52bf2aafa2b4c08b82b3153152ae21e822adbd2682ac759e12ab4762929e43b732979e791296c875429474ddf29260cb228fba30c28ae87e6284487d9282ab39427c8628c27c4fff927b50cc027af630927a96b3427a1c11427366c5926e049f626db736726cc449b26c25da32693148e25ec724c25b05b3b25a6cf0525a4f58d2567c375255fd40e2518b7492502cf1c24209e6a23e4738e23ce7e1c
  | 6, 3 => 0x42c69a7542ba8950424f091341773b2f41753a05414c79f740d8a61d40d364bb40c04a7c4098d275403f8b053feb420d3faa16bc3f0eacb13e2882563df7d41f3d5622633d3c72e33ce861163cd34b353cb40ec83c60aba33c17a4c33c0e5f793bc3d6c93bbf003a3ba178f73b71aca33b303f923b117e983a24d4953a094dee39fa833739af16453976c46939379b03392596613910322a3909269038c8ebea384ddf9b381e1d6737b4e1ea3798a0583775852f373ca021373a100a3735091f36a9990336370eca3620751b361ebb4235f9b5be357a49813543178c35340a5934c64e1534b5503c34996d1434972b1333efcbac33d8049733ce804c3320d033
  | 6, 4 => 0x52c3d8de522fffd551d0012b51bf6561516e34e75156f08a50d20f37506806c9503c5db850398716501d4c7a4fd2062b4f76ff444f71fcbc4f08ff444ee56d614ede100a4e8dae5a4e4c41494e2d804f4e0485ba4db387d74d5a0b6e4d57b63a4d315df74d0f90e14d0e70c64c65d5434c2eb4744c2c72734c2c264e4be8cbfe4b3a9ba74b25f2fc4ac8cf794aa850e14a9e31ad4a9186e64a1768d849e0933549cae6e4493abcf94917f17f48e1dfff48df51d9489276a1487469c7484f567a482df627481a1fbc47edc73247b56ecb47affa7547aeda5a4766fe6846fa15b64638bc0345d1d68044f4e4784490b63d438e0c004370c8e143575b5a42ebe78e
  | 6, 5 => 0x65b8ffe1648990dd64699eba63aec48563a36fc6638b81de630bb2796307455462a2143262826401626757bd6233790d61d22e4b619a1df16171f28f602b92985fa9c06c5f4ab62b5f48742a5f3ab2cd5f16e8875efc45c85e6c397d5e569d5e5d9b55405d6d0d235cec9ed65c9a95605c82b4a05c6442a35c0de4495bfde1b65be93bc75bafac8c5b9b70835b906b7e5b7abd7f5b6b58315b69c4165b3b2a8a5b1a7daf5b09c8e95acbfc2c5a16176d5a093e0559a7fddd591d4f7858edd8375868ac1b57cc3bf857b3086a570fab4e562dba3c55e29c2c55de4e6454eb663354a8fd25542a711a537a525753733af65361ed2953456641531526f153131e43
  | 6, 6 => 0x7511cc2074e61bda74ac2ef3743613487388bf397317d14d72b1bdea7256b4847216ab4671ba33bc71665a5570b4b30470af42cf709478497075b74f7056f9bb70539c016fc11a896fb5b2d96f9eb6576f80445a6ecbae436e76d6a36e52c99e6e2441e56df7ffd56d82169a6d30ddd46ce8fb826cc3ff946cb2dc486c7446146c131de46c0b11836be220206b84add26b4105946adaada16ac71e9a6a2bad056a18fb886a0ac8bc69fda5cb69eb365b69eae926699c270d6974e0ef696656fb6917403768de693668daa62868d5cf996872a021686f806a6837066f682b514c681babc367d6655267aab76d668d82d46675dab8667079e865cf387665bdd8c1
  | 6, 7 => 0x88d773ad88c625e0883cb2ac87e7ecdf8772b8bd874c40ca8730ef3d86ff2bbd86a7cf098697d42586913fb486312f1185ca7dc685b5bfd5853471fe85086bb784af8ebd83d0b4bb83c8a093838c2d6682dd1c40817399e7814fdd2a80fb9e5b80d1f51b8023c2d47fe38c407faccf6c7f9047cb7f2f1f9b7e73bc667e2a12c67e25c7d47dc72d177d86d4407d7e58737cfc86477cef009f7c5e4e6d7c2d19c07bf4df697b6d1e127b4628ff7ac3c3a97a71628c7a230fa479dc0d6e799dbe5f798e441e797e9de37965017779202cf978dce89178268564781ec20777eafa7077bf20407761c1fb774eaa587738fc9676cac63c75e69293754f7ac47520b0f5
  | 6, 8 => 0x99bbbc9899b98c179974ef8f994fa1e1994d30c898d9722098b91b829887b60f9828166e97e76af097cb90749773b055976cafb696fffe2a96fe56a896f7cb0096e4a24a96c4b4aa96b60180968ddf07961ce6689560084d95101f9694df449b948e9e00945c262c92f779cf92e607d59287316992487d5f91e6ed5791715b7691266a8a912193fb9113e54390a2d5f79092f2bc907eb6668ff67bcf8f97c61e8f954ab88f9484608f58897b8f40b2a08f08ccf88efc54e58eb431de8e59649e8d2c74508cf80f258ceffafd8cce87438c9e6dd48c4af1a98c11c50a8bf0d6208b9f15e48b42871b8b22dd288b1e06998a7dc3b289f2ee6d89a9368c88f9ce32
  | 6, 9 => 0xaa3c381da9baefbda998d8a6a9419427a8e08df2a8e00b25a87294eda7ebf258a7d25f8ca7d0898da7ad28b1a795618aa70e61eaa6d2382ea6cd8480a6aee591a618ebbba5a79369a59f1bd5a588570fa4be3201a440a3cba4249161a41f040ba3e7cce0a3aef473a3aad30ea35c388ca2db060ea2748b32a256b3c2a178a9e5a15648f7a0cc2f7ea0b27627a0aa7dffa0487607a00bfcb49fce0bb49f4be43c9f3444fe9e42a1ed9e405e139e3ededf9e3d16699e3a08509e0974829de74c7b9d544d899d1f6fec9d0ef0249cc8bcd79c81e5769c48525f9c244b169c1f488e9bda136f9bb64b169a6feb619a6842819a602e599a07791499feef3299d29b77
  | 6, 10 => 0xbc5e2690bc4c0229bbf47b81bbbeca8bbb9567c8bb7d1440bb7a861abb2aee5aba704d6eb9e556a2b9bd1fd8b9a62903b9340b51b92cd94ab8bf89eeb8bb1d8cb88f6bf2b884aed3b87fd844b861033db8257193b8025fd4b7de19e5b754c018b754915ab7409318b6d6d500b6c6d4c5b6aaf19db63d7b65b61353a5b5f0be62b56400a6b4724aaeb45d896cb41fdedab3b99276b3787d7db27c8448b23a475ab1f4faeeb1d6b021b1591820b15103f8b0aa61b6b09b5cc0b013c0f0afe4be8eafdcf8fbaea3e454ae5d7006ae59fc0aae179a1bad7c3010ad5c216aad2358f7acebf93bacbe1770abf16d8cabd51d39ab8a8bc5ab570fdfab4acb4aab059795
  | 6, 11 => 0xcdc14d5ecd8c4f25cd5fdffdcc777c31cc72713acbb75136cb9ee814cb673e59cb41734acb08d1e1cae3d87acaa20efaca08f3e2c9d74775c9b09a08c97e0056c95f21bec92f555cc8c5c7dfc880025dc860fdf4c84a408cc7fbb270c7b137e3c78ba872c7710f7bc6f9101ac6d5942dc6ce1975c657bacac63dd1f1c62be9b5c5f72b73c5ec354ec5824d6ac5597508c46d05afc35ab58bc32bc6efc2f0e68ac2e35fefc2a03f58c251a177c175fdc1c16d33b7c11e60f7c0737d82c03d848ac03b4289bfc72a69bf8be4fdbf67a6ecbf0d6f43bea236b3be677f8ebe5d09ffbe3f898abd684177bd365aacbd230321bcf662f9bcf0b015bcbe1fdbbc7a55f4
  | 6, 12 => 0xe05aa6e3e0415fdfe021edfadfe1b766df7e91acdf0656dbdeb2d5a3deade1eede834010de233638dd0563fedcd5200fdc988e1bdc4511f0dc2d8da2dbbbcdb5db99362bdb07c0eedacd399adab7b0b9da892087da62517ada52be1ad9fda34bd9ea1b2cd99deccad988ca18d959d3a8d9533f37d7d3da5ad798dc47d72f1971d6ba81aed66b03b9d661b47ed6440d53d6424923d635f13fd6306835d5afe01cd5873ad5d56da32ed4fe26c5d4fac2edd49538b1d454e22cd443c65fd41318acd38f7f39d37eada8d30a531dd2883cc1d2836632d1cab327d14f1e4ed13af710d084432ed05dc5d2cf8d0d35ce9915f7ce3daad7ce07bf07cdfc038bcdd2c2c5
  | 6, 13 => 0xf006c2f6eff121c6efddda65efb48fd2ef975e86ef6921baef669394ef6113a7ef498f59ee92e1ceee82f3c0ee6432c6ee369b3fee065a94eda4d8c4ed97828ced89aa4aed6ebfd1ed44496ded2a9f76ecf15305ec35557aec143f32ec12a644ebeed972ebebdbd2ebb26d4cebb17d13eb361f4be9bbb0e5e98fc213e949decee8ccfdafe8255088e81a287ce7ec2142e7e9df41e7e38708e7e0bcffe7d284d6e74b98cbe74a6bf0e6b73d14e6875c62e62654d4e5a27602e57c54a3e509e43de4c85992e49f4ccde419fb88e40d785ae40cc348e3a77b58e38de8e6e36d6743e2f131fee2eb4bdae2311b04e14c3756e13be9d2e11b6421e0eec47ce0d77ee2
  | 6, 14 => 0xff994231ff8168a2ff76d3e6ff31ad3eff2cd6affec35a75fe01be83fdf0e5dbfda1cc95fd600315fd473b50fcc6e7fdfc232194fbe52acffb9d455dfb90e459fb513026fb393e17fb2bd2b5faf77497faf585eefa5e597ffa4cc9e4f9d0c69df8daae39f81fff75f6fff56ff55e3373f5155268f50a6e71f468390df42618e9f412feaaf3f38099f3f2783af3c52f0df364a170f35d6196f343a20cf322d7f0f3046f30f2f5a4f5f2c06909f2225892f1fa9dfdf16eff62f1532f09f0e1c6eaf0ac966ef042964e
  | 7, 0 => 0x1c2d5a561c2b91e01c2883c71bc5544f1afd6b9b1af627c21addd6a11a7060ed1a14885b1a0fb1cc19c88ee618e499a018db69e817fbc88f170178b316d186f8163fe2eb15862d3b14ecd21f148863f31468f87a13a139f0134e83c4128d66fb10ed2df110e8576210e5f5461036f8d60fed498e0fd568ce0fc692210fbd3f360fb6f6d10f0260ba0e6d31dd0e5af45c0deeed580cfab20b0ca2ad550bbf8ee70bbb60490b865eda0a79df860a625f7c0a21e8d2093102920921fd800911589f090c82100874fc7307e169e4074316e90718309706c5ef2406b4a15706a72c5f0564f2f40458878d030c6ee3029e0a34027ee22e0259b6e900c68e680062450f
  | 7, 1 => 0x3cfbeaba3c8ad7983c55fb053bdf02243bc27ef03ae318bf3aa69dd83a9ef4f83a63065a3a094dee3983e33f380242eb37b9a1d8371b54c1364a4db334c55077344e5289344b04db34244cd331bbbe5531a80ded31591f8f30d9886e309839682f4793972f3f7f6f2e98dd2d2d67b4132d2ec19c2c72e1272c4877812b7939922b5e33742b11d46e2ab4762929dfe903293946c1287365232784bbb7277fe528272e7be42654ccfc264b9d44253f1e2e249d6108245bffc0240767322313ceb722e7d85c21c98ad121c69581214ab40321116d4c2094c3432093db7d207b194c1fdf87c21fc6fa421f67255c1e0163cd1dfc70dc1d5d7cea1c69f4651c311d64
  | 7, 2 => 0x61acb038606fa20a5f4421ba5edd3ff35dd032dd5d6d0d235d31e4305cf4d2525cc46df85affdcdf5a1cbe715a1c09195935bcbc592b2ba858f63c6558f1d00358810f4c5777458f56fd873c56d22bfd55a0467354a8fd25541ee3ac53c2227e539d138e523241d6518fca9750b6e673505612b1501b71054db2e2874c0bcfb04bc13e3c4b7aca9c4abbda994ab5f99c4ab1230d49a5ccad49860ae14961f8a148534c1b477de1c94638bc0345de45e044c40fa444a51890444636414442ab3143e5a6ea42ab3da942940182425b8126408ebacf407f287e4042af2b403a9e373f6af7753f6479383e9b48293e7591563e70bac73d5622633d4ba73d3d45a29b
  | 7, 3 => 0x8850daf38749fe0e86898957865d074b8616d1628420fad983f3b09a82fcbece81729c49812576f38114018c80ae66f57eb9f2877e247a307cb1d5ec7b68356a7b03ec117b02583c7a28e3a87a20cda37a0369e27990861f78cfe2db788f6c31766ca3b675a455a574b1f44173c631b0734caeea721fbe9c7216ab4671f4eae170e4206c70baf5a57023c50b7010d4096ecfc86e6df8020e6ded187e6decaa006dc3019c6d380ad06b848a006b7825c16b1f38d56aa2178c6a34a1546a0f8e0769adfebf69703202696607d368b6b4d467920e0d670c46a46658f81965cf387664d0a7a464a3b8266486d20263526a75634d93e66319122062227bba61f7de6b
  | 7, 4 => 0xadb9122bad958a07ace314b5acde3e26aca4822fac2d6267ac0066b3abc163c1abb325faab3e2563aa1a58f5a876d14da7d25f8ca744ebc3a66fc64aa61ae094a6025012a5a38837a566c7cea4a5e337a3ff4a9ca3e93791a3954a7ca332f468a30732c0a2bbd5e8a25b8bc3a17c7881a1590ec29e99734f9e27559d9c1bdd469bc0aa169ac1dd279a07791499e6bcf199132926990e529798551e1797e33a6b95d525139552906e949eeb84942a33109394140d929fdabb92590b0991df4387907948c5903d756d9027d43d8feb42498f97c61e8f8041d08eebea598e8a03fc8e347da18da572488d65df398be91fc38bc0cecc8b553ef5898091458902944a
  | 7, 5 => 0xd4267e23d3d117a3d34313abd3113b85d2d9e1aad2982310d23793b9d21de9c2d1f6c33cd1b845a8d01a3397ce1d5439cdb1a519cd7a4b3ecc317199cba80f32cb9c2749cb4886e5cb321019cafe0c58caab03fbca6f9eefca1aedeac97e0056c890eb3ec75f5362c6ce2167c5dd817cc59e75ecc56b0a9bc3c051f7c2e35fefc1c86a5bc1a9de74c0e03709c0b515ecc03d848ac00146e5bffd4df6bf414ff6be913716bcf0b015bc4a4808bb2aee5ab9e1b98ab9173858b91261c9b7fd9d69b7e7499db7de19e5b735e428b5871bcfb5495204b5238496b4a3fd61b45d1aefb3e83135b2ef4dd7b2a3e9edb0278563aeeff98baeecabddaea3e454ae49616e
  | 7, 6 => 0xf1daae9ef1252440efa8af33ef92fa52eec460d1ee82f3c0ee6432c6ecf6a2d9ec59dfdfead40492eac8395deaba5a9beab7ce76eab2f7e7ea1dd9a0ea01995be987dfbbe9732949e9716f70e8c92918e88e5102e7fdc9d6e7ec2142e75a574ee5da3f9de474636de444800be411d904e3a77b58e233b50fe1adeda6e194fb80e09e1052e0908fa9e0842ea5e021f484df455f28df287904de32fce4de2e8696de1a0e0fdd36efa1dceac13fdc4e573adc3084fbdc013c14dbc30ec3db1e1da6daf47542d9e5c8bcd8ba77a3d7f7b97cd7d38b32d7bb76b2d7735298d770c281d6e04b7ad6dc53aed6a1a5a8d6572792d579ca03d4ec02b3d4c381b3d48aa8d2
  | 7, 7 => 0xff8168a2ff7f26a1feea19d2fe95579cfe8d4fd5fe78a72afdf0d62dfdedc52ffdd207b7fd1d9b12fc4496c0fc34942dfbc71df5fba20aa8fb6cd3eafb407b60fb04c917fb02aea3fa4cc9e4f9248aaef91910bef87470a8f6194ea3f61500dbf60d3d7ef4ca8aaaf39a6816f3959187f33df63bf31a83f6f26a795bf1dd6ead
  | 8, 0 => 0xff13f26ae4fac21be292339ddf9b2bafdd329d31cf7e460ebc640ccdbc5f363ebb341e12b23cce00a967b5099374a8b289a9dbc07e50c0867d6da21878f12a1a771306257407ca1a43cbfcf3104786800f0260ba0d6ebd47
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x60
  | 4, 0 => 0x609090
  | 5, 0 => 0x62b49bb7241b18b50431b4312590c1a842999f12241cb0a02d04acb29052a79998c0a66fbab4929e3cb81f0e241d982db26db80cb2600602c25323a276aabb1c
  | 5, 1 => 0x9ebcb9b6acb081b71d24c1b5b4b3a4a1b791c21b909e9c9d8c3f9dc5be8699689b6cb3c2b39dc15f690c9bab601fa09a535d42adb20e1dc160c39ab34124b718
  | 5, 2 => 0x46b9b5981c18aca947a0b6acac8190a381b63bafa8ba1b4fa0b19cb8aa24bc1cae53a786bc9d8a9b9caa40bd2424750e6050689b24a5bf041bb590ac9abc9cc4
  | 6, 0 => 0x5b01140c528e01658f0e6102074c24450e01013a893f6e390121762450801b610e58720e011b735236041b0e1e733a494c011c0170043f0310521200241e3d4b
  | 6, 1 => 0x4d7f3c3f1c5e6c3c8b080736493f6c1c5b4e3a891c43151c2214035b6c1c721c071c0f015c8322524c364c09012408521c017380074c012d01237f01803a1b0b
  | 6, 2 => 0x4a4e2a01105b0f16010f05803c910342801b071d046e0c4c4936238001083f974b24031b7c42440e035e4c0c6c78120172724a073652804e1f3f5b0b03361212
  | 6, 3 => 0x3c430352038e037272012d4b4a4c5e1a0d03584a4b01521b8282040e0f011441724c0c8e0558425e01245c500c4c4c1450694b424e805012801a86724c8e491e
  | 6, 4 => 0x1a70626e04734c005b011036803f8001821c1d1b6c7e0b1e613c724a3b3a950408455c82721c80011b521a0e013f360f2443361d3c72720f203c038c07877e5d
  | 6, 5 => 0x42d7010612f1b073a241b3a8c3f6c501f474e100c3a701a4b931138013a4d1c7e0d4a4c2b1d048f124c501d6b427b503a1b7c0e04503f48966925374b805e7e
  | 6, 6 => 0x6e8c231e723f031e853c0e374b040c1c0442241b4e20101d1a0e034e2d5234420c89014e033c1c1c7236044c1c2d8b72103f4b4b08037009232d3f694b54914a
  | 6, 7 => 0x3d4e1f720736247072244a4358525b540c5137045280073a4a0c3a045216827e361c38482b1b04234b4911806e21380f58864c454a3c48724b128e641e3f4e11
  | 6, 8 => 0x72230c0156010f1012241d0c048d507151808f016c3c24224b723a4082160c3f7070135501167e795805445e4b0e6b6c3655388222013f4a6a503a3a073c4b6c
  | 6, 9 => 0x3047f096a2d4a4a8607457d0480013e3d4c3c6e1c704303801b3a030f57016b964b6a074c557f711c50014e3a4e0110304050420c82803f4e801e4c3675821b
  | 6, 10 => 0x31b6a5e483c8b940f4b7e6c013d1b50015858750874946e70563a4e0f720e2601077e6a3c25125270224e3a154c03525a77583c4a4c074e01823a1d4b24504b
  | 6, 11 => 0x121d015b6c1458371a8c598d4a04247a4b1c6c1b7f4709420780075036140f860c7f1d744e83825a663e4250015e42625b03223b4e0e3c7c36421b0c01623f03
  | 6, 12 => 0x40e0c3e0c3c588b5124013610013a6e390c520301553a7f4c36481d58721f04165c03085b4d4e3f28520e7f720703245282367f7f000351521d695004014a3a
  | 6, 13 => 0x1a4c5a1e243a89794e2267631b426c7f0b4e014a045e1b0772485435040c044d80591c86728d164c074a84614c7f427e04010f8b04878e801f07703c4b6e4e44
  | 6, 14 => 0x5913035b5b4e5e72718f5a6c031e360112597c8d724a881b3969046b725b507272572261591c038d6c3e69501f08107f394b
  | 7, 0 => 0x1a081a001e27070129291a320319051e010b1e221a031005171708072901222a0b02070010222e190b080103091e33080801102e32171a272e0414011a2e1414
  | 7, 1 => 0x1a031029082905090a012a042e171a080b0b2a171019290a1a08060829331014031a07081e06090903220327190a1722070519030104032c27222e271009051e
  | 7, 2 => 0x141e0b1a1901031029332c08030a0114072a0b0333071a3317030b33272209040807221919052e03091e20091e1a05010132091a19092907031e100b0b0d3214
  | 7, 3 => 0x3012709330a0b01080b072c170b1a22221a0b09070403090a2232222e08010319222c1e14322e0b041a1900290309030914030114142c072a0b140a0a082717
  | 7, 4 => 0x2e270b0b102c2a08141e0101011003220a0110052c071a0a000b1029222e0105190701142c2c1733030114320304140108000905010b2c29220b1927011a0a1e
  | 7, 5 => 0x91e170b2a2e0119173214040b2a09012a0004101a1008012a14070b100b100308331a1003170b2c080333032c0909082203271e0a051a0a1a19011e0909071e
  | 7, 6 => 0x3229100b030401331e01030a08082c01101a221009170429072a0122042222271e080108092217001e1a082203322c2907091e2e03100909141e320814003207
  | 7, 7 => 0x130b080900332a0b08070a0309042a0907140414332c14102a091a1a1a011e01
  | 8, 0 => 0x50005000000000500050000050005050500050200
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_181 roots_181 8 s ws hint
  | 1 => checkCutEntry dom_354 roots_354 6 s ws hint
  | 2 => checkCutEntry dom_451 roots_451 9 s ws hint
  | 3 => checkCutEntry dom_453 roots_453 6 s ws hint
  | 4 => checkCutEntry dom_475 roots_475 6 s ws hint
  | 5 => checkCutEntry dom_498 roots_498 8 s ws hint
  | 6 => checkCutEntry dom_509 roots_509 7 s ws hint
  | 7 => checkCutEntry dom_517 roots_517 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_518 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_181 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_354 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_451 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_453 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_475 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_498 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_509 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_517 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_518 goalM u ys) : RunD dom_518 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_518 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 70 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 22 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 70 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 55 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 55 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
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
def RootG (s : Nat) := ((roots_518.map (· &&& dom_518)).sublists.all
  (rootCheck dom_518 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_518 roots_518 goal_518 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_518

theorem low_518 : Lower dom_518 roots_518 goal_518 10 := S_518.noCircuit

def dom_519 : Nat := 0xffffffffffffffff
def goal_519 : Nat := 0x545076fafef2fef2
def roots_519 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_519 : Lower dom_519 roots_519 goal_519 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_518

def target (x : Fin 6 → Bool) : Bool := (6075486717714038514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_519.testBit r.val = true →
    roots_519.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_519.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_519, Avail mask256 roots_519 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_519 hfan 0 roots_519 roots_519 rfl hsup0
  set out := (execN C.gates roots_519).getD C.output 0
  have hout : out &&& dom_519 = goal_519 &&& dom_519 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_519.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_519 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_519 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_519).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_519)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_519).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_519 &&& mask256 = dom_519 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_519 = goal_519 &&& dom_519 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_519, hd63, hout]
  have hncT : ¬ IsConst dom_519 goal_519 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_519 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_519 roots_519 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_519, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_519 roots_519 0 roots_519 from rfl) hwsD
  have hL := low_519 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127137__k11_aux

theorem PEqualNP.Outside.V_meta_127137__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6075486717714038514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6075486717714038514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127137__k11_aux.upper, PEqualNP.Outside.V_meta_127137__k11_aux.lower⟩
