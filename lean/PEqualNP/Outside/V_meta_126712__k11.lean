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
namespace PEqualNP.Outside.V_meta_126712__k11_aux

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

def dom_224 : Nat := 0xa000a000a000a00
def goal_224 : Nat := 0xa0002000200
def roots_224 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_224
def pairsG : List (Nat × Nat) := [(11, 43), (11, 9), (57, 25), (59, 43), (57, 41), (27, 25), (11, 41), (57, 43), (11, 25), (27, 43), (59, 41), (27, 9), (59, 25), (57, 9), (27, 41), (59, 9)]
def r1sG : List Nat := [0xb, 0xb, 0x39, 0x3b, 0x39, 0x1b, 0xb, 0x39, 0xb, 0x1b, 0x3b, 0x1b, 0x3b, 0x39, 0x1b, 0x3b]
def r2sG : List Nat := [0x2b, 0x9, 0x19, 0x2b, 0x29, 0x19, 0x29, 0x2b, 0x19, 0x2b, 0x29, 0x9, 0x19, 0x9, 0x29, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xb0b0b090909, 0x1b1b1b090909, 0x393939090909]
def goalM : Nat := goal_224 &&& dom_224
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdcc7f2728813d8f770a31e436be62c6c3777b8f02494040d
  | 4, 0 => 0x2494040d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3ea7a33d51d60f327ab3
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a0008000800a000a0000000000a0000000a000000a000000000000008000800080008002000200020002000000a0000000a0000000000a000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb49cfebcb49cdf6b209401434b63
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x46d946d9112400000289fd76eedbb926
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_224 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_224 goalM u ys) : RunD dom_224 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_224 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_224.map (· &&& dom_224)).sublists.all
  (rootCheck dom_224 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_224 roots_224 goal_224 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_224

theorem low_224 : Lower dom_224 roots_224 goal_224 5 := S_224.noCircuit

def dom_225 : Nat := 0xa0a0a0a0a0a0a0a
def goal_225 : Nat := 0xa0a0a02020202
def roots_225 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_225 : Lower dom_225 roots_225 goal_225 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 49, 57)] (by decide +kernel) (by decide +kernel) low_224

def dom_233 : Nat := 0xa0a00000a0a0000
def goal_233 : Nat := 0xa000002020000
def roots_233 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_233
def pairsG : List (Nat × Nat) := [(19, 51), (57, 49), (57, 25), (59, 51), (19, 17), (27, 25), (27, 51), (19, 49), (57, 51), (19, 25), (57, 17), (27, 17), (59, 25), (59, 49), (27, 49), (59, 17)]
def r1sG : List Nat := [0x13, 0x39, 0x39, 0x3b, 0x13, 0x1b, 0x1b, 0x13, 0x39, 0x13, 0x39, 0x1b, 0x3b, 0x3b, 0x1b, 0x3b]
def r2sG : List Nat := [0x33, 0x31, 0x19, 0x33, 0x11, 0x19, 0x33, 0x31, 0x33, 0x19, 0x11, 0x11, 0x19, 0x31, 0x31, 0x11]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313111111, 0x1b1b1b111111, 0x393939111111]
def goalM : Nat := goal_233 &&& dom_233
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfa8837b0c25f67d48eaefc7480bfa84225df3cbe13d96f6b
  | 4, 0 => 0xc25f67d4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3327ab3d51d60f467f53
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000008080000a0a000000000000a0000000a000000a0000000000000080800000808000020200000202000000a0000000a000000000000a0a0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb50efd6eb50efaf9050602914af1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61cb61cb122400000149feb6eddb9e34
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_233 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_233 goalM u ys) : RunD dom_233 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_233 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_233.map (· &&& dom_233)).sublists.all
  (rootCheck dom_233 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_233 roots_233 goal_233 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_233

theorem low_233 : Lower dom_233 roots_233 goal_233 5 := S_233.noCircuit

def dom_237 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_237 : Nat := 0xaa0aaa22222222
def roots_237 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_237 : Lower dom_237 roots_237 goal_237 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 41, 45)] (by decide +kernel) (by decide +kernel) low_225

def dom_262 : Nat := 0xa0a00000a0a0
def goal_262 : Nat := 0xa000002020
def roots_262 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_262
def pairsG : List (Nat × Nat) := [(7, 39), (47, 39), (15, 13), (45, 37), (45, 13), (7, 5), (7, 13), (15, 39), (45, 39), (7, 37), (47, 13), (45, 5), (47, 37), (15, 5), (15, 37), (47, 5)]
def r1sG : List Nat := [0x7, 0x2f, 0xf, 0x2d, 0x2d, 0x7, 0x7, 0xf, 0x2d, 0x7, 0x2f, 0x2d, 0x2f, 0xf, 0xf, 0x2f]
def r2sG : List Nat := [0x27, 0x27, 0xd, 0x25, 0xd, 0x5, 0xd, 0x27, 0x27, 0x25, 0xd, 0x5, 0x25, 0x5, 0x25, 0x5]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x70707050505, 0xf0f0f050505, 0x2d2d2d050505]
def goalM : Nat := goal_262 &&& dom_262
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaabd8aad955308d0837a8ab81a927701135c15011086b5e1
  | 4, 0 => 0xaabd8aad
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3567993d19fd4eb07aa3
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000008080a0a000000000a0000000a000a0000000000080800000808020200000202000a0000000a000000000a0a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffff9d1afd9e9d1af6e70918026162e5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x538b538b045400000183fe7cfbabac74
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_262 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_262 goalM u ys) : RunD dom_262 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_262 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_262.map (· &&& dom_262)).sublists.all
  (rootCheck dom_262 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_262 roots_262 goal_262 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_262

theorem low_262 : Lower dom_262 roots_262 goal_262 5 := S_262.noCircuit

def dom_304 : Nat := 0xaaaa0000aaaa0000
def goal_304 : Nat := 0xaa000022220000
def roots_304 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_304
def pairsG : List (Nat × Nat) := [(19, 51), (23, 55), (57, 49), (61, 29), (23, 21), (57, 25), (59, 51), (19, 17), (63, 55), (61, 53), (31, 29), (27, 25), (19, 55), (23, 53), (59, 55), (27, 51), (57, 53), (27, 29), (61, 55), (23, 51), (57, 29), (19, 49), (23, 29), (57, 51), (19, 25), (19, 21), (31, 55), (23, 17), (57, 17), (31, 25), (31, 21), (63, 53), (61, 49), (27, 17), (59, 25), (59, 49), (61, 21), (63, 29), (61, 25), (63, 51), (19, 29), (27, 55), (19, 53), (57, 55), (31, 53), (23, 49), (61, 51), (57, 21), (59, 29), (23, 25), (31, 51), (27, 49), (27, 21), (59, 53), (31, 17), (63, 21), (63, 25), (63, 49), (61, 17), (59, 17), (27, 53), (31, 49), (59, 21), (63, 17)]
def r1sG : List Nat := [0x13, 0x17, 0x39, 0x3d, 0x17, 0x39, 0x3b, 0x13, 0x3f, 0x3d, 0x1f, 0x1b, 0x13, 0x17, 0x3b, 0x1b, 0x39, 0x1b, 0x3d, 0x17, 0x39, 0x13, 0x17, 0x39, 0x13, 0x13, 0x1f, 0x17, 0x39, 0x1f, 0x1f, 0x3f, 0x3d, 0x1b, 0x3b, 0x3b, 0x3d, 0x3f, 0x3d, 0x3f, 0x13, 0x1b, 0x13, 0x39, 0x1f, 0x17, 0x3d, 0x39, 0x3b, 0x17, 0x1f, 0x1b, 0x1b, 0x3b, 0x1f, 0x3f, 0x3f, 0x3f, 0x3d, 0x3b, 0x1b, 0x1f, 0x3b, 0x3f]
def r2sG : List Nat := [0x33, 0x37, 0x31, 0x1d, 0x15, 0x19, 0x33, 0x11, 0x37, 0x35, 0x1d, 0x19, 0x37, 0x35, 0x37, 0x33, 0x35, 0x1d, 0x37, 0x33, 0x1d, 0x31, 0x1d, 0x33, 0x19, 0x15, 0x37, 0x11, 0x11, 0x19, 0x15, 0x35, 0x31, 0x11, 0x19, 0x31, 0x15, 0x1d, 0x19, 0x33, 0x1d, 0x37, 0x35, 0x37, 0x35, 0x31, 0x33, 0x15, 0x1d, 0x19, 0x33, 0x31, 0x15, 0x35, 0x11, 0x15, 0x19, 0x31, 0x11, 0x11, 0x35, 0x31, 0x15, 0x11]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x131313111111, 0x171717111111, 0x1b1b1b111111]
def goalM : Nat := goal_304 &&& dom_304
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
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 3 => 1
  | 4 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x1a5228dc
  | 4, 0 => 0x1a5228dc0b7785c4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_233 roots_233 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_304 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_233 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_304 goalM u ys) : RunD dom_304 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_304 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_304.map (· &&& dom_304)).sublists.all
  (rootCheck dom_304 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_304 roots_304 goal_304 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_304

theorem low_304 : Lower dom_304 roots_304 goal_304 5 := S_304.noCircuit

def dom_325 : Nat := 0x300030003000300
def goal_325 : Nat := 0x20003000200
def roots_325 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_325
def pairsG : List (Nat × Nat) := [(8, 24), (8, 9), (40, 41), (57, 25), (56, 24), (57, 41), (8, 25), (8, 41), (56, 25), (40, 24), (40, 9), (56, 41), (57, 24), (57, 9), (40, 25), (56, 9)]
def r1sG : List Nat := [0x8, 0x8, 0x28, 0x39, 0x38, 0x39, 0x8, 0x8, 0x38, 0x28, 0x28, 0x38, 0x39, 0x39, 0x28, 0x38]
def r2sG : List Nat := [0x18, 0x9, 0x29, 0x19, 0x18, 0x29, 0x19, 0x29, 0x19, 0x18, 0x9, 0x29, 0x18, 0x9, 0x19, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x393939090909, 0x383838181818, 0x393939181818]
def goalM : Nat := goal_325 &&& dom_325
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5b36814050f67b36
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c00000000030000000300000080008000800080100010001000100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3cb9383028cfd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8a45359edee1211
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_325 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_325 goalM u ys) : RunD dom_325 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_325 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_325.map (· &&& dom_325)).sublists.all
  (rootCheck dom_325 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_325 roots_325 goal_325 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_325

theorem low_325 : Lower dom_325 roots_325 goal_325 4 := S_325.noCircuit

def dom_326 : Nat := 0x303030303030303
def goal_326 : Nat := 0x2020203030202
def roots_326 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_326 : Lower dom_326 roots_326 goal_326 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300, 49, 57)] (by decide +kernel) (by decide +kernel) low_325

def dom_332 : Nat := 0x303000003030000
def goal_332 : Nat := 0x2000003030000
def roots_332 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_332
def pairsG : List (Nat × Nat) := [(48, 49), (57, 49), (48, 16), (57, 25), (56, 24), (48, 17), (56, 49), (56, 25), (48, 24), (57, 17), (56, 16), (57, 24), (48, 25), (56, 17), (57, 16)]
def r1sG : List Nat := [0x30, 0x39, 0x30, 0x39, 0x38, 0x30, 0x38, 0x38, 0x30, 0x39, 0x38, 0x39, 0x30, 0x38, 0x39]
def r2sG : List Nat := [0x31, 0x31, 0x10, 0x19, 0x18, 0x11, 0x31, 0x19, 0x18, 0x11, 0x10, 0x18, 0x19, 0x11, 0x10]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x303030101010, 0x383838101010, 0x393939101010]
def goalM : Nat := goal_332 &&& dom_332
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x10f18c3
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x303000000000000c0000000c00000202000002020000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ffff76d4a0a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x10cccc32eb
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_332 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_332 goalM u ys) : RunD dom_332 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_332 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_332.map (· &&& dom_332)).sublists.all
  (rootCheck dom_332 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_332 roots_332 goal_332 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_332

theorem low_332 : Lower dom_332 roots_332 goal_332 4 := S_332.noCircuit

def dom_336 : Nat := 0x303030303030303
def goal_336 : Nat := 0x2020203030202
def roots_336 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_336
def pairsG : List (Nat × Nat) := [(0, 1), (48, 49), (0, 16), (8, 24), (32, 33), (8, 9), (40, 41), (57, 49), (48, 16), (57, 25), (56, 24), (57, 41), (0, 9), (32, 49), (0, 24), (0, 33), (8, 25), (32, 41), (0, 17), (8, 41), (48, 17), (56, 49), (56, 25), (8, 16), (32, 16), (40, 24), (40, 33), (48, 24), (48, 33), (8, 1), (32, 1), (40, 9), (56, 41), (57, 17), (56, 16), (57, 33), (57, 24), (57, 9), (0, 41), (0, 25), (0, 49), (32, 17), (8, 17), (40, 49), (48, 25), (40, 25), (8, 33), (32, 24), (32, 9), (48, 41), (56, 17), (40, 16), (56, 33), (56, 9), (40, 1), (48, 1), (57, 16), (57, 1), (8, 49), (32, 25), (40, 17), (48, 9), (56, 1)]
def r1sG : List Nat := [0x0, 0x30, 0x0, 0x8, 0x20, 0x8, 0x28, 0x39, 0x30, 0x39, 0x38, 0x39, 0x0, 0x20, 0x0, 0x0, 0x8, 0x20, 0x0, 0x8, 0x30, 0x38, 0x38, 0x8, 0x20, 0x28, 0x28, 0x30, 0x30, 0x8, 0x20, 0x28, 0x38, 0x39, 0x38, 0x39, 0x39, 0x39, 0x0, 0x0, 0x0, 0x20, 0x8, 0x28, 0x30, 0x28, 0x8, 0x20, 0x20, 0x30, 0x38, 0x28, 0x38, 0x38, 0x28, 0x30, 0x39, 0x39, 0x8, 0x20, 0x28, 0x30, 0x38]
def r2sG : List Nat := [0x1, 0x31, 0x10, 0x18, 0x21, 0x9, 0x29, 0x31, 0x10, 0x19, 0x18, 0x29, 0x9, 0x31, 0x18, 0x21, 0x19, 0x29, 0x11, 0x29, 0x11, 0x31, 0x19, 0x10, 0x10, 0x18, 0x21, 0x18, 0x21, 0x1, 0x1, 0x9, 0x29, 0x11, 0x10, 0x21, 0x18, 0x9, 0x29, 0x19, 0x31, 0x11, 0x11, 0x31, 0x19, 0x19, 0x21, 0x18, 0x9, 0x29, 0x11, 0x10, 0x21, 0x9, 0x1, 0x1, 0x10, 0x1, 0x31, 0x19, 0x11, 0x9, 0x1]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x393939010101, 0x393939090909, 0x303030101010]
def goalM : Nat := goal_336 &&& dom_336
def NN : Nat → Nat
  | 3 => 4
  | 4 => 24
  | 5 => 9
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdc88c341d06ae608cafbb6533662fb75
  | 4, 0 => 0xfda35008ea582277d68e219dd01b7e88cf6d1287c82f8071bc812eccabf3c296ab8e3c21a8ea4682a6d57b19a151a8f293114669870d5f35773732b9767002196ee98a775e26d8185c6408e75248462751ef252d3e1e2a1615c724c60539b890
  | 5, 0 => 0xed8a1f23e4690f30e2441e89e0a8eabebc812ecc7e4193965fbb00714b3af45d15c724c6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 24
  | 4 => 24
  | 5 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x5ed13b2c62405a44305e043
  | 4, 0 => 0xb55684c59ab4bd9cb4bda8c4b2c604bd9044bda644b55634b3c804bd9ab4bd9844b55e44bd8834bd9674bd9684bad014
  | 4, 1 => 0xb3d604bd9664bd9654bac614bd9a44b2d004bd9e44bbc814
  | 5, 0 => 0x17b3d6a5c5ecf5adecf591417b2c680bd9e44bd9eb4adecf5a1417b3d680bd9684
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000c000c0300030002000200c000c00000000030000000300000080808080808080a02020200000000808000008080002000200020002008000800000000020000000200000040c040c040c040d0101010101010100c000c000c000c000303030303030000c0c00000c0c00000003030303
  | 1 => 0x303030302020202c0c0c0c0000000303000003030000c0c00000000000302020203020202c040c040c040c0701030100000000c0404040c04040701000003010000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xaef8d87f4dd21dd14df0a0fe19803b029be141fc33007604334003f00600e8006000074000015000c0000e800002a00180001d000005400300003a00000a8006000074000015000c0000e800002a03e7fffe2fffffabffcffffc5fffff57f51072780b22de22e7127bf039e3fc1f4e24f7e073c7f83e840045c0208dd02d
  | 1 => 0x7bffba3fdf722fd2f7ff747fbee45fa58ed840fc61c03e0b1db081f8c3807c14334003f00600e80ffffffffffffffffeffee8ff7dc8bf4bfffffffffffffffe3b6103f18700f82
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x504761e31496bcd0a08cc386012c69800010020800504200800b0900a414608fdeeffd7e8ff75e61049252450aaa348e021fc1003a9141282330e1804b1a6000040082001410802000c20001040802bee678f3fda72cf810880140b80450cafb89e1ceb69432fefffdbffff7f7df7179a034fa054c38fbedb6b6ebd5572d
  | 1 => 0x7ef77febf47fbaf308249292285551a47432fe582fd59e382000480001010417ef7fffbfe7ffefb525761eb1796bed80008010400282100484584a05e0a3860908b0940bc1470c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
def CN : Nat → Nat
  | 4 => 10
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeee935a0eb1dce78e1020bb8e0a8eabec817d58b72c7b7b24b3af45d3aad882738dee34305f0f84a
  | 5, 0 => 0xb301d67b5ffe5a232a9cc6690b8640c6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x28260
  | 5, 0 => 0x20
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_325 roots_325 4 s ws hint
  | 1 => checkCutEntry dom_326 roots_326 5 s ws hint
  | 2 => checkCutEntry dom_332 roots_332 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_336 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_325 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_326 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_332 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_336 goalM u ys) : RunD dom_336 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_336 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_336.map (· &&& dom_336)).sublists.all
  (rootCheck dom_336 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_336 roots_336 goal_336 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_336

theorem low_336 : Lower dom_336 roots_336 goal_336 6 := S_336.noCircuit

def dom_337 : Nat := 0x3333333333333333
def goal_337 : Nat := 0x22022233333222
def roots_337 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_337 : Lower dom_337 roots_337 goal_337 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 8, 12)] (by decide +kernel) (by decide +kernel) low_336

def dom_353 : Nat := 0x303000003030
def goal_353 : Nat := 0x2000003020
def roots_353 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_353
def pairsG : List (Nat × Nat) := [(4, 5), (36, 37), (4, 12), (45, 37), (45, 13), (44, 12), (4, 37), (4, 13), (36, 5), (44, 37), (44, 13), (36, 12), (45, 5), (45, 12), (36, 13), (44, 5)]
def r1sG : List Nat := [0x4, 0x24, 0x4, 0x2d, 0x2d, 0x2c, 0x4, 0x4, 0x24, 0x2c, 0x2c, 0x24, 0x2d, 0x2d, 0x24, 0x2c]
def r2sG : List Nat := [0x5, 0x25, 0xc, 0x25, 0xd, 0xc, 0x25, 0xd, 0x5, 0x25, 0xd, 0xc, 0x5, 0xc, 0xd, 0x5]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2d2d2d050505, 0x2c2c2c0c0c0c, 0x2d2d2d0c0c0c]
def goalM : Nat := goal_353 &&& dom_353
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
  | 0 => 0xff3ab6383018cfe7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x24a6cb4d7db2824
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_353 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_353 goalM u ys) : RunD dom_353 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_353 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_353.map (· &&& dom_353)).sublists.all
  (rootCheck dom_353 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_353 roots_353 goal_353 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_353

theorem low_353 : Lower dom_353 roots_353 goal_353 4 := S_353.noCircuit

def dom_354 : Nat := 0x3030303030303030
def goal_354 : Nat := 0x20002030303020
def roots_354 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_354 : Lower dom_354 roots_354 goal_354 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 4, 20)] (by decide +kernel) (by decide +kernel) low_353

def dom_360 : Nat := 0x3030000030300000
def goal_360 : Nat := 0x20000030300000
def roots_360 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_360
def pairsG : List (Nat × Nat) := [(52, 53), (61, 29), (52, 20), (60, 28), (61, 53), (60, 29), (52, 28), (60, 53), (52, 21), (60, 20), (61, 28), (61, 21), (52, 29), (60, 21), (61, 20)]
def r1sG : List Nat := [0x34, 0x3d, 0x34, 0x3c, 0x3d, 0x3c, 0x34, 0x3c, 0x34, 0x3c, 0x3d, 0x3d, 0x34, 0x3c, 0x3d]
def r2sG : List Nat := [0x35, 0x1d, 0x14, 0x1c, 0x35, 0x1d, 0x1c, 0x35, 0x15, 0x14, 0x1c, 0x15, 0x1d, 0x15, 0x14]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x343434141414, 0x3c3c3c141414, 0x3d3d3d141414]
def goalM : Nat := goal_360 &&& dom_360
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdffd4828
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3030000000000000c0000000c0000002020000020200000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ffff75d4c12
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x244a3539b3
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_360 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_360 goalM u ys) : RunD dom_360 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_360 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_360.map (· &&& dom_360)).sublists.all
  (rootCheck dom_360 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_360 roots_360 goal_360 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_360

theorem low_360 : Lower dom_360 roots_360 goal_360 4 := S_360.noCircuit

def dom_365 : Nat := 0x3030303030303030
def goal_365 : Nat := 0x20002030303020
def roots_365 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_365
def pairsG : List (Nat × Nat) := [(4, 20), (4, 5), (36, 37), (52, 53), (4, 12), (61, 29), (52, 20), (45, 37), (60, 28), (45, 13), (61, 53), (44, 12), (4, 28), (4, 37), (36, 53), (4, 13), (4, 21), (45, 29), (36, 20), (60, 29), (36, 5), (44, 28), (44, 37), (52, 28), (52, 37), (60, 53), (44, 13), (45, 53), (52, 21), (36, 12), (60, 20), (61, 37), (61, 28), (45, 5), (61, 13), (61, 21), (45, 12), (60, 12), (4, 29), (4, 53), (44, 29), (52, 29), (36, 28), (44, 53), (36, 13), (36, 21), (44, 20), (44, 5), (45, 28), (52, 5), (60, 37), (60, 13), (45, 21), (52, 12), (60, 21), (61, 20), (61, 5), (61, 12), (36, 29), (52, 13), (44, 21), (45, 20), (60, 5)]
def r1sG : List Nat := [0x4, 0x4, 0x24, 0x34, 0x4, 0x3d, 0x34, 0x2d, 0x3c, 0x2d, 0x3d, 0x2c, 0x4, 0x4, 0x24, 0x4, 0x4, 0x2d, 0x24, 0x3c, 0x24, 0x2c, 0x2c, 0x34, 0x34, 0x3c, 0x2c, 0x2d, 0x34, 0x24, 0x3c, 0x3d, 0x3d, 0x2d, 0x3d, 0x3d, 0x2d, 0x3c, 0x4, 0x4, 0x2c, 0x34, 0x24, 0x2c, 0x24, 0x24, 0x2c, 0x2c, 0x2d, 0x34, 0x3c, 0x3c, 0x2d, 0x34, 0x3c, 0x3d, 0x3d, 0x3d, 0x24, 0x34, 0x2c, 0x2d, 0x3c]
def r2sG : List Nat := [0x14, 0x5, 0x25, 0x35, 0xc, 0x1d, 0x14, 0x25, 0x1c, 0xd, 0x35, 0xc, 0x1c, 0x25, 0x35, 0xd, 0x15, 0x1d, 0x14, 0x1d, 0x5, 0x1c, 0x25, 0x1c, 0x25, 0x35, 0xd, 0x35, 0x15, 0xc, 0x14, 0x25, 0x1c, 0x5, 0xd, 0x15, 0xc, 0xc, 0x1d, 0x35, 0x1d, 0x1d, 0x1c, 0x35, 0xd, 0x15, 0x14, 0x5, 0x1c, 0x5, 0x25, 0xd, 0x15, 0xc, 0x15, 0x14, 0x5, 0xc, 0x1d, 0xd, 0x15, 0x14, 0x5]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x2d2d2d050505, 0x3d3d3d050505, 0x2c2c2c0c0c0c]
def goalM : Nat := goal_365 &&& dom_365
def NN : Nat → Nat
  | 3 => 3
  | 4 => 30
  | 5 => 10
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd3be32afc4a39bc839325250
  | 4, 0 => 0xff809e38e3ccf53bcc3977cbca7b7a42bde7e996b6496edfb572d527add45a70823537a27e14c4f76f54f84666d28b0c66bd986b57c17ad654b1b14650cd8f7f4c3c9cd74ba22f3f48587b1044324c9541d171ea395c5d7b393a120f310321a730c4fda02b2766a716aec63914a446db0e39b1ca08abca83
  | 5, 0 => 0xe3ccf53bd4d0d7a6b6496edfb6236c46add45a70875b86087ee671995a2e5af94948d49b0513586e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 24
  | 4 => 24
  | 5 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x83ca040524e3051a73
  | 4, 0 => 0xa3d814a41e54a30e14a49484a40e54b51454a45ec4a4587483d804a41eb4830e04a28a44b51ec4a45894b51874a41824
  | 4, 1 => 0xa4dec4a41454831404a30e64a49ec4a41ec4a49874a41874a28a14a41cc4a45454a40a34828a048b1404
  | 5, 0 => 0x14828a80a458a40520f625690629414830e9483d8a5a418a3ad20c525414831494831485
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc080c080c080c083010301030103010c040c000c040c003000300030003000c000c000000000020202020202020208080808000000002000200020002000404040404040404101000001010000000c000c000c000c003000000030000000800080008000800100010001000100000c0c00000c0c0000000030303030
  | 1 => 0x3030303030300000c0c0c0c080808083030303000000000c0c0c080c0c0c083030300030303000c0c08080c0c08083030000030300000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe7bb927f9cd41f41ffffffffffffffffdffe59feff507f473ddc93fce6a0fa0e7bb927f9cd41f408e44007e20081a811c8800fc40103502391001f880206a0b8ddffc0effbf2bf21b808814e2005206111b6018caf82f882202001180004800000000000000003088db00c657c17da08fee9163bfd4b800000c00001b013
  | 1 => 0x1fffffcfffff93fb3fffff9fffff27f67fffff3ffffe4fecf7ff967fbfd41fd1efff2cff7fa83fa35ff811fedc503f44bee022dd3880568
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbeff7fff7ff7ff7cbaa55dd592ba6dc5754abbab2574db88e29177524aa9b300000000000000001757aef3a7d6f9ab8002044045a032460c081344040a822045428862c14832a282051005029045078eb74456daab267b0d068885a054449a2ad511536a2c91c8201000100100106597481b52a8554b7ffbf77f74bf9b73
  | 1 => 0xd355bf276fbdd7b6eaf5de74fadf357000408808b40648cfffffffffffffffefbe5fff5fabf7de7eefffe7effffbf7b4d16fc95aaf5569
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 23 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 23 0 = true)
def wireS (i : Nat) := if i < 23 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 23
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
  | 4 => 11
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe7b11702d4d0d7a6b5e745eaa9ae2bf597aea1a6928003f468156c3765eff46d50e74f524948d49b1e70a19d
  | 5, 0 => 0xd6627b432b5138a1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xaaa26
  | 5, 0 => 0x8
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_353 roots_353 4 s ws hint
  | 1 => checkCutEntry dom_354 roots_354 5 s ws hint
  | 2 => checkCutEntry dom_360 roots_360 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_365 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_353 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_354 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_360 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_365 goalM u ys) : RunD dom_365 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_365 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_365.map (· &&& dom_365)).sublists.all
  (rootCheck dom_365 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_365 roots_365 goal_365 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_365

theorem low_365 : Lower dom_365 roots_365 goal_365 6 := S_365.noCircuit

def dom_373 : Nat := 0x3300330033003300
def goal_373 : Nat := 0x20033003200
def roots_373 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_373 : Lower dom_373 roots_373 goal_373 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000, 8, 12)] (by decide +kernel) (by decide +kernel) low_325

def dom_387 : Nat := 0x333300003333
def goal_387 : Nat := 0x22200003222
def roots_387 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_387 : Lower dom_387 roots_387 goal_387 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030, 8, 12)] (by decide +kernel) (by decide +kernel) low_353

def dom_397 : Nat := 0x3333000033330000
def goal_397 : Nat := 0x22000033330000
def roots_397 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_397
def pairsG : List (Nat × Nat) := [(48, 49), (52, 53), (57, 49), (61, 29), (52, 20), (48, 16), (57, 25), (60, 28), (56, 24), (61, 53), (48, 53), (48, 17), (56, 49), (57, 53), (60, 29), (56, 25), (52, 28), (48, 24), (60, 53), (57, 29), (48, 20), (52, 49), (52, 21), (56, 28), (60, 24), (57, 17), (60, 20), (56, 16), (61, 28), (61, 49), (57, 24), (61, 21), (52, 16), (61, 25), (56, 53), (52, 29), (48, 25), (48, 21), (56, 29), (48, 28), (56, 17), (52, 24), (57, 21), (52, 17), (60, 49), (56, 20), (60, 25), (57, 28), (60, 21), (61, 20), (61, 24), (57, 16), (61, 17), (60, 16), (48, 29), (56, 21), (52, 25), (60, 17), (57, 20), (61, 16)]
def r1sG : List Nat := [0x30, 0x34, 0x39, 0x3d, 0x34, 0x30, 0x39, 0x3c, 0x38, 0x3d, 0x30, 0x30, 0x38, 0x39, 0x3c, 0x38, 0x34, 0x30, 0x3c, 0x39, 0x30, 0x34, 0x34, 0x38, 0x3c, 0x39, 0x3c, 0x38, 0x3d, 0x3d, 0x39, 0x3d, 0x34, 0x3d, 0x38, 0x34, 0x30, 0x30, 0x38, 0x30, 0x38, 0x34, 0x39, 0x34, 0x3c, 0x38, 0x3c, 0x39, 0x3c, 0x3d, 0x3d, 0x39, 0x3d, 0x3c, 0x30, 0x38, 0x34, 0x3c, 0x39, 0x3d]
def r2sG : List Nat := [0x31, 0x35, 0x31, 0x1d, 0x14, 0x10, 0x19, 0x1c, 0x18, 0x35, 0x35, 0x11, 0x31, 0x35, 0x1d, 0x19, 0x1c, 0x18, 0x35, 0x1d, 0x14, 0x31, 0x15, 0x1c, 0x18, 0x11, 0x14, 0x10, 0x1c, 0x31, 0x18, 0x15, 0x10, 0x19, 0x35, 0x1d, 0x19, 0x15, 0x1d, 0x1c, 0x11, 0x18, 0x15, 0x11, 0x31, 0x14, 0x19, 0x1c, 0x15, 0x14, 0x18, 0x10, 0x11, 0x10, 0x1d, 0x15, 0x19, 0x11, 0x14, 0x10]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x303030101010, 0x343434101010, 0x383838101010]
def goalM : Nat := goal_397 &&& dom_397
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
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
  | 3 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x7e3bc4ef
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_332 roots_332 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_397 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_332 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_397 goalM u ys) : RunD dom_397 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_397 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_397.map (· &&& dom_397)).sublists.all
  (rootCheck dom_397 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_397 roots_397 goal_397 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_397

theorem low_397 : Lower dom_397 roots_397 goal_397 4 := S_397.noCircuit

def dom_402 : Nat := 0x3333333333333333
def goal_402 : Nat := 0x22022233333222
def roots_402 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_402
def pairsG : List (Nat × Nat) := [(4, 20), (0, 1), (48, 49), (8, 12), (4, 5), (36, 37), (52, 53), (0, 16), (8, 24), (32, 33), (4, 12), (8, 9), (40, 41), (57, 49), (61, 29), (52, 20), (48, 16), (45, 37), (45, 41), (57, 25), (60, 28), (56, 24), (45, 13), (61, 53), (57, 41), (44, 12), (0, 9), (32, 49), (0, 5), (8, 13), (48, 53), (4, 28), (4, 37), (0, 24), (0, 33), (8, 25), (0, 20), (36, 53), (4, 13), (0, 12), (32, 41), (8, 28), (0, 17), (4, 21), (8, 41), (32, 37), (36, 33), (45, 29), (48, 17), (56, 49), (36, 20), (57, 53), (60, 29), (36, 5), (4, 1), (56, 25), (8, 16), (44, 28), (44, 37), (32, 16), (52, 28), (52, 37), (40, 12), (44, 41), (40, 24), (40, 33), (48, 24), (48, 33), (60, 53), (57, 29), (48, 20), (52, 49), (44, 13), (45, 53), (8, 1), (32, 1), (40, 9), (52, 21), (56, 41), (4, 16), (36, 12), (56, 28), (60, 24), (45, 33), (57, 17), (60, 20), (61, 41), (56, 16), (61, 37), (61, 28), (45, 5), (45, 9), (61, 13), (61, 49), (57, 33), (57, 24), (61, 21), (52, 16), (45, 12), (57, 9), (60, 12), (61, 25), (4, 29), (0, 41), (32, 53), (0, 28), (0, 37), (8, 29), (0, 25), (0, 21), (4, 53), (0, 13), (0, 49), (56, 53), (44, 29), (4, 24), (4, 33), (32, 17), (8, 17), (40, 49), (52, 29), (40, 13), (48, 25), (40, 25), (32, 12), (36, 28), (4, 9), (36, 41)]
def r1sG : List Nat := [0x4, 0x0, 0x30, 0x8, 0x4, 0x24, 0x34, 0x0, 0x8, 0x20, 0x4, 0x8, 0x28, 0x39, 0x3d, 0x34, 0x30, 0x2d, 0x2d, 0x39, 0x3c, 0x38, 0x2d, 0x3d, 0x39, 0x2c, 0x0, 0x20, 0x0, 0x8, 0x30, 0x4, 0x4, 0x0, 0x0, 0x8, 0x0, 0x24, 0x4, 0x0, 0x20, 0x8, 0x0, 0x4, 0x8, 0x20, 0x24, 0x2d, 0x30, 0x38, 0x24, 0x39, 0x3c, 0x24, 0x4, 0x38, 0x8, 0x2c, 0x2c, 0x20, 0x34, 0x34, 0x28, 0x2c, 0x28, 0x28, 0x30, 0x30, 0x3c, 0x39, 0x30, 0x34, 0x2c, 0x2d, 0x8, 0x20, 0x28, 0x34, 0x38, 0x4, 0x24, 0x38, 0x3c, 0x2d, 0x39, 0x3c, 0x3d, 0x38, 0x3d, 0x3d, 0x2d, 0x2d, 0x3d, 0x3d, 0x39, 0x39, 0x3d, 0x34, 0x2d, 0x39, 0x3c, 0x3d, 0x4, 0x0, 0x20, 0x0, 0x0, 0x8, 0x0, 0x0, 0x4, 0x0, 0x0, 0x38, 0x2c, 0x4, 0x4, 0x20, 0x8, 0x28, 0x34, 0x28, 0x30, 0x28, 0x20, 0x24, 0x4, 0x24]
def r2sG : List Nat := [0x14, 0x1, 0x31, 0xc, 0x5, 0x25, 0x35, 0x10, 0x18, 0x21, 0xc, 0x9, 0x29, 0x31, 0x1d, 0x14, 0x10, 0x25, 0x29, 0x19, 0x1c, 0x18, 0xd, 0x35, 0x29, 0xc, 0x9, 0x31, 0x5, 0xd, 0x35, 0x1c, 0x25, 0x18, 0x21, 0x19, 0x14, 0x35, 0xd, 0xc, 0x29, 0x1c, 0x11, 0x15, 0x29, 0x25, 0x21, 0x1d, 0x11, 0x31, 0x14, 0x35, 0x1d, 0x5, 0x1, 0x19, 0x10, 0x1c, 0x25, 0x10, 0x1c, 0x25, 0xc, 0x29, 0x18, 0x21, 0x18, 0x21, 0x35, 0x1d, 0x14, 0x31, 0xd, 0x35, 0x1, 0x1, 0x9, 0x15, 0x29, 0x10, 0xc, 0x1c, 0x18, 0x21, 0x11, 0x14, 0x29, 0x10, 0x25, 0x1c, 0x5, 0x9, 0xd, 0x31, 0x21, 0x18, 0x15, 0x10, 0xc, 0x9, 0xc, 0x19, 0x1d, 0x29, 0x35, 0x1c, 0x25, 0x1d, 0x19, 0x15, 0x35, 0xd, 0x31, 0x35, 0x1d, 0x18, 0x21, 0x11, 0x11, 0x31, 0x1d, 0xd, 0x19, 0x19, 0xc, 0x1c, 0x9, 0x29]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x2d2d2d010101, 0x393939010101, 0x3d3d3d010101]
def goalM : Nat := goal_402 &&& dom_402
def NN : Nat → Nat
  | 3 => 4
  | 4 => 36
  | 5 => 79
  | 6 => 121
  | 7 => 10
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe35ba177e0a75c0cb25c52202fdc3ae3
  | 4, 0 => 0xfe91dc08fd2cb758fc84ec6ffa90a69ef47fb699eed2f3cee85869deb3fc02a5b03a7feeb003b5239e37f79c9dd946e49d8dd30b90a54ca48da5d4f7861874367bd0ff2a6e254f426b450b126a74250368e8c0ff68c03cbd688252f35414738553ebef4345f47bef437c4a6f3accebb334b3bace2da19b4e23d65ba91ce6dd231bbfbeca0779901d03c9cffa0291c9dd
  | 5, 0 => 0xc963492cc5f5234fc3a531e0c330a410c2cce36ec26e32b6c240d00fc1e56f3fc1e21f57c0645cfbc03186f9b44a0874b3448e8baf7648c1ab5d397fa7356651a68ed805a630274da5f628f6a5e4b3749d65c62b9d0bcb2e96ea8ed895fcb5608da06e948cfc06528c25050a8b84ec7a8ae15cef889689fb7bee4b877ad19813767c2fab7517cdda74b91d227458275f69c3dd4864aac6335eecaee75eeada595d9e43545c6dc5d2571ac81f53f636ab528350d64a43579344e4ee3144a534b64441741443e2c35c427ce358402864d23fc9b41a3fb0194839155ebe35be991a2d75a4bc122553430ae8aa460a105bd40984487507d3b0170774ff5f02e78707
  | 5, 1 => 0xfc7626e0f729d437f71871dff6b9c127f4028019ef99dfe8ea34cd63e6bdf235e1ad33e4de4addb1d6aeaeefd5607fe9d28ecb3ad0d20906d045f5a7
  | 6, 0 => 0x93383d5892bc0a078e58c91a8328787c7f6599de7e8c62627d0dd743788d0285782e51cd721abdb17043915d6ed843656b3e973e69393e0e68c5b7706711cf2a6685bbcb61c1332d5dcf7d955c2c0a365b9ff6d7529a37fc523d81b051b16e514d74c1dd4c65983e4c06e78649ca3bc94637ada745ab9a4844460e5c44265af944099ede4405c447437d8b7f42e5c3df42871327419231bb412fc6e540a3b3863e0a75e93b801f05390efd913848117737bbfe183537f89933054d3b327939dc30ead9672cd1ca252c9b71eb2c3cc1332a0015762962e93a2682b4e4256e45e721232dd11f691af11b386f901944d73e0b8b0e640afefb0505cb228a04c36f20
  | 6, 1 => 0xfdf10938fad67edcf7f0c051f71871dff6b9c127f68c5e80f62dadc8f47d156af09884d1ee5bd914eaadceb4e7ad1545e72101e6e7146636e708ad03e702f0b4e6a9fc4be68852d7e66f4d47e4f948cde46d508ee3c1d732dff5a6efdf058f58d71af2a0d5faf238d59c4180d3b21256d35f95c3d21a5b9ecc003137c8bb3d64c73718d2c57e2f84c2a4578bc1ca31ebc13e1e8cc0e48d2fb9bca21db79a6cebb750cc4db70e598cb6ac893fb67a6c83b61bbbcbb479dde1b3df100eaf7648c1aeea3562ae1a988cad8e852dabd57362a9550c6ba323d1d69f6683e597d0469897443339
  | 7, 0 => 0xe3c1d732e335c3d3dda09adcd3b21256c2a4578ba323d1d6653667d8390efd912f8f29321944d73e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 32
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe538d300f5ca5300f520d372583834
  | 4, 0 => 0x7a5838247ae468747adcb0847a5890247ae490d47ae548d472e108d4629cb8d47ae4f0d47add61d47ae4b10482e4f1647a8468247ae501647ac468846e74b014
  | 4, 1 => 0x7ae4e8d486f4e8d4725890147ae561d47ac51974728468147a746864627468147a7468b472e0b0747adce9547ac529d472e0b1247adce8d47a88b8d47ae4b0f4
  | 4, 2 => 0x7ae930d4725838147ae4b1147add71d4
  | 5, 0 => 0x7a60b070cac4c160e055eb142746abd2e589065625cb1202af58a630355eb1385cb2bd627cc1657ac46890eaf512130355d3742580aa130343015425848602af50971a1958a12e340abd74dd7215
  | 5, 1 => 0x7ae9ba11aaf508d121958a11a240ac16278b9657ac4e962aaf589b2e355eba62343abd6280b9657ac509a2caf5ca12c355eb14684c2bd625cb1157ac55a12caf589d2c355eb132343abd6484c165
  | 5, 2 => 0x7ae908d0cae98a11a055ebc74846abd748468b57ac54971aa01eb942351eb942589abd74dd09557ae58a11aaf5ca12c495eb13c5c6aa13058301500f589d1a8f58aa42255eb94258aabd6274b125
  | 5, 3 => 0x7adcd972caf5cb12c495eba6e583abd6484c0d57a606870cac4c0d0e055e96121c32bd625cb0f5625848702b05eb13a595eb12e343abd627cc0d57ae509628af58981a1d5eb12e486abd6e84e965
  | 5, 4 => 0xf58a8303561bd74846abd426068656284c0d02af58213035403d6e74b2007ae4b0747a846860aac53a130355ebc745892bd62b8e96500f5c9624905eb942595db142606abb6284b095
  | 6, 0 => 0xf58982c1d403d625cb12582f50982c19a0b14260b01682f58a12e59a0b14260b1567add7a13059a03d6284c1667ac50961a259ebc6260b12682c509e3059a0bd6284c1667ac509b30359eb1426cb0967ac50a030599eb76260b076
  | 6, 1 => 0x7ac50981a059eb762b909867ac509612059eae4260b06662b90982c05a1bd4260b1367ac50982a359eb14258a8967ad98a130599eb56284c1667add8a13059a1bd6284c0d686f58a12c259eb1426068c67ac509e30359eb14278b096
  | 6, 2 => 0x7ac5096121d803d628468957ef58a130599eb1426098d67ac509626259eba6284b0d67ac509824359eb1425890967ac50982c299eb74260b0666ec50982c059eb76284b96684f58a13035a13d6284b0967ac54a130359eb14260b0e6
  | 6, 3 => 0xf5d3142355eb15a84c1667ac4c162a1d9eba6284b1267acd8a13059a13d6260b1267ac50982c11803d4260b06500c50982c055eba6284b1567add09b30599eb1305868767ac50982c019f3d6284c0d67ac50982c3d9eb142606876
  | 6, 4 => 0x7add8a12c259eb14260b0c67a84c161a1998a1305868167ac509e30599eb1425cb0d600f58981a1d403d625848757ac572130359eb15c84b09688f58a130599eb1305898767ac50982c359eb13058907682f58a13035a0bd6284b096
  | 6, 5 => 0x7a84c162a1998a13058a8167ac50982c499eb1425cb1567ad18a130599eb1426068a682f5d3142599eb15c78c1667ac50982c059eb14260b1567ac57a130359eb15e84b0967add0982c4da1bd6284c1667add8a13035a0bd6284c156
  | 6, 6 => 0x7ac50972c4d9f3d6284c1667ac50981a199eb1425848667af18a130359ea1305890667ac50981a2d98a1305890167af18a12c259eb15c60b12682f58982c1d9eb1425cb12600f58a130355eb14270c1667ae98ae42599eb76284c156
  | 6, 7 => 0x1eb36284c0d67ac50982c45803d74dd096500f50981a1940314260681500f5096121940314258481500f58a12e3558a130589816
  | 7, 0 => 0xf58a13035403d6284b0957ac50982c4d9eb14260b1267ac50982c559eb14260b0d600f58a130595eb76284c1667ac57213059a0bd6284c166
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x44cc44cc44cc44cd111111133333333444444444444444511111110000000044440000444400011001100110011000c0c0c0c0c0c0c0c03303330033033300cc00cc00cc00cc0003333000033330000c0c00000c0c000011110000111100000ccccccccccc00003330000033300000000cccccccc000000011111111
  | 1 => 0xcc00cc0044004403300330000000000cc00c000cc00c003300220033002200cc000000cc000003222300032223000c0ccc0ccc0ccc0cf030303030303030c000c000c000c002222222222222222888888880000000222220002222200088880000888800022002200220022008800880000000002200200022002000
  | 2 => 0xcccc000000000003322332233223322cc88cc8800000003322322233223222cc88c080cc88c083322222233222222cc44cc44cc44cc47311331133003300cc44cc4400000003311330033113300cc44c444cc44c447311300033113000cc444444cc444447311000033110000cc00cc00cc00cc03300330022002200
  | 3 => 0xcccccccc88008803333333311111111cccccccc00000003333330033333300cccccc0000000003333303033333030ccccc000ccccc003333300000000000cccc8888cccc888b333222233330000cccc888800000003333220033332200cccc4444cccc4447333111133330000cccc0000cccc0003333000011110000
  | 4 => 0x3333333333332222cccccccccccc0003333333333003300cccccccc8888888b333333322220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffffd200a7fddffff77ffffe319fffffffffd200a7fddffff77ffffe319fffffffffd200a7fddffff77ffffe319fffbfa6011200a779dffeb761204a3192640502001200a660dc30930000403180440ac6081000a65513c7921208223019081ee3bf88c0925c6f498b379e7d293b8efff9ffc20001bccf79657ffffc019ffff539f7c20001a8cc38656df7dc0186f7fafdffc40c099f03cf64ffffbe461fbbe01c40440c0983008664c86182460431fafdffc000019d03cf647fffbe001fbbfaf9ffc000019c0349647fffbc001fbbfaf9ffc000019c0349647fffbc001fbb4059fec00000840001401edfb4000d9b4059fec00000840001401edfb4000d9b
  | 1 => 0xac6083dfffe5733c79a920823fe79080a86003dfffe5333c69a800003fe70000006003dfffe4330869a800003fe60000002003dfffe4230009a800001fe600000020039f3f64030009a000001b860000004003dff7c03308618800003de6000f53df7f73f6dabdcbe75edf7ded7c6f7e11c40773f6da390b674c86182d6c471000400353f6c03108610800002d640000000002dff5802200008800001ce60000000002dff5802200008800001ce60000000002dff5802200008800001ce600000000029f350002000080000018860000000002dff5802200008800001ce60000000002dff5802200008800001ce60000000002dff5802200008800001ce6000
  | 2 => 0x502003bf3f660fc309b000041b9e0440ac6083dfffe5733c79a920823fe79080a86003dfffe5333c69a800003fe70000006003dfffe4330869a800003fe60000006003dfffe4330869a800003fe60000002003dfffe4230009a800001fe6000ffffffffffffffffffffffffffffffffbfe6093fffff7fffffbff3286bfffb6cbfa6013fffff7bfffebfe1204bfff2640fc6083ffffe77fff79b920863fff94cffffffffffffffffffffffffffffffff0506003ffffe63fcb69b800043ffe044fffffffbf3f7fdffffff7fffffb9ffff0502003bf3f660fc309b000041b9e0440ac6083dfffe5733c79a920823fe79080a86003dfffe5333c69a800003fe7000
  | 3 => 0xbfa6013fffff7bfffebfe1204bfff264ffffffffffffffffffffffffffffffffbfa6013fffff7bfffebfe1204bfff2640fc6083ffffe77fff79b920863fff94c0f86003ffffe73fff69b800043fff044e51e407fffffe3fcb6ffc861c3ffe4750506003ffffe63fcb69b800043ffe0440506003ffffe63fcb69b800043ffe0440502003ffffe62fc309b800041ffe0440502003ffffe62fc309b800041ffe0440502003ffffe62fc309b800041ffe0440502003ffffe62fc309b800041ffe044fffffffbf3f7fdffffff7fffffb9ffffbfa6013bf3f779fffebf61204bb9f2640502003bf3f660fc309b000041b9e0440502003bf3f660fc309b000041b9e044
  | 4 => 0xbfa6013fffff7bfffebfe1204bfff264bfa6013fffff7bfffebfe1204bfff264bfe6093fffff7fffffbff3286bfffb6cbfa6013fffff7bfffebfe1204bfff264bfa6013fffff7bfffebfe1204bfff264
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x30fb6717e7bfaedf7f6f6eb7dab3a7ff7f6cba7f9eb7bd655bf58edab679cd9b3008021682a780455b04029282318589000000000000000000000000000000002008020282a680451b0402128031818130080214820700055200028282300508ccf910aae8dcdc8f89c3550e0d2d3b86c0f3658b6df8fedaad6f7d355d87baf700f3650365b8aeda2d6f6c355883a2f7d210849c5d495d0ae46071c537461e3a1200841415010100642020c13242043810000014000100004000008002000408ff7cbeffdffffd6ffff5ffdfb77fdfbbc01004884d485c0aa460710515061a327f6cba7f9eb7bd655bf58edab679cd9b3008021682a780455b04029282318589
  | 1 => 0xb008029482474005d200138283341508800000800040400080001100010410003f0c9a7492070125529082caa2784508ef0c9ae89a4651259290934aa57c59002d0c1a60820600251290820a803841003fe7fb75321323b0529b8ee8ead8644c33f7ef5777bbaffa7f7feef5fad3e6ff3306ef5517232370763caaf1f2d2c47933048a5412030120521082c0a2504408cff7fde97d587fbaa4fbfd6d7dce7a76809345806148429aa40a7125498632640fe7f961301023b0009b8c6868c860440de77961201022b0009b8c2848886044cf0498e81840512080909148254c5800800000800040400080001100010410000f049860100001200090804820484000
  | 2 => 0x83410020000290000a002048802044fffffffdff5f7fbff6fbffeffffe7f7e809345806148429aa40a712549863264fffffffdff5f7fbff6fbffeffffe7f7e3fefff75b71723b576bbaeebfafa657cefffffe9ff5e7fbfb6fbff6ffdfe7b76ff0c9afe9ae7d165db9493daa77ddd89ff0c9afc9a475125d29093caa77c5d0880000080004040008000110001041000ff0c9afe9ae7d165db9493daa77ddd893f0c9a7692a781655b9482daa279c5893f0c9a7692a781655b9482daa279c5893d0c1a7682a780655b94829a8239c5892d0c1a6282a680651b94821a8039c181ff0c9afc9a475125d29093caa77c5d08cf0498e81840512080909148254c5800
  | 3 => 0xcf97dde8794853baa49af16d6dce7a64b09b4796e3efc2dfff0e73b7cbb7b7ed809345806148429aa40a712549863264ffeffbffbaf7f3f5db9f9ffaeffdfdcd8083418020404290800a1120498430443fefff77b7b7a3f57fbfaefbfafbe5fd3feffb77b2b7a3f55b9f8efaeaf9e5cd0083410020000290000a002048802044efffffebfffeffffbfffff7ffdfffbf7adff7fe3e3fee2ffbf9fff3fc9bff3e5809345806148429aa40a712549863264efeffbebbaf6f3f59b9f9f7aedfdf9c53def7b77a2b7a2f55b9f8ebacab9e5cd2def7b63a2b6a2f51b9f8e3ac8b9e1c52def7b63a2b6a2f51b9f8e3ac8b9e1c5208b4302a2a682d51b0e0232c8b1a1c5
  | 4 => 0xefffffebfffeffffbfffff7ffdfffbf7adff7fe3e3fee2ffbf9fff3fc9bff3e5ff9fdffcfb4f53bff69af3efeffe7f6ccff7fde97d587fbaa4fbfd6d7dce7a768df77de1615862baa49bfd2d498e7264
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840000091020001840800061010001840000051020001040000021020000840400021000000001400000040000000c0000002000000040000000
  | 1 => 0xd5120806504d20100234408004d10100130400004910300120410004810100048404000e10200038404000e10000028408000a101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 69 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 69 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 69 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 69 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 69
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
  | 4 => 19
  | 5 => 99
  | 6 => 87
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf4955840ef99dfe8e1a41482d5607fe9c7690c95b5761f25aa6f74019d0bcb2e8ae15cef88a53df565ab94e6626055b95fa4049e507bb31e3398b99a314d463a1f0263b11e805bd40c55ed95
  | 5, 0 => 0x9306806390fc1e5e8fa08a648a9ca337894840bd88e9900586f57aa585cd7eaa7deab7867d614d2f79307ca2789e64dd788d0285782e51cd75f1a610757710bf752d4e9374f24493718022f16b20111f6ab736226a13d5ed683282db653667d863029a1262a3e95a6263164362283dbc61c1332d5e1b6f145619870855d979474f64abbc49dc98d444c4ad2d3e8a06443c9d8fd83c1906743bef9a03394ecc39394b7909316e128030ead9672cd1ca252ae8076b27a4b7f32759441a247e2f4921d2ead81eda56d11ce9147f1ca8e4481b6070f414b204d314accdfe122c788211cdc7ca0d9995b00a972e00086a0b4b064b4e4405ec9d8c03c451b9029e171e
  | 5, 1 => 0xfcec38a9fadcc9c6f7f0c051f68c5e80f62dadc8f47d156af258f18df161040fefc034a5eaac28c3e9ab8079e8d91d2ee3c1d732e335c3d3e0613f8dd6c72b94d464e8a1d41e7cdad3675788ce376ebfca8a4f64c9b2e8a2c6e0c0b5c6597ed7c18c9ba5bfc5ac50bf4a2f60aff981daaeea3562a9d4d7aca767296ca1d053cc968a3dcd967023cf93383d58
  | 6, 0 => 0xd0da2292cc9e836fc979af31c7ac3e4dc7902569c5ba9f02c50133acc2be4c71bd4d74f1b4e69fc1b4d3ee5bab5134f3a84525ffa5e25b97a4d17b18a34919459ad404d699574d21938a29818d1701028cff9f0a8b14505d7dffc10e7d1812c8761bee3675f1a610744bcd4e72d594b5704f405f70235e056c6881536921a5eb6888f6dc6877815a66c80b75653667d864c593d55ee01e1c4fabff654e47719d4b29f2c9473ecbde444e756c43bc545e438ca306433ec2914149bbcb404a676a36487f0131bc29e331a0703c2f8f29322d299f7e26460bbe2329fa632100ebab1acbddc7195f743014accdfe12d2c48d124c7d47121598db08f8b390086a0b4b
  | 6, 1 => 0xfed5ddd5fd3c3506fb439ac1f66afed4f4a6a8c5f2f4b397f256cf10f2500e80f21735f1f0f73589eb4b7578eb3fc7b9eaf3f0ade8865fd0e88563b7e5537acfe335c3d3e054aec2dea8d90cdda09adcdd262fd3d234bf31d210ff83
  | 7, 0 => 0xe054aec2c2be4c71938a298136487f01
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x15c54e018320a229705c5fbc
  | 5, 0 => 0x415d97c8d41a11b9d6c4124c2281e17c8a8319c07022d324a930a094508ec0c025bb51a64807c8d8
  | 5, 1 => 0x140e7c8c540908c1d8dd99663352e6b90942d37c1928
  | 6, 0 => 0x2000318c00188c3708c0018042000000002008441900122004400434110300003000400184021800
  | 6, 1 => 0x86320c020108a220653000322400
  | 7, 0 => 0x10800
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_336 roots_336 6 s ws hint
  | 1 => checkCutEntry dom_337 roots_337 7 s ws hint
  | 2 => checkCutEntry dom_365 roots_365 6 s ws hint
  | 3 => checkCutEntry dom_373 roots_373 5 s ws hint
  | 4 => checkCutEntry dom_387 roots_387 5 s ws hint
  | 5 => checkCutEntry dom_397 roots_397 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_402 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_336 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_337 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_365 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_373 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_387 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_397 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_402 goalM u ys) : RunD dom_402 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_402 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 72 ≤ i → i < 79 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 79 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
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
private theorem z6_120 : ∀ i, 120 ≤ i → i < 121 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 120 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 121 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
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
def RootG (s : Nat) := ((roots_402.map (· &&& dom_402)).sublists.all
  (rootCheck dom_402 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_402 roots_402 goal_402 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_402

theorem low_402 : Lower dom_402 roots_402 goal_402 8 := S_402.noCircuit

def dom_471 : Nat := 0xf0000000f0000
def goal_471 : Nat := 0xa000000030000
def roots_471 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_471
def pairsG : List (Nat × Nat) := [(19, 51), (48, 49), (50, 51), (48, 16), (19, 17), (18, 16), (18, 51), (48, 51), (48, 17), (19, 49), (18, 17), (50, 49), (50, 16), (19, 16), (18, 49), (50, 17)]
def r1sG : List Nat := [0x13, 0x30, 0x32, 0x30, 0x13, 0x12, 0x12, 0x30, 0x30, 0x13, 0x12, 0x32, 0x32, 0x13, 0x12, 0x32]
def r2sG : List Nat := [0x33, 0x31, 0x33, 0x10, 0x11, 0x10, 0x33, 0x33, 0x11, 0x31, 0x11, 0x31, 0x10, 0x10, 0x31, 0x11]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x121212101010, 0x131313101010, 0x303030101010]
def goalM : Nat := goal_471 &&& dom_471
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe22bca48c79815fe
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000000000c0000000c0000a0000000a00005000000050000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x998efe752211ddee
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4ac700c5cfd73028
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_471 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_471 goalM u ys) : RunD dom_471 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_471 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_471.map (· &&& dom_471)).sublists.all
  (rootCheck dom_471 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_471 roots_471 goal_471 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_471

theorem low_471 : Lower dom_471 roots_471 goal_471 4 := S_471.noCircuit

def dom_472 : Nat := 0xf000f000f000f
def goal_472 : Nat := 0xa000a00030002
def roots_472 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_472 : Lower dom_472 roots_472 goal_472 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0000, 0, 16)] (by decide +kernel) (by decide +kernel) low_471

def dom_475 : Nat := 0xf000f000f000f
def goal_475 : Nat := 0xa000a00030002
def roots_475 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_475
def pairsG : List (Nat × Nat) := [(19, 51), (0, 1), (48, 49), (50, 51), (0, 16), (3, 35), (32, 33), (34, 35), (48, 16), (3, 1), (19, 17), (18, 16), (3, 51), (32, 49), (32, 35), (34, 51), (0, 33), (18, 51), (48, 51), (0, 17), (2, 35), (3, 33), (2, 1), (48, 17), (34, 33), (32, 16), (19, 35), (48, 33), (3, 17), (19, 49), (2, 16), (50, 35), (32, 1), (18, 17), (50, 49), (19, 1), (50, 16), (19, 16), (2, 51), (32, 51), (0, 35), (0, 49), (48, 35), (32, 17), (2, 33), (3, 49), (18, 49), (18, 35), (2, 17), (34, 49), (19, 33), (18, 1), (34, 1), (50, 33), (34, 16), (50, 17), (3, 16), (48, 1), (0, 51), (2, 49), (18, 33), (34, 17), (50, 1)]
def r1sG : List Nat := [0x13, 0x0, 0x30, 0x32, 0x0, 0x3, 0x20, 0x22, 0x30, 0x3, 0x13, 0x12, 0x3, 0x20, 0x20, 0x22, 0x0, 0x12, 0x30, 0x0, 0x2, 0x3, 0x2, 0x30, 0x22, 0x20, 0x13, 0x30, 0x3, 0x13, 0x2, 0x32, 0x20, 0x12, 0x32, 0x13, 0x32, 0x13, 0x2, 0x20, 0x0, 0x0, 0x30, 0x20, 0x2, 0x3, 0x12, 0x12, 0x2, 0x22, 0x13, 0x12, 0x22, 0x32, 0x22, 0x32, 0x3, 0x30, 0x0, 0x2, 0x12, 0x22, 0x32]
def r2sG : List Nat := [0x33, 0x1, 0x31, 0x33, 0x10, 0x23, 0x21, 0x23, 0x10, 0x1, 0x11, 0x10, 0x33, 0x31, 0x23, 0x33, 0x21, 0x33, 0x33, 0x11, 0x23, 0x21, 0x1, 0x11, 0x21, 0x10, 0x23, 0x21, 0x11, 0x31, 0x10, 0x23, 0x1, 0x11, 0x31, 0x1, 0x10, 0x10, 0x33, 0x33, 0x23, 0x31, 0x23, 0x11, 0x21, 0x31, 0x31, 0x23, 0x11, 0x31, 0x21, 0x1, 0x1, 0x21, 0x10, 0x11, 0x10, 0x1, 0x33, 0x31, 0x21, 0x11, 0x1]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x131313010101, 0x121212101010]
def goalM : Nat := goal_475 &&& dom_475
def NN : Nat → Nat
  | 3 => 1
  | 4 => 13
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x65edbb12
  | 4, 0 => 0xd261a399cc3cd03ac5df47739e9958d1983bd00a7e1babf67a0c6d8077be232f73aee4b940fb48ae3bb62692236823631c4ddc00
  | 5, 0 => 0xa20b34f157b2db942e5ade2929c5ac2a23682363
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xda704
  | 4, 0 => 0xdb854a8714a8514da734da534d8744eda74d8544eda54fd854d8524da854dc854
  | 5, 0 => 0xda8755da8765da98750da8740da854
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000f000f0000f000f000c000cf000f00000000f000c000f000cf000a000f000af0000000f0000e000e000e000ec000c000c000ca000a000a000a80008000800085000500050005500000005000030003000300030000f0000000f00000000f000f0000000030003
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe5fd997f5f0ddb9beffff3ffffdbffb7179064ac5c270e67bfff47efdf69fada759c87d794c3e5b4ab310fab2183437cfff83f7ab94f54f9fff07ef5729ea90208405068402c42041080a0d0805887f7defebe5eff4ef52a8c4168886090c0c001f02151ac2acb54cef054de7cbc8e86f9b53a3d8f198400030000090012
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7bcfffedff7ffbfa709bdf12b4dfc3b4e137be2569bf876adc3eff6f69efdbdfffffffffffffffeb70dabd9ca3af477f5fffe7defffb77840085c08416d0a9fd7fff9f7bffedde10021702105b42a40a00018210004880140003042000910f7fef47ef7d25ead48f2542635c50b8b1ec841da964078963d9083b52c80f12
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
  | 4 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd8bf2c60cd2734154afec1eb4758d1754213af5929c5ac2a22ab64c7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_471 roots_471 4 s ws hint
  | 1 => checkCutEntry dom_472 roots_472 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_475 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_471 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_472 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_475 goalM u ys) : RunD dom_475 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_475 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
def RootG (s : Nat) := ((roots_475.map (· &&& dom_475)).sublists.all
  (rootCheck dom_475 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_475 roots_475 goal_475 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_475

theorem low_475 : Lower dom_475 roots_475 goal_475 6 := S_475.noCircuit

def dom_478 : Nat := 0xf000f000f000f00
def goal_478 : Nat := 0xa0003000200
def roots_478 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_478 : Lower dom_478 roots_478 goal_478 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 8, 9)] (by decide +kernel) (by decide +kernel) low_224

def dom_490 : Nat := 0xf000f000f000f00
def goal_490 : Nat := 0xa0003000200
def roots_490 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_490
def pairsG : List (Nat × Nat) := [(42, 43), (8, 24), (11, 43), (8, 9), (40, 41), (11, 9), (57, 25), (26, 24), (56, 24), (59, 43), (57, 41), (27, 25), (40, 43), (8, 25), (10, 43), (8, 41), (10, 9), (42, 41), (56, 25), (10, 24), (11, 41), (57, 43), (40, 24), (58, 43), (26, 25), (11, 25), (27, 43), (40, 9), (56, 41), (59, 41), (27, 24), (27, 9), (58, 24), (59, 25), (57, 24), (57, 9), (8, 43), (10, 41), (40, 25), (56, 43), (10, 25), (26, 43), (11, 24), (42, 9), (26, 9), (58, 41), (42, 24), (27, 41), (58, 25), (56, 9), (59, 9), (59, 24), (26, 41), (42, 25), (58, 9)]
def r1sG : List Nat := [0x2a, 0x8, 0xb, 0x8, 0x28, 0xb, 0x39, 0x1a, 0x38, 0x3b, 0x39, 0x1b, 0x28, 0x8, 0xa, 0x8, 0xa, 0x2a, 0x38, 0xa, 0xb, 0x39, 0x28, 0x3a, 0x1a, 0xb, 0x1b, 0x28, 0x38, 0x3b, 0x1b, 0x1b, 0x3a, 0x3b, 0x39, 0x39, 0x8, 0xa, 0x28, 0x38, 0xa, 0x1a, 0xb, 0x2a, 0x1a, 0x3a, 0x2a, 0x1b, 0x3a, 0x38, 0x3b, 0x3b, 0x1a, 0x2a, 0x3a]
def r2sG : List Nat := [0x2b, 0x18, 0x2b, 0x9, 0x29, 0x9, 0x19, 0x18, 0x18, 0x2b, 0x29, 0x19, 0x2b, 0x19, 0x2b, 0x29, 0x9, 0x29, 0x19, 0x18, 0x29, 0x2b, 0x18, 0x2b, 0x19, 0x19, 0x2b, 0x9, 0x29, 0x29, 0x18, 0x9, 0x18, 0x19, 0x18, 0x9, 0x2b, 0x29, 0x19, 0x2b, 0x19, 0x2b, 0x18, 0x9, 0x9, 0x29, 0x18, 0x29, 0x19, 0x9, 0x9, 0x18, 0x29, 0x19, 0x9]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0xb0b0b090909, 0x1b1b1b090909, 0x393939090909]
def goalM : Nat := goal_490 &&& dom_490
def NN : Nat → Nat
  | 3 => 1
  | 4 => 34
  | 5 => 29
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6b21cf02
  | 4, 0 => 0xff7f6bc3fa2d3292f9167098f4fedddaf3693803f3473bd2f2527609f23079d8f0c3185eec834143eb6c7f49ea2e76a6de6747b1d7a34d22cff1dd8cc90be6ccc039a1bfc001619cb91b6adcb542b4a5b42bf2abb0f09abea46990217e116f415fe75e9c5dfdbcfb590167dc3949c59933c008f63263ced919320cd4124c16140d14d893062ee1d3
  | 5, 0 => 0xff941af0f468f7d9e3caf7afe2b435b5beeb0ef5b8051835a8db4d38a8b95107a1f55678888905ce836aab3c7c84b47c77f3bf65710dc8a56daa841566c48d55447e98dd3dba9e4e3d98a21d36d4a78e2c25b392253fbcd21b5a05d11a4343d714740f11135d4d170aee02fc062b902c043e9d15
  | 6, 0 => 0x65ab6c1c5ec5755c2e1c5dfa
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6f503
  | 4, 0 => 0xb38c04b416448396248b9684b38c14b39634720414b560b4718414de9c84b2c834de9c649b96849b9664b51c84b51c64
  | 4, 1 => 0x720a24b3dcb4d59044b18a44d39024718a24dda0b4d58c44d38c24b398b4b41c54d5a0e45a0824598824bd9c64b39004
  | 4, 2 => 0xcb9664b20a44
  | 5, 0 => 0xb396612d9cd5a16ce6acca0b3905406ace4202ce31501ab38c96ab9685b55cb3282cb41100e5a0480b2cc44039661259cb519756720eb6939685
  | 5, 1 => 0xb41cb4b396932d9683915cb41c4bbb39685dd9cb32eace5a16ce598abab39665c59cb42d9cb4116ce5988b672d025
  | 6, 0 => 0x2ce5a101672cc9672d075
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00050005000500f0000000f000000f00000000000000d0005000d000500c000c000c000c00c000c0000000000c0000000c000000a000a000a000a008000800080008005000500050005003000300030003000000f0000000f000000a0000000a0000000000f000f0000000000c000c00000000003000300
  | 1 => 0xf000f000f000000f000f000c000c00f000f000c000000f000f0008000800f000f0003000300f000f0000000000f000c000f000c00f000c000c000c00f000c0000000000f0008000f000800f00080000000000f0005000f000500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfef7fe73dfefb77eca3fd6903f0279047985203a07ffbf3fdcffb9bfbfe47cf36954bb5a00c82080806ed901f2c005400c840ee6300e64190805cc201449cdefc4673fc66c1006e0c325aad204d700a5bf03f00080004200048425cc31c67a2b884b90638ca4520000100000a00a
  | 1 => 0xfff59ffbcc3fa3ffffbffffd7fd7ffd67fef30fe8efeccffef61f75ded1be71cd6eb7bda33ce3985d47fffd7fbdfa7f2ffffaff7bf4fe5ded11e614c0e837eda3fded03f9279047985203a07ffbfffdefffdb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x10880a80900304a5151d0d30a7080000000000000084405404801820005200940a40a000a4012814814000000000000077bbfabfb7fe7d0005200940a40a2110150120060bffeb7fdafd6fd56bab8bcb3d63dad75717967ac7bbd753f2d34a7a800000000000006f5d4fcb4d29ea
  | 1 => 0x73cfeeeffdffae428ac0d2cb5854851581a596b0a90a2b034b2d615fffffffffffffe428ac0d2cb58554a3eba3f63de380029004a052050005200940a40aa51f5d1fb1ef1c0014802502902a94547434c29c2
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x26881481001c2042840850800910212200184083080021020420000008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 28 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 28 0 = true)
def wireS (i : Nat) := if i < 28 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 28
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
  | 4 => 25
  | 5 => 28
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd429444cc71f987fab4f86e189d7de0180434a0c65ab6c1c5f1676cd5ec5755c58527c3e447e98dd3dba9e4e3d98a21d36d4a78e35f1e3c134db21c72a78ca492031bc9a1b5a05d11a4343d718a75dc71790bf4a14740f11135d4d1711d5b0cd01e14a74
  | 5, 0 => 0xff1e4fc9fb4eee99eaa134e7e72d6cd2e6e1a8afdc72df93b50ce645b08a95feaf9f47c7a7748aca9ff756979d3208a6938f11958847e349878293d080434a0c65ab6c1c5ec5755c589f318d533a530a48b43bea3f19e52f2e1c5dfa2d77c0692736673a24b913bf11d3f9bc0cef8abb
  | 6, 0 => 0x938f1195533a530a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x115823476d37590cab375907
  | 5, 0 => 0x101010010000100201000000011
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_224 roots_224 5 s ws hint
  | 1 => checkCutEntry dom_325 roots_325 4 s ws hint
  | 2 => checkCutEntry dom_478 roots_478 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_490 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_325 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_478 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_490 goalM u ys) : RunD dom_490 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_490 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_490.map (· &&& dom_490)).sublists.all
  (rootCheck dom_490 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_490 roots_490 goal_490 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_490

theorem low_490 : Lower dom_490 roots_490 goal_490 7 := S_490.noCircuit

def dom_491 : Nat := 0xf0f0f0f0f0f0f0f
def goal_491 : Nat := 0xa0a0a03030202
def roots_491 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_491 : Lower dom_491 roots_491 goal_491 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 49, 57)] (by decide +kernel) (by decide +kernel) low_490

def dom_498 : Nat := 0xf0f00000f0f0000
def goal_498 : Nat := 0xa000003030000
def roots_498 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_498 : Lower dom_498 roots_498 goal_498 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0000, 48, 49)] (by decide +kernel) (by decide +kernel) low_233

def dom_506 : Nat := 0xf0f0f0f0f0f0f0f
def goal_506 : Nat := 0xa0a0a03030202
def roots_506 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_506
def pairsG : List (Nat × Nat) := [(19, 51), (0, 1), (48, 49), (50, 51), (42, 43), (0, 16), (3, 35), (8, 24), (32, 33), (11, 43), (34, 35), (8, 9), (40, 41), (57, 49), (48, 16), (11, 9), (3, 1), (57, 25), (26, 24), (59, 51), (19, 17), (56, 24), (59, 43), (18, 16), (57, 41), (27, 25), (0, 9), (3, 51), (32, 49), (32, 35), (34, 51), (40, 43), (0, 24), (0, 33), (8, 25), (18, 51), (48, 51), (34, 43), (10, 43), (32, 41), (0, 17), (3, 43), (8, 41), (2, 35), (3, 33), (2, 1), (48, 17), (27, 51), (56, 49), (10, 9), (42, 41), (34, 33), (56, 25), (3, 9), (58, 51), (8, 16), (10, 24), (32, 16), (11, 41), (57, 43), (18, 24), (40, 24), (40, 33), (19, 35), (48, 24), (48, 33), (3, 17), (58, 43), (11, 35), (19, 49), (2, 16), (26, 25), (57, 51), (8, 1), (11, 25), (50, 35), (27, 43), (32, 1), (40, 9), (19, 25), (42, 35), (18, 17), (50, 49), (56, 41), (59, 41), (27, 24), (57, 17), (27, 9), (56, 16), (58, 24), (11, 1), (19, 1), (27, 17), (50, 16), (59, 25), (26, 16), (57, 33), (57, 24), (59, 49), (19, 16), (57, 9), (59, 35), (0, 41), (2, 51), (8, 43), (32, 43), (0, 25), (2, 43), (32, 51), (0, 35), (0, 49), (11, 51), (40, 35), (10, 41), (48, 35), (32, 17), (8, 17), (40, 49), (2, 9), (34, 41), (48, 25), (40, 25), (42, 51), (56, 43), (2, 24), (2, 33), (3, 41), (26, 51)]
def r1sG : List Nat := [0x13, 0x0, 0x30, 0x32, 0x2a, 0x0, 0x3, 0x8, 0x20, 0xb, 0x22, 0x8, 0x28, 0x39, 0x30, 0xb, 0x3, 0x39, 0x1a, 0x3b, 0x13, 0x38, 0x3b, 0x12, 0x39, 0x1b, 0x0, 0x3, 0x20, 0x20, 0x22, 0x28, 0x0, 0x0, 0x8, 0x12, 0x30, 0x22, 0xa, 0x20, 0x0, 0x3, 0x8, 0x2, 0x3, 0x2, 0x30, 0x1b, 0x38, 0xa, 0x2a, 0x22, 0x38, 0x3, 0x3a, 0x8, 0xa, 0x20, 0xb, 0x39, 0x12, 0x28, 0x28, 0x13, 0x30, 0x30, 0x3, 0x3a, 0xb, 0x13, 0x2, 0x1a, 0x39, 0x8, 0xb, 0x32, 0x1b, 0x20, 0x28, 0x13, 0x2a, 0x12, 0x32, 0x38, 0x3b, 0x1b, 0x39, 0x1b, 0x38, 0x3a, 0xb, 0x13, 0x1b, 0x32, 0x3b, 0x1a, 0x39, 0x39, 0x3b, 0x13, 0x39, 0x3b, 0x0, 0x2, 0x8, 0x20, 0x0, 0x2, 0x20, 0x0, 0x0, 0xb, 0x28, 0xa, 0x30, 0x20, 0x8, 0x28, 0x2, 0x22, 0x30, 0x28, 0x2a, 0x38, 0x2, 0x2, 0x3, 0x1a]
def r2sG : List Nat := [0x33, 0x1, 0x31, 0x33, 0x2b, 0x10, 0x23, 0x18, 0x21, 0x2b, 0x23, 0x9, 0x29, 0x31, 0x10, 0x9, 0x1, 0x19, 0x18, 0x33, 0x11, 0x18, 0x2b, 0x10, 0x29, 0x19, 0x9, 0x33, 0x31, 0x23, 0x33, 0x2b, 0x18, 0x21, 0x19, 0x33, 0x33, 0x2b, 0x2b, 0x29, 0x11, 0x2b, 0x29, 0x23, 0x21, 0x1, 0x11, 0x33, 0x31, 0x9, 0x29, 0x21, 0x19, 0x9, 0x33, 0x10, 0x18, 0x10, 0x29, 0x2b, 0x18, 0x18, 0x21, 0x23, 0x18, 0x21, 0x11, 0x2b, 0x23, 0x31, 0x10, 0x19, 0x33, 0x1, 0x19, 0x23, 0x2b, 0x1, 0x9, 0x19, 0x23, 0x11, 0x31, 0x29, 0x29, 0x18, 0x11, 0x9, 0x10, 0x18, 0x1, 0x1, 0x11, 0x10, 0x19, 0x10, 0x21, 0x18, 0x31, 0x10, 0x9, 0x23, 0x29, 0x33, 0x2b, 0x2b, 0x19, 0x2b, 0x33, 0x23, 0x31, 0x33, 0x23, 0x29, 0x23, 0x11, 0x11, 0x31, 0x9, 0x29, 0x19, 0x19, 0x33, 0x2b, 0x18, 0x21, 0x29, 0x33]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303010101, 0xb0b0b010101, 0x131313010101]
def goalM : Nat := goal_506 &&& dom_506
def NN : Nat → Nat
  | 3 => 3
  | 4 => 100
  | 5 => 437
  | 6 => 391
  | 7 => 45
  | 8 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe27debc27ebc8a6c5ac6fbed
  | 4, 0 => 0xa76a4b3ea4f06f20a4c586f2a4c0777ca3c1397ba3385340a1f3df0aa05515b59d1c7d499cdf932a9ab43d11951fd4f792db40aa8d0c35a28630e061858892b580a91d3c7314deaa72b44c896f9bc3b46f678b126f1f58b56e338cc36d8d1b856b2e9414634893865ce3f5f85bb939485b30226556616e51565629d1564c3cf455123588535725fe502c91cf4ffd69bb441964ff433dd845433a281a4185d9013ce168042f9590412a7fd03127848be5271f985126dfe8a0265affbd25568a3a24f2c8cc22c3c7cb215d6019209aafea19df2df51732ea0a163e311113a3320112df037d10c9ca070f005ae30e6a3f3a0c26a18a04ee9a4603bf64a103afcb9b
  | 4, 1 => 0xfd1aa86ffce5cad2fbefebbff76ec10ff6d83114f65baed6f5a3228cf2ddb4c5f2a48e33f25df755e58bf1a1e33fad1fe2e8446fe116953edf70f91fd31309d0d049b96fcd8b46abcd24b122c6fd7a84c5bf96ecc5297b43c0a4ba6ebe9e4ddcbd7540ffbc06aad3b6dd3b32b674e388b5c0468fb46f580bb3a506dbb3207387b0387f00b02abcf5b020d7acad3359e5
  | 5, 0 => 0x20eb061c20dfcfb3208a73fb205e24db1ffb0f711ea6025f1e9f6dee1e8a8bc61d71eb261d3b1d3c1c73701e1c09b4351a19b31119074c58187e37411849246b16979b7a1689f9af15ceb3ec15bb51a01591c9cd151a474714f48d0c1499158e1481371913ef8a9713bcff4c1251e94d112ef1ff1020f4030f8ad85a0ea7227b0dabdf3a0cfb88820bd82c060b8a00a80b6e8a0f0b20287e0ae0dc4a0ac7bc870aba1d6a0a47f8a60991b8e30976ce0308d4c56308739346081cbd5c07abe291073fdd2d06fdb15a053ff4f8052d22b405127f9d04ffe4ac04e13c8404ce6b110470c32d042754580409f154037f45fd02f150b402bf1d67021a00a8000a64cf
  | 5, 1 => 0x4d2ff9e64d020fe34c28ccf14bc540734b5c46b24a7952cd4a60a2e24a4bd7334915d38f48fbf0124808242247fa04cd46b50d9a445285bd42a1e6064250f843422aa1ce41651696413e6a0140ffd0b04069b5073f8e7f7b3f083c093eefe5873e64c8c93bdd0d003b2197e53838b90137be16d636e8385235822f293555229d34e0a659340707d333aaa2b5322c077c3149dcc02fb0310e2f93615b2f8f71d52f1363ff2ee5409f2ea95aee2e727d322d937f262d5cd7af2d218eae2c0477ea2aea9dd8295d4ce428eab5a3284b61c127d2150327a1041426e47c2426dc58bd2669de12266792d825a3a2b4251cb74a24847f5024125355235dfdc222c164d1
  | 5, 2 => 0x6dbda6e56d8ec9636ba1798f6b8892966b882bce6b778c376b6cb5356b37d7986901642667251ec066fbdc8066f7bb09666896d0652b4dda6407d0db63966e016371b53262f2776862e2186e6205c5c1619f0db66198249d5f4568e25ea19f915e9d81b35e111b6e5e048f185d9554845ce466f65c2d69ed5bb78ea45b9a7b125aa1a52e5972392f58e04bc4588b67045844c19d5843234e583d3c6c581cdb0f580251ed57c305b95713eda956ec9652547d37ad546b885453dbb95253d56cab537a389952e38ce2523b44e55232ffe052221e6751fb71d251ed40ca518caea950ec1ac3506f31774f58ce064f31d7294ee9c40a4e7c22e64e7425d44e2b3d27
  | 5, 3 => 0x9132cae19110c9558f8c5b458ee36bc58eb5f1d58e7838438e6ddeb68e6119ea8e4616f18e0f6f7a8df840808d3ee4208c862a8f8b913a208ace991389fd6d7988f751db883e8d8c87b2918687a58cc0877e1f79875457ae87517981871c75dd870ef9738639284685e0b6f785c0dafb851ae2708276886e822600b281d512ef810ff02280e93142807046c6800e34887ec2f3207e4bd1347d5267a97cbc4c007c719b447c70598e7c42e3847bf4df697a39052c75ccdf12759801757575b75a74bb0f6d74a22262743855f7743577ca73d4e5a971b0222871550e8b714145b7711d36e070cdf76c70bc5cd46fb496da6f5425e36f0bdbf86ed666356df697de
  | 5, 4 => 0xb5bd267ab5939ea7b58ff12bb58bda08b51c1c21b506f125b4263d0eb3d9e478b39eba34b3602ad8b3283b60b2d39e91b1eb6bf0b18cb37cb1399107b0b5684cb0387f00aee7ef30ae8ff6a4ae7a4e0cadc0ea9aadb94417ab25943baabbf244aa7eab1daa777df3a8c90613a8857ed2a847c6e4a750766ba52d0575a5145477a4f8529ba43d5a62a24f2369a2202264a201695ca19b3981a193c1cfa175aed5a05ae5d7a0330290a00c39a99db52bea9d90f1b69d1c7d499d0d85f09bdd3eb39bb184999a0f96bc99e0ef7d9998e3139692614d96925c8295805a4f94ece66094d5163794b99f9e93efa3009347ba2b92f1acbf91f95a1591e5459191715b76
  | 5, 5 => 0xe6c8419be66ecdd8e4b12021e3ecbabde2b137ece22c76a8e1d33e15e166eb70e106594fe0da0a2fe081dd57dfbb05a9df905455df01935edec11e46de72b95dddedd07add101e7edc859989dc6e84b4dbf30a8fdb11a1fdd834d999d7c73875d5962c9bd5707260d4c705bfd46b6febd436811dd433a2f0d3c4685cd2cdcea1d169603dcf953635cf871dbace3ca537cdca319dcb9c0dd2cb3602becb16ac7dc913ebb0c8d92831c8afa05ec7bbc281c6002842c5817108c544f5a7c4a339acc36d3608c33b02bbc26437f5c19d38dcbff46172bf249314bdadabb2bcd68255ba9fd054ba5dfad7ba380fa4b8b002efb8800c1bb830562eb6e0dfafb6470070
  | 5, 6 => 0xff46a382fee31704fe43c322fe1faf91fe12f048fe0663f2fdd0dd8afd1aa86ffca0eecffb25fab3fb0b5037f9da857cf8e901a3f86c0897f8341d9bf80426c7f7c4da93f75fb58bf68cdc48f664fa5bf5cb1b1cf55c8badf4da089cf4d890cef48b0bd1f482ed27f442dcdbf4268809f3b0eb10f322d4e0f2ac560cf223f341f16f869cf12d45dcf0edef9df03982f8f0341c32efa32496eeaad84bee0f647aedd8bd03ed42a15aed3d0f46ec2aa1cbebc7154deb66832ceaea2345e9d93238e86f7a5fe84dfa57e809f8fce6e5c366e6d49117
  | 6, 0 => 0x2c18e56929dfe903298b691928eab5a328b0079d285b7a5e278b0a2527882bf8259ca112249d6108242c4bb722f5b4632228958c220bc5662148cd0b21269123205f5cd2201e22751fc0070e1f892b981f642a4c1efd7a611e8a8bc61de8f2771daa893e1d70b7a61cd3fb931c311d641c2b97601c2b91e01bf81fe71b77253b168f11551675d0fd15ceb3ec14f1c1e414ecd21f14dd986c149ac900134a5f6112edf1a31282beb410c09413109756590fd568ce0f6570cf0df4595c0d874cda0c94d4dd0c3c68e60b6e8a0f085cecca072e6d8006b4a157063ff759053ff4f804c21b950433c9c6032722fd02afa41c023c783801ced714010aa0230057c363
  | 6, 1 => 0x52221e6751a864c750f52e1950ec1ac3506f3177502f1eb15013ab724ed3ea1d4dff576b4d132b0c4cc287fb4bc083924af2a4bb4a59f97d497e799e47e1077645c4120544c40fa44446364143e9109343c8e3204285d5e0420c1c4041ee819d418fe6e04091984e408ebacf4011cba03fdbde0f3f778adb3f4d42f43e33a7ab3d736d403d1380153cfbeaba396d0f6e3968b94337825386365552b83589534f357bb4323527c71d34cf5b2633c8943e337e6ca23310317a32a52d4f3292909a32197c1831a80ded3196c83a31477bcc308cb95d305ed37a303fb3372fc30dbc2f9001d92f4793972f1a1e3c2ea0649c2e2ef2f72da41d8f2cdb97702cc6bc06
  | 6, 2 => 0x7a1a64ce79dc0d6e793cddd978ecd3ef785a3f087683142d75ccdf12759f69ea75532572750d6dfb745375d273bd86da73a6e3e6734caeea7216ab4671053fa570a9fb976fb5e5516f141c856cec38966c6adc266c398a5a6c22ea506bd2c0496b6cb5356af2fb956a963e49698ce9a1690fdaa868e652d568d5cf9968c47544689a5c57686ed04f68342249667329dd661f6d8b65dcac6664112fd063b066636016b9655fecf3c65fa23d215ee844f85e0ea6725dd032dd5d9b55405d575b645c97c29a5b7c3a93593413fa5926928c586708a5577354e955f9eba95552ce9854ed644f5461b318541ee3ac5361ed29535eedd75307723952d8538252d4f05d
  | 6, 3 => 0xa81e7703a618ebbba576a76fa4533eb7a440a3cb9f7d55f99f19c97b9e3d16699d9cbb789cdb76109b5cad2a9b0cde449a68428199cd72c099365cf798b82ea697966802975839029751a491971f84ae96f76f9596d30ce6957f2ad694b99f9e92e607d592e3088391a63913912db88d9070356f8fb3395d8f97c61e8f5a09328e5804c98e0f6f7a8d8372178d7953d18cf80f258cf17ab48c9745b88c8e81a88c6f35ef8b1e069989f9e5aa89de142988c625e087d883a0861a5b40843c374b83d0b4bb83b3cd0a834cfdcc82e7ea63820f0c128209f08c81a1d5c07fe38c407f8756be7efba5877ea6b0717d6ee2cc7cfcc51a7c29bd067bf4df697bb1ae3a
  | 6, 4 => 0xd43dba4ad3ca6918d369d6f7d2fea408d148d800d0b2de2ad0514e22cfc6244ccf1bf316cee91731cd938a26cd10ba31cc759560cc37459dcbf3509bc9ace7e6c921681ac69cceeec59e75ecc4afaf1ac42e2091c21ed7f5c19326bec0066403bf5a3f77bf599e22bedcb4d6bec13e3dbd998066bc80dfc6bb7e93f7bb78fa15bb45bce6bb35572cba506588b9a5028db87fd6e2b84a9797b690e62fb68922d2b550f9beb5238496b3e83135b360184fb2eb6e51b1c33376b16d928db165a476b1591820b0f3593fb0c268edafdcf8fbaf39fffdac3e3dc0abeef6d2ab56daf5ab178ec1aaf0cfe1aa7d7eafa9ef0e9da9450e6ca911044da8536fd3a8488ff0
  | 6, 5 => 0xfdc187effd8f6569fd77d00efd1d9b12f9ffc893f996c049f8c06b2bf84f7a3ff7fe38daf77529c3f6d1380cf5f79986f5a3ac71f54135cbf2e432fbf295616cf223f341f212ad8ef1f08148f1c36120f0f1ad39f0dab8ceef6113a7ef2fc12eeeaad84bee2002e3ed42a15aed14ffe6ecc45cd5ec94cabdec5d70a4ebf51ee6ebc2586ceb305b7dea63800cea5bce57e9732949e74a6bf0e6188666e43a6271e37199b7e287aabae237f4cde1a27677dfe1b766df795fb5df04e371dcad02b8dca93faadca77cb4dbf30a8fdb7950efda4043a8d9da3894d9bb4c3ad9518d6cd931fa29d8ba77a3d86f6b78d77c92ccd753d634d6f7c868d6572792d568b773
  | 6, 6 => 0xffe05e8cffc92848ff1d491ffef176aafede5a23fe3b418ffdcc06fb
  | 7, 0 => 0xfe4558e9fdd207b7eab2f7e7e4fac21bdd329d31d55e7994d2dbdfc6d2502e8fd0c36bd4cf7e460ec921681abec13e3dbbadd7b2a576a76fa01711039f150c9a9dae82859d544d8995da5ee892cc13e389a9dbc0826ea7447cdff2217c29bd067bb0036678f12a1a6ecbae4369e39a5d5f90f1ee5dd032dd5bafac8c518fca974a25c1144638bc033a9ef4f8396d0f6e378eeb792f4793972d2ec19c240767321c2b91e0090c821008a582c606b4a1570447e247
  | 8, 0 => 0xcf7e460e0f0260ba
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6f040236f3c053a19e6f3
  | 4, 0 => 0x6b21060249369351f494936f3c49e87523547c6b3c214875c210645121060249e6b21064a49e936f4936a3c214938f876f493876f024a19e6b2149e5121064a39e936f4933c21114
  | 4, 1 => 0x9387806f4933c2b21493211f104906f3c0649387592149e9369214936f6b1f4936f3e3c493906f1f4936f1f1d4937d6b214a3936d3c48773210248e6b3c214936b210049c876f3c4
  | 4, 2 => 0x876d3c064936f1f09493876f4a493876f004937b69214a29e876f4876f0602493876d1f495936b2143c21100649e876f0646f3c060444e2104024936d693c46f6b3c064937e6f3c4
  | 4, 3 => 0x9e877633451211f0649e877433493846d3c4a3936f1f49e936f6b4936b3f3c49e876f33493876f1f49e93906f44e3504024877f6f3c4933c352b470513c0646f3c09064a1936f3c4
  | 4, 4 => 0x938f6b214936b2102493906d3c43c21180649e936a2149e8721174a36f3c0649351210249e96876f49593876f46b211f0643c2b21064876f3c0649e93211049b6b3c2149e93876e4
  | 4, 5 => 0x936d3c094693c2106487703c064936f3c1043c352b0649350210049387211549369211f4936f3c1d49e8752214938f876d49e936f094a09e876f49e93876d4958773214936d6b3c4
  | 4, 6 => 0x9e93876f4876f1f064936f3c0444e3c21054
  | 5, 0 => 0x93604a3509593875e211f5603c210906593876f4e1f59e9379210959369603c2159387763c2159e96875a215a3936f3c21593603509005875b3c2106500933c2110493875b35005603509060259e9687603359e938460215
  | 5, 1 => 0x938760211a5876021200659387523c21593876f601f5938757211f53c352e09065873c28210659e9660210959e87573506587603c230659e96875b2159593602109593904b3c215a3936b3c215877b6021065937e6b3c215
  | 5, 2 => 0x9387675721593733c2109593874e211f59e93874b2159e93904e2159e874e3506593843c35135a3933c211959387773c2154e3c350604593876f453c59e8735332c5663c2109065938f8721135938721130259e875733215
  | 5, 3 => 0x9357351f0950093876d3c49387574a35593603c350a587836021025876f603c06593876f3c32587573c21065938757350059e938721145a3934e211f587573506025875e3c210659e874e332159e932e21095876f4e3c065
  | 5, 4 => 0x93874e4a3559e876035015874e3c210659387653c21593874e35005938f874b2159e935b21095938779423c5874e350602500936f3c09493873c210d5938c87791f5936b3c372159e96875721593845a3c21595938757215
  | 5, 5 => 0x9e603533095573c35090659e875b35335938f87552158f87603321593513c210659e93872c215a34e3c2106593876f3c3858779211f0659387683c2159e96874e215873c352f0658f8760350659593874e21593876021075
  | 5, 6 => 0x9e8763210659e935721095938757210c5938f8779215938779210259e938460355934b3c210959387816f3c5936b3c210658e8760211f593903c2a2158c87793c0659374693c215a1936b3c215936b3c211f59e876045335
  | 5, 7 => 0x938760351a593844e3c2159e93875a2159e934e210959387523c35593876f211f59e9387752159e9660350959e96875b355a09e874e2159e93872a21593844c3c215968f87602159e96875a3559384573c215872e211f065
  | 5, 8 => 0x8763210602587513c21065933c3021095938761210059e936021095938760210c560211f0906587604a210659e93875b2150093876f3c4a09e8760215934e413c215938774211f593876b211f5876021060059e875735335
  | 5, 9 => 0x9387211f19593873c27215933c2c210959e874e3533593906f4e3c500513c21064938c87743c5874f3c210659e93352e0959e93872821500a3936f3c4876221060259e93875d215938f872e21500936b211f493872e21025
  | 5, 10 => 0x936021090259e93866021593845a3c35587743c210659387211f165876b3c2106593643c2109593906f603c5936f6b4e3c59e9366210959e872113065876f3c210659587602100587602104025936b3c3b215934e3c211d5
  | 5, 11 => 0x873c2119065937b572109587523c21065938760350759e93876f605633c21090659e9387572158757211f06593876048215938f874b3559e93875e215006b3c210649e935b350959e93876f4e5938f60210959e968757355
  | 5, 12 => 0x873c2116065934e3c21045938756211f593211f1309593874a21135938f8755355933c2a210958e873c2113593836b3c2158f87603533593872113005a3934b3c215872113060259e87602421593873c211259e96874e355
  | 5, 13 => 0x933c28210959e9357350958757433c21593877a6f3c593876f3c1f5937b6021095938f875721593875721025a39e934e215938753211f593873c302158760211f065935b3c210959e93874e215874e211f065935a3c21095
  | 5, 14 => 0x93876f3c0f593918760215938f874e21593876f3c06593844c3c35587563c210653c21130906593874e2102588602106025968f87603559e93874d21593874a462159e938c8779593583c210959384573c35587352e1f065
  | 5, 15 => 0x9387693c21587604a3506587533c210659e877921065934e413c355936f4e3c095938774351f59e93872d21593873c2f215938f876021587603506005938773211f593844e3c355a49e934e2159387836d3c593876f351f5
  | 5, 16 => 0x8760350402594934e3c215a293876f3c593873c210f50093693c214938c87733c59e936b3c21593873c26215936f603c09593573c21095938f87352e5958760210659387723c2158e87543c2158760332100560351f09065
  | 5, 17 => 0x93876f3c3b5936b3c211059e872e210658e87793c215a3933c2a2159387792100593906b3c2159e87332113587733c2106587792106025938460211f59387753c21593906f3c2150093876f1f49e96876034593878273215
  | 5, 18 => 0x876f3c0649e9387742159e8760352459e93876b2158f8e876021593903c2119587523c350658757351f0659387603c2359e93876f2159f9e876033593876048355934e211f1d59687602100593874a2c2159379211f095
  | 5, 19 => 0x93874b211f593904e211f5959387211358e873c2e215874e351f06593872e21005934e3c35045009e936b214872e2106025936b3c3921584603c21065876022060259e6021090659e93877621587603a210659e875b21065
  | 5, 20 => 0x93875b21005602109060259387783c2159e9387211658757433c355a3936f4e3c587733c3b215938f87573559e9387211959387836f3c5934e3e3c2159e968460215932e211f095793c21090659e9687211359386603c215
  | 5, 21 => 0x8760353300593872c211f59387743c33593876d3c21593873c352f53c2e21090659e87572106593876f3c33588603c21065874b3c21065904e3c2106593604a2109595878360215a3936f603c593874a4635593602109005
  | 5, 22 => 0x93875721005938b87793c5875721060259e9387532159e87602106593877b7421593743c21095936b3c210959e874e2106593843c21135936b683c2154e3c21060459e9387562159e932113095936f3c210959e87332c215
  | 5, 23 => 0x93873c211759593877921593874a352c5933c2119095873c2c210658763211f0659e87352e0659357211f0959387574a21593603c210a59693876f3c587603c21085938460351f593876f6c3c59e93876f3c58e87573c215
  | 5, 24 => 0x93876c3c21593876021005873c2f210658f876021065876021060259e93877321593875a211f5934e211f09593874e4a215933c21160959e8760210159387713c21593874e2100593872a211f5874e210602596876035005
  | 5, 25 => 0x9e60332109593873c210e587603c220659387352e005573c21090659369573c2159e875b332159387632102587352e0602584603c350659360211f0959e60350906593876f6b3c593875b211f59e875b350650093906f3c4
  | 5, 26 => 0x87211f1306593876f3c295009e93876f493876f3c395873c2a21065a093876f3c59593872e2159e93875f21587603c210559e96846035593352e1f095938728211f5877b572106500936f6b3c49e9687351359386603c355
  | 5, 27 => 0x875a3c210654e3c210906593653c2109593873c211059366211f095
  | 6, 0 => 0x93873c352e0669e9693876021600938757211f5938760493c2160000936b3c2149387603c210669f9387603c21600603c2109065938785603c21693876035060269360573c2109693874e35211f6009387743c2150093876b3c2159e87603c3321693874e3c21066
  | 6, 1 => 0x9e939087602169e9687603c2160093874e211f50093873c2116587603c35060469387453c211369387603c210169387573c3b2169387604a3c3569387834b3c3569e9387793c21693603c36210969387603c350069383603c210960093873c2119593604e3c21096
  | 6, 2 => 0x959387603521693603c332109693873c3221136938c8760211f6009e87603321593876045351f60087573c210659387603c211e693874e3c3b216a3938760211f6939087793c21693603c35090668783603c3533600938760211f59387603c25216009e876035065
  | 6, 3 => 0x999387603c35693876035321f69e9387602921600874e3c21065938783573c2169e93876039216009387563c21500933c21130959e938783603569387603c353469e93873c2e216969384603c35693873c2113096009387352e1f5938760423c2169693873c35136
  | 6, 4 => 0x8760453c35066009360351f095968783603c356009387604a355a387603c210669387603c353169390873c2e216009387533c2159693875a3c2160087603c21065009e9387792159387793c3921600938760350059387603c350b6969387603c3360087603506025
  | 6, 5 => 0x9390603c3221693873c35332c687603c3532066938783603c2169387573c33216938f8783603569e938760353369693603c210969387573c3506600873c352e065009e9687602159e93603c2109600959387602159387834e3c2168c87603c210669e93875b3c216
  | 6, 6 => 0x9f9387603c35600603c3509065938785603c356939287573c21693874e3c33216009e93872e21593873c392e216938760211f1b687603c2106036009387733c2159e87603c35336a39383603c21693874e3c350669e938760452169387833c352e6a393604e3c216
  | 6, 7 => 0x9e93602109593603c39210969387602e211f6009e93875b215000093876f3c4938760413c2169387603d3c216969387573c216938784603c2169e9387573c2169e938760210969e9693876035600938757351f59e938760322168987603c21066938760493c356
  | 6, 8 => 0x9387603c211d69387603c352569693874e3c216939087573c2160093793c210959e93874e3c2169e9687603c3560093874e351f5938c873c211369387453c351369387603c35016938760211f066009384603c2159387793c2109693603c2921096a393873c21136
  | 6, 9 => 0x938760433c21600874e3c35065938783573c35693873c2e21096938760211f1c693876f4e3c21687603c2e210669e93873c352e6938760453c336938774573c21693603c3533096009e8760353350087573c350659e9387603c21687603c211f0669387604539216
  | 6, 10 => 0x938774603c216938f87603c2169693875a3c3569387633c210669387604a3321693876f603c2169387573c2921600933c2e21095009e9387572159387573c39216938760211f1e693873c322a2160093874b3c2150093904e3c215876035211f0669360453c21096
  | 6, 11 => 0xa09387603c21693876057211f693877b573c2169387573c35336938d873c2e21693874e3c29216009e93874e2159387603c2104693874e3c392169693603c35096009e968760355a093874e3c21693603c32210969e93603c350969e93875b3c3569493603c21096
  | 6, 12 => 0x87603c3b21066a39387793c21693874e3c353360093873c2c215938757453c216009e9387352e59387473c2e21693873c211f1369e938c87602169e938760453569893873c2e216a39e9387602169e93876021006009e938760215008760211f065938a87603c216
  | 6, 13 => 0x969387573c35600938f8760215938784603c35600938760210258760573c210669387573c322169e9387573c356a49e93876021693874e453c216938735211f13693877b603c2169e9387603532693873c2113066979387603c21693878360211f69387604e211f6
  | 6, 14 => 0x93877b5721587604e3c2106693874e3c32216a393873c2e2169e93874e3c35693876033211f60087633c210650093573c21095938760351f066009384603c355009e93603509593603e3c21096009e93875b355938760413c3569387603d3c3569387573c21096
  | 6, 15 => 0x938760433c35693873c3b211360093603c21095a393603c322160093875b3c2150093875a3c21500934e3c21095009387211f135938760443c21693876045393560093873c2a215949387603c21687603c36210669387603c242168783603c210669693874e3c356
  | 6, 16 => 0x873c21130659e9387602e2169387793c211f687603d3c21066938f87603c35696938760211f69387604a3533600933c352e0950093873c28215009e9387573559e938760211f687603c3321066938760211f1d693873c35322a60093877b602159360453c35096
  | 6, 17 => 0x938760473c2169387603e3c2160093875e3c2159387793c210660093876f4e3c5989387603c21693908760211f68783603c3b216009e93874e3559387603c3504687603c35060169e938760210669f9e9387602169d9387603c2169e938785602160093663c21095
  | 6, 18 => 0x93874e3c215938e87603c21693878360351f6938760210602693873c2e211f6938c87573c216938757453c356a39387573c2169687603c210669e9387605b2160093876f603c5009387573c2159e87603c210669e938760350069387833c21136008760351f065
  | 6, 19 => 0x93573c3509593603c211f0969387604a3c2169387834b3c2169e938760353469e9387603b2169387603c2100600a3934e3c21500938779211f587603c210602600938f876035593873c2e210669387573c3532693873c332113693874e453c3569087603c21066
  | 6, 20 => 0x87603c29210668783603c33216009e87602106587603c392106693603c2e210969e93876057216938760403c2169387603c35246939083603c2168783603c3506600938c87793c5938b87603c2169390604e3c2169387793c3b21693876035331f687603c2106046
  | 6, 21 => 0x96938760351f69a9387603c21693873c3b2e21693876032211f687603c35330669e938760362169e938783602169e9387604e216969384603c2160093872e211f50087793c210659693873c211369e93873c2113693876045211f6936035211f09693603c2109066
  | 6, 22 => 0x9360211f095968783603c21693603c2521096009387604a2159e938785603569387603c3121687603d3c35066008e87603c21500938760210059387603c210b600876021060259387573c211f6938760211f096999387603c216938783793c2169390873c21136
  | 6, 23 => 0x93873c392113693873c332c21687603c32210669e87603c3506693603c3b2109687603c242106693877a4e3c21693875735211f6938f87836021693874e3c211f69e938760332169387573c2106600873c2e210659387603c211b69e938760350668760453c21066
  | 6, 24 => 0x87603c21090669387833c2e21693877a603c21693873c29211369687603c35066009e9387211350093876f3c215
  | 7, 0 => 0x9e9387603c2160000938760351f5000093873c21135009387603c33216009387603c35066009387603c3621600938783603c216009387604e3c216000087603c2106500938760573c216009387603c3b2160000938760211f50093876035211f6000093874e3c355009387603c21066009387603c2e216
  | 7, 1 => 0x93603c21095009387603c2109600969387603c356009387603c32216009e9387603c356000093873c2e21500938760453c216009387603c3533600009387793c215009387603c2921600009e938760215009387603c3921600938783603c356000087603c3506500939087603c21600969387603c216
  | 7, 2 => 0x9387573c355009387603c211f69387603c35211f7000093603c35095009387603c35326000093873c352e500938c87603c21600938760453c35600a39387603c21600009387603c215000093874e3c21500009387573c21500009e938760355
  | 8, 0 => 0x9387603c2159387603c355
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a000a0a0a00a000a0f0f0f0f00a000a0a0a0a0a0030003030303030000f0f0f0f0f0f0000f0f0a0a0f0f0000f0f00000f0f00003030f0f0f0f00003030303030300000000f0f0f0f00000000f0f0c0c00000000f0f000000000000f000f0000000000c0c0c0c00000000a0a0a0a000000003030303
  | 1 => 0x30303030303030330303030000000030300000303000030003000300030020202020202020210101010303030300f0f0f000f0f0f00f0f0f00000f0f00f0f0f0000000000f000f0f0f0f0f00f000f0c0c0c0c00f000f030f030f00f000f000f000f00f00000f0f000000a0f0f0a0a0f0f00a0f0f000a0f0f
  | 2 => 0xa000a000f0f0f0fa000a000a000a00a000a0008000800a000a0000000000a0000000f0f0000a0000000a00000080808080808080850f050f050f050f50f050f0000000050f0000050f00005050f0f05050f0f50505050f0f0f0f50505050f0f050550505050d0d0d0d50505050505050540404040c0c0c0c
  | 3 => 0xd0505050d050505c0c0f0f0c0c0f0fc0c0c0c0f0f0f0fc0c0c0c0c0c0c0cc0c0c0c00000000c0c00000c0c0c0cc0c00000c0c0000c0404040c040404c0400000c040000c000c000c000c00a0a0a0a0a0a0a0aa0a0a0a08080808a0a0a0a00000000a0a00000a0a0000a0a000000000000a000f0f0a000f0f
  | 4 => 0xf0000000f000f00f0000000f000000f0000000c000000f00000005000000f00000000000000e0e0e0e0c0c0c0ce0e0c0c0e0e0c0ce0e0c0c0c0c0c0ce0c0e0c0e0c0e0ce000e000c000c00d0d0d0d0d0d0d0dd0d0d0d05050505d0d0d0d00000000d0d05050d0d0505d0d00000d0d0000d050d050d050d05
  | 5 => 0xf000f000f000c00f000f000f000000f000f000d000d00f000f000c0c0c0cf000f000c000c00f000f0005000500f000f0003030303f000f0000000f00f000f0000000000f000c000f000c00f000c000c000c00f000c0000000000f0005000f000500f0000000f0f0f0ff0000000f0f0000f0000000f030000
  | 6 => 0xf0505050f050505f0505050d050505f05050505050505f05050500000000f0500000f050000f0500000d050000f05000005050000f05000000000000f030f0303030303f000f0f0f000f0ff000f0f00000f0ff000f0f00000000f000f000f0f0f0ff000f000f0c0f0cf000f000f030f03f000f000f000f00
  | 7 => 0xf0d0d0d00000000f0d0c0c0f0d0c0cf0d0c0c0c0c0c0cf0d0c0c00000000f0c0f0c0c0c0c0cf0c0c0c0f0c0c0cf050f050f050f05f050f050f050505f050f050f050000f050f050d050d05f050f050c040c04f050f0505050505f050f0500000000f050d050f050d05f050c040f050c04f0505050f0f0505
  | 8 => 0xf0f0c0c0c0c0c0cf0f0c0c00000000f0f0a000f0f0a00f0f05050f0f0505f0f050505050505f0f050500000000f0f00000f0f0f0ff0f00000f0f0c0cf0f00000f0f0000f0f00000d0d0000f0f00000c0c0000f0f000005050000f0f000000000000f0d0f0d0c0c0c0cf0d0d0d0f0d0d0df0d0d0d0c0c0c0c
  | 9 => 0xf0f0f0f0d0d0d0df0f0f0f0c0c0c0cf0f0f0f0c0c0000f0f0f0f0c040404f0f0f0f0c040000f0f0f0f0c000c00f0f0f0f0a0a0000f0f0f0f0a000a00f0f0f0f08080808f0f0f0f05050505f0f0f0f03030303f0f0f0f00000f0ff0f0f0f00000000f0f0f000f0f0000f0f0d0d0c0c0c0cf0f0c0c0f0f0c0c
  | 10 => 0xf0f0f0f0f0f0c0cf0f0f0f0f0f0000f0f0f0f0f050505f0f0f0f0f050000f0f0f0f0f000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x400080080c0084348420120008118241f052edc89ca296f495a2bf4f0e958ae3400080081ca09434842092000a118241011c77400000220302804597340049a6f6fbffc89ca3f6f4f7aebfeffe959ff376fbffc81ca1f674e7aebfe7fe119ff376fbffc00401665467ae3fe7fc019ff2f27bffc89ca2f6f4f7a2bfcfbe959be3023977400000620062800587b40019a2f052edc89ca296f495a2bf4f0e958ae3f04288889ca294f49522ba480a9582418000000898a290a090008008029400018012810094a016900582844402048a80f04288889ca294f49522ba480a958241400080081ca09434842092000a118241001065400000020000800507040008a2
  | 1 => 0xb3d7753014863036a914597b52279a60b2d1213014861036a114090b1227104090400130148010308114010012260040a310113014843006891040481223880000000130040010008000000010220000b3d77400108620362914597b42059a677ffffc82c07ee77f7ae7ffffc91dfff77ffffc024056e5767ae7ff7fc01dffe07ad120020056803620c40b0f000551cf1deffc8bca6bef797aaffff7e95cfeff1ce9a88bca6bcf7972afaf87a95c74d71dc7fc82806aa6792a87fbf7c914def71cc7ec82806a86792287bbb7c91456f81040008b8a698a39000c0180294400d76fbffc81ca1f674e7aebfe7fe119ff376fbffc80c01e674e7ae3fe7fc119ff3
  | 2 => 0xf052edffdcf297f49da2bf4f0fdfaae30000803754f015100c008000034aa2000000803754f015100c008000034aa200000000374050010008000000014a20008000003fd8f291a09800800803de20010000003750f0110008008000034a20004000802c5cb09434842092000a598241ffff7fc8ab0feaeff3ff7ffffcb55dff0fad1200230d680b625d40b0f020551c89040008ab0e88ab9051401800b4400dffffffc0a70f6edf77ff7ffffca5dffeffffffc8bfaffefff7fffffffeb5dfffbfff7fc8bbaffaebf3dfedfff6b45dbfffffffc8bfaffefff7fffffffeb5dfffbfff7fc0a30f6acb73df6dfff4a45dbef4c28888bea79cfc956eba684a958659
  | 3 => 0xbfff7fe4f3bf7acb73dfedfff6ec5dbef6fbffecfeb7fefcf7eebfeffedd9ffbf4d2edecfeb79efc95eebf6f4edd8efbf4c288acfeb79cfc956eba684add86590480002462150808004c002040480418f04288acfeb69cfc9562ba480add82498000002cfab698a89040800802dc0009b4c208a4f2b718c8114ea86842cc041880000024f2b618881040800802cc000884028024d6b1149805468040024c82104000803f5cf095348c2092000b5ba2414000803f5cf095348c2092000b5ba241000000374050010008000000014a20000000003f58f0912088008000035a2001000000374050010008000000014a200076fbfff754f177546faebfe7ff4bbff2
  | 4 => 0x88128137d7f817980dd38444036eaa8088000037d3f8118808518000036e200088000037d3f8118808518000036e200088000037c358018808510000016e2000080000374358010808510000016a2000f4c288bffef79dfc9d6eba684bdfa659f4c288bffef79dfc9d6eba684bdfa659f4c288bffef79dfc9d6eba684bdfa659f4c288bffef79dfc9d6eba684bdfa65984028037d6f115980d468040034ea210ffffffecffbffefff7fffffffefddfffbfff7fe4e31f6acb73df6dfff4ec5dbe0fad1224631d680b625d40b0f068551cbfff7fecfbbffaebf3dfedfff6fc5dbf8904002cfbbe98ab9051c01802fc400dbfffffe4f7bf7edb77dfedfff6ecdfbe
  | 5 => 0x8e238037d7f955986d578040836eb2108e210037d3f9518868558000836e30108e338137d7f957986dd78444836eba90fe6388bfdffbd5fcfd77ba488bffb2518e238037d7f955986d578040836eb2108e330137c359438869d70444816e38900e3165774359430868d50507856a38b20e338137475947186dd70444816aba900e2100374359410868550000816a30108c028037d7f915980d578040036ea2108c028037d7f915980d578040036ea2100c0000374359010808550000016a20108e330137d3f9538869d78444836e3890f852edffdffa97fc9df3bf4f0fffaae38800003fdbfa91a89851800803fe200188000037d3f8118808518000036e2000
  | 6 => 0xbfff7ff7f3ff7bcb7bdfedfff7ee7dbebfff7ff7f3ff7bcb7bdfedfff7ee7dbebfff7ff7e35f6bcb7bdf6dfff5ee7dbe0fad1237635d690b6a5d40b0f16a751c89040037f3fe198b1851c01803ee600c89040037f3fe198b1851c01803ee600c89040037e35e098b1851401801ee600c09040037635c090b08514010016a600c0f3d77774359630b6ad54597b56a79b6fefbfff7d7f977dc6fffbfe7ff6fbff27efbfff74759675c6fff3fe7fd6bbff20ea91237435961086a5d00a0f16a3510fe73edffdffbd7fcfdf7bf4f8fffbaf3fe7389bfdffbd7fcfdf7be4c8bffbad18e33e577d7f957986dd78547876ebab28e338137d7f957986dd78444836eba90
  | 7 => 0xfad1237635d690b6a5d40b0f16a751cfdc688bfffff9dff9d7ffa784bffe65dfdc688bfffff9dff9d7ffa784bffe65d0d840037635d090b085d4030416a641cfee388bfffffddfcfd7fba68cbffb659fcc288bfffff9dfc9d7fba684bffa659bffffff7f7ff7fdb7fdfedfff7eeffbebfff7ff7f3ff7bcb7bdfedfff7ee7dbe8fad1237f3ff798b7a5dc0b8f3ee751cbffffff7f7ff7fdb7fdfedfff7eeffbebfef9ab7f7ff7ddb7f5fe8f8f3eef71cbfff7ff7e35f6bcb7bdf6dfff5ee7dbe0fad1237635d690b6a5d40b0f16a751cbffffff7f7ff7fdb7fdfedfff7eeffbebdc688b7f7ff1ddb1d5fe87843eee61cbfff7ffffbfffbebfbdfedfff7fe7dbf
  | 8 => 0xfdc688bfffff9dff9d7ffa784bffe65d0d840037635d090b085d4030416a641c8904803ffffe9dbb9c51c01803fee20dbfff7ffffbfffbebfbdfedfff7fe7dbfbfff7ff7e35f6bcb7bdf6dfff5ee7dbe0fad1237635d690b6a5d40b0f16a751cf956edfffffe9fff9df3ff5f0fffeaeff94688bffffe9dff9d73fa580bffe24d8904003ffbfe99ab9851c01803fe600d8904003ffbfe99ab9851c01803fe600d8904003ffbfe99ab9851c01803fe600d89040037e35e098b1851401801ee600c09040037635c090b08514010016a600cffef9abffffffdffff7ffaf8fbfff75dffffffffffffffffffffffffffffffffffef9abffffffdffff7ffaf8fbfff75d
  | 9 => 0xffffffffffffffffffffffffffffffffffef9abffffffdffff7ffaf8fbfff75d8fad123ffbfff9abfa5dc0b8f3fe751dbfef1ab7f3ff79cb7b5fe8f8f3ee751c8fad1237f3ff798b7a5dc0b8f3ee751c8faf9237f7fd7d9b6f5fc0f0f36ef71c0fad123f7bfdf92bea5dc0b0f37a751d0fad923777fd7d1b6e5dc0b0f36af71c4fad923f7ffdfd3fee7dd2b0fb7bf75dbfff7ff7e35f6bcb7bdf6dfff5ee7dbe0fbd7777635d6b0b6add45b7f56a7dbe7ffffff7675d6f5f6fff7ff7fd6bfffe0fad1237635d690b6a5d40b0f16a751c8f25003ffbffd9abf855c01883fe701dffef9abffffffdffff7ffaf8fbfff75dfdc688bfffff9dff9d7ffa784bffe65d
  | 10 => 0xffef9abffffffdffff7ffaf8fbfff75d8fad123ffbfff9abfa5dc0b8f3fe751dbfff7ff7f3ff7bcb7bdfedfff7ee7dbe8fad1237f3ff798b7a5dc0b8f3ee751c8fad1237f3fd798b6a5dc0b0f36e751c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xecfffbf51cdf7b3ecc6ffffafd59bf5fb77df4bfffe7eff7f3fbf91f7ebfedefa77df4b55cc7efb6c07bf91e7e1bad4f3378441fffe6e6e773bb710716b7e9a67bdf2f7bfffbfedfffbe7fe7a7f7dff26bdf2f715cdbfe9ecc3e7fe6a7539f5268c72b710c997a1acc2e3ee2a5419f5273da045bfffae6c777be758707b7d9a273da045bfffae6c777be758707b7d9a21358041affe2e6c533b2610506b7c8a21318040af36284c53390410502b640a01318040af36284c53390410502b640a01340041242a0c481313200050626888000000000000000000000000000000000035804105cc2e68400326104061388021358041affe2e6c533b2610506b7c8a2
  | 1 => 0x73fa445ffffee6e777bf758717b7f9a660a24045001c0022440d1482110031041338440ef36684e53391410512b660a453c2045242b8c481353604850726988063fa44555cdee6a6443f75861713b9061358041affe2e6c533b2610506b7c8a2ecfffbfdbddf7b7eceeffffafdd9ff7fece7fbf50c9d7b3acc6fbefafd49bf5feca7fbe5001d193acc4d9efaf948375db77df4bfffe7eff7f3fbf91f7ebfedefa425f0a500050932c049981a7808254db77df4bfffe7eff7f3fbf91f7ebfedefa43df0adbd472b76c2c9f91a7899656f9738d48ef36685e533d1c11d5abe60adeffffff55cdfffbecc7ffffeff5bbf5fecfffbf51cdf7b3ecc6ffffafd59bf5f
  | 2 => 0x5bda0f5afffaf6cd3fb667e587f7dab24bc20f504098d4880c3606e487429a1048820b40001810080c0406e08140121048820b40001810080c0406e0814012101318040af36284c53390410502b640a0030004004000848000100004020200008c05bba00001191888408a78e8480659b43df0afbf672b77f3c9f91b78bd65efa425f0a500050932c049981a7808254d9438d08eb366016533c1c11958bc60ad78c72b7bafb97a5bffae3ee3a5e5dff21358041affe2e6c533b2610506b7c8a21318040af36284c53390410502b640a01000000aa32000413380000100a440a01000000aa32000413380000100a440a000000000000000000000000000000000
  | 3 => 0x1000000aa32000413380000100a440a0ecc7bbf10c997b1acc6ebefaed499f5b9f5dbfbaffe3ffddbbf2eb7deeffcefb8c05bba00001191888408a78e84806598c05bba00001191888408a78e84806598400908000000100004080184808000984009080000001000040801848080009000000000000000000000000000000000000000000000000000000000000000008000b00000010080800026080400210effffff55cdfffbecc7ffffeff5bbf5feca7fbe5001d193acc4d9efaf948375deca7fbe5001d193acc4d9efaf948375d8738d484504685a40051c11c5a1a200d8420d08400040120004180185808200d6bc72f714c99fe9acc3e3ee6a7439f52
  | 4 => 0x1340041242a0c481313200050626888013000402422084813110000502260080000000000000000000000000000000001000000202200001310000010024008000000000000000000000000000000000eca7fbe5001d193acc4d9efaf948375d8f3dffa450479dbc8851cb7cfa5a265d8c25fba40005193888418a78f848265dcfc7bff04099dd988c768efcef4a9e5948820b40001810080c0406e0814012109c05bbaaa3211959bbc08a79e8ec46f99c05bbaaa3211959bbc08a79e8ec46f98c05bba00001191888408a78e84806599400908aa320014133c0801948ac40a99400908aa320014133c0801948ac40a918000b0aa32010493b80026180e442b0
  | 5 => 0x5b820f42423894893d1406e5836612905b820f42423894893d1406e58366129058820b42023810093d0406e18164129048820b40001810080c0406e08140121048820b40001810080c0406e08140121058820b42023810093d0406e1816412905bda0f5afffaf6cd3fb667e587f7dab248c20b50009850080c2606e085409a1048820b40001810080c0406e0814012101b000f0242209489391002658266029008000b0000001008080002608040021008000b00000010080800026080400210130004024220848131100005022600801358041affe2e6c533b2610506b7c8a21318040af36284c53390410502b640a01318040af36284c53390410502b640a0
  | 6 => 0x1300040ae32084c13390000502a640a01000000aa32000413380000100a440a01000000aa32000413380000100a440a0000000000000000000000000000000001300040ae32084c13390000502a640a01000000aa32000413380000100a440a01000000aa32000413380000100a440a0000000000000000000000000000000007bfa4f5ffffef6ef7fbf77e797f7fbb67bc72f734eb9fe9bfd3e3ee7a7679fd268c72b710c997a1acc2e3ee2a5419f5268872b610019181acc0c1ee2a14017505bda0f5afffaf6cd3fb667e587f7dab25bc20f5242b8d4893d3606e587669a905bda0f5afffaf6cd3fb667e587f7dab25bc20f5242b8d4893d3606e587669a90
  | 7 => 0x8c05bba00001191888408a78e84806599f05bfaae3219dd9bbd08a7deaee46f98c05bba00001191888408a78e84806598c05bba00001191888408a78e8480659cc87bbe0001919188c448ef8e94816599f05bfa242219d99b9508a7dea6e06d95bc20f5ae3b8d4c93fb606e587e6dab05b820f4ae33894c93f9406e583e652b05b820f4ae33894c93f9406e583e652b058820b4aa33810493f8406e181e452b048820b40001810080c0406e08140121058820b4aa33810493f8406e181e452b048820b40001810080c0406e0814012101b000f0ae32094c93b90026582e642b01b000f0ae32094c93b90026582e642b01318040af36284c53390410502b640a0
  | 8 => 0x8c25fba40005193888418a78f848265d8c25fba40005193888418a78f848265ddffadfdef3fed5ed3ff7c7fddffefabd9738d48ef36685e533d1c11d5abe60ad9420d08ea324016133c1801958ac60ad8420d08400040120004180185808200d9778d49effe6e7e533f3e11d5ebfe8af9738d48ef36685e533d1c11d5abe60ad9738d48ef36685e533d1c11d5abe60ad9420d08ea324016133c1801958ac60ad8420d08400040120004180185808200d9420d08ea324016133c1801958ac60ad8420d08400040120004180185808200dcc87bbe0001919188c448ef8e94816599f05bfaae3219dd9bbd08a7deaee46f98c05bba00001191888408a78e8480659
  | 9 => 0xfca7fbefa33d197bffcd9efbf9ec77fdeca7fbe5001d193acc4d9efaf948375deca7fbe5001d193acc4d9efaf948375deca7fbe5001d193acc4d9efaf948375deca7fbe5001d193acc4d9efaf948375deca7fbe5001d193acc4d9efaf948375defbfffe5505f9dbecc5ddffefb5a375defe7fff5409dddbacc7f9efeff4abf5deca7fbe5001d193acc4d9efaf948375dfca7fbefa33d197bffcd9efbf9ec77fdffffffffffffffffffffffffffffffffece7fbf50c9d7b3acc6fbefafd49bf5feca7fbe5001d193acc4d9efaf948375ddfbadfcef37e95ed3fd5c7fddbfe72bd8c25fba40005193888418a78f848265d9f3dffaef3679dfdbbd1cb7dfafe66fd
  | 10 => 0xffbfffeff37f9dffffdddffffbfe77fdffbfffeff37f9dffffdddffffbfe77fdffa7ffefe33d9dfbffdd9efffbee77fdffa7ffefe33d9dfbffdd9efffbee77fdffa7ffe7423d9dbbfd5d9efffb6e37dd
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3081000000184000000008208000000410100000010828000000841000000042060000002102000000108080000008400000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x6880000000304140000018208000000c10300000050820000002840c0000014204000000a10100000050800000002440c000001020a0000008104000000408180000018414000000c2080000006103
  | 2 => 0x26881000001304100000098202000004c10000000248810000012041000000902020000048100000000908200000040410000001c20a000000e104000000708180000038408000001c202000000e100
  | 3 => 0x4091020000202081000001a220800000d0104000004808200000234408000011820a000008c10400000460818000023040400001182000000051104000002808200000134414000009a208000004d103
  | 4 => 0x1a241000000a1448100005024408000280620300014011020000a00880c0003120408000188c2040000c0910200006038810000301440800018082040000c011020000600880c00011184080000848200
  | 5 => 0x2426901000121208000009012406000480820400020051018000e240810000711840800038512040001c241000000e0488100007014408000380a2030001c041020000e01880c00070044080003802203
  | 6 => 0xa206101800510208100028804408001400e2030009a461020004d03880c002681840a001340c2030009a051018004d00880c000b120408000588c2040002c28902000160208100009118408000484d203
  | 7 => 0x1286890200094144810004a09a408002440220500122011018009014481000480244080024002204000aa6810200055240810002a8204080015012204000a2461020005123080c00288244080014410204
  | 8 => 0xac8044618236095048c11b04a804608180588c3040022a0310200114230810008a09a408004500d2040022804102000d402081000689184080034406203001a02410000095048810004a81c4080025402204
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 160 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_160 : ∀ i, 160 ≤ i → i < 165 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 160 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 165 → wireOK i = true := (range_split (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64)) (range_split wireChecked_96 (range_split wireChecked_128 wireChecked_160)))
def wireS (i : Nat) := if i < 165 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 165 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 165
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
  | 4 => 59
  | 5 => 462
  | 6 => 559
  | 7 => 61
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb689fcc01298274
  | 4, 0 => 0xff9da92ef879d5c5f68cdc48f35dff24f2e0c9c1f0341c32ec3c0d8fe04313e6df754e9ed6167bf9d30d4914d25ad839cf5e2191cf0a78fbc43a0941c2346ef0c1d67dfab7699c81b69f381cb3d9e478a67bd5b59e43acb898e784879868cf4397c73dfa9692614d935fd3fe9259b8608c00f84a839d7fab8079c65d7ae2dd816ef250eb6e80d2936ca506456c7f829866f7bb0966338c8564f22d3c5843234e5713eda956b704b65628873553dbb952506f31774c055b1844cfe746430360a938e9596137fdf071342e560e2c92554c266792d820dfcfb3148f84bb10e75513103f3a660fe59752072e6d80
  | 5, 0 => 0x272a6b5f26d928fa25f2e88425445dd2252dd0a624d3d16d2445e43923db69c12398648822e4b8fb22355298220bc56621e56ef121bc0f7921b0915421731f882139bd9e2107fc6c201e6a521f642a4c1f35ff471f217c841e69ddd41e25a5a01c2b91e01be5a96a1b77253b19be9bfa18b95aab183eb9e216f5e35b16def609158ccc4314f1c1e413b7bd9c13741a2e13201cfc11473fe8111b05e60f4a3ef80f1950e10f0260ba0ea00dc20e16cb270df4595c0d33c5a30c4fb38b0bae3eae0a8c07380a36e566091bc81d08a582c6085d42dd0833bb0a072e6d80064f4f0d060c26ce05bb6f1d058442ee039d77b0038aa81c023c783801ced71401215388
  | 5, 1 => 0x445e32e0438e0c004285d5e041e5046d41de648441c092e44152f1c040ee395f4091984e3f7d21c63ecabe2e3e6731b03e609cc03e48f3783dc7ddce3dbf5c3b3d970af43d8a7e9e3d5021a73d0038db3b36909e3aaf8eac3aaa155f3a942a513a88b49d397133f0395ea02838ca1d513748f53f36e3d0373667c9ee35b5dd4d35b498713527c71d34cf5b26337e6ca2333505bc33066da332765c9d31a80ded31477bcc2fc30dbc2f4793972f1a1e3c2eb3dbda2e2ef2f72d30108c2d1e4dd02ce83dec2cc6bc062c61200f2baebc772b4b2ff92a6e3df12a64f45c29e7665d291bd18828dee7ac281a8ee7278e13a8278b0a2527882bf82754a34b2745abea
  | 5, 2 => 0x68e515a6686ed04f670f24d1670c46a4665d43a664fa5fa764ca0214649bc8f0637bbfe9633c076f6268d3a762457f7d5f7f2a1d5f7b34a45ee844f85e0ea6725d81818d5d7eb2605cbf37e85bf78aca5bafac8c5b43d1095aa990ee59e111755942b6a6593f215d586e4970586708a557cf9b4857c2d48e5737af2b5688b9cb561bb6265552ce98553f6c4c5515e4795475dc90544cb2fa53cccb2f535eedd7530a510852a437a85206b6e551b4573d518fca9750b30cab502eaee94fa50eaf4e9fa99d4e4d82d84d7874084bd3ce374b32595a4b0d0edc4af2a4bb4ac5a89d4a64f6f64a1f7ff648fae8af48dd7eec47bcaf9e46b2882c45e1349d44c40fa4
  | 5, 3 => 0x9048c6e98f21f8948d7953d18c5f4b358bace79d8b8e2b038b495b1f8abb1bf289998bb68953a95c8897cdf588800abe88559f9e8818ba0d878c3ece83ee5c6183e24d8c833c23b682e7ea63826ea7448263291f822eee3b8209f08c81aebc7a81770de58015b2fa7e8d16497e52d6f07d15cd907c8453877c29bd067a8e231a7a0ccf49784e37fd7834563376b6ca6875b60c91759bf0df7564ee807539f7f975399de7745375d27412930673d56b45739ade107302874e728a884f7247def571cd160c708fa6447073b1556f4728686f3f12eb6f177c076f138c816ecbae436e9e38e86e695b4b6cfd132c6ca5a95a6bd2c04969a4bb82690fdaa868e652d5
  | 5, 4 => 0xb165a476b1591820b14914c2b0407780af3978edaed8408fae67ccd9ae1fad05ad9f923dad41c191ad323af9ad223831ad12e40fac7e270dab56daf5aafba6e3aaf0cfe1a893f554a86a6d81a7d1c0b5a6e88dcda576a76fa4b3c256a440a3cba3e9b1cca38beb87a367ae63a3157efaa2ffda95a2f5cfdea1f691dfa1baec9aa12328629f7d55f99f19c97b9e3d16699e1a31a59d95361a9d88a9c49d02cd0c9c6881a29b5cad2a9a25bfda99652c2198f1888f9864667097eb235197966802974720659741196096bbc9d79670b0fe95da5ee8957f2ad69359875792fe534592e30883926ad33191bf5f9191b71a8c91a6391391a5c4909070356f9054c1e3
  | 5, 5 => 0xd5379bccd5034582d4ceeefad43dba4ad3efff82d3857d06d2cbd4d7d2548b82d1eeedddcfd8dc8fcfc6244ccf87f877cf7e460ecf1bf316cde53496cdac1016cd938a26ccfd6e7dcb1554ccca7c3b55c997ad71c921681ac91da662c8912062c736ac32c72c4039c6d5942dc6a09089c693141fc564d1a3c528228fc4d095f2c4651679c4195d04c26c050fc1e743cbc0940acec0612b93bec13e3dbc4066acbbf94b1bbbf5b5f0bbadd7b2bba19fb0bb8fe061bb78fa15bb14765bba506588b9df3c9bb9bd1fd8b90c042fb87fd6e2b8756c59b791b1e0b686e4f1b5ac359eb5749ad7b550f9beb4f9d206b43f2a19b3b99276b3590055b31ef8bcb27614de
  | 5, 6 => 0xf8bc70e3f7f98705f7a394a6f75d8f1ff72348c9f6799cc0f5a3ac71f5414126f40f5db0f397436af3951424f23420baf1c36120f0e9bf22f0dd32ccef2fc12eedc6eba9ed450546ecb655a5ec3c0d8feb852da4ead485c6eac77d77ea9ba96dea634bb1e93598a6e8d2e33ae7d78a7fe7cbe190e7bfbc5ce755db61e66ca879e612b3f4e4fac21be4986f23e3c4be77e287aabae2615445e237f4cde1b5a2f2e1405b6ee13f0746e0f9c981e0729626dfd3cf5adfb1e49bdf6f0ab3df1427aadf0170a5dee5c328de9de427ddc13115dc4af102dc39a819dbab889fdb6d4315dae0c7d6da7e182ada4841f0d93f6037d9353fffd71a82aed55e7994d537c90d
  | 5, 7 => 0xfedc8214fe4558e9fe3b418ffde37f2efdcc06fbfd836b86fd52c824fc92346bfb7d65c7fb2b7400fa989107fa23eb00f9d48034f937366e
  | 6, 0 => 0x1afd6b9b1a97ee6d1a7060ed1a3a1c6b19c45e5419851220197221b9196db557195e534018b614d5182d5b7c17f32ae3170178b316ee3d4f15ba0beb1524e27914daa849134e83c412ae272a12815324125ffa7212184d6e114ebebd10a49abf104786801036f8d60faa640f0f4a3ef80f0260ba0ea00dc20e6d31dd0e310d2b0dead9580d33c5a30caa99c80c83a1b10c3d23900bf6aff00bbb60490b342cee0a7c10cf09eaa88c09db6df909ca308909310292091e0dfe090c821008e3ad5f08a582c60839925807d42f37077053ab0711df5306ce64c7064470e20603eb6104618c3e03ecae3503b23b3d02ba013b021f64a40111b8d200fb0dd200897a89
  | 6, 1 => 0x3c55fb053b85fc253aeb8cb53a9ef4f83983e33f385ec8e5384485d737b4e1ea378eeb7936f9446f36af15f83693d9ed363550a735b5dd4d34c5507734996d143483af6e346ee1de3442170433dda83e3396f5bd3320a7743270d03530d9886e2fd053572e26d17a2d2ec19c2c991a922c4877812b11d46e2a4967b92a19191029e79ab829e1ed2729d664f2293946c128bde8e728aa4f66288c521526ed5a4126d1e3a826ce869c25ed0ac8248bbf1a2407673223c6a79d23be7d1d23b7490b232cbba923181aae214ab403213b338820b34112201c809d1fd327d51fc69b7f1f67255c1f65d2121f6545a61eb258871d3888941c2d5a561c2883c71b74ee21
  | 6, 2 => 0x5d0e41fb5cf4d2525bafac8c5b5a05995ade58fd59d0c18c59282cbd58d8d95f56132c01551ad0d854fd27a554a618645475dc90545ec2f553de039152ce7a0d523241d6518fca9750fd74fb50b95ac150a5782c509ee3bb5067279d501b71055005f49a4fb2a9b84ee98b7b4d81259d4d7874084d6ef4044c6505174c2eb4744c1a46d24c0a56644bc13e3c4b7aca9c4a25c1144a0f375949dac674495a244b494e4b3548b9f72647bdad04476b39a246dceed74638bc0345bc751943e5a6ea43cbfcf343c9baf24370c8e14320fbc042f16d4142ab3da940201faa3fdbfbbe3f6479383f35d7db3e70bac73dbf5c3b3db6d7b23d8976753d5622633cc8bc90
  | 6, 3 => 0x771306257710c424766ca3b6765bf0947604fec775b96b537539f7f9731fcf417302874e72a23d7272a0ca8172944c2672897b4170b4b3047010d409700fc5c26fd7207b6fc3cde36f4f97746f1fc9a86ecbae436dfa5ab46d380ad06cb2dc486cb09a476ca8c4ee6ae9cbdd69e39a5d69cefbe2696d0a13690f83c5690aad36682e6a1267df950a675fe497670c46a466ab59c66687703a65af9be5659ff4b5657125746521c88b649bc8f06475d26a646c32f36431d15f638b81de6386bc6963452774629c355a61ef7ce361d22e4b5f90f1ee5f5742815f4ab62b5f4421ba5f0d46445edd3ff35ec4ea975ebcee5f5e4b50c65e30e82c5d2ea3ea5d2b3910
  | 6, 4 => 0x98aaad38985cf40b97ef37ec95f88d8495f5af5795da5ee8944cfcf7932cc93292d0ea7292cc13e3925c6e2e9257979f9207dfbc9113e54390a4cf1e907948c5904291b48feb42498e99398d8e73d1928d17cabe8c46a2a78be91fc38a96d33e89a9dbc08995157d899352058902944a877dd295874c40ca865966d085cc40fc836d2b3f835f454382c025a782bb4f1882b7a0e1826ea7448225c3c8819036ec81729c498130fb408114018c80b969de7f95e64c7eb9f2877e6600e87d7f6cf77d40a7707d0d91217cf787ec7c8a54887c705a907c61dcbb7bb003667ba6d3ae7ba149027b0a16d17a7ef4677a230fa478f12a1a7848f15877e18a0e7753fbaf
  | 6, 5 => 0xb0895a51b0249487afd2b5e1af404625aea3e454ac705342ac2d6267ac2cdf9aac060e0aabbf6962aba704fcaba22e6dab441eb1ab289340aa771641aa6de689aa1a58f5aa0d627fa9dec7c5a967b509a8d44127a893f554a86a6d81a8680696a6bbcd35a62f7472a60b8ae6a5f74489a5d08473a5a38837a5240f61a42360aca3f04d9fa3954a7ca38eb60ba30ad715a30732c0a2c94220a1f3eb45a15648f7a0c86963a09dd9d8a08b4f63a0268548a01711039f150c9a9e4905439e30911b9e1a31a59dcf6b729dae82859d87a19b9d66a6939d544d899d1f6fec9ccc103a9cb705f59b9696a99b705a969b35481d9a6273a999ba330f9937f8a098ac4769
  | 6, 6 => 0xcc129c54cb4886e5cade44d0ca668de0ca1aedeac9d5535ec999f352c98d3df3c95f92b3c85d4f38c84a408cc7766985c72311b3c6d48c04c6d3aed9c6c05636c5cddd7ac3c051f7c3be0461c354cf67c335e68fc319ef88c26c050fc1f2c1f0c1f05e74c1a9de74c125f06cc1216e61c0b515ecbffd4df6be2acb1dbcf2fd78bcb07981bc640ccdbc5f363ebc1deffcbbfce346bbadd7b2bb958b4ebb341e12badc8423bac8af38ba1a343fb9a07002b960281ab8c0f885b7de59b4b7b1869cb738437db6891b2ab6072ed9b602584ab5891973b4d7401eb3a7511ab3735c66b358a598b341a186b334bc0cb32afe92b226581eb1fe262eb1857134b10d0336
  | 6, 7 => 0xe4fac21be4f2db4ae4296e8ce3d75963e3c4be77e3a77b58e38fb40be3671ea8e35c799fe1c69957e1c0e00ee12f2666e02c7f6ee021f484e01f22d2e00f6a0fdfe30ab0dfe12afadfb3d43ddf9b2bafdf0170a5de9de427ddc13115ddb46de8dd39c8efdd36efa1dd329d31dceac13fdc502ae6db6d4315daec4641dae0c7d6d9ec5d2dd9809bf8d93e4dbbd77d5e07d71a82aed6dc53aed6d5bf3dd6a39f5ad635f13fd5ef881ad579ca03d55e7994d50c53cbd5034582d48d2605d3d117a3d3cad621d35a4ce8d2dbdfc6d2502e8fd1208013d0c36bd4d0b1d339d062c003d0264963cf7e460ecf689aeacede23decd717ec5ccfd6e7dcc7f01d2cc7c29d1
  | 6, 8 => 0xffe6dcc9ff8a7eaffeddb8cefe4558e9fe32bd06fdeb0453fdd207b7fd74055afd61eb87fd16224afcd1e059fcb1b576fc80537efb677209fb02aea3fadfc848f8daae39f735a148f71870d7f7050d93f60d3d7ef5155268f4925bacf3af46b9f38ada76f33df63bf2dcc044f2b8d6b8f1556dc2f0e9bf22f0dd32ccf0dc2aa3f0911de2f07773ebf0468399ef56d08def161545ed8f562eed3d852eeceec67becbc01e4eca4e3b6ea9ba96dea7f4cafea01995be9b52c15e8c92918
  | 7, 0 => 0xff8168a2ff13f26afd61eb87fb11fd5bf128d277f1098be0f0dc2aa3ebb17d13ea42dbb7df9b2bafddbd1ad3cdeaa29bc1f2c1f0bffd4df6bfbccff6bf8fd7bebc640ccdbc5f363ebb341e12bacb92cbb5f0be62b1857134ac70c7eeac2d6267a967b5099e6661649374a8b293621e3d9113e5438a8f72b582bb4f187fad04137d6da2187a230fa477130625766ca3b67407ca1a6f4f97746cb2dc4869c0e251638b81de634d93e653f08e0653de03914db527d74c71e21e43cbfcf340d17e3640bef3c13de9876c3d5622633ce606333706b1443483af6e3060454f2aca779c125ffa72104786800f0260ba0e310d2b0d6ebd47
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x5f83
  | 4, 0 => 0x28097b303a7c8c574f835d7c5e28285b7c662866237c2f7c8e83105b2b84287c7b7b5f4f507c83507c6a28428f22281a0f8e28027c082840287c8d
  | 5, 0 => 0x2f08841f080817080807224430235208027c001f300805084309710b02500b4a0008670107660b850f0410210828094a28280338222509351f0b3602082c092f
  | 5, 1 => 0x7221f08282c037b095022250208394e4c52281f501f224a0b5b0c0b0f220b097b5c1f076c09284675283f6689634a7b5074420f121966014f08420f084a0707
  | 5, 2 => 0x23617d55027b09090808012d3608707909082f1211665b400535084a7c2309102d482f3265027c3507015e7c4b540972005d64031a0b49662208180928032856
  | 5, 3 => 0xb2807662f28320840080b2f50662f0801082c8042096e6a00037b28081f6d5005057c0807096982421f4a28088b03087b081f28092f2527305257291723080b
  | 5, 4 => 0x4a504260096c7c084a220783190853547a8a6b0800511f0828320835021808000f2c0b4209676a0221280f4050191a082f28036c3e500c6c3509156058077e00
  | 5, 5 => 0x82285a0709211f03000b0b0a422f077774322809414066320f5429212f0b28500887101950782d09323408084709084f1925080916304a7b7319234c6f0228
  | 5, 6 => 0x8031f7b071f200f09080b501f814d0b08320102177c426207280b76291f020008244c7e066650082088681f1a66287c2c0b594528571f098608222c08761466
  | 5, 7 => 0x83b6650280b0828031f032f7f2c
  | 6, 0 => 0x210601001a0908093005000b3700230709180800000b20023d010205041021000828420042501c004a050308250306053807282c2800020809500c1a0709081f
  | 6, 1 => 0x10b0309181002070929000007090110090b080b0e0b091c0009092d1220091f0c081705080b090808300009070930000966230030024a500530021703212007
  | 6, 2 => 0x17121100060000663209280b0203002d300900005000071a001f052802024a10000b102300060905130001077b2700031400232c021a1f0b2507093006421109
  | 6, 3 => 0x382809070801030901080b0509072509001509072720203b2c66080b0017011f0501281a07000909000709000b00330b0b300907001a231312230800081f2920
  | 6, 4 => 0x393007084a00500007001817091b09100e01090b28321a06260b062517070900020800002c094a0c014223070501003500100509280807072805022a3c030000
  | 6, 5 => 0x5070809012309300b302d2c09282d2d011f00310b0205090b0100150910030905230005000509012c06061e0b002908090c00660634210b00090900060b0000
  | 6, 6 => 0x3200090b060909070b072300094a0708001000210b4202030b1a020010090232090d0a0906340b2e1f091f0910020208090029280229200007020605020b0066
  | 6, 7 => 0x2409170502030b1707080066000609060b0809240205100909201d0618090702230b050802230515500e1a141a23002300170000080b051f080a06392c010b23
  | 6, 8 => 0x939303b0608072c0900072c200937094202002836420b0508200106081a23093030100200090809352c0209010b01
  | 7, 0 => 0x3030000000009030005090003090009010001000300090905000000030000000003030903000300010900000000030000000100000903000505040000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_225 roots_225 6 s ws hint
  | 1 => checkCutEntry dom_336 roots_336 6 s ws hint
  | 2 => checkCutEntry dom_475 roots_475 6 s ws hint
  | 3 => checkCutEntry dom_490 roots_490 7 s ws hint
  | 4 => checkCutEntry dom_491 roots_491 8 s ws hint
  | 5 => checkCutEntry dom_498 roots_498 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_506 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_336 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_475 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_490 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_491 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_498 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_506 goalM u ys) : RunD dom_506 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_506 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 100 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 100 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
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
private theorem z5_312 : ∀ i, 312 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_360 : ∀ i, 360 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_408 : ∀ i, 408 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 437 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 437 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 (range_split z5_288 z5_312))) (range_split (range_split z5_336 z5_360) (range_split z5_384 (range_split z5_408 z5_432)))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_360 : ∀ i, 360 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 391 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 391 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 z6_168))) (range_split (range_split (range_split z6_192 z6_216) (range_split z6_240 z6_264)) (range_split (range_split z6_288 z6_312) (range_split z6_336 (range_split z6_360 z6_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 45 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 21 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 45 → Z 7 i = true := (range_split z7_0 z7_24)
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
def RootG (s : Nat) := ((roots_506.map (· &&& dom_506)).sublists.all
  (rootCheck dom_506 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_506 roots_506 goal_506 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_506

theorem low_506 : Lower dom_506 roots_506 goal_506 9 := S_506.noCircuit

def dom_507 : Nat := 0xffffffffffffffff
def goal_507 : Nat := 0xaa0aaa33333222
def roots_507 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_507 : Lower dom_507 roots_507 goal_507 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 8, 12)] (by decide +kernel) (by decide +kernel) low_506

def dom_537 : Nat := 0xf0f00000f0f0
def goal_537 : Nat := 0xa000003020
def roots_537 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_537 : Lower dom_537 roots_537 goal_537 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0, 4, 5)] (by decide +kernel) (by decide +kernel) low_262

def dom_542 : Nat := 0xf0f00000f0f0
def goal_542 : Nat := 0xa000003020
def roots_542 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_542
def pairsG : List (Nat × Nat) := [(38, 39), (4, 5), (36, 37), (7, 39), (4, 12), (14, 12), (47, 39), (15, 13), (45, 37), (45, 13), (7, 5), (44, 12), (6, 39), (4, 37), (4, 13), (36, 39), (6, 12), (7, 13), (46, 39), (36, 5), (14, 13), (44, 37), (15, 39), (6, 5), (38, 37), (44, 13), (45, 39), (7, 37), (36, 12), (46, 12), (47, 13), (45, 5), (15, 12), (47, 37), (15, 5), (45, 12), (4, 39), (14, 39), (6, 13), (6, 37), (36, 13), (44, 39), (38, 12), (44, 5), (7, 12), (46, 13), (38, 5), (14, 5), (46, 37), (15, 37), (47, 12), (47, 5), (38, 13), (14, 37), (46, 5)]
def r1sG : List Nat := [0x26, 0x4, 0x24, 0x7, 0x4, 0xe, 0x2f, 0xf, 0x2d, 0x2d, 0x7, 0x2c, 0x6, 0x4, 0x4, 0x24, 0x6, 0x7, 0x2e, 0x24, 0xe, 0x2c, 0xf, 0x6, 0x26, 0x2c, 0x2d, 0x7, 0x24, 0x2e, 0x2f, 0x2d, 0xf, 0x2f, 0xf, 0x2d, 0x4, 0xe, 0x6, 0x6, 0x24, 0x2c, 0x26, 0x2c, 0x7, 0x2e, 0x26, 0xe, 0x2e, 0xf, 0x2f, 0x2f, 0x26, 0xe, 0x2e]
def r2sG : List Nat := [0x27, 0x5, 0x25, 0x27, 0xc, 0xc, 0x27, 0xd, 0x25, 0xd, 0x5, 0xc, 0x27, 0x25, 0xd, 0x27, 0xc, 0xd, 0x27, 0x5, 0xd, 0x25, 0x27, 0x5, 0x25, 0xd, 0x27, 0x25, 0xc, 0xc, 0xd, 0x5, 0xc, 0x25, 0x5, 0xc, 0x27, 0x27, 0xd, 0x25, 0xd, 0x27, 0xc, 0x5, 0xc, 0xd, 0x5, 0x5, 0x25, 0x25, 0xc, 0x5, 0xd, 0x25, 0x5]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x70707050505, 0xf0f0f050505, 0x2d2d2d050505]
def goalM : Nat := goal_542 &&& dom_542
def NN : Nat → Nat
  | 3 => 1
  | 4 => 34
  | 5 => 29
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5a899745
  | 4, 0 => 0xec90eea4ebb49be7ea2ecfbee1d3fd3fd7f6aa2bcaef4848ca3728a7c953b9d5c6fc1e52b4b9755ca9135a4ea7b213799941e408977ad05b8d74da938c6827fb8bd0e1d877cfaa756b13f8816893ad096782a0984a1d0d304879147544456bc9425dd5973bfb3e5a2fe8bc072c44fb08253bdfa60ef1d0b60d6c048d0cab87380511320e0079395b
  | 5, 0 => 0xfd5946c3fb12fd45f49e83c2ee68b68be7a4b8aadf40e51fda1c11f4cf127037cb2b81bcc192cac4bc03b050a1e356927fb7d6e47de64c417bdc50a07a3857e5717d94e45aa9177256fb231655f34c4247a43b8d40b1142637f651252afa9608246706be1e5032141d73df570ae1ed7907bd6139
  | 6, 0 => 0x2f188a33265dc7320bdb5564
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6f503
  | 4, 0 => 0xb41c54d59044718414839624d38c24720414b3dcb4b398b4b18a448b9684d390245988249b9664b20a44b38c04dda0b4
  | 4, 1 => 0x9b9684b39004de9c64b51c64b560b4720a24d5a0e4de9c84b2c834b51c84b38c14b39634b41644cb9664d58c44bd9c64
  | 4, 2 => 0x718a245a0824
  | 5, 0 => 0xdd9cb3282d072d01ab38c9ab39075dd9cb4283567212d272d0b6ab96650596622596839175672ccb6ab9685059c62a02cb4112ce5988bab39685
  | 5, 1 => 0x72cc24059c82a39683896ce5984b672d045b39ab3281cb4092ce598ab672d025c59cb42d9cd5a16ce5a4cb672d465
  | 6, 0 => 0x2ce5992ce5a0ea0b39684
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf05000005050f0000000f000f00000000000d0500000d050c0c00000c0c0c0c000000000c0000000c000a0a00000a0a080800000808050500000505030300000303000f0000000f000a0000000a000000000f0f000000000c0c0000000003030
  | 1 => 0xf0f00000f000f0f00000c0c0f0f00000c000f0f000008080f0f000003030f0f000000000f0c00000f0c0f0c00000c0c0f0c000000000f0800000f080f08000000000f0500000f050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfbdff5ef7bf6efbea8bf99d02f8269505731205a07feff773fdf8f7ffe9ced3ae29d3759009841001077d013b02a00700e100fcc4207c81c200e90840991c7bfc0cef7e0dc0058c4b14758b1055d0198bf41f002000100408108a43d4234dd2e91487284698a5400001000006012
  | 1 => 0xffde5feef917cbffffbffffe7fb7ff797fbbe45f2df7f0fff6e8fcdbade35ee59d6af75bc2bdcb22d17fff77f7fb8ff4fffeefeff71fe9badc15ce481683bee8bfb9d83fa269505731205a07feffff7fdfbf7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x828126002106050d525c84d2ac0000000000000004140930010830000460088920920008c01112412400000000000007bebf6cffef7cf00046008892092105024c00420c3ffee7fdddb7db6bcab68decb54fd7956d1bd96a9f73f537ca6d3ac800000000000005cfd4df29b4eb2
  | 1 => 0x6e6ff6feeff7fa8c0ac83592c5351815906b258a6a302b20d64b14dfffffffffffffe8c0ac83592c534a1bbcbb2bed7c800230044490490004600889209250dde5d95f6be4001180222482494354972134ab0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x26881481001c2042840850800910212200184083080021020420000008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 28 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 28 0 = true)
def wireS (i : Nat) := if i < 28 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 28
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
  | 4 => 25
  | 5 => 28
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd5946c3fb12fd45f9e8ef2ce2322a23da1c11f4d951ccffb5440133829d8c5a7a3857e57909dea17604af39677154ae5f113b4556fb2316549275a640b114262f188a33287005c12589f7861e5032141d73df571aa7db3c13f16d930bdb556403291574
  | 5, 0 => 0xe866556ed8ca615acef15859cb4d495bc7e0f15db3ca3bb9abd53b68a60a07f99b33e4887ea621c37c0a098b79785b2e5e20bdb25c7aa2155b33a3495984d8124cbe205e499afc013ef25395321d4a272f188a332e73df612c09e66e288d2e70265dc73215956f1313f16d930bdb5564
  | 6, 0 => 0xcef158595e20bdb2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x96c9b07775107d154353a0823
  | 5, 0 => 0x1000001111100100000000000102
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_262 roots_262 5 s ws hint
  | 1 => checkCutEntry dom_353 roots_353 4 s ws hint
  | 2 => checkCutEntry dom_537 roots_537 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_542 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_262 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_353 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_537 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_542 goalM u ys) : RunD dom_542 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_542 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_542.map (· &&& dom_542)).sublists.all
  (rootCheck dom_542 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_542 roots_542 goal_542 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_542

theorem low_542 : Lower dom_542 roots_542 goal_542 7 := S_542.noCircuit

def dom_543 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_543 : Nat := 0xa000a030303020
def roots_543 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_543 : Lower dom_543 roots_543 goal_543 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 4, 20)] (by decide +kernel) (by decide +kernel) low_542

def dom_563 : Nat := 0xff000000ff0000
def goal_563 : Nat := 0xaa000000330000
def roots_563 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_563
def pairsG : List (Nat × Nat) := [(19, 51), (48, 49), (50, 51), (52, 53), (54, 55), (23, 55), (52, 20), (48, 16), (23, 21), (19, 17), (18, 16), (22, 20), (48, 53), (50, 55), (19, 55), (52, 55), (18, 51), (48, 51), (22, 55), (23, 53), (22, 21), (48, 17), (54, 53), (18, 20), (23, 51), (19, 49), (48, 20), (52, 49), (54, 51), (19, 21), (52, 21), (18, 17), (50, 49), (23, 17), (22, 16), (50, 16), (23, 20), (52, 16), (19, 16), (54, 20), (18, 55), (48, 55), (52, 51), (22, 53), (48, 21), (19, 53), (18, 21), (50, 53), (18, 49), (22, 51), (23, 49), (54, 21), (19, 20), (22, 17), (54, 49), (50, 20), (52, 17), (50, 17), (54, 16), (23, 16), (18, 53), (22, 49), (50, 21), (54, 17)]
def r1sG : List Nat := [0x13, 0x30, 0x32, 0x34, 0x36, 0x17, 0x34, 0x30, 0x17, 0x13, 0x12, 0x16, 0x30, 0x32, 0x13, 0x34, 0x12, 0x30, 0x16, 0x17, 0x16, 0x30, 0x36, 0x12, 0x17, 0x13, 0x30, 0x34, 0x36, 0x13, 0x34, 0x12, 0x32, 0x17, 0x16, 0x32, 0x17, 0x34, 0x13, 0x36, 0x12, 0x30, 0x34, 0x16, 0x30, 0x13, 0x12, 0x32, 0x12, 0x16, 0x17, 0x36, 0x13, 0x16, 0x36, 0x32, 0x34, 0x32, 0x36, 0x17, 0x12, 0x16, 0x32, 0x36]
def r2sG : List Nat := [0x33, 0x31, 0x33, 0x35, 0x37, 0x37, 0x14, 0x10, 0x15, 0x11, 0x10, 0x14, 0x35, 0x37, 0x37, 0x37, 0x33, 0x33, 0x37, 0x35, 0x15, 0x11, 0x35, 0x14, 0x33, 0x31, 0x14, 0x31, 0x33, 0x15, 0x15, 0x11, 0x31, 0x11, 0x10, 0x10, 0x14, 0x10, 0x10, 0x14, 0x37, 0x37, 0x33, 0x35, 0x15, 0x35, 0x15, 0x35, 0x31, 0x33, 0x31, 0x15, 0x14, 0x11, 0x31, 0x14, 0x11, 0x11, 0x10, 0x10, 0x35, 0x31, 0x15, 0x11]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x121212101010, 0x131313101010, 0x161616101010]
def goalM : Nat := goal_563 &&& dom_563
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x28ea636a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff000000000000cc000000cc000055000000550000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc7c896a95c62b0defeffe9dfb3dd6f35f7ebdfaddcf7bcde
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3047af011b4ff03f000207001107e0350c9000fc04800cc0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
  | 3, 0 => 0xc8aaac30
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_471 roots_471 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_563 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_471 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_563 goalM u ys) : RunD dom_563 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_563 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_563.map (· &&& dom_563)).sublists.all
  (rootCheck dom_563 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_563 roots_563 goal_563 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_563

theorem low_563 : Lower dom_563 roots_563 goal_563 4 := S_563.noCircuit

def dom_567 : Nat := 0xff00ff00ff00ff
def goal_567 : Nat := 0xaa00aa00330022
def roots_567 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_567
def pairsG : List (Nat × Nat) := [(4, 20), (19, 51), (38, 39), (0, 1), (48, 49), (50, 51), (4, 5), (36, 37), (7, 39), (52, 53), (0, 16), (3, 35), (54, 55), (32, 33), (34, 35), (23, 55), (52, 20), (48, 16), (3, 1), (23, 21), (19, 17), (18, 16), (7, 5), (22, 20), (3, 51), (32, 49), (6, 39), (0, 5), (48, 53), (32, 35), (50, 55), (4, 37), (34, 51), (0, 33), (19, 55), (52, 55), (0, 20), (18, 51), (48, 51), (36, 53), (22, 55), (38, 55), (34, 39), (0, 17), (4, 21), (32, 37), (7, 55), (3, 39), (36, 39), (2, 35), (3, 33), (23, 53), (36, 33), (2, 1), (22, 21), (7, 35), (48, 17), (54, 39), (36, 20), (3, 5), (36, 5), (4, 1), (34, 33), (54, 53), (38, 35), (18, 20), (23, 39), (32, 16), (52, 37), (7, 21), (19, 35), (48, 33), (23, 51), (3, 17), (19, 49), (48, 20), (52, 49), (6, 5), (38, 37), (2, 16), (50, 35), (6, 20), (54, 51), (32, 1), (19, 21), (52, 21), (7, 37), (18, 17), (50, 49), (4, 16), (23, 17), (22, 16), (19, 1), (50, 16), (23, 20), (23, 5), (52, 16), (19, 16), (7, 1), (54, 20), (18, 55), (34, 55), (32, 53), (0, 37), (32, 39), (3, 55), (36, 55), (2, 51), (6, 55), (2, 39), (0, 21), (4, 53), (32, 51), (0, 35), (4, 39), (0, 49), (48, 55), (22, 39), (7, 53), (6, 21), (52, 51), (48, 35), (2, 5), (34, 37), (4, 33), (32, 17), (2, 20), (38, 53)]
def r1sG : List Nat := [0x4, 0x13, 0x26, 0x0, 0x30, 0x32, 0x4, 0x24, 0x7, 0x34, 0x0, 0x3, 0x36, 0x20, 0x22, 0x17, 0x34, 0x30, 0x3, 0x17, 0x13, 0x12, 0x7, 0x16, 0x3, 0x20, 0x6, 0x0, 0x30, 0x20, 0x32, 0x4, 0x22, 0x0, 0x13, 0x34, 0x0, 0x12, 0x30, 0x24, 0x16, 0x26, 0x22, 0x0, 0x4, 0x20, 0x7, 0x3, 0x24, 0x2, 0x3, 0x17, 0x24, 0x2, 0x16, 0x7, 0x30, 0x36, 0x24, 0x3, 0x24, 0x4, 0x22, 0x36, 0x26, 0x12, 0x17, 0x20, 0x34, 0x7, 0x13, 0x30, 0x17, 0x3, 0x13, 0x30, 0x34, 0x6, 0x26, 0x2, 0x32, 0x6, 0x36, 0x20, 0x13, 0x34, 0x7, 0x12, 0x32, 0x4, 0x17, 0x16, 0x13, 0x32, 0x17, 0x17, 0x34, 0x13, 0x7, 0x36, 0x12, 0x22, 0x20, 0x0, 0x20, 0x3, 0x24, 0x2, 0x6, 0x2, 0x0, 0x4, 0x20, 0x0, 0x4, 0x0, 0x30, 0x16, 0x7, 0x6, 0x34, 0x30, 0x2, 0x22, 0x4, 0x20, 0x2, 0x26]
def r2sG : List Nat := [0x14, 0x33, 0x27, 0x1, 0x31, 0x33, 0x5, 0x25, 0x27, 0x35, 0x10, 0x23, 0x37, 0x21, 0x23, 0x37, 0x14, 0x10, 0x1, 0x15, 0x11, 0x10, 0x5, 0x14, 0x33, 0x31, 0x27, 0x5, 0x35, 0x23, 0x37, 0x25, 0x33, 0x21, 0x37, 0x37, 0x14, 0x33, 0x33, 0x35, 0x37, 0x37, 0x27, 0x11, 0x15, 0x25, 0x37, 0x27, 0x27, 0x23, 0x21, 0x35, 0x21, 0x1, 0x15, 0x23, 0x11, 0x27, 0x14, 0x5, 0x5, 0x1, 0x21, 0x35, 0x23, 0x14, 0x27, 0x10, 0x25, 0x15, 0x23, 0x21, 0x33, 0x11, 0x31, 0x14, 0x31, 0x5, 0x25, 0x10, 0x23, 0x14, 0x33, 0x1, 0x15, 0x15, 0x25, 0x11, 0x31, 0x10, 0x11, 0x10, 0x1, 0x10, 0x14, 0x5, 0x10, 0x10, 0x1, 0x14, 0x37, 0x37, 0x35, 0x25, 0x27, 0x37, 0x37, 0x33, 0x37, 0x27, 0x15, 0x35, 0x33, 0x23, 0x27, 0x31, 0x37, 0x27, 0x35, 0x15, 0x33, 0x23, 0x5, 0x25, 0x21, 0x11, 0x14, 0x35]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x70707010101, 0x131313010101]
def goalM : Nat := goal_567 &&& dom_567
def NN : Nat → Nat
  | 4 => 9
  | 5 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf51c56d3f4cf1d83b42bbea7a4e36a5963a7ac095c63dc220d290c3f0b41de6006dcd448
  | 5, 0 => 0xfb2cbf1d896cc35d87bfe3563103b38e
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xc9424ca744cb744dc944c7434ec744c763497404c7414
  | 5, 0 => 0xc976550c9744c97645c98765
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00ff00ff0000ff00ff00cc00ccff00ff00000000ff00cc00ff00ccff00aa00ff00aaff000000ff0000ee00ee00ee00eecc00cc00cc00ccaa00aa00aa00aa880088008800885500550055005555000000550000330033003300330000ff000000ff00000000ff00ff
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xab31057bfdbd5ddfd75927ed72bbf2b6eff13f7ffdffffffdfffe7ed77fffbb6ab110569212d5899d71126c9720372b4cff03a3ffdf7fff7cbeec76d55ffdb360370021ffdf51ff68bccc16c51ff9b320330001bfdb51dd68348016c50bb9232cce03a3efdd7e767caeec72545fcd926cce03a3efdd7e767caeec72545fcd92600400206d4500764088cc004015c890200400206d4500764088cc004015c8902ffbffdf92baff89bf7733ffbfea376fd0330001929a518928340016850a31230331fc5c102281898351138daba0326d9fccfffe4024ae2297cb7fe93af446dcd54eefa96ded2a76628eed9368dfc8d4b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfbfffffb6ff7dfffc7dffffff7bbffb79b7fbff0014555d5c29fe7eff700fbb69b7fbff0014555d5c29fe7eff700fbb6e3ffff7b6fb79f6f87cbdffd77bbdf37ffffffffffffffffffffffffffffffffe1d9de7b6fb69f2a85485bfd53bb9633bffffff495fd77f5fbffffefff5cfbfe03373f30000501450283c76d6500d926bffffff495fd77f5fbffffefff5cfbfe03373f30000501450283c76d6500d9264000000b6a02880a0400001000a304014000000b6a02880a0400001000a30401fcc8c0cffffafebafd7c38929aff26d91e262184904960d57ab7a402ac4469cc6480400ffebaaa2a3d60181008ff0449
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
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
  | 4 => 3
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf4ef0818c910857c32ee2393
  | 5, 0 => 0xa5e2e6eb32ee2393
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_475 roots_475 6 s ws hint
  | 1 => checkCutEntry dom_563 roots_563 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_567 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_475 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_563 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_567 goalM u ys) : RunD dom_567 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_567 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_567.map (· &&& dom_567)).sublists.all
  (rootCheck dom_567 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_567 roots_567 goal_567 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_567

theorem low_567 : Lower dom_567 roots_567 goal_567 6 := S_567.noCircuit

def dom_571 : Nat := 0xff00ff00ff00ff00
def goal_571 : Nat := 0xa0033003200
def roots_571 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_571 : Lower dom_571 roots_571 goal_571 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000, 8, 12)] (by decide +kernel) (by decide +kernel) low_490

def dom_590 : Nat := 0xffff0000ffff
def goal_590 : Nat := 0xaaa00003222
def roots_590 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_590 : Lower dom_590 roots_590 goal_590 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 8, 12)] (by decide +kernel) (by decide +kernel) low_542

def dom_597 : Nat := 0xffff0000ffff0000
def goal_597 : Nat := 0xaa000033330000
def roots_597 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_597 : Lower dom_597 roots_597 goal_597 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000, 48, 49)] (by decide +kernel) (by decide +kernel) low_304

def dom_605 : Nat := 0xffffffffffffffff
def goal_605 : Nat := 0xaa0aaa33333222
def roots_605 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_605
def pairsG : List (Nat × Nat) := [(4, 20), (19, 51), (38, 39), (0, 1), (48, 49), (8, 12), (50, 51), (4, 5), (36, 37), (7, 39), (52, 53), (42, 43), (0, 16), (3, 35), (8, 24), (54, 55), (32, 33), (11, 43), (4, 12), (34, 35), (23, 55), (8, 9), (40, 41), (57, 49), (61, 29), (14, 12), (47, 39), (47, 43), (15, 13), (52, 20), (48, 16), (45, 37), (45, 41), (11, 9), (3, 1), (23, 21), (57, 25), (60, 28), (26, 24), (59, 51), (19, 17), (56, 24), (45, 13), (30, 28), (63, 55), (61, 53), (31, 29), (59, 43), (18, 16), (7, 5), (57, 41), (27, 25), (22, 20), (44, 12), (0, 9), (3, 51), (32, 49), (6, 39), (0, 5), (8, 13), (48, 53), (32, 35), (50, 55), (4, 28), (4, 37), (34, 51), (40, 43), (0, 24), (0, 33), (8, 25), (19, 55), (52, 55), (0, 20), (18, 51), (48, 51), (34, 43), (36, 53), (22, 55), (4, 13), (10, 43), (38, 55), (0, 12), (34, 39), (32, 41), (8, 28), (0, 17), (3, 43), (4, 21), (8, 41), (32, 37), (7, 55), (3, 39), (36, 39), (2, 35), (46, 43), (3, 33), (23, 53), (36, 33), (45, 29), (2, 1), (22, 21), (7, 35), (6, 12), (48, 17), (26, 28), (59, 55), (27, 51), (56, 49), (54, 39), (36, 20), (57, 53), (27, 29), (60, 29), (10, 9), (42, 41), (7, 13), (46, 39), (3, 5), (36, 5), (15, 43), (4, 1), (34, 33), (54, 53), (38, 35), (14, 13), (56, 25), (18, 20), (3, 9)]
def r1sG : List Nat := [0x4, 0x13, 0x26, 0x0, 0x30, 0x8, 0x32, 0x4, 0x24, 0x7, 0x34, 0x2a, 0x0, 0x3, 0x8, 0x36, 0x20, 0xb, 0x4, 0x22, 0x17, 0x8, 0x28, 0x39, 0x3d, 0xe, 0x2f, 0x2f, 0xf, 0x34, 0x30, 0x2d, 0x2d, 0xb, 0x3, 0x17, 0x39, 0x3c, 0x1a, 0x3b, 0x13, 0x38, 0x2d, 0x1e, 0x3f, 0x3d, 0x1f, 0x3b, 0x12, 0x7, 0x39, 0x1b, 0x16, 0x2c, 0x0, 0x3, 0x20, 0x6, 0x0, 0x8, 0x30, 0x20, 0x32, 0x4, 0x4, 0x22, 0x28, 0x0, 0x0, 0x8, 0x13, 0x34, 0x0, 0x12, 0x30, 0x22, 0x24, 0x16, 0x4, 0xa, 0x26, 0x0, 0x22, 0x20, 0x8, 0x0, 0x3, 0x4, 0x8, 0x20, 0x7, 0x3, 0x24, 0x2, 0x2e, 0x3, 0x17, 0x24, 0x2d, 0x2, 0x16, 0x7, 0x6, 0x30, 0x1a, 0x3b, 0x1b, 0x38, 0x36, 0x24, 0x39, 0x1b, 0x3c, 0xa, 0x2a, 0x7, 0x2e, 0x3, 0x24, 0xf, 0x4, 0x22, 0x36, 0x26, 0xe, 0x38, 0x12, 0x3]
def r2sG : List Nat := [0x14, 0x33, 0x27, 0x1, 0x31, 0xc, 0x33, 0x5, 0x25, 0x27, 0x35, 0x2b, 0x10, 0x23, 0x18, 0x37, 0x21, 0x2b, 0xc, 0x23, 0x37, 0x9, 0x29, 0x31, 0x1d, 0xc, 0x27, 0x2b, 0xd, 0x14, 0x10, 0x25, 0x29, 0x9, 0x1, 0x15, 0x19, 0x1c, 0x18, 0x33, 0x11, 0x18, 0xd, 0x1c, 0x37, 0x35, 0x1d, 0x2b, 0x10, 0x5, 0x29, 0x19, 0x14, 0xc, 0x9, 0x33, 0x31, 0x27, 0x5, 0xd, 0x35, 0x23, 0x37, 0x1c, 0x25, 0x33, 0x2b, 0x18, 0x21, 0x19, 0x37, 0x37, 0x14, 0x33, 0x33, 0x2b, 0x35, 0x37, 0xd, 0x2b, 0x37, 0xc, 0x27, 0x29, 0x1c, 0x11, 0x2b, 0x15, 0x29, 0x25, 0x37, 0x27, 0x27, 0x23, 0x2b, 0x21, 0x35, 0x21, 0x1d, 0x1, 0x15, 0x23, 0xc, 0x11, 0x1c, 0x37, 0x33, 0x31, 0x27, 0x14, 0x35, 0x1d, 0x1d, 0x9, 0x29, 0xd, 0x27, 0x5, 0x5, 0x2b, 0x1, 0x21, 0x35, 0x23, 0xd, 0x19, 0x14, 0x9]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x70707010101, 0xb0b0b010101]
def goalM : Nat := goal_605 &&& dom_605
def NN : Nat → Nat
  | 3 => 2
  | 4 => 23
  | 5 => 181
  | 6 => 490
  | 7 => 732
  | 8 => 202
  | 9 => 18
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaebdb78970d28d72
  | 4, 0 => 0xf7c5815ad4c23c23d24ba78dc686a59fc0fc9117bf71e412bb557071ba378d0799f4649c95f2ed2c94a53d4a8186b9fb6423f02d563ffd4c43f45a963f7e7c6e39d75bc82d8382a9190134ff095cfd6f0609307f03b5dcc903726309
  | 5, 0 => 0x625343c460206c765d9e3ce75d2acb8853f6e86d53f2b0864ee1cb6d4ed220234b9f65b14acbcd8d4917ea20483aa10c457eec284370c97a417d74b840f82f323e37af323c6b3a4f3c6857b83bee852e3824631a3706228131a051c6315f01db310c8d4f30d5d81d2f2d030c2e3a19112d7c77052d1dcd7829dbe05729b56188297e998e27d5565f26d54ca426ae26ad257f327625252d3422fd4a4c21a00368212e2bfe210e0d4520b506c71cb38f571ba59d9f1b030350195d5a1a18d67d36155be2aa14268f9213830f0b1271ba84115d295b1158dcd610aad1f2102976ff0e9499900d85647609d1dba6068469f505fdda1c03f9be3f038d001600dd494f
  | 5, 1 => 0xc2ba25b6c2547085b992a2b8b80e122ab606c60ab05fa564ae37d80cad6a0476ad05d7deab7e3af3a9cdaeeca854e776a6a719b5a55969d3a4ec4768a4c67cc5a4268e46a20b2c81a20a3c16a1783a9aa027954c9e7709459dbac3d298cfe89f98a906169600c83695eb93c0955c3e899543262a92089f858f9c05848ca790a68b8b804288a01f15882dc74c86ef930e867d3b4585e45f9c82c9b27581cdada2814872688124093f80d61a9f7fe0da637ee8412f7d2291cf7be0a0f87adb27c87a81294e74d81cb671bf2b92715766566dcf12c46be4d68d6b423c3e69de537f699c93086914bc2368d5b0d36778192366f429d565c78d1c659b1b9864827835
  | 5, 2 => 0xfff846cffdb0034afac58471fa893d39fa302466fa160035fa0ce7daf93abca4f8d8b132f77128cef51e63cbf465c734f331908cf1ca0828eeb64233eccfb64dec2c0161eae49258ead71325e93169efe90f218de877759ae86030a6e6c6e993e57668ace52ff27fe52ce6e8e528f8c4e2f81e46e2e0b53fe11fc8edde09c6b6dd009f77dc593aafdbfafc94d87c9865d6c86586d6bc7433d6b21a09d5ac47f7d5299cf3d4cce9ffd2fd6ff7d115538dd07eaa91cfc15881cd488ca4ccbeb6e3cc0c166dcaebb990ca60a474c5899e07c564ec0c
  | 6, 0 => 0x1e5e01be1de352981dc739561da48c7a1d88b5fd1d658a591cf25eef1cc742441c2f41841b5faa3f1b0ff7261a5d945319f492c1197300d518d0a239183c31f217fd6bd417905a0b176f94221723f9b61695d3cf15dfce041531315d14c63c31144d721b144d3551130855ca124c226d119175d8114164ba112c8fe710ada04310975c051038ad5e1011cad50efd143c0db3c0fa0d54587f0cb46fd70ca501c70c30fea90bffe6320bb6ef000b40c1280af475c00ae6da5a0a03f21d09eee92d097164440955f39606f5ce9f066b41c6065bdc61054d551a04e7205504bab5bf02f4450102b5b581028eaa7c026d1c8a0250646b01e34f9600b4bbbb0008e3d4
  | 6, 1 => 0x41c0b9d84039ae834036c10f3fe12f953fa2fc983f63975c3dd1fa013dbfa7b33d6089e83d44569f3d24cca43cf262c63c69c2423c3837133a32c6173a22ea7539e5c89039bd35443971b74339360ccd388982e837b96942379d35f9376d2e4836d969d135102c3434ad0a8333b176d5336641ae32fc7e7c30df228d307393012f81bd242d67bbe02d555dd62c59ca282bedc5d12b3801e729a7721529a00960292f2c2f27c130c927b99db826f94edc262cfa05262b877c26100f3324e94d4a24d2c9352470b8cd246e9c9d23d270f222ebee0b22a0c86d22919f76226e62ea220d095f21a3ed812168e90821331a7220cd42991ff398a41fbdac351efe5dd4
  | 6, 2 => 0x6589b5816394c6206343241a625ee49661d11ee26101dd0a609a2eae6077e64c607081675fbe18ee5f864cac5f3d3a905f3c4d2a5f12fb505d5a5d275c3f1f205b7ffa165b7bc7895a4fbe8459952c845937532d58e9549d57e58de35738c896571c923c54ac42db546d7cbd54436444528f9d5952658a4952379f6a5234d1425222888451ac5bbb5191a7f0516b4a9350bd830450515f3e501d46c44fe55d244eb1aac84e43d87f4e312a454e2538f24d44b5374ca2b1b74c95892d4c4a40324c35aebe4aca5ed64aaa3e984a8c18c54a6634b6491512b048d88fa3487e184c47899fe9472a1d40471fe63d44b1516343f4515242c8484d42547e4f4208611a
  | 6, 3 => 0x871a4f8185f0b34884ee293584462b468411290584071ff1833bb76a82a3ca7b82807a298273581b8201f371804992a27fc0f6127f81b4d27f151e2b7e6a085f7ded2eb47d9496c47d669edb7d5cf5c37ce8bedd7c5ad2cb7c2cfebf7c13e4767b6282fe7b3832d67af5c4d57a92800879c8e8ac78bb9ee178545fea78460e0e78016e4c77bd717e76a3d3e3760a1e1b75911230750fb24d74f2e10774297a2b740d46e27307704d7253719e71e3266f71dc5194717ec4f471319fa170fcb33d70a3816370a19a156fab97646f20d2d16e8c7a906e7c99126d7046ca6c246f6c6b984ab468342aa867e9cbb667c9262467a98add66fa6d94662ab04b661f06f2
  | 6, 4 => 0xa5bf79dca5b590f6a5767d6da5161f87a4eb7bc9a4869237a3f9fcdfa352dfdba3410ad3a25290e7a0fcbbf2a0e75e4da00a8e099f5846969ec4821f9d91c22c9d1d8ce49d13f6189ce7f7359cd4c21b9b3b7bdb9b35a6439b1ed1ab9b11e6f29a660f0b99b8e166997e58fa99544b9e990f1c8d98c9a36d987f3b2c983a4226981dcb86976cd5729723271b96808ccc96053d6d94dae3969457810e93eab832930e625e9277127892035b789200dfe491fc9ef190d96c2690c61ed990a58c588fd994338ed59b328eb060688e29082c8c94cd818c46b2778b8f54518aebd3ca8aa74f0f8a4da24189d66c4c88f49e598881e786884c141e87e38e9c87aa0cfe
  | 6, 5 => 0xc6365797c52ff14bc478bb7dc3bd8bbac3b2c710c3892839c3605727c3082a70c25d1f34c13bec2bc0582317bfac3d08bdf42dc7bdb56306bdaf7fb8bd41ac06bce7b0e7bcbdc977bcb9a38bbc7536e9bb7ea446baeadfcfbada1948ba04a7adb8cae3b4b860f3f1b82e9f20b812b626b8085f12b7e74bbeb7e5e134b7cd2f7ab61ca373b618fe76b5a073f1b57aa94eb5619911b52bafcab432eee7b3de6fa3b3d3ff0eb2d7f537b2be689fb22de39cb223fab6b0dbc1d5b07582cdafba786badf53d39ad0aa4ffac8c07f3ac86c2f6ac7cda10ab81f3d8ab15420baa1994b7a9b7a28da9ae39b3a985d040a9841528a8fa0081a8f32f51a824c6d1a749bc3f
  | 6, 6 => 0xecaf291deb7ce418eb578341eaf14d09e9a68fa2e927f051e8fabb2ee77a3054e6798002e5e5bb8be5811688e408c330e3cc4493e36cefaee34d9b4ce3480bdee2b2575fe10557c7e0fa35ebdfc2f0c4df14d420de68411ade517c89ddfcb92ddd84450edd783139dc9714dbdbeb3cf4db14d0fddaac6b09d9338dc7d91bc663d8c12074d8a85504d7dd2468d781f7dbd759886fd5f6fbb1d536f5efd4939047d477d0e5d3dfb603d3933804d26007dcd22f29fcd13215f9d01f42f6cf8fd549ced0b03fcd5b0627cd497d0fcd489d2bcc880956cb5b7545cb41e915cb207151caa2266aca8253abca5f54e9ca1e5b65c9d9b5aac9477c08c8c23eb3c6e30cd1
  | 6, 7 => 0xff968c0bff139519fee99976fe860c00fe5857cdfde60004fdabfd14fd4d245bfcc5fbe4fba63a1ffb98bee1faf66961f9c7cf16f9aaa2bef9145d2ff8b13727f89fde81f88ccdfef83edf5ef7b9c4f9f5e11371f5dd254df58ef20bf524d58ef4786ffbf43935cdf42e0de8f4038218f3b51864f37ef7c8f3546ab9f31fb130f2890f5ff2663becf1e9ee0df1aa1436f0fe3c4fef7db4e8eed1dd01edb4cc00ed2150faecbf1b46
  | 7, 0 => 0x146907d9140640e713fe972313bcd6f2138b29e312ea5eee12df51fc123e8707122fef1111e323c211bfe70711891bee1182c6e910bd105d108dfb001082e40b0fcf05c80fa306e50e8bebda0e61175a0e5a0b6a0d6a41550d0b05da0cfdf2310ccafe550c43a8550be393a40bb355150b87a54f0b2284d00ae6da5a0aba57dc0a7bfb9f0a5324ae0a2984140a27e52209c7651609bde8e109baeccb097f4255096563b00929b8cc08d2a61808c04d1d07cb813407c320af05eabb970560aa7204fa6d9d04d4175504be8b60041f91400408974203afd08103ad58cf031a00dd028cb8b40245bf830224608e0221091901b667000188bf7200fbd79500bcc889
  | 7, 1 => 0x2870857728448694282ec36b28044c7226d06c10267759e5258b998624a4de9023f20d1c23ef87b5238ec6a0235d294822e36ade22c964d122b12ef022b0f35f2267088322272e9b21f591432161cccc214525f521294b6a212934402118d8ca20ecd9e7207661e8206d00e3204cfb9c202b40b220209e951fc1b3651fb6c0891facd7a31f8d8b901f30e9051ef51e261ef2cb461e9a33da1e6d8bf11d828b091d64beba1d283e9b1d1a31a91cffd5281ce99b8f1c9375ba1c6b1b891c54452b1b71b8241ac5e03d1a916ccd1a84200c1a0a201f1a075c1a195e4838191c880718f4e10a18917f94186580b1176707ad159b4cde15735cea15613a2614aa6f0a
  | 7, 2 => 0x4312d49642cb6874423d3c4e3d2a48803d21d1683cdd86b93c026b2a3bd5ac933bb9a0ba3b816d613ac91be639f7320a39bb472c3955a8f738372d0737f2c06537ebb095371501c736f1a5a33657a2c43560f3d8355cf2863532e67c352654443522c0de3497f91d348ee9a334486d3034142686340e40b13379d36b32ac8e81319a2cef31411d0930fab30230c01f4030a9394630a1bc50307c57413033a873303247ff2fcef3112f8670182f33f4072eee210f2e80ed852e64e4b72e19b6e22dcf06922dbf2a542dab6d182d3564552d1f3c4a2ce36e0d2c9474892bf30c492ba8a4082b53925c2b4734622a71985b2a272d5e2996a85b292cb8d4290449ee
  | 7, 3 => 0x5896b7bc589549a657d412c6578258d056ef3ca256e6f49656cabf7a565e118d562a7ec35629f48555e3586255c608d755b239a655657dec553eb09b5539a68b551057cc54ed09cd54b57d0354647fe5542425a852ff815752f74cd952bc8da351db382a51d04e7c50eaed9850572921501119c34ffb3acc4fdcb7b84f978ff54f961a4d4f5a6fd74f45e9274f10c1804eea42664ec079ac4e2ff7f04d677ab94d61514e4d5cdc8e4d0cd3384ce67cf04ca0b7c64c36b62c4b88d20f4b0d21fb4afbfcc34a336eb44a058ddf49c8cc9b4988577f4904d46948d046db48c7068b48a0c9da488041ea4853a48d46f997204697f60b459be4e1458ec01543d4b836
  | 7, 4 => 0x70ac39d1709346887084376f6ff5f9776fc727d96f32a1e06f309df76e09f0ed6e0698db6d1f9e616cf7b6ca6be1a7606bd124bc6b6c46d76b05192b6ac996826ac3948b6a698cb7699d812669548d2468631d3267d0bec567c3a34567a812d067337fab66ac99756608fa686555e6036524191e6494341264745d5b646a747563fe5a4f63ad6c7e63634274630267b362e9c1c9626ea33c6262777d6245d47960ce89d56088d7de5ffed7895fef18d95fcd3a315f4c913f5f3975ba5eb14dbb5e7132cc5e6b51f15e3515025d995c535d42a1235d16364c5ce9db475ce623645c90af7e5bc6de3d5b6d297d5b407a405a96d7c95a6b1ea859cb464e595fc073
  | 7, 5 => 0x872b76db86dc7d5786be4aa4862d03eb8602dca985c3ded685a70d90857e4e198574e55284d37d12846f362c8427a52b840dc6868369a8098360384683079e2782771924825d3a7f8232e66481eaa73581c22c528157adec805bbc037fd4ff5a7f68fc7a7e5e935e7debcb257dcdede77d87c3987d7732a37ccff87e7cb619d97c1ebfe47bf1d2657b6d87f279d5e149787d52ad786dfc5977f91bf477e158ac77d231ef76b692d376525e35763de20a7630d8f87608af6475f5621175eed0bf75ca695375c6674c75619d9a74e4177e74c6a80d74a7de20742ec0a373f750a37371dd967322a3cc72a641717178456271686d2e7124adf07113677d710610ef
  | 7, 6 => 0x9af55e729ab8455a9a1dc36299b2b20c9944d26b9897bb259889b7f1986e80b79836ef269836075897d1cea7966cf29496672293965c9589964ecda79601a98895259173951124b4949a118394726a86945b23ae93b97ea493a98caf939db1c592dc81ee9278bbe5923619c091ecb7d9915d5780911947fa90ef5e1990b574e3902baca990099cfc8fe691558fcabecd8fbf402e8fa4fb548f3a606e8f2f8aec8ee001eb8ea57a8d8e5910f58e4b49138e49db9a8e3d634f8d7869e68cd668ab8cd297818c4597338bb636da8bb5fa108a7a9db88a711a898a1656d289b4e72c8994e1e589886a4688fa3a9788b1f04f888b0dc687db306f87bac33d877d6fae
  | 7, 7 => 0xb09a7092b094df54b0728791b00c731faff2ea26afdfdc54afcbe12cafad86baaf78aea8af374c79af0aef8cae8c1e47ae45eeb5add89541adcd7a96ad036e9baccfe86cabf11c7dab1a3b94aaff46a0aaaa5796aa536eb9aa24c086aa00dfa4a9801ee4a8c61426a8bd2881a89b3d79a82659f0a82101fba7dc57c0a7752a14a73369e3a6bc5e71a5c927e6a57de989a4acb5aba3c28ee7a3146bbea2fbc20ca2b78801a2b50c6da2a93d64a1d1a3aea1b636a0a11c581ca0ed920da0de5c31a072054ba03a73ba9fd6c8e39f2262779e99c5e79e7077289e6f30de9df5bdfd9dc49f419d4c0c269d2176fd9ce7df8e9ba8ca2e9ba3ae399b3b35b19b151477
  | 7, 8 => 0xc7cf9c77c73fbf98c6e1429cc6d0b546c6aa6d36c609a241c5f87b2fc5d82793c527ade6c4929c2cc44cb7a0c3b304f1c39b87c4c2df77a7c2ab2600c1438dfbc129af56c0df4715c08a7c9fc07dd76fc06ea4f4c03c173ebfcde3fdbea969c2be8696e4be4929dbbdfcbc5bbdbed188bd9d51f4bd8dcad7bd3aef7fbd310699bccbccecbbe3dce6bacdc140ba6ddb7aba39fcc9b9a8cac8b8df763eb8a25620b7a27342b731e415b6e2d1dcb645a547b638eaa4b5ca4c10b58df277b56ba5b7b554a760b53abec0b4c6bad4b4b39649b3f5375cb3a27b62b3520c41b31d0180b29c2d66b2367835b2265297b19b8ad6b1498684b0da7c02b0c810ccb09ed18c
  | 7, 9 => 0xde4dbcd2de41b497dcee374fdc56894adc46d9ccdb3dab48daf1b18fd9cc1db8d9c3afa4d984ba31d9427884d913719fd8f1293dd8a69c2cd751d736d73f0427d7076ef5d6e2b88bd6a5ff4fd5968aa2d466f399d41890d1d4144138d3f50a7ad3833099d363175fd2b65212d2a899a4d28d0038d21f9782d1f4f67fd1df5312d19e99b9d0b92cb0d037e5f0d029cc57cfeb0639cf4e52a2cecf4188ce90fb77ce52237ecdfbffc3cdf5d88fcdebb28ecd2585cccd0f316cccab28bdcc3b0c80cc32d0cfcb9f0c58cb5012d4ca969724ca02d2adc9f3d846c9d0be27c946bdd2c915207ac8e2cba9c8d506f2c8815c03c85ea015c85246a6c82647c3c81312a9
  | 7, 10 => 0xf3a1f4fef37ca935f36f07c6f33afafaf27e1026f21939acf1fe0360f1ae6274f136cbbdf1167821f0faafcef0bf50fff02463a0efae69a2ef8ad05eef47935cee018772edb632ceece2987aec99ef6dec1d97a3ec1a7a9bebeb9c74eba52384eb9e1840ea78812eea0748fce9f807e5e9f1eafae9e7ba50e9840b59e91cc454e8edd046e8adb9a5e89fb0f7e8846ae6e834cda7e7f3217ae7d892ffe7347780e6eba6c8e6e4ee01e6ac2b82e694d16fe67359f5e645392be5fe02dee5f6f79ae4b92357e4966ad9e3dceab3e3518b52e346afa0e3259c4ce29557f5e27552aee0d36f7fe080e652dfebeb4cdf7be3cbdf36b9c4df124f9cde9849e3de8a8201
  | 7, 11 => 0xffb4d8ddfe69f639fe2153f7fce5980efbc25430fba57992fb98a968fb6fe4b0fb5d9384fb5d1774fb2abd33fab0dfb1fa0187f4f9dc1cdaf96ab830f93a5051f8da7667f8c2d593f8806e93f6d72280f69e83e2f66671a5f5839c8df54f8727f4211c37f3dbc5eff3c3978af3a8a818
  | 8, 0 => 0x4acbdc1e48a30f48479295b946cd9c504433319843cfd02243a3d13f41a234a6417604ab409f8ab43f1911403eca17bc3e28af7c3d7cd7953cc117773c5cd0913bfb60eb3bcc4b8e3a4a87f93849566836252ae834bd92e334a3b43e31c32ec32f5de1ce2f21b87a2db401b12cc710002c1c5b082b7a0cc62b384c952900b4f72418c6f523bebf2123937e852359e13c22f2b3901e794b881c3bd1d81b9b06e319959b0d17c02815179ba56815303b8814c25be713ec0a3313b478a212d88d1711ea7c100f1b3b410db3a33c0cda57470cd4669f0c11c00d0af1fed609d69a7109c8d28f07852a5a075d3abb0733838c042f79cb025a06d301737d8800f26ece
  | 8, 1 => 0x9de491ff9cf9c3bc9ca6bdbc9c6b500d9bea8a5f9bca85189b344a0599661cd89790a9e0964369b994dbd1b49492ddb293080b4c9301e1e190dec3a2909436918eebbd0c8d8425078c0b847c8a3f96dd882473f2881c49d687052ecb866463d684fccbd183490ab081d2870381a2fbbd81684513814773118077f7197f2d59fd7da1ea0a7c3a52057a98c06576e1ad9c7673e45e7584e27373e927a171e3fb2170cd10a36f1f7e7a6d7b8cdc6cb455396c3cda7b6bf5ec26686021f667a3692b679b211f6722ad0062125aeb617b8c5a604bbc7e6013f4555c5597f65bfe6fce59bf3e1358652e3d57c4634853fb90b351bbbb754def43ed4cfebf194b8b4c2a
  | 8, 2 => 0xe9877a69e95ac8b5e8dba282e3e0a6aee3412cc1e183f5d5dff1e6d7dee0cbf0dc06615adbdd221adb7c6105db4ac3addab6ff36d916e5cfd80e38fad5e8a824d58f793dd35f5289d2b37aa2d271ba71d0bc3a17cf7791e2cb78c448cb151971cad7f953c9d81675c9ad816cc88a5cb4c679863fc3d12e09c3753fb4c3101f35c2d474bfc2157f87bfeb7902bfb0bb14bdb79b24bd4946fdbb67486eba7a062eba11faf3b4d33273b0b06ff8af8e44b8ad7136f2ad70b361abb131efaba98afbaa6baa8ba8aceb64a89cc5c6a811fe05a5ef21d7a5c5513da51431d7a451de4ea3ac4ce7a1f4e361a0bdc985a05927dda022680c9f6d11319e60f45a9deb9d43
  | 8, 3 => 0xfee73185fdf4a2a0fbd97b37f9d0f0ddf84d81faf6b22f67f147f2cff0715766eecba126ec01c0eb
  | 9, 0 => 0xf61649e1ee12c54dc708d5a6bc1d1430ba47a138b749d50ab1a2b464b03b1c5f8302b3d65d017f51575aab964e31041e46d957713ef2c9303e51fe3b358f846f242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xb76f493b770493
  | 4, 0 => 0xb79c6c2f49c6c42054b79c421f4b78c6d494af7050494b79c6c464b79c806c46f50490f46e49270f4b76e490f4b76c490e4b78c817146c4c270f47050490f4b76c4c0f4b76c490d4
  | 4, 1 => 0xa67d500f4beb78c7d4b7a6714946e50290f4afa67d274af6f50494b7afa67d4
  | 5, 0 => 0xb78c491f0f5af6c50490d5af8c6c49215b7af9f816c5a99c7b42055b78c7b65435af8c89816c5af8c816c0558c491f0f095ad6c50290f5c1af50291f59c6c49270f5c1bfb76c495af9f6c49055af9c6c50455b79c6c490f5
  | 5, 1 => 0xb78c6c63425b78c816c0f5af8c7d6c275c3beb76c495c16c50290f5b78c7b652e5b79f6c494259c50491f0f5b7af8c7d6c58c816c0f0958c6c4942055b78c49421f5b79f6c490f58c49271f0f58c6c490f055af9f6c50195
  | 5, 2 => 0xaf6c50490e5af8c6c602959f50491f0f5b78c6c49025b78c716c495afa66c29275b7a99c7b2f5b7afa66c295b7a99c421b5a67250290f5b78c816c4258c6c50190f58c816c270f500b79c6c4248c6d50490f5af8c8171505
  | 5, 3 => 0xc1beb76c495b7a649370f58c7d6c500f5c3b76c490f5c3b7af816c5c1af6c604959f816c500f5b78c7c66495b7af9c6c455beb78c6c295af6c2927165af9f7d6c505c3af6c49055b7af6c29165c3b7af491f5b78c6c492f5
  | 5, 4 => 0x8c6c290f095af9c6c50465b78c6c49085afa66049355a66c50290f5b7af9f6c295af8c29271f5b78c7f6c495af8c6c29055b7907b652f5b78d7b65425b7a64942375af9c806c505a64937270f5b7af8c291f5c3b76c49425
  | 5, 5 => 0xaf9c6c42275b78c6c42295b7ad6c494258c6c29270f5ad6c49270f5b7af9c6c425c1af49271f56c50290f0c5b78c6c290f5c1af6c49055b7ad6c490f56c5029160f5b7a67b63425c1b7af491f5c4beb76c495b7a97b490d5
  | 5, 6 => 0xb7a672490f58c50291f0f5b7b38c6c295afa67549055c1b76c49425c16c49270f5b79c6764425c1b76c490f56c50490f0d5c1af6c50195b79c6c65425af8c896c495c1af816c275c16c490f095c1b7af816c5af9f50291f5
  | 5, 7 => 0x6c50490f0e59c6c50420f5c150491f0f5b7907c65495afa63729275b7afa6372958c8171500f5c3b7af6c295af9a6c60495b7a67249425a67249270f59f6c50290f5af9c50421f5af8c6d50495b7a97b490e5b7b68c6c425
  | 5, 8 => 0xafad6c29275b7a67b290f58d7b6542055c1b7a87b495b78c6c5f495afa56c60495b7afad6c295af8c60491f5bbb78c6c425b7b38c6c495af8c857d505c1816c500f5af9c6c502f5beb79c6c495af9c6c60425c1af7d6c505
  | 5, 9 => 0xb7a66c49425b79c7b6c425a66c49270f5beaf8c7d505b7af9c491f5b78c817f6c5beb79f6c495af8c816c605be8c6c49055b7a66c490f5b7a67b42295b78c806c495a67b29270f5b7907b65425b79c6c50425af9f6c60495
  | 5, 10 => 0x9c6c490f095afa67229275b79a6c494256c4927160f5af8c6c27195b76c490f0c5b7afa672295b76c49160f5b7af8c6c195c1af6c29275a65037290f58c6c60490f5b78c6c49465af9c49271f5af9c6c49055c1b7af6c295
  | 5, 11 => 0xb7af9f491f5af8c491f0556c49270f0c5b76c4942165b7b6a67b425
  | 6, 0 => 0xc1a97b490f096b765491b160f68c6c50490f086b78c7b6442296afa98c29271b6b7af8c6c490f6b78c7b65420868c7b6429270f6afa99c7b42276af8c846c5049665491b160f09600af8c6c292758c6560491b0f67b655049150f6b7afa98c291b6b7a98c7b42296
  | 6, 1 => 0xaf8c7b655d296c1b7a97b490f6a97b50490f0d66549271b160f6afaea9867b496b7a99c7b65426af7b656029166b7af8c6c49426af8c766550296c17b6c50490f6b78c7b6649086be8c6c50490f6af8c6c49270f6b78c7b65290f6af8c654938056af9a6c5049426
  | 6, 2 => 0xb7af8c7365496c1b7a97b49426b78c7b6542036af8c7b6549106af73655049166c1a97b49270f68c645037290f6b6af8c50491f600c1b7af6c4958c6c5049290f6af8c6c6050496af8c6c4942276af9c6c50490f6b77b65492f166b79c8c7b64426b76549421b166
  | 6, 3 => 0xafa78c7b50496c1afa949271b6b78c7b6342206af8c73654927600af8c50291f5b78c7b65490e6c1af6c6350496b7af8c7264296b7b6a98c7b426af72645029166b6af9f6c50496af8c7b652917600c1af6c49275b7b3a98c7b2969d8c867b65496c1b7afa9491b6
  | 6, 4 => 0xc3b7afa97b296af907b6549096afa99a7b6049600af9f6c50295af8c7b6c60496c1af816c50496b7b68c7b64426af8c726429276af8c7b65504368c7b6549210f6beb78c6c50496af8c654939096af8c6c57504968c7b656342056a99f7b50290f6bbb7af8c6c496
  | 6, 5 => 0x8c65491b0f056af8c5049421f6b78c49201b0f6af9f6c50490f65049201b160f6b7af907b65496af8c6549211b6afa98c7b5d4968c736550290f6afa99f50291b6b7af9c6c50496af8b736550296afa18c7b65296b7b38c7b65456af8c50491f0f6af8d7b6549056
  | 6, 6 => 0xaf7b652916056a99c7b50420f6af8c6c5450496008c6c50290f5af8c816c500f6b7af7b2920166b7af9c7b6c4968c7b65492f0568c6549421b05600c1af50491f5b78c4942201b6af9f6c5049426afa98c7b491768c4927201b0f6af907b6549276b68c6c50490f6
  | 6, 7 => 0xafa99c50421b6af8c6c5049056b78c7b65632f6af8c816c50426b78c6563421b6988c7b654905600af9c6c50425afaba9867b496af7b292720166af9c7b6c49276a98c50291b0f6afa99c7b60426907b6550290f6b7af8c50491f6af8c6c6350426a97b50490f0e6
  | 6, 8 => 0xb7a98c7b5f4967b6529160f096b7af6449371668c7b6560290f6afa9a57b604968c6c5049420f6af8c716c50496b7afada97b29600c1af816c505bbb7a98c7b426b78c7b65490a6b7b3a98c7b496afa98c867b296af8c856c50296afa99c7b502f6b77b654916086
  | 6, 9 => 0xaf7b655029156af8c6c50492f6b77b6529160f6afa18c7b6549600c16c50490f5af64493727166af8c7b6c49056b7a99c7b50426b7af8c816c5068c7b5049400f6afa99f7b60496afada97b29276907c6550490f6af8c6c5049026867b6549160f6af8c6c6049426
  | 6, 10 => 0xbeaf8c6c50296c1afa9867b496c1af856c50496b7af65291b1668c726450290f6b77b654229166b78c6c50490f67b652927160f6b78c65492f1b6c1a950491b0f68c736550490f6b7af8c7665296af8c6560291b6b7af9f7b6c496af8b736550496a98c5049390f6
  | 6, 11 => 0xb7958c7b65426a98c7b60490f6b78c7b6549136b28c7b65490568c7b6549444268c7b6c490f096afa99c7b49056c1b7afa97b296b7b38c7b65426af8c7b65502c6af8c7c6650496b78c6c5049426af6529271b166b7988c65491b6af8c6c50493b6c1af7b6c50296
  | 6, 12 => 0xb7a99a7b49426b78c7b6549446af906550491b6b78c7b6c494268c7b6549422d6af8c7b65492468c7b6c49270f67b655049140f6afa98c60491b68c7b654908056af8c6c5049186b78c7b6c490f600af8c6c60495af907b65504d6afa38c7b65496c1afa97b29276
  | 6, 13 => 0x907b6650490f68c7b65290f0567b644927160f600beb78c6c495b78c7b29200f6b7b67b6542166b7907b65490867b502920160f69c7b6c50490f6c1beaf6c50496b7b37b6529166af8c7b6529216af8c7b6559496a99c7b490f096907b6550420f6b77b6449160f6
  | 6, 14 => 0xa99c7b49270f6b7af8c29201b6c1bfb7a97b496b78c7b65492d6b78c7b422920600b7af9c6c495af5029201b166c1af6c5049296afa99f7b490568c7b2927200f6afa99c7b50456af8c7f6c50496af907b65502f6b7af8c6c63496b77b644942166b7a99c7b490f6
  | 6, 15 => 0x64504937160f6afa99c49271b6ada97b50290f68c7b654205036af8c816c49276c3b7af6c50496af8c2927201b6a48c7b65490f6af7b655d49166af8c6c504908600af9c6c49275b7afa99c491b6af8c65291b056b7af8c76654968c7b654229056b7af8c816c496
  | 6, 16 => 0xb78c6449423769f7b6c50490f6b7af7264491668c644937270f6c4beaf6c50496af7b654917166afa97b50490d6afa98c7b49216afa48c65491b6af8c6c50494569c8c7b6542056af8c7d6c50296b78c6449370f6b7af8c6c49056b78c65491b086b79c8c7b42206
  | 6, 17 => 0xa98c7b4942056b78c65291b0f600b7af9f6c49500af8c49271f56550291b160f600af8c6c49055af72644927166c3b7af7b6c496b7a99f7b490f6afa98c7350296b7b38c7365296b78c7b652f086af8c6c50290f600b7af8c491f5a98c7b490f0568c65291b0f096
  | 6, 18 => 0xaf9c50491f58c6529271b0f6c1a97b50290f6af867b6529166b68c7b6542056c0af8c6c50496937b6550490d6b7afa99f491b6b7a99f7b49426af8c646049356af8c6350491f6af8c6c5042296b7b68c7b42206afa98c491b056b38c7b6529056c1b6af6c50496
  | 6, 19 => 0x8c6c490f0958c6549390f096af9f816c50496b77b655f49166c1afa950291b600b7a99c7b4258c6550491d0f600b7af8c816c5b78c7b6557426988c867b6549600c1af6c50295b7a98c7b63426bbb77b6542166b78c7b652f296b78c6542291b6b7b37b6549166
  | 6, 20 => 0xb7b38b7b65296b78c7b65492268c7b6549250f600b78c6c490f5b78c6549390f68c7b654b490f665504939160f6b79c8c7b652f600af8c6c50195a98c491b0f096b79c8c65421b6c1af6c50490f600af8c816c275907b65490f096b7af8c6c50296b78c7b6463426
  | 6, 21 => 0xa98c49271b0f6b7af8c856c496afa97b50490e6b6af8c6c50426907b6549270f68c6c6350490f6af8c7d6c5049600b78c6c49425afa98c7b602968f7b6550490f6b3af8c6c50296008c6c49270f58c654939270f6c1af6c5049426b7a98c491b0f6b7907b65490f6
  | 6, 22 => 0xc3afa97b49056af8c7b654a036a99c50491b0f67b656049160f6b7b68c7b652f6b7b68c65421b68c816c50490f68c5029201b0f6009c6c50490f5b7a98c7b492f6b7b38c65291b6b7af8d7b65496b7af8c7b6c296af907b655029600af9f50491f5b7a98c49421b6
  | 6, 23 => 0xbb8c7b6542056937b6550490e6af6560491b166b38c7b6549056b7b08c7b65496afa99c867b4968c6c504d490f6b7afa99c7b456af9c856c50496b7af7b64291668c7b655d490f6c1b7af6c504968c6c5450490f6afa98c7350496af8c7b6c29276b7b38c7365496
  | 6, 24 => 0xbeb7af8c6c4968c716c50490f6008c50491f0f5afaa856c50496b78c7264490f6c1afa97b604968c7b655f4905672645049160f6b78c7b65450868c7b6549260f600af9f816c5058c7b6549170f6af8c756449056b18c7b6549056af907c6550496af7b642927166
  | 6, 25 => 0xb7af8c643729600c3b7af6c495b7af8c6c49296a99f50491b0f6af64503729166af8c7b6549446c1af7b6c49276c3b7a97b490f6beaf8c6c49276b78c726449426009f6c50490f5b7af8c6c494568c726449270f68c655049320f6b78c7b6529086c1b7af7b6c496
  | 6, 26 => 0xaf8c7b65492d6afa98c7b29056b78c7c6549086008c816c500f5af9f7b6c50296af8c643729276afa99f867b496b3af8c6c50496af8c6c49292768c7b654944056c3b7afa9491b6c3b7a97b49426beaf9c6c504968c867b65290f6b7b38b7b6549600af8c7d6c505
  | 6, 27 => 0xaf907b6550426907b65504d0f6af73655029166b78c655f491b67b6549160f056b7a98c7b49086917b6550490f6b77b4920160f6bbb78c7b652f6bbb78c65421b6af8c6c5f504968c7c6650490f6af7b654921166b7b38c65491b6b7afa99f7b296c0b7af8c6c496
  | 6, 28 => 0x906550491b0f6b7b6af8c6c496a98c867b490f6af907b6650496b78c7b65490d6afa78c7b502968c856c50490f6af8c736529276a98c7b290f096af65491b160567b65494216056b7af49201b166b77b494220166af8c806c504967b492720160f6b7af8c7365296
  | 6, 29 => 0xaf8c6c5049466b8b78c7b65426b77b656342166b6af8c6c49276af9c7b6c50426b7a98c7b290f6af8c5049291f6c1afa97b49056b7ada97b490f6af8c796550296af8c817f6c506beaf9f6c50496af8c6c5750296af4927201b1668c7b6c50290f6af8c6550291d6
  | 6, 30 => 0xb7ada97b49426b78c7b64290f6af9f6c5049296af8c6c490f096a98c7b29270f6ada97b49270f67b645029160f6b7afa99c7b42600b7af8c6c2958c7b65492f2d6
  | 7, 0 => 0xc38c7b6550490f7b6af8c7b6550457bbb78c7b6550427008c7b65290f096af8c7b6550490d78c7b655750290f78c7b6550490f077af8c7b654942057afa98c7b7249277b7b38c7b6550497b7b68c7b65490f7b8af8c7b6550497afa98c7b5049457af8c867b6550297af938c7b6549097b67b655049160f7
  | 7, 1 => 0xaf7b6563504216700af9f7b6c50496907b6550490f087b7b6af8c65491b7af8c7b654d49097af8c7b6550492b7af7b65545049167007b655029160f6afa98c7b50290f7afa99c7b7250497af8c867b6549177b6af6550491b167b68c7b6549270f7b7af938c7b65497008c867b65490f68c7b686550490f7
  | 7, 2 => 0xb6af8c6549271b7c1b6afa97b5049700b7afa99f7b496a08c7b6550490f7af8c7b6550493d7af938c7b6549277af978c7b6550297c3af8c6550491b78c7b6554504908700afa98c7b49056b7af8c7b6563427af8c655750291b7b79f8c7b65490f7b7af8c7b655449700b78c7b65290f6af8c7b656049377
  | 7, 3 => 0x8c7b65504d0f087af8c837b65504978c7b6549420f0978c7b65490f0b097b7af9f8c65491b700b7af8c65291b6b79f8c7b654942700b78c7b6542296af8c7b655049127b7afa98c7b75497b7af7b654937167afa98c7b50491e700af6550291b166afa98c7b5042297008c7b6529270f6af7b65504916057
  | 7, 4 => 0xb7af8c65491b0f7b78c7b6549420f7afa98c867b50497b78c7b65490f0b7af6550491b160f7b7af998c7b654977b65504942160f77b655049160f0b7938c7b6550290f700af8c6529271b600c1afa97b50296af7b65493727167af8c7b655042087bbaf8c7b6549057c18c7b6550290f7af8c65491b0f097
  | 7, 5 => 0x8c7b655049390f7b7afa98c7b50297b7af8c7b7765497b8b7af8c7b65297938c7b654f490f7af8c7b655049037b79f9d8c7b65497af8c8a867b65497c1af8c6550291b700a98c7b490f0968c6550491b0f08700b79c8c7b65426b9af8c7b6550497af7b65604942167af8c7b6650490878c7b655450290f7
  | 7, 6 => 0x8c7b786550490f7af7b655b5049167af7b6550492f167af655049421b167928c7b6550490f7b7af8c7b65493578c7b656050490f7af8c6549271b0f7c1afa97b50490f7af8c7b655d494278c7b654942270f78c7b726550290f78c7b6549270f0b7b7af8c7b65493f7af7b65504935167008c7b6c50490f6
  | 7, 7 => 0xaf8c654942271b7c1afa97b5049427b77b655049160f70000b7af8c6c495af8c7b654935277b48c7b6550490f7af867b7265491678c7b6b6550490f7afa99f7b725049700b7a98c7b490f6b7af8c7b655b497b7af8c7b65492f7ab8c7b6550490f7b7af8c6549421b7af7b75655049167af8c7b6550290b7
  | 7, 8 => 0xb48c7b655049427c1af957b65502970000af8c6c49275af8c7b65605a497bbb78c7b65490f7b6afa98c7b50427a98c7b6350490f700b7afa98c491b600b7b38c7b65296b7af988c7b6549700b7a98c7b494268c655049291b0f7b3afa98c7b5029700a98c7b49270f6af8c656050491b7af8c7b65492f277
  | 7, 9 => 0xafa98c49271b6af8c867b6549297af988c7b6549277b7af8c7b654529700af8c6c63504968c655049370f0b7c1937b6550490f700a99c7b50490f6b7af6550491b167bbaf8c7b6550457b77b65504942167af8c7b6550493e78c7b655750490f7af9d8c7b655029700b7b68c7b65426af8c7b6550490e7
  | 7, 10 => 0xaf8c7b654937057c1b7afa97b50497af8c655750491b700af8c816c50496c3af8c7b6549057a98c7b5450490f79c8c6550491b0f7af8c7b655250497bbb7af8c65491b7afa98c6350491b78c7b65502f290f70000af9c6c50495b7af8c7b7465497af948c7b6550297b7af8c7b6549367af7b74655049167
  | 7, 11 => 0xaf8c7b654a49057af8c7b655049067af8c7b655029117b7af8c7b6549047af8c7b655e50297af8c7b6550493c7af9c8c867b6549700af8c7b655d496afa98c7b50490b7b7af9c8c7b65457a98c7b504d490f7af8c6550491b017af8c7b746549277a98c7b7250490f700afa99c50491b600af7b656049166
  | 7, 12 => 0xa99f7b50490f6b8b7af8c7b65497af8c7b655150497b7afa98c7b49457af8c7b655650297b7af7b6563491678c7b6549370f0970000af8c50491f5af8c7b6550492a7af8c7b6550492178c7b656350420f7b7af8c7b6a65497b68c6550491b0f700af8c7b6549176afa98c7b5037297c1af8c7b6560497
  | 7, 13 => 0xaf8c655450491b7008c6550291b0f6b7afa98c7b492970000af9f6c504958c7b65545049427af8c7b7265604977b65504937160f7b6af8c867b65497af8c86827b65497af8c7b654909087c3b78c7b65490f7b7b6af8c7b65457af8c7b6a6549277af938c6550491b7af8c7b656360427af8c7b6c5049297
  | 7, 14 => 0xc3b7af8c65491b7afa98c7b4929277af8c867b65493c7c3b78c7b6549427b7af8c7b654908700afa99f50491b6b7af8e8c7b65497af7b65504916087b7af8c7b6549477b7af8c7b65492b7af8c7b6563502f7af8c656350421b700c3b7afa97b4969f8c6550491b0f7afa98c7b5049337b78c7b6549370f7
  | 7, 15 => 0x8c7b655049340f7b7af7b654916057af8c7b6550490a7af8c7b654947277b78c7b65494237700b7b38c7b65496af9f8c867b65497af8c6550491b057afa98c7b5e5049700af8c867b65296af8c7b655049487b7af7b7265491678c7b65504942057b3afa98c7b504978c7b654937270f7c3af8c7b6550297
  | 7, 16 => 0x9d8c7b72655049700b78c7b655f496af8c7b65492f2878c7b655049350f7b7af9a8c7b65497c1afa97b5049377afa98c7b5f50497af8c7b65290f0978c7b6550493f0f7b7af9f8c7b65297af7b726549271670000af8c816c505af7b655049451678c7b656049420f7af8c7b65492708700bbb78c7b65426
  | 7, 17 => 0x8c7b6550493a0f7b7af8c7b65290f78c867b7265490f7af8c7b6560492f7af9a8c7b6549277af8c656049421b7af8c7b655350497af7b655029160f7af8c7b6560493578c7b756550490f78c7b655b50490f7af8c7b7365502978c7b6550492f0f7af948c7b65504978c655049421b0f7af8c867b65490f7
  | 7, 18 => 0xb7af7b756549167af7b6550491e167af7b65504229167af8c7b6529270f700a98c50491b0f6af8c6550492f1b7988c7b6550490f700907b6550490f6b6af8c7b6c50497b7af8c7b6549037af8c867b65494278c7b6550290f08700af7b654916056af8c6550493f1b700008c6c50490f5008c655049390f6
  | 7, 19 => 0xaf8c7b654229277b78c7b6560494278c7b746550490f700af8c7b6c50296af988c6550491b700afa98c867b496af8c7b656349057b78c6550491b0f700af8c856c50496af8c7b655049237afa98c7b5750297b5af8c7b6550497b7af8c7b65491e7b7b6afa98c7b497b7af8c7b6542297bdaf8c7b6550497
  | 7, 20 => 0x8c7b6560490f6b7af9c8c7b65427b78c655049421b7af8c7b6b6550297af8c7b6556504978c726550490f0b700b7afa98c7b296af8c7b655049137af867b655049167afab8c7b6550297af8c7b786550297af8c7b6549271e7af8c7b656050297b3af8c7b6550427b6afa98c7b49277c1af8c7b6549057
  | 7, 21 => 0xc2af8c7b6550297af8c7b726549057af9c8c7b654227700afa98c7b29276af8c7b6c50490f7b7af7b655029167af8c7b655449057bbb7af8c7b65457afa4988c7b65497b4af8c7b6550297afa99f7b5049297af958c7b65504278c7c6550490f087007b6549160f096b78c7b6550492f7afa98c7b490f097
  | 7, 22 => 0x7b654927160f6afa98c7b49270f7af8c7b655029017c18c7b65490f097af8c7b654942217afa99a7b5049427b7af978c7b65497af8c7b6c5049427af8c7b656350477a98c7b50490f087b7988c7b655049700af8c6560491b6af8c7e7b6550297b7af8c7b7a6549700b77b6549160f6b7afa98c7b490f7
  | 7, 23 => 0xb7b6af8c7b65427b78c7b6563490f700beaf8c6c50496afae8c867b65497af978c7b6549277b6af7b655042167af907b655049087938c7b65490f0977b65635049160f700b7af65491b166b7b3af8c7b6529700b77b654942166b7afa98c7b494278c7b6a6550490f7afaba97b7250497b3af7b655029167
  | 7, 24 => 0xb6af8c7b6542277b7938c7b65490f700c1b7afa97b496a98c7b5049290f700af6549271b166afa98c7b6050497b3af8c7b6529277afa98c7b4942277afa98c7b7250297b7af958c7b65297afa99c7b50490f7c1b78c7b65490f78c7b6550490f0d7af8c7b655049417af8c7b6550491a700c1af7b6c50496
  | 7, 25 => 0xb7af8c7b6549007c1b78c7b6549427af8c7b65504d08700af8c6c5049296b4afa98c7b50497b78c7b6554490f7af8c7b65490b097af958c7b6529277b7af8c6563491b7b7af8c7b6c50497c18c7b6549270f78c7b655049470f78c7b654d490f0977b65545049160f7af656350491b1678c7b7265490f097
  | 7, 26 => 0xaf8c7b655049307b78c7b654d490f7af7b655049160b7af938c7b6550297c1afa97b6350497afa98c5049291b77b65504d49160f7b78c7b7265490f78c7b6550493d0f7b6afa99f7b504977b72655049160f7938c7b6549270f700c1afa97b49276b7afac8c7b65497af8c7b756549057c1b7af8c65491b7
  | 7, 27 => 0xb78c7b7265494278c7b654d49270f78c7b6550420f0879a8c7b6550490f78c7b726549270f7af8c6550491b0879c937b6550490f78c7b655049450f79f8c7b6550290f7afa98c7b5750497af8c7b655450297b78c7b65490f057bbb7afa98c7b497c1af8c6549271b7af8c655049471b7b7af8c7b65490b7
  | 7, 28 => 0xaf8c655049451b7af9f8c6550291b7b7af8c7b6537297b7afa99c7b50497af8c7b655029057b7af8c65491b057af7b65503729167b7af8c7b6549487b78c7b654942057c3b7af8c7b6529700af8c7b6549216af9a8c7b6560497af8c7b6549270b7af8c7b65604945700afa99f7b50296af8c7b655850497
  | 7, 29 => 0x8c7b6550290f0b7b78c7b655049087af8c7b656250497af8c7b65372927700af8c736550296afa99f7b50490f7af8c7b726549177008c7b65490f056b3af8c736550297af8c7b65502f087b7af7b654945167b7af9d8c7b65497af9a8c6550491b7c1afa97b72504978c7b6650490f087af968c7b6550497
  | 7, 30 => 0xaf8c7b65503f29700b6af8c6c50496afa99f7b504942700af8c65491b056af8c7b656042297008c7b654942056b7af8c7b6549337af8c7b654905047afa48c7b6550497af8c7e7b6550497af7b65504933167b78c7b7565490f7b7af7b654929167af8c6550291b0f7b6a98c7b50490f78c7b655042290f7
  | 7, 31 => 0xaf9e8c7b6550497af9f957b6550297b7af8c7b655e497af8c7b65502f297b78c7b756549427b6afa98c50491b7af8c7b654933277b7b3af8c7b65497af8c655042291b7b78c7b6549422f7af7b655e5049167baaf8c7b6550497b3af7b655049167af8c7b655035297af7b65492927167b78c7b654942357
  | 7, 32 => 0xb3af8c7b654927700afa99c7b50426b7af958c7b654970000af8c6c50295af8c7b655750427af8c867b72652979f937b6550490f700b78c7b65634268c7b6550490f0e79c8c7b6550420f7bbb7af8c7b65427afa98c7b63504278c867b6550490f7afa98c7b5450497af8c7b75655029700a98c7b50290f6
  | 7, 33 => 0x978c7b6550490f7008c65491b0f096af9c8c7b65502f7af958c7b6549277af9c8c6550421b78c7b655250490f7b7afa98c7b4937700afa98c50291b6afa98c7b5049057b7af8c7b655f497afa28c7b6550297b78c7b6550290f7afab8c867b65497af7b655f5049167b7af8c7b6549117af9c8c7b6560427
  | 7, 34 => 0xafa98c50491b0f7b38c7b6550290f78c7b65504e490f7a98c7b5049420f7af907b6550490f7a98c7b50490f0b7af8e8c7b6549057b3af8b7b6550297afa98c7b4937277b7af8c6550291b7af8c7b696550297af8c7b655049227b78c7b655042297b7af8c7b65491c700af8c6c50490f6af8c655049390f7
  | 7, 35 => 0xaf8c887b6550497b7af8c7b6557297afa98c7b5049357b6af8c7b6560427af9f8c7b656049700af8c7b6560296958c7b6550290f7af7b65575029167b7af9b8c7b6549700af8c6c5049426b7b6af7b6549167afa98c7b6049427b68c7b6550420f7afa58c7b656049700b78c65491b0f6006550491b160f6
  | 7, 36 => 0xb6af8c7b65502f7b6af8c6550421b78c656350491b0f700b78c7b65492f600b78c6549421b6b6af7b654927167afa98c7b7550497afa98c7b5b50497afa98c7b50492f7b3af8c6550291b7af8c7b654945057afa98c5049421b7b79c8c7b6550427008c6549271b0f600c1a97b50490f600af867b6549166
  | 7, 37 => 0xb7af8c7b6563457938c6550491b0f7af8c7b65604921700c1afa950491b600af8c736550496b7a98c7b50490f7af7b6549160f097af8c7b6560490f7af8c7b654929057af958c6550291b7b3af8c736550497908c7b6550490f7c18c6550491b0f700b7af7b6529166afa98c867b724970000c1af6c50495
  | 7, 38 => 0xb7b38c7b6550297b8af8c7b6550297b7a98c7b5049427b7af7b6549160f7b0af8c7b65504978c655450491b0f7af8c7b655049347c1af8c867b65497af8c7b65490503700b7af8c6c5049600af7b652927166af8c7b655c5049700b7988c7b65496af8c867b6563497af998c7b65504978c7b65490f09087
  | 7, 39 => 0x8c7b6549270f0879d8c7b6550490f7b7af7b6549421678c7b6550490f0a78c7b655037290f7af7b654927160f7af8c7b655550297afa98c7b7450497b7b68c7b65504278c65504d491b0f7afa9977b5049377af9c8c7b6549057c1b7af8c7b65297b78c7b65490f087b7afa98c50491b77b655049160f087
  | 7, 40 => 0xb7af8c7b65604977b65504929160f7b7af8c7b7265297af7b6560504916700b7af8c7b6c49600af907b6550496af7b65494227167af7b72655029167af8c7b655029087b78c7b6549450f7afa99f7b5049377af8c7b6550493a78c7b6549290f09700afa98c7b60496c1af8c7b6529277af8c7b655047297
  | 7, 41 => 0xaf8c7b6c49276af8c7b655045297b4af7b655049167b7af8c6549451b7b7af8c7b6b65497988c7b726550497b78c7b654945427af8c7b655d50497bcaf8c7b65504978c7b655350490f7b7af8c7b65290578c7b655049330f7b7afab8c7b65497af9d8c6550491b7b78c7b6549290f7b7af8c7b7865497
  | 7, 42 => 0xb7af8c6549291b7af8c7b6550493178c7b655e50490f7af655049291b167b38c7b6550490f7afab8c7b6549277af8c7b6c63504978c7b654929270f7af8c7b786549277b6af8c7b6549057b7b4af8c7b654979c8c7b65490f097af9a8c7b6550297b3af8b7b6550497af8c7b726529277b79a8c7b6549427
  | 7, 43 => 0x8c7b655f50490f7c1afa97b5049297af9c8c7b655045700af8c7b6529056b7af8c7b6557497af8c7b6561504978c7b655049110f7af8c7c655049087958c7b6550490f7af7b65575049167af8c7b655049177b79c8c7b65490f7b7afa98c7b63497b4af8c7b654927700af9c7b6c50496bbb7af7b6549167
  | 7, 44 => 0xaf8c6550491b117afa98c7b504908700afa99c7b49276af958c6550491b7b7af8c7b7565297b7af9c8c65491b7af8c7b6550291e7af8c7b65605f497bab7af8c7b654979c8c7b6549270f7b7af8c7b6549017a98c7b5049370f7b3af8c6550491b7af9f8c7b654905700b7afa99c7b496af8c654929271b7
  | 7, 45 => 0xb7afa98c7b49057af9c8c6549271b700afa48c7b65496b7afa98c7b72497af8c7b65490f057af8c655f50491b7af8c877b6550497c3b7afa97b5049700b78c7b6549086b68c7b65490f097af8c7b654927017b6af8c7b6550477
  | 8, 0 => 0xb7af8c7b654905700b7af8c7b726549700af7b72655049167b7af8c7b655049298c1af8c7b65635049800af8c7b655049087b6af9f8c7b655049800c1af8c7b654927700af8c7b655049477008c7b655049370f7b7af8c7b65504945800afa98c7b504929700c1b7af8c7b6549700b7af8c7b6563497af9c8c7b6550490f800af7b65635049167
  | 8, 1 => 0xb7af8c7b756549700af8c7b6550491e7af9f8c7b65504942800b6afa98c7b5049700af8c7b6550422970000af8c7b6549056af9f8c7b6550490f800af8c7b6550290f7c1af8c7b726550498af8c7b72656350498b7af9c8c7b655049800af9a8c7b655049700af8c7b72654927700af8c7b65504945700af9f8c7b6550297b6af8c7b6550490f8
  | 8, 2 => 0xafa98c7b504942700008c7b6549270f6b7af8c7b6550490f800af978c7b65504970000b78c7b65490f600007b655049160f600afa98c7b50490f700b7af8c7b655029700008c7b65490f096af9f9d8c7b655049800af9c8c7b655042700af8c867b65504970000afa98c7b50296af8c7b655049420f8af8c7b6550490f0b8b7b6af8c7b6550498
  | 8, 3 => 0xb7afa98c7b5049700c1af8c6550491b7008c7b655450490f700af8c656350491b700938c7b6550490f70000af8c6549271b60000c1afa97b50496b7af8c7b65504942800af958c7b655029700c18c7b6550490f700b6af8c7b6550427008c7b656350490f70000b7af8c65491b60000b78c7b65494260000af6550491b16600b3af8c7b6550297
  | 8, 4 => 0xb3af8c7b655049700af8c7b65492927700af8c7b65504933700b7af8c7b6549297af8c7b655049370f800af7b65504929167c1af8c7b65504947800b7af8c7b654945700af9d8c7b6550497af9f8c7b65504937800af8c7b655037297bbb7af8c7b6550498af978c7b65504937800af8c7b6550490b7008c7b65504d490f7008c7b726550490f7
  | 8, 5 => 0xb7b6af8c7b6549700b6af7b65504916700008c6550491b0f6af8c7b72655049298b7af8c7b655049378af9f8c7b6b6550498c3b7af8c7b655049800af9c8c7b654927700afa98c7b504937700af8c7b655f5049700af8c7b65504911700af958c7b655049700b7af9c8c7b65497c1af8c7b65504929800af8c7b655e50497af8c7b65504942378
  | 8, 6 => 0xb7af8c7b65490f700af7b655049160f70000af8c7b6529276af8c867b72655049800af8c7b65490f097c1b6af8c7b655049800b7af9f8c7b654970000b7af8c7b652960000af7b65502916600b6af8c7b6549277af8c7b655e5049378af9c8c7b7265504980000af8c867b65496af8c7b6560504942800c3af8c7b655049700af8c7b655750297
  | 8, 7 => 0xaf8c7b786550497af938c7b6550490f800af8c7b656050497af9f8c7b72655049800af8c7b65494227700af8c7b7265502970000af8c7b6c50496c1af8c7b6550490f8af8c7b656350490f800b7af8c7b654942700af7b6550494216700af8c7b6549270f7b6af8c7b726550498af8c827b72655049800c1af8c7b6550297008c7b6550490f087
  | 8, 8 => 0xaf8c7b655750497009c8c7b6550490f700bbb7af8c7b6549700afa98c7b635049700af8c655049291b7af8c7b65504d490f80000afa98c7b49276af8c7b726550490f800b7af7b65504916700b4af8c7b6550497c1af8c7b655049428af8c7b655450490f800af8c7b6b65504970000b7afa98c7b49600afab8c7b6550497008c7b655049290f7
  | 8, 9 => 0x8c7b6550290f600b6af8c6550491b7af8c7b655049422f800af938c7b6550497af8c7b65504942358b7af8c7b655049058b4af8c7b655049378b7af8c7b72655049800b68c7b6550490f700afa98c7b725049700af9c8c6550491b7c1b7af8c7b655049800af8c7b655049017af9f8c7b6550493f80000afa99c7b50496af8c7b72655049428
  | 8, 10 => 0xc1af8c7b65504937800af8c6550491b0f7008c7b655049420f7008c7b6550490f0b700af8c7b654937277b7af8c7b75655049800af9f8c6550491b700b7af8c7b65493770000af8c6550291b600af8c7b65504905700af7b6550493716700c3b7af8c7b654970000afa99f7b5049600af8c7b656350427009f8c7b6550490f700af8c7b655450497
  | 8, 11 => 0xb7af8c6550491b7af8c7b6550490f08800b78c7b6550494270000afa98c50491b600af988c7b655049700b78c7b6550490f7000000af8c6c5049500af8c867b726549700af8c7b7565504970000a98c7b50490f600af8c7b655b5049700af8c7b6550492f700af8c655049421b700af8c7b65504935700af8c7b6550493f700af8c7b656049427
  | 8, 12 => 0xaf8c7b6a65504970000af7b654927166afab8c7b726550498af9a8c7b6550494280000b7af7b6549166af8c7b655049290f80000af8c7b6560496c1af8c7b786550498af9f8c7b65504929800af8c7b746550497
  | 9, 0 => 0xaf8c7b726550497c1af8c7b6550497af8c7b65635049700af8c7b654927600b7af8c7b6549600af7b655049166af8c7b655049377b7af8c7b655049700afa98c7b50496af8c7b655049427af8c7b6550490f7af9f8c7b655049700af8c7b6550296b6af8c7b6550497af9c8c7b6550497af8c7b655049297
  | 9, 1 => 0xaf8c6550491b6008c7b6550490f6
  | 10, 0 => 0xaf8c7b6550496
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xffffffff00000000ffffcccc00000000ffffaaaa00000000ffff000000000000ff00ff0000000000eeeeeeee00000000cccccccc00000000aaaaaaaa00000000aa00aa000000000055ff55ff0000000033333333000000003300330000000000222222220000000000ff0fff000000000000ffff0000000000003333
  | 1 => 0xff0fff00ff0fff00ff00ffffffffff00ff00ffaaffaaff00ff00ff33ff33ff00ff00ff00ff00ff00aa00aaaaaaaaaa0055055500550555003303330033033300330033333333330000ffff0000ffff0000ffff000055550000aaaa0000ffff00005555ffffffff00003333ffffffff00003333000033330000111133333333
  | 2 => 0x55555555ffffffff55555555eeeeeeee55555555cccccccc55555555aaaaaaaa5555555577777777555555555555ffff555555555555555544444444cccccccc3333333333333333333300003333333322222222333333331133113333333333113311331133113311111111ffffffff11111111333333330f0f0f0f0f0f0f0f
  | 3 => 0xaaaa8888aaaa8888aaaa888800000000aaaa0000aaaaaaaaaa88aa8888888888aa88a888aa88a888aa00aa00ffffffffaa00aa00ff00ff00aa00aa00bb00bb00aa00aa00aa00aa00aa00aa0088008800aa00aa000000000088888888aaaaaaaa55ff55ff55ff55ff55ff55ff00ff00ff55ff55ff000000005555777755557777
  | 4 => 0xcccc0000cccccccccc00cc00ff00ff00aaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaaccccccccaaaaaaaabbbbbbbbaaaaaaaaaaaaaaaaaaaaaaaaaaaa8888aaaaaaaaaaaa0000aaaaaaaaaa00a000aaaaaaaa88888888aaaaaaaa33333333aaaaaaaa00002222aaaaaaaa00000000aaaaaa00aaaa0000aaaaa0a0fffff0f0
  | 5 => 0xeeeeeeee00000000eecceecceecceecceecceecccccccccceecceecc00000000ee00ee00ee00ee00ee00ee00cc00cc00ddffddffccccccccddddddddffffffffdddddddddddddddddddddddd00000000dd00dd00dd00dd00ccccccccffffffffccccccccffccffcccccccccceeeeeeeeccccccccccccffffcccccccccccccccc
  | 6 => 0xff00f000fffffaaaff00f000fffff000ff00f000ffaafaaaff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00ff005500ff005500ff000000ff00ff00ff000000ff000000f0f0f0f0fafafafaf0f0f0f0f0f0f0f0f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeeee0000eeeeeeeecccccccc
  | 7 => 0xffaafaaa00000000ff55ff5555555555ff55f555ff55f555ff00ff00ffaaffaaff00ff00ff00ff00ff00ff00ff00cc00ff00ff00ff005500ff00ff00ff000000ff00ff00ee00ee00ff00ff00dd00dd00ff00ff00cc00cc00ff00ff00aa00aa00ff00ff0055005500ff00ff0000000000ff00f000ffffffffff00f000fffffccc
  | 8 => 0xffff0000ffffaa00ffff0000ffff3333ffff0000ffff2222ffff0000ffff0000ffff000055550000ffeeffeeeeeeeeeeffeefeeeccccccccffccffccffccccccffccffcceecceeccffccffccccccccccffccfcccffccfcccffccfccc00000000ffcceeccffcceeccffaaffaaaaaaaaaaffaafaaaffaafaaaffaafaaaff00f000
  | 9 => 0xffffccccffffccccffffccccaaaa8888ffffcccc00000000ffffaaaaffffaaaaffffaaaaffff8888ffffaaaaffff0000ffffaaaacccc8888ffffaaaa00000000ffffaa00ffffaa00ffffaa0000000000ffff5555ffff5555ffff555500000000ffff0000ffffffffffff0000ffffff00ffff0000ffffeeeeffff0000ffffaaaa
  | 10 => 0xffffffff00000000ffffffccffffccccffffff00ffffff00ffffff00ffffcc00ffffff00ffff0000fffffcccfffffcccfffff0f0fffff0f0fffff0f0ff00f000fffff0f055555050fffff000fffff000ffffeeeeffffccccffffeeeeccccccccffffeeccccccccccffffddddffffddddffffddddccccccccffffccccffffffff
  | 11 => 0xffffffffff00ff00ffffffffff00f000ffffffffff00cc00ffffffffff00aa00ffffffffeeeeeeeeffffffffeecceeccffffffffee00ee00ffffffffddddddddffffffffccccccccffffffffaaaaaaaaffffffffaaaa8888ffffffffaa00aa00ffffffff55555555ffffffff33003300ffffffff22222222ffffffff00003333
  | 12 => 0xfffffffffffff000ffffffffffffccccffffffffffff5555ffffffffffff0000ffffffffffccfccc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd1aa8579adf2e3798edb494e123672abd0aa8579ac40a240029b494e12122202c0a885318c402240009b494e101222024000851100002240001949480010000210828500011080200808484212224020d0aa8579ac40a240029b494e12122202d0aa8579ac40a240029b494e1212220280a884218c400040008a410e1012220200808400000000000008400210020000d12a0179adf2e3798ed3094c023472ab0100000001b241398c400000002450a90000000001100020080000000020402000000000000000000000000000000000c12a0079adf2e3798ed3010e003672ab91aa0068adf2c1398ec20006122672a90100000001b241398c400000002450a9
  | 1 => 0xcf6e30fbbfffffffffd3010e607fffffdfeab5fbbffffffbffdb494e723ff7ffcfe8b4fbbeef7fdbf7db410e701fb7dfcf6830fbbfff7ffbffd3010c603df7ffcf6830fbbeef7fdbf7d3010c601db7df80a884218c400040008a410e101222024f4630da33bfffbfff510000606dddfd0140208213ba55bdbd400000606555b90140208213ba55b9bd400000602555b99bfe206effffd93fafe204079e6f7bad1b56204e73bfd93faf6004018e6d59ad91aa006cadf2c1398ec204079e2672a9dbfea57bfffffb7faffb494e127f7bafd1eaa57fbffaf37daffb4d4f927773ab0140200613ba513dad600401806551a90140200213ba513dad600000006551a9
  | 2 => 0xffffbdfbfffffffffffb4b6e727ffffffeffbdfbfe4dbec673bb4b6e725baf56feffbdfbfe4dbec673bb4b6e725baf56aefdbca3de4d1cc671aa432e705baf567f5739da73bfffbfff710a60626dddfdffff39faffffffbffff30a66726ffffd7f5739da73bfffbfff710a60626dddfddebe9579ec45aa42429b494e121aaa462141688613ba55bdbd642631e1e555b92101488001b245b99c44223061a454b90100400401b241398c44241181a450a92141288213ba55bdbd600220606555b92141288213ba55bdbd600220606555b9f1ebadfbbffaf7fdbffb4b6e727777bb2141288213ba55bdbd600220606555b9e226cf88ab7e8f7e7dcd83d640eb787a
  | 3 => 0x80a8c6218c400040008ef19e1d92220200004200000000000004b0900d80000080a8c6218c400040008ef19e1192220280a8c6258c400040008ef59f9d92220280a8c6258c400040008ef59f9d922202d1aac77dadf2e3798edffddf9fb672ab1082c70401108020080cfcd39fa240200080c60401100020080cf4939da240200080c60400000000000cf4939d8200000080c60400000000000cf4939d82000000004204000000000004b4918d80000080a886218c400040008ad18e1c122202ff7f39fbfffffffffff30b6c627dffffef7d38fbfeef7fdff7f3032c605dbfdf2e553882520d1c867120022060498d547f5739de73bfffbfff710e61e26dddfd
  | 4 => 0xd4aa9779ac40a240429bd9ce1212a24210968700411080200808d8c21e224820d1aac77dadf2e3798edffddf9fb672abc0a8c7358c402240009ffddf9d922202d0aac77dac40a240029ffddf9f92220281a8c6258df241798ccef59f9db672ab80a8c6258c400040008ef59f9d92220280a8c6258c400040008ef59f9d9222020000c60500000040000cf5998d9000020080c60400000000000cf4919d80000080a8c6258c400040008ef59f9d9222020100420401b241398c44b4918da450a900004204000000000004b4918d80000000004204000000000004b4918d8000000000c60500000040000cf5998d9000025188c77504806241821ffdd99f940283
  | 5 => 0xe145204400508024004b4918d888844debed77dec45aa42429ffddf9f9aaa46debed77dec45aa42429ffddf9f9aaa460e145204400508024004b4918d8888441096c70440008000000cfcd39f8208001096c70440008000000cfcd39f820800feffbffbfe4dbec673bbdbee7e5baf56ffffbffbfffffffffffbdbee7e7fffffffffbffbfffffffffffbdbee7e7fffff2e553a82520d1c86712092a06c498d5430978f00411080240828dae21e624820dfbe9779edf7eb7bcedbd9ce1e3efaefdebe9779ed55aa624a9bd9ce1e3aea66debe9779ec45aa42429bd9ce1e1aaa46dfbe9779edf7eb7bcedbd9ce1e3efaefdebe9779ec45aa42429bd9ce1e1aaa46
  | 6 => 0xf0b9cf35cc40224000bfffff9f9222027091cf1540002240003dfff99f900002b0b9cf25cc40004000aeffff9f9222023091cf0440000000002cfef19f8000003097cf0040008000000cfaf21f8208002081cf0400000000000cfef39d8200003017cf0041108024082cfaf003e048203083cf0001108020080cfaf213a240202001cf0000000000000cfaf0018000009df9b477dcc170c182ba7d2fbf16a7871dd930775481708182327c29bf148785109100044000000000207c219f000000debed77dec45aa42429ffddf9f9aaa46debed77dec45aa42429ffddf9f9aaa464e14d71540052a42401dfdd98d988846debed77dec45aa42429ffddf9f9aaa46
  | 7 => 0x20114a04400000000024b6b18d8000007f577bde73bfffbfff75bef1efedddfd7fd7ffde73bfffbfff7dfef1ffedddfdb0bfcf25cd50806408aeffff9ff26a223097cf0441108024082cfef39fe248203097cf0440008004002cfef39fc208003017cf0441108024082cfef18fe048202015cf0440000004002cfef18dc008003097cf0440008004002cfef39fc208003097cf0441108024082cfef39fe248203097cf0440008004002cfef39fc208002095ce0440000004002cf6b39dc2080030174b04411080240824bef18fe0482020154a04400000040024b6b18dc00800f1bbcf7dedf2e3798effffff9fb672abf0bbcf7dec40a24002bfffff9f922202
  | 8 => 0x6481df91000026c0501dfbfa719284526501df9101b267f9dc5dfbf861b4d4fb6401df91000026c0501dfbf8619084526401df91000026c0501dfbf86190845264015b90000026805015baf061808450febfdf7dec45aa4642bfffff9fdaaa46febfdf7dec45aa4242bfffff9f9aaa46febfdf7dec45aa4642bfffff9fdaaa46febfdf7dec45aa4642bfffff9fdaaa46febfdf7dec45aa4642bfffff9fdaaa46febfdf7dec45aa4242bfffff9f9aaa462e155a04400508024024b6b18d888844febfdf7dec45aa42429fffff9f9aaa46a0bdce25cc40004400aef7bf9dd22a02b0b9cf25cc40004000aeffff9f9222023091cf0440000000002cfef19f800000
  | 9 => 0xfebfdff9ec45aec2529ffbfe7f9aae56aebddea1cc450cc2508ef3be7d9aae562e155a8040050c825004b2b06d888c54e4a9dfb58c4026c0509ffffffd92a652e4a9dfb58c4026c0509ffffffd92a6526401df95000026c0501dfff9ed908452e4a9dfb58c4026c0509ffffffd92a65224015a84000004805004b6b1ed8084506481df95000026c0501dfffbfd92845224015a84000004805004b6b1ed8084507f57ffdb73bfffffff7dfbf863fdddff2e557a82520d1c867124b2b061c98d54f5abdff9adf2e7f9dedffbfe73b6f6fb7483df910110a6e0581dfbfa73b2c472f4abdff9ac40a6c0529ffbfe7392a652e4a9dfb18c4026c0509ffbfe7192a652
  | 10 => 0x2e557a86520d1c867124b6b1edc98d54febfdffdec45aec652bfffffffdaae567497df954110a6e4583dfffbfff2cc727497df954000a6c4503dfffbffd28c526415df95400026c4503dfff9edd08c52febfdffdec45aec252bfffffff9aae567dd9fff7548176c1d23ffff9ff9487d73cd1ff8650011480502cfef1ff8085547d517bd650817681d235bef1ef8485d57491df95400026c0503dfff9ff908452febfdffdec45aec2529fffffff9aae56febfdffdec45aec2529fffffff9aae56febfdffdec45aec2529fffffff9aae56fffffffbfffffffffffffbfe7ffffffffefffffbfe4dbec673bffbfe7fdbaf56ffbfdff9edf7effbdedffbfe7fbefeff
  | 11 => 0x3ed7ff86531d9ca6792cfef3ffebcd743ed5ff86520d1c86712cfef1ffc98d543ed7ff86520d9c86712cfef3ffcb8d542ed5ff86520d1c86712cfef3fdcb8d54fefffffffe4dbec673bfffffffdbaf56fefffffffe4dbec673bfffffffdbaf563ed7ff86520d9c86712cfef3ffcb8d54fffffffffffffffffffffffffffffffffefffffffe4dbec673bfffffffdbaf56aefdfea7de4d1cc671aef7bffddbaf56aefdfea7de4d1cc671aef7bffddbaf562ed5fe86520d1c86712cf6b3fdcb8d547f577bde73bfffbfff75bef1efedddfd2e557a86531d1ca67924b6b1ede9cd742e557a86520d1c867124b6b1edc98d542f557a8653bf5dbffd64b6b1ededddfd
  | 12 => 0x7ed5ff97520d3ec6713dfff9ffd98d56fefffffffe4dbec673bfffffffdbaf567f57ffdf73bfffffff7dfff9effdddff6e55ff97520d3ec6713dfff9edd98d56fefffffffe4dbec673bfffffffdbaf56
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf16ba1dc00b241288c7b4f7e732450a96001a19400b0012880194b7861005001f16ba19c00b041288c5b4f7e712050896001a19400b0012880194b7861005001b00b81440012402888684e7213244020b16b809c00a040200c4a451e1120008800000000000000000000000000000000b16b809c00a040200c4a451e11200088b00b8004000040200848441211200000416021d800b2010884330b6c620450a9f16ba1dc00b241288c7b4f7e732450a9b00b81440012402888684e7213244020b16b809c00a040200c4a451e11200088c162209800a001000453010e60201089916a0048000240000c620406122400a8916a0048000240000c620406122400a8
  | 1 => 0xcff67ebbffedbfd777d7b18fecfbbfdfff7bffffbeb777fbfffb7ffef7bdf7ffff7bfebfbea577f37fdb759ef5b9b7dfff7bffffbeb777fbfffb7ffef7bdf7ff4f707ebbbea537d37793318ce499b7dfbf7bdebfbea576f37fca759e95b9a7de40002000000001000011000060001001c766689b83a811111557210fe0e11599f76be9df82b251399d7b6f7ef3a555b99bfe106afb4ec8152e6684079e6f2bac0a941062fb4e8815222480018e4f2b249bfe106afb4ec8152e6684079e6f2bacf16ba1dc00b241288c7b4f7e732450a9f36fa1de83ba41398c7f4f7ff36551a9936e004a830a40110c660407926501a8f16ba1dc00b241288c7b4f7e732450a9
  | 2 => 0xf16ba1dc00b241288c7b4f7e732450a9b16b809c00a040200c4a451e1120008800000000000000000000000000000000b16b809c00a040200c4a451e11200088f16ba1dc00b241288c7b4f7e732450a9d16a2148001241088c730e66722450a9400021400012010880310a606204502100000000000000000000000000000000f76fe9df83ba51399d7f6f7ff3e555b9f56be9dd00b251289d7b6f7e73a454b9f76fe9df83ba51399d7f6f7ff3e555b9f76be9df82b251399d7b6f7ef3a555b9476069db82b2111995332b6ce28555b9f16ba1dc00b241288c7b4f7e732450a9f16ba1dc00b241288c7b4f7e732450a9ab860caae1688e3e21cd83d748eb785a
  | 3 => 0x2c91deb57ce5bee67388f1980d9aae560c905e217c45bec67380b0800c9aae56b56bce9d04a176e25dca759e11b084da089416207d4daec6628490810c5aaa46389996247c45eee66a88d4901d1aaa46f1efa1dc41fac92c8c7fcf7f7b6658a9b08f8144415ac82c886cce731b664820b08f8144415ac82c886cce731b664820b08f80044148c824084cc413196208000084000041488804000480010842080000840000414888040004800108420800b9fb96bc7ce5eee66ecad59e1d3aaace4f707ffbbeb737dbf7b33bece69df7ff4f707ebbbea537d37793318ce499b7df0e105e23be0536d3738030808499a756d36e214a831a41198c770e67f26551a9
  | 4 => 0x600040126c24080108000108042b08b81444052c82c8868ce721b264820ffffffffffffffffffffffffffffffffffffffbffffdffffffdffffffdfbffdf0e945e23ff4dbed77384b0818cdbaf56ffffffffffffffffffffffffffffffffbfffdebfffedfef77fcef59f9dfbafde2e95deb7ffedbef7738cf1998ddbaf562e95deb7ffedbef7738cf1998ddbaf563e9dde27ff4dfef77b8cf4919ddbaf560e945e23ff4dbed77384b0818cdbaf56ffffffffffffffffffffffffffffffff9ffe5e2bff4dfed77fc6b4879cfbafde0e945e23ff4dbed77384b0818cdbaf562485ce9545e9bee6518cf19909d28c527479ffd51eb777ebdfbb7ff8f794d7f7
  | 5 => 0xe945e23ff4dbed77384b0818cdbaf56b89f96247d4deee66accd4931d7aaa46089416207d4daec6628490810c5aaa46089416207d4daec6628490810c5aaa46b08f80044148c824084cc41319620800008400004148880400048001084208000e905e23fe45bed77380b0808c9baf56f9fbb7fc7cf7efeeeefbdffe7f3efaef489037607c57afcee2b19ae06e1efa67089016207c45aec6628090800c1aaa46008001404052880c80208a600a064820f9fbb7fc7cf7efeeeefbdffe7f3efaefb89b97647c57eeeeeae8def21f3eea66b9fb96bc7ce5eee66ecad59e1d3aaace99fa16687c47eec66ee294861e3eaaee089016207c45aec6628090800c1aaa46
  | 6 => 0xf16ba1dc00b241288c7b4f7e732450a97009a1d400b2412888394f7873045021b16b81dc00b240288c6a4f7e132440a8300981440012402888284e7013044020208181044050882c8008ca7009024800b08f81044158c82c884cce7319624800200181440012002880284a7003044020b00b81440012402888684e7213244020200181040010002880084a7001004000f57bf3dd1eb771e1de7a7d3eb73487ad5479f3551e9771c1de327c28b71487a5100981440012400088204c2013040020bfffdebfffedfef77fcef59f9dfbafde2e95deb7ffedbef7738cf1998ddbaf562e95deb7ffedbef7738cf1998ddbaf560e945e23ff4dbed77384b0818cdbaf56
  | 7 => 0xe945e23ff4dbed77384b0818cdbaf5640842140415a890c80358a616a4658217009a1440012412888394e7073045021b1ef81dc41fac82c8c6ecf7f1b6648a8b08f8144415ac82c886cce731b664820208581044158882c800cca710942480020858144415a882c802cca710b464820208581044158882c800cca7109424800b08f80044148c824084cc4131962080000840140415a880c80248a610a46482000840000414888040004800108420800b08f80044148c824084cc4131962080000840140415a880c80248a610a46482000840000414888040004800108420800f16ba1dc00b241288c7b4f7e732450a97009a1d400b2412888394f7873045021
  | 8 => 0xf40bef9504b177ead9d97ffa71b0d453f56befdd04b377eaddfb7ffe73b4d4fbf56bef9d04b177eadddb7ffe71b0d4db6401ef9504b137ead1997bf86190d45344006f01041137cad1913ae06090d453bfffdebfffedfef77fcef59f9dfbafde0e945e23ff4dbed77384b0818cdbaf56289597247d5daeeee28cdaf10d5aea46b89f96247d4deee66accd4931d7aaa46089416207d4daec6628490810c5aaa46389997647c57eeeeeaa8def01f1eea66089016207c45aec6628090800c1aaa46b89f97247d5deeeeeaccdef31d7aea46bfffdebfffedfef77fcef59f9dfbafdebfffdffffffffeffffeeffff9fffeffe3e9ddf67ff5ffefffbacfef19fdfef76
  | 9 => 0x6c91ffb57cf5bfeef399fbf86d9afe572c91deb57ce5bee67388f1980d9aae560c905e217c45bec67380b0800c9aae56ffffffbffffdffffffdffffffdfbffdf6e95ffb7fffdbffff39dfbf9eddbff576e95ffb7fffdbffff39dfbf9eddbff570e945e23ff4dbed77384b0818cdbaf560e945e23ff4dbed77384b0818cdbaf56f48fef9545f9ffeed9ddfffb79f2dc5304844e014549bec65184b08108d28c526401efd504b337ead1b97bf86394d47304004e01040136c25180308000908452f56befdd04b377eaddfb7ffe73b4d4fbf40befd504b377ead9f97ffa73b4d473f56bef9d04b177eadddb7ffe71b0d4dbf56bef9d04b177eadddb7ffe71b0d4db
  | 10 => 0xe945e23ff4dbed77384b0818cdbaf566c95ffb57dfdbfeef39dfbf96ddafe57f48fefd545fbffeed9fdfffb7bf6dc736485ef9545f9bfeed19dfbf969d2dc536485ef9545f9bfeed19dfbf969d2dc537c99fff57cf7ffeefbb9fff87f9efe777479ffd51eb777ebdfbb7ff8f794d7f73419df451e1776ebdba87ef09794c77644107f411e1737cbd3b13ae0e694d7777409efd504b377ead9b97ff87394d4736e95ffb7fffdbffff39dfbf9eddbff570e945e23ff4dbed77384b0818cdbaf560c945e217d4dbec67384b0810cdaae566c91fff57cf7bfeef3b9fbf86f9efe770c905e217c45bec67380b0800c9aae56fdfbfffd7cf7ffeefffbfffe7fbefeff
  | 11 => 0xbe9fdf67ff5ffefffbecfef39fffef763e9ddf67ff5ffefffbacfef19fdfef762e95df27ff5dbefff38cfaf18ddbef56be9fdf27ff5dfefffbccfef39dfbef56bfffdebfffedfef77fcef59f9dfbafdebe9fde27ff4dfef77bccf4939dfbaf56be9fde27ff4dfef77bccf4939dfbaf564e947f63ff5fbfdff3b5bae1eedfff770e945e23ff4dbed77384b0818cdbaf56bfffdebfffedfef77fcef59f9dfbafde2e95deb7ffedbef7738cf1998ddbaf56be9fde27ff4dfef77bccf4939dfbaf564e947f63ff5fbfdff3b5bae1eedfff77be9fdf67ff5ffefffbecfef39fffef76bfffdebfffedfef77fcef59f9dfbafde9ffe5e6bff4ffed77fe6b4879effaffe
  | 12 => 0x7e9dfff7fffffffffbbdfff9ffdfff776e95ffb7fffdbffff39dfbf9eddbff576e95fff7ffffbffff3bdfbf9efdfff776e95ffb7fffdbffff39dfbf9eddbff573e9ddf67ff5ffefffbacfef19fdfef76
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1083000000084140000004208000000210300000010810000000840400000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x30840000001841c000000c20c000000610500000030820000001840c000000c2040000005107000000288300000014410000000a206000000510200000020838000001040c00000042100000002107
  | 2 => 0x688400000034418000001a20a000000d104000000688100000034404000001820e000000c1030000006080800000284100000014204000000a10100000050800000002041000000102040000008101
  | 3 => 0x888080000044400000002020e000001010600000080820000004040c0000020204000001010100000070840000003841c000001c20c000000e104000000708180000038408000001c202000000e100
  | 4 => 0xa8818000005040c00000242100000012107000000908300000048414000002420800000121030000009081000000484040000024200000001110700000088830000004441000000222060000011102
  | 5 => 0x288830000014441400000a2208000005110300000288810000014041c000009a20c000004d10500000268820000013440c000009a204000004d10100000268800000013041c00000982060000016103
  | 6 => 0x6808180000340404000012220600000911010000048082000002404080000120202000009010000000468830000023041c0000118204000008c101000002a8818000015040c00000a22100000051107
  | 7 => 0x4071038000203880c0001010404000080620700004031018000045440c000022820600000d5103000006a0818000034441800001a220a00000d110400000688818000034440800001a220200000d0107
  | 8 => 0xc0410100006008818000300440800018022020000a46103800052308080001122406000088c207000044610100002144810000109a408000084d200000040b1018000204881c00010244060000812202
  | 9 => 0xc6890100006240808000311840e000188c2020000c0b1018000604881c000302440600018122020000c0890100006040808000301c40e000180e2030000c0710100006034810000301a404000180a202
  | 10 => 0x14289020000a144808000509a408000284d20100014269000000a0488080005022404000281020200014071008000a034810000501a404000280620400014029010000a00881000050044040002802201
  | 11 => 0x1c081010000e028808000701040400038062060001c029010000e008818000700440400038022010001a6a1018000d240808000691840400034512020001a091010000d040808000680c40c00028d1202
  | 12 => 0x22269000001105080c0008824404000441020200020469030001023081c00081184040004012202000200690200010020808000800a40400040022020001c481010000e14480800070244040003811202
  | 13 => 0x24069020001202881000090144020004808202000240310300012018810000900a40400048022060002401102000120088040008922406000449020200022469030001123081c00089184040004451202
  | 14 => 0x282690100014048808000a00a406000488d20600024461038001223080800090a2408000484d204000242690080012134800000901c40e000480e20600024071020001203880c000901c402000480d206
  | 15 => 0x2c2890200016144808000b09a40400058142030002c0910180016040808000b01c40600058082020002a481010001523081c000a91840400054512020002a0b10180015048808000a1a24040005051202
  | 16 => 0x30269018001805880c000c024406000600e20300030031018001645080c000b1aa40600058d12020002c4810100016234818000b11840e000588c2020002c2a1018001614481c000b0a240c0005851205
  | 17 => 0x9a011008001a15480c000d02a4060006814203000328a9018001945080c000c9a840600064d0203000322a9018001915080c000c8984060006416203000308a9018001835480c000c1a24060006055203
  | 18 => 0xa20690200051020808002880a4040014402207000a2011030005100880800269a840600134902020009a461010004d1448080026824404001340d2010009a061018004d02880800268104040013402202
  | 19 => 0xa2469030005123081c0028918404001444d204000a2091038005104881800288244040014410208000a2081038005104081800288204080014410203000a2081010005103881c002881c40c001440d206
  | 20 => 0xaa0810380055040818002a8204080015410202000aa0710180055020808002a8084060015402203000aa011010005404881c002a02440c0015012204000a8091010005145080c00289a04060014491203
  | 21 => 0xb2081018005903080c002c8044060016016203000aa6a1018005534081c002a9224060015490204000aa481010005523081c002a918404001544c203000aa0b1018005505080c002a8244060015412202
  | 22 => 0x12004902000900148080048004404002344d2060011a069030008d020808004680c40c00234052060011a011030005945480c002ca2840600164d4203000b2681018005905880c002c8284060016412203
  | 23 => 0x1282690100094134804004a09a4000025012202001280890100094040808004a01a4040025005202001228a9018009105880c004881c406002440620300120469010009014480800480244040024010202
  | 24 => 0x1a246903000d123080800688a240c0034451204001a228901000d113480400688244080034412202001a206101800d102881000688104040034406204001a201102000d1008808004a1a24040025051202
  | 25 => 0x1b00a901800d804480c006c00a4060036002203001aa48101000d5144810006a8a24040035412202001aa08101000d503080c006a8104040035402208001aa01103000d5008808006a1a24060034490202
  | 26 => 0x22a4610380115230808008a82040600454082020022a0310300115008808008a09a404004500d202002280410100114014808006c82c4060036402203001b08a901800d824480c006c0aa4060036016203
  | 27 => 0x2b0031018015801480c00ac00440600464d420300232461018011915480c008c8a8406004644c203002320b1018011905080c008c818406004640620300232021018011900880c008c02c40600454d0203
  | 28 => 0x2b2261018015904880c00ac820406005640e203002b2061018015901880c00ac80a4060056404203002b2011018015834480c00ac09a4060056012203002b0089018015803880c00ac01a406005600c203
  | 29 => 0xc9a80918106494134c0432461a260419230513070c918289810648c134c08324602460e19230123020c918031838648c018c08322882060418058903020c02c4618106012144c0800ac9a04060056450203
  | 30 => 0xd0a24618106851040c08342881c6041a1440a3020d0a20418106851008c08340a91a60c1a0548c3070d02a4618106810144c0834040a26041a020123020d0100718106808018c08328a1186041935012304
  | 31 => 0xd1200718106890018c0834480046041a234513060d11a091830688d018c18344680460c1a230513070d118091838688c018c1c344600460e1a154903020d0aa0818106851240c08342891a60c1a1448c307
  | 32 => 0xf0aa0918187855038c0c3c2a8046061e050553030ea300b181874d8244c0c3a680aa6061d340163030e9a00318187458058c0c3a2a8286061c058553030d1282898106894134c04344a09a6001a24051302
  | 33 => 0x2c8200518116410020c08b20800460458048903022c0244698316012230c1cb009118604580480e3022c0240518116012020c08b0090046041e360913030f0b26a18187859050c0c3c2a9226061e15414303
  | 34 => 0x2e02c4898197016048c0cb80b01c6065c058023032ca284618116514034c08b28a01060459240123022c9200718116490008c08b208120604590408d3062c8204618396410230c08b208024604590400e302
  | 35 => 0x2eab00698197558030c0cbaac0046065d450163032ea280718197514008c0cba6a1226065d350163032e9a809181974d4008c0cba0a1226065d050163032e8280918197414038c0cba0a0046065c06814303
  | 36 => 0x4c02a2898126015048c0930088a260498044123024c0220718126011018c0930080a260498034513024c01a091812600d018c0930028a260498014123024c00a0718117558340c0cbaac0226065d56010303
  | 37 => 0x4c1a20118126055040c09302882460498144103024c0a20718126051008c0930269a260298134513024c09a091812604d048c05302682460098134113004c09a06980a604d008c0930268046029813402300
  | 38 => 0x6e0320b181b6451230c09b228118604d9050123026c8204618136405230c09b202118604d8454023026c0244618126115008c09306a8a260498354123024c1aa01181260d1144c0930688246049834406302
  | 39 => 0x8c01a481814600d144c0a30040a260518020123028c0100718146008018c0a300400460518014513026e2b201181b7091454c0db8488aa606dc244513036e1220b181b7091044c0db84880c606dc24402303
  | 40 => 0x8e91802981c748c008c0e3a2c02c6071d160023038e8aa48981c7418058c0e380b12260719230513078c9182898146454230c0a3226918605190348c3028c80c4618146402144c0a30269206051805808302
  | 41 => 0xae0222a981d700d154c0eb8028aa6075924002302ac8244618156412020c0ab20111860f590088c302ac0a20418156006048c0a3aac0046071d230553038e9180b181c748c054c0e3a460286071d23006303
  | 42 => 0x67406350c0f3a030286079d008d0303ae9a02a981d7458008c0eba289226075d04491303ae80c48981d7406058c0eba030246075d0180e303ae80c01181d7402154c0eb82c9a26075c064d1303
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 160 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_160 : ∀ i, 160 ≤ i → i < 192 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_192 : ∀ i, 192 ≤ i → i < 197 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 192 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 197 → wireOK i = true := (range_split (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64)) (range_split (range_split wireChecked_96 wireChecked_128) (range_split wireChecked_160 wireChecked_192)))
def wireS (i : Nat) := if i < 197 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 197 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 197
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
def idxH (s h : Nat) := bsr (htAt s) h 11 0 (NN s)
def CN : Nat → Nat
  | 4 => 16
  | 5 => 327
  | 6 => 1308
  | 7 => 2747
  | 8 => 719
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xef86c82ae31db154d4b9ae19cf5f777dbba3772ea586ac069dec092f78fe96b373ee979a593c249d4bb5d4f3448087bc372100aa2d1dcd7807fd909e04444f3d
  | 5, 0 => 0x2f2d3fbb2e8b84412ddacf4f2dab6d182d724cbc288987ac285a919928044c722717687c266dbe5a26644ef624a5db2623d28a76231be2cc224fbaef21f641a0214cbe45213d035820d190741fc693f91f7c84dc1f33bc201e9c7cd01e873a171cfc6a021bee079f1a6fca17198c9b7a18b1bd2718232d6b1818db2a15e11de4151865ed14de5485145bf6bb13f59a9913f44aa5128cc24111cf203510e5c0660df234cf0db4cc5a0d8629010d3780530ca5ba8d0c27ff8f0be482d20b6eeef50b48b5830a88e81f09481744091dc94f0834f5fc07978b3d07210a4705a194dd059f6775053e157b02d50c56021bfbb001fb058b01f06a97010464c9003af4b3
  | 5, 1 => 0x64745d5b6433839362dc382c623e8008617098526116fd1d5ce1b6975c8adb115c7551d55c365d0b5b407a405b0c8db95987345a57d6c42b573a95f156c3a2e356b717b755fcac6355eddaf953815490537262f6525b349e523a3e79522fa38551d8aa9e511c823d506dc4e15046ba534fdae6c44f10c1804e5a335a4c2272d84c20637a4b45cbf14b39841f48c7068b4898107846c83c3c46b4187245c6a885447b424b446aee234416b7e84211a5c641f0e6173f5f36e93ee58b083ec3cd7d3e2e82263dd1fa013c9fb4fc3c7ee7443bf8e2863be10b433bd7b6f239d59e3d38ddc2ab37002f7a34486d303419771d3381eff5334b04293334749d330c3bed
  | 5, 2 => 0x9821c4ce964afc3b950fc0cc94dae39693aaa6da93616d3692cd3b0592a3a1669250deb4915ea7609095ef69905bde018f17331f8e9fb46e8e23538c8d8c93268d33409b8cbe20328cb6cb3c8a12230c87580cd3874650c286eeba338606719b853f3e6f84f9c48f84a2c42383b5f08d8133bf9a80eb53347f66555d7e2ad17a7d788f077c81ee457c4c53a57bad13fc7b33de667b1937527a0ed18578fecf8477fd500a77532f6176430ded759389b17357aede73430ad67307ba1971df3c56718bf733709bed476d6099736a4ae03869ebf88169d4a42d69c1b4b0692a3b3f68cb13ee6871314867a98add678d277467824a9a66e8b7ca65579edb6508866f
  | 5, 3 => 0xcc8b8c93cc3b0c80caf91692ca3b7486c973e98dc8d35acbc8d2bd93c7833654c656e2f4c5abeac7c4cc3425c49453e0c47b16e5c3b661abc32b9cedc1443201c06381c7bfb9818cbef9e740bd2bafe0bd13327ebcb4ebb1bc001136bbfd7cefbbe7a1bcba8a1926ba827e90ba1260e6b8688946b81d3e78b63ad88fb4b39649b3de6fa3b2c168a0b23744a1b089b3a5b05ebf9dafc7bfc7ae89c569ae545873ad718712ad0bfe30ac86c2f6abbc222cab4bc6a7aae292ffaaa32412aa7bd324a9d0aa5ca63be551a5bf79dca487b770a4869237a43d3e4ea3d81b15a2591070a09cc741a049a4f99f5f35049d451e9f9c8b96c19c4290d49b40631398745bab
  | 5, 4 => 0xfa0fe34af96b0f1df8e81895f8c72270f89439e8f7a96634f6c47ecef68271cff667cabbf61c1c8bf5feb2caf55fd5b1f47d7a61f3d1ddddf158b184f0627023f00a84b3efa4ce17ef317989ee9d6518ee571ab1ec6a4772ec0f9df8eba0c8eeeb575c59ea448b37ea3837cee9fdad71e8cb14d7e752a3e8e66ea4e0e64daebbe5c869b4e41302cae3ee5706e3a6d9d4e386e919e2ffd416e194d76ae013a406dedf3dcfde50a884de09aadeddffb92edddf78c1dd930678dd2b5a62db85b12cdb398e3bda587fd3d986aa94d91bc663d8a85504d7ebe5d2d78439bcd545a636d3b83bded38422b9d1cf1560d12a8c22d0a4e95ccf3d4beecf011fcecebd1c30
  | 5, 5 => 0xff9badd6fec27347fd5086dafd4b371efbd917eefb6c40effb29217d
  | 6, 0 => 0xb3d69c20b1952360b136b990b0733880b000d2f0aca31f50ac3f7090a7692b80a35ffc40a1d3dea09b9a37309aaac14097d900c0954b117090a1ca208c606b108b0fd07083454b8082ee7940827b3f407feb42807fc1d5607e2791207d0354107cbaed307c4a2c007405bb00716f6f90682efad066fa55d066d5a02065c71c705fd389805eabb9705d2905405b6deba056ae8b8055ca8c80558ec8904f890ef04f557e504e55d44049c055a04731163043a2ee00426e4f1041f914003f1548403e5bd15038c454c03612ca2031ee60b02ff55eb02e08ff402cc0317020cde0d01fac4c101766d81015ac41e00b80585008f4fb6005a525c0047a2d6001d5e7a
  | 6, 1 => 0x191197e918e9228518a0050918663b5c18567b6f181f689517e6797617e27e3617dfb59717b269b81759b6121718a06616f3afc916b206a516597d231607c51e15f28c8915daa05715a97e76153f4aa6153bdd9114fda68f14fa843514ade35e1496658e143b16a314036ac6138938df136960ce134f9dee1316f02d12a927d212a4972012889432123e8707123ab333122c1d2611a9b7af1162caaf1065d588101bf4a90fdd206a0f7b708c0f6306c90f5f07e50f56ed810f4376a90f2830560e5c7ba20e581dad0dce5bee0db6c9130da5f9e20d8999b80d15d59f0cf8dc790ce8e1d80cce62560c5351b60c43a8550c2315d40bf773870bcc88f20b5dff60
  | 6, 2 => 0x24cb397224886fd12474c2ef2469ce5a2450e7f624496c802445e45c23ef87b523eea0a223c21004238f0735235be35d2353ff2922b48b6622837401224b57be21d2c0ae2168edf5213d035821396f1b2124c617211f2538211c9da020dd790b206752d320539c08202792e42021a4ba1fd55ec71f7f29001f77865b1f0e83721ef34ae01ee14f2b1ea9c7501e90b16e1e794b881e5d01b71e5be7691e40107e1e2980f21e1290921ddf50d51da213231d86d63d1d6a537b1d6498cb1d422f4b1d283e9b1d00d6b81cffd5281cc278931c71d0ae1c64fc6d1bd0f5dd1bc1cd4f1b99ad2f1a5a354a1a47b9201a0de4f519fc43cd1957954b194e63cb1937cdce
  | 6, 3 => 0x33256db432d5870d32bd4a7f32a2fe0031c4cdf8316ac624314c814930f24e5030bb6f4d30b3da1730a2f4a7308d1a3b3029bb90300267522fd14e052fcda55f2f989ddc2f8603372f5de1ce2f4078192f3b66a02e64e4b72e5ebb4c2e5b5b602e4790752d60be5e2d39ea952c7847832c1f7b242c1c5b082ba8a4082b4b2daa2b4734622b4549432b3508842af0183d2aca51292a9f796c2a9610692a2b5b192a2a2d5f2a0bcaf929f17d3629e9eaac29d854d329b3935d293cf3af2916daf8290c5e0328ccbf00288987ac27f27864274169a4273fafe627308486271f20132703085a26a08a5f268e14bc25f1663325bd1d32254e33d8252bc32f25233083
  | 6, 4 => 0x3eebf4c23edde0a33ed338b33ecf3bfa3e4b02033e28af7c3d7cd7953d37380e3d14af863d03fdd13cf74dfd3ccdb6f33cc117773cbadeec3c34f8e43be3dba43bd5ac933bcc4b8e3a9c27823a953e0f3a9461ac39e4128339d6d7c239c89fa039a9803739a0ce8f39966e3b3984aa6f392c23e739281b5438dbe85a38c3b50438baf2353855680138552f1b381aa4aa37f2c06537f139a437cb3fae37c0834f37bdd59d378f4e6837748ada376f4f373761666236ec7a8036e9f058368861f23662abff365edff4365b9a80363b83b936252ae83612532235d787b435b35d693574c6053551bbf73540cefa34bd92e333ef4d953368d5f53350667b332d0163
  | 6, 5 => 0x4dff28894dcfd4224dc1c48f4dbad23d4da6fe194d8c7b324d5efdeb4d2492844d1723cf4cae6af54c75e33a4c25a70a4c1bcf544c0c09724bd852974b13af554abad56a4a6940b54a56af444a2a74374937da1f49295d91491e2c4d48e932e248e063b148d3527f489350e1482912ae471dd22547186cf846ac69e046a610ad46902562467e86644669e48d45ffdd2745c62b8945bec614459be4e145210df04516ee5f44e431b144cc218d44788ef1445289fb4445512043cfd02243a4af6d43a3d13f4381f98943409c654281f2084226efa341df57b941c8fd7241bb18d24176b17f41558574403b82523fb73d4a3f8aeec73f6f66d43f3fb0ca3f33eb27
  | 6, 6 => 0x5a99fe175a13a2fb59f5a989599658e7595fc073595ddd9c5950d3dd59340e635912f77c59053f9f58ac0af658972f345888367c58783b23585ff012581b4096580caaef579916c9578dd627577c68c557706d2956e6f49656d7aa755629f485558acbc455726f9d55687ded55585a1355483d805542fa17554263fe552d53a055283b3a5524963254ec725354e81cd754990dc15458cb6e544fc68053c9c6fb53b2d12c538b1303535e1ef9534f6e3f52fbff9352ee75eb52980cb05267f96852629d725257a2b851ddf91351d9f30251c2effa513089cf512fb6c1511e44c950974e5250681576501119c34f903bfe4f787ddd4f40fc314eab59b74e620036
  | 6, 7 => 0x65f869d065bfdf7065423f3d652d81d06524191e64d06c416488e0e9647a4f91647844aa646a747564666be26459bdd8643c63af641a167663d30c3163d09f4a63aaa2be631d5ccd62fed3dd62f213e462d02d6462c7cd20629743d9626358f96244730f621aca0961d9b3c561c2985561a2039d61a0fc8d610dd319610824bd60be9e2660612e3b605b1cef604577d25fbac3a15f91f8575f55853e5edb2f095ebb68a75e9bb4905e9543095e875b785e75f1175e6b51f15de532d05d8f36215d8cae895d51b0415cf507a05c9d52695c791e315c70e4e45bedb0a85bd4cd8f5bcd4b8f5b9b86815b851cef5b73247c5b5160145b126c355b11862c5b0f9e93
  | 6, 8 => 0x70fd16a270d60826709d2f757094f36d708cb5d67066cbd27060dda8705f5e7e704175f1703c7b827020915d7000508b6ff5a7f06fccaab86fc899086f4dbc606f32a1e06ec9c9166eaf1a086e9dc2dc6e7eecf36e2d438d6dfa17046dc43f6a6d6777896cfe7e176cc89a706c87288a6c7390466c642afc6c3db6486c102ecb6b99a5fc6b9797b76b96e6126af0a8bb6ae595306ad963c76aaf03056a9a554b6a356a236a0d8c8869f7241269b005ed6996c60069904ec968e9ac3368cb8bcd6883268d686dde77685ea183684e615e68448084683e647f67bb3e9367a812d067734972676814ba669a3e486682eeb266618e1f6625557e661fbbe66607cb5a
  | 6, 9 => 0x7c10cb767bd9e4147ba666047b5c7e547b2ce9797b1937527b113b677afb4acf7a9ec78b7a98c0657a9111d97a6a94077984c06f7963ca4a79009b3678d1927078b944807862e3127844fa85783e9f79782415f17822673d7778777d775406dc77420aad771b394f7704729576b644e77690e035768344cf765db601764d713f7608af6475ca695375982c3d7573cb5e74b3fbdd74873a3f74563aae7451eff874413adc73a137aa73749cbf736b601073624eea73560f22733ed3ee7331a98573284462730ddda972d505ae72a59ebd729dd9df727b46977271e73072333fec722e4930720f924771fffb4b71f201f871eaba6e7178a8097131aa43710cf3d9
  | 6, 10 => 0x87253e8286c79ae0866463d68661fa4c864450358612e0e785a2dac385a1b817858b0f57857cd34f855943cb84ffbf9f84fccbd184eeedc084cecb1184a045128427a52b8397a502831514b982d7b3b482b17a4282afbe0e82aebdb782a353b2827d29ff81f1acde81ba9e6c818845038171fc498168451381674ede80b2cbef80868e0e8062e6c08056590480421558804074268038327f80183f577fe3eeb17f9dbabb7f9d1abc7f1d3f1b7f07f7297ec963917ebf67557e9a944e7e62bf877e0c33f87de6c2687dcdede77d9bb0d17d99852c7d788f077d6df4137d60d9127d0a599c7d02705a7ce92b537ccff87e7c81ee457c6f15d27c3716617c2560b0
  | 6, 11 => 0x94c44c6d9491c2e99484af40946a1d16945e2991939cf211936007b29356cc5e933c101a92f388c392a9b58792a665489291b30c9270b6af9266289191d88ed691cc7a6391c0f40d918a4728914e31bc913bc32c91243d4c9095ef6990780db1901a81e68fd980378fce2fe28fcabecd8fae9fc28f8bf22a8f71d4218f480ce08ecd276a8d69954a8c848aed8c812aac8c7c70418c4719448c3bf4848c30d7448c0b847c8bfceeb48bc84fdc8bb10d1a8ba95acf8b996d7d8b91d3968b615fd98b23f3f58af21be18aae291d8a1610b089e8b92589da051e898c5e0c894be56a8902edf2888c93ba888be03d8856deb4884bebd287fd5a4d87ee420987aad13d
  | 6, 12 => 0xa16fc2bda10ae856a10acce2a0d67ccba0b90798a053190f9ff24c6b9fc813ef9f72a3579f6d11319f2cc2789f0c90b19f0754c29ea09f789e91c5399e8029789e4f11179df02f959d940e6d9d6dd43b9d479ad19d2176fd9ce8b1e09ce677719cca47c19c9315a69c73a3fa9c6956b79c4d9a059c1fdb929c0618fe9bc596279b53cbf29b344a059b1e27999b0553f29a7a5f039a20572f99dc136a99d970e599b87fae9987bba599732f6f995f065f990d635298e92f1a98e1f3d598d9706a98b5830498a5c817975b8a5d9752d14c973f56cb9728e67b97287ccb96e5499b96d91fc69683b3e49652dbde962c2e339605418f95ed539395d7bec695a41f4c
  | 6, 13 => 0xadf94b28adecddabadce6f0fadcd3fa7adcbe777adbdca9aad0bfe30ac89485dac6bf594ac3cbba1ac0a02b6abf7ccafabec919cabb131efaba7450cab9ad4cfab94a992ab909902ab857edeab7a618bab1f2af1aaff46a0aadb6b4aaa7a0925aa6a27edaa629cf3aa536eb9aa3c941aaa345053a96e8f00a9283ddda8da015fa8cbe304a8711726a8390246a7ffbea9a7b26f08a755a619a74eafaaa73615f9a716e363a691012aa67fe469a629b429a5f44900a5f3b429a5778ae5a547dc42a51431d7a4bb7c4da4acb5aba48eff6ea41599bfa3adec1ca3a4b777a397503ba3727827a353e448a328a80ea2a1d660a29f9ed2a29cf83ba1eb47d6a1702f5c
  | 6, 14 => 0xbc716048bc53ff9abc3fcd68bbeb3097bbe4070abbe3dce6bbc01f1cbb8d5004bb57509bbb34c6c6bad98e39bac0d441ba94c9a6ba4d5c43ba365d00b9de04fcb97a6a85b7fc70c0b7fa7781b7d79cb9b7c9451ab7ab3fdeb7960749b70122c2b6a0c70db6785cf7b6721b29b6618a34b5ebebdcb5dd6f76b56c5e9bb53abec0b519b39bb4dc29f6b4caae9ab4b16671b4a63b9db40879bbb3e7ac03b3b21b96b393fe51b361a745b35d6a39b3407bb1b31d0180b30d3cf9b30c404fb26779d4b25ca0d2b237d4e7b1f3cb10b1edbe07b1a2b464b14b8df9b13e62fcb0fabe07b0461cb7af970099af0deac8aeeb5780ae9485beae68f439ae526a81ae06b684
  | 6, 15 => 0xc9adb0a3c9a30338c99f4fecc91589c7c88812cdc88546fcc85ba7abc85805fac816b9b0c81312a9c7b7b06bc7a33086c743ab83c734758dc70db456c70124b1c6d4139dc6b9baf7c679863fc647e852c621d4a3c609a241c5c0c03cc58b6cb6c5535daec4fca4a3c49bb5c9c4646d4bc463c4c4c45ac750c450dbfbc44c7fd0c41599f4c409f849c355af37c32290ffc2e0f227c2d474bfc2ae90b0c2ab2600c1fc0fe0c1ece438c1912c6cc17def19c179c481c16bf05dc13c4f90c0d42c5bc0a51acec09477dbc080aedfc07ab3fdc05fca4bc0575d05bf417f2dbf1fcef7bec351e3be5e9a07be41adf2bd8f2f42bd8eabb1bd4a432dbd3d27efbd3aef7f
  | 6, 16 => 0xd7938b5fd752570bd6ebf839d6dbb88fd68a1735d6758c63d6188349d5b9f3e7d5987cb9d4f2b9c6d4db6718d4b012f8d44a7b56d32dd03bd2f2f5e0d2e30369d28d0038d2755278d2524aa6d2443b13d221dff9d20c04c6d201a34ed1ec6ab9d1e432e5d1cb5717d18c4aeed17a35dfd1085540d0f2a2c3d0eff919d0d5e38fd0bf8075d08d9f6ed034b2ebd00abd5dcfeb0639cfce50f4cf81edb8cf305aa8cf16e621cf14ac4bcea35ab0ce2c67a2ce25fb56ce1dc8c9cde026eecda5fcb9cd888ca4cd69183acd577c7ecd002937cc9bce45cc4938e4cc296d6acaea194fcadb27b5cad7f953ca969724ca6a9384ca11c1a3ca02d2adc9c3f95dc9c2566d
  | 6, 17 => 0xe3259c4ce322b4d0e315ed47e30f1817e2ddb2a2e2afef9de29e7289e263c512e253b24de226049ce1d78511e1b06bb7e1a78012e185950ae15cd710e13d68ece12a796fe0db269ee0c05dc6e0ba1704e0b2e73ae092fffee0909706e08a2274e074a129e0066a65dff1e6d7dfee3717dfe7fdf1df60e4f4df124f9cdec1ba04de941a11de6c5b86dddfd3a6dd722660dd257384dcc0639adc7f6686dc714b2edbfec34fdbf04608dbdd221adbd8a66bdbbfa3efdb0f81d3da9f79efda99da6cda78d70cda47bfa7da44fcebd9a744c7d99ed88bd90a3805d8d95d11d8d7a20ad8cb192bd89a1686d88bff33d873f2f9d8615fddd8439b09d7f63028d7cb05ba
  | 6, 18 => 0xeeaf3301ee8b6725ee61f190ee2f6883ee12c54dedbb4a30edabd2aced1ff2f0ed0d67bcecfc4e70ecc6f708ecaa40ebec8cd2f3ec7aa01eec04cf15ebebb0c4eba505b2eb7306abeb0572e8eac0739dea707ed8ea5cee94e9b2685de9aaee09e95ea2a1e958b477e9552c44e94c9c40e9368257e93349c0e8f4bbf2e8dd41b7e8b638bde87825bde86c62f3e845932fe8313a7de8162f13e804b206e767b5b9e6c2ecd2e687ac71e64023f3e5edc62ce5e3583ae5c97f62e5c869b4e5b81d38e5ad718de5984ec6e546f381e534666ee52784fae508059ae4c95e32e4214526e3e0a6aee3cbeadae3b781fbe3b193d1e38cb45ee359dbf3e34b7d3ce338c80f
  | 6, 19 => 0xfb490debfad18716fab267b3faa960dbfa764e55fa5536affa185109fa177656f9367261f92ba223f88dbfd3f85417f3f84d81faf84c4bfff7df984ef7c9dd21f794df07f7576d90f7499f22f6e713ecf6d98f27f6d03a18f6b167e2f6782268f61d1ff5f5dbcab0f5b573dff5939639f5884d72f53302eaf4e153c6f479bdc7f4395603f42656edf4091236f4061832f3d68929f377bc3ff33afafaf2f600f9f2d91233f29bea13f281fc11f2607328f24e0eb6f23f7728f1eb4a77f1d3f576f1ac496af18638e0f1779644f147f2cff1164c86f0cce646f0679443f0528f62f03473d8f019b3a7effba2b9ef936a58ef8a4e43ef468db0ef1f0699eef8dd3c
  | 6, 20 => 0xffbf71afff510310ff4d23b6ff2a906efeb41151fe9a0445fe7c0b9ffe577ef2fe2153f7fdf4a2a0fd6f365afd66c6d9fd396f4efceac4e6fc7bf48ffc68dcb0fc62894efc579cf1fc53a41bfc36aa4cfc30f351fc0b88e2fc05541dfbe0cf85fbb89cf8fb9dafd3fb5e63dffb5d9384
  | 7, 0 => 0x6d1977a06bfcc8c0694c235068d4b13068904b30674bcee0672c3e8065b88aa0635ec290630021d0620bd3c061736cf05e72f7305d2cc1f05aa94bf0584bedf05406a4604ec2fca04defdab04c05c350499e5ec04715e16045b3bb6040969b90408fbf903ff710203edab4903ca78c4038de4b50365b3730347f6000331cac602fa985502f5fddb02d5dfec02d3625402ca249802c6d8150297d8fd028c367e02893f920253480f0229321f0218380a02095d0901e05dfb01dfe0b301dd076b01d374cb017ed56f0171e665015f401001387c5e0131f65e0106332200eda18f00d6cd4700d64fc300cba342006bb2b1003e7acc00252651002424080001a79a
  | 7, 1 => 0xb94e0100b66943c0b4bb95e0b45d6cd0ae4e73e0acc9fe20a9cd3050a6f545e0a5db90d0a5c4d820a51d1c70a4b0a760a3643350a2632930a200d4a0a05c5b70a01adfb09ca1cde09c8d28f09a691a8099d290609980d660993718c098a34cd097c0d3b095cf647091e2434090b2c3008f30be708ef16a608e7c17a08bba70d08a487eb089d480d089abde50895d5190893c4d7088ec9d5088d020b087d4564086df8bb0861e9730853f227084aaa6508485be908392f7f08359101081c4a800818c4f20814753608028ac807feb42807f8a01807e1336107a3333a078855410750f5920749dc200733838c073325e0072e9696071764810716f6f906e0c14b
  | 7, 2 => 0x120d763e12013d6011ea7c1011e476b411a0ad9a118ab44a11848b15116cda67112ec5f5112d3dbb1121a8c811203461111b7f221105c7e310f4d5b310f0806410c9a57610c7913810b47c75109959ad108eae30105af3cd104dd56b104ab894103915951037e837101cf3100fcc143d0fc7c1a20fb89c5c0f9f8c4e0f90dc2c0f7d0cdf0f5e8c8c0f52f7e70f4449ac0f352a4a0f27162b0f232de10f1b3b410ef2837c0ee9a55c0e982c810e7e84800e79d0ce0e5684bd0e4468b30e41e4850e41de8b0e2423290dee402b0de050250dbf311e0d94b5af0d5618520d4b6ee40cf8593e0c9f1b370c51a1250c3025590c11c00d0bd00f4f0ba8a9e60b9db11b
  | 7, 3 => 0x17e0543f17cb238117bee38a17bc20f017b10efc17a485a017919cb61747ce4017431fa3174309b41730d8ae171f6e4f16c4ecbb16b0e238168319a41682dd6e1682538b16701981166f10fc166d2f2b1635ced616295c7e1601e6a615c5698315b8d2ee15b7d5d6157fbb2e156f272215303b881515e261150c589714fbddd214f0b8eb14e29bfa14b7c4bd14b05f90149a4ea1148aecce1466b896143c9c3414330c80141a49b21407416d1405c61e13ec0a3313d3129413ac2e7a138bc72e1357233a1346fd9c133bd655133777a9132e5ae6130de11f12fb13ed12a7643d12a606471255565b12374acd123727b51231c29f1229b727122391de1216ecdd
  | 7, 4 => 0x1f14d9b71eeb84fb1ec8714f1eb906901e9edab81e85d81f1e82e74f1e794b881e6af59c1e56cbc31e4898df1e0885081da5f1851d9278e81d7fe65b1d6c2c081d3526381d32e4191cbc6c011ca711891c583b701c5406471c322ba51c0377111beeb9a21b9b06e31b8f4bc21b7e5e7e1b6b2fbf1b5aa7ce1b31df7a1b2abf411b1ebd361b1b19511a8dde0a1a84de3e1a7cb64b1a76b50e1a5ed89d1a5d57271a0397ba19ed676819dee4d419880fa919729319196db911196c97d4196926bf1957081119324a891923b8f518dc37c218889a7a1877e10e1873ad15186b8f5c184e84e3184581b4182077a4181b6ec818086f5217fc1a5217ebe64817eb79e0
  | 7, 5 => 0x26144d362613d6472613b33525efe98225ecdcaa25e7b16925c7bf3b25c57f8825b1d9cf259918d025836aef257d279f2563fe1925620fe72534ac3624ec187c24c4815c24bff09524bc32c9248544a52474c2ef242a74e02418c6f523efb98523e988ea23d4ba5323a58060238a9c8d2355565b2353b7d12312feb522f448cd22d32f9522cf125622cd2fd52287efb0226b878a2218e3032212a5e5220e8aa621e0bc7021c06e8b2198f11f21701c6821677a512130611f2112506520f3cabf20b6d82820b45b6820b14afe2091029c20895c06208715aa2051b98a1ff8840e1fd606f91fcef5c61fa9b9161f904b671f8166861f72fc451f2b4afe1f1b33c7
  | 7, 6 => 0x2cb128462ca863242c81bcac2c7611272c75f9d82c60eef42c0e8b722c002f4b2bdaea362bb9bea22b93fd502b93415e2b6d142c2b18b8892b08aee72aff1c0f2afbe5a92af942ad2ae6ef722ae357092ae3339f2abf74ef2a8b74442a71ab6e2a6a8d172a68e0fc2a5f79ad2a5af2ea2a51e5a72a4637d52a003bd329fb3a7429f261df29ebfa5729d03e9329bfe79b29b7a5ed297400f8295baef7295682c62948fc092935e7462930a75b292d555f28f2496d28ea4da228e07b2128b7dffc289dd9bf289b697328992b9b285eafc8285080302841347c280d7c8b27f3e92827c003a927ba451d27b55b2627872db926e2372a26b60929269cb46d26541c3f
  | 7, 7 => 0x328aacd0327eac3e326f6bb3323b03b631fd8e6531f3ad7631bc2f0c31a99254316e3c87312efe5b3107d3ae30f7c76230f40e0b30973d17308ead5a30898b5030776917306461c73044b910301c9a442ff9064d2ff39f242ff00c9c2fc216982fa9bd1b2fa0d4092f9ebac62f7c7bea2f68874c2f65357f2f5df3d92f5de1ce2f46327b2f4061782f3d7c162f3209d92f2fa5122ef590472ee627102ed3da532ecf95bd2e7b65df2e7ade792e718fa02e69e7812e56b2672e1f778a2e11824d2dd5e4112dc683c02dba570b2db401b12d9502332d7eac952d51abe22d1f7e8e2d1928f62cfda1512cdf412d2cd5235a2cca49c02cc710002cbfb75d2cb4ce41
  | 7, 8 => 0x370ad98036d40a5d36ae9ee0369528c3368893b636817d76366d6c1536607174363e5dbd362b1d1e36252ae83622fc1e3610efba35db239335d968a535d75d0c35ccf2f835bf514735afbee435a2bf6a358f846f35895b0435835b8135823129357bd9933564cd08355b8e78354c0f9d353ffe893509393735075c923502d30834f7f40134f7707034d1c21a34cc457334c730bd34c3d2c834b3dda734a3b43e34824e4b34789aad3476e8f7347485a63465f32b34647388345d49fb3457b9423423c6ac3403b3df33b3dc6c33addc963384e6b3337098c0335a9b0e3352d12a3345cbff3334948a33102a5c32f6d27b32f614c332e6db9d32d5d48c32c69f34
  | 7, 9 => 0x3de6cc3b3dccbcab3d9964873d82a2f13d7cd7953d6a6db43d5db2783d35d18c3d1bf2473d0ae1263ce6363d3cbc226d3cb7623b3ca233863c7bcf753c6977bf3c5fea2a3c5cd0913c08061b3c05e1c63bfcc4b43bfbc27a3bd23dc43bbf50783bbeecf43b96b56b3b6671ed3b62a3043b27d3a13b22fa393b1437703b119ce33b02a7df3aefec363aea685e3aca73853ac40a993a9d58733a90608a3a446c543a1fbb5339ded2b539bc1c1239b3d94b393c29eb3910511538f9f1d038f7929f3893beba3889bf7238837826387cf53238769a90385fec573849566837d1891637cf236537c80979379b20ad376a4f6937616662374100aa37223166371be021
  | 7, 10 => 0x443331984407c96a4404930443ff470e43f8662a43e12dec43c11da543bdd24743b1fda343a70ae543a4a4f943a00a7f43635c4043546aa6433d91614326ac1e42f9159c42c47c1f42b870d04242dd084222f01b421bfeac4200add241ff453e41f4fcb941da85e541b5c93f4197cdb1417604ab41592d8b41588a44412b79d8412b1b2c410814ab40fe89ed40b7d67f40b04b794092dffa407a2e1f407a1f24406f81eb4015e0403fd2a7f93fc6f07c3fbcee743fb809763fb806e93f9fabee3f9cafd83f85f35b3f6527fd3f36e8fe3f25e83c3f12e7d53ef2c9303eadf8b13e8c184a3e69e9703e51fe3b3e41d5433e4085f23e2a98cc3e1c72803e098a5f
  | 7, 11 => 0x4a04c69849f1948249ef6d06499b524549904f68498b03c6498aeb9049693c0a494880dc49341bd649214ba64920125b4906e25f48e44213488b4d574887d501486b9cc54860e5784860daab485b6782484286784833548e4822b7594819470e480592d24804f0f947e015e447c65c0e479d77aa479295b9478a6e5d47899ae0476d8085473a6d92471c9da146da15bd46d9577146b17d4546b0993046a5aa93469dfacd469151e1465969df46367f27462698db4622f37345f4fb8345bd00e645bc2b3b45b5059c4591ff1b458609ae45661be64561370c45256a4c451c684c450ec178450d58f644e267b5448b584244841ad04474626d4460ada1444fe877
  | 7, 12 => 0x500cce50500b05b35008758d4ffc6ef94fc4320d4fbfe4264f968dac4f6674a34f33ca794f2cf1304f2308104f1775264ebdb7684eabf50f4e83672f4e5a8cf94e54bcf84e4273d64e31041e4e1ca4aa4e197ed74e10be834df2dbf44defa2b84def43ed4debf8d24deb64974dde51224dc1c48f4db293554dae62e54dacb3784d92e82d4d8148084d5733914d5415874d20604a4d10dd8a4cfebf194cdb51174cc3be474c5b7e854c2e2dab4c18d7b74c0010e44bf3646b4bf11e074bef9b8c4bb85a4e4b9c124d4b6d7f204b5a26174b592c874b4480574afcfe734afb034d4aee95694ae809a44ada47614a97a0934a7ae63f4a65adaa4a46619c4a07ce47
  | 7, 13 => 0x55e7a0d655ddc9fa55ce701c55ca845455c913fe55c6fdfb55a847195593c9de558258035558f8b355480301550243ad54e3718854e0433154daeb1f5478803b54617bf954566bc654552b865440af145431b23f53d320e053b016b65385da5853857156537f76e6537c49aa5359b3fb5344c02b532868ae530dd69552fe543752f3abb452f219fd52e9238d52bf5a8352996d67527ff29e5271f78f5270ec6c526f455b5263997c525c7da45226ff28522087b852084b2c52029f2b51e1ba9751a7318a515565325152a00250fc017750f4e59f50aa7fa6509ae356508bf315508168075073a0255072fcc4506f7319506e87d6503e59fb503e3f22502b2a8d
  | 7, 14 => 0x5b8a09e55b850fbb5b56f5935b4f67bf5b45e9a95b2fa0ef5b212d615aef23a75adf5e0b5accf53e5aca5d735ac507985ab8a9c85ab443405a9cf1fb5a8b798f5a7f1c125a7eb2065a757c235a61379f5a5f46385a55be6c5a49b0685a0737485a04a8a159e37c0159dc61f459d2e09259b6abdd59adaf2659a3bc60595d5d22590f36fe590c42ef58fd7ae258fc5c9c58e2186358e0007b58c59bcf589044335878686d5874c9ef58677a08580aba2258039e4a57db40a8579b14895789f01b575aab96574a3c075732b2ed5718f8f75710d0685704e91756ff64a756f3747f56e77f8e56abf8c15679d043563f15aa563a3637563688c456337c8455f82092
  | 7, 15 => 0x60a4ac59608a602b60867eb1607df4f76069953a605c2bfe603fd012602bde886013f4555ff7d54a5ff3e53f5ff0d10e5fdec53c5fae57ee5faaa4325fa2262d5f99ff3c5f8750a85f83829a5f6459b65f2d444b5f0fe0325ef7b5895ef22cfa5ed1d7c75ebaaa545eb355125ead3a775e957f3f5e9121b85e88f3ec5e7bcc6d5e3160295e1f89135de14e8e5dd010335dadbc415d45a2725d42352f5d37922c5d031e865d017f515d0113855d00d2a15cc7a5405cb8336e5cafb8405ca916b25c915dd25c8e47155c8cdcb55c85ed635c7c04cf5c634e8c5c46243c5c4617e25c31f5785c2041cd5bfe6fce5bf22aa55bdb091e5bcd8fcd5bc7dbde5bb9c0fe
  | 7, 16 => 0x66c18c7966af526f6678e4496673126166704cbc664bccff664a2e4d6641a9ce6625159d6610b5e06603f64965da781065d19414659ce0e765759161652273bc651ec6c065039c1564fa6ca064de24d464b7656c64a456506491cba9648f7dd664762c7b6455f22164545b1d64499c766438425e6423c66163e5f3c263c6203c63b1314c6393b88f6377ee7a636d93d4634c3939633cbe4b6339b68e62f7b9d062bc2e5c62b0a607625ced9362387e78623567bb622d0e096204ad4761e4b65861e35eba61c7627361c3c40361bfce0461ac135561a8479b61a590746184f8b4617b8c5a616dfee3615f6d4f6115d84260eb47c360e10ff860d6c19560cbf1bb
  | 7, 17 => 0x6cee2f236ccd374a6cca26066cb455396c93d6026c6248b56c2c7f826c2278c76c0ecbaf6ba70ca76ba21ac26b9ca6a46b66c7086b659f456b5844706b5255246b3af8516afb3f026ac5e7666ac4e77d6ab0f7fc6aab1d2a6aa9d6126a38ec4f6a13ecfc6a04aed269f0d93569cae70769a77bb76991695b69904ec9698f8f776979701a693c630568f045ad68e6a22a68e6746468e0d73468e057d568cf764f68badc8d689eda76688c5c7268832f49686021f6684b7cc668239e6868025c1d67f8c41b67e36ec267c9ecb6679b211f679a9a756793ee466772202d67712c076767de4a675ebea567598af76742a7d36739e71167237ec96722ad00670425a9
  | 7, 18 => 0x743129e87412504373e4b94e73d1a16f73bc68da73b1119373a59f567399b810736e18dc735a14bc73499444731b148272c7289e72bbb5e372ba3b11729b2e07727457f0726be43a722f623071ece1b871ebea7c71d3a02871cea4c971c5b78b71afb552718115c871707d1071541dde713fbafa70f3945670e8ab9670e3dc6970cd5ae470cc7a7070be612170b8224f7096c46c70670cc4705526b0701e6db0700eb7ac7005dc266fc2e2136fb6df7f6f83a1ae6f1f7e7a6eec8df16edf7c9c6edb83966ed9b1a16ec86ec46e7696f56e73d1506e6656486e550da16e4253e66e1562e76e0cd92a6df1abd96daa670e6d7663b46d484e9c6d074e006d043ea9
  | 7, 19 => 0x79d4dbf379c57317797b37ee7971736579638980792986907924bd24790a2cfd78ebe05e78e3fc5478db4aa8789e7b0c789de8b67887bc0378684e627862d689785ddb12784354eb780fcefc780cde3877f8147577c666a777b433c877b067957775c56f7759b22277496a0977371b3b7728366e7726401476fe0e0e76f54e9076e3013076daa0f076d0c1e376c4236e76bbf7e376a6eed27693552d76883f0f7669dadc765f42f5764ee39e762f537e75e8794b75acfccc7594ffd275923e31758498ca757b653c7579e84875116e9d74fde93274dfc8f774d9759b74cf8b9874ce106174aff63974a4b1d87484cbd37480d24774730a65745ecf4774381a62
  | 7, 20 => 0x7fd996ed7f9d1abc7f7cb5047f6c93bd7f4a638f7f4922517f3b5f437f34c9357f348d087f2d59fd7f2ae24b7ef423fe7ea9206f7e9c6f877e975b557e9642097e5eb0787e4c27237e37c5be7e151cff7df47ec27ded892e7dc536867dbe7f337daf3cfa7d9bc09f7d6e9ad67d5e75387d50fe477d3b55137d347ede7d15484b7cf70da37cd3ad777ca027e27c94b3e67c85f1297c6155ae7c512eb17c49fce47c34289a7bc642077baf134d7bac4d1a7b73cc8f7b6d00a97b5f89e47b4e81d47b3657e27b31e98a7b228ff77af50a0b7acf03a87ace8c8c7ab4c0b07a9eb29b7a911e957a8570c37a8096417a681aaa7a5716df79f5989b79ef6f1079e9aa45
  | 7, 21 => 0x86ac3b688690f515865f7def864ebeb886453eb9864345b3861a5c81860c2be685f604e385da8f0985940efa85721f6a854e526085469580854535db8521cc8f850b7e6185061c8184f3169584c0f15084b1beab84a52c198475a3bb8443902d841e33b984184761840e281583d005738394a9d4838cae8a8342e14583354db1831877cb8317cac38302b3d682b8f40382b0af5c82af42b582a62e818236f38f81ebd31981cc6ff281b0dfc681957b358168451381342b6c813346f9810ceb7780e5759f80de33ee80ceed00809c250d8098e9c98077f7198072e1618062e6c0803de5b180383f3b80355c7f8032d812803070bd8019ed818015343d7fda735e
  | 7, 22 => 0x8c2b51278c11aca98bd6858c8baeeecc8ba3db628b996d7d8b90331e8b74d89a8b6d2c9d8b6c2f858b6a2f168b65d4c28b2d69678b226ac38ae090458addff2e8ab862ad8ab3f6248aa613068a7024788a22a43e8a09536a89fb74e689f158f189e1768e89dea0d689dd480289da051e89c7447a89bf68078998ffc9898c341e8923835e89228a1c891c294589148cd389088c7388ddb23a88cb8f6e88bf987188b5d37e8875e2ba887021cd8856635b88522a648833f551882473f28820d241880e5c5387f3d1ba87eb04ca87c93d7087b0c242879eb20c8784b968878389bf87693cd5874a584a87415c5b871af48786d960d486d5be9386c7cca486c36049
  | 7, 23 => 0x9218580292114cbe920ce6fa91d7069f91d39d7891b813ea91a696119176a9b4914f85ce9132eb82911fadd990f6a7ae90d3787b90d09c8490cf140290aebad9909436919073d5f29051e74490255eed9017451e8ff7c7b28ff73fd78ff6a4168fb8a01f8fa3c7cc8f8f0fa98f7c209f8f5934768f4ddcde8f088a868ef1cae28eebbd0c8ed3aa658ecc8e8d8ec2fecb8eb577b18e902fad8e81080f8e6bcf7a8e68f6f78e6302838e342a048e29d7d78e1bc87c8e1acb648e061dae8decc4d98db9dec48d9ceb668d8425078d7aed198d544de38d3e1d918d27264f8cea63e38ce0542b8ccad26d8cbd4dfd8cb5433f8c9dbddd8c839dfd8c5862d58c3afb68
  | 7, 24 => 0x9781008d977147d6975cb90a974f6ef4974e7f59974a5a399738228a972edb40971251349709d55196fce5c696d72ef996d5e84596d0132196b9c1519677bd2a96774831964c72dd964369b996305e1096219e2095ff77d895feb81b95d6492b95c7433b95a8d53d95667b22954d6df6954c91e4954c1bfa954a07bc95481594951f691794eb139f94e8795694d3183a94c0d291949fe68f9495ca3e9492ddb29487229194776b3e944f22cb944c9b33942b3d529414faaa9412f020940b2572940290c993d56e6b93a75ff6939cf21193384e8a931fabef92fb6e8992c8c63892c0282792aa062e928daf19928215f692646ea3923924e792321aa0922628d2
  | 7, 25 => 0x9cd9a6239cd5fbe69ccd76fd9cc980859cc2af719cb6f8979ca6bdbc9c926e6c9c8ac0209c6d66999c3461a49c14133a9bd293199ba51c609ba136599b9f2e369b65def89b3b93bf9b2dce579b1d4b609b0e75849b0132a19afcb27c9adbbfc79adaaa209ac49aaf9abcc3e89a8c0cee9a77589c9a7054c29a67f3379a5e5fd59a4707359a43ff869a399e549a1dcd2a9a0819a49a05b94e99df0d279972845b9965035f9946de10993b856d9936140f9922047599016ebb98f5fe4c98d4211898ccdef998c6cc9598b1f23e98a5c81798a20661988d8ad69885625f985e3987985daf729828493197fd6b5a97fc608297d96b0b97d907a69797f61597941ecf
  | 7, 26 => 0xa14856ffa120cac5a116a24ca1146739a10eac17a104f34fa101dc92a0e18795a0cf62bea0a58af5a09f4f5ea093d74aa08dc0bca06bbb55a06a0ba9a04acc1ea03d49b5a00de0059ff24c6b9fa9c7779fa3366c9f9d3cf39f9c55b69f95d28a9f67cab99f5ca1a29f5c29a69f56ae149f52f3889f2309dc9f14d9419f0c24059ef8740c9eaa2e639ea71ba19e98654a9e87e4d29e80f06c9e7b41be9e7b2b3d9e7accc59e60f45a9e4ff7719e4fd2389e4c9bd29e3660239e33d4ec9e102b189e0e12bd9dfb40999dfa06719deb9d439de491ff9dd97e959dcf7e389dc5ba499d5a891c9d4e037f9d3f16bb9d3df8079d14bd429cee05e09ce83a339ce503cd
  | 7, 27 => 0xa76b4f4da7635bf8a75d1072a74fa659a7352dc1a7070867a7049295a6fe92bfa6e010fba6cd0fefa6b44e4fa6a6d81aa6964205a6839a74a6768364a64f8bf5a6375980a61d02e8a5ef34eaa5ef21d7a5d302cca5b52466a5a8e495a596fabaa57dc04fa53f8738a51841d6a4f18a74a4d4300ea4c9831da4c25a2da4b7b929a44994bba43fb11da4234630a3f6f2dea3b74bbea3a86329a3a12717a3695b2ea35de210a33be304a31efd93a30f535aa304b735a2f4105ba2f38e3ea2ae0e02a2a37050a26fa34ca241a4fda22151bea21667e8a1f4e361a1e7ef97a1e53f60a1d908d0a1c1955da1b60c82a19df1b1a19ac5dda18ed7a9a1748fb8a15def42
  | 7, 28 => 0xae154287adf473f8adf126b1addc392fad7b17e1ad444677ad404c73ad39b888ad1c2228acebc603acd4081baccd8003acb391a9aca5b365ac8550d0ac75ed0fac5f7abbac584a90ac3db7aeac203c81ac1f45ccac0f0be6ac0c2072abf9e0bdabe218e6abc0560dab94a992ab5c4399ab49c28aaaf7e2b6aaf36980aadb6b4aaa6baa8baa61b361aa4f8b80aa452991aa098c2da9d8e4dca9d49067a9c34916a9925c3da9744f92a9536d8da946f7e0a93d4833a927f774a917ebcda8d2e752a8a83ea4a89cc5c6a89c906ba862bd1da84a90f6a84135a5a8270f6ba7ff4628a7f5defaa7db6d6fa7d16140a7bd09cda78c14eea78974f5a778c454a7778458
  | 7, 29 => 0xb34d471eb30da49db2f35618b2e7a811b2a50143b29c2681b299699db28cc84eb2879f27b275c1e6b274a0a9b23ccd8fb2069b61b205eb6eb1e9f931b1e34f28b1cb87d8b1a2b464b177d426b1514e89b14cd742b13f9c81b1200722b11d72d4b10b2aa9b1074598b0f2bd70b0d3591ab0c54efab0bd8805b09ec20db09594e4b086c2b3b084e60eb05b9922b044ba39b03e1077b03b1c5fb02c79c3afdef203afcc052dafcba01eafb5dacfafa392a4af7e5c2daf6bc115af5e3befaf34046daf2bc6ccaf22a460aedd696eaedbeef0aea45c1eae7a07f8ae6f3a04ae561b51ae553f3fae535e08ae52b517ae49084eae3eb5b2ae3e4430ae1b29aeae16ce58
  | 7, 30 => 0xb82ebfcdb80431b8b802dc33b7fde8c8b7dd1192b7aae3cab7a8f6efb7a1fa73b791368db777de39b749d50ab7491c53b73cd9f4b73c8f19b72f4b60b7012f7eb6fea666b6efceefb6e02c80b6de244bb6d82b93b6c4937ab6b24b4fb6af85aab6a87589b68e478ab6837379b67a79c0b654b981b646a562b63e8ff7b6358400b619a837b6041174b5fc08cbb5e1844eb5df9bc7b5bff405b5ba85f3b5902909b554613eb54c23f5b52709b3b4b63368b4ae3bd5b4a9406db4a6af12b4840d22b47971a3b448d8a7b4413e80b4367bb2b4265a72b40d7194b40748eeb40101a2b3fa7eaeb3dd75d3b3c9c30bb3c24a54b3aebd22b3801771b35f22cfb34d5dec
  | 7, 31 => 0xbd569d44bd472875bd4686eebd2ef048bd16353ebd104ecdbcf22e92bcd904bbbcb71773bc885194bc878051bc4e049dbc43a405bc356830bc1d1430bc193075bbfb3c7abbecc5edbbe6e79bbbe153b0bbcd479fbbb190d4bbabd414bb7b7f1abb6714abbb35131dbb0c8070baecf050babcde94ba8d534eba8b23bbba5539c2ba506113ba47a138ba11faf3ba0bd188b9f8020cb9f6f76eb9eab6c7b9e2080ab9df4bd4b9cec865b9b4923ab9a82248b985498cb96455b7b94d0b18b94491b5b9432115b9238bb6b91f90c3b8fa157bb8f64204b8dee00bb8b97ddfb8b4e843b8b4c543b8997bc3b88ec8b7b881a6f5b87a7005b8673d77b85f5b6fb84a6a1d
  | 7, 32 => 0xc44dd057c43bc065c43040dac3f04a81c3d46081c3d12e09c38ef54bc35bf766c35a0575c3566e41c329ee6ec3101f35c2d646a3c2d26848c29ee904c270f9c4c26e9b1ec26d2bcec22b236ac2239a29c211f584c20e6d91c2023a04c1b11d10c16eae9ec16d5ad3c124aa0ac11499b9c10c93d2c10adb92c10593c9c0f75b3dc0ed612bc0ccd4c9c0c3705dc0aa5d7fc0a94172c09e976cc0922250c08bbe84c088584ac062bd7dc0324461c005c2cebfe09626bfd01377bfb0bb14bf91d76dbf8928b0bf851e63bf41d430bf1f539ebf1361a9bee3277ebedbb027bea0c900be8131b7be04d134bdfad6fbbde751e3bdda3c2bbdb59ca2bda4791fbd5d74a2
  | 7, 33 => 0xcbc58018cba4d3dccb67b8dccb5c48ffcb2bf6d1cadbe063cabe2c2bca64c452ca618691ca1562e3c9fb10a3c9f8ee7ac9f8c986c9d7584dc9c45eccc93615f1c930a359c92b194cc8d25efbc8b2c17ac88a5cb4c8870988c87d6749c87c4895c8488e32c825829cc8144c74c8122111c8084020c7d0da35c7b9162ac7b58e37c79e44c6c722c4afc71fc81ac7147b79c708d5a6c6e03561c6a8a7a4c69e7be3c69e7530c68e1c8cc673f56fc66f499fc5ea2390c5d895c7c5d0e4cec5cde024c5c2adb8c5bc2214c576dcfac532c1fdc52e1fb3c52396fcc4e8f4d6c4cf5180c4cc83fec4c8bfc2c4c7c2aac4bff0edc4775350c46975e9c464adb7c45b15b3
  | 7, 34 => 0xd1cce4d6d1c7e360d16ca0bed157f4ded130e37ad11b5573d10ff778d10b898ed0db5dfbd0d31777d09133f1d0884855d06fa9abd0331c19d008a737cfffa44ecff5abb6cfed907acfcd4ffccfa91bc4cf777e6ccf73c5f6cf475077cf3898fdcf249d9aced5c5e4ce924676ce43ae61ce4004d0ce317d5ace2cc21ccdeda824cde1c0decde026eecdd100f8cdc6324ccdc18071cdb621aacdaffc61cd919d12cd66b897cd65b544cd43a08ecd43454dcd41d03dcd258cd1cd1a5a65cd155d52cce6e03eccc52a17ccbc92c1ccae134bcca752fccc8d825fcc67d89bcc5e9a47cc42fc48cc3af3b9cc2a050dcc25c430cbf262ddcbec3972cbdf3f38cbc8b130
  | 7, 35 => 0xd714f781d71460e3d6e71251d6cee990d6be49fdd69eb6ddd69761b5d687bc3ad6827ea1d64732f5d63c3d72d631ba0ed5fe0fffd5e8a824d5d51448d5c7416cd5b41e40d5b0b094d555a79ed553001fd5443201d5220327d5207e7ed4fcc97ed4f57348d4f171c4d4f0f799d4e7b833d4dfb9a3d4b4dca9d48bc77fd44d6103d428f487d40a27d4d40806fed3ec676dd3eac63ed3d3e2c2d3c51035d3af67b4d3ace227d3a8e0f7d39eec29d3953179d388e184d35f5289d35d4250d3488b73d338bdb8d32f7b65d3162c9fd30d86afd30a59ccd2d775c0d2b37aa2d28582d1d283a37ed271ba71d25533f1d24ac501d24558f5d21d77dcd20dda81d202c2d6
  | 7, 36 => 0xdd7218a5dd612e8fdd3c35dfdd10cae8dd085d41dd076004dcfc86ebdcf8f7dcdcd300c9dc8e32f7dc4c4f22dc15be7adc13b6afdc0b8b92dc06615adbf60804dbe31450dbd8a66bdbd32fe2dbb5b57bdba270bddb82db35db7c6105db4ac3addad3c4a1dabfe321dabcacbbda803c01da753f05da6a175ada61dd2cda5ad8a3da4f6143da38f223da3091dfda1a3f7eda1242a2da067d68da000898d9c9b650d95b6233d93d87e6d916e5cfd90cbf9dd90ac85cd90a3805d8ed43cdd8d69c0bd8af5abbd88137bcd82c09d5d82762e5d825c4b2d81b11ffd8114742d808765ed8006828d7ae3c91d7ad4458d7899138d76de780d75e8d0fd734ab98d71bb645
  | 7, 37 => 0xe493e28ce48f5f95e46fd774e45fffa1e44a5e60e4444a7fe43961bfe3dc5505e3af3956e38d9811e3764d97e36ea3a8e35ee4dde3412cc1e338c80fe313983ce31177c2e3026abbe2fca84be2dcb27ae2d0f16ee2c0314fe2b7708de2a3a791e283c095e2785dd5e26d9beee26cf4ece25821fce233c6a7e221226ae217c7c4e2178fcee214348de1f74cd8e1e6badae1df179be1c1c407e173acfee162ef24e1410c7ae10fd572e0addcd6e07f22d5e04c5b18e02e7baadfec8c63dfd37b9ddfb96348dfb60fc2dfa7293edf986d64df249b16df138139dee0cbf0de62c61ade392261de2e2f83de1592c3ddda770fdda6c4c1dd9abc98dd8000abdd7d567f
  | 7, 38 => 0xeb406b8feb222eefeb171cd0eadd617eead47602eacdb883eab44034eaa78c21ea8b3a97ea6b44e9ea6043fdea51b237ea50b532ea28cd83e9fa5532e9eb6b25e9e40b56e9e08265e9d791d3e9a4ea40e9a04d5ee9785706e94bd022e93d90ece93b0ce9e935373ae9060583e8dba282e8cf8ba4e8bab8e2e8a202a5e84c21e0e847af82e7e40de4e7deeac6e7bb3fc4e78ea7e2e78ddb80e75621b1e7356f77e72b167be7253829e71705cde6f8fa3fe6e90b15e6e489dbe6cd35a2e6b6f618e6b6811fe67c845ee673c6dde662e1e2e6318b73e617dec7e5ebe430e5b41e25e5ab442ae574ad8ee56fc06ae542f83be541dd61e50cd6afe50bc1f0e5006b7b
  | 7, 39 => 0xf08d501ff07e7981f07d827df025679cf01da4dcefe88738efaeb364efa76438efa703a7ef9c7a69ef9bda90ef901e62ef8b2bfcef7db586ef57b8faef3e65bdef2e9b0fef2c4c96ef20880feefd0343eebccb9beea6ee61eea09446ee985603ee28865dee12c54dedfd30f9edf9a4f4edf34286edef68c4ede6a26eeddbee4dedd626ecedc10f6ced8d83bded7b3b92ed55af8bed4390dded436a03ed2d3eceed105b43ecf6989eecdc901decb18e52ec7aa01eec7a3cb9ec64835cec489e51ec20b13cec127ce9ec0e5227ec01c0ebebee9edfebdce7faebd12393ebbeff6debb7ac4eeb9e1ad9eb9304d6eb910e6ceb8c4128eb676dd0eb5c844eeb4e489f
  | 7, 40 => 0xf4e858c3f4e61d0ef4e153c6f4c296b8f4b303e2f4b2c32cf4a423e9f483fd22f469dc77f4519ffff42bd9dcf42435d0f41c0488f3de57a4f3a77070f396896af37d4792f3799035f367d1f7f3645dbff313ec44f30f2ac3f2fe5873f2f600f9f2d802c3f2d5b052f2ceabc8f2c6f385f2857f5ef281fc11f280ddebf2640f8ef24e026ef24d3caef23004eef2215d5ff21bf636f205c88bf1f9d698f1f149a6f1d27860f1af66a1f19a05f2f195bf85f18638e0f1784439f165d328f153a027f147f2cff146f1e2f1411580f1249f18f11de759f1195156f115b5b9f11123b9f10e9bacf0eedc19f0e4d49bf0d31038f0c9bd44f0be3d76f0baa43ff0a4ef4b
  | 7, 41 => 0xfa1882cdf9d8abb5f9a363a4f995f4e2f9874675f97c8121f9745501f96b12aaf9644be4f963b424f95ce20ff8ffd0fff8fbfd03f8dbc959f8cfeda0f8acd0e2f8974ba9f874971ff85c348af843ccbef82e5cddf82ca004f82530ccf821a1bdf81b90aef81aa65df816fdacf8037aa5f7f5e242f7f54a0af7a938e5f7a0f73ef7932f5cf7813a1af7717167f768559bf75b3d8ef71fe39bf6fb34a4f6f4507cf6b5bc52f6a1f2b5f68e4a3df686c192f68603daf65218f3f635a2a4f6282c14f61a9be7f61649e1f5e40d98f5dfe1ccf5dfbba1f5cb8446f5b26d59f57ec026f5471d38f541ce0bf5373f08f51f298df517e2e5f50249ebf4fa1d32f4ec0131
  | 7, 42 => 0xffff0634ffbfa373ffb3f673ff86098aff837588ff640b3dff4da10aff46578cff3d1588ff161e19ff123350ff0402b5fee73185fedd3cb7fe82066dfe7e7e7afe770e46fe6c20c9fe547aa8fe3e6c4ffe305f9ffe24198cfe035530fdf58d4efdeaed64fddd6bbcfdcabf0bfdcab952fdb3f8dffd9d02e8fd6830b1fd676c26fd530bbbfd3ce5b2fd198803fd0b9f82fcef67f9fcb525fdfc68845efc0689a7fbc1bc8dfbb1e519fb92bdb9fb88fb78fb810b30fb7e0009fb5f127cfb50f6a5fb3e6e67fb2e4632fb01dd07fab766defa882781fa6aefcffa56b6befa338982fa2b1dc8fa25ad8bfa1a47aa
  | 8, 0 => 0x133606d9131d3b5412ccf87012c7ac7e12b5374512a036a6128177ed126ac74e12374acd11f546a611f4d1ad11c9fc59117fcfcb116093e11106cdc710eee49c10dfc44d108a8de8106602d20f88aeee0ed133ec0e9d356b0de1f81f0db6ae630d95e17e0d4c5b2b0d359d660cc838990c4e26000b15b6280ad6bdf20a5133e10a4a180909efeca5092808eb0907828d08cb2a3508bba70d083ad7790801277907a3890607540f08072164de0716f6f906940e5505c078cc05a02dba056ee26d0544cdf604be9b5d0499b2c1044918ea0426a54103edab4903e572760346c6ec02c7e1c60253480f020fff7e01dd076b01c0cf2f019bcd0d0132a60a002f4827
  | 8, 1 => 0x292c0d9728a5bcb4280d857f27f3768b27a4a97826c74c06259565192563fe1924f1d90e24bad1af241a19e7240356ad2358f6eb2238b79e21f40ce021d460ea21b4474221a9023c20bd10b4204508b51e21c84f1dbf2e791da0f8bb1d42c60e1d0c61251c91f0b51c8d2d2f1c7f660e1c4cec3a1c1160c61b2750f31ae554351ada2b1e1a52295d1a51558f1a3039c419edd2a919b15e68196926bf194eea6e194d07b41917953718ed5c0818b98c20189246be186b8f5c18572f9f180f157b18097fbf1773f9151742223f1723715416c885cc169ad4dc167ebc1d159b56a614f312d4147ef837147be17a147387c8144456111439cce4141f8fdd140ddc32
  | 8, 2 => 0x42de0743425dbedd4167ad0c414037343ff1a89f3fd89f2f3fd242ec3f643da43d9cd9ed3d41059b3c05e1c63b8c25f93b6b92a33b0612303a9cdd1a3889bf72387f886f3860df7e380b1a5e37fc88ca376a4f6936fa74a836aa1577368f6cac368a09ec35db239335a8333935895b0433ac494933833edf335a9b0e33549545331f83ef32db8bcc32c96d1e32c6a5cf327eb8fa3265f7993263f9b83255b50f31b30d7c315f0dca3116eaad30797d6f300d39e92ff1212a2f474c872f1583e82ea7d59d2e0528a32d6782ad2cbd25fd2c9d909e2c8995d12c7046ec2c33b3742baa033f2aa950482a9cb8fe2a5066c52a339e2929bc3f2e2990644b296eb02d
  | 8, 3 => 0x5b7badac5a910ab55a44828158bcfd2356cdce4e56a65876567ab1f4567057c4563d6c9d563a36375619d07f55fdc57d55e7a0d655da71805516b86d5514da2a54bb116253fc1e26538ed0be5325690852d41b9452b2351451bfab7251a2f1b551529dc4512e3a105123e01950c1bb7d50ba5f8b509f8ca35072fcc44f85907a4f4e6d214f1c75a54f01e97c4ed13bb34d2e4be94cae6cf64c8d80f44c50a0f34be20cd84bba97004b0d46544a93910d4a258bc54a0c99e049e5240849c137dd4937a4af48e4421348be36e9482cc71147e562174749554c46d9577146a9804d465969df4541e848452bb7f644aae862440fed9243cb0728438a0115436b49e5
  | 8, 4 => 0x71801e447082196870227bd6700149d46f36b6b86ee55b736ea16f056e7be1ef6dad8e6a6d42739e6ce0bd3b6cd46e566c96dad26bfb0bf96bf2d3266bee9c076be3cd786b3d020a6afb3f026ad542766a75398c6a314b076a20792e6a0e5a806999900369904ec9690b8184690b0d3968f8c50e68c0f37f6874221a685bd80f679e3ab867360e8c67108e526640f86d6608c413655e0be1655be55d64ede01564d6e24c64bb1a68644d15206438425e63e020e462a89ff761696dac6131850560c081b760bf4dc960965ffb608a602b60364b425fb6eb3b5eec2d245ebd6c475e9121b85e6214035e4e7aea5dfdbd4f5c6c86d75c0fa18f5bf8a09c5b8a9b54
  | 8, 5 => 0x87a846248726336286c3604986bb27768646d6de861a5c8185db428985cf5b4385b3ccb185a3bc0f859d96c685823cea857f3777851ab282849badb084135e9583b6b8fb83b31a7d836a9b7e8319913682fc9636824f20f6816c4ed8813745fe8124f5e7810644fc80d29a3980067e947ed5e67c7e2a903d7dd7bdf57db0481d7d57e2b57c1b05047b84bff87b7c8fb07b4367897ac3e1087ac297f57a5ac6337a076bf279ff8fe979fc07f67985c097795af53878e4f5a278d7caf178ba6f2e772f6e9576cf8eee76b73a4776abcfae7663a7c6764401fc75a33707751d0c7d74e1c74f749a204b742c1b037414985b73f742fa739f2b397278be2071cfa26f
  | 8, 6 => 0x9dd97e959d717a869cee05e09c4dfd449c31e4e49c26fc249bed4a379bce994c9b4c7f429b0132a19a8d182a9a80d3c499d4553f999e3acc991cda3d98fd6fd798a7fe439839f57d979476b8977c745d97181da9960bbbd995f9626495cb9afe95a70165958aec45956af0e49542aab194ea2150948431fc9452b81d928a05769242763791ffdd0791eda2fd917f8e9791505196913e368f903af60b8faa1b9f8f95124e8f0950aa8ed4acb68eabe4628ea1b5b78e3118c78dbf9f568d29a2818d0214918cea63e38cac4f718ca877188c9dbddd8c5ba5cf8c27a7848b9a7c8c8b3625d88b1d15ca8ac1d3288969c355895dd9a188c8f86088c3fb858875e2ba
  | 8, 7 => 0xb1838f47b158ad0fb14a7c74b141b29ab0bd8805b084e60eb049ceefb0316723afe37ca7ae745bf7ae739e3fae6ff2a8ae08364cadb8d1c0ada97aa9ac719787ab768fc9ab7128a0ab2b8525aaea7c7eaadb6b4aaabb0592aa7319c3a9e770fda99d0106a96bd003a9536d8da92e1f67a906a98fa8fdcabba8fc3611a8dc75baa7de7870a77db8c7a7787976a6ea9da8a660e085a5dd0329a5cf6f23a5c3c151a57263d1a558841ea54e664ba549f6c7a52b97c7a4c9dd97a4c92733a467d71ea3dc3944a3d3d878a3bebdf8a304b735a26835d3a203df1fa1d1a5bba184c90da156df12a08ce91fa039bc459f2309dc9ee8568d9e05792c9df24a1a9ddb52d8
  | 8, 8 => 0xc9123a57c90dcec6c88323f1c87c4895c7fd48dcc7abb727c77d5d96c66c1ee5c6579413c638f60bc58557c3c5825014c5742e9cc5547d17c52d073fc3e57ed0c3827a75c33bcbb0c1ad5ec7c18ac36bc169a7a0c08ae272c088584ac026c9e4c02126d4c016ba9bbfde371dbfd6d0e9bf75efa6be769f18bdc06684bd95ab3dbd880469bd4e9e51bd15572dbc64b401bbed0b67bb553d6fbb359065bab4727aba53eca2ba2b822db9fc0058b9a45e1db981579cb93140c9b8db3bf4b8b93da7b800f691b7acf0edb7794bf6b750509fb6b375dab535655eb51da5ecb41a71fab3f4240cb3ef6d88b3c7f7b0b399a266b35ff266b34cace1b2061d32b1f1f8ae
  | 8, 9 => 0xe27df1c3e23f800ce2182b15e1f09bdde1edd638e0b0bd65e07b3ab3e042b81ddffd34ddde2570bcddf5fcc6ddda770fddce86eeddb2f137ddae2572dd44ebefdc497b37dbe0235adae1e332dabcacbbda1ba67fda067d68d99ad6ebd963f390d87e9d01d80bd091d7cf11d9d7c3a15ed7a6873cd79dcb49d6d37c15d69e5019d676da41d6494dafd6363344d544585fd4034cd6d3f99519d3f12e28d3ba0645d358ca24d304bc80d2c7c583d23eabb7d175aa0ed15b5376d118e234d111535acff609b7cf54f589ceb7c1d8ce904c00ce16f6e3cdef810bcddc3d11cd79adfbcacb121cca965058ca94fea2ca93785dca5896e9c98e47ffc972257ac92fe007
  | 8, 10 => 0xfbadfa39fb1f7172fab21684f98cef47f96b12aaf8ec2452f8350b36f8037aa5f7a272fef6b00b97f6a010b9f63e7977f5b49804f4ed8e48f4da989ff4c886ecf46969daf4643038f3c7c4c5f36e4cfcf2894adcf2084b3af1dccc71f1cc6d1af1af9c79f198da04f071128bf029aa86efb5a3deef2e9b0feeb98278ee18b783edacebaced71f1d3ed6973f8ed070007ed03ec8bece124ddecc677f9ec9f0221ec663512ec4ae460ec35abcbebe13684eb7d2b56eb406b8feac36ef1ea5d0618e9e3dfc4e8f3ed30e884d77ce78c552be72b167be71fa43ee6c3db03e5685c65e5563db7e50d18f3e4ee680be45de151e4386609e3a3bb46e337d007e286305d
  | 8, 11 => 0xfffdfc59fff32d37ff8bb191ff89d50dff652815ff257e59ff123350ff0a3806fe5a0e72fe09dc14fdf7bd66fd1304b1fc4e4806fc453af5fc19ae89
  | 9, 0 => 0xfe971ab2f9554771f92dd199eab44034e5f2c308d43a869fc68acfd0c43bc065c0a94172c02871deb40748eeb158ad0fa4234630a0e187959437159c8ff96af68f8b65ae77cbd18269904ec962a89ff75dbd098844efaef6448b58423d084ce73ba453601957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x952545f654782546510095255401947825495254
  | 5, 0 => 0xa1061186715f66776675015d90de6919e9819a5695a1980a9959dfa95138a66593adfc5f57e779f713656760117dc0e0705e0be98966567a45e0bd7d07ceb4cd7d950989ac618097e1784d959391297d
  | 5, 1 => 0x9cdf55f8665addd9402da15e182a550208c9525019dfb072543ac119452a5f6541d45e5f674a60530b40818614128cf12a564fe5019ceb03a0100654178c795656890677c0660bc889ca5507dde161df
  | 5, 2 => 0x400585f5ef955384fe6b04505a157ea64800de550225112a021286119866162565f538958ec33c08a0d6f128cf9568486e5080458276539529807e019453e1844d5f61a965f11d66b88867a6c5804656
  | 5, 3 => 0x3a760381c7bc05940e6014612205e9584d9517e3b2505f686532889501c5f81176a549417d5f6704d654015691d65577e238ae673a4465f53fa1d7d135f98666e4dc673d85e0bc6174e5477a2294d69
  | 5, 4 => 0x44370bdde59e545fa555f405944661d57d179e8199d79566a86a1a3b05833cfe5f5dc4e0ec0de02638758049d5f69b7757d179e71353e5f5d67d9f03b219a62989b9db7e0619b5f594d67398ec4f82d
  | 5, 5 => 0x255416502200e4fd43
  | 6, 0 => 0x3297d398f623937161354fe8e04682298f55f4da4b0053d854aa53d184467cc54221ca408262b56b19e383ad8c5f45f4ad68398460203e2b11f8b0ba3ae59414e95f8a41d4055a6a1a498e1d4c75f57d
  | 6, 1 => 0x297d1869a014dd31d434f46116cd60158f358674fcf67b005215ee514cf49ceb63c05668eb2ad24a4cea0f808038053ac0702169010df2226694d7d3b07c13137a581faa8ab09206882112800594584
  | 6, 2 => 0x5fa60a2467260082b53903e02518dd964532e13f5f8db5f84d5b2585fa7f2d46712a93a09e4014eb77a624e64e478a05197e414675f63d2716b014c18bc194dd3e01d8d3793a5a4e40293ea440017d37
  | 6, 3 => 0xc58689ca2969fd1781c5f61d3d97e132291f12f274535719a31c3e0f847092534b03688089a885e4cd6b4093f268d73b0e84b17e4f80a008750de3a3da94199695f57d3997d82e8085c8853c082b13b
  | 6, 4 => 0x4f97d0088c9914b54a7e184dd19c8b3897e040e78f89b02e6633c663adf437831079ed1152a020ec5f92c638dd8cc465f4b94182d384058b4663b0ec14c255f5de54ceb59d7d248e1798fb180cf1503e
  | 6, 5 => 0x4de6ca957d515d563c7f5f46147cda1798e0228219e1889986490671157e8f44a59d7e0717d4a8ec02ce918102220d684c8238d6b53e51135672521e5dd3f0417e626023629e179672114419e5602127
  | 6, 6 => 0x5fa7d0040a814497b5325348d9ee4e4dc600b64f5f8051745399aa226a36a344d180dd14ce1016530040a0201c4c5de3a84712c0d21808021029e0053b058014460713b19a5607967a2c870145e03558
  | 6, 7 => 0x21462280783d3712c880226f16c67071675183e4dcaa0ca5319c874fc0527001015022205319c31944013597e9e8495f8953b1671780589e9d7aa579585e2d53d9143f0226c0965b5f56b984fe90c1e
  | 6, 8 => 0x119eb386286100ea384c2694e384085f93f124888e6154f87f01c541852f47e4d01d3b0229737ca294cd692cf56317d2213b860198840b3940359e2a1603e280eb0216912a8a01c0f209373ad27979d2
  | 6, 9 => 0x5ac4919c003757d60d7e6acf94f885134e709008a80362557d29d691188b4c404398045f80a5f4588ba34201690417e275372981f5f8929a1895f8491604b4fe4a4c93f16d012697e5f53716c110f83e
  | 6, 10 => 0x5675217e3fe8f160589185e9597d2058a5f4e74dd86a405307d3e998050144c858374c9642b17d14ead3590234c9d80a4833e2c5f8ab0116b02d7e29c4a8c8a10217ea5008184f62f13b014674e9de
  | 6, 11 => 0x384110dcc703aa450d8a5157e4d8067793a60c4c5f42d3b1f34fd7d0214514cf535e709445441405199019084d19ce7008311ed7e01c4a006a632a53070de5f4882896a5f40759d3c1289d8194f1d625
  | 6, 12 => 0x4b17d638472b03ea257e14d590146e3b268005ee63ce93590163e12a681d5f85389ce78a06001256415a23744a178050d94601d6c974e73aa4432e6639e2fa046717d44a59675b27ca084a33c660d4e5
  | 6, 13 => 0x5f45b948f6944673ac58964ec5f57d020d501ca411a5f82d373ae0e57005135fe8400737e4c4fc25134d811c054fd890fa591f04c8a57e184af49d355d2009dc8732a5b5f8da415ff01567556203d986
  | 6, 14 => 0x4da4789cac4fe2d5fa566b9444b0db3ad69876931317e038885f8674fceb220dda72653d95a5acb24e9f25f5564fce639ce406624ab1020e0054fc67118a62d57e18cb501ce57d17d394ec0d81051405
  | 6, 15 => 0x4b11f5f678270cf53944902370281b14e3f0c4670227e500b881e31870d6964e8000ff21e8c0157d015d511d7d4f4830213a1744aa08373b00b02a26750341f2092e1370f8eb79a0253408020065a673
  | 6, 16 => 0x5a66c5f4055f4884f5049453e01066210d74bc3ea7ce69b0e14042419d3f4f16c02106a348802024aac085fa669dded1d406a564e33c84038dd5cc08385af004ad5f97d004cf1307e8317d669360457d
  | 6, 17 => 0xa2808221e54fd2b4f8de5a005aaa9c78e5d3494662a3b15008861f1020d188406688cb9bcaf8d40539e822089d5f8115f8e77d00e5daa3270043749d2aca71500756a715ae3c0389280805014f619d3e
  | 6, 18 => 0x1006630861413c07a595f9241340289a309454f298ff778cf07c4796805072900148712d5847e5c78a1f0c49d19d3b181ea9e56b4ee491fc456393f1d4ec5fa8e040a41857d5d46617a945f8d601614
  | 6, 19 => 0x998050f81149e954fe28208c9414ec546150f80560c0420a634f8102d6033d408414081b137a9d7e9583e610ec23475836ae34cd2aa0258a8e116cea5f62e86d613b14621075015320b4057496702808
  | 6, 20 => 0x5a4ea1fd673580b020079049901d3e2be0859c6739d444fce7198531997d4fc4922204
  | 7, 0 => 0x3903e258693096d0744c01c052e8fe0f45d0019709408150463f84c118054812e6c0f8600545c8240f51150c434912a2f45f1098728042118c30c51d51410514b96a52a06d335f83117d673b8a755c67
  | 7, 1 => 0x180000344c0217f3600637454130002a84c131071143844c8f4e43d040020f9973059b3b09e605544fc604e8800018114c4b231801a5241313a304103c0300d80801d200b12b530a1224e40151f72825
  | 7, 2 => 0x181a7478672b8384e44b118692f8461a5574cd6c1180f698a10f860028cb2f85b30406200e12a93605c0f71098180300255b180fa1183e614c20796c36c5d17cdb0b98b01cd8131ac0a4934387111c00
  | 7, 3 => 0x21571c0a75306f118905f94c150c42604c74005304ec55c010240a4a84c0b98f1804b6d94700036600570e18f2e4655e074150200200644049094452ccf427d0239c6b01c603f8366584501c360d82c
  | 7, 4 => 0x6c0724013628be0291e0f44b308b203c54209011d85d1180f19c021c04c5308308c3d4a8a52b03b1a40f1a467008106a8012e4d6018ae0d45d2000c1e424091330203814db1079802f9084995700107
  | 7, 5 => 0x2843c0a52a17c0809c200b0471fc1940c5347d7b730243343513041684935318a3b14302053150c21d0460104c15d2b058072c845118a1384002315712cc82e93f0800501c0516c8003c066a0590153f
  | 7, 6 => 0xa4591159512c4650c455390207427130470c80f0297e1d93b0c4100d84b1d867395984e44916c5d1183d19c6901ce560454014201180642cc1008a8654930e04c03c4c16c0f238671a0e5041cf198ec
  | 7, 7 => 0x12c66029371304c50d333055a2e0066205f0c5aa118760d808260466cd7901c1e0c45f6645411d5c0b810118540d4473d06b020c510c461315a494013845b540ce0088064c5f1d9151556b009642a4fe
  | 7, 8 => 0x5f80f19c381300f0d8310752c54d22194f929c4c12d2e19d9213d193c8a1308056ec001155013198020084358812d9b131763f92c0f8b911c2417cbd19c230000b69c364d12c33199040d939d324e41d
  | 7, 9 => 0x114a150d6d548053200a5f0360098a0d80117c25231c7015a5115391f1505380523c46020930d47602dcd17c0f0046612d4e1f05d0340705d4e1f0b0001094e49839d986d579124015307b09024018c1
  | 7, 10 => 0x6dc67150ae3600069c3114c0a530060f84c03420305313bc490757c0143e0117f17c466c86703cf214c530f8062014c15cac3713109807000055c44b6041b11c800f000170460d8670300501c98000aa
  | 7, 11 => 0x620310f82411957014081956c0f8fe02123008302f0382e01053c06198085c84c53060151620185a118a10f831140246000930c0f644c25e02c3e8bc4d8100a401008a8004670204c3f812168fe4e401
  | 7, 12 => 0x74600d8220014f02431180064584c040311144614d4c1396d118aa14c23681a96a0100c46009c9e1146017c070043645005024604e4071814f1f4354cc310284c004310086611406180070185f09898
  | 7, 13 => 0x6f44919846091434a8dd0054330823015570792529c00594b92b8670f9331691817c1e0081e0281d1a0231740235990200007043e341ac01cb007831078050b8303016e300020783d5d0061a406040f0
  | 7, 14 => 0x14c1017c8c0786011493174172ec743040a2800805810284670400b17c6050c0b4a808518061c4b903d01020080d4761101b4acb90f00925c8017c071b44b124292e8603f8460157b000f85705d0d4aa
  | 7, 15 => 0x181c906c602d0b97380f204b817c1d2841e7200619c3e230c10ac0512c00130020f52e005513603817c8e098fd004bd07410600633b03d55c02151072d13952931488690c4474b5394414c0f5c66a800
  | 7, 16 => 0x2e56701c9811c1e43d0107891190021803c0a84b2d038034710d4012b8691504923c25264ae4cc7664c604cd1f698314c0c22f84512c91260bc000c1078984a80603cfd0e1315200a0286715d9207939
  | 7, 17 => 0x292e119b219cfe17c023840839cbb17cbd0fc4317d1b2443505c000049000044514900157900c4b010bf40401014b111cae1189317c065783c4cc171150c19dc716447020022f84601cdd3b82c1ec8c
  | 7, 18 => 0x118a759c674fcdd2b00701d4714cc20403e1648223d4e370073041d340ef2093f3f83017cc42082512d990913a198c0151335f05d2097e19dbe420d61158b00490094460206017c0817d4c1186712d2d
  | 7, 19 => 0x51572005315a4b94085f12c0f0004c040434600930c464d8c20207f1505325d262a83d5a545014082803f01d573b94759c4b090db1257e01c1b55c460f405090fe0186017c600e0c26640027cf10f446
  | 7, 20 => 0x280a0289e115571540b3915d014290405d088f0480010b8b80013a5ad800003e1143e5144c5e0082a853028fe3916850c2c0c03e654103f8600284c10d264b18a69c6519c7f4a80d1a45424c572f804
  | 7, 21 => 0x490531154c200db1f80f50c600082303c104d8026083d040ee1180b5c41b0085f4e53336c450251f4e40d0a0460d45f0f43115c29304465900d60838530055fd3a55d6614c010048c0e00a1182e11997
  | 7, 22 => 0x1c0ae384701304608c040b98f019330142a0b04c13008655331314617c4c0ac080f46712c1d090383f8671183f2fc461309847d421301d01c2457010035363084640467021b80044c0583b5ec4b04141
  | 7, 23 => 0x201811d00a004c101c60485570905f5313b0d87d4383814c072585f5b402199570d438124360184b54c453358066c350185f41c230f8000b98f194525ecc43ec0f308460f9291984c4e4245244650d2a
  | 7, 24 => 0x1d5709849098350092a15c050c423118a912c9a13080548b96b1a94680a2e454181920404636053008073616b2b92a0e09b091375fd7e181330744b1ac4c0d8242e53924c7050c6066c0d260dd00436
  | 7, 25 => 0x2cc8c16cf402008584300192a0184619c0517dbb0c84c000dc448fb3e0fe17c5f628664cc0824046231820d44650c4617db92b8fe150dc1c0b3391320189817c543656c150b203d372f820004c24a9c2
  | 7, 26 => 0x743e0084653ca52a8624e4a35e4aa3181d168606280701ce00d901180723053a53c100997519c900f0530ed4714c01254050d9bc2845f0054f200602f4020f88368d0a359081080823000131b10d431
  | 7, 27 => 0x2f957020490c1aa0f85b1185b4d84300867260742840d0187e2800515c32014aa0d8361312417d200e0071cc1d078020245f0f0060b84b388016556b4b00113024009cb1a547130010e108118b315020
  | 7, 28 => 0x119b43b0101306e59d4314c3201d2a0d41902c494a9c50059201557118080f94311805620b90295c57406028361d00201ccc294d92644b37035090ae3c11712c461f04b4cc001504655c0150c0f1b94a
  | 7, 29 => 0x2c03e12c6001c0f304064e5ca23150230673744317c6328c6001c4c304ae4a8004e5720159c17c5f541ad3c44b000483b0245b4072f8b9358c34b8531143e66000124905fc0401c5b3b0933344617cfe
  | 7, 30 => 0x26006000c51303e3c92504c290693a5400108c800780a6fc0739c902300b0205d0009e180530c5710805f0ece410c60004311981e098760405f19c430980719c180c4601e139065984941d1d8fe0405f
  | 7, 31 => 0xc43e03c101145f18038664f23f8b80081b1e97e17cd60411f4883100180078311257e528b62b808074153cc4501c461505f4cc0f078986600017c3e0d8be02c0a2b9991a4050257c079a80d47201d33
  | 7, 32 => 0x803a17ca0004ed1814e03c4555d624a82c114051f45b2e46717c600042a2e5721180103c000c92b0b85b000351441019d9269405240c30d8086dc54074804b84b6a8602b13614cfe01c592f40a1d02e
  | 7, 33 => 0x308674094c4e44b2e4084c54c1800a014603041e17c0f118066e8e723114180020642401d670741e12c600909e1dcc83c08e5f00d06578118136004b4e40141c800045323c2e1742e63d4c029a950cc1
  | 7, 34 => 0x230be24c042a8382003d4ac9817c60029802f00600000195783e8ba0085b0146001c46408714ac24180670c8ae000601803e12c0869c240e03c4cc20028ba3e0c25310212cbe0e0ef0c12a350f717c08
  | 7, 35 => 0x3d602d1811500011c20238240f8013f5612a8670c1394a0bb3944b0105f39c06028070656d0152a50c022002e0008e0204b3080020035078f907831024ae0fd57528673f17e4cda024d636a80217c54
  | 7, 36 => 0x518085c44c4cc3d4a8ac01891518b8568a16845f0400a02059285676751c0004b5704c12c450412401c6704000309a44fda6028477017f0417e24c90040690a51f3f40412c0a55c54004106a19212c3e
  | 7, 37 => 0x5c0705304603d334ec0800197000474a9c30153b0092419cbf130243b88c0d8a008d5a00067020100f0c32e45f198007440f0952c110350057b01c4924c055a40d5188259157518001d0b701c571500a
  | 7, 38 => 0x205994c8540d8221589a12d370e1aa66c5b17c964fc9a51c4b12c540f480014ba231522009a57cd0004700402c0341d6653f26c071fc0f014c01487c040070000d1d8604ec0219d4c3e0aa01c451c13b
  | 7, 39 => 0x404381300519c3c004532e4464ac3e5a4451300b250466a8600604603c0f0c05008c5425d3209864174662a8800f9375c41008c465a429004c200010261570059f180071801e0e031269375f0051f45f
  | 7, 40 => 0x1817150070d4010798b1b9ac018901305f1909506d6b119725e4671240117c0650c2516c530405405d7e130930c406180fe001260141e0c41e0c40a5840f284050c84b02c544a805004a1118953c047
  | 7, 41 => 0x180fe019395387d1194b0146017c0012c0f0f867180aa62c6030419028e114c0a0f8e216c3534c1e0f423040300d8742a84c2317a0c92d1504b0616b17c330b98d1985417ca10204c028bb0140809060
  | 7, 42 => 0x4c079652fd4c0d42e200981d0940759e11c4b130091255a079673089f3c41e5c45455c0a064713606711c4602026034531501d37001608ac1c05d000ee1182618001130020d89f3582c
  | 8, 0 => 0x1c407010201c821028550181e01c0b01801164400503f03c060185b0642402c2e0c860180600100010060080400000116c0110c3101c011d80001c070181700407018071d80101c0605c00074060e001
  | 8, 1 => 0xe04b1c00402c7200046050210186a00447064461c0390943c1a4071a82a0ac010002516c250b83217c5511c000040b0304b0287212c4701c070ac72084000500001c21120010602b11c350641805047
  | 8, 2 => 0x20390045b1183202c0b0007601801004470184b1c85b0040102800050050104b040000644601c2b154000a45f02c2b004541a8350185b084291545f0fc5b090070c80016c0019c0002c7202c400e467
  | 8, 3 => 0xa810000471a46a0843c018010040700008018470080f018400a806180440945b1c836028061500b0500b0002b1542502c191c47211c2b0ac010500111c0613006018381405b018321184702c4011c6a
  | 8, 4 => 0x11c0a10c0b12c010b80401c470fc47018070b84701c5b0000711c07000181540301c2502c6a0041806418078020181e154550500b02c1e03c1a1800f0946900000100600082e1802101c200e46a10040
  | 8, 5 => 0x16c0201c590000f090070940701c380005b0c80b17c3216c4716c3512c050ac000e44301c461184710c20014070a80b0ac0210c0601c591a80f0e4020847001c0102c0102806000390e4101c03109406
  | 8, 6 => 0x13047130710e44c1540802c4c03c6a01807018100f00117c721c4010f00b050550280102c39004400643219c0712c21110011c8000ac5412c760507616c060043f00417100320c425064590740f0f007
  | 8, 7 => 0x11c3301800000071c807008141500b0180108472064010e45b0040100807154210c40a02c2102c3d0040017c071803616c04050550b8380f45f0e43201c4701c361a86919c4c05c2b100670000711800
  | 8, 8 => 0xfc460500012c5b040000405f064720283f1002101c47164470000712c4b1a40116c0003c3201006020290046a084551a80b0800116c000002b0e4060006016c5510c7103c011502a0ac5b0040401c40
  | 8, 9 => 0x110471c8190081401814084010e0060e4190a41916c470c8460800f0845b19c5b16c020ac5b1a84611c400c86a0005501c0002c08018070940401c241543c004550280b000060184001c391c82511c10
  | 8, 10 => 0x43d0d40717c00000350ac761302e1304c05c0b0180a130710145b074041a80111c000042401c100846a0c8071a80b0045b0400617c0703c1011c0a0040101831118541c8001100605002004440e472
  | 8, 11 => 0x81a85b0ac210a81d000690003d004470f45f
  | 9, 0 => 0x801008060080200807004020180601801008020080200c0100802004020180701c07
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 13 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_237 roots_237 7 s ws hint
  | 1 => checkCutEntry dom_402 roots_402 8 s ws hint
  | 2 => checkCutEntry dom_506 roots_506 9 s ws hint
  | 3 => checkCutEntry dom_507 roots_507 10 s ws hint
  | 4 => checkCutEntry dom_543 roots_543 8 s ws hint
  | 5 => checkCutEntry dom_567 roots_567 6 s ws hint
  | 6 => checkCutEntry dom_571 roots_571 8 s ws hint
  | 7 => checkCutEntry dom_590 roots_590 8 s ws hint
  | 8 => checkCutEntry dom_597 roots_597 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 10 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_605 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_237 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_402 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_506 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_507 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_543 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_567 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_571 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_590 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_597 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_605 goalM u ys) : RunD dom_605 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_605 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 23 0 = true)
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
private theorem z5_168 : ∀ i, 168 ≤ i → i < 181 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 181 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_360 : ∀ i, 360 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_408 : ∀ i, 408 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_456 : ∀ i, 456 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 490 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 480 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 490 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96))) (range_split (range_split z6_120 z6_144) (range_split z6_168 (range_split z6_192 z6_216)))) (range_split (range_split (range_split z6_240 z6_264) (range_split z6_288 (range_split z6_312 z6_336))) (range_split (range_split z6_360 (range_split z6_384 z6_408)) (range_split z6_432 (range_split z6_456 z6_480)))))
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
private theorem z7_120 : ∀ i, 120 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_168 : ∀ i, 168 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_216 : ∀ i, 216 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_264 : ∀ i, 264 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_312 : ∀ i, 312 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_360 : ∀ i, 360 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_408 : ∀ i, 408 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_456 : ∀ i, 456 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_504 : ∀ i, 504 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_552 : ∀ i, 552 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_600 : ∀ i, 600 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_648 : ∀ i, 648 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_696 : ∀ i, 696 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 732 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 720 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 732 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split (range_split z7_72 z7_96) (range_split z7_120 z7_144))) (range_split (range_split (range_split z7_168 z7_192) (range_split z7_216 z7_240)) (range_split (range_split z7_264 z7_288) (range_split z7_312 z7_336)))) (range_split (range_split (range_split (range_split z7_360 z7_384) (range_split z7_408 z7_432)) (range_split (range_split z7_456 z7_480) (range_split z7_504 z7_528))) (range_split (range_split (range_split z7_552 z7_576) (range_split z7_600 z7_624)) (range_split (range_split z7_648 z7_672) (range_split z7_696 z7_720)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 72 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_72 : ∀ i, 72 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_120 : ∀ i, 120 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_168 : ∀ i, 168 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 202 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 202 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_24) (range_split z8_48 z8_72)) (range_split (range_split z8_96 z8_120) (range_split z8_144 (range_split z8_168 z8_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 18 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 18 0 = true)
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
def RootG (s : Nat) := ((roots_605.map (· &&& dom_605)).sublists.all
  (rootCheck dom_605 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_605 roots_605 goal_605 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_605

theorem low_605 : Lower dom_605 roots_605 goal_605 11 := S_605.noCircuit

def target (x : Fin 6 → Bool) : Bool := (47862472160522786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_605.testBit r.val = true →
    roots_605.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_605.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_605, Avail mask256 roots_605 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_605 hfan 0 roots_605 roots_605 rfl hsup0
  set out := (execN C.gates roots_605).getD C.output 0
  have hout : out &&& dom_605 = goal_605 &&& dom_605 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_605.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_605 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_605 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_605).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_605)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_605).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_605 &&& mask256 = dom_605 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_605 = goal_605 &&& dom_605 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_605, hd63, hout]
  have hncT : ¬ IsConst dom_605 goal_605 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_605 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_605 roots_605 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_605, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_605 roots_605 0 roots_605 from rfl) hwsD
  have hL := low_605 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126712__k11_aux

theorem PEqualNP.Outside.V_meta_126712__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47862472160522786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47862472160522786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126712__k11_aux.upper, PEqualNP.Outside.V_meta_126712__k11_aux.lower⟩
