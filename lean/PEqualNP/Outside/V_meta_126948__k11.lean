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
namespace PEqualNP.Outside.V_meta_126948__k11_aux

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

def dom_264 : Nat := 0xaaaa00000000
def goal_264 : Nat := 0x200800000000
def roots_264 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_264
def pairsG : List (Nat × Nat) := [(33, 35), (37, 45), (41, 45), (39, 35), (47, 45), (43, 35), (33, 45), (43, 45), (41, 35), (37, 35), (39, 45), (47, 35)]
def r1sG : List Nat := [0x21, 0x25, 0x29, 0x27, 0x2f, 0x2b, 0x21, 0x2b, 0x29, 0x25, 0x27, 0x2f]
def r2sG : List Nat := [0x23, 0x2d, 0x2d, 0x23, 0x2d, 0x23, 0x2d, 0x2d, 0x23, 0x23, 0x2d, 0x23]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x272727232323, 0x2b2b2b232323, 0x2f2f2f232323]
def goalM : Nat := goal_264 &&& dom_264
def NN : Nat → Nat
  | 2 => 1
  | 3 => 31
  | 4 => 51
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x59b0e3b6
  | 3, 0 => 0xf9b0ae2fba1de2c09166714890a53f48866182e184c0a2ca74d80ea274675f056110bbdd5cde130659390a7b546aed5f4c06ec204844e6f146b0bb0c409ab9d53dbbd0b13b9f1873393034132cd656982a06639a248a6282217df06e207da913200afece1a1dcf721801fd5314092f160d7800f40b5c2ed5001087d0
  | 4, 0 => 0xf9b0ae2fe9d3843ce7e26e5ae3bc5d47e03d7abfda1343cdcd99f579c13690dcb9a6228a9315af459166714888fba2518273768e806ee4887fbfb1597c55d3d37ab086e274d80ea270981ee06e0ab86469761d5768be0649675a4b3863f250626110bbdd5b5edade546aed5f4cd550444b1c6af54850e50645778a8742297a183e769c773af1b99b386be61a2718e10a219b94a31dd873091bac8fb51a1dcf721801fd5317832480135079341223f9910f8d579a0add56020a40a57f08c1bc1b0557de950508c1cc0451d1f0
  | 5, 0 => 0xf9b0ae2fe9d3843c88fba2516110bbdd546aed5f4850e50617832480
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7132
  | 3, 0 => 0x8d930dd5d336540cd94d037d310df60c36d33ce55d337d21cdf4ca37cc1cdf75337da24cc1c337530cdf6523
  | 3, 1 => 0x1f64c395730df613375b4cdf58536130cd31c3395b4cdf653365308e065336530ce475337d950df4c83
  | 4, 0 => 0x95f793491f64c49194d147d33c7401f307301f75337d94cc47d95cc489f65346574d1465330347d344747de64f491f64f479b653499f6534
  | 4, 1 => 0x6574c347d930747d31c347dd65346530c1401f65337d31c640194c337d94cd495f65347d94c347d94cb48d94cf49594c347d94c647d94c04
  | 4, 2 => 0x95f64c46554c3485f4c747db65347d9593485f65347d9309401f613391f65347d944c47da64c47994c349194c347d95d340131c337d94c14
  | 4, 3 => 0x1f64c37d94d147d94ce4
  | 5, 0 => 0x1f64c37d94d1491f653401f65330194c337d94c347d94cc4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000000080000000000022aa0000000022220000000022000000000020a0000000002020000000000a2a000000000a0a000000000a0000000000080800000000020a0000000000aa0000000000a800000000008800000000002200000000
  | 1 => 0xaa0000000000a8a800000000a8a000000000a88000000000a80000000000a2a200000000a0a000000000a08000000000a000000000008a8a0000000088aa0000000088a80000000088880000000088080000000088000000000080aa00000000
  | 2 => 0xaaa800000000aaa000000000aa8800000000aa8000000000aa2200000000aa0a00000000aa0200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc1881074f34710460a2023e71e51a40a014564b60a408243
  | 1 => 0x9b4ebaebacb88b0f5fe1ac18810dfdefbebacb88b08b0e5b
  | 2 => 0xfbefbedbcdbcbf79f59f5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfff4d64d64d64d6b29b29000b29b29b29b29b29000
  | 1 => 0x4d6fff4d64d64d64d64d64d64d6b29b29b29b29b29000b29
  | 2 => 0xfff4d6fff4d64d6fff4d6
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_264 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_264 == dom_264) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_264 goalM u ys) : RunD dom_264 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_264 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_264.map (· &&& dom_264)).sublists.all
  (rootCheck dom_264 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_264 roots_264 goal_264 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_264

theorem low_264 : Lower dom_264 roots_264 goal_264 6 := S_264.noCircuit

def dom_276 : Nat := 0xaaaa000000000000
def goal_276 : Nat := 0x2008000000000000
def roots_276 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_276
def pairsG : List (Nat × Nat) := [(57, 61), (49, 51), (53, 61), (63, 61), (59, 51), (55, 51), (49, 61), (53, 51), (55, 61), (59, 61), (57, 51), (63, 51)]
def r1sG : List Nat := [0x39, 0x31, 0x35, 0x3f, 0x3b, 0x37, 0x31, 0x35, 0x37, 0x3b, 0x39, 0x3f]
def r2sG : List Nat := [0x3d, 0x33, 0x3d, 0x3d, 0x33, 0x33, 0x3d, 0x33, 0x3d, 0x3d, 0x33, 0x33]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x373737333333, 0x3b3b3b333333, 0x3f3f3f333333]
def goalM : Nat := goal_276 &&& dom_276
def NN : Nat → Nat
  | 2 => 1
  | 3 => 31
  | 4 => 51
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1570699c
  | 3, 0 => 0xc20e3f2eb762a645ac2a217ea9f95ff78971b58385d180f28568154583e92c12788fbc7e768dcef671356e9f6f5523966de42395660a677e5b5ece95574d0c0154d683cd513b611050c641ac4ae5c81b3602261f35bace6c25613762240dde081ab59e79101d11900eb6c9cd0be73449040b30e40275fd76014d837f
  | 4, 0 => 0xe45b8b4bd3ba9c8ed04ad001c90f03a5c43b56e2c19b30c2c0abe49db762a645b6ef97d9b1214653ab8c51a8ab090ab1a1d6f049a1430520892870a0823550637c6679067ab6290271bb65f47153e88f6f51fb076a470d3a69799cc366a84fa6660a677e5f9bfa285e6080125b5ece9559f5cfae59a61e7d588d36625232b3da50c641ac4efa85944de19d793f1f7d7d3473e4943012b6b62ea0caa92cbd802426ed25bc263a8d7c23aded351cfff4941b8ef4931ab59e7913c60a0b0f54b1f50eb6c9cd0874e404040b30e4
  | 5, 0 => 0xc90f03a5b6ef97d9660a677e5b5ece954efa85940874e404040b30e4
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7d42
  | 3, 0 => 0x69434e2589389414de694369418e5814369408e280b365448e2814381e50e22c9389a40e2509369500e264b3
  | 3, 1 => 0xb24335090ce269636540ce24c9389d28e4509369444e660b399950e26d4391850e6614389a2ce26943
  | 4, 0 => 0x8e268b48e269446942434897509489a55449a285449a268b489a501492269449a26944022814389a500489850940222c9389a50b40225093
  | 4, 1 => 0x89a60b489a654495a503491a50f489a614402268b3962509471a5034022694389a50c489a2c3489a2ca4962654401e694389a503489a50a4
  | 4, 2 => 0x89a51249a2509496268b48942474014243396269448942c949e2694489c6944894248496268f489a50449626924694483489850f48944894
  | 4, 3 => 0x95a512489a48b489a50e4
  | 5, 0 => 0x89a5124962694402268b3022694389a503489a50b40225093
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000000000000080000000000000002a0000000000000022aa000000000000222200000000000020200000000000000a0a0000000000000a00000000000000080800000000000002aa000000000000020a000000000000020200000000000000aa00000000000000a800000000000000a00000000000000088000000000000
  | 1 => 0xa880000000000000a800000000000000a2a2000000000000a0aa000000000000a0a2000000000000a0a0000000000000a080000000000000a0000000000000008a8a0000000000008a8800000000000088aa00000000000088880000000000008808000000000000880000000000000080aa0000000000008088000000000000
  | 2 => 0xaaa8000000000000aaa0000000000000aa88000000000000aa80000000000000aa22000000000000aa00000000000000a8a8000000000000a8a0000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9288086115e74c70846536112105e74434431e61a41a4120
  | 1 => 0xb38a18def9ee9ee9ac928808f7bf39bfeb38a18a189ee928
  | 2 => 0xfbdfbdf39f39edfe19bbcbbc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x34dfff34d34dcb2000cb2cb2cb2000cb2cb2000cb2
  | 1 => 0x34d34d34dfff34d34d34d34dcb2cb2cb2cb2cb2000cb2cb2
  | 2 => 0xfff34dfff34d34d34dfff34d
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_276 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_276 == dom_276) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_276 goalM u ys) : RunD dom_276 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_276 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_276.map (· &&& dom_276)).sublists.all
  (rootCheck dom_276 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_276 roots_276 goal_276 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_276

theorem low_276 : Lower dom_276 roots_276 goal_276 6 := S_276.noCircuit

def dom_284 : Nat := 0xaaaaaaaa00000000
def goal_284 : Nat := 0x2008200800000000
def roots_284 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_284
def pairsG : List (Nat × Nat) := [(33, 35), (57, 61), (37, 45), (49, 51), (41, 45), (53, 61), (63, 61), (39, 35), (59, 51), (47, 45), (55, 51), (43, 35), (41, 61), (49, 61), (33, 51), (37, 61), (33, 45), (47, 61), (49, 35), (43, 45), (53, 51), (41, 35), (55, 61), (43, 51), (53, 45), (37, 35), (59, 61), (39, 45), (57, 51), (39, 51), (57, 45), (55, 35), (47, 35), (63, 45), (59, 35), (63, 51), (33, 61), (37, 51), (39, 61), (43, 61), (41, 51), (49, 45), (59, 45), (57, 35), (53, 35), (55, 45), (47, 51), (63, 35)]
def r1sG : List Nat := [0x21, 0x39, 0x25, 0x31, 0x29, 0x35, 0x3f, 0x27, 0x3b, 0x2f, 0x37, 0x2b, 0x29, 0x31, 0x21, 0x25, 0x21, 0x2f, 0x31, 0x2b, 0x35, 0x29, 0x37, 0x2b, 0x35, 0x25, 0x3b, 0x27, 0x39, 0x27, 0x39, 0x37, 0x2f, 0x3f, 0x3b, 0x3f, 0x21, 0x25, 0x27, 0x2b, 0x29, 0x31, 0x3b, 0x39, 0x35, 0x37, 0x2f, 0x3f]
def r2sG : List Nat := [0x23, 0x3d, 0x2d, 0x33, 0x2d, 0x3d, 0x3d, 0x23, 0x33, 0x2d, 0x33, 0x23, 0x3d, 0x3d, 0x33, 0x3d, 0x2d, 0x3d, 0x23, 0x2d, 0x33, 0x23, 0x3d, 0x33, 0x2d, 0x23, 0x3d, 0x2d, 0x33, 0x33, 0x2d, 0x23, 0x23, 0x2d, 0x23, 0x33, 0x3d, 0x33, 0x3d, 0x3d, 0x33, 0x2d, 0x2d, 0x23, 0x23, 0x2d, 0x33, 0x23]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0x272727232323, 0x2b2b2b232323, 0x2f2f2f232323]
def goalM : Nat := goal_284 &&& dom_284
def NN : Nat → Nat
  | 2 => 1
  | 3 => 23
  | 4 => 42
  | 5 => 6
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xec6dfeb4
  | 3, 0 => 0xeccd5279d24951c8c4ca5b47bf3eb973b8790551a1ab95c39d413bd892b33c8c855d1e3675300f1e7107ab5e66ed5f726129366e5dad7aa05d9b58365a3d3485589b891c1e2e015c1b8f059817c3966217b0e76c0d045dcb084032c5
  | 4, 0 => 0xefb50022e69d9c0bc91b6b15c69b5d97bf1e917ebe32c78cb4ea4be19d8bae629c9fe4709206c84c8def2f9d79c0ed2e77a826f56d57489b6a0fedf1659cf7e36434097e6173a8f85e49cafd52a14c1a434ea95b421ac0a2401f35a63f336bb43cb35e3637321d1935bba0c930d18ae62ff170622935a27b26437fad242d3af5221474bc21c9d78314a2c2a61365324e0efa5c330cee8b750ce745c5056c533e04e8dd0800b1decc
  | 5, 0 => 0xc649568394c71ded9247106f1347b4970dc6737a01cda775
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x6d12
  | 3, 0 => 0x79924de547389d44cb204361118da60b36110ce458b35d110df611371644d744f38982cde4d1361210dc6913
  | 3, 1 => 0x1e408379114de614379128de610389120e46913
  | 4, 0 => 0x81e611401e5d1379d60e4798442479a61147982c9485e60b479644e479c44f495e6114798551461120447912074798440475a611479c6114
  | 4, 1 => 0x7982c84798449485e6114022611381e44846164444798441479d60b479d60f4611102479544848de448491e60b479838b40182c438d84444
  | 4, 2 => 0x6112c4479858b4791388401120439184444611384479844d491e751479d44e479844c4
  | 5, 0 => 0x79844b479844e4018444301e60b38de61147984444
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88008800000000008080808000000000800080000000000022aa22aa00000000222222220000000020a020a00000000020202020000000000a0a0a0a00000000080808080000000002aa02aa00000000020a020a0000000000aa00aa0000000000a800a80000000000a000a00000000000880088000000000022002200000000
  | 1 => 0xaa02aa0200000000aa00aa0000000000a8a8a8a800000000a8a0a8a000000000a880a88000000000a800a80000000000a2a2a2a200000000a0a0a0a000000000a080a08000000000a000a000000000008a8a8a8a000000008a888a88000000008a0a8a0a0000000088a888a80000000088888888000000008808880800000000
  | 2 => 0xaaa8aaa800000000aaa0aaa000000000aa88aa8800000000aa80aa8000000000aa22aa2200000000aa0aaa0a00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc48f048a0b40e04ba84206c0c00b000202403b70fb75f4bf1b305335f03f3060ab5084a41020031080240f9454ad791b0484048809003b70fb75f4bf0b105025701b3270ab55e4ad3060ab5084a43060ab5084a42040a840048012300315e02d
  | 1 => 0xcf9f54af7b5bcd8f54aa1b52f4efafda8fe4f4efafda8fe4e4cfacca0fc0c48f048a0b40fb7bfb77f6fff06bab5286e4e04ba84206c0c00b00020240efdffcef7fdbedcffcea1fd2cf9f54af7b5bf4efafda8fe4e4cfacca0fc0c48f048a0b40
  | 2 => 0xfdeffffa9ff6fdeffffa9ff6edcffcea1fd2edcffcea1fd2dfbf57bffb7fcf9f54af7b5b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffffffffffff26d24d4bb27626d24d4bb27626d24d4bb276d92db2b44d89d92db2b44d89d92db2b44d89d92db2b44d89d92db2b44d89d92db2b44d89000000000000d92db2b44d89000000000000
  | 1 => 0x26d24d4bb27626d24d4bb276ffffffffffff26d24d4bb27626d24d4bb27626d24d4bb27626d24d4bb27626d24d4bb27626d24d4bb27626d24d4bb276d92db2b44d89d92db2b44d89d92db2b44d89d92db2b44d89d92db2b44d89d92db2b44d89
  | 2 => 0xffffffffffff26d24d4bb276ffffffffffff26d24d4bb27626d24d4bb276ffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x234042004c024800000a100000084000000000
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
  | 3 => 5
  | 4 => 4
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x9247106f6d57489b68db66d030d18ae61347b497
  | 4, 0 => 0xc6495683bfd5fa7968db66d001cda775
  | 5, 0 => 0xbfd5fa7968db66d0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2819
  | 4, 0 => 0x202
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_264 roots_264 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_284 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_264 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_284 == dom_284) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_284 goalM u ys) : RunD dom_284 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_284 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_284.map (· &&& dom_284)).sublists.all
  (rootCheck dom_284 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_284 roots_284 goal_284 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_284

theorem low_284 : Lower dom_284 roots_284 goal_284 6 := S_284.noCircuit

def dom_338 : Nat := 0xc0c0c0c00000000
def goal_338 : Nat := 0x8040c00000000
def roots_338 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_338
def pairsG : List (Nat × Nat) := [(50, 51), (58, 42), (43, 42), (59, 51), (50, 34), (43, 35), (50, 42), (58, 51), (43, 51), (50, 35), (59, 42), (58, 34), (43, 34), (59, 35), (58, 35), (59, 34)]
def r1sG : List Nat := [0x32, 0x3a, 0x2b, 0x3b, 0x32, 0x2b, 0x32, 0x3a, 0x2b, 0x32, 0x3b, 0x3a, 0x2b, 0x3b, 0x3a, 0x3b]
def r2sG : List Nat := [0x33, 0x2a, 0x2a, 0x33, 0x22, 0x23, 0x2a, 0x33, 0x33, 0x23, 0x2a, 0x22, 0x22, 0x23, 0x23, 0x22]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2b2b2b222222, 0x323232222222, 0x3a3a3a222222]
def goalM : Nat := goal_338 &&& dom_338
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdc7d8357c18459069cc900fc917c35e98cc2fa10652a400838d79c55141c444b133cea89102a657a
  | 4, 0 => 0x9cc900fc141c444b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8313650386538733965385136303863385436323
  | 4, 0 => 0x86538633
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c080800000000c0c000000000000c040c0400000000c000c000000000080808080000000080008000000000040404040000000040400000000000000c000c000000000000c0c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffeedbfffffdaeb52cb52c4ad34ad302511124
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x63a901899c56044663a900009c560000fbb9fe76
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_338 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_338 goalM u ys) : RunD dom_338 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_338 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_338.map (· &&& dom_338)).sublists.all
  (rootCheck dom_338 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_338 roots_338 goal_338 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_338

theorem low_338 : Lower dom_338 roots_338 goal_338 5 := S_338.noCircuit

def dom_375 : Nat := 0xc0c0c0c000000000
def goal_375 : Nat := 0x4000404000000000
def roots_375 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_375
def pairsG : List (Nat × Nat) := [(54, 62), (63, 62), (47, 46), (39, 38), (54, 38), (55, 62), (47, 62), (39, 46), (54, 46), (63, 46), (47, 38), (55, 38), (39, 62), (55, 46), (63, 38)]
def r1sG : List Nat := [0x36, 0x3f, 0x2f, 0x27, 0x36, 0x37, 0x2f, 0x27, 0x36, 0x3f, 0x2f, 0x37, 0x27, 0x37, 0x3f]
def r2sG : List Nat := [0x3e, 0x3e, 0x2e, 0x26, 0x26, 0x3e, 0x3e, 0x2e, 0x2e, 0x2e, 0x26, 0x26, 0x3e, 0x2e, 0x26]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x272727262626, 0x2f2f2f262626, 0x363636262626]
def goalM : Nat := goal_375 &&& dom_375
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc50046dd
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000000000c000c000000000008080808000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1acce3237eee
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x418d9f38000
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_375 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_375 goalM u ys) : RunD dom_375 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_375 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_375.map (· &&& dom_375)).sublists.all
  (rootCheck dom_375 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_375 roots_375 goal_375 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_375

theorem low_375 : Lower dom_375 roots_375 goal_375 4 := S_375.noCircuit

def dom_399 : Nat := 0xcc00cc00000000
def goal_399 : Nat := 0x8004c00000000
def roots_399 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_399
def pairsG : List (Nat × Nat) := [(50, 51), (39, 35), (50, 34), (39, 38), (55, 51), (54, 38), (50, 38), (50, 35), (54, 51), (39, 51), (54, 34), (39, 34), (55, 35), (55, 38), (54, 35), (55, 34)]
def r1sG : List Nat := [0x32, 0x27, 0x32, 0x27, 0x37, 0x36, 0x32, 0x32, 0x36, 0x27, 0x36, 0x27, 0x37, 0x37, 0x36, 0x37]
def r2sG : List Nat := [0x33, 0x23, 0x22, 0x26, 0x33, 0x26, 0x26, 0x23, 0x33, 0x33, 0x22, 0x22, 0x23, 0x26, 0x23, 0x22]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727222222, 0x323232222222, 0x363636222222]
def goalM : Nat := goal_399 &&& dom_399
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfb358367e4bae933aa358b028a8bdffa741145c655331ef849c379ad1ced7b141adf2e6f0def628e
  | 4, 0 => 0xe4bae933741145c6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8513865363038313863363238733854365039653
  | 4, 0 => 0x86538633
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc008800000000cc000000000000c400c400000000c000c000000000880088000000008000800000000044004400000000440000000000000c000c000000000000cc00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffff5f5ffffff3aba1aba1a45e545e500c50a0a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x53930311ac6c206853930000ac6c0000df97fcee
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_399 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_399 goalM u ys) : RunD dom_399 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_399 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_399.map (· &&& dom_399)).sublists.all
  (rootCheck dom_399 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_399 roots_399 goal_399 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_399

theorem low_399 : Lower dom_399 roots_399 goal_399 5 := S_399.noCircuit

def dom_415 : Nat := 0xcc00cc0000000000
def goal_415 : Nat := 0x4000440000000000
def roots_415 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_415
def pairsG : List (Nat × Nat) := [(58, 62), (58, 42), (43, 42), (63, 62), (47, 46), (43, 46), (58, 46), (47, 62), (59, 62), (59, 42), (63, 46), (47, 42), (43, 62), (59, 46), (63, 42)]
def r1sG : List Nat := [0x3a, 0x3a, 0x2b, 0x3f, 0x2f, 0x2b, 0x3a, 0x2f, 0x3b, 0x3b, 0x3f, 0x2f, 0x2b, 0x3b, 0x3f]
def r2sG : List Nat := [0x3e, 0x2a, 0x2a, 0x3e, 0x2e, 0x2e, 0x2e, 0x3e, 0x3e, 0x2a, 0x2e, 0x2a, 0x3e, 0x2e, 0x2a]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x2b2b2b2a2a2a, 0x2f2f2f2a2a2a, 0x3a3a3a2a2a2a]
def goalM : Nat := goal_415 &&& dom_415
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd89e393f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00000000000000c000c000000000008800880000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x19d2e64c7fbc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4625afc8000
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_415 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_415 goalM u ys) : RunD dom_415 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_415 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_415.map (· &&& dom_415)).sublists.all
  (rootCheck dom_415 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_415 roots_415 goal_415 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_415

theorem low_415 : Lower dom_415 roots_415 goal_415 4 := S_415.noCircuit

def dom_430 : Nat := 0xcccc000000000000
def goal_430 : Nat := 0x4008000000000000
def roots_430 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_430
def pairsG : List (Nat × Nat) := [(54, 62), (50, 51), (58, 62), (63, 62), (59, 51), (55, 51), (50, 62), (58, 51), (55, 62), (54, 51), (59, 62), (63, 51)]
def r1sG : List Nat := [0x36, 0x32, 0x3a, 0x3f, 0x3b, 0x37, 0x32, 0x3a, 0x37, 0x36, 0x3b, 0x3f]
def r2sG : List Nat := [0x3e, 0x33, 0x3e, 0x3e, 0x33, 0x33, 0x3e, 0x33, 0x3e, 0x33, 0x3e, 0x33]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x373737333333, 0x3b3b3b333333, 0x3f3f3f333333]
def goalM : Nat := goal_430 &&& dom_430
def NN : Nat → Nat
  | 2 => 1
  | 3 => 31
  | 4 => 51
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf7c8cc41
  | 3, 0 => 0xe65be884cb7b2dd0c2bcb699b66e16c7aea67222ac4696eb9ff7f7199526aa418fefcd5b803020e569495c026819bded6538d884646be4505d7133df4ec2b8d64e8ee3c94df5c4a24913c9aa4422381e4372cbcb428f11ae3bd49b663a654ea12b70eaad255e7bb81336a60d10ab366d105d76b20caa9f84096f6684
  | 4, 0 => 0xe6bad93ae621ba13d2e90d94d1c44fdeb66e16c7aea672229ff7f719906f32bb8e9536267dfc171578dd820f6ed5523d6785f7676538d884646be45063c1ac43626762615c98aad2541a66c651b8991a4ec2b8d6456bebbd40d182ed3f39f4783acad44d3a654ea1389ac07b37f0177d3756f856322307e42fbf59042ef5cc0f2ec974bd2cb5e0e62b5a18332b4b0b2629ec457228fbb38927a843cc2791924c259546ad241e4bd722e304062179f7cf1651d01310ca748010b1a4470da82c2907a3550a051aa89000835ad7
  | 5, 0 => 0xb66e16c79ff7f7196538d884456bebbd3756f856241e4bd707a3550a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x6912
  | 3, 0 => 0x74a1ce055138111cd6443385b44de5d136d944dd5d0375644d644f37501ce05ca375344d95ca37d724dd4483
  | 3, 1 => 0x2255135d208dd5d4375744d11c337541cdd447389528d744c389644d7441375118dd5ca381744ca1c33
  | 4, 0 => 0x7511c347585d145d544f489d5ca48dd5d148a15d1475744f4757440475544745d1283475744b475c5cf47513c7475744a475b44f47dd5ca4
  | 4, 1 => 0x7dd5d1401d287375c5d145d24434757289475c44e401d5913617443475755147574474757491475c5ce475c447475b5d14751387475744d4
  | 4, 2 => 0x757591401d5d130111c3301d4473757449485d5ca4757445489d5d1475744247511c5401d5ca30205d1385d591489d44747511c447174434
  | 4, 3 => 0x75754a475728747573ca4
  | 5, 0 => 0x1d5d1301d447301d5ca375c5d14757447475744f475744a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800000000000000808000000000000080000000000000004c0000000000000044cc000000000000444400000000000044000000000000000c4c0000000000000c0c0000000000000c080000000000000c00000000000000080800000000000000cc0000000000000088000000000000004c0000000000000044000000000000
  | 1 => 0xcc44000000000000cc04000000000000cc00000000000000c8c8000000000000c8c0000000000000c880000000000000c800000000000000c0cc000000000000c0c0000000000000c080000000000000c0000000000000008c880000000000008c0c00000000000088cc00000000000088880000000000008808000000000000
  | 2 => 0xccc8000000000000ccc0000000000000cc88000000000000cc80000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc189288084943e72c70846d74d6494494410363120243243
  | 1 => 0xedfcdec9cf39f39d38c18b6bb29928808dbccdef7bd38c18
  | 2 => 0xfbdfbddbcdbc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x54dfff54d54dab2ab2ab2000ab2ab2ab2ab2000
  | 1 => 0x54d54d54dfff54d54d54dfff54d54d54dab2ab2ab2ab2ab2
  | 2 => 0xfff54dfff54d
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 36 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 36 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 36 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 36 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 36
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_430 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_430 == dom_430) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_430 goalM u ys) : RunD dom_430 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_430 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_430.map (· &&& dom_430)).sublists.all
  (rootCheck dom_430 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_430 roots_430 goal_430 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_430

theorem low_430 : Lower dom_430 roots_430 goal_430 6 := S_430.noCircuit

def dom_438 : Nat := 0xcccccccc00000000
def goal_438 : Nat := 0x4008444c00000000
def roots_438 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_438 : Lower dom_438 roots_438 goal_438 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc000000000000, 34, 50)] (by decide +kernel) (by decide +kernel) low_430

def dom_439 : Nat := 0xcccccccc00000000
def goal_439 : Nat := 0x4008444c00000000
def roots_439 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_439
def pairsG : List (Nat × Nat) := [(54, 62), (50, 51), (58, 62), (58, 42), (43, 42), (63, 62), (39, 35), (59, 51), (47, 46), (50, 34), (39, 38), (55, 51), (54, 38), (43, 35), (50, 62), (43, 46), (58, 46), (50, 42), (58, 51), (55, 62), (43, 51), (50, 38), (47, 62), (39, 46), (54, 46), (50, 35), (54, 51), (39, 51), (59, 62), (54, 34), (39, 34), (55, 35), (47, 35), (59, 42), (58, 34), (63, 46), (43, 34), (47, 38), (55, 38), (47, 42), (59, 35), (63, 51), (50, 46), (39, 62), (43, 62), (59, 46), (54, 35), (43, 38), (58, 38), (55, 46), (58, 35), (54, 42), (39, 42), (47, 51), (47, 34), (55, 34), (63, 35), (59, 34), (63, 38), (63, 42), (59, 38), (55, 42), (63, 34)]
def r1sG : List Nat := [0x36, 0x32, 0x3a, 0x3a, 0x2b, 0x3f, 0x27, 0x3b, 0x2f, 0x32, 0x27, 0x37, 0x36, 0x2b, 0x32, 0x2b, 0x3a, 0x32, 0x3a, 0x37, 0x2b, 0x32, 0x2f, 0x27, 0x36, 0x32, 0x36, 0x27, 0x3b, 0x36, 0x27, 0x37, 0x2f, 0x3b, 0x3a, 0x3f, 0x2b, 0x2f, 0x37, 0x2f, 0x3b, 0x3f, 0x32, 0x27, 0x2b, 0x3b, 0x36, 0x2b, 0x3a, 0x37, 0x3a, 0x36, 0x27, 0x2f, 0x2f, 0x37, 0x3f, 0x3b, 0x3f, 0x3f, 0x3b, 0x37, 0x3f]
def r2sG : List Nat := [0x3e, 0x33, 0x3e, 0x2a, 0x2a, 0x3e, 0x23, 0x33, 0x2e, 0x22, 0x26, 0x33, 0x26, 0x23, 0x3e, 0x2e, 0x2e, 0x2a, 0x33, 0x3e, 0x33, 0x26, 0x3e, 0x2e, 0x2e, 0x23, 0x33, 0x33, 0x3e, 0x22, 0x22, 0x23, 0x23, 0x2a, 0x22, 0x2e, 0x22, 0x26, 0x26, 0x2a, 0x23, 0x33, 0x2e, 0x3e, 0x3e, 0x2e, 0x23, 0x26, 0x26, 0x2e, 0x23, 0x2a, 0x2a, 0x33, 0x22, 0x22, 0x23, 0x22, 0x26, 0x2a, 0x26, 0x2a, 0x22]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x272727222222, 0x2b2b2b222222, 0x2f2f2f222222]
def goalM : Nat := goal_439 &&& dom_439
def NN : Nat → Nat
  | 3 => 9
  | 4 => 87
  | 5 => 231
  | 6 => 89
  | 7 => 9
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe41bdf04d1919601871039f1825684d175ea7a7470129f5661e951433e202de33b16fa1f
  | 4, 0 => 0x8d9190198b2592f68ab9a99b8964696a88ca5f4588a20d3188823998883e6353849d38967ed84c697d8fa4507a40b7ef756b3445752d84936f50db346e2581616c855be46b209ff96a4e6e9060f5474a5fe6ff695bdc578f55ce38e1513343a650c331c84f0e4a654e096b2f4d9605f24a71362549fc5e3549d325d245f0dc164411d7e64404cc144290f25941b3d4783ca8cd5f3c8bbd863834983b30623532304d1fa4303aebd32f7aee3b2f0a7f142d0623862c2082e12a8fdc35273748a825d49a8324faa0ea2379bb5d227017d4222c418f20b582b91f8ee24b1f3c75b51de4bf971724e4281382adab12165fd211ba361a1001b48f0556260a02c500eb
  | 4, 1 => 0xf73daa4af14d028cf0bbe45bea11f959e3113f42e2d2b444d77e5060d437a325ccfee4abc84e8af4c6d94932c3692455c334468ac311e3a8b87bd7f6b370d0ddb03eb49aa7d59761a1e025f89854ec9696afd7e492b8cba68ffe0be6
  | 5, 0 => 0x2e2cf1522d0623862ba4ee762b8ecb2f2b7056602ad75821283ef2b227efd1df27d8f8b127b10c5f255580df24783d922420fce523bf28d0227017d421a1b1f620c9936a208142ba2012b61d1f8cc9871e100e141d6510bb1c5ff2791ad66fa61a89443f1a7f2ef91a456dfa1a1d5ae418b6372915b7fe251418398813e16c631382adab1322c1b512996953129753fb10710b5a0fe923470f49c7ce0ed62a0a0ebb7cd70e9eb5ab0e17ba9c0caf2f010baace7e0b1fca440ade1c2e0a98ba410a766b9c09d0494008da4c9008500e13082137f807d7e2180784eb7e06f3615b06794b5f063dbb980509c5e90509186c02f27a0b026493b80171947e005c5da5
  | 5, 1 => 0x5fc6f08b5fbfbff35fac1c8a5ea5bf4358d0c0e756d75c0055c9891254ab3a9153ce93015102583e5087ee695051bd7b4edeae0b4cfbcd154c6758e64bb02ca94b5439a34a82e29d4a7b6fca4a47199149875d3c497a92974782af5645ad24584577db844532799744a3c99543f60fc043dd1885430e7a3242ade62b41e67ee341d14d34418d76ef406aa9b83fdc98c13f2cbe423eb51b353e87cf8e3e2be3033cb48aac3c7e15533bcc01313b90abab3b5fa29f3b00021a3aa733f43a635daf3a54d0323a18415039a866d9391c2dc938ed1e3b381ad65637c02504358660aa348764db34126ea4340cba1a335eea5a333fde5c32b7590830bb90fc30225585
  | 5, 2 => 0xaa4d561da927d441a91f0818a75a595fa7336c58a4e38bb6a164917a9f7701ae9dd4480b9c598a619b87d9cb9b7217659685bb50964d623a945f74ff933e3c599318454a9277d40f91711b568f072e188e3335408b6015db8b08ebd88aee68f789091a5688d2dbdd88ca5f458758e271865c9d8185e7871985add33a839868618377327f81197fe77e7b581e7e668bc47e3a426a7df566b77c60f7447c00fece7b449021797430f5756358337536de0473efae1e73c09e90719651d4716af31c714c54c06fe0ba8c6de053b56cc416f56c86d90a6c5fec036aa0d2526a57dcea6a11dfae695e508d66b639866595cb39640c0d0263449dfb6300c7b66075cb16
  | 5, 3 => 0xfd0c8528fae07afafa845142f92e33a3f232a331f1b6bd21f003d7cce8bc98cbe7baf993e649bd8ae11f97bbe0081631e007c572db40949edb006dead918a676d571b9c0d066b2a7cae6dc9ccaa96f38c9daae6dc6470098c56cd7a2be9e8993bb59b439bab4bf9cb9f38d7eb90dc2bfb88018dcb8592bd5b7c15b35b64eb631b1c36826b18f0b0bb125f95dafd4da08aefa0788abfe61b2abfa9d2c
  | 6, 0 => 0x8828dc4d85a353ee81956cad7d1d6104792e35e37760bb017739cdfa74e9ed58742a3103706fad306ddaa9ad65bf95f860583b0f5e3996e25a350e4457d5af0c5051bd7b4c6758e64c0eb9234a6701e948bad64247b559c147a0281246398496453d3fa64483f61343c700323eb51b353de6b5573cc6461b3a4780eb39aa141c3964b22f38a4f5da359c2cdb2ba375612b5b24b12a9b685c283ef2b226ddbda224a5094b23714f1c208e500b20581f1d1951888918f19c9318d4302415b7fe25157e3d2614aa2b3711aa16e41138e5f30fe2fa630f1abd690ebb7cd70e77a6920b7df55f0b660441079121d0062d6aaa048dc67d04131bbc03535f6702bdbaaa
  | 6, 1 => 0xfd0c8528f93b2682f78597fff1b6bd21ecabb608ea1fd647e6ee7299db40949ec3578a91c2c29ba3c1288f17b8aa62beaa32d6b4a768a4bba7336c589f3956f69e443ea09aba208a9aafd0da99f0148599e1100f990d173795b93456957339448e511476
  | 7, 0 => 0xf78597ffb6f4d43b691378d947a028124483f61340760ed219518889148a57b509b075be
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1555993b4e921b94c00d52430769c993b49869db7690eeb94c76dca63
  | 4, 0 => 0x9cb931848afd3a6470b93a648a64c134b66498a48ac571948ab8c904b514c8c4b53a1994b549ca645c98c0a48ab8c174aaa931848ab8f194b50d30448abd3004
  | 4, 1 => 0x8afcc804b6b1320470b8c804aaa8c984b755519491153134b6b930448a986004b6a93244b72d7164b71972649d0d3004b46498a4b555d994b4a92a44326098a4
  | 4, 2 => 0x9114c934b4a92194b5197194b555d264b545f264b6b930849cb8c984ad157194b73971944e9898a4b518c93493157264b4989884b6b940a4b53a02640169ca63
  | 4, 3 => 0x90b8c8a48ab92184b54a1a445c98506491157194aaa8c8048ab13184b6b130a48ab93064b4b10194931571948a9cc934b6a93014b4fdca648ab931b4324c5004
  | 4, 4 => 0x589850048a9909348ac97194b53a1264b52d6194a1157184b4b0c8a48ab0c984b7156194b4a8c8145c984004b53930b48ac97264b4b8c884b55d519458990004
  | 4, 5 => 0x4c6098a4b755da648ac57264b539fa64b73a1a648ab95994b4b93224
  | 5, 0 => 0x16a93f4c96d72614156d554c4c52da8f153135b515baa4cb697284c296d434c7452daa71571959d1572600b6a2c34c9162ae4e9852db8ab93055016a2bf3296a2bf4c91405a70b8ca5a5c9858a5
  | 5, 1 => 0xb93181491571930596d558b0cca8070b930048ab952630b4a2ae32616d45324c5adaa915719501157263096a72e4c656dc55c64b280b7555264b5154a626b721b85c996dd28ab8cad28a989805
  | 5, 2 => 0x16e72e4c96e2c34c4d6d52589902c56ed57195b52d7192ca02dc5324d22a6324c02daa52d7195ab1572630b6a92e32296dd55c9852daab4a1a658ab8c982ab6a9455c6540457e98025a8ad57195
  | 5, 3 => 0xb4c172614a02d192629292e4c2802da8ab8c8b5b51531a26b6a2bb5c65405a8a649a5a8ab94a65b5160ae40b6a2a6484d6d425c9852cb8ab8c8058ab8c8a00b562c34c01404532609a5a9f153135
  | 5, 4 => 0x16a32e4c92a2ae4c616d434c283adb8ab93245b715fae4cb6a2b7546569455c9d32c55c64a005b50dc2e32b6a2b35c996d558a649ada8ab92a45b55622e32b6a2c33a656d4558992ada869898a5
  | 5, 5 => 0x8b0d72630b6e1ae4c2962ae5464c2da8ab8c855b5322ae4ca022ae32612d558b0132804c4c50048ab930b00b6a2c24c7164455c98cadaab493135b71572a32b6a9454c4562ae4c74c2db5c98e8a5
  | 5, 6 => 0xb515fbc4cb562ae32616d455c981a808a9d31348ab93a632b6a2a6304d405aaaa8ca4370b93005b7562ae32b562a626016d2e32282ada8ab932458b0d31d00a02d2e4c112d4f5c9852c55c98d185
  | 5, 7 => 0xb4b932004b6a8454c4d6d4574b932da8b0131d501222ae4c94a2ae32015726141402dba5156265b74a2ae3ab157260a016d4584b8cadaab15719501696264096ead25c996d435c9852daaab530a5
  | 5, 8 => 0xb51562632b6a5455c656d4f8ab8cada4c4c78a5b6b930a0eb6e2b75c9962ae3a64c2da8afd6a65951571930a022992601005a5c98425b8ab8e995b5159ae32b15726304d6dae4c4c52da80e17265
  | 5, 9 => 0x16e2ac4c96a2b45c656d515c9902daab496a65b71572602b6931324296d435c6452da6eb930a5b549fae4cb6a299304d6d457e992ada5c74c8a5b51572432b6a2bf5c656d2626280ac56eb93185
  | 5, 10 => 0x169626149157274c756ac55c6402dbb3157265b71571926b1622e4c616d555c64b2da8adcc935b4b930f14b6a2bd5c9940488ab8ca455ca8c8055c98e8a00b6a72e4c816d588ab932da8a989895
  | 5, 11 => 0xb50d7261cb6a29926496d456cb932da5c645075b515bae32b6a2c4324d62b75c64c2da4c9498a5b4b8c9314b6e2b75c656d578ab8cadba4b9320501157273296a5c45c996dc55c9812c55c64c135
  | 5, 12 => 0x8ab931828b1622e32616d538a989adaaaa93255b51571902ab930a0e0162b75c9802c55c9d3185b515ba628b6a2ae4c8d62ae3a6402c55c992985b5222ae4cab931314016d508ab8cada6eb8c8a5
  | 5, 13 => 0x8ab93182ab1572732616d4d5c992ac55c94c98501157263c96931926296d454c649ad98ab93005b515b2e32b15319304d6dc54c649ada8ab93175b51529926b6acc55c656d4b88b8cada8ab8c925
  | 5, 14 => 0x2d2626292d455c64badaaaa93195b4b8c9414a02da6262922ae4c64c2db8aed7265
  | 6, 0 => 0x16eac55c99405a5c985055b54a2ae4c75ad455c992a06016a2ae4c156d529f15726600022ae4c610000b6b930a4b5157264a4d805b8ab95265b5157262629ad455cb53206016a1b85c99405aab153135b5562ae4c65805a8b0d31d5
  | 6, 1 => 0x22a6260100455c98c805016e2ae4c754000b5397264016a2c34c4d6d4586b931960002d45324d00528ab93005b5157264a7dad455c98e996016a2c25c99405aab1572650002d2e4c29005a8ab8c965b54a2c35c99805aa5157195
  | 6, 2 => 0x16aac55c65405a86b930a5b515726324dad455cb530a6b5157263261805a8ab931a5016a2c35c99405a8ab9519501697263a294000b5157194016a2bf5c9940008ab8c984016a7c55c99405b8b0d7265b54a2ae4c4d8000b7157194
  | 6, 3 => 0xb54a2ae4c9580008ab8c80401157263a016d528ab96a66016a2a62649405a5c985075016a2b75c99405a8b113135b51622e4c65805a8ab8e99501697262629405a8ab93185b5462ae4c95805b8ab93135b515bae4c65805aab497265
  | 6, 4 => 0xb5562ae4c95805a8b117195b51572a4c9580455c989805b5157263251805a8add7195016a2ae4c096d4586e17266b5157264075805a8a992935b5157264a65805ab3157265016a2ae324d405a8ab8c985016a2ae4c494000b5156264
  | 6, 5 => 0xb49898a4b51572a4c65805a8ab9319501157263261405b8ab93195b5157264a69805a8ab92995016a2a6324d6d455c990136
  | 7, 0 => 0x5a8ab93195b5157264ab6a2ae4c4d6d4586b93280b5157194b5157263aa02d2e4c29005a8ab93200b7157264
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80808080000000004cc04cc00000000044c044c00000000040c040c00000000040404040000000000cc00cc0000000000cc00000000000000c800c80000000000c000c0000000000088cccc000000000088008800000000004c004c000000000044cccc000000000044004400000000000c000c000000000000cccc00000000
  | 1 => 0x88000000000000008080cccc0000000080808080000000008080000000000000444c0000000000004444cccc000000004444444400000000444400000000000044404440000000004400440000000000440000000000000040404040000000000c0c0c0c000000000c0c0000000000000c080c08000000000808cccc00000000
  | 2 => 0xc0c4c0c400000000c0c0c0c000000000c0c0000000000000c080c08000000000c000cccc00000000c000c000000000008c8c88880000000088c888c8000000008888cccc00000000888888880000000088880000000000008880888000000000888000000000000088448844000000008800cccc000000008800880000000000
  | 3 => 0xc8c0c8c000000000c8c0c0c000000000c8c0880000000000c8c0000000000000c888c88800000000c888c00000000000c880c88000000000c800c80000000000c4c4c4c400000000c4c4444400000000c4c4000000000000c4c0c4c000000000c444c44400000000c444c00000000000c444000000000000c0ccc0c000000000
  | 4 => 0xcc88000000000000cc80cc8000000000cc80cc0000000000cc80000000000000cc44cc4400000000cc44cc0000000000cc44880000000000cc44000000000000cc08cc0800000000cc04cc0400000000cc00cc0000000000cc00000000000000c8c8c8c800000000c8c8c0c000000000c8c8888800000000c8c8000000000000
  | 5 => 0xccccc88000000000ccccc80000000000cccc888800000000cccc000000000000ccc8ccc800000000ccc8000000000000ccc4ccc400000000ccc4000000000000ccc0ccc000000000ccc0cc0000000000ccc0000000000000cc88cc8800000000cc88cc0000000000cc88888800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2401622420214120827d3113bebd793c006a2021393a907800504040227420e000a0808044e841c82693103bea9790d045222053952d01a09a4840ed881c4141349081db10388283ca63c72362b541049042064440620000844002722520300f1b962dfe5eea6002110009c89480c000020001112101007098b148d0a550
  | 1 => 0xbe00461420000141b7ca6be72362b5c36f90574e46406b06d82024880080820001a88084e4ea41e01f772d5bfdfdd7c006a2021393a907800d44042727520f001a80084a0a201a00140010001400300028002000280060008400025001001240b6a2c246fc53c48149418489d0a38902d88b080ad04e1270b9b358d0a5d0
  | 2 => 0xdbf49dd3dfd4bec7b7e92ba7b72075876c5212452840c10edf20ae9c8c80d609ae1357291a14ae135800aa401000483ffbdfffed7ff7ff7ffafbfbfdd8bdf1ffe577f7b1b15be1ffcaefef6362b7c3fc111a5480404507ff2bbfbd8d8adf0ff044695201011417da3deecddcbcecefb85dddac6852f85f60b3bb1050a1b0
  | 3 => 0xfff5f7f7fbb17be3ffe9afaff7207787ff579fddaac5cd8ff8a634ab50818a1ffe577f7b1b15be1ff888fae41202683ff95dfdec6c56f85f60b3bb1050a1b0dbfe9ddbdfdebedfb63d19329cbd68bf6c7a3265397ad17edff4aededcd1d6d9ada8d5a4ecea65f35b51ab49d9d4cbe686a3061393a917edfa4ee9efea5f63
  | 4 => 0xff0e469d201a1159ffdeefff6376b7f3ff3d9ffc82ed4de7f87234e900d08acbedbef7e6eefe77f7db7defcdddfcefefb6fbdf9bbbf9dfdf0d670e372752afbecb677e20ab43797d96defc49df8efafb2d9df882ad0de5f05230e100500acfff5f7f7fbb17be3ffe9afaff7207787ffd7dfdfeec5ef8ff8a634ab50818a1
  | 5 => 0x3fffffffffffffffffeff7ffb77ffbbffffffffffffffffffe3d9d3adcbd6abfffffdfffeeedefeff8f634eb50d18adfffffffffffffffffe3d9d3adcbd6abfffffdfffeeedefeffeff3ffb55db9bdff1ec69d6a1a315bffdeefff6376b7f3ff3d9ffc82ed4de7ff7bbffd8ddadfc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x24886031c285185fff70fdfb8d8fb6bffee1fbf71b1f6d6bfc4397ee162adad5b0012cc00404315f970dd7b8d0fb080100100060a04411525c3618e343cc2280300c000402801ffff9fffbedeff680922180c70a146157e5c375ee343ec2ffbfcbffc7476eb15b0601d1808058021f2218af70a15617fdfe5ffe3a3b758
  | 1 => 0x1ff7f97ff8e8edd6000000000000000000000000000000000040340038b8914fff7ff7ffcfafddf7f6dde7f38f5eb9e8000180010484025783779d423d7aa7aa068f228472f04f40000c00082420129403bc6811e9d525d7f8872fdc2c55b4008008003050220949e21c1c70b146d7fffe7ffefb7bfda
  | 2 => 0xad8778f8e3d3ae4a500ef1a047a754940000c000824201280023c0811c9c125ffbffbffe7d7eefa0008f020472704940922180c70a14611525c3618e343cc2ffffcfffdf6f7fb404910c063850a3080100100060a0441000000000000000000000000000000015b0601d180805803feff2fff1d1dbac0000000000000000
  | 3 => 0x280778d023d3aa4a500ef1a047a754940000c00082420128000180010484025024cfe133fbbd3ce0088f8207777269c0011e0408e4e09280023c0811c9c125fdb779fce3d7ae7bfb6ef3f9c7af5cf40000c0008242012bc1bbcea11ebd53dfdb779fce3d7ae7a0008f020472704940000c00082420129423be681dfddda7
  | 4 => 0x40340038b8914ea068f228472f04f540d1e4508e5e09e8000180010484025fdb779fce3d7ae7aa068f228472f04f40000c00082420128000180010484025527cff173fbfd3ffab68f279c72f0cf540d1e4508e5e09e80001800104840252a4ffed33ffbfbce508ef9a077f7769c0922d80cf2e347380201a001c5c48a7
  | 5 => 0x111f040eeee4d380223e081dddc9a70248b6033cb8d1ce008068007171229de9ffff5cffffeff80201a001c5c48a7fdb779fce3d7ae7a0000600041210095e0dde7508f5ea9ea81a3c8a11cbc13d000030002090804aa4f9fe2e7f7fa7fd41d1f450eefe4df81245b019e5c68e7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1441400051040001041400041040001040800041000000841400021040000840800021000000001400000040000000c0000002000000040000000
  | 1 => 0x120410000e10500034414000c10500028414000a10400028408000a100000244100009102000244000008104000184140006104000184080006100
  | 2 => 0x12034814440e2050e01881438022050d02881434022050a01881428062040a008810180220506008810008d105002304140049105001244100048105
  | 3 => 0x34448205d102081740022059101081634042048c01481140092054d0208113009204491208152448204
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 94 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 30 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 94 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 94 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 94 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 94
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
  | 3 => 2
  | 4 => 146
  | 5 => 470
  | 6 => 98
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x6cc3333a45f0dc16
  | 4, 0 => 0x3ed6775c3eb51b353e2be3033da9a8683d38c5373c5751923bcfa7ef3b27019b3b0970323a54d03239beca3a39aa141c3964b22f37a26953325518583129bb8c3085bd5c30620219301e10162be8df5f2ba375612b0365c2283ef2b227e5840c26c976d126c73e2424da9b882406545e20c9936a1e0fccd11d6510bb1bfa49521a8406091951888918df6a5c17e29c4d17de636a178910f8149f0dd3148a57b514183988140e60c413b4dc0b13173296129753fb123e21551179676a0f5e72000ebb7cd70e77a6920e0e8b170db00a0a0b0fd1d40a79ccd90a766b9c09b075be09345bdf083c87a20803984507b9aadf0484900902f27a0b0171947e008c649b
  | 4, 1 => 0xb4b11a88b222229eaa96fdd3a8265f10a7e41215a496d4eaa19ced2d9aa4501197d05f5796e902669685bb5095dd1f3d94fdfb17936f85f793278c7f90772db08e5114768e4f33ce8cf67d608b9f0eb48851d18985a353ee850c982184d68e958377327f822df0777c1a42a07c174fe8773785c071dc93337090a6966fca1d0e6c5da3c96bc9464d6af1906b699f56ea695e508d66b63986668c1cf2641d0529630558e262bf2d48619db70c610b9abc5f56f97c5f55d4555d97f1bb5af2825f58d0c0e755a3ad5b523452195055bef54edeae0b4dd004ef4aaa60a74a4719914921eaff492184ca4782af564483f61343df410442f622f8429fc9e74187c196
  | 4, 2 => 0xffb4b230fd0c8528fc26e483f232a331e414c266e21bc0fcd7e9caffd4907348d105d7f3d0616368c7c9fdb5c74f2189c5d6bd9bc3c312d0bfe01876bbc4f686b6bf009bb520dbe1
  | 5, 0 => 0x137bb11b12a8e0bf127cd6ab11f4bb0711a4e2bb1150a63b102d35150fe2fa630f5e72000eb480470e823aa10e77a6920d66cd430cddb1e70cc560570c7ab8130c6634560bf3cd4e0b0fd1d40aff9b5c0af5ad7a09fa00ee09c52bdc09b075be0930a21908e5a56908e02b2708d813e3089faa5707e3695d072a645b06c78c5406ab43c2062e1126060eac0a058cc24c0533e27d048dc67d0488b751047765c004494caa0418fa5304131bbc03e669cf03d5821c0384725a0376c4c203463ffe032a173203138a9c02bdbaaa02b4d6190247ecf20203cff001d2433001a99b1e017f964d0157172e00c7477f00b49e9d007a6feb006cb1a9006863bb00381040
  | 5, 1 => 0x28f60398280dd0742781fcd12781bfd626ddbda226b5211326748b72264c00db2601174425c5989225b015b324f8544124951174242fd473242ed2c423dcfded22ba8f0222630b6e22351e5421c5a8a021aab17b215fa54e2118ae69209aaa68208e500b20583fd820581f1d2031236d1f2312d71e8512071e7f7fd41ddfc1c61db8cd671da22d4a1cbf734c1ca26d8b1be83fad1bd379941b3e0d731ae1cb8119d6d85619b7707d1957297a19518889192de897190013b718f19c9317b18e52178910f81763b5f417210ed9165a1b9b163fe638163856a715e8d95615b46e14157e3d261529538014ceb10614aa2b37148a57b5147700201423842313a7ccd0
  | 5, 2 => 0x413d57a240760ed2403e96d64028e2653fe71c2e3fd07eb03fa96daa3f10c25b3eef31733defb4dc3de6b5573cdb77ca3cd750453cc6461b3c7626ce3b1a40b23af7f20d3a867d2f39b4a82b39aa141c398179d23964b22f38a4f5da37713cc93726cee2366375ab357786ed352ab6da34e136053455002a342366cb33d86618339f4a32336e0cc6330cd3603273c795325cce0632598d2e319c44d730c22d4330b4923130050dce2fe090cc2f5c35f72f18d7592f0e13082eb6dfe42ea9324c2e9564472e45f8262e410b842d69fa812d5903e42d498a232d3ced652c72ec232c1d2b492bbc07d82ba375612b5b24b12ab4d8a52a0057e729f4813528f83c45
  | 5, 3 => 0x5eb945be5e4e4d005e3996e25e375e355dfe6d465dcb10945d368bc35d05b8a35ca8436f5bb288385b3434d45b1bb7a05b197ef35b0f4d7a5af4ca995ae5b4015aaddc165aa1b12559919edb58819eaa57e1129b57d5af0c573a08fe5737288056e6338e565486cc5641578255bf5acf55a9b590545f5575542aa9cf53eb4a2c523452195227ec0b51ce617851936d9f5129eb035090cbdc4fddd6ff4f9d74b14f2419584dfd0fc24d0730a44ccc3ccb4c9c0be94b5bd0394ada67a84a45999a4936bc5248b1777a488e310647a02812471f2cc346f6eabc46a6cac14689955a467bc6c246398496453d3fa64483f613446f8b7e4454396542e3fbdc419e8119
  | 5, 4 => 0x7a5447857a4231367a3f37f879c7550a79b11e2c792e35e3791b895d78ab15d8782b8d2d77aef81f7760bb017739cdfa773785c0769e3a3475d6a23c74e9ed5874a47684746929dc741b38ca72998a2d721392af717684a47136f600712ae15d70bbcc32706fad306ff59f176f48cc3c6e5c4b406e5453ec6ddaa9ad6dd871006ccf21006c76ea646c6fc52c6b8e3b6d6b2e6e436b1c52a96a801b8d6a1a3a456a100b6169ab6ca6691378d9687281b667e3497967bfa836668c1cf265f5896465bf95f86550694c64f67adb644c4d5c62fe8f0961adade661777cf860b48edf60993cc6607d8f5260548c4c6010fbdc5f6fbdc85f279ffd5f09e1145ee7827e
  | 5, 5 => 0x9f3956f69dd20f5e9c7088c29b62bb179aafd0da99e1100f99d328bb992a66e5990d1737990ade8a96873497965bb2d295dd1f3d95b9345695733944952ffc24951d62e894f019399292658e91eb1265912ef0b990ae2d3d9092db249068cb509006a2f98fe67a188fdace708fd5eee38f213e5b8e5114768e0288b38d00cf938c69466f8c0f206f8bad52a08b2dd3328adf525f8a99574d8a03fee0897659218914246188d4b79c8857357d8801392e875c02d58645a6e585a353ee85033e2183562ab0825cb57d823a8cc58226ed9c81b628ac80ff44f4803a06ed7f8af7097f09620a7f0613327d9c0cae7d9584a97d7d53867c04c3547ad117e07a935061
  | 5, 6 => 0xda3b4ca0d986f6d3d8ec070bd809f9e7d6f9c2fdd6d89231d692971fd642a09fd0577dd3d01fa27ecddb9c4eccf1932bc9349545c73d0f5cc68396d9c680d2f5c605f6c9c57deba5c46d6471c275de88c1288f17c06269aebf9df3efbf9c529dbdefea06bd903613bbfb151dbbbd30ebbba4c79ebae50b49ba887c6cba4d93beb993827ab8ce55fab850d3dbb7256a2fb6f4d43bb64ead20b6094b33b4e6080db3d7b121b2862e26b2342b23b222229eb19de299af849567aef7cedbaad2c63aaa32d6b4aa309e07a9a74d8da95e2ceaa8286110a7e41215a78d768ca6def3d3a457c877a40087caa375ca3fa2abfe32a293288ba261784ea1b89aa19f8d6960
  | 5, 7 => 0xfee82b36fec213abfaddb9c3f78597fff6fd6169f52131caef932b29ee8b73a9ed89d471ecabb608eb8c6785ea474fd3e895262ee6ee7299e21bc0fce0ddeeffdebae1e9de6c7defdca76d0fdc1490a2dbcf2eb5dab85e08
  | 6, 0 => 0x81255e6f7de1d6c3793266ce74e1404172998a2d6dd871006c76ea646b691cb96b2e6e436b1518216ac9075c691378d96911402c6721c39f64f67adb6262f8cb60b48edf60993cc65c15821157e1129b55a9b590536def7a51bc8a4e501d69794f184b374d0730a44c43d63a4955b69547f1bb25446f8b7e43afcf29422b9d55413d57a240760ed24002717f3e5b14b93da813b83c7626ce33996d3f3344030d31e896f12eede4202eaafd2e2d3ced6524310b71222e4dad1c34c2f11b07170c163fe638150aa9b1148a57b511d0b246111733240eb480470d4c12640cddb1e70aa6990609e6c5b009b075be078ee92306f1e069031f0b650136efd500727a16
  | 6, 1 => 0xfe4c59c8f8143216f5cbfa34debae1e9dca76d0fd7e9caffd7d5100fd15d78d0cd33f89fccd9ef33c46d6471c275de88c1b62233be123592b6f4d43bb53db003b222229eae60a35aacadceb1ac1af244a5aed7779e0b11ea94f01939912ef0b990ae2d3d9068cb508fa90efb8fa455918d00cf938ca045fc8c84f3e38af6e2f8843c08be823a8cc5
  | 7, 0 => 0x60b48edf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x28a
  | 4, 0 => 0x638a0710000a20196ab732c02865b2de79b040360ad81947cdb642a31485cc8192d4b2c0e2bc0213009d0681c75471d0
  | 4, 1 => 0xcef544204668008212cc32c7d0a5654ac5b2c8619908ace55861d0943ba7cc15820c80d10d6d882b2492e90189db2d58
  | 4, 2 => 0x129028108e486411869581d12b0
  | 5, 0 => 0x9d260308358200841a0027c251810e2c049d7c808248808b4820580c100004201031a6a121a0042166580c61c2483036
  | 5, 1 => 0x2c80425c2c8b2880110da2c809668400139038e891cc70671f51046800d100455b0431da00110380044e840d4215a1c3
  | 5, 2 => 0x8d6040d22084805c81ce098080188052200096442008692cc35c11015928430041b52084886900170922020000c3190
  | 5, 3 => 0x1249605f1da6821100820480874b21031125c00157841a8006691000002499111201484a1208f3905c11c6409480207
  | 5, 4 => 0x1002004522253084010831120251803021d74460846524020521c10b319a4824c085511121810358e85d002581088048
  | 5, 5 => 0xc79484814801870124884a820804a8c819200239220000240854821248004800c4442005d95161c3100417059557192
  | 5, 6 => 0x49220284848868808342854618201222518184405a4882925481827084817c81c4306640499008008cc80c320219a601
  | 5, 7 => 0x2100090040422081042c8208904208480
  | 6, 0 => 0x1173000024840830000821021001041010841040002122000800824821125c404200038200c14e08808231a102504480
  | 6, 1 => 0x10410420400001201220011210210404220421220008c00e082
  | 7, 0 => 0x4
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_338 roots_338 5 s ws hint
  | 1 => checkCutEntry dom_375 roots_375 4 s ws hint
  | 2 => checkCutEntry dom_399 roots_399 5 s ws hint
  | 3 => checkCutEntry dom_415 roots_415 4 s ws hint
  | 4 => checkCutEntry dom_430 roots_430 6 s ws hint
  | 5 => checkCutEntry dom_438 roots_438 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_439 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_338 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_375 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_399 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_415 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_430 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_438 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_439 == dom_439) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_439 goalM u ys) : RunD dom_439 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_439 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 87 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 87 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_216 : ∀ i, 216 ≤ i → i < 231 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 216 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 231 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 z5_144) (range_split z5_168 (range_split z5_192 z5_216))))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 89 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 17 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 89 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 9 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 0 = true)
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
def RootG (s : Nat) := ((roots_439.map (· &&& dom_439)).sublists.all
  (rootCheck dom_439 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_439 roots_439 goal_439 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_439

theorem low_439 : Lower dom_439 roots_439 goal_439 8 := S_439.noCircuit

def dom_485 : Nat := 0xf0f0f0f00000000
def goal_485 : Nat := 0x8040c00000000
def roots_485 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_485 : Lower dom_485 roots_485 goal_485 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c00000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_338

def dom_533 : Nat := 0xf0f000000000
def goal_533 : Nat := 0x704000000000
def roots_533 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_533
def pairsG : List (Nat × Nat) := [(36, 38), (37, 45), (36, 44), (47, 46), (47, 45), (39, 38), (36, 45), (36, 46), (37, 38), (39, 46), (37, 44), (39, 45), (47, 44), (47, 38), (37, 46), (39, 44)]
def r1sG : List Nat := [0x24, 0x25, 0x24, 0x2f, 0x2f, 0x27, 0x24, 0x24, 0x25, 0x27, 0x25, 0x27, 0x2f, 0x2f, 0x25, 0x27]
def r2sG : List Nat := [0x26, 0x2d, 0x2c, 0x2e, 0x2d, 0x26, 0x2d, 0x2e, 0x26, 0x2e, 0x2c, 0x2d, 0x2c, 0x26, 0x2e, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727262626, 0x2f2f2f262626, 0x2f2f2f2c2c2c]
def goalM : Nat := goal_533 &&& dom_533
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9cfc66c5501ff582
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000c0c000000000a0a000000000505000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3018ba38ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdede63a90852f7ad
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_533 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_533 goalM u ys) : RunD dom_533 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_533 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_533.map (· &&& dom_533)).sublists.all
  (rootCheck dom_533 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_533 roots_533 goal_533 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_533

theorem low_533 : Lower dom_533 roots_533 goal_533 4 := S_533.noCircuit

def dom_552 : Nat := 0xf0f0f0f000000000
def goal_552 : Nat := 0x7000704000000000
def roots_552 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_552 : Lower dom_552 roots_552 goal_552 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c000000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_375

def dom_553 : Nat := 0xf0f0f0f000000000
def goal_553 : Nat := 0x7000704000000000
def roots_553 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_553
def pairsG : List (Nat × Nat) := [(52, 60), (36, 38), (54, 62), (37, 45), (36, 44), (53, 61), (63, 61), (63, 62), (47, 46), (47, 45), (39, 38), (54, 38), (36, 60), (36, 45), (36, 46), (52, 62), (52, 61), (37, 61), (37, 38), (47, 61), (53, 60), (52, 38), (55, 61), (55, 62), (53, 45), (47, 62), (52, 44), (39, 46), (54, 46), (37, 44), (39, 45), (54, 60), (47, 44), (63, 46), (63, 45), (47, 38), (55, 38), (63, 60), (36, 62), (36, 61), (54, 61), (37, 60), (39, 61), (37, 46), (52, 45), (52, 46), (39, 62), (53, 62), (53, 38), (54, 44), (39, 44), (55, 46), (53, 44), (55, 45), (47, 60), (55, 60), (63, 44), (63, 38), (37, 62), (53, 46), (54, 45), (39, 60), (55, 44)]
def r1sG : List Nat := [0x34, 0x24, 0x36, 0x25, 0x24, 0x35, 0x3f, 0x3f, 0x2f, 0x2f, 0x27, 0x36, 0x24, 0x24, 0x24, 0x34, 0x34, 0x25, 0x25, 0x2f, 0x35, 0x34, 0x37, 0x37, 0x35, 0x2f, 0x34, 0x27, 0x36, 0x25, 0x27, 0x36, 0x2f, 0x3f, 0x3f, 0x2f, 0x37, 0x3f, 0x24, 0x24, 0x36, 0x25, 0x27, 0x25, 0x34, 0x34, 0x27, 0x35, 0x35, 0x36, 0x27, 0x37, 0x35, 0x37, 0x2f, 0x37, 0x3f, 0x3f, 0x25, 0x35, 0x36, 0x27, 0x37]
def r2sG : List Nat := [0x3c, 0x26, 0x3e, 0x2d, 0x2c, 0x3d, 0x3d, 0x3e, 0x2e, 0x2d, 0x26, 0x26, 0x3c, 0x2d, 0x2e, 0x3e, 0x3d, 0x3d, 0x26, 0x3d, 0x3c, 0x26, 0x3d, 0x3e, 0x2d, 0x3e, 0x2c, 0x2e, 0x2e, 0x2c, 0x2d, 0x3c, 0x2c, 0x2e, 0x2d, 0x26, 0x26, 0x3c, 0x3e, 0x3d, 0x3d, 0x3c, 0x3d, 0x2e, 0x2d, 0x2e, 0x3e, 0x3e, 0x26, 0x2c, 0x2c, 0x2e, 0x2c, 0x2d, 0x3c, 0x3c, 0x2c, 0x26, 0x3e, 0x2e, 0x2d, 0x3c, 0x2c]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x272727262626, 0x2f2f2f262626, 0x363636262626]
def goalM : Nat := goal_553 &&& dom_553
def NN : Nat → Nat
  | 4 => 12
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xea1188e0e811d8ace695451e8cca9c037c82423a697ea21d654c5ef643c1f76b2db138bd24b750b322b7991f0b81b5db
  | 5, 0 => 0x7e81f9ce6b0a7e9124b750b3
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x98754a9834b9864b9854c9864a9524a86149850498544a9854c9854a8514
  | 5, 0 => 0xa9864a986550a9854
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0f00000000000f0f0a0a000000000f0f0000000000000f000f00000000000c0c0c0c000000000c0c0000000000000a0a0a0a000000000505050500000000050500000000000004040404000000000303030300000000000f000f0000000000000f0f000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5bfbb13f97f98be5fffffe7fffff1fdb6eeec4da57c623941a00017810401e073ee453fdac80fc4a754026d21801189bff738fdaf781fa080118e04a10fc0b900231009421880520040201200010083046eb0094dfc0efe5fffe87efbfe1fa4444ec96a0e771a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7dfeffe7ffdbf3fd69c1afc987b765da93031f820b6e4397eff7ff3ffedf9fe8e09e85a1aa4cd86080180800501010840805611052c89a37eff53ddf5a6ecba4c0c260829090851c13d0b435499b0dc7d85e97956cc9e4100800c001206015b3f381f7d246f1a
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc3494b389d8ca086877be1d87e81f9ce641a830d43dc31fb
  | 5, 0 => 0xf4861c3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x160
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_375 roots_375 4 s ws hint
  | 1 => checkCutEntry dom_533 roots_533 4 s ws hint
  | 2 => checkCutEntry dom_552 roots_552 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_553 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_375 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_533 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_552 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_553 goalM u ys) : RunD dom_553 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_553 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
def RootG (s : Nat) := ((roots_553.map (· &&& dom_553)).sublists.all
  (rootCheck dom_553 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_553 roots_553 goal_553 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_553

theorem low_553 : Lower dom_553 roots_553 goal_553 6 := S_553.noCircuit

def dom_574 : Nat := 0xff00ff00000000
def goal_574 : Nat := 0x8004c00000000
def roots_574 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_574 : Lower dom_574 roots_574 goal_574 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_399

def dom_588 : Nat := 0xff0000000000
def goal_588 : Nat := 0x740000000000
def roots_588 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_588
def pairsG : List (Nat × Nat) := [(40, 44), (40, 42), (41, 45), (43, 42), (47, 46), (47, 45), (40, 45), (40, 46), (43, 46), (43, 45), (41, 44), (41, 42), (47, 44), (47, 42), (41, 46), (43, 44)]
def r1sG : List Nat := [0x28, 0x28, 0x29, 0x2b, 0x2f, 0x2f, 0x28, 0x28, 0x2b, 0x2b, 0x29, 0x29, 0x2f, 0x2f, 0x29, 0x2b]
def r2sG : List Nat := [0x2c, 0x2a, 0x2d, 0x2a, 0x2e, 0x2d, 0x2d, 0x2e, 0x2e, 0x2d, 0x2c, 0x2a, 0x2c, 0x2a, 0x2e, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2b2b2b2a2a2a, 0x2f2f2f2a2a2a, 0x2f2f2f2c2c2c]
def goalM : Nat := goal_588 &&& dom_588
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe64837d7047cc91f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000cc0000000000aa0000000000550000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030b338ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7f5699a0264fd9b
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_588 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_588 goalM u ys) : RunD dom_588 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_588 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_588.map (· &&& dom_588)).sublists.all
  (rootCheck dom_588 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_588 roots_588 goal_588 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_588

theorem low_588 : Lower dom_588 roots_588 goal_588 4 := S_588.noCircuit

def dom_607 : Nat := 0xff00ff0000000000
def goal_607 : Nat := 0x7000740000000000
def roots_607 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_607 : Lower dom_607 roots_607 goal_607 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc0000000000, 40, 42)] (by decide +kernel) (by decide +kernel) low_415

def dom_608 : Nat := 0xff00ff0000000000
def goal_608 : Nat := 0x7000740000000000
def roots_608 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_608
def pairsG : List (Nat × Nat) := [(40, 44), (57, 61), (40, 42), (56, 60), (58, 62), (41, 45), (63, 61), (58, 42), (43, 42), (63, 62), (47, 46), (47, 45), (56, 62), (56, 61), (41, 61), (40, 60), (40, 45), (40, 46), (56, 44), (43, 46), (47, 61), (43, 45), (58, 46), (41, 44), (58, 60), (47, 62), (56, 42), (41, 42), (59, 61), (57, 60), (57, 45), (59, 62), (47, 44), (59, 42), (63, 46), (63, 45), (47, 42), (63, 60), (40, 62), (40, 61), (57, 62), (58, 61), (43, 61), (41, 60), (41, 46), (56, 45), (56, 46), (43, 62), (59, 46), (59, 45), (57, 44), (59, 60), (57, 42), (58, 44), (47, 60), (43, 44), (63, 44), (63, 42), (41, 62), (58, 45), (43, 60), (57, 46), (59, 44)]
def r1sG : List Nat := [0x28, 0x39, 0x28, 0x38, 0x3a, 0x29, 0x3f, 0x3a, 0x2b, 0x3f, 0x2f, 0x2f, 0x38, 0x38, 0x29, 0x28, 0x28, 0x28, 0x38, 0x2b, 0x2f, 0x2b, 0x3a, 0x29, 0x3a, 0x2f, 0x38, 0x29, 0x3b, 0x39, 0x39, 0x3b, 0x2f, 0x3b, 0x3f, 0x3f, 0x2f, 0x3f, 0x28, 0x28, 0x39, 0x3a, 0x2b, 0x29, 0x29, 0x38, 0x38, 0x2b, 0x3b, 0x3b, 0x39, 0x3b, 0x39, 0x3a, 0x2f, 0x2b, 0x3f, 0x3f, 0x29, 0x3a, 0x2b, 0x39, 0x3b]
def r2sG : List Nat := [0x2c, 0x3d, 0x2a, 0x3c, 0x3e, 0x2d, 0x3d, 0x2a, 0x2a, 0x3e, 0x2e, 0x2d, 0x3e, 0x3d, 0x3d, 0x3c, 0x2d, 0x2e, 0x2c, 0x2e, 0x3d, 0x2d, 0x2e, 0x2c, 0x3c, 0x3e, 0x2a, 0x2a, 0x3d, 0x3c, 0x2d, 0x3e, 0x2c, 0x2a, 0x2e, 0x2d, 0x2a, 0x3c, 0x3e, 0x3d, 0x3e, 0x3d, 0x3d, 0x3c, 0x2e, 0x2d, 0x2e, 0x3e, 0x2e, 0x2d, 0x2c, 0x3c, 0x2a, 0x2c, 0x3c, 0x2c, 0x2c, 0x2a, 0x3e, 0x2d, 0x3c, 0x2e, 0x2c]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x2b2b2b2a2a2a, 0x2f2f2f2a2a2a, 0x3a3a3a2a2a2a]
def goalM : Nat := goal_608 &&& dom_608
def NN : Nat → Nat
  | 4 => 12
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe9263eeac7f23a90c484acd7ba4c230db9c2f26eb09f03f46c8a91bb5ee47a381fd5ddb30c06acc90ab50bda0435f488
  | 5, 0 => 0x73bc8b8e5f9d9d5d0435f488
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x98544a8614a9834c9864a9524b9854a8514c985498754b986498504a9854
  | 5, 0 => 0xa986550a98640a9854
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00f00000000000ff00aa0000000000ff00000000000000f000f00000000000cc00cc0000000000cc00000000000000aa00aa000000000055005500000000005500000000000000440044000000000033003300000000000f000f00000000000000ff0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6b7f633ff7543edafffffe7ffff8fff5acfd8cbbd510cb681a0001e810807205beb863f93780fd09656045d228005a1df7e74ffeae13d88410316002a3d84e882062000544309810400400028001209051e701b21fc0bfe5fffe17ef7f8df94c09cd10abbcd25
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7defffedf3fffe7b38955fd1e663f4f451223f82cc43c96bef7fff6f9ffff3da611d1568e4a1794080102810400242020089a2140c5a18bbfeecbbd7e74bce94488960a30092184c23a2ad1c942f2967b8baa5c6d7a1ac1080009060000c26bb7701f4cef0da5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7b3d8688661cb4af5f9d9d5d4a5b180f448de7bf152a9b43
  | 5, 0 => 0x344f23d7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x184
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_415 roots_415 4 s ws hint
  | 1 => checkCutEntry dom_588 roots_588 4 s ws hint
  | 2 => checkCutEntry dom_607 roots_607 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_608 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_415 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_588 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_607 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_608 goalM u ys) : RunD dom_608 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_608 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
def RootG (s : Nat) := ((roots_608.map (· &&& dom_608)).sublists.all
  (rootCheck dom_608 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_608 roots_608 goal_608 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_608

theorem low_608 : Lower dom_608 roots_608 goal_608 6 := S_608.noCircuit

def dom_617 : Nat := 0xffff00000000
def goal_617 : Nat := 0x744c00000000
def roots_617 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_617 : Lower dom_617 roots_617 goal_617 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 38, 39)] (by decide +kernel) (by decide +kernel) low_264

def dom_626 : Nat := 0xffff000000000000
def goal_626 : Nat := 0x7008000000000000
def roots_626 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_626 : Lower dom_626 roots_626 goal_626 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa000000000000, 50, 51)] (by decide +kernel) (by decide +kernel) low_276

def dom_633 : Nat := 0xffffffff00000000
def goal_633 : Nat := 0x7008744c00000000
def roots_633 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_633 : Lower dom_633 roots_633 goal_633 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc00000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_439

def dom_634 : Nat := 0xffffffff00000000
def goal_634 : Nat := 0x7008744c00000000
def roots_634 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_634
def pairsG : List (Nat × Nat) := [(52, 60), (40, 44), (36, 38), (33, 35), (54, 62), (50, 51), (32, 34), (57, 61), (37, 45), (40, 42), (36, 44), (56, 60), (49, 51), (58, 62), (41, 45), (53, 61), (63, 61), (58, 42), (43, 42), (63, 62), (39, 35), (59, 51), (47, 46), (50, 34), (47, 45), (39, 38), (55, 51), (54, 38), (43, 35), (36, 60), (56, 62), (32, 35), (32, 44), (36, 45), (56, 61), (36, 46), (41, 61), (49, 61), (52, 62), (40, 60), (48, 51), (48, 60), (32, 38), (33, 51), (32, 42), (50, 62), (52, 61), (40, 45), (40, 46), (37, 61), (33, 45), (56, 44), (43, 46), (37, 38), (47, 61), (49, 35), (43, 45), (53, 51), (53, 60), (58, 46), (52, 38), (41, 44), (41, 35), (55, 61), (48, 34), (40, 34), (50, 42), (58, 60), (58, 51), (55, 62), (33, 34), (43, 51), (53, 45), (50, 38), (47, 62), (52, 44), (39, 46), (56, 42), (41, 42), (37, 35), (59, 61), (54, 46), (37, 44), (57, 60), (39, 45), (57, 51), (50, 35), (36, 34), (54, 51), (54, 60), (39, 51), (57, 45), (59, 62), (54, 34), (39, 34), (55, 35), (47, 35), (47, 44), (59, 42), (58, 34), (63, 46), (63, 45), (43, 34), (47, 38), (55, 38), (47, 42), (59, 35), (63, 51), (63, 60), (40, 62), (48, 62), (48, 61), (40, 61), (33, 61), (36, 62), (32, 51), (32, 60), (36, 61), (32, 46), (32, 45), (36, 42), (40, 35), (52, 51), (48, 35), (48, 44), (54, 61), (37, 51), (37, 60)]
def r1sG : List Nat := [0x34, 0x28, 0x24, 0x21, 0x36, 0x32, 0x20, 0x39, 0x25, 0x28, 0x24, 0x38, 0x31, 0x3a, 0x29, 0x35, 0x3f, 0x3a, 0x2b, 0x3f, 0x27, 0x3b, 0x2f, 0x32, 0x2f, 0x27, 0x37, 0x36, 0x2b, 0x24, 0x38, 0x20, 0x20, 0x24, 0x38, 0x24, 0x29, 0x31, 0x34, 0x28, 0x30, 0x30, 0x20, 0x21, 0x20, 0x32, 0x34, 0x28, 0x28, 0x25, 0x21, 0x38, 0x2b, 0x25, 0x2f, 0x31, 0x2b, 0x35, 0x35, 0x3a, 0x34, 0x29, 0x29, 0x37, 0x30, 0x28, 0x32, 0x3a, 0x3a, 0x37, 0x21, 0x2b, 0x35, 0x32, 0x2f, 0x34, 0x27, 0x38, 0x29, 0x25, 0x3b, 0x36, 0x25, 0x39, 0x27, 0x39, 0x32, 0x24, 0x36, 0x36, 0x27, 0x39, 0x3b, 0x36, 0x27, 0x37, 0x2f, 0x2f, 0x3b, 0x3a, 0x3f, 0x3f, 0x2b, 0x2f, 0x37, 0x2f, 0x3b, 0x3f, 0x3f, 0x28, 0x30, 0x30, 0x28, 0x21, 0x24, 0x20, 0x20, 0x24, 0x20, 0x20, 0x24, 0x28, 0x34, 0x30, 0x30, 0x36, 0x25, 0x25]
def r2sG : List Nat := [0x3c, 0x2c, 0x26, 0x23, 0x3e, 0x33, 0x22, 0x3d, 0x2d, 0x2a, 0x2c, 0x3c, 0x33, 0x3e, 0x2d, 0x3d, 0x3d, 0x2a, 0x2a, 0x3e, 0x23, 0x33, 0x2e, 0x22, 0x2d, 0x26, 0x33, 0x26, 0x23, 0x3c, 0x3e, 0x23, 0x2c, 0x2d, 0x3d, 0x2e, 0x3d, 0x3d, 0x3e, 0x3c, 0x33, 0x3c, 0x26, 0x33, 0x2a, 0x3e, 0x3d, 0x2d, 0x2e, 0x3d, 0x2d, 0x2c, 0x2e, 0x26, 0x3d, 0x23, 0x2d, 0x33, 0x3c, 0x2e, 0x26, 0x2c, 0x23, 0x3d, 0x22, 0x22, 0x2a, 0x3c, 0x33, 0x3e, 0x22, 0x33, 0x2d, 0x26, 0x3e, 0x2c, 0x2e, 0x2a, 0x2a, 0x23, 0x3d, 0x2e, 0x2c, 0x3c, 0x2d, 0x33, 0x23, 0x22, 0x33, 0x3c, 0x33, 0x2d, 0x3e, 0x22, 0x22, 0x23, 0x23, 0x2c, 0x2a, 0x22, 0x2e, 0x2d, 0x22, 0x26, 0x26, 0x2a, 0x23, 0x33, 0x3c, 0x3e, 0x3e, 0x3d, 0x3d, 0x3d, 0x3e, 0x33, 0x3c, 0x3d, 0x2e, 0x2d, 0x2a, 0x23, 0x33, 0x23, 0x2c, 0x3d, 0x33, 0x3c]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x272727222222, 0x2b2b2b222222, 0x2f2f2f222222]
def goalM : Nat := goal_634 &&& dom_634
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 27
  | 6 => 31
  | 7 => 33
  | 8 => 10
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6aa13e97
  | 4, 0 => 0xc74b5c105095f6ae
  | 5, 0 => 0xfb15a5d9f6d2e722f5a2a38beedec6d2e4426873e3e7f6a9e029fbd8dd2419f0d498e9e4cf841024cedc11bdc2de3d02b1124eca96cc71dc9586619c8319be23801d81c06d8d03116974967665942c3453d97f52463975864591771f27c7b42c20b829c2144f6d7f0c3bc6fe
  | 6, 0 => 0xfc41df85f8391a44f2c617f6edec06d3e10b6b14d8e021e7c9b8bb2dc7257505bd80d73cb14665189b13a9df9357947d8c75cfe680fd9d7377db6fc476427be37116853b6620c2e24f95874942b4eb8a3ddada673658a8c434363c9e301a75c8249dfbe220c5663c1ddb9e2d11c90f4103f87c3d025ffba9023db49b
  | 7, 0 => 0xeb0f7b3ed129852fc3a8d7f5bbea86bdbb4a7542a98fc860a08b3c129feb2a979d5ba4a78ba0f7c58b01ad9d84bf332e81fc59fc7d7dfd3a7b1a95657411bf137024d30c69dc92b05f8f2c9f58ad68084cb8fbb447deea913afe4ed231d4b2803159b1092ea20c0c23ba810b0eec83ac0c640bd30c41c4c50854d8be075ad50f052b9ef5
  | 8, 0 => 0xc5ee96e7b433ea05b393d88aaa8f4c3c95a507ef88221edf45025efc3bd8c2aa048b280d009e3c06
  | 9, 0 => 0xbe37fa2f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | 9 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6e483
  | 4, 0 => 0xdc500440c404
  | 5, 0 => 0x8c1ac0af9841897d18358b040c415a40a20ac1c618960f60c4be820625e6e2622ee2c20579b8c0abb8c0c15f6e2c22f23061d72620c2bb8c1015
  | 5, 1 => 0x763062d771838cbc8c1665e188312ee307b163062c2bedc6085610620af23069979028c4b030c415
  | 6, 0 => 0xe6a91819a90618416cc18a18581cdc6065de69030581b8c1815e6606189b9b8c1866f520c189b3060c416e6b3030db99a4187607b71831799ad2066c520c105b34824c16
  | 6, 1 => 0x399ad20c6ee69062db99a416660723062d73483161607206189417a4181504183105790618626cd23030581e830625cd206185814818415cda90305b99828c36
  | 7, 0 => 0xe67148304e0f669060d800f520c12839bcd20660039b8c18a0de690605819c520c0b7379a418670733060c4c0cd20c50581ede690630398a4182607334824cc00733030d400e667062f334831437
  | 7, 1 => 0x39060c4bccd20c189c00cd2060a8399a46066066918302c0cd20c305b99a460c338399a40c360669060c2c0e66d4819800a41820af334830c3707b348c18c0e520c309b99a418a4b8399831436
  | 7, 2 => 0x399a418b6
  | 8, 0 => 0x7334819419a41815e6691831b99a41866e669060d81ecd20c5e6f34831b99c520c6e669062581ccc1835
  | 9, 0 => 0x1ccd20c5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccc888800000000cccc000000000000ccc0ccc000000000aaaaaaaa00000000aaa0aaa000000000aa00aa0000000000a0a0a0a0000000008888888800000000555f555f000000005555555500000000444444440000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff000000000000cccc00000000
  | 1 => 0xffffaaaa00000000ffffaaa000000000ffff000000000000fff0fff000000000ff55ff5500000000ff00ff0000000000fafafafa00000000fa00fa0000000000f5f5f5f500000000f555f55500000000f0f0f0f000000000f0a0f0a000000000f000fccc00000000f000f00000000000cccccccc00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x20001ffff75316bc895020001fff203020001d3cb343023c880020000cab203020001ffff71314b8895000001f7f2010c0021ff7dc3dd5e0e7f60830177dd188c0001ff7dc3dd5a0e7720010177dc18000001ef71829448061500010116d4080c0001bb3c4149520866200000759810000001ff7d41114a081500000177d00003fffe00823c22a5f188dffefe8823e7f3ffde00823c22a1f1809f7cfe8822e77200000082342021c0800200008822030dfffe00008ace94376afdfffe000dfcf1adbe44c186962df699dbfb5d0a67aeafdfec100e7d69b6596a67f6bae90957dc3ff22c34494d4c261779c9bb354474e000002c3441014800150000013540000
  | 1 => 0xfc02dfffff7ffffdfffe6b745ffff9b9fc00dfffff7fffbdfffa63745ffff9b13c00dd3cbb6b2b3d9e8863644cabb8b1e7253fffffbffdbaff7bc0de7f7fef973ffdfeff3beb6e9f7959f7dff9ef6ef702013eff1829649a69598094516f6a82e5261ff7ffbfdde0f7f6487a3f7dd59d00001ef71829448061500010116d4080fffdfbbbe7d6bf3f9e6bf7cfefdbaf773ffdfabb23c22e1f1849f7cfe9cb2e77e5241bb3e7969d209662404a2f598515c0001bb3c4149520866200000759810000001af34410148001500000135d000000001ab300000400004000000149000020001ffff75316bc895020001fff2030
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4e0c6c01956084b042802940d4383038440c6800152004b002002940442830300144639410027624183134484a4e22146eab8c218d718190c3c6c9369531d1a820a38020081101008146c0360101c18020a38020081101008146c0360101c18020a38020081101008146c0360101c1804e080c01856080904280090094301028df5c7fdff7eefeff7eb93fc9fefe3e7f915473de728e7e6f3c3936c96ace2e57014463dc70827667183134484ace2254b0b390220a1d0908a54ec2b72101cd834f080e4de5e0e0d74280190094b612684e080dc9e5e082d352a00d009eb0106c1bc007ffe8d6fb4779bd940b9bd6474e0b4007dde0c2f24758b114089ad6024c
  | 1 => 0xeebffc219f7985b8c7c6ebf6f539f9b9e4bff8201f3905b88746ebf66529f9b1e43ff800172904b886426bf46429b8b1b1f7f3b61a1f7f2cbd7ff6ff6b4fef97b1f7f3fe7a9f7f6fbd7ff6ff6bcfefd7b1f7f2361a1f7d2cad5ff2ff614fef93fefffdb39f7f9fb8ffffefffff79fdbfb0f7f0321a1f1d28ad5fe2ff6149ed93b1f7f3fe7a9f7f6fbd7ff6ff6bcfefd7b1f7f3fe7a9f7f6fbd7ff6ff6bcfefd7b0f7f1b21a1f1f28bd7fe6ff6b49ed97b0f7f0321a1f1d28ad5fe2ff6149ed93bbf7f7fffadfff6ffdfff6fffbdfefdfb0f7f0321a1f1d28ad5fe2ff6149ed934f4c6fddf5e2f6f75ab13d48defe327c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2107000000210600000021050000002104000000210300000021020000002101000000000800000000070000000006000000000500000000040000000003000000000200000000010000000000
  | 1 => 0xa100000000910800000091070000009106000000910100000081080000008107000000810600000081040000008102000000810100000061010000006100000000510100000041010000002108
  | 2 => 0xd107000000d106000000d104000000d103000000d102000000d101000000c107000000c106000000a108000000a107000000a106000000a105000000a104000000a103000000a102000000a101
  | 3 => 0x8c107000008c106000004910100000491000000048101000004810000000121080000011108000000e107000000e106000000e105000000e104000000e103000000e102000000e101000000e100
  | 4 => 0x280620100028062000002805201000280220800028022070002802206000280220100024062010002006201000200220100018022010001002201000008d108000008d107000008d106000008c108
  | 5 => 0x380a207000380a206000380a20100038092010003808201000380620100038052010003804201000380220800038022070003802206000380220100034492010003448201000340a2010003406201
  | 6 => 0x588d208000588c2080005811208000580c2080005809208000508d208000480e208000480a2080004802208000440e208000440a208000408d206000404920100038492010003848201000380a208
  | 7 => 0x35008208003400920700340092060025402208002500d208002400d2060024005201002348c208002348c207002348c206001440220100140092010012448201001244820000124022010012002201
  | 8 => 0x940140e301540240e3011a0440e308142348c306141244830100354082080035009208
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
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
  | 4 => 2
  | 5 => 69
  | 6 => 523
  | 7 => 298
  | 8 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9ceb439397611fb0
  | 5, 0 => 0xdb7edca6d5f4b8c3d31835edd129852fd10942f7cc957ad6c808196ac138e4c9be37fa2fbca87372bc8888ffbc4cf36abc19890bbbea86bdb98642e3b7d62b83b4d1ec47a8b87268a2ca46979a0eb7fe9819a7c49700a2da952966ac9484941b8f5b084d8eaa97188ab1a292895fe92588def8e984bf332e7ed69dc47cb7eecf675cbd6c66f5f01964c977446045e5275f3f53615afef2fc58ad68084d6cd7534b6a71d947deea91420849b04088358c3f252ed53a51acf838d198d433922595303ba8452d8addd12a19d2251f11428e197fabf918f0f684135569d012fc76b70f64d50e0c1efd040a61f2de0854d8be075ad50f05d49172050d619d03eaabbe
  | 5, 1 => 0xf8a745fcf419e490f36d5431f0803dcfddab557b
  | 6, 0 => 0x163fd72816230d2e161b4ee914e9596f14bd2a37141aa88b13f180f6138b3202135e702a132300db12e9811712e9275d11e4659310db8e941085bcce102abe080f890ced0f4d9a4f0f1171c70ef413c60e77fbbd0e32f4250de4086f0d6db0f10d505c7d0cea04c00cb22bab0c98d0c70c359d8e0bd4954a0baf09f40b8997fb09f10bd809df73b5096abe5e095f3b69093a64740930639708bd0b2908082a8a07b30ac1077353c9074804950632d8850626c0890600771605c068630522ed020503237b04a07516048b280d03b9257e038c37ea02f805dd02f432fe02e5b30202c999e502ab562601c09b5d010e202900faaf46009e3c06003a816200359f17
  | 6, 1 => 0x282d9e50282418d827f8c2482731420a270e549f2701a07f269fc7d6269fb97225dd839e25b2a65325191d0c24efc0d124eb2897248fae422435805e23bad621239f1275236e4de82366002d233cdc25228f45b1227563ba2263356d2262b0be225a7c332257f53e224069b02209be3221be2bba210ca90e20e1a9562032a89f1f1181da1e7962e61e75ab511e537da91db173d31d5979fa1d4c34e01d4444dd1d2c5c0f1ce2aa2a1cd9118a1c73c6ef1b34d2051b0a1f5a1af3259c1a9fc4151a77b80b1a0ff9351968e53819177bcf190ec98417d83e6d17ba1b9017a23865179039eb177cb30d176232e5173fa9a5171c6d4a16b297e016a320641696a49c
  | 6, 2 => 0x3c3c892e3bd8c2aa3b56853b3b184e8f3ab6e2d63a74a2733a51acf83a0ef7bc3a00d739398b4f38396227a338aef2e43893a7883859ce0a384a68cf380dd9db37c0d51a378eedfb376b24dd3695ff4d355ea515354c24b8350caf4034f7890734913daf3485ec76342954d03415291533c46b14330183103277e891323f0d76322e3508320885d131cbd32b30adaeec30aaa9e9303058332fdd60472f6c20b52f06e1c22edb650b2eda00bd2eca5f2f2ea20c0c2df019362d75bd152d5f1cb02cbf444b2cb8ab422b924b772b90e54a2b7172d92b26c13a2ac0e4782ab75f002a60e1e52974c872294ae6cd2944fa0428f2d652289e0d2c285d616b2838dc44
  | 6, 3 => 0x53201fc552dab70451ec2cea515d93d25152c58351018bf750fcf3bd4ff7566c4f97d9f64eca4daa4e0946634d75eb074d6e1a424d6da94f4cbaa82c4c9a20d74c8aadb44bdee9d14bd100354b648db04b1cd4854ada63274a4e546a4a22d0d64a147aec49ebbd1f49947914497b81fc4960437447d3576b475983a84733ca9f4704f0c246316038461f6755452fdbbc4504ba1545025efc44a0b0f744990480448aefdc43ea099343b3d521435ce9f14343625d4297b7b2425dde3441f7a9b441a9a6bc4196904d418c5e9a4133718f40a8a00e409611ed400fb22a3f50175d3eeb8d483e85bfa33e7ac3803e6c9c863e2f3e513db73fe93da7aafc3ced59ba
  | 6, 4 => 0x6e96786c6e8bdf2b6e7721f16e60441f6e16845c6d9e29c06c96d7376c8f89d76c217d506bb140056ae1069a6a693f4169c663cf69b686e169684230688dc3e1687ea920685f84e8675602a86745c9576605544c6592be0164c0be0a64b8900264b68bca645c44f1645c33f564486262643ed8d963fa8bec63c37d9f62b7a09f6287d51b62192acc61b1a57861b1459e618e695e606404c05fc8c22b5f8f2c9f5f58f1df5f4f6c675f22422a5e615ed15e3c97b95e1df3075ddd8f7c5d6959925cbc750f5b7806535ae24dbe5adc2a555ac36ba15a01e45c598e88fc594555d658bf9da457f3e9fc561db5dc55a4b67554abc982544aa76a540dfdb953acb1f9
  | 6, 5 => 0x8c3622868bd5be6b8baa5ea28ba0f7c58b01ad9d8a4e62df89d7ad6288b72114887fc58a88221edf88019fec87b0bc0d87a46b958789d17986be6d4386a8cf5a862377f78567f217855720fc853499f284e8598784a5e47d847f85ce842b271b840f8e64834b10e5833264a5822ad50c81a59bda8151cf1f8034124e7f58d6a27ea878df7e9235da7e68202d7e01c5a37ddc2a327c854c0e7b28527d7b1a95657afa2b307a1b118979d69f44797f74757975205a794700bb78e8e67f7866e50877f0b4f77720010c76ee4aa876ec2e4d767b6aec7616e0d7758dd18a74b66ba0732975897243a21e71be83a2717d00877166f7b66f41961e6eec28a96eac0cf3
  | 6, 6 => 0xb4f99feeb4f1d6bab433ea05b393d88ab37f249eb3675748b28e74fab1f560b2b1ee637faf20f0c0aeea6d8eae4b549bad0e0e26aa98ce41aa8f4c3ca94a720ca8730b80a733d0d6a70970b6a5227ab0a2e23189a21db7eea19f9cb0a1005288a0bc6ec8a08b3c129fd120ae9f8a71c69f1be4fd9ee5c7079ee303b29ed97e3a9da6f0079d5ba4a79c54f8e99bf0963e9b7563cf9b5361449b06e4fd9a5792f799447e5b982b1a22972f2a4f9711cdde95a507ef958cb260952ec84895058bb994d9274394b5b2bc93ff92e493efe647937ca2259367cdce92ec09f092c57c68924cdb17918de1a390ba92719050a3ff8f4a06228f2f18318d1dce4d8c9bd209
  | 6, 7 => 0xf493e6e2f405bb81f3f65b8df2219af5f13d58fbf090c89cf067759bef1c4a6aee3cf113edd9a159eda3b23aeda193afeb0f7b3ee9767e3fe7a99ba4e75a1913e74ca504e7282a1ae686545be62304a1e2c83c58e165dcdedd4d7043dcc47f89dacec9e6da59a1ced8a25111d6b8b4e0d3182d2ed1e92ba8d1bc5e4fd1491a2dce2cb762cdf79973cce24d2ccb619935c918a9b2c8e8047ac7fb6975c7f3f05bc7a4256ac720e001c685638ac5ee96e7c52b8dd5c3ebbaa1c1d913b5c18fc889c179b66ec1587479c0141d64c001b16dbf8e6d4bbf6a4349bed2b63ebe37fa2fbdb06dc8bcac2b59b9abfd6ab97067d5b7de1f2fb689e0fdb5e97888b52fb676
  | 6, 8 => 0xffcc7ddcff51321aff380887fe1df4bafb416925fae08c7dfa94f864fa12c997f9d837adf8073481f7249606
  | 7, 0 => 0x26f346c02627820a25020e8a24b7b93c2461fd0f24402a34231a6f90225049f321d8970221be2bba21944a1520c7ceb920a6c4b31ffbd2391f4b03c71ded807f1d6280541cf2b0081ce92a901c6f6cbc1be875bd1bb7b1301b5d70c11a89ccf81a15e342187c0be717e5154617ab5c8b1707280c169d87c7169ce0f1158da8251498886313634b931345d06a133e749e12c11b53104c82f50f55e5e70f06789c0b93fc150a97f1ab0a8e6c330a39af410a33df000a1a57be08b692ae08742150081ba09a07d8eaf306732c74064176e6062d6bb705c2e75a03cb9a1d03cb1e61023a6f200193655d0189dfe50183c7bc011478a900e3b6410086e79e0074abd6
  | 7, 1 => 0x515d93d2511754c9510900ec50d02664505419f95051f55a4e54509a4dee19bd4d407a0e4cd999df4c5761014c4dc8614a918ead4a35903248a6a9db475323d4470f318a46f169e445bf4e4f438f5f62436637cd433fe35643365dde4297b7b2425dde3441c4e5444167f25b40cd68e43f9f74df3e68ca9d3ce267c83b67b10d3b23c0cb3a5e3d5739b6c7fa398ba7ec38df753538a51a6e36e80aa036bcbb6c3600a33135314e463485ec7631fcd272313552343134a1053076df2a2ffaba632f5b80122f03c5fc2e1603ae2de1558e2d44b6822d40ec4f2c5e8c5d2c0dce5c2c07b1f42b4ae6582879bb7b283014b72826c38f27b583fd2750450a2747e294
  | 7, 2 => 0x81f4c5218160e3c18100845c7ef232a27ea0be717e3c06057a0552e179a8c079791bb9d178f038d377a239ea76258d7a75594c92747970ec71d9e00b7071f1526fa262f26f0625646eee93076ec4ce346e60441f6e02d2d36d2bf6c06bb140056b816bd56a8d056669c663cf681159986748550067358bf166e4303566dfdbb466c0853966957a7666019916658fd7e6650c9e9d64e03a7f6405f48663faa34d63bc227a60c80c685e4eb7945d90ee285d242fef5c33fb225bc2613b5b8f412e5b85bbb65b059c215b0103e75ad138635a9b78115a1892ad595681a857a255275798cfaf56830b7654046519539c6cc351db05c451d7ec4451d7679551ccac15
  | 7, 3 => 0xb9c319b6b92500eab923083bb78cc9f9b61d8631b5d08381b5c5a580b549670db545e555b3f43ca5b391b135b2771baab01e7bedabc887e6ab5f59b0aac07ef2aa8f4c3caa4dd12ba9f13985a8e9d731a694b7e3a557716ea42ce521a3c2c7d4a1333a79a04b8eb29e41a0309e20c3ca9d6bddf89c06781d9bfcf2a59b3437a09abe3b869a54b429995431c59717d0ff96d6dc1095a507ef958fde249350484592dcdbcb92d3565392523cb3918de1a38fd8bb978f6c02418f5b31268ec3410e8dd615a88db14e908d8a8c868b558cda8b00e64a8ab9732c8a3822788928a06187e248f386e9bffe85d3f7398540978a841f21b3834b10e58294d69c820bcdf2
  | 7, 4 => 0xfe09cbabfc1481a9fb416925f883e4aaf80400e8f7df29f3f79a9562f365aa06f2de5baceddfc305ed8aea06ec3fbed5eac5081ae930de0fe86bd3b6e37741c7dfa37c5bdf036ae0dbed3bd2db119fa0d5fede92d571fc96d44c5609d2ec14a4d2a30516d124f02bd06d7dfbce754cbdcb7dc698ca328ef0ca05c197c9927d75c96e5373c8620db8c08df127c044ccbdbfed88b2beb33cf4be409345be37fa2fbc928524bbaad95d
  | 8, 0 => 0xd4369f1ac3c729e0be37fa2fae66e9798c98e6c679aa470971399c1b65755a0863faa34d37e8d8272f061eb41f3caa08153c135015328dd80b87d7e600fff5f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8383
  | 5, 0 => 0x76760f60772b2c16080a0b8286675f7203164e64860e8264565534067769565f7d4e5e835e16667d0e78560e0684060f773555367276851630330a4c7b0b3082
  | 5, 1 => 0x3233778272
  | 6, 0 => 0x73035b25131f4f45301f0604331358560e7a005f5b22454f5074745a4f145135497e2262541f5a160436490e000c090a00261a0f180b45441302046309270e59
  | 6, 1 => 0x4f5e343451545129264f002a531f59250b0e375d3f03364d3249445a81792546504f5d453574310d265d36130209000c450000002450350f3421470e06503c37
  | 6, 2 => 0x551e505e2e02371325305a2b30342b735d053717170f06494f69210a450f26755e5026252a490e0d0933223a60500362515403201351797d790d1f2541750a2c
  | 6, 3 => 0x5d0756802c3162520e222d0f737e1f252e522217455f00740c7673493a59303e304a4b131f434f45795a0671006b6c4f3e041f26010b0021214725160e490332
  | 6, 4 => 0xf05096e21350a03306702026d141f26557a50130b053277263e322b5023007170211f5a0c1f1365454a3f3651257364313a4732205a0e5200220f453f335473
  | 6, 5 => 0x560c00687c5d52561338137337327949475c613a033e374f037c0b767521311f2c02065a0077075779340c7d4933074f615d165e0a0a5003254a490f362d5451
  | 6, 6 => 0x3c0239404413540370300d540c1f1026300503451f795a7530670e4f4f547376004c076151340e000a185470270e730018044553525a5437637f485a067e495f
  | 6, 7 => 0x3f317100334273730e0063766a062554004f06000f5353023c4a414f415471704221730716580e2a705421102c794d77544f0062613136081f030b634854611f
  | 6, 8 => 0x20e07036f730f06000203
  | 7, 0 => 0xe0731003b0f04072a05042f0229311500090e020306091100151b20410014053e3d02091402262f0e3b3e12061109372e1214001400020e20090e31043b3642
  | 7, 1 => 0x26003d370e1b14362e31063d37141141020700142036000420121b0f2614252a021c2003000609203d36040402111114201d053f2002141207200006050120
  | 7, 2 => 0x3b0f3720121900422e0905001100033d003f12020228090e0225070212310707013b0f182902143902360309202a041118013d3b2a1b3e14252a000211061209
  | 7, 3 => 0x31003b11093d093b04072a0009110000101802093104033b090f112a143d411409142f0015270706121c3d02001b3b28062a0902022001122602140004033103
  | 7, 4 => 0x10603063d09063b073e3d3d41290e07313b0907092a2a1125093f0009313d3b010409063b423608090f
  | 8, 0 => 0x1010801010701010607010601060101
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_284 roots_284 6 s ws hint
  | 1 => checkCutEntry dom_439 roots_439 8 s ws hint
  | 2 => checkCutEntry dom_485 roots_485 6 s ws hint
  | 3 => checkCutEntry dom_553 roots_553 6 s ws hint
  | 4 => checkCutEntry dom_574 roots_574 6 s ws hint
  | 5 => checkCutEntry dom_608 roots_608 6 s ws hint
  | 6 => checkCutEntry dom_617 roots_617 7 s ws hint
  | 7 => checkCutEntry dom_626 roots_626 7 s ws hint
  | 8 => checkCutEntry dom_633 roots_633 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_634 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_284 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_439 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_485 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_553 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_574 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_608 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_617 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_626 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_633 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_634 == dom_634) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_634 goalM u ys) : RunD dom_634 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_634 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 27 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 27 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 z7_24)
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
def RootG (s : Nat) := ((roots_634.map (· &&& dom_634)).sublists.all
  (rootCheck dom_634 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_634 roots_634 goal_634 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_634

theorem low_634 : Lower dom_634 roots_634 goal_634 10 := S_634.noCircuit

def dom_635 : Nat := 0xffffffffffffffff
def goal_635 : Nat := 0x7008744c744c744c
def roots_635 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_635 : Lower dom_635 roots_635 goal_635 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_634

def target (x : Fin 6 → Bool) : Bool := (8072830203779118156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [15, 12]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_635.testBit r.val = true →
    roots_635.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_635.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_635, Avail mask256 roots_635 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_635 hfan 0 roots_635 roots_635 rfl hsup0
  set out := (execN C.gates roots_635).getD C.output 0
  have hout : out &&& dom_635 = goal_635 &&& dom_635 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_635.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_635 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_635 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_635).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_635)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_635).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_635 &&& mask256 = dom_635 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_635 = goal_635 &&& dom_635 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_635, hd63, hout]
  have hncT : ¬ IsConst dom_635 goal_635 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_635 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_635 roots_635 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_635, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_635 roots_635 0 roots_635 from rfl) hwsD
  have hL := low_635 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126948__k11_aux

theorem PEqualNP.Outside.V_meta_126948__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8072830203779118156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8072830203779118156 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126948__k11_aux.upper, PEqualNP.Outside.V_meta_126948__k11_aux.lower⟩
