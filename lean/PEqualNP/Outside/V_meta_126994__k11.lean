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
namespace PEqualNP.Outside.V_meta_126994__k11_aux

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

def dom_21 : Nat := 0x101000001010
def goal_21 : Nat := 0x100000000010
def roots_21 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_21
def pairsG : List (Nat × Nat) := [(36, 44), (12, 44), (12, 4), (36, 4)]
def r1sG : List Nat := [0x24, 0xc, 0xc, 0x24]
def r2sG : List Nat := [0x2c, 0x2c, 0x4, 0x4]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xc0c0c040404, 0x242424040404]
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe7477c91d5174bfb233e3fb1
  | 3, 0 => 0xd5174bfbaba30b21233e3fb1
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe2e4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000000004000000040000200000002000000001010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 45 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_21 == dom_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_21.map (· &&& dom_21)).sublists.all
  (rootCheck dom_21 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_21 roots_21 goal_21 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 4 := S_21.noCircuit

def dom_25 : Nat := 0x1010000010100000
def goal_25 : Nat := 0x1000000000100000
def roots_25 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_25
def pairsG : List (Nat × Nat) := [(52, 60), (28, 60), (28, 20), (52, 20)]
def r1sG : List Nat := [0x34, 0x1c, 0x1c, 0x34]
def r2sG : List Nat := [0x3c, 0x3c, 0x14, 0x14]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1c1c1c141414, 0x343434141414]
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xee2d68dea63baae031519975
  | 3, 0 => 0xee2d68dea63d9ae131519975
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe2e4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080000000000004000000040000000020000000200000000000010100000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_25 == dom_25) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_25.map (· &&& dom_25)).sublists.all
  (rootCheck dom_25 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_25 roots_25 goal_25 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 4 := S_25.noCircuit

def dom_27 : Nat := 0x1010101010101010
def goal_27 : Nat := 0x1000100000100010
def roots_27 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_27
def pairsG : List (Nat × Nat) := [(52, 60), (28, 60), (36, 44), (12, 44), (28, 20), (52, 20), (12, 4), (36, 4), (36, 60), (12, 60), (12, 20), (36, 20), (52, 44), (28, 44), (28, 4), (52, 4)]
def r1sG : List Nat := [0x34, 0x1c, 0x24, 0xc, 0x1c, 0x34, 0xc, 0x24, 0x24, 0xc, 0xc, 0x24, 0x34, 0x1c, 0x1c, 0x34]
def r2sG : List Nat := [0x3c, 0x3c, 0x2c, 0x2c, 0x14, 0x14, 0x4, 0x4, 0x3c, 0x3c, 0x14, 0x14, 0x2c, 0x2c, 0x4, 0x4]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c040404, 0x1c1c1c040404, 0x242424040404]
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x24791d5e
  | 3, 0 => 0xf0d5b3fc24e5f409
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808000000004000400040004000020002000200020000000010101010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x99a5665a99a5665a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
  | 2, 0 => 0x6060a6eb
  | 3, 0 => 0x7e996a5a6060a6eb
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
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_27.map (· &&& dom_27)).sublists.all
  (rootCheck dom_27 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_27 roots_27 goal_27 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 4 := S_27.noCircuit

def dom_41 : Nat := 0x11001100110011
def goal_41 : Nat := 0x100100011
def roots_41 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_41
def pairsG : List (Nat × Nat) := [(16, 20), (52, 20), (36, 32), (36, 4), (16, 0), (48, 32), (16, 4), (36, 20), (48, 20), (16, 32), (36, 0), (52, 32), (52, 4), (48, 0), (48, 4), (52, 0)]
def r1sG : List Nat := [0x10, 0x34, 0x24, 0x24, 0x10, 0x30, 0x10, 0x24, 0x30, 0x10, 0x24, 0x34, 0x34, 0x30, 0x30, 0x34]
def r2sG : List Nat := [0x14, 0x14, 0x20, 0x4, 0x0, 0x20, 0x4, 0x14, 0x14, 0x20, 0x0, 0x20, 0x4, 0x0, 0x4, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x101010000000, 0x242424000000, 0x303030000000]
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4796827c8572076baae8ec99059d85f8dc8e6ba62972e652d18e8201b5e8d6302f9b58b01e72fcb
  | 4, 0 => 0x62972e6501e72fcb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x9633654383138753650386536303851383238633
  | 4, 0 => 0x86538633
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2200220002000310011000000008800800088008440000004400020002000200021000100000000008000800080008400000004000000022000000220000000110011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffdaefffffb739c8e9c8e63716371048c0251
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xae340a2451cb018351cb0000ae340000fe7cf5db
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 53 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_41.map (· &&& dom_41)).sublists.all
  (rootCheck dom_41 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_41 roots_41 goal_41 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 5 := S_41.noCircuit

def dom_42 : Nat := 0x1111111111111111
def goal_42 : Nat := 0x1000110100100111
def roots_42 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_42 : Lower dom_42 roots_42 goal_42 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110011001100, 4, 12)] (by decide +kernel) (by decide +kernel) low_41

def dom_54 : Nat := 0x1100110011001100
def goal_54 : Nat := 0x1000110000000100
def roots_54 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_54
def pairsG : List (Nat × Nat) := [(28, 60), (56, 60), (12, 44), (24, 8), (56, 40), (12, 8), (12, 60), (24, 60), (24, 40), (56, 44), (12, 40), (28, 44), (56, 8), (28, 8), (24, 44), (28, 40)]
def r1sG : List Nat := [0x1c, 0x38, 0xc, 0x18, 0x38, 0xc, 0xc, 0x18, 0x18, 0x38, 0xc, 0x1c, 0x38, 0x1c, 0x18, 0x1c]
def r2sG : List Nat := [0x3c, 0x3c, 0x2c, 0x8, 0x28, 0x8, 0x3c, 0x3c, 0x28, 0x2c, 0x28, 0x2c, 0x8, 0x8, 0x2c, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c080808, 0x181818080808, 0x1c1c1c080808]
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xba75045e33d326ac
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800880000000004400000044000002000200020002000100010001000100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1212fb9bac65539a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd700c34ac7b538
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_54.map (· &&& dom_54)).sublists.all
  (rootCheck dom_54 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_54 roots_54 goal_54 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 4 := S_54.noCircuit

def dom_56 : Nat := 0x111100001111
def goal_56 : Nat := 0x110100000111
def roots_56 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_56 : Lower dom_56 roots_56 goal_56 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x101000001010, 8, 12)] (by decide +kernel) (by decide +kernel) low_21

def dom_62 : Nat := 0x1111000011110000
def goal_62 : Nat := 0x1000000000100000
def roots_62 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_62 : Lower dom_62 roots_62 goal_62 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010000010100000, 16, 20)] (by decide +kernel) (by decide +kernel) low_25

def dom_69 : Nat := 0x11111111
def goal_69 : Nat := 0x100111
def roots_69 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_69
def pairsG : List (Nat × Nat) := [(16, 20), (28, 20), (24, 8), (12, 4), (12, 8), (16, 0), (12, 20), (16, 4), (16, 8), (24, 20), (12, 0), (28, 4), (28, 8), (24, 0), (24, 4), (28, 0)]
def r1sG : List Nat := [0x10, 0x1c, 0x18, 0xc, 0xc, 0x10, 0xc, 0x10, 0x10, 0x18, 0xc, 0x1c, 0x1c, 0x18, 0x18, 0x1c]
def r2sG : List Nat := [0x14, 0x14, 0x8, 0x4, 0x8, 0x0, 0x14, 0x4, 0x8, 0x14, 0x0, 0x4, 0x8, 0x0, 0x4, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c000000, 0x101010000000, 0x181818000000]
def goalM : Nat := goal_69 &&& dom_69
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda67ca847875916e67d9318f63f010e44947a2ab360b2bd0300526341b62bd97155cb7fb132c8141
  | 4, 0 => 0x63f010e44947a2ab
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x9653854387338633865363038313650385136323
  | 4, 0 => 0x86338653
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2222202111100008808880c40044020202021000100008080808404000002200220001111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffba7fffffe5e9c5a9c5a63a563a501a10458
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4acb0243b53411144acb0000b5340000eeebfdbc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 29 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_69 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_69 goalM u ys) : RunD dom_69 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_69 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_69.map (· &&& dom_69)).sublists.all
  (rootCheck dom_69 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_69 roots_69 goal_69 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_69

theorem low_69 : Lower dom_69 roots_69 goal_69 5 := S_69.noCircuit

def dom_73 : Nat := 0x1111111100000000
def goal_73 : Nat := 0x1000110100000000
def roots_73 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_73
def pairsG : List (Nat × Nat) := [(52, 60), (36, 44), (56, 60), (56, 40), (36, 32), (48, 32), (36, 60), (48, 60), (56, 44), (48, 40), (52, 44), (36, 40), (52, 32), (56, 32), (48, 44), (52, 40)]
def r1sG : List Nat := [0x34, 0x24, 0x38, 0x38, 0x24, 0x30, 0x24, 0x30, 0x38, 0x30, 0x34, 0x24, 0x34, 0x38, 0x30, 0x34]
def r2sG : List Nat := [0x3c, 0x2c, 0x3c, 0x28, 0x20, 0x20, 0x3c, 0x3c, 0x2c, 0x28, 0x2c, 0x28, 0x20, 0x20, 0x2c, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x242424202020, 0x303030202020, 0x343434202020]
def goalM : Nat := goal_73 &&& dom_73
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9b772c7241f6f83a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000000000004400440000000002020202000000000101010100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7ad210c9c5363ac
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc5cfcf45c7ba38
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_73 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_73 goalM u ys) : RunD dom_73 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_73 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_73.map (· &&& dom_73)).sublists.all
  (rootCheck dom_73 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_73 roots_73 goal_73 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_73

theorem low_73 : Lower dom_73 roots_73 goal_73 4 := S_73.noCircuit

def dom_74 : Nat := 0x1111111111111111
def goal_74 : Nat := 0x1000110100100111
def roots_74 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_74
def pairsG : List (Nat × Nat) := [(52, 60), (28, 60), (16, 20), (36, 44), (56, 60), (12, 44), (28, 20), (24, 8), (56, 40), (52, 20), (36, 32), (12, 4), (36, 4), (12, 8), (16, 0), (48, 32), (36, 60), (12, 60), (48, 60), (24, 60), (12, 20), (24, 40), (56, 44), (16, 4), (36, 20), (16, 8), (48, 40), (52, 44), (12, 40), (24, 20), (48, 20), (28, 44), (36, 40), (16, 32), (56, 8), (36, 0), (52, 32), (12, 0), (28, 4), (52, 4), (28, 8), (48, 0), (24, 0), (56, 32), (16, 60), (16, 40), (48, 44), (24, 44), (24, 4), (48, 8), (48, 4), (12, 32), (28, 40), (36, 8), (52, 40), (56, 20), (24, 32), (52, 0), (28, 0), (56, 0), (16, 44), (56, 4), (28, 32), (52, 8)]
def r1sG : List Nat := [0x34, 0x1c, 0x10, 0x24, 0x38, 0xc, 0x1c, 0x18, 0x38, 0x34, 0x24, 0xc, 0x24, 0xc, 0x10, 0x30, 0x24, 0xc, 0x30, 0x18, 0xc, 0x18, 0x38, 0x10, 0x24, 0x10, 0x30, 0x34, 0xc, 0x18, 0x30, 0x1c, 0x24, 0x10, 0x38, 0x24, 0x34, 0xc, 0x1c, 0x34, 0x1c, 0x30, 0x18, 0x38, 0x10, 0x10, 0x30, 0x18, 0x18, 0x30, 0x30, 0xc, 0x1c, 0x24, 0x34, 0x38, 0x18, 0x34, 0x1c, 0x38, 0x10, 0x38, 0x1c, 0x34]
def r2sG : List Nat := [0x3c, 0x3c, 0x14, 0x2c, 0x3c, 0x2c, 0x14, 0x8, 0x28, 0x14, 0x20, 0x4, 0x4, 0x8, 0x0, 0x20, 0x3c, 0x3c, 0x3c, 0x3c, 0x14, 0x28, 0x2c, 0x4, 0x14, 0x8, 0x28, 0x2c, 0x28, 0x14, 0x14, 0x2c, 0x28, 0x20, 0x8, 0x0, 0x20, 0x0, 0x4, 0x4, 0x8, 0x0, 0x0, 0x20, 0x3c, 0x28, 0x2c, 0x2c, 0x4, 0x8, 0x4, 0x20, 0x28, 0x8, 0x28, 0x14, 0x20, 0x0, 0x0, 0x0, 0x2c, 0x4, 0x20, 0x8]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xc0c0c000000, 0x101010000000, 0x181818000000]
def goalM : Nat := goal_74 &&& dom_74
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 148
  | 5 => 288
  | 6 => 96
  | 7 => 6
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5a55e7ff
  | 3, 0 => 0xc7c1d9ae6dc9c4ca5c9e6d7c4148d8ba2754a63221cbaa3500d91234
  | 4, 0 => 0x4aec66c54aafb7ee49f9d4ce46ee2f3646e85c9c445909ea4261996b41a3e2f840fcc20a3f8eb27f3f2f1d1e3b20edd53ae735133ac4517339f9cec63844541e353055e5324e0c03313456d030ff3c8c30c780252fc2b4012f603ae12f3f38772b8306812b2303e92a37bec42724cc5a26ed369c26c9623d239ab928228068371ee94b641e5c130c1d5cba2c1ac65cfd1a4a11c419d99a98198e285d168cae0015cf576f13ca9f3e137068971267a372125518e9110af3ac0fb0dec90f4b36e50f4140820dd440140dcf9db30d7f8edb0c4924a60c0dec0c0bc21fb609d608850881063407d41c8c05f5fe4705ace6bd034005cf0292f6ff019f242c01215430
  | 4, 1 => 0xbf3037b7bb5afa76bb320028b86e0d6ab8229b2faf20fd4aadd5b354adae4650acf32180ac641085ab4d78ffaa0e8aeaa845f2aba80c5f7da6688f5e99afe14c992e7f9497f147219709a2d8969be3138fc6fbeb8f321b3d89b6e8d08858c3ca880d518f86c31bc483ebf5657f54e3a37ef244f37a6c8e3e7760de6875b8895573a34345725b00727233936e722cc5db6f6395c56f3fcd426f0240186e85c3316e5cc8e36ceb26146c1d3fa76b4195b36ab5fa63691e736168f586cf675f5669671873eb669db6cb65edb39a64ab92fd62f2c7c36258aad761752378610df62260c624e65de548df5dc4aa895c5307ba59f7279b58135a3a548712a5541522ab
  | 4, 2 => 0xeefa6c33e82ea8f2e2ed7cbce0c070d1df9134dcdd98b5c0d84a426ad6d78b70d50ed073d50c82e6d3985309cfea0ffacf6c9210cdd3ab49cd930f0fca6113fdc843ac8ec231b214c08052abbf50d60d
  | 5, 0 => 0x25977abc256380c925583113250e747024c2925a23fdb6a723bddbf623adfe3522a6b83921e391f521981fba207cc274204c3c811f97fae71f8b0a0f1f60c1bd1ef4519f1e6230d61e32b2011cdb05571b8d9aba1ac9e4f81a2b22cd1972b0d51901011018010e06179ca4a51726cd4c1724624916be5faa168cae0015b52a7d14fc873414f0386114b0ea2f144cfc2713f73c4313cf6007139258de13628dd0128e767111940c6a106f463b1031ee190eefcd7c0e66a7450ca1b4ff0c3c10ac0c1c0ddb0bec583a0ba5b3130ab71eed096ac67e0935f007092bfd7208bb1c7907a3d49606783cfa063231c70532299d0510f7b6036227a90088a527001d36be
  | 5, 1 => 0x4a9a243249791c39494ef2f6490893d948416065482c136f4755334746d75b494603048e4469346b443ddb8c42348f564204ccff40fcc20a405af0903fb900f03e7402323d19d70e3d1067343cf8a5273c8bd2f03a685e3438eb407b3791b132373d4b9f36ec51d5363f0fc535d6065b35d540f235bad3bc34dd6c4933be2ec332ba0dc2329efafa326e9b8731bc0faa318d4cfb313456d03107564330ddef592fc2b4012fa5a4882f39b1572ed6e4c82e5b6ebd2e21ea7d2de4836b2d5cdabf2c666c212b47955e2aec7cc62a6781d12a1bc13d29e2dde329868e4a293ab3522842c7ad270a027726a1c46126973b4e268a97ec2680173f2679aaaf26045137
  | 5, 2 => 0x7b30a6027a601f847976f8bf790831d3780555f077c86ec47792f05e77477e23769a5f0873a34345722cc5db7209d4c971d3fc6a704024516fa47da66dbf08c76d57e5686d0b1e8f6a18dde169ded04d69ca050d689a83b0686197096816b932669db6cb667c84e465db9675656050ff654341866473cc2b646669d26313a399613d4970606790235f004adf5dc4aa895d5340195c2834ea5be19d4a5bdcc2af5a6d3d445a6b1fe059ef6d4859c672fa59b01f375854d02b57a742c4576ad3f356ea4e62566f05b5561fa47a552a01d85307690c520760e251e62efb5198a845512c5e334f8642574ec8add44eadf7d04c2a4afe4c210c004b8794524a9f2f90
  | 5, 3 => 0xbd93c218bd484fddbd26eb6dbcf085debad63c27b77820dab6067e0bb489c500b3b36de2b3ad56a5b35a9e80b116ccd6b0ce4300b0231aabb01984feafa52a07add5b354ad9c2f14ad862c9eac641085ac5e11bdaaba8024aa4ddc02a9aced93a8f51e8ea85fda2ea8545b6fa7c07044a62de9dda1fce8959f67a20b9ea2d07c9c3b53c999696971993f5d6b985ccb9797cdba9c96140d5995c6be3f957835019567c6cf9308156d92d0d3238fc6fbeb8f0aab878d59ab7d8c5809f48c560be18b6224b68b4e6b118a5c1d6189a833298830aa18880d518f87e537dd86cf0df7866719a7862e1f8885198b638319997e82aa783781da83dc8110e0c57e9146ef
  | 5, 4 => 0xfaaaea99f7324b6df6915cfef4be2927edc1990fe933a262e8951503e56ffd58e2d24e5edf9134dcde4d73c2de232551d94c5fcbd87ee9e2d6af71bed5315deed3febf1ad3985309d0389938cfeed0c3ce5726d3cd78eda6cc9d7990cb15d1ffcafadef3c906ea88c5c94378c56498e9c06bd80dc0319f60bf113546bdaaee8d
  | 6, 0 => 0x86e2dd8a817db770804b5e4a7fa450bb7ccbcfbf7c8bf50e7be778477b30a602794adb8c729331ec6fd8523d6e83439568a2b865651b27d464e0a2d6636f0007624164616204091f6190cf715fbaee285f01d6705f004adf520760e251e62efb5145408c4eb78d7d4c1a9f704a8dd55f4a69f4f6394ee60636f13e692f7d8ad62c666c2127d51f8721add9172173cb83213fb072213eeb091e6230d61e32b2011de77dc41d25b9c11c71005a1b4c85131b36bba319c518d4180b6b9117df4e5e15856b5414f0386114a45d691273ac8e110209bf10686f3c0fa48b7e0ed497230c28b7980b9f9161099c5c18097d450e08e79e160873431f085e77df0532299d
  | 6, 1 => 0xf2378289f07aa1cdee5e944bebd62e85e8951503e7d8c49fde3ec524d3febf1ad2f3d8d7cafadef3caf78906c09b0805bf113546b80723a7b5e8fb48b0ce4300ac024b9cabd58224a8c1321aa77c10e8a5e8c0b29f1d17f99a7e3fd4993f5d6b992909a897cdba9c95e7f0269559ec0889e1f43387a4fde08783cbf9872987d5
  | 7, 0 => 0xd3febf1a729331ec4a69f4f61b36bba3099c5c18037515a8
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
  | 2, 0 => 0xd902
  | 3, 0 => 0x4b420cd6a7346a5008384b8e9c26a9cebb53471dba63
  | 4, 0 => 0x4c88e8e484dd48344c74a8e4a5093224a509ba44a50931549709310484dd49e4012d31036ecd31d460a470849edd49245268a88484a5105496a4a83484a4a854
  | 4, 1 => 0x9f2d10348e88e8849f08e9349f16122486a510849f1db9d4a51d89d484c4e83496a4988496b54a74529910c484c4e84484b0e88484b4e80484c549949f094214
  | 4, 2 => 0xa4c548d4b10979d48488e8846298e8a4847480848474a8849ea480e4a500e9548484e884627470349ec539a46278e8e49f01ba94929911d484e989e4af09aa94
  | 4, 3 => 0x8ea510349f11b9d4528860848ea511e49f2549043a547084849111e49f254a14a4c4e8e484f0e9548ec531d49edd10e484b149e4af2d69d484a53134a4dd48e4
  | 4, 4 => 0x9edce9246298e8e4849929543a68a884b10969d494a5322484c531f486c4e834a51d4a246ea530e484a5103484a4a8349f2d310484a508348e992a2484a509e4
  | 4, 5 => 0x96a4a8845288703480c4e834a509495496a5088484dce8348e99222462a470545288f0e45278a8e484c8e88484dcf1d49ec948e496a4a8b4aeb549a484992a24
  | 4, 6 => 0x9f10e9549698a90452991a24a4c4e8d49e74a8e492e98a649f08e9149f01b9d4a50189d4a4a4a8e4af09a9d4a501ba94a509ba249e8d11d484d0e8848ec4e884
  | 4, 7 => 0x8488e83484c4e8548488f1d49f1dba94a51d8a9466c531d4529910e480c531d478c4e8e45298a8e49f094a04aeb4e8e486a51034013d4a036ecd4a64a4dce8e4
  | 4, 8 => 0xa4c548e49ed589a49ecce9549f00e9549674a8848d09ba64a508e95484b539d460a530e4a5014954528d1084aeb4e9a49ed8e8e4a51d11d4a50589d46e98e8e4
  | 4, 9 => 0x52544884a474a8e452547084a501b9d4
  | 5, 0 => 0x9f1d4a544b4a13762a567c23a5482cf84fd4a1584e58a94cb4a1293a5567c584c4eacf96c4e955ab3d4a21cb5e1313a216acf5254728062a530e4af3d8a91cb3e131507567c27ac4ea809f2589d4
  | 5, 1 => 0x13e1284493e137627567c2528802808ec5488492f98a94cb5e5b152996ab1523842c684c531d5010989e3a93d89d383961313a2032cf84c532559ec4e9a10b3e3a9442166c262a4f2cb90c54955
  | 5, 2 => 0x9f094a544b09f31522167b1527472cf84a510259f094a110a027c252412dd284c4eac26288e885013d4a34490989d2a21694262bd4ad784a5322501461313a94e7cb5289404262741a5784a53155
  | 5, 3 => 0x9f2d8aa3ab5e7b1526965b15298aad29f08e9559ec56a934a025c8525527cb8474aa80a509ba949ec549512b3e13f6e7569427ec4ea809f2ce954a13e1313ab258ab52996bcf96b14ad89f0989d5
  | 5, 4 => 0x14a1313a936129442167c262a53acf84ed4a25013d4a11c94a14062a567b7627472d59ec148e584a531520b3df294439405280c54a4f8ea52225013e1374494a7c24475694d84c54ad384a51085
  | 5, 5 => 0x9f09b9d10b3e64262a56942627442bd62a530e584dd8a94ca021223a21294f62a472cf96c548750108e95108027c0627527c762a532c25298e955013d4951c93e4b152556d42528842cf84a508e5
  | 5, 6 => 0x96c562910a025a94c5527ce96c54ad79f2d49559f1a11d2aa027a92a25004884c4ea559f1d8a9584c4e8802b3d8a93455404f96a4ba4f62a470159ea510e10b3e4b152756131547442cf84a52215
  | 5, 7 => 0x9f094a844b3e11d2a5140426ea5324278e18a95a5098ad52b098a93c75404f92a5125384c54a6584c54a206b3e5bd62a56942627472cb62a94a6584c54a23ca029313a3925c25298aacf84d589d5
  | 5, 8 => 0x84c548f10a025b15279004f84c94a4278c54a45ab3e11d2aa021314c752bcf84c4eac2529d322584f98a90ab3e5a92a41613c62a472809ea4d15484c549d06b3e1264475403c62a4725284c521d5
  | 5, 9 => 0x13e5a9269561313a216acf62a4728084a5103496c54a210b3e137528965b1525442d284c54a25012d8a90694a1315255404262a42a0084a511e497098a93ca021293c552129442032d49f0989d5
  | 5, 10 => 0xa509bb13ab3e3c2447561314c9112c26298e8e5013e3a23a9467c26275644262a512c26ec5488500c531d1c95e7b13a3967b15a7472c25274a8859f018a93ab3e1313a4167cd6274d28084e98a64
  | 5, 11 => 0x13e11d2a80212c529927b1447472d284c579d59ec4e951cb62942627567c26ea94ad284c55295a4c549d1ca025a92a21005284a4aa4f6ecd89d59f09fa23ab098a648756ac25298aad69f0989d5
  | 5, 12 => 0x9f09cb152b4a14062756b4262a532c784a532259f361373aa029406275294d84c4ead79ec4e9a5011d4a64493d8ad3a69405284dcea5762a530e59f0911d10a0212648892131529882c27ac531d5
  | 5, 13 => 0x62a531d1cb3e1243a5540425299120084f189d401094a62a8c54a644396bcf96c54a80af0969d4013d4a21893e11d2a3961313a6042809e74a8e484f94a62ab3e5a92a5167c2629cead28d098a95
  | 5, 14 => 0xa53221c9258a94c8966c26298ea805298a8e484f98a906a021374c752bd284c4ead284c569d584c54a74cb09f31527967cb62a482cf8b098a95ab0949510b3a5c862a567c75288ead49f094a25
  | 5, 15 => 0x9f09ba23ab4a131447567c26e7482808ea5108401098294c9094a6488961294c90aacf84e98a659ef58a91ca027c26c7527c23a68aac2529910e59f0949d2ab6a1314c75404f3a68aa425298a8e5
  | 5, 16 => 0x13e1313a8029423a5527cb62a53ad784c531d501094951093e1313a0158a9443842d784b549d5014a131529258aa5299613d529912cf5274a8e5ab3d89d1cb1e1294421404f96a4aa5280c549d5
  | 5, 17 => 0x1093223a95e7cb627567cb62b4eacd84a53225a51a1313ab4a1315291404f6274724b62a44075a5098a91ca02931523927c26ac54a8084f14954b53e11d2ab567c2525967cd8474aad99ec548e5
  | 6, 0 => 0x27c25285004f84dd89d501567c260a5404f84f94a25013e13e5255404f84fd4a259f098a93a21804262a53245013e1313a69404f8f094a25013e131527567c262a5108600027b13a69004262a530e500027c75289000062a530e4
  | 6, 1 => 0x2942627527c262a521d69f098a94889a7c262a4e8e6013e1315205404f84a510850109f315221404f62a4e8e5013e5b1522140427ac54a65014a7c262a567c262a510e600027c2528900009f094954013d8a9443940009f2d8a94
  | 6, 2 => 0xab3e1315239805284c549d5b53e131528980009f1d8a949f09fbe62a580559ec548e500021314c7500579f0989d5013e1315a75405a84c54a650136131529967c26ec549d601567c262a567c27cc54a66000213c62a5004f9b0989d5
  | 6, 3 => 0x9f098ad5275804262a53225013e131547567c27cf18a9600025c862a5004f970989d59f09f3862a580009f08e95400027cb627500009f098a949f09f315221805784c54a65ab3e1315291a7cd84c549d6013e1314475404f84c4e955
  | 6, 4 => 0x9f2e131528980559f0989d5013e5b1528940009ec549a4ab3e6c262a5804f84f58a959f098a94475800084a53224012e1315299400084a5315400025b15299004f8d0989d5013e5b158a5404262a531d5af3e131527580009ec548e4
  | 6, 5 => 0x13e131487540579f098a959f098aa5299804f84c4e8e500027b13a3900427cc54a65013e1313a6140009f0989d49f098a94c898000a5098a949f1a131527580599f098a9500027cb5255004262a510859f098aa5275804f84a4e955
  | 7, 0 => 0x4f84c4ea009f098a94ab3e13152a027c2528927c262a4eacf84c54a25
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000800080008000444400004444000222200000202000011100000111000008088888888800004040000444400002020000020200000001111111100000000888880800000000444400000000000222022200000000101110110000000080808080000000004440444000000002020202000000000110011
  | 1 => 0x808088808080888404040444444444202020202020202101010100000000080800008888808040400000404000020002002220222010001000100010000880888008808880440044044404440220022002200220110011000000000088008000880080040444400404444020002200200022010001000100010
  | 2 => 0x880088000800080440044000044004620022000000000110010001100100088008000880000044000000440000020202020202020210101010101000008080808080008004040404000000002020200020202001010000010100000800088888000888c000400040004000222022202220222111001001110010
  | 3 => 0x88880000000000044404440444044422202220220022011101110000000008880880088808804440404044404042220202022000001110000011100000880888088808880c4044404440044022022202020202031011100110111008808000088080004400440044044406200220022002201100110010001000
  | 4 => 0x8888888800000004444444044004402222220022222201111110010101000888880808888808444440404444400222220202222000111110100000000088888000888880044440404444404062220202020202031110010111100108888000088888084444000044440002222000022020001111000001010000
  | 5 => 0x888888888888080c44444444444000222222222220222111111111101110188888888880088044444444440000022222222202020211111111101000008888888880008004444444404040406222222202020001111111101000100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x100672024684c0040028002911133c28002000090101140800200009010114085519b562b2ba68e6000800201012282000000000000000005519b562b2ba68e65519b562b2ba68e65511b542a2a840c645198560b03a28e2541831629292686644180160901228621101b40222a840841101b40222a840841000300202804004
  | 1 => 0x39a7fe0f67edd59c7d9fff66f6fee9f63987fe0666ecc19428864a04444481107d9fff66f6fee9f63987fe0666ecc1946d998d64b07a29f229818c04206801909266729b4f85d60d9367f69b6fadd68d9266729b4f85d60d826642994d0596099266729b4f85d60d826800b919133e2982600099090116098260009909011609
  | 2 => 0x29818c04206801903880380602c0411428800804004001106d998d64b07a29f26d918d44a06801d26d918d44a06801d2c67801f999133e6bc67001d98901164bc67801f999133e6b8260009909011609c65801f098122a63c65001d0880002434438016991133c6a4418016090122862bbe7fe9f6fedd79dbbe7fe9f6fedd79d
  | 3 => 0xaac64a944c448311eff98dfdb97b3ffbeff98dfdb97b3ffbaae0089d09411719efd98df4b87a2bf3eff98dfdb97b3ffbeff18ddda96917dbefd18dd4a86803d37d9fff66f6fee9f66d9fcf64f47ea9f23987fe0666ecc1947d9fff66f6fee9f67d97ff46e6ecc1d67d99bd66b2fa69f66d998d64b07a29f26c98096490522972
  | 4 => 0xaae64a9d4d459719efffcffdfd7fbffbffdffff6fefeebf7eede4bf4dc56ab73fffffffffffffffffffffffffffffffffff7ffdfefedd7dfaae64a9d4d459719ffdffff6fefeebf7ffd7ffd6eeecc3d7bbc7fe966eecc395fff7ffdfefedd7dfffdffff6fefeebf7ffd7ffd6eeecc3d7ffd7ffd6eeecc3d7bbc7fe966eecc395
  | 5 => 0xfff7ffdfefedd7dffff7ffdfefedd7dfefffcffdfd7fbffbffffffffffffffffefffcffdfd7fbffbeff7cfdded6d97dbeefe4bfddd57bf7beef64bddcd45975beefe4bfddd57bf7bbbe7fe9f6fedd79dbbe7fe9f6fedd79dabe7ce9d6d6d9799
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4f080e3a0000c400ff7fefff9ee0fda8df7aef3f9e60e5a8ef7f2fff16a0fd80efff2fff77b0ffc4ef7f2fff16a0fd80cf7a2f3f1620e580aea707ec63907ac4208500c061901a440080000061100244a0a701c463903ac42e8506e861905a44208500c061901a44aea707ec63907ac48e22072c020060802e8506e861905a44
  | 1 => 0xef7f2fff16a0fd80efff2fff77b0ffc4cf7a2f3f1620e5804158281314208500208500c061901a440000000000000000a0f721c577b03bc48072210516202180efff2fff77b0ffc4efaf0ffe6390fec46f8d0efa6190de444108081200008400208500c061901a44ffffeffffff0ffec6f8d0efa6190de44208500c061901a44
  | 2 => 0x9072f1059e6f21bb3ed5f6e9fdff5b7f1050f0019c6f013b1000d000884f003b1000d000884f003b00001000000f00133085d0c0e9df1a7f1080d000e95f027f1000d000884f003b1000d000884f003b1080d000e95f027f00801000611f0257ff7fffff9eeffdbb1000d000884f003befff2fff77b0ffc4208500c061901a44
  | 3 => 0x1000000f0013b0f7f1c5ffff3bff9072f1059e6f21bb1050f0019c6f013b90f2f105ff7f23ff3085d0c0e9df1a7f1000d000884f003b00801000611f0257df7aff3f9e6fe5bbd17af9179e6fa5bbdf7aff3f9e6fe5bb9072f1059e6f21bb00001000000f00139e72f72d9e6f61bb9072f1059e6f21bb1050f0019c6f013b
  | 4 => 0x5158f8139c6f853b9072f1059e6f21bb90f2f105ff7f23ff10d0f001fd7f037f3085d0c0e9df1a7f1080d000e95f027f1080d000e95f027f1000d000884f003b1080d000e95f027fcffa3f3f773fe7d7cf7a3f3f162fe593208510c0619f1a57208510c0619f1a5700801000611f025700001000000f001300001000000f0013
  | 5 => 0xdffaff3fff7fe7ff51d8f813fd7f877ff1fff9d7ffffbfffdf7aff3f9e6fe5bbd17af9179e6fa5bb5158f8139c6f853b71ddf8d3fdff9f7f51d8f813fd7f877f5158f8139c6f853bdf7aff3f9e6fe5bb5158f8139c6f853bd17af9179e6fa5bb
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x10410004102000841800210500084100021020008404002100000001c0000060000014000004000000c0000020000004000000
  | 1 => 0x2840800a1010028400009106002440800810500204100081010018418006105001841000610200184040051010010418004105
  | 2 => 0x801081000a106002841400a104
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
  | 2 => 1
  | 3 => 20
  | 4 => 304
  | 5 => 593
  | 6 => 55
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x28e9d0b7
  | 3, 0 => 0xd94d1768bf48a5dbb8fd726a99d42cf7988a9f697f5f5e3d7a1bbf8f798487f963bbb8325911b4f84bc969a04a45858948ca52eb34549b582615014522f94033174f712c0d1f82120977ecab08810634
  | 4, 0 => 0x207cc2741fe86cd11fbe09271fac3bf61e80073c1c41c9551c3d14f41b5a48281b36bba31b367d701ac9e4f819c518d4195b47ee1901011018f85f8d18ea851c180e59a217df4e5e1778e24d174e0c201724624915a8f7d915856b54153e7cc114fc873414da5d3a13b2542813afe539134fb0c1128e7671113f191410c806400ffca8430f895c920efb951b0eeab4660e99ad460e6554a90d7911970c1503ac0b379a380ab1b2790a7393d10a458a810a28219609f2d4d409b5af9a08e79e1608813205085fc00b085e77df075d62aa06c4a5e9059142020532299d04b1a89e03befa160310c6fb026079c00224437001873a9500a826d8002f302a001d36be
  | 4, 1 => 0x463698a2441aab2d41e3ddbe411afed840d35b2040a635ee3eacee153e8b79dd3e34360c3db342fd3d43b5673d19d70e3bad84e53bac7f583b6d2a583a685e3438da298e38c7be8a38ace828372ba9df36f13e693628b0b434c30985340ca7d3333cf2ea325df78031bfa7e131088e022ff059b82fa5a4882f93c9952f018eb72e5b6ebd2e2226c62c666c212c27265c2bbab8322ac338cf2ab2b9512a1bc13d29f5569b2992dd1d28c21b732875f5602713d98926ce403e26b8788c26a1c461268a97ec263a59b52584b2b0250282cb24ef855824eee966241fb27b23fdb6a723adfe35235819a722f9403322280f0721ee654321818e9820f7157020d9479d
  | 4, 2 => 0x6a90163069ca050d692c19c26858623e683f64a46818a5a46787dbc066472aaf64d379416313a39962fb45f56213b406621146386163433b614f4b1d613d497060934477602258996007f1b45fbaee285e80f2585e2d3f655b7376e85ae7e1c25abef6e05a6d3d445a0bdb1259ef6d4859c672fa5980b9b95903149e58baec7e5854d02b5790747d57874413561fa47a527c6ec85241c977521145f4520760e2509995714ff9f9f84fb2c3f44f0247034ee94ba94eadf7d04e2fca464db68ccf4db5701c4d8196644d09b1814c42b9224c0d41454bb0d8494b8794524b758cfc4aeac7264ade30364a6e4a5049aa1615494ef2f648a2fdbc4777556d47553347
  | 4, 3 => 0xaaba8024a77c10e8a715a4d7a211c31ca1564b179f62e3dd9f54df959e85643c9e1147f79d180c869bd3eb629bcbb8eb99664a2c993f5d6b988a9f69985ccb9797cdba9c9670d9c595e7f02695783501950a5e8f9336774c925fd463919e5fbd8fb676808f706fcf8ef6756d880b57a987fb3a71872987d586f03fde866719a7856943d5851ba54385198b6384f576d8847347cf83a43454836f41c382ca11dd81da83dc80c8f96e80b5c95880a26d3a7f5b89457eb0c8a07e0bfd357db731b37ccbcfbf7b5d51b67b30a602794adb8c78e46f7b76a79c21756bfe4272aaa642729331ec717d9fa1710187a57046fb656e7e82cc6dd41f776d4af9406accdee0
  | 4, 4 => 0xfaaaea99f4a2047af416cd7ef12486d3f10fead9f0dbfcfdede0ab05eb9e2453e8951503dc8e30eadc3d5adbdbcbacb2da41f7b7d958c445d94d1768d77fb34dd517d049d3febf1ad1b28893d0e0a9e1ce5726d3ce3a175acd45aa93ccbc845ccafadef3c8fa1aa7c80525f5c7b2b7ddc7568e45c37cd366c19d90c6bf113546bcf085debc3e8becbb7ee30fbad63c27ba026a5fb9b52120b8fd726ab870fffcb82ce649b7465138b3ad56a5b36ed00cb01984feaf368349ac9c9564ac49bd64
  | 5, 0 => 0xcd6ab530cc25c3f0c7973e50c60bf870c4c5d8e0c28b7980c1289be0b9f91610b3a59030aa792d60a2cbf48099c5c18098a390108e79e160873431f085e77df0850117c0848241c07ea95fb07d2dc3e078f46c10750259106ecd51006cdd87206901b8f0686822b067001980661396f065040de064b87de05ee411205d74e8b0559bcca05391d21052bf180052681b40507218a0504ca7404e4f17304cc23000488a16604700947043d2f2b03c3cd9103ba7972039e2af1037515a8035e50400324d771030f275c03083efd02fadca402b3292402ad279002990aaa020372d901dad3480163d856013f5b1500a826d8006aef47002f302a00248f010015f852
  | 5, 1 => 0x1c71005a1c4b01d81c421a921c16cbda1c01a3d11bf82b021be3cc5c1b36bba31b27a41a1b2067e01a799f251a6ba9de1a3a986e19e3f29019c518d419c24769199acb1b180b6b9117df654e17df4e5e17d48742178e15a9171e742d170e79cd16d3f6761699c8c21698e2c21685dedd166dc27f165ce19615856b54156253a715143c0e14fe65dd14a45d691487f8091480329613d4f9eb1362ade0132e71981327a4201273ac8e125a1b421206d5e3113f1914110f220e110209bf10feba9e10af0379109e479b10686f3c1028e49b0fd25ac30f8e53450f895c920f6042c90f3ea30c0f2957980f1c3f490ef6cc6d0ed497230ec8f1f10e2b5ed70dadb37b
  | 5, 2 => 0x2be28fa12bdc6e442abcf6af2a7586212a3fa17829ebefb129de23ec28eee80128c5cc3228af9e58288944de27d3935a277d453227693b8e2765896a2720618526c9d3e226c51cea25edc8e42584b2b0252f7ec5251abc33250bf46424fec52524a43bfc246ff0d824185b08240b12fa24051ede23bc4f3d236aed0c2328a9fa22ed557822ca23d522c12bfe2299c2c22206953321ee654321c9061a21555df0213fb072213eeb0920bf0d8120a084cc206881652060e22b2035e74a1fcd483a1fac3bf61f42557d1eea1ba01edfd11c1e9e91de1de77dc41dd8ca451dacc3601d9ec3f11d88a7511d6de39b1d25b9c11cfac31c1ca4cb7c1c9919711c89854b
  | 5, 3 => 0x441a59cc4413e0bf431d0b5d42d5c9c541cc935f41a961bc4037beed3fb162233ea3a9cd3e8b79dd3e853b143e6800ff3dfc52003dcb4f5f3d7dcece3d4e543f3cf96dcf3c57b6b83c17d57e3c0feaf03bc3ad403b08b7683aa6087a3a25bbeb39d8d39c39a24a4d393c955b385df4a437fddc43375f80cc36f1e46636f13e6936a6722b367aba5a365f5c0335ebb3d93556700534c9b6b634719bdc34253f66340ca7d333ee5eda32e6be0a32857dea31ff4df8319c883f31889d34316545f53113db1b310ae98730d8707b30b6352f304887972fad7e542f9946b82f7d8ad62f40ee7e2f0a59242e88470a2df853282d4e11132cf11a522c5bd1a12c22f202
  | 5, 4 => 0x57e700025799ad205787441356f7df135661e7115652747e561a5f7255de083355280a21552548c155144c5854a292c9548a592753c8b01853af25f85341449252085f1251fbb8f951ef115251e4aa28518b0d965159df565145408c500946dc4ff319024f4e5ac74eb00a8d4df77b434dcd811c4d97e6044ceb2f974c63ee094c1a9f704c0d41454afe48c04afbca1a4afa58264a964cc94a9567c24a69f4f64a4fa03d4a09166649ead64849d9175d49b9071149aa1615498a274b494451cd4944316548eac08648e24ed4489bd4df4884b4c3484ed63947a45cd54689044b464efee1460164ef458bfc9b4544679a4526f990447eda7f4450b3c84435b30a
  | 5, 5 => 0x705d77597046fb656fb2496b6f4c02046f3bdb976f2a413e6e98cd936e8343956e306cbf6dcc7ef56dbeb3306ccf77456c0d60786bc0f2e96b430f836a60860769dd3b2669be600a6988443168d73dd667cceeed66b64ce066920ee2667a31a866472aaf661630d365e724776587d5206550607264ebead364e0a2d664a5e0246490649f63dd439b637b247663788424636f0007634de366629e7989622fafa3621146386204091f61818580614f4b1d60fa43f260dc704c60b0f5595f3b8e395f390a8f5f2f52875de2f8745dd6e0ee5d9ae0fc5cb633135c4766ec5bdd383c5bbb5e3f5ac85d955abfa50f5ab6921b5a143dd458d0c7a558a7448f58063cf6
  | 5, 6 => 0x897276128834e6c487a4fde0872987d586f03fde86778192865c250e8645e7c085d09c8d85c25fb08570ac0c84f9148283d2318083aea36a838ae19682c0eb1e8278ab0f81d40e9381c4301981bb7635817db77080ea9ebc80a1ac72804b5e4a7f52d3f27f47b3137e73910f7e1e9a1a7df3b1977dc031f07db68f067d4a794b7cd337f67ccbcfbf7c8bf50e7c1568d27c142bfd7bd8a2d37bcc67217b0658497a4d9b7a79a75d7979a67794794adb8c79206ca3784f2f4178046ff077e0d29d77925d93777f62c97650c7e8760fea9775613c5d75304fb174b1e57474377ba07408c0aa739e90db738814e7733203f3729331ec726a47cc71c25d5b71162075
  | 5, 7 => 0xaab82fb9aa3a25e5a9f041f1a9caf192a8c1321aa8829cf8a84bc992a77c10e8a69b9a34a4f5ac41a4b9d8f6a4481f67a31d1438a31534c5a30fe1cba2d1a1fda11cef51a0b02ea19fd38e2d9d8362ac9d2f3a6e9c5d454a9c172ce49aeba27b9a79411b99c981d29933b582992909a89905d80598a8e05197ac88b597839efb974ad13196ece81b96e7f850967790ce964c223795e8071695e7f0269559ec089538025b9525cfd0950cf83294e1b43394766447938f0b4c9336774c9306804692acff31929099d192700a25925687d991698ddf91224af790e4dbd490cbf55b9064c0fd8d3961788d24e1118ccb4fca8c2f657d8a6aa1578a31596089e1f433
  | 5, 8 => 0xdc19b0bcdc0b9c0cdb2045c2d9aabf7ed9162124d5d60b15d5865738d53ae4fdd4f3a215d4c9a748d330abe9d1b28893d17b30dcd0a768c5cf4de254ce3a175ace11fda8cdfa6895cbc9b3cecb48c854cb29ed38ca42cb04c9be091dc9366b68c7554453c5b4d457c5146995c2524ec8c2283ce4c09b0805c0154bf1bf538053bf4e85a2bf45b277be21c041bdf5348fbdf42406bdd6a7f1bc8ddcdcbc1d1a23bb867096bb39b9e4bb20d6a3bab72861baab3eacb9f079dbb9cc4f08b80723a7b693974fb5343d46b437bfdbb420b395b3d3e101b36ed00cb1f700a2b174d40ab0ebadd3aee8788aadd9edd9adca0b6badbf5f91abd58224ab0de6b7aabd2a6a
  | 5, 9 => 0xf7e31dfcf4a2047af4910e62f3798343f2378289f07aa1cdefd9b35eebd62e85e83e88e7e7d8c49fe77f3358e5b721fce2f59428df7e745ddf7e571bde3ec524dc3d5adb
  | 6, 0 => 0xefd9b35ee77f3358ce11fda8c85164d7c7b07668c7835ad3c5146995b229920caee8788aaabd2a6aaaa6fc90a885aebf9995314e9905d8059871cb0f90cbf55b8ea5a9158a6aa157815c858980bb971a80a1ac727cd337f678611714717186416f3bdb976e306cbf6de2552669dd3b2662fc07aa5ef3e16459b09d3d5072245c481a248141c6549641a6e5e13e853b143743a8b433ee5eda288944de250bf46421555df01fc635c91edfd11c1b2067e019e8b82517df654e161cc20713dc6222125d58cb0f1c3f49037515a802990aaa020372d900d94d03001dbf53
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x23
  | 3, 0 => 0x8e301d8dd41d01d3c874020001d208
  | 4, 0 => 0x20b21a3002123800542d348075b21d2d20534092404cd68748660068b2000070180003cb20005c25065d01d4900c100c
  | 4, 1 => 0x8cd25074034030084820521620315e60800149c20040b01e4c80032c04930502c521d34724064881e89601d0050084c9
  | 4, 2 => 0x74984934b6192588c96040163c000160900085d4474450525c000000684d21120669530764c0192e189d26020b013750
  | 4, 3 => 0x420085858878c2230d800d6236897853404d569d71f0182120185c32238c061c1d835615124c22254008964060041a
  | 4, 4 => 0xc6230086002e370055201924a0057840180004c010d55278079801a00845c34121701d
  | 5, 0 => 0x18130144b2418800002c064114500914004b15018930f04d3c52440440400130001c504c0000446411818894c1100004
  | 5, 1 => 0x1c13cb4060c104418468604c19304526105a45315804705761201268071c0014c30170412c33d935319819c015649600
  | 5, 2 => 0x69500c00900965815724600b00370000604f19800d0466406851910006040112c910041701c48141c18404c34614118b
  | 5, 3 => 0x60c61101058100000044611a19210514531a25380054000600b6840466060452d245519e4913dc0005cc30618c3c0786
  | 5, 4 => 0x3c500134920510c14078418d24b55a14024448b3415e12c16801400106866001800000c01891c11490180c9612191051
  | 5, 5 => 0x1000430466461920120c14526446400c02d001701849825100118525a6051802c04c168978910104400b0c0043600005
  | 5, 6 => 0x6040040090414012404c000b88b64560518900065914424104531e01860d14078001c3161441403100c7004018089680
  | 5, 7 => 0x30131748184418119d00f4802450003104164403da15004048020511800c89218b60115501c0c44cc244181012484012
  | 5, 8 => 0x4c159324b00000c64010934404048d2c06476840560000043052c300500564134010069e2cb60010168040014f680144
  | 5, 9 => 0xc00660b0412c4001216000240
  | 6, 0 => 0x10451c60410001011c0140101101046041181186185041186000006145044001146041000001181001
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 4 s ws hint
  | 1 => checkCutEntry dom_41 roots_41 5 s ws hint
  | 2 => checkCutEntry dom_42 roots_42 6 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 4 s ws hint
  | 4 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 5 s ws hint
  | 6 => checkCutEntry dom_69 roots_69 5 s ws hint
  | 7 => checkCutEntry dom_73 roots_73 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_74 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_69 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_73 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_74 == dom_74) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_74 goalM u ys) : RunD dom_74 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_74 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
private theorem z4_144 : ∀ i, 144 ≤ i → i < 148 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 148 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split (range_split z4_72 z4_96) (range_split z4_120 z4_144)))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 288 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120))) (range_split (range_split z5_144 (range_split z5_168 z5_192)) (range_split z5_216 (range_split z5_240 z5_264))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 96 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 6 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 0 = true)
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
def RootG (s : Nat) := ((roots_74.map (· &&& dom_74)).sublists.all
  (rootCheck dom_74 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_74 roots_74 goal_74 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_74

theorem low_74 : Lower dom_74 roots_74 goal_74 8 := S_74.noCircuit

def dom_75 : Nat := 0x5555555555555555
def goal_75 : Nat := 0x5000510104540555
def roots_75 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_75 : Lower dom_75 roots_75 goal_75 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 16, 18)] (by decide +kernel) (by decide +kernel) low_74

def dom_95 : Nat := 0x404000004040
def goal_95 : Nat := 0x400000000040
def roots_95 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_95
def pairsG : List (Nat × Nat) := [(14, 46), (38, 46), (38, 6), (14, 6)]
def r1sG : List Nat := [0xe, 0x26, 0x26, 0xe]
def r2sG : List Nat := [0x2e, 0x2e, 0x6, 0x6]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xe0e0e060606, 0x262626060606]
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4270c7c1387709d22ac19d5a
  | 3, 0 => 0x387709d2306ea5002ac19d5a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe2e4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000000100000001000002000000020000000004040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_95.map (· &&& dom_95)).sublists.all
  (rootCheck dom_95 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_95 roots_95 goal_95 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 4 := S_95.noCircuit

def dom_99 : Nat := 0x4040000040400000
def goal_99 : Nat := 0x4000000000400000
def roots_99 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_99
def pairsG : List (Nat × Nat) := [(54, 62), (30, 62), (30, 22), (54, 22)]
def r1sG : List Nat := [0x36, 0x1e, 0x1e, 0x36]
def r2sG : List Nat := [0x3e, 0x3e, 0x16, 0x16]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1e1e1e161616, 0x363636161616]
def goalM : Nat := goal_99 &&& dom_99
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe5059dc873706c355936a0c4
  | 3, 0 => 0xe5059dc85936a0c43e3c3e8c
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe220b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000000000000100000001000000000200000002000000000000040400000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_99 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_99 == dom_99) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_99 goalM u ys) : RunD dom_99 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_99 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_101 : Nat := 0x4040404040404040
def goal_101 : Nat := 0x4000400000400040
def roots_101 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_101
def pairsG : List (Nat × Nat) := [(54, 62), (30, 62), (14, 46), (38, 46), (30, 22), (54, 22), (38, 6), (14, 6), (38, 62), (14, 62), (14, 22), (38, 22), (30, 46), (54, 46), (54, 6), (30, 6)]
def r1sG : List Nat := [0x36, 0x1e, 0xe, 0x26, 0x1e, 0x36, 0x26, 0xe, 0x26, 0xe, 0xe, 0x26, 0x1e, 0x36, 0x36, 0x1e]
def r2sG : List Nat := [0x3e, 0x3e, 0x2e, 0x2e, 0x16, 0x16, 0x6, 0x6, 0x3e, 0x3e, 0x16, 0x16, 0x2e, 0x2e, 0x6, 0x6]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e060606, 0x1e1e1e060606, 0x262626060606]
def goalM : Nat := goal_101 &&& dom_101
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb5cb5acd
  | 3, 0 => 0x1119b7200a24c4cb
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x34b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080800000000100010001000100000200020002000200000000040404040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969969669699696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xb5901462
  | 3, 0 => 0xcfc9dfd3b5901462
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
  | 0 => checkCutEntry dom_95 roots_95 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_101 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_101 == dom_101) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_101 goalM u ys) : RunD dom_101 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_101 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_101.map (· &&& dom_101)).sublists.all
  (rootCheck dom_101 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_101 roots_101 goal_101 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_101

theorem low_101 : Lower dom_101 roots_101 goal_101 4 := S_101.noCircuit

def dom_102 : Nat := 0x4444444444444444
def goal_102 : Nat := 0x4000400004440444
def roots_102 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_102 : Lower dom_102 roots_102 goal_102 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 10, 14)] (by decide +kernel) (by decide +kernel) low_101

def dom_111 : Nat := 0x440000004400
def goal_111 : Nat := 0x400000000400
def roots_111 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_111
def pairsG : List (Nat × Nat) := [(42, 46), (14, 46), (42, 10), (14, 10)]
def r1sG : List Nat := [0x2a, 0xe, 0x2a, 0xe]
def r2sG : List Nat := [0x2e, 0x2e, 0xa, 0xa]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xe0e0e0a0a0a, 0x2a2a2a0a0a0a]
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xaaeb0758667631420376a1c8
  | 3, 0 => 0xaaeb0758667631421fcaf54e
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
  | 0 => 0x88000000000100000001000020000000200000000004400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_111.map (· &&& dom_111)).sublists.all
  (rootCheck dom_111 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_111 roots_111 goal_111 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 4 := S_111.noCircuit

def dom_115 : Nat := 0x4400000044000000
def goal_115 : Nat := 0x4000000004000000
def roots_115 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_115
def pairsG : List (Nat × Nat) := [(30, 62), (58, 62), (30, 26), (58, 26)]
def r1sG : List Nat := [0x1e, 0x3a, 0x1e, 0x3a]
def r2sG : List Nat := [0x3e, 0x3e, 0x1a, 0x1a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1e1e1e1a1a1a, 0x3a3a3a1a1a1a]
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xed6c895de0bdddbbda011bf4
  | 3, 0 => 0xe0bdddbbda011bf4c0b0e38a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0xd238b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880000000000000100000001000000002000000020000000000000044000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_115.map (· &&& dom_115)).sublists.all
  (rootCheck dom_115 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_115 roots_115 goal_115 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 4 := S_115.noCircuit

def dom_120 : Nat := 0x444400004444
def goal_120 : Nat := 0x400000000444
def roots_120 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404000004040, 10, 14)] (by decide +kernel) (by decide +kernel) low_95

def dom_126 : Nat := 0x4444000044440000
def goal_126 : Nat := 0x4000000004440000
def roots_126 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_126 : Lower dom_126 roots_126 goal_126 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040000040400000, 26, 30)] (by decide +kernel) (by decide +kernel) low_99

def dom_147 : Nat := 0x5000500050005
def goal_147 : Nat := 0x100040005
def roots_147 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_147
def pairsG : List (Nat × Nat) := [(16, 18), (50, 18), (34, 32), (34, 2), (16, 0), (48, 32), (34, 18), (16, 2), (16, 32), (48, 18), (34, 0), (50, 32), (50, 2), (48, 0), (48, 2), (50, 0)]
def r1sG : List Nat := [0x10, 0x32, 0x22, 0x22, 0x10, 0x30, 0x22, 0x10, 0x10, 0x30, 0x22, 0x32, 0x32, 0x30, 0x30, 0x32]
def r2sG : List Nat := [0x12, 0x12, 0x20, 0x2, 0x0, 0x20, 0x12, 0x2, 0x20, 0x12, 0x0, 0x20, 0x2, 0x0, 0x2, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x101010000000, 0x222222000000, 0x303030000000]
def goalM : Nat := goal_147 &&& dom_147
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfadfc2dbf523b4c6e1da9f0ec0eca5b5a7e781e89d91fdab8805d876639ee0854a9d287b37d4991e
  | 4, 0 => 0x9d91fdab639ee085
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6303654383136503851386339633865383238753
  | 4, 0 => 0x86338653
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2800280008000d000500000000a0008000a000940000001400020002000200024000400000000200020002000240000000400000002800000028000000050005
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffe6efffffbb39c4e9c4e63b163b1044c0191
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xad34092452cb024352cb0000ad340000fdbcf6db
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 51 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_147 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_147 goalM u ys) : RunD dom_147 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_147 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_147.map (· &&& dom_147)).sublists.all
  (rootCheck dom_147 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_147 roots_147 goal_147 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_147

theorem low_147 : Lower dom_147 roots_147 goal_147 5 := S_147.noCircuit

def dom_160 : Nat := 0x500050005000500
def goal_160 : Nat := 0x10004000500
def roots_160 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_160
def pairsG : List (Nat × Nat) := [(24, 26), (24, 8), (56, 40), (42, 10), (58, 26), (42, 40), (24, 40), (56, 26), (24, 10), (42, 26), (56, 8), (58, 10), (42, 8), (58, 40), (56, 10), (58, 8)]
def r1sG : List Nat := [0x18, 0x18, 0x38, 0x2a, 0x3a, 0x2a, 0x18, 0x38, 0x18, 0x2a, 0x38, 0x3a, 0x2a, 0x3a, 0x38, 0x3a]
def r2sG : List Nat := [0x1a, 0x8, 0x28, 0xa, 0x1a, 0x28, 0x28, 0x1a, 0xa, 0x1a, 0x8, 0xa, 0x8, 0x28, 0xa, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x181818080808, 0x2a2a2a080808, 0x383838080808]
def goalM : Nat := goal_160 &&& dom_160
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf6368fe1e77026e3decadb03ad2a32ffa6677f2c8c4f644474e3af66661e493c4cd4f91d3c80538f
  | 4, 0 => 0xdecadb0374e3af66
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8313963386338753630385138653832365436503
  | 4, 0 => 0x86338653
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x280028000800080500050000000000a0008000a0008014000000140000020002000200020040004000000000020002000200020040000000400000000028000000280000000005000500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffebcffffedd7ba38ba3845c745c712280143
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb46620644b9902914b990000b4660000fd6edf9b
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_160 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_160 goalM u ys) : RunD dom_160 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_160 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_160.map (· &&& dom_160)).sublists.all
  (rootCheck dom_160 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_160 roots_160 goal_160 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_160

theorem low_160 : Lower dom_160 roots_160 goal_160 5 := S_160.noCircuit

def dom_171 : Nat := 0x505050505050505
def goal_171 : Nat := 0x10104040505
def roots_171 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_171
def pairsG : List (Nat × Nat) := [(24, 26), (16, 18), (50, 18), (24, 8), (56, 40), (42, 10), (34, 32), (34, 2), (58, 26), (16, 0), (48, 32), (42, 40), (16, 26), (24, 40), (56, 26), (34, 18), (34, 10), (16, 8), (48, 40), (16, 2), (50, 26), (16, 32), (24, 10), (48, 18), (42, 26), (24, 18), (34, 40), (56, 8), (58, 18), (34, 0), (50, 32), (42, 32), (58, 10), (42, 2), (50, 2), (48, 0), (42, 8), (24, 0), (56, 32), (58, 40), (16, 40), (48, 26), (16, 10), (34, 26), (42, 18), (48, 8), (50, 10), (24, 2), (48, 2), (24, 32), (56, 18), (34, 8), (50, 40), (56, 10), (50, 0), (42, 0), (58, 32), (58, 2), (56, 0), (58, 8), (48, 10), (56, 2), (50, 8), (58, 0)]
def r1sG : List Nat := [0x18, 0x10, 0x32, 0x18, 0x38, 0x2a, 0x22, 0x22, 0x3a, 0x10, 0x30, 0x2a, 0x10, 0x18, 0x38, 0x22, 0x22, 0x10, 0x30, 0x10, 0x32, 0x10, 0x18, 0x30, 0x2a, 0x18, 0x22, 0x38, 0x3a, 0x22, 0x32, 0x2a, 0x3a, 0x2a, 0x32, 0x30, 0x2a, 0x18, 0x38, 0x3a, 0x10, 0x30, 0x10, 0x22, 0x2a, 0x30, 0x32, 0x18, 0x30, 0x18, 0x38, 0x22, 0x32, 0x38, 0x32, 0x2a, 0x3a, 0x3a, 0x38, 0x3a, 0x30, 0x38, 0x32, 0x3a]
def r2sG : List Nat := [0x1a, 0x12, 0x12, 0x8, 0x28, 0xa, 0x20, 0x2, 0x1a, 0x0, 0x20, 0x28, 0x1a, 0x28, 0x1a, 0x12, 0xa, 0x8, 0x28, 0x2, 0x1a, 0x20, 0xa, 0x12, 0x1a, 0x12, 0x28, 0x8, 0x12, 0x0, 0x20, 0x20, 0xa, 0x2, 0x2, 0x0, 0x8, 0x0, 0x20, 0x28, 0x28, 0x1a, 0xa, 0x1a, 0x12, 0x8, 0xa, 0x2, 0x2, 0x20, 0x12, 0x8, 0x28, 0xa, 0x0, 0x0, 0x20, 0x2, 0x0, 0x8, 0xa, 0x2, 0x8, 0x0]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x101010000000, 0x181818000000, 0x222222000000]
def goalM : Nat := goal_171 &&& dom_171
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa2f4b13094a498c75392e02d1d466a41
  | 4, 0 => 0x5a1baecc
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8c1d64eb47a33
  | 4, 0 => 0x1633
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x14141414040404068282828000000050500000505000020202020202020240400000404000000028280000282800000005050505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffffffffffffffffd7adffd95cdf4ff77e7ed5afe771f3427a7680aee761b3427a7680aee761b00881812a50188e000028520026a320b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcdda21f8ec262e58011201c0c4242c5000041a001390d107cdda21f8ec262e580000000000000000fffbe5ffec6f2ef8feedfe3f3bdbd3af
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 3 => 1
  | 4 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa519afc6
  | 4, 0 => 0xd2fd553fa519afc6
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
  | 0 => checkCutEntry dom_147 roots_147 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_171 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_147 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_171 goalM u ys) : RunD dom_171 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_171 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
def RootG (s : Nat) := ((roots_171.map (· &&& dom_171)).sublists.all
  (rootCheck dom_171 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_171 roots_171 goal_171 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_171

theorem low_171 : Lower dom_171 roots_171 goal_171 5 := S_171.noCircuit

def dom_180 : Nat := 0x505000005050
def goal_180 : Nat := 0x500000000050
def roots_180 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_180
def pairsG : List (Nat × Nat) := [(14, 46), (36, 44), (38, 46), (12, 44), (12, 4), (36, 4), (38, 6), (14, 6), (12, 46), (36, 46), (36, 6), (12, 6), (38, 44), (14, 44), (14, 4), (38, 4)]
def r1sG : List Nat := [0xe, 0x24, 0x26, 0xc, 0xc, 0x24, 0x26, 0xe, 0xc, 0x24, 0x24, 0xc, 0x26, 0xe, 0xe, 0x26]
def r2sG : List Nat := [0x2e, 0x2c, 0x2e, 0x2c, 0x4, 0x4, 0x6, 0x6, 0x2e, 0x2e, 0x6, 0x6, 0x2c, 0x2c, 0x4, 0x4]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c040404, 0xe0e0e040404, 0x242424040404]
def goalM : Nat := goal_180 &&& dom_180
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xef0183da
  | 3, 0 => 0xba33c3711dff0449
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000000140000001400002800000028000000005050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9666699996666999
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xc6a10d07
  | 3, 0 => 0xc6a10d07c3926942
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
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_180 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_180 == dom_180) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_180 goalM u ys) : RunD dom_180 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_180 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_180.map (· &&& dom_180)).sublists.all
  (rootCheck dom_180 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_180 roots_180 goal_180 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_180

theorem low_180 : Lower dom_180 roots_180 goal_180 4 := S_180.noCircuit

def dom_184 : Nat := 0x5050000050500000
def goal_184 : Nat := 0x5000000000500000
def roots_184 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_184
def pairsG : List (Nat × Nat) := [(52, 60), (28, 60), (54, 62), (30, 62), (28, 20), (52, 20), (30, 22), (54, 22), (52, 62), (28, 62), (28, 22), (52, 22), (54, 60), (30, 60), (30, 20), (54, 20)]
def r1sG : List Nat := [0x34, 0x1c, 0x36, 0x1e, 0x1c, 0x34, 0x1e, 0x36, 0x34, 0x1c, 0x1c, 0x34, 0x36, 0x1e, 0x1e, 0x36]
def r2sG : List Nat := [0x3c, 0x3c, 0x3e, 0x3e, 0x14, 0x14, 0x16, 0x16, 0x3e, 0x3e, 0x16, 0x16, 0x3c, 0x3c, 0x14, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1c1c1c141414, 0x1e1e1e141414, 0x343434141414]
def goalM : Nat := goal_184 &&& dom_184
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1fa0099d
  | 3, 0 => 0x8c855f8e017160fa
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x34b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000000140000001400000000280000002800000000000050500000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x99a5665a99a5665a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x4feab286
  | 3, 0 => 0x6a247df74feab286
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
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_184 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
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
def RootG (s : Nat) := ((roots_184.map (· &&& dom_184)).sublists.all
  (rootCheck dom_184 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_184 roots_184 goal_184 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_184

theorem low_184 : Lower dom_184 roots_184 goal_184 4 := S_184.noCircuit

def dom_186 : Nat := 0x5050505050505050
def goal_186 : Nat := 0x5000500000500050
def roots_186 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_186
def pairsG : List (Nat × Nat) := [(52, 60), (28, 60), (54, 62), (30, 62), (14, 46), (36, 44), (38, 46), (12, 44), (28, 20), (52, 20), (30, 22), (54, 22), (12, 4), (36, 4), (38, 6), (14, 6), (36, 60), (12, 60), (12, 46), (38, 62), (36, 46), (14, 62), (52, 62), (28, 62), (12, 20), (36, 6), (12, 6), (36, 20), (14, 22), (38, 44), (38, 22), (14, 44), (52, 44), (28, 22), (30, 46), (28, 44), (52, 22), (54, 46), (54, 60), (30, 60), (14, 4), (38, 4), (28, 4), (52, 4), (30, 20), (54, 6), (30, 6), (54, 20), (36, 62), (12, 62), (28, 46), (52, 46), (12, 22), (36, 22), (38, 60), (14, 60), (52, 6), (28, 6), (54, 44), (30, 44), (14, 20), (38, 20), (30, 4), (54, 4)]
def r1sG : List Nat := [0x34, 0x1c, 0x36, 0x1e, 0xe, 0x24, 0x26, 0xc, 0x1c, 0x34, 0x1e, 0x36, 0xc, 0x24, 0x26, 0xe, 0x24, 0xc, 0xc, 0x26, 0x24, 0xe, 0x34, 0x1c, 0xc, 0x24, 0xc, 0x24, 0xe, 0x26, 0x26, 0xe, 0x34, 0x1c, 0x1e, 0x1c, 0x34, 0x36, 0x36, 0x1e, 0xe, 0x26, 0x1c, 0x34, 0x1e, 0x36, 0x1e, 0x36, 0x24, 0xc, 0x1c, 0x34, 0xc, 0x24, 0x26, 0xe, 0x34, 0x1c, 0x36, 0x1e, 0xe, 0x26, 0x1e, 0x36]
def r2sG : List Nat := [0x3c, 0x3c, 0x3e, 0x3e, 0x2e, 0x2c, 0x2e, 0x2c, 0x14, 0x14, 0x16, 0x16, 0x4, 0x4, 0x6, 0x6, 0x3c, 0x3c, 0x2e, 0x3e, 0x2e, 0x3e, 0x3e, 0x3e, 0x14, 0x6, 0x6, 0x14, 0x16, 0x2c, 0x16, 0x2c, 0x2c, 0x16, 0x2e, 0x2c, 0x16, 0x2e, 0x3c, 0x3c, 0x4, 0x4, 0x4, 0x4, 0x14, 0x6, 0x6, 0x14, 0x3e, 0x3e, 0x2e, 0x2e, 0x16, 0x16, 0x3c, 0x3c, 0x6, 0x6, 0x2c, 0x2c, 0x14, 0x14, 0x4, 0x4]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0xe0e0e040404, 0x1c1c1c040404]
def goalM : Nat := goal_186 &&& dom_186
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb563528
  | 3, 0 => 0xf3e5a53d075d207a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a0a00000000140014001400140000280028002800280000000050505050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa569aa716a596a655a96558e95a6959aa569aa716a596a655a96558e95a6959a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xccf00eda0ff00ff0ccf00eda0ff00fff330ff125f00ff00f330ff125f00ff00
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
  | 2, 0 => 0xf29c903e
  | 3, 0 => 0xf29c903e0f5b70fb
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
  | 0 => checkCutEntry dom_27 roots_27 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_186 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)], [(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_186 == dom_186) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_186 goalM u ys) : RunD dom_186 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_186 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_186.map (· &&& dom_186)).sublists.all
  (rootCheck dom_186 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_186 roots_186 goal_186 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_186

theorem low_186 : Lower dom_186 roots_186 goal_186 4 := S_186.noCircuit

def dom_188 : Nat := 0x55005500550055
def goal_188 : Nat := 0x100540055
def roots_188 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_188 : Lower dom_188 roots_188 goal_188 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 16, 18)] (by decide +kernel) (by decide +kernel) low_41

def dom_202 : Nat := 0x5500550055005500
def goal_202 : Nat := 0x5000510004000500
def roots_202 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_202 : Lower dom_202 roots_202 goal_202 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000, 8, 12)] (by decide +kernel) (by decide +kernel) low_160

def dom_205 : Nat := 0x550000005500
def goal_205 : Nat := 0x510000000500
def roots_205 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_205 : Lower dom_205 roots_205 goal_205 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440000004400, 40, 42)] (by decide +kernel) (by decide +kernel) low_111

def dom_211 : Nat := 0x5500000055000000
def goal_211 : Nat := 0x5000000004000000
def roots_211 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_211 : Lower dom_211 roots_211 goal_211 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400000044000000, 24, 26)] (by decide +kernel) (by decide +kernel) low_115

def dom_220 : Nat := 0x555500005555
def goal_220 : Nat := 0x510100000555
def roots_220 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_220 : Lower dom_220 roots_220 goal_220 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 32, 34)] (by decide +kernel) (by decide +kernel) low_56

def dom_225 : Nat := 0x555500000000
def goal_225 : Nat := 0x510100000000
def roots_225 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_225
def pairsG : List (Nat × Nat) := [(42, 46), (36, 44), (38, 46), (34, 32), (36, 32), (42, 40), (34, 46), (36, 46), (38, 44), (36, 40), (42, 44), (34, 40), (42, 32), (38, 32), (34, 44), (38, 40)]
def r1sG : List Nat := [0x2a, 0x24, 0x26, 0x22, 0x24, 0x2a, 0x22, 0x24, 0x26, 0x24, 0x2a, 0x22, 0x2a, 0x26, 0x22, 0x26]
def r2sG : List Nat := [0x2e, 0x2c, 0x2e, 0x20, 0x20, 0x28, 0x2e, 0x2e, 0x2c, 0x28, 0x2c, 0x28, 0x20, 0x20, 0x2c, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x222222202020, 0x242424202020, 0x262626202020]
def goalM : Nat := goal_225 &&& dom_225
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xefc1682666820991
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000141400000000222200000000111100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1421a396fd6d0292
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe745c700c5ff3a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_225 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_225 goalM u ys) : RunD dom_225 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_225 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_225.map (· &&& dom_225)).sublists.all
  (rootCheck dom_225 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_225 roots_225 goal_225 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_225

theorem low_225 : Lower dom_225 roots_225 goal_225 4 := S_225.noCircuit

def dom_226 : Nat := 0x555500005555
def goal_226 : Nat := 0x510100000555
def roots_226 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_226
def pairsG : List (Nat × Nat) := [(42, 46), (14, 46), (36, 44), (38, 46), (12, 44), (42, 10), (34, 32), (34, 2), (36, 32), (14, 10), (12, 4), (36, 4), (12, 8), (38, 6), (14, 6), (42, 40), (34, 46), (12, 46), (36, 46), (36, 6), (12, 6), (34, 10), (34, 6), (12, 10), (38, 44), (14, 44), (12, 40), (36, 40), (42, 44), (34, 40), (34, 0), (42, 32), (14, 4), (36, 0), (42, 2), (12, 0), (14, 8), (38, 4), (38, 32), (14, 2), (42, 8), (38, 2), (34, 44), (12, 2), (36, 2), (42, 6), (12, 32), (14, 40), (38, 40), (36, 8), (38, 10), (34, 8), (34, 4), (42, 0), (38, 0), (14, 0), (36, 10), (38, 8), (14, 32), (42, 4)]
def r1sG : List Nat := [0x2a, 0xe, 0x24, 0x26, 0xc, 0x2a, 0x22, 0x22, 0x24, 0xe, 0xc, 0x24, 0xc, 0x26, 0xe, 0x2a, 0x22, 0xc, 0x24, 0x24, 0xc, 0x22, 0x22, 0xc, 0x26, 0xe, 0xc, 0x24, 0x2a, 0x22, 0x22, 0x2a, 0xe, 0x24, 0x2a, 0xc, 0xe, 0x26, 0x26, 0xe, 0x2a, 0x26, 0x22, 0xc, 0x24, 0x2a, 0xc, 0xe, 0x26, 0x24, 0x26, 0x22, 0x22, 0x2a, 0x26, 0xe, 0x24, 0x26, 0xe, 0x2a]
def r2sG : List Nat := [0x2e, 0x2e, 0x2c, 0x2e, 0x2c, 0xa, 0x20, 0x2, 0x20, 0xa, 0x4, 0x4, 0x8, 0x6, 0x6, 0x28, 0x2e, 0x2e, 0x2e, 0x6, 0x6, 0xa, 0x6, 0xa, 0x2c, 0x2c, 0x28, 0x28, 0x2c, 0x28, 0x0, 0x20, 0x4, 0x0, 0x2, 0x0, 0x8, 0x4, 0x20, 0x2, 0x8, 0x2, 0x2c, 0x2, 0x2, 0x6, 0x20, 0x28, 0x28, 0x8, 0xa, 0x8, 0x4, 0x0, 0x0, 0x0, 0xa, 0x8, 0x20, 0x4]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xc0c0c000000, 0xe0e0e000000, 0x222222000000]
def goalM : Nat := goal_226 &&& dom_226
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 15
  | 5 => 14
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb2ac0e9b
  | 3, 0 => 0xebb2fecde95af4ece01fc8e3af36f3da84caa5fb1da2ae90
  | 4, 0 => 0xed966f21d9ec7b72d7095bc3bb27707590bb22966446206c5e56d9464aace5974286097839cd9f5a2623abab1c52a93516d4914a08a8b58600477dec
  | 5, 0 => 0xc1821dfaaef6d5778f6b1d3b7bc1298c757a2e40662cfb1261d03a9160aee32752830763528120304d04ef784a21cfc9265277da03b1bcf7
  | 6, 0 => 0xd9456f18c59b7b69
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xa22
  | 3, 0 => 0x22819c4a338aca6b414c0b2930a03
  | 4, 0 => 0x520c04520e045182048b10540458538c0c448a8c548a8e548b94648a50648a50747988048a0c4479c804898814
  | 5, 0 => 0x22f5180b17b5465045e622022f39122f524ca07a8c048bd493a822a41900f51c0917a8c45045483a022a3052517a8cb17a9065
  | 6, 0 => 0x8bd4648bd474
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000aa01540000014002a8000000000545400005454a8a800000001414000014142828000000005000000050008888000088884444000044442aa800002aa85050000050508a8000008a804040001555402a8000002a800000005555
  | 1 => 0x1555400014142aaa80000000550500005505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xca0e99d9692d633ca0e99d9692d633820210490008021fffffffffffffffb7f3766f96da9ed7c7dafb0f9e7f1e3471262090c290c480c89906925612efda7f5f361e2eb102580a0c9e1d14b7f3766f96da9ed8382504f06180e1b7f3766f96da9ed480c8990692561235f1662696d29cc480c89906925612
  | 1 => 0xfffffffffffffffb7f3766f96da9edcb8ed9df6f3d6f3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x30f85103fa7923f00184003f07801f00184003f07801f9143ea513ff6ebf00004001307001f8102421135f6c1f00004001307001f00004001307001f1043a8400ff62abefbc57bff009d54ffffbffecf8ffe07efdbdeeca093e09143aa500f86ea0ffffbffecf8ffe0cf07aefc0586dc0bfe3bbf40f87ea0
  | 1 => 0xc11e461bf5fed5f401c440bf07815f7efdfdeffa793ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6103000000610100000061000000005103000000410100000041000000002104000000210300000021010000002100000000000500000000040000000003000000000200000000010000000000
  | 1 => 0xd40144830400038042010002804201000200420000014482040000048104000000e104000000a104000000a103000000a101000000a10000000081000000006104
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
  | 2 => 1
  | 3 => 9
  | 4 => 43
  | 5 => 34
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x8722afdc
  | 3, 0 => 0xe263bc87ce986c9ebb3cf111a9a5cfa9a74dc5c893132c77921c61ab90bb22961ffab871
  | 4, 0 => 0xf6e97ff7f56ef06fec9d8a3de9230538e5525e8fe389a516d9456f18d6013f99cc482b35cc30ce46c6b2b65bc59b7b69c35f6814b025a2fdae207249a4b8d5f49b780cb29740a83393132c778f6b1d3b7bc1298c74ddb85d745250d1708c79476fd8cf666c2f91da68f75e47662cfb1260aee3275ba7475756292f6c52830763509c2cbd4d04ef784b9f96344919b39f46217e493d7357c63677dc1a31b162b82f946aeb1e104b6d032a9d9b
  | 5, 0 => 0xf007c948ed24a999dd72ead4d97ab5ead96802f2d9456f18d68f79a5d2ed3719cebfbb5dc59b7b69c44c091ac28cd7a4beb80a3aba375f73b609e3b7affedfb7add82a4b9b4ce1c886717dc484e569807bebca097364819972c78a155fba8dea5720b1b747fb6c753f49424c3ed72c813743dafd3677dc1a31af75a21b93d66012a8842b0a72a17e
  | 6, 0 => 0xdd72ead4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1c
  | 3, 0 => 0xbde57bc6f7a
  | 4, 0 => 0x44ef004c99026b251c809d4b340ca54ccb92a6bb3ef20295543422
  | 5, 0 => 0x6800c000002400000000a34098818c020880300040
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_180 roots_180 4 s ws hint
  | 3 => checkCutEntry dom_205 roots_205 5 s ws hint
  | 4 => checkCutEntry dom_220 roots_220 6 s ws hint
  | 5 => checkCutEntry dom_225 roots_225 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_226 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_180 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_205 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_220 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_226 goalM u ys) : RunD dom_226 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_226 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
def RootG (s : Nat) := ((roots_226.map (· &&& dom_226)).sublists.all
  (rootCheck dom_226 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_226 roots_226 goal_226 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_226

theorem low_226 : Lower dom_226 roots_226 goal_226 7 := S_226.noCircuit

def dom_228 : Nat := 0x5555000055550000
def goal_228 : Nat := 0x5000000004540000
def roots_228 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_228 : Lower dom_228 roots_228 goal_228 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000, 16, 18)] (by decide +kernel) (by decide +kernel) low_62

def dom_231 : Nat := 0x55550000
def goal_231 : Nat := 0x4540000
def roots_231 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_231
def pairsG : List (Nat × Nat) := [(24, 26), (16, 20), (16, 18), (28, 20), (30, 22), (30, 26), (16, 22), (16, 26), (28, 22), (24, 20), (28, 26), (24, 18), (30, 18), (30, 20), (24, 22), (28, 18)]
def r1sG : List Nat := [0x18, 0x10, 0x10, 0x1c, 0x1e, 0x1e, 0x10, 0x10, 0x1c, 0x18, 0x1c, 0x18, 0x1e, 0x1e, 0x18, 0x1c]
def r2sG : List Nat := [0x1a, 0x14, 0x12, 0x14, 0x16, 0x1a, 0x16, 0x1a, 0x16, 0x14, 0x1a, 0x12, 0x12, 0x14, 0x16, 0x12]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1e1e1e121212, 0x1c1c1c141414, 0x1e1e1e141414]
def goalM : Nat := goal_231 &&& dom_231
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbbd55f07a1e221b5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000141400002222000011110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff39b5383030cfcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4a1635addf5220a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_231 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_231 goalM u ys) : RunD dom_231 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_231 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_231.map (· &&& dom_231)).sublists.all
  (rootCheck dom_231 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_231 roots_231 goal_231 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_231

theorem low_231 : Lower dom_231 roots_231 goal_231 4 := S_231.noCircuit

def dom_233 : Nat := 0x5555000055550000
def goal_233 : Nat := 0x5000000004540000
def roots_233 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_233
def pairsG : List (Nat × Nat) := [(52, 60), (24, 26), (28, 60), (54, 62), (30, 62), (16, 20), (56, 60), (58, 62), (16, 18), (50, 18), (28, 20), (52, 20), (30, 22), (30, 26), (54, 22), (58, 26), (56, 62), (16, 22), (16, 26), (52, 62), (48, 60), (28, 62), (24, 60), (50, 62), (56, 26), (58, 60), (28, 22), (24, 20), (48, 20), (52, 22), (28, 26), (50, 26), (48, 18), (54, 60), (50, 22), (24, 18), (30, 60), (58, 18), (54, 18), (30, 18), (30, 20), (54, 20), (48, 62), (24, 62), (16, 60), (24, 22), (48, 26), (48, 22), (50, 60), (54, 26), (52, 18), (28, 18), (50, 20), (56, 20), (56, 18), (58, 22), (16, 62), (56, 22), (52, 26), (58, 20)]
def r1sG : List Nat := [0x34, 0x18, 0x1c, 0x36, 0x1e, 0x10, 0x38, 0x3a, 0x10, 0x32, 0x1c, 0x34, 0x1e, 0x1e, 0x36, 0x3a, 0x38, 0x10, 0x10, 0x34, 0x30, 0x1c, 0x18, 0x32, 0x38, 0x3a, 0x1c, 0x18, 0x30, 0x34, 0x1c, 0x32, 0x30, 0x36, 0x32, 0x18, 0x1e, 0x3a, 0x36, 0x1e, 0x1e, 0x36, 0x30, 0x18, 0x10, 0x18, 0x30, 0x30, 0x32, 0x36, 0x34, 0x1c, 0x32, 0x38, 0x38, 0x3a, 0x10, 0x38, 0x34, 0x3a]
def r2sG : List Nat := [0x3c, 0x1a, 0x3c, 0x3e, 0x3e, 0x14, 0x3c, 0x3e, 0x12, 0x12, 0x14, 0x14, 0x16, 0x1a, 0x16, 0x1a, 0x3e, 0x16, 0x1a, 0x3e, 0x3c, 0x3e, 0x3c, 0x3e, 0x1a, 0x3c, 0x16, 0x14, 0x14, 0x16, 0x1a, 0x1a, 0x12, 0x3c, 0x16, 0x12, 0x3c, 0x12, 0x12, 0x12, 0x14, 0x14, 0x3e, 0x3e, 0x3c, 0x16, 0x1a, 0x16, 0x3c, 0x1a, 0x12, 0x12, 0x14, 0x14, 0x12, 0x16, 0x3e, 0x16, 0x1a, 0x14]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x1e1e1e121212, 0x323232121212, 0x363636121212]
def goalM : Nat := goal_233 &&& dom_233
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 15
  | 5 => 13
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5a086193
  | 3, 0 => 0xd5c80cd39d5e557152e4edea
  | 4, 0 => 0xf4bc6985eb9d93dccb4522aac6526d0bb8d86f30b3e5b9919459ed9392b007fb49021fd7280807fb1f6dec271a98235d159b54811166a0d0049343b2
  | 5, 0 => 0xf4910638ee0d0663e721219ae22452bed8a50236d162cf18c62709beb3ba564492db6b48806eb7ce6daeb915079c096704039138
  | 6, 0 => 0x92b007fb80435481
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xa02
  | 3, 0 => 0x1128ce2819b0a13
  | 4, 0 => 0x8a0c448b94648a8c54520c148a8e54520e148b10548bd6a489882479881404585351841479c8149450648c0c44
  | 5, 0 => 0x8bcc44945ea32822a30901179c8917b54658bd462281ea30500f51c2808a9064045483a45ea49962f520cb17a8c15
  | 6, 0 => 0x8bd4648bd474
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000aa0000015400000140000002a800000000000005454000054540000a2220000a222000141400001414000028280000000000005000000050000000888800008888000044440000444400002aa800002aa8000050500000505000008a8000008a80000015400000154000000000002aaa80000000000054540000
  | 1 => 0x15554000141400002aaa8000000000005505000055050000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xae829b84f61b4d6ae801b04721b4d4ae00020030180c0c9f03f6e6a8fe9d76cfd997d7f3d7740e03d264287c1d40602422008480900801904420341489303f68280f29876cfc097d7f0d67ff7fe6fbbdfcbebbf1fc2d9bd783e2c970266a288ca89517d647b09e4b2910839984c663536008019044203414
  | 1 => 0xeffc7f7f7b9feddef7c667b399cac9bf9fdbddff7b7f6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5035c12c3fda0df1011c1202f900dd1011c1202f900ddfffffffffffffff9311f121af90cfdbb1bf163efb5cfd1011c1202f900dd1011c1202f900dd7ceecede5aff39a83113121a500c65efee3edfd06ff2244e40e9c104a302efee3edfd06ff22afca3ed3c025f20efee3edfd06ff22efee3edfd06ff22
  | 1 => 0xbb1bf163efb5cfd1011c1202f900dd54f5cfbc3fda3df
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x30820001840c000c200000510300020808001040000042080002103000108080008400000000a000000400000018000000800000020000000
  | 1 => 0x2400a4083804201140210080120410001c208000a10400050818002840400142000008100
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
  | 3 => 8
  | 4 => 42
  | 5 => 35
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xeaf28164e70434c55cadffe42398857a235c38c6205c17d41f6dec271a7b3688
  | 4, 0 => 0xfef9ed56f7219c1bf4910638f25cfffaf2269038e942d1e9e70434c5e24fb60be22452bed7d89acdd73f3befd4b46e20d44265d7cf761850c798e6f7c62709bec3d5fda5b8358373b5f73373b3ba5644b353eda9a636be3fa5e4090ba2b24575a037a7909b2c272292db6b4892b007fb84e9f12f806eb7ce8043548152edf9c6519e52b94ac4695e4481234f36956c5d30d12c0c2979e53417acce63174d679b0a3ce9c5082b6fe3
  | 5, 0 => 0xf52f55edf196ddbedba052e9d4b46e20d17892c4c6384ebcc3aa9a58bef61b9eb90ce9a8b6792228b5cbd026b47f0060b0e8cb6a9be52ae49a7d1ff2967d53d092b007fb87e1bb9487001648857e8fcb8410a05683846e03804354817311dc515be1bfb95b42059b54b408ee5172ef6c49750c3f4455c0023efca72b352a260a258b98950c380561025d6175
  | 6, 0 => 0x83846e03
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x5e718c6317
  | 4, 0 => 0x52301d1589ea051480c560554c76a0cb52636241525ba27305b3
  | 5, 0 => 0xca21806110180000004000040c041a0a000c2000802
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 5 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 5 s ws hint
  | 2 => checkCutEntry dom_184 roots_184 4 s ws hint
  | 3 => checkCutEntry dom_211 roots_211 5 s ws hint
  | 4 => checkCutEntry dom_228 roots_228 6 s ws hint
  | 5 => checkCutEntry dom_231 roots_231 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_233 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_184 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_211 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_233 goalM u ys) : RunD dom_233 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_233 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
def RootG (s : Nat) := ((roots_233.map (· &&& dom_233)).sublists.all
  (rootCheck dom_233 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_233 roots_233 goal_233 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_233

theorem low_233 : Lower dom_233 roots_233 goal_233 7 := S_233.noCircuit

def dom_235 : Nat := 0x55555555
def goal_235 : Nat := 0x4540555
def roots_235 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_235 : Lower dom_235 roots_235 goal_235 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 16, 18)] (by decide +kernel) (by decide +kernel) low_69

def dom_237 : Nat := 0x5555555500000000
def goal_237 : Nat := 0x5000510100000000
def roots_237 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_237 : Lower dom_237 roots_237 goal_237 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444400000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_73

def dom_238 : Nat := 0x5555555555555555
def goal_238 : Nat := 0x5000510104540555
def roots_238 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_238
def pairsG : List (Nat × Nat) := [(52, 60), (24, 26), (42, 46), (28, 60), (54, 62), (30, 62), (16, 20), (14, 46), (36, 44), (56, 60), (38, 46), (12, 44), (58, 62), (16, 18), (50, 18), (28, 20), (24, 8), (56, 40), (42, 10), (52, 20), (34, 32), (30, 22), (30, 26), (34, 2), (54, 22), (36, 32), (14, 10), (12, 4), (36, 4), (12, 8), (38, 6), (58, 26), (14, 6), (16, 0), (48, 32), (42, 40), (36, 60), (56, 62), (16, 22), (34, 46), (12, 60), (16, 26), (12, 46), (38, 62), (36, 46), (14, 62), (52, 62), (48, 60), (28, 62), (24, 60), (50, 62), (42, 62), (12, 20), (24, 40), (56, 26), (56, 44), (36, 6), (16, 4), (34, 18), (12, 6), (34, 10), (36, 20), (16, 8), (48, 40), (58, 46), (34, 6), (12, 10), (14, 22), (38, 44), (58, 60), (14, 26), (38, 22), (14, 44), (52, 44), (16, 2), (28, 22), (12, 40), (24, 20), (30, 46), (48, 20), (28, 44), (52, 22), (28, 26), (36, 40), (54, 46), (50, 26), (16, 32), (24, 10), (48, 18), (54, 60), (42, 44), (42, 26), (50, 22), (24, 18), (34, 40), (30, 60), (56, 8), (58, 18), (34, 0), (50, 32), (42, 32), (58, 10), (14, 4), (36, 0), (42, 2), (52, 32), (12, 0), (14, 8), (50, 2), (38, 4), (28, 4), (54, 18), (30, 10), (30, 18), (52, 4), (28, 8), (38, 32), (14, 2), (48, 0), (30, 20), (54, 6), (42, 8), (24, 0), (38, 2), (56, 32), (58, 40), (30, 6), (54, 20)]
def r1sG : List Nat := [0x34, 0x18, 0x2a, 0x1c, 0x36, 0x1e, 0x10, 0xe, 0x24, 0x38, 0x26, 0xc, 0x3a, 0x10, 0x32, 0x1c, 0x18, 0x38, 0x2a, 0x34, 0x22, 0x1e, 0x1e, 0x22, 0x36, 0x24, 0xe, 0xc, 0x24, 0xc, 0x26, 0x3a, 0xe, 0x10, 0x30, 0x2a, 0x24, 0x38, 0x10, 0x22, 0xc, 0x10, 0xc, 0x26, 0x24, 0xe, 0x34, 0x30, 0x1c, 0x18, 0x32, 0x2a, 0xc, 0x18, 0x38, 0x38, 0x24, 0x10, 0x22, 0xc, 0x22, 0x24, 0x10, 0x30, 0x3a, 0x22, 0xc, 0xe, 0x26, 0x3a, 0xe, 0x26, 0xe, 0x34, 0x10, 0x1c, 0xc, 0x18, 0x1e, 0x30, 0x1c, 0x34, 0x1c, 0x24, 0x36, 0x32, 0x10, 0x18, 0x30, 0x36, 0x2a, 0x2a, 0x32, 0x18, 0x22, 0x1e, 0x38, 0x3a, 0x22, 0x32, 0x2a, 0x3a, 0xe, 0x24, 0x2a, 0x34, 0xc, 0xe, 0x32, 0x26, 0x1c, 0x36, 0x1e, 0x1e, 0x34, 0x1c, 0x26, 0xe, 0x30, 0x1e, 0x36, 0x2a, 0x18, 0x26, 0x38, 0x3a, 0x1e, 0x36]
def r2sG : List Nat := [0x3c, 0x1a, 0x2e, 0x3c, 0x3e, 0x3e, 0x14, 0x2e, 0x2c, 0x3c, 0x2e, 0x2c, 0x3e, 0x12, 0x12, 0x14, 0x8, 0x28, 0xa, 0x14, 0x20, 0x16, 0x1a, 0x2, 0x16, 0x20, 0xa, 0x4, 0x4, 0x8, 0x6, 0x1a, 0x6, 0x0, 0x20, 0x28, 0x3c, 0x3e, 0x16, 0x2e, 0x3c, 0x1a, 0x2e, 0x3e, 0x2e, 0x3e, 0x3e, 0x3c, 0x3e, 0x3c, 0x3e, 0x3e, 0x14, 0x28, 0x1a, 0x2c, 0x6, 0x4, 0x12, 0x6, 0xa, 0x14, 0x8, 0x28, 0x2e, 0x6, 0xa, 0x16, 0x2c, 0x3c, 0x1a, 0x16, 0x2c, 0x2c, 0x2, 0x16, 0x28, 0x14, 0x2e, 0x14, 0x2c, 0x16, 0x1a, 0x28, 0x2e, 0x1a, 0x20, 0xa, 0x12, 0x3c, 0x2c, 0x1a, 0x16, 0x12, 0x28, 0x3c, 0x8, 0x12, 0x0, 0x20, 0x20, 0xa, 0x4, 0x0, 0x2, 0x20, 0x0, 0x8, 0x2, 0x4, 0x4, 0x12, 0xa, 0x12, 0x4, 0x8, 0x20, 0x2, 0x0, 0x14, 0x6, 0x8, 0x0, 0x2, 0x20, 0x28, 0x6, 0x14]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xc0c0c000000, 0xe0e0e000000, 0x101010000000]
def goalM : Nat := goal_238 &&& dom_238
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 58
  | 5 => 238
  | 6 => 315
  | 7 => 122
  | 8 => 16
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8af7be9a
  | 3, 0 => 0xca2c1d86adfccc3388ea55274cd4f492
  | 4, 0 => 0xfd7f7e4cf8bc02a1eec9082cedeb80e6dbc20eaada42d2f3d1cbb39dcebb0562cae3d786c5cbbc8ac50b1b8cc147d723bfaa4b62b9d18f68b54c2502b3ec8b4ab30eb7bdb0926e6faa1298dea558e24b9d7705399bbd067e98bd4ea695bac8b394a00cf2863839888381d26481421b968023162f7f37a4e27dd7e49d7b695f9c770adcc3756394cd6fda022b6972c1c9674d79f16621a7e060eae7b05fcbe2495b122bb65a30d4dc51a8fac34d73ac98428b63fe36fad6d83694c2873518ba222b5b36631e749d491a75753c17d0e7630a2a8d60090eabb103da38b50335efb7023934df0207659e
  | 5, 0 => 0x4096b2a53fcf26113f806b713e5db3c53e004cd03dcfab5f3ce147693b9db8f33a13125c39d3dafa382790d636e402603386be2e32c6c0ac31a7bb452fb8e85b2f25a7ec2e1f94012d4a635a2d2f9af92cee04b22c26781e2b91047828b39dd726dd8f9326560d04262b2d072574b8e92512fbf123e0519c21a8861e212276fc1eee70f11d4eff401d4260e11cc77cb11c7febf01b1c80e01ae07a3f199d44731915b4f717af61b5132b7c4e122cafbd118df08d10f08e7f102fe5f50e63b84f0dbf96c40cf32f740cc5e19f0ca78e7f0c61eb6c0af5ef350a3a3bf80956be6d0924866f04f659d104f25ce8049d07da0457dbc503d4a7bd00fe8eea00ccdd7a
  | 5, 1 => 0x83eff54982928ec28260b45a8206c7d981641c36810114367e769ca37c8f516b7c0817a27a44155276ec1f4a757bf6097529b57c732f8647714cfa4c71183d977078ba316cc901d66bb2932669cec4ae69b48c8e68bc9e796621a7e0661baa2d6606fbb765cb683564f97f5d6482362f63ad252c6273722d603e1a9d5e559fd05e4b8e4a5e3a545a5d70bbd25bb0e3bc5af250dc5ae81bbc5948aa0b581dc7bb569adb6e551f2db45497ab25542616d05278f9ed5236b03e51a8fac351356b775089f55c500989124f99a04d4dc0bc404d99c2a24bd03ec949dcf2b349d4c79949761ad7495e1f01480cfa60473f6dc9466f6e9f45651d22455069384355f146
  | 5, 2 => 0xc8fcaf06c8975325c74739f8c5e6940dc5a9d392c3e49b96c30dbdf0c1ed3a8fbd8af4efbd5dc701bce65678bb5666f4ba70476eb9344aaab8f1c3beb6614430b646cb17b516f375b4576485b3419ddcb2ce8cdbb2710f75b1704e5ab1312675afba76e9ad4ee11cacfe9f24ac303874a5f79a51a5ea1019a44c7c0ba2ad0a5aa259608aa21554f8a1c513009e960aa09e6a69d19da9eb589a4ff656995c06ac98f034c598d633ff98c1858997b4092f95dcc953947570ac92c27f50911029a29053341e8e602bc08d9ca7db8d63b9908d428abb8d2646058aed5cad8a9f5bf28a52878a88de7c0388d8b71d885100b487d9b786873823b485d69d7e85391ce3
  | 5, 3 => 0xfe386e72fe1e3652fd6859c8fd47e08cfc28b80afab8668ffa894659fa868c27f4a9414ff4a7c461f39b8332ef780e35eda0aba9ebac4d90eb79b547ea9ebb4fe90154e9e8800a17e79e6ddee711ee57e683b21de5fc27aee5c343dce57469bfe27500bbe2027ea1e1f49c7bdf22d615de477fadddc7c8c5dd755c23dd1f572adce35088dc003f03db050cf2da10d871d863f26ad81bdeb3d67b779dd5f5d7fcd452f4b5d325c0c1d26a0d84d150430acaadcff6ca9ed1ba
  | 6, 0 => 0x3782ba6636854018367f9a263458a5e63414045933126f6132d8e256327492a832521918302b24d8300ad86e2e1b71dc2d8cbcb82bda779a2bc532f628da7835287a5d62285f1cc827579000273b068423a9a77a23118a2d22599ba02070ef8a206b5666202ed4a71f27c7f01e1eae861d3e9a801cf1e2801ca1ec901c8276e51b9eae631b86b29019f12d7819b46cfd18eeb08117f487851718575b1531ca421407adf81357799b1295a8a61249a9471223f1f1111f5a2c0ffd05e50f9dda5a0eeed6aa0cb950230c3ba5e80bb6278a0bb08cd80ad568e908cbeb16053bbfe00525430704d29a130454b4a0019e1c1401597a87012c87bf0109388f005f0005
  | 6, 1 => 0x64fb27ea643a7f6063ebe86963a873c562d433aa62c56240623d6a9d61ca302f6109fc5e60e1a63960d5fbae60b227ea5ea986ca5e4590975b34e7345b1817f25b082b9a5890df09588b0df7574c07b35669f0b8552d567b54eb79d8530cb3b452ecddba5172f3335049f7604ff924524f2b85b74f1cb44d4e1890b44e0c5d354dd665be4c6ef6cf4c68f91c4b245a104aaf115748b3daba470128d14681904945ebc7d444de7bc3438655fe4348c0ba41356aab40d54fd8401385473fb6e6fb3f6de0e93eb588393d8ff2bb3d0bee543b2fb92e3b1c87c23a63af423a48fbaa3a06c11939a4ef9f397f032a38c648dc37dfccd937dd65dd37c0969b378d23e5
  | 6, 2 => 0xa1a45c0d9fdad8349f7d67cd9bc097de99f09f8b998eeccb992312f498b8a9309854ac74985313ca975466609607c5d89604a799939c300b938b04dc936cb1bc91da44ca9164109c914e1d368fe3f1fb8e74b2178d0214fd8bb780258906aff28862a3e7885f0dc6871d08cc869b1a2584aa65d78462fab6843927908304813281739c318133fa558119888581094d178000ff177fc403c97e2a07f37dacd3627be28f4e7b935c217b6e648c7a60a66f797f5254780ed2327794965c773811aa7664350b75b74b2d74fff23b7444c898738fd9aa72a7de9470f572b270d2161c6fc88e4c6e63911b6da7ddde6d03857c6c398cfc6943492b68d6046e67c5b699
  | 6, 3 => 0xd49c9f61d485df7dd390c652d099ead6d023423ece5bb87cce049106cc651f55cc2a405fcafdbb46caf6b8b5ca0ef032c9868f74c7b4206fc77c1925c76fcc2ac6d617aec68fb06cc522d702c483539cc2b61597c0dd318ac0caa856be119fa1bc7a944bbbc139c4bab30a89ba2c414bb96cbbfab8fb27a5b88ccf9ab8054d0bb793b8b6b67e0b98b5b9fdb1b25627b5b0e491c5b03944fbb0033daaafe66e68aeab17e5accbc0e7ac5e3149ac286126ab38472eaaa574d9aa9ffd6da9f29b7ca8a24490a830b03ba7ba7c0da6c60f6aa64149a9a5b3942ea4cb1d88a4948ec7a45c9f18a414227da3eb0ac3a3a439b8a38c9feea358806ea31910a2a1cb55ab
  | 6, 4 => 0xffba08d6fec0f1f2fdb14287fdab44d4fc88d283fbeed8b9f99973fef94a3a3ef8986b39f826d6e4f6302136f5e53a77f5233d23f277b663f0b02ca1f093e7ebf079afcbef5de977ece6cb1dece0cd6aec2745ccebbea29aeb47596ceb415bb9ea0e2db8ea089494e8e42491e8d19549e7765d78e65915d7e51ac30de41fbe1ce37b515ce2f3cecde1ad3ef9e14d2426e00dcd48dfdb1ed4dfbe1df8df262fe6decf0870dd077eaedcd101d8dbe450f1db5cce62db187a1dda0309a7d943b64ed93e1d2ad9077e06d8fe1221d7fa8eb4d7ba42a9d7b26a7ed79eab79d65ec38ad6116144d5f2b8e7d5d39a74
  | 7, 0 => 0x88633f51881e9dc4867f2c138435be437f5d8e767b62296b77754fde725c78906fa947ce6812476366a0421165eb532363cca1eb5e1f4b135cd684815cb7dc2456f90c6b5520dbb954c0ecfc52cb8b5d5242a53051bbdbf250936bee4df35b904d54d3a94bbb3c2144bac60c41782dc640f164884031df373f51f2d73eca70483e55aa1136fe68383390e4243330c95131c95a622f6767cd2f2313882d8b32a72b21c2552a695cf529fd525229de33df289078e8226651e71fe836311e20ac6f1e19899d1218b9cb0fcbd32f0ec7ac510de22c090d603d620c8f8ce20c0fe6760b9e52210b281df3083b58230838bf6e06c6225404ef2b30040dd71502587f5e
  | 7, 1 => 0xfdfd34e7fbc51578f9b78f6ff7973959f77f7000f3880138f19c03f3ea82505de7d99207e7a6c976e7774b27e56eaa07df503134dc69a731daa5b390d9d1d6f1d86d9421d70f1a9dcf78fdf7ce14dabfccb0eb11cb9f2fc7ca0de3f7c79a7315c6330426c10e1ee7c0442667bea2891abe85b9d8bd4a6355bce09dd9b9d7929eb6decd15b6cffbabb4e09519b28a5633af84222caf3f809fae1cb33dab56a11eaaf9db27aa6ecab7a9ef322fa6f3f7e4a403bdbda2232a1fa079903a9eb9aac29a8c29b499f2e1fe98e9152e9646843c95b3f9e793787a54919a8c268bea66448be7ff488b97bd50
  | 8, 0 => 0xfdf9cb9af9219bcdcb7fe949b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfac92d509b385d3f3cd616ad6cd5f32b75e20b8053b1a3d9d9112ad228502274ca8
  | 9, 0 => 0xc99170a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe032
  | 3, 0 => 0xa94119b83820e63258744f033
  | 4, 0 => 0x908c8884a2a4783490c989e4a91dc23490b11884a2f1183490c9623490c51934a731c2c4a88c88a4a3211834a0c91914a6b118a4a0e191e4a9311914014dc1c3
  | 4, 1 => 0xa9216234908c991498e11934a7316114a67888a490e0f13490e11874708c5034a2e0f08492e118349a8d0834708c5084908c883498e1183490e0f03492e11884
  | 4, 2 => 0x7078508488e118a4648c88a470c8f0a4988c8884a721c1d4a8e118a49078888498c9191490c8f114a931c234a91d1914a921c1e4708c98a4a9219234a28c4034
  | 4, 3 => 0xa920f114708c4884709518840145183390dd1884a7451834a92a4234a6b15a344644508490e11854
  | 5, 0 => 0x90f1b2910b21c29460d69c3708c52b0528c5085a721fa322b21e38364d69ce70b8da80a7311914b94e8b846b21c3252356a3c70a45280a720f114786cb0a10b41c32523d66bc528842d390e0d8d5
  | 5, 1 => 0x14d1911494d72922296429443c42bc524450850121c2326921e3864a164385ca49ace70b94885014dc1e14921e385215623c70a452b84684508578c949114a028b846212438523442ce70c97295
  | 5, 2 => 0x9115c3246b21c34648d6438528c9ad190e11885a721c323cb4e8bc520d69bf70a452c87a84d885a721c2e50b21e3850216a5390e11acd78e11885af4e8b846b4d4a3282969c8588c8ac870c51885
  | 5, 3 => 0x121c323c8028bc520d2443708c42d378c0d8a5a72119110b35c291e2169cc708c42d398e11915a73501b1ea02a48708d29c8707842d390e0f115b14e6a340b4e432464569cc70c91ad3528c88a5
  | 5, 4 => 0x131c2310921729222154a13c2842bc60a45085b1351a110a024383c212e53908c8ad376e148a59aa500f10af1c323629404888e11a5370c918a501219232294d9a91e29404c70c91a4878e11835
  | 5, 5 => 0x90fdc2910b21c2310196ec8708c42c870a47835a0f192922a01c3246291c325ca452d178e1188590a519410b4dc2e36295e38362842cd426c7885a6e118a10b35d294221404846444253708c88a5
  | 5, 6 => 0xa2e148f10b3243846215c32528c52d378a490a5a8f149114b4e433363d403846284253788c88a5a66cb0f14b5e9c8464569bc525052b85ca4508590f1c2326b214a322215e20362842dca6e118a5
  | 5, 7 => 0x90e119110aa51a014216438462842c1426c5085a72149522b5243c708d69a9223c52c876e1488590e14931eb5e9b846295c29462842cf60a51885a70109b14b4d1a0362969c852887ac878c0d885
  | 5, 8 => 0xa6fd49114b4e4384605643c648c8ad390e1a2354684d8a10b4e43c36496a53908c8a80a72162349ae11a110b523bc70a55e29442842d390f0d94590e171b10b2d1a136216e4870c91aa136607885
  | 5, 9 => 0xa6fdf2922af1c3246296bc870c91a80a9211914a745e3850b6e9cc708d69c852910ad490e148f5b74e4383cb21e232221641b2c3c42c878a4a085a6e149514b21c23100d683c70c8dadc90e11885
  | 5, 10 => 0xa6e0d8f14b41c32528d69ba70a452dba6e118a590f149106b4e4386a8d6948708c42c852447885b14dc2314af1c2314216bc8708c42c87888d88590c94911eb211a03621405070c91a5070c97295
  | 5, 11 => 0xa7214911ab21c292a215e3852281acd78c1488570a478a10a029d17079243f524442d3406c78a5a7359a91eb21c32525569c870b11ac978e1483570c948f14b4e438365569c6708c52c878a4f885
  | 5, 12 => 0xa6e148d14b4e6bc525169bc528852a1363c5085a6f1b2914ae94a1142166bc406c42d178a44035b94e6b846b2d09b1e2169bc666c52c878a49915a73972922aa500f142169ba426c52d39ae11885
  | 5, 13 => 0xa0f1c3246b21e38360d6438363c42d390e1183578e149314b21d3852216a4878c94adb90e11885a921e2322b054a114216c48708c42c864c57295a735e2924b4e43c5045404d708c424870c8d8f5
  | 5, 14 => 0x29c852487ad490a488f590e909b10b4e8b846214048708c1a4d528d008590e172906b36438462154a1182842c8406c7885a6f1c2814b21e294e856a4778a48ac88ce11885
  | 6, 0 => 0xa6f13213629a9c880a509b6b94e423426da9c878e54916a745e38523da9c678e148a601220a13621405390a488f5b74de385229abd3528d08a6a721e386aa5ac5378e148a6014de3846296c539aa508f6015e9c8708d69c84684d886
  | 6, 1 => 0xb9214a34221a9c852847826014e6bc60a5405370a478a5a7214a34205ac537884d8a6014e43f524569c878e1923601211a1362169c878cd48f6ad21e213621a9c87884d9a6a6f1c294629a9c886f19a96b1214a6423d804878a51085
  | 6, 2 => 0xa6f11a13629ae539af1c296b0f14a11421a43c70c97296b14dd294229a9c878e171b690f109b1001a9bc426cc0f6a721e384621a9bc72e148a6a721e384645ac5390f18296a705e213629ac5390a50906014e438525569cd78e14886
  | 6, 3 => 0xa721c29223da9bc7284d8a601629c8708d6c4878e148860121e3846215e2942284026a735e213621a43c70b9488600029cd708d004d78e14885014d09b1e29405374a508a5a721c32523da9c870b94a66a6a508f1421804878e19235
  | 6, 4 => 0xa508f14216e539af109b69119e385221805390e0d8f5a72109b323d805390e9c295a721e38520dac53528d08a6016e9c8708d643c70c94a36014e0a9422969c870a47886b721e3852219e2946845086014de3352296bc8528d0886
  | 6, 5 => 0xa721c29363d804870a47885a721e29223dad5390c14a36b121e2136218053528460a5b14e43a426d804d7884d885af4de294229a43c70a51886a721e39706dab5378a508a60121c32523d69a9426c78a690f1c29100980539119c235
  | 6, 6 => 0xb94e8bc70a5a9c882a50886a709e294229a6bc5284d88690f109b1009a9cd528d0886a72182f528da9bc52845006af4e43c70a5805390e909b5a6f109b2e29a4417884d886a745e385221a9c8426c7886b935e294221804878e14835
  | 6, 7 => 0x29d1708d005390e148d5a6f109b3021805390f14a250145e3852214048426c7885a721d29426d805390f1b295b94e6a94685a9bc70a478a60121d294221405360a518a5a70de385229a9c87ef1491690f11a13621805390f199b5
  | 6, 8 => 0xa721e213601a9c878a509a6a70de213629ab539084d8f690a509b1e21a9c860a51946a7220b9426d805378a488a5b94de213661804878e14935014e7385ca56c48528d088601220a942216bd390f109b601354a3422169c852846086
  | 6, 9 => 0x78a508a1011add390f1c236b34e4385ca5a44578e19296a6a53211e29a9c860a51886a6f14a84229ac5390f1c236a72213c426dac3c529908a601214a11821405390f1c285014e6bc708d6a5390f1c29600f109b302169bc426c78a6
  | 6, 10 => 0x14e6b8523d644378e14886b14e4294239a9c878a4888690f1c291011a9c870a530f6015243c70a56c53528478a690f1c32523d9e29426cc086a6f14a114099e29423c5086a721e325245a1bc52845086a721e38363da43c426cb886
  | 6, 11 => 0x1629cd46854000a721c1e4b135e294221ae5390f14916012223c70a56dd390e148f6a6f1c325229a9c8528d0806a735e3970a5804878c94915a70d4a34229ac5390e148f6a721e305ea5a43c70a47886014e443708d404860a51885
  | 6, 12 => 0x14de38362940539a84d8f5910de213621a9bc426cc8a6014e6ba52854000a721191490f109b10118000a731c234a6f1c291421805390b94915a7354a11e2180535284f0a50121e29222169c84c84d8f6a6f1c292229805378c148a5
  | 6, 13 => 0x1354a11e21405390a51915a721e335aa5805390fdc29590f14a84221ae5378e148a69af14a3422180539af19a95a735e39426d803c70c948a5b14e421363d8053a2f1c2359af14a11009805390a51945b121d294c85a43c426c7886
  | 6, 14 => 0xab4e43c426dae537884d8a6014e43c606d4053a2e148f5a7214a13c21a9c878c1488690f15294221abd39af14a16a721e38646dac4852847886a6f109b14218000a6e118a4a6f1c293629a9cd5284d8f6014dc2e5229403c70a45085
  | 6, 15 => 0xb34e43c70a5804878c14885b94e43c706d805390edc2950121e38646d403c426c5085014e438648d69c870c97296014e433523d69d178e5c296014dc2946296443528d0886014e7b0528d69c878e0d88690a508f1009a9cc528d0886
  | 6, 16 => 0x14e4385c6d404878e0d88501314a34221643c52990806014d09b303d405390e11885a735e38523da9c878a508b6014e43846456e4878e19296ad4e429423da9c870b9488601214a13c2140538284d8a5b8f14a11421a43c70a48886
  | 6, 17 => 0xb14e6bc4685a9c85284780690f1c29100d805ca721c235a721e294c45ae5390e17296b921e385221800090e19234014d1a13629404870c97295ad4de213629a9bc7284d98678a509b1421a9c870c94a36a6a51a11421aa5390f14916
  | 6, 18 => 0xb94e438528da9c88284d8860121c32528d402946845085014e43c5249405490f14915a735e21363d800090e11884014e43c4645643c70a4d886014e43c5251404870b94885a721e2e5245a9a9426cc0f6a721c294621ae53528d08a6
  | 6, 19 => 0x29bc70b948a69af14a11e21804870a51885a721e294645a6c378a50886014e440426d66bc52844046b921e213621a9bc70a530a6a7354a6423d805078e19295
  | 7, 0 => 0x14e443528d0b00a735e3952858058a7214a11ed4e43c5284d8f7014e43c5284130090f14a11e21a9c886f14a136e0005378e148a500029cd52847a80910de294221ac5390f14a342e0243c52844046014e4294c847b00a721e29508580539af14a342c02c4878a53216
  | 7, 1 => 0xa721e29426ccb80b94e43c70a5800090f1c3252a029bc5284d8a60001e2942284280014e43c706d4000a7314a342a029c87884d996014e43c70a44300014e4294279405ca6f14a114c029c878e1491600029c878c14a80014de213629405390f1c3252c029bc52845086
  | 7, 2 => 0xb14e43c52847b800121e2136216c53910de2942e029cd78a508f6a721e29426c4380014e438528d40539b0de2942d4e43c529908f701729c87884db53910de294c85c000a6a51a114a029c87884d886000005390e11a00a721e38526d8000a721c2e52a0004878e14885
  | 7, 3 => 0x1629c878e14b00014e43c708d405390f1c2e52c000539af1c295014e43c70a53300b14de294229800090a51a110a029bc529908a601729c8528d0b00014e423426d4056a721e2136c0243c5284d886014e4294684435ca721e29426dc000a7220a136a02e4878a50886
  | 7, 4 => 0x26bc52844280a721e3970a580539105e2136c02e539af14a1600029c870a47a80b14e43c426d8000a735e2136a029bc72a508a6014e43c70a51b00a735e294221805390f132136c00053528478a5014e44678e14b00b74e43c70a5805378a51a114c02bd390a51a16
  | 7, 5 => 0x29c882a50a8090f14a342218000a721e3352a029c878e509b600029cd528d0a8090f14a110098000a745e3852a000539084d8f500029c874a50a80a7214a11e21ac5390f14a136e029c8788d09b6016243c52844300a735e29426da9c878a51a110e02c5390e94a16
  | 7, 6 => 0x29c860a51a80a7221bc70a580539109e2942c029bc5284d986014de29423c5300a721e294201805386f14a114c029c87884d97600029c8528462d390f1ca9426dc057a721e2942c000537884d985015a9c878a50b00a7214a1363d800090a508f10a02c5390a51a16
  | 7, 7 => 0x5390f109b1ec029c886f109b6a721e29423c4380014e43c524569c886f14a110e02c539af14a16b14e43c74a50b80a735e294c85a9c878a509b2ee029c878e148f6
  | 8, 0 => 0x14e6bc528569c878a53216014e429468569c878a509b60121e2942216e5390f14a16014e43c426d69c878a50886014e43c70a5405378a508a5a721e29423da9c886f14a16a721e395285805390a508f5a721e294685ac5390f14a16
  | 9, 0 => 0x5390f14a15
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa00aa00aa015401540140014002a002a002a002a0050005000500050000a000a0a0a0a0a000155540001555400002aa800002aa800000005555555500000000aaaaa8a8000000015554000000000002aaa2aaa000000005500550000000000a8a8a8a80000000141414140000000002aa82aa8000000005050505
  | 1 => 0x222222220202020215541554155415542aa82aa822a022a05550454055504540a0a0a0a0a0a0a0a141414141400140028282828000000005050000050500000a000a000a000a0010101010101010100aa80aa80aa80aa811101110111011102020202aaaaaaaa04040404444444440808080808080808055005505550555
  | 2 => 0xa888a888000000015001500150015002a002a00220022005101510151015101a2020000a202000141414141554155428282828282828285050505050005000a0a0a0a00a0a0a0b41414140000000028002aaaa8002aaad000500055055505a000a000a000a00111111111515151522222222222222221111111111111111
  | 3 => 0xaa02aa02aa02aa035404000154040002a802a802a82aa82d500550055005500aa00aa00a800a8015401540140014002a802a80000000005454545454545454a8a8a8a8a8a800015151515151115112a2a2a2a2a002a005454545450005000a8a8a8a8888888895151515000000002a2a00002a2a00005444544454445444
  | 4 => 0xaaaaa888aaaaa8895555500155555002aaaa8282aaaa8285555500055555000aaaa8888aaaa88895554040555540406aaa80002aaaaa2a5555000055550000aaaa0000020200015551555155515552aaa2aaa2a802a805554555400000000aaa0aaa0aaa0aaa15541554141414142a82aa82aa82aa82d505550555005500
  | 5 => 0x2aaaaaaaaaaa80005555555555005500aaaaaaaaa8a8a8a95555555551115112aaaaaaaaa002a005555555550505050aaaaaaaaa000a0015555555414141416aaaaaaa828002805555555501010101aaaaaaaa000000015555540155555402aaaaa2a2aaaaa2a5555545455550000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8954b28c537a8692f704dad6539865518954b28c533a8292b504d894539845118914b28c523a029235045890539845118914a280021a029021005810530805110440100c71e0a402d62682c6009160420a302dd44c0811de3d183d997e940d840a1021944c080092350818985294050444ab4c40a0c57d4c4a3327432c61a8ea44ab4c40a0c57d4c4a3327432c61a8ea448b4000a0c56c00422302420061a06a44ab4c40a085794c083325012c6188aa44ab4c40a085794c083325012c6188aa40ab4c408005594c081125012c6088a840ab4c408005594c081125012c6088a80400000020c0240042220242000120420400000020c024004222024200012042
  | 1 => 0x1444028121caa600e3e2d276120b2343bf54b3bf7ffaa6b3f7eedafed39f7757bb54b3bf5f3a82b3b5ccd8bcd39e5715bf54b3bf7ffaa6b3f7eedafed39f77573640113f7de0a423d6ee82ee809772463640113f7da0a02394ee80ac809752063240113f5d20802394cc80ac809652043440102b31e0a421c2e6826680037242360001332c80202100ea0028800712062200113e5c200023140c0088809450049d54b28d73faa692f7e6daf6539b67531444028121caa600e3e2d276120b234354eb4c41a1c5fd4ccaf3a7672c63aaea1448440121c5bc04caf387662803aa4a1440000121c0a400c2e28266000322428d54b28c73faa692f726dad653996553
  | 2 => 0xab10b13e5e3000b3140c0888c194541462ab4d728c05596d08192509ac6498ac62a309728c00416900082009846410a454eb4c41a1c5fd4ccaf3a7672c63aaea54cb4001a1c5ec00c2e382660063a26acdbfeec0a29f7bdc29337d117f698dbbc9bfeec0821f5bdc29117d117f688db9c9bfeec0821f5bdc29117d117f688db98d14a28022da269063225a52530925538914a280021a029021005810530805114abb6dd4cc0d59de3d193d997ef48dac44ab4c40a0c57d4c4a3327432c61a8ea40ab4c408005594c081125012c6088a8ebbbfd7ede3559ff1c1d2d89edf4dcbcebb3b97ede3041fb140c2889c5f454b4144c468121cfbe04ebf3d7763a0bab4b
  | 3 => 0x76eb4d73adc5fd6dcafba76fac67baee74cb4023a1c5ec21c2e382668063b26a76ab4d73acc57d6d4afb276bac67baee76ab4d73ac85796d08fb2529ac679aae72ab4d738c05596d08d92529ac669aac72ab4d738c05596d08d92529ac669aac320001330c00002100c8002880061204ebbffffede3f5bff3d1d7d99fffcddbdeb9ff3bede3f4ab3350d5898d3fcd53debbffffede3f5bff3d1d7d99fffcddbdebbffffede3f5bff3d1d7d99fffcddbdebbffffede3f5bff3d1d7d99fffcddbdebb7bbfede3a43fb350c7899d7fc55b5ab14b3be5e3a02b3350c5898d39c5515e18fd22a92374a21000540008168d039ebbbfd7ede3559ff1c1d2d89edf4dcbc
  | 4 => 0xffffff7ffff7ffffdeffefefedfffefff7efdf7bbff7ff6dcaffe76fad6ffafffdfffeebb3fffffdebf7ff77ff6bfffbf5efde6bb3f7ff6dcaf7e767ad6bfafbfffffb7ffff7effbd6efeaefc5fff6fff5cfd22bb3f7ee21c2e7c266816bf27bf5efde6bb3f7ff6dcaf7e767ad6bfafbf5cfd22bb3f7ee21c2e7c266816bf27bb544922b33f2a621c2e6c266810b7253ffbffffffebf7bff3dff7db9ffffdfbfffbffffffebf7bff3dff7db9ffffdfbfbb14b3bf5e3a02b335cc58b8d39e5715ffbfeff3ae9f7bfd29fb7d39ff6f9fbffbbfeff38e1f5bfd29d97d39ff6e9fbd76eb5d7ffde5fd6fdeffa7efacf7faee76eb5d7ffda5f96f9cffa5adacf7daae
  | 5 => 0xffdff3bfffffeeb3f7efdafed3fff77fffffffffffbffbffbdfffdbdffffdfbffbffffffdf3fdbffbdddfdbdfffedfbdfbffffffdf3fdbffbdddfdbdfffedfbdfbffffffdf3fdbffbdddfdbdfffedfbdfbffffffdf3fdbffbdddfdbdfffedfbdfbffffffdf3fdbffbdddfdbdfffedfbdbf54b3bf7ffaa6b3f7eedafed39f7757bf54b3bf7fbaa2b3b5eed8bcd39f5717bf54b3bf7ffaa6b3f7eedafed39f7757bb54b3bf5f3a82b3b5ccd8bcd39e5715f7efdf7bbff7ff6dcaffe76fad6ffaffffffffffffffffffffffffffffffffffffdff3bfffffeeb3f7efdafed3fff77f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xddf6f7de3142ac8a2f1000475bb8e040d19462581042a88a2b1000455b388040c9a6f1423102ac8a2f10004159a8e040c18460401002a88a2b100041592880401e7b9fbf29e4044454400206a6d560027f7d7ffd44d95717dba0148f7e970d847f7d7ffd40c81406db20000f7e970000cfeffde739a6acce7f500243fdede042c9a7f16239a6acce3f500241ddece042808280023926a8c8245002408168e042cbaff96339a6acce7f500241fdede0420209082108a4004450400200a4450002c9a7f16239a6acce3f500241ddece042c18460401002a88a2b10004159288040cfeffde739a6acce7f500243fdede0420e6b9da729a4044454400202a4c56002
  | 1 => 0x36580e9dc6491330c0a2811e22130b09ffffffff79eebcceff70024fffffe042f9b7f37a79eebccebf70024ddffee042c9a7f16239a6acce3f500241ddece0423e7b9fbf69ec1444d460020ea6d7600232190a3948ec1044d060020ca657000230100218404810008020000c02120000000280022924004004400200804060022209082148ac1044d0600208a44700020823912229a404441440020084c46002fffeffdf714abc8aef30004f7bbbe040b6dc6edd4048b000e230000e3a1b8040ffffffff79eebcceff70024fffffe042b6dc6edd4048b000e230000e3a1b804036580e9d40481000c020000e22130000dfffffff39e6acce7f500247fffde042
  | 2 => 0x86114331008ffdb000001fbd000100208eb5437510cfffb084441fbf000100208eb5437510cfffb084441fbf36580e9dc6595331c0affdbe22131fbd0000000082000020000fe93000001239c38d68619eb7ebff7bdffff1fd6d9fffc18460409613ebbb2b9ffdf159289ffd0000000086114331008ffdb000001fbd0e6b9da7afb5477554cfffb2a4c57fbf0000000086114331008ffdb000001fbd7f7d7ffdc6d95737dbaffdbf7e971fbd0e6b9da7afb5477554cfffb2a4c57fbf0000000086114331008ffdb000001fbdc9a7f16239b6eccf3f5d7ee1ddecf4f64923912239b64ccf1d4d7ee1c5e474b6b6dc6eddc649b330e2b2811e3a1b8b49
  | 3 => 0x36590ebdcefd5375d0efffbea6571fbf000000008a240060004feb308040123b2e6b9da7efbd5775d4efffbaa4c77fbf22090821cebd5375d0efffb8a4471fbf20010020cebd537590efffb884461fbf20000000c619533180affdb800021fbd20000000c619533180affdb800021fbdc9a7f162bfb7efff3fdffff1ddecffff80828002bf37ebf924dffff08168ffff49239122bfb74fff1dcffff1c5e47fbf000100208eb5437510cfffb084441fbf0000000086114331008ffdb000001fbd49239122bfb74fff1dcffff1c5e47fbf0000000086114331008ffdb000001fbd80828002bb26a8e8245feb708168f27b49239122bfb74fff1dcffff1c5e47fbf
  | 4 => 0xc9a39122bfb7efff3ddffff1c5ecffff80838022bfb7ebfd34dffff0856cffffc186e042bf37ebfb2fdffff1d968ffff80828002bf37ebf924dffff08168ffffc9a39122bbb6ecef3d5ffff1c5ecf6ffb6da8e9ffb6eb8e8e47feb7ea37bf27bc9a7f162bba6acee3f5feb71ddecf27b80828002bb26a8e8245feb708168f27b0000000082000020000fe93000001239ebaff963ffbffffffffffff9fdefffff22090821cebd5375d0efffb8a4471fbf20000000c619533180affdb800021fbde38d6861debffbfffbfffff9fd6f9fffe1846040d61bfbbbabbffdf9592a9ffd3e7b9fbfeffd5775d4efffbea6d77fbf32190a39cefd5375d0efffbca6571fbf
  | 5 => 0xb092821aff7ffbf9a4fffffc837affff32190a39cefd5375d0efffbca6571fbff9b7f37affffffffbffffffddffeffff7933933affff5fff9deffffdc7f67fbf30110238cefd537590efffbc86561fbff1946258d65bfbbbabbffdfd5b3a9ffd30100218c659533180affdbc02121fbd3e7b9fbfeffd5775d4efffbea6d77fbf32190a39cefd5375d0efffbca6571fbf36580e9dc6595331c0affdbe22131fbd30100218c659533180affdbc02121fbda28b8823ffbffbfdf4fffff8a56fffffc9a7f162bfb7efff3fdffff1ddecffff80828002bf37ebf924dffff08168ffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1084800000084140000004206000000210200000010800000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x308380000018418000000c20a0000006104000000308100000018404000000c200000000510900000028840000001441c000000a20c000000510500000028808000001440000000082040000004100
  | 2 => 0x68800000003040c0000018200000000a10900000050840000002841c000001420c000000a10500000050818000002840400000142000000009105000000488180000024400000000c2120000006108
  | 3 => 0x248808000012042400000902100000048107000002408080000048404000001c212000000e108000000708380000038418000001c20a000000e104000000708180000038408000001c202000000e100
  | 4 => 0x460840000023041c00000a22020000050101000002688480000134420000009a20e000004d101000002688000000130420000009820e000004c10000000248840000012441c000009220c0000049105
  | 5 => 0xa0310400005010800000109a400000084c2000000407100000020348000001018400000080a200000040490000002018800000100a4000000804200000004888080000240404000011a210000008d107
  | 6 => 0x12261000000903880000048184000002406200000120290000009010800000309040e00018482010000c061000000601481c000300a40200014482090000a2410380005120804000281c400000140a200
  | 7 => 0x1a049000000d0188000006808400000300420000014269008000a030800000500c410000280620700014031008000a018800000500a410000280520700014029028000a0148040005008400000244d200
  | 8 => 0x1c051038000e028804000701440000038062080001c031038000e018804000700c40000038052080001c029038000e014814000700a40200038042020001c021000000d0388000006818400000340a200
  | 9 => 0x2402902800120148040009008404000480420000022261040001113081c00088984000004448208000222410380010134800000801c40000040062000001c241040000e12081c0007090402000380a208
  | 10 => 0x2c2410080016014804000a8a0402000544820100028031008001213480400090904100004848207000242410080012038804000901a400000480c200000240510080012018804000900a4100004805207
  | 11 => 0x9a071000004d028800002680c40200134052010009a021000004c028800002480c4020012405205000900310400048014820000b12240200058902010002c2890080016140804000b09a4020005849201
  | 12 => 0xaa0110080054244804002a024402001500a201000a224100800510188040028804400001408d207000a007100000500348000028014410001400a207000a0029008005000880000268904100013448201
  | 13 => 0x1282890080094048804004a00c402002500520100122031040009101881c004880a40a002440420000120269040009013481c004800a4100024005207001200110000055244804002a9204020015412201
  | 14 => 0x22802900800d5120804006a80a4020035006201001a202904000d101080000688044000034005208001a002903800d0014814006800840000340022000012a2810080095134804004a80c4020025405201
  | 15 => 0xb0080618005804028c00280701260014038043000a00c0718005006030c00280301460014018093000a00c0218005006008c00008a89a40200454482010022a0310080115014804008a0924020045006201
  | 16 => 0xd00a2418086454048c04322409a60219120123010c8900718086006048c04300301c602180180a3010b1a00298385848014c202c2400a60e16030043000b0120218005805120c202c0289060e160100e300
  | 17 => 0x2a01a071801500d028c00a80681260054034023000d22802980868d5014c04344a0a26021a250053010d09a091808684d028c04342680a6021a1204d3010d0900918086848038c04342400a6021a05448301
  | 18 => 0x4a0040718025002030c01280100c60094008043002c8042418096402048c04b20101c602590080a3012c122029809600a048c04b00501c60258028053012a9a00118015402038c00aa01018600550080a300
  | 19 => 0x4ca2803180a6416014c053203024602990180e3014c80c02980a6405120c05308a80a60298154123014c0a226980a6051038c05302880c60298144053014a8180218025404038c012a020186009501002300
  | 20 => 0x8c00a24180c500e014c21b22400a602d9014483016c80a09180b6405028c05b003024602d80180a3016a8240298435405120c21aa01012600d5008043006a00a2418435005120c1da80281460ed401406307
  | 21 => 0xac80424180d6012014c06b0050a260358028053018c89002980c6416014c0632028906031812005301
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
def idxH (s h : Nat) := bsr (htAt s) h 10 0 (NN s)
def CN : Nat → Nat
  | 2 => 2
  | 3 => 19
  | 4 => 163
  | 5 => 948
  | 6 => 1838
  | 7 => 476
  | 8 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x7cd13e0468b2ba36
  | 3, 0 => 0xf381ede3edeb80e6dbd99171d1870feccb513077c8d5c7a9ac8d4051a5af5426a2c3400f8a801782731e8dbf66c995444c263ae92b96a3d62a3aa423280f74340f3232dc0e5c5e190623dd6e
  | 4, 0 => 0x62c7b192627a1546625a5aa36115d8075ddd9e5c5cdc508c5ae81bbc5807829956f4ea025005fd1c4cc4f2ef4bd03ec949e36fbb4896b6f0480bd45c47d5b0504309af5342877bcd4250357a41c804f8414b2e7640f164884096b2a54089af523fcf26113e1860663d30f35939d3dafa37971754346a00793252191830f49d5d300d27c02cb83d132c5d8b302bc989f52b96a3d62ad95c292abd4de728a6cb3c24d83513236ab517216925062087f3de20327b6c1f83c1c31eee70f11d34d5a21c7febf01c0fc2b11b3cb6241915b4f717edf5e31476f115127e69b310f08e7f10032a000e90a4a40de0a0800d5e8f3b08d1b72105b7025b04e092b304dc8d82
  | 4, 1 => 0xd1997217cfde6efecef60f6acee1fccecb513077c9bd5790c789e138c19e8032bdad5bc4bc505514bbc5c438bbc25890ba80f6a4ba2c414bb7a88284b188cbb2afab7421af736908af1ae9bfaea91f54ae3b6e47ad58e696accf2a06abb0249fabb00fb8a795d13da7802a9ca749ab73a6f66e0ca68a47f6a5b3942ea4948ec7a44c7c0ba439dce4a2da900c9fdad8349e960aa09b14a02595b3b42e959fc74c94cf57669327bf9891c796f98b1ecf888ab2fda189dc4941850d0df882b6b07a81aa65c07d7a49017cf4ef8079f3195f77545744763dd56975b2be2572c3dd126d93e6c76c16bdc26852d140684032196704e4c566913f2f64fb27ea64a07607
  | 4, 2 => 0xfeb5f850fe70e57cfe073ea7fc28b80afbfc7c66f9a7068ff48c1d85f47693cdee428631ed896c9aed82767ded3cc73dece6cb1dec4c0f35eb9d558ce9cf3d9ee988cf9ee8c7aecde7903cf1e3a1f052e38f7c08e38a16f8e1ad3ef9df1f2902ddb15afedce6eb1ddcd2fe3bdc61842bdbb2ca82d994194ad7bef08ad581faf8d4097f35d22608e1d1ad5ef9
  | 5, 0 => 0x108ea6931064c8e9100724040ffacdcd0f9dda5a0f511cce0f3fd9970efe010e0ec3274f0e489f180e4719530e2a246f0e02a1200d6474360d50c6ad0d404c1b0c99170a0c8fdf120c649bcf0c0fe6760c0d848d0c096e970b9e52210b810e890b3037b10b11d4d20ab113550a6bdd9b09920dee098ee885098c27af0976f87d090519f908d73dfd08cbeb1608cbb96e08790beb077a3e3a072ae0db070d7e8705b7025b05725584056b45d8056862880507c58704cd97e004ca45ab04bfe16d041790aa0390a19a037e027302eda0f302dfe33d02860aa001f12fe901aa573501597a870109388f0105b94e00a8bead008dcfb9004e4b1b003ad1df001f1372
  | 5, 1 => 0x25ed24602595cae72591ff5e23b45fc623af58c8237d1742232fa8c42300a8d5228f4604226651e722636cb621fbda4121f60ed521bb05e92126abe420f79c6720d06be320b1026e1fcfae141f89c6731f539aeb1f29c0721f0189ff1edfc7471e62935c1d34d5a21ca1ec901be2f6ee1bd892b01bca11851b947aa31b825e761a9f959a1a74324d1a6fc7d21a5590131a3b2cc51a3465991a2135d718c46172187cac061800c2a61749476f1718575b16e1fb5c16da951b168179c5163d84e315e8ead81596dfbf158b223d1581643315677f4414fac45b1484768f146ace02145b19041441d08f13cca049133585d512c776c911dd39b710fe5b8b10ea90cc
  | 5, 2 => 0x3414045933cb203f33bfec583390e424338a6c45338740a23303435f32dfd75a32ae6c0f32961f3b327a2b8331f8c4aa31eafc0231c9791031c95a6231a4c68b31179b8b3102ce2d30f1848830dd97a630d1bf6030661bd3301bd0c6301049082fff0fd62f6767cd2f3e25f52f2313882edecdda2ec8973b2eb6a3662e9c22ee2e6ca2e42e1b71dc2d91ecb02d79e94b2ccadc732c7d3c522c5ef20d2c10fd142bc989f52b77be752b6775a92b3fa5b92b067cf82acf298e2ac352972a695cf52a500a8029e02c6129a295b529801dde2975093a294583422929148528da7835289078e8287003202849de3f2795b3ff2763ace226862abc263af8c725fc3b78
  | 5, 3 => 0x466fc2b0466d88af4650dd51450d0ed744cffcee44beb05d44bac60c440436b943e8582143812f19432a1c044314d00b42d3a7c342d3a19742877bcd42539906423a798741b88ae041a80f10419a756a40f1648840abaff240a68097403697d2401efe083fb6e6fb3f6d11c53f51f2d73f4b7af83f206c683eca70483ec80e5f3ec3f8693e4c19d83d9730e43d91fcef3cb158343c910cec3bb0e8b53b2d7d6b3b1c87c23aab53f83a06c1193a01edc93986a1d4397f032a3973e21c394778ae385245b2383469493823abca3682fda5367efebc367b689b363e947935c942f735869bd935704984356dbc23355c1a7c3554c17134e571e434644c6d3446df4d
  | 5, 4 => 0x56994065566ddd18561ae0a255b4f0a0559b33f05520dbb9550928555458e48653c579cf539e1901532ae4bf53120226531069b25304caaf52372fae51e44a4451d6133d51bbdbf251b564135172f33351612a0f50aa123350a248d95083f7a95039c0da500f5b2c4ee885cf4e483ecf4e0c5d354ddb75294d9c06fb4d37adb84d3091024ce43b974cdd17984cc69c0c4c9a3c4a4c78cc824c2324d44bca41164b316a924af7d7974abddad64a9e52644a03d14149ddac13498f394648c44a1048bded4c48b3daba48aa635b489b87484896b6f04808966f47b54e2d4769480447525b644737d2f34715a53046d27cd346ae95b146aabe204681904946710749
  | 5, 5 => 0x653f2e0d653134a264fb27ea64ac62ce643a7f6063c0aa5d63a873c5635bb6396328824a6318cd4c62f171ef62d433aa62c1b3df61e6cf2b61d2cc8961a7693c618f75b26183210d61546cc6613e2aeb6115b1b660b5cd5f60b227ea6042ee335ff2ac3b5fc445ab5f7fa8f75f5c7a9f5f4234665f264b245e9cb4da5e10847b5dbd52d45d9a418c5d6c10a15d50c8dd5d39a48b5d2f1b1b5cf147325cdc508c5cd684815c9ab6335c9a671d5c6b20e65c4d53ed5c0e328b5be39e575bdbd4fd5b3a63985ab55c4c5a895d885a6cf3bf5a4c62025984942b5966b5eb5954a20358eb2c1e58d771ca58a54a4a588cb56e5862753057fba8e4579aa7865739e609
  | 5, 6 => 0x780ad0e277aad8377794965c77754fde773a422f772728367717488c761b3c1475cf59dd74db054e73e6add673b94f8f734cca3172f6c33172f121a472ad7b7d729ae8f472584ff97216209771b643f6719fc026716766ee7155c547714fba3570b672ff705842746ff267576f6eb6b66f474f8f6f1f4e756ecd40a76eca9af86e7a613d6e63911b6e11e06e6d3dea976d2c48f06d205b4f6cfadc3e6ce61ad06ccf191c6c6e7c1b6c398cfc6bc15aff6b26186f6a95cdb96a3d176b69f4847269f05bef69d19b0e68dc6efa68d6046e6855b77b684125ab682ad3566812476367f3c36567c57dab678916cf67756fde676182fc6721e0ce663bb9de6618ed8e
  | 5, 7 => 0x8c640c6b8bb780258bb108468ba481918ba1b0bf8b51b5a78b51541b8b2f3dd08b1cff028a00dad389b3c85a88df86cc884442c2881e9dc488052cf687c3ebe1876f167c87608e668723d8db85cabbd585b066f8858d1d8684cd664c8435be4383ce519b834a876282f8855582d8428882b8fa3682855d0e822eab06822acb6281e4722e81d035428165a0c58102c8a18011c6f97fe372de7fb488bb7ec7e7527d8bd2957d7a49017d4244407d2875a17d1834b57cbe37427ca0f3127ca02b627c7db3927bfc60d27b6e648c7a60a66f79f9f79b79beb40279bb61af79578ced794ee656792a9f1b791b5d06791a161b790213c878cde65f78b66925781fa6f4
  | 5, 8 => 0x9b69d35c9b41c9cc9b210bee9aae4d379a8c29b49a7ce6b39a7a5c1b9a43a0a19a22c46599ef798799b9557b996c3d6b995db68e9958caa898e4c8b097b72e98974f983f97340e63971448be96a2ae4e958d20219574d70d95690dd295589de89555c7e19512687194ed547e94d2f31194b746c2949ef45f944f056593abaa2393787a54936cb1bc92fd780592d509b392b56514926d547d923c18f191cdbad0913b8cc490a3ce1890a35746909ba6579065c3588ffc05918fc3f02c8f925ebc8f3a339c8f0a147d8f07ddbf8ec9af548ead479f8e7f16b48e79fc658e6c55968e69cd7b8dd13ada8d3164148d209c288d0c0de58cb4b9268c8dc56b8c7da274
  | 5, 9 => 0xad5f3b6ead4bb983acdc3cb8ac286126ac147a07ab8dca30ab0db233aaa574d9a9ef322fa993186ea8d88f2da830b03ba81ee2a2a7e43f4ea7dec028a79fbbc6a79cbbffa7952612a7473ef1a7321b4fa6bc2ec9a6b4c60ea64149a9a636c236a5eee3afa5b3942ea533a68ea52b8300a512d9cba4ccc837a49e7371a47916a1a40989c8a3b6dc45a3a439b8a35a113aa26d9a87a1e9a247a1e633dda1cefb20a1ce1dfaa1a6a066a09e89a5a079903aa073185b9fdeb7689fdad8349ec8f0bf9eac02899ea05aa79e0e3ac19dee09269db394de9d3b1cc79cf698ef9ce6e2779ccee37b9c894e809c4e62f09c0629699bdfee3c9bc714e69bbfe7989b7f1340
  | 5, 10 => 0xbef51faabe85b9d8be7f07d9bdfa62edbde8ab45bdd6b35fbda4aad8bda3654abd9bbdebbd92be49bce09dd9bc647c3ebbd01716bb3aa7d8ba772046ba70baaeba36766bba2c414bb9d3291fb9d2825fb9cce7adb936ed4fb90cc836b8c405f8b88545a7b8755508b86af0cab85c6f9fb7d431ccb794c83eb6decd15b6d24afdb6cffbabb69523cab6838b92b67e0b98b61f3744b4fa808eb4e934d8b4e09519b43dffceb3aab575b3535538b25627b5b24fafd6b244edc5b21d8057b0a54f9eb0305985aff39a38afe4e672afc14387af7aba2aaf6fdc32af60820aaf2ff416aecdad16ae71ecf6ae659339add663abad9f9f8bad962151ad90b9a5ad79d8f3
  | 5, 11 => 0xd16e81d8d0dd0526d0d7f6f7d099ead6cff9425fcff5a699cfed21d0cfa16c49cf78fdf7ceefcd63cee055daceb28b95ce84ac99ce4b2f7cce35c3bcce049106ccbd82f2cca8d2c5cc21f7f5cb9f2fc7cb76b151cb61654bcaf6b8b5ca62916ec9f8a711c9bd5790c9b893fdc9749d9dc95b4344c937fc6fc844c27bc7bf781ac7966350c77dfcfbc75edb19c68d2e95c66e169cc65780e3c6330426c5f5208ec5e37ee7c54a568ac520bcd4c50eec01c4a368efc483539cc3f60afcc36eba44c2ed4addc1fa9f66c19e8032c08b8885c079dd24c0442667c02e20c4bfff0e81bffdd3fdbfc4523dbfbaf5d3bf9b9b96bf778bf2bf654596bf653115bf619728
  | 5, 12 => 0xdf6a02b8df2b5533df27986ddf07f449df02c4eede501304de4181fade2cd384dddd8cacddb75faedd4c9a32dcba595ddca80dfcdc83011ddbd86233db023842dad9bf0ddac29b8ada963cdbda5bacaada01c8c3d9ef400dd99d34f4d96f4fe0d943b64ed93e1d2ad8ea587bd8d7ffb7d87e2f8dd87c710cd868c600d84d8ad4d7fa8eb4d7d781e2d7aee5dcd7637e45d7544fbcd73b7497d66b4dc5d65feb17d65ec38ad61abdaed6116144d5e834ffd5576159d4bd5c1bd49a55a5d471f47cd44d6adfd42d1ed0d4168413d406716ad3f9d0bbd3e9a1fad3591377d30df389d2f2c0b0d2cccb8fd2c75d89d268f79cd217f397d205579bd1cc952ed18d99d1
  | 5, 13 => 0xf206a4dff1e79e4bf1afa97cf079afcbefd1ae51ef9de30eef4d0003ef11f717ee9eda48ee8aa0e8ee87801eee2fe01cee15e211ede3b6aaed636413ed4f8d49ecf84550ece6cb1dece0cd6aeccc1ef4ec3ea070eb28c66ceb031290eadcb862ea3cc788e96f75b2e9598836e91e08dee8b582eee8a6bec9e79691a5e7836c77e7774b27e7081170e64cd44fe5fc640ae5edf34fe54638d4e51b4262e51ac30de50b64c3e4dd5ea3e4bed926e4988f2ae410e6e4e3d86af3e3b5fd30e3ab3c24e3a1f052e3901ba8e35cd936e3555554e312772ae28f7d3ae22a6604e1da645be1ad3ef9e1920c20e0985ed6e090ed7de072c16ce03f3023e023a810dfeb5578
  | 5, 14 => 0xffee1453ff6691c4ff3c8bc1feb2cf31fe5c8e49fe580b94fe1bef1dfdff8439fdd08905fdb14287fd7634d8fd6146f4fd448604fc94fd39fc2f276ffc045216fbeed8b9fbd3f263fa8553f1fa7747e9fa45d88dfa2c9fa6f9cc02a5f9632921f84d3482f814193bf7db46a6f7973959f72e2f1bf70fdbfbf6fbdffdf6a768daf69c7470f670cb11f5cc2d2af5154bd3f4be3537f4ac97f7f4a3ae38f46c67bcf42d05a0f3e57ab8f2b85dcff296fce1f277b663f2757fa5f2747888f269ed1ff2562568f2474ebaf21659ddf20e5468
  | 6, 0 => 0x9b254dc098c99c509786d6909699bff0957b1ff08f3ce4308e46fa30888f9eb085149890838bf6e0816c9aa0806ebc30800d47d07d0c90107c10b1f077a356d07715fa3073b25d507231fcf06e4d21406c5d2090699caad062819c2057ae7c5056241c805619231055c6c690536fa6304ef2b3004d582b50488738c04861a46046d7d0d0449e670043edab1042892f004206e240419fed8040f8ba003f01d2d03db761403a6d3400353f385034508bc0301e43802d84681029955a302274ca801e2744a01d73f6301c88b9d01bff87d019b53100192db44018fa1c0018ba9ef0100305200ffe3060094a4ea0082243e0071b2040061fba4005dde9e0012f332
  | 6, 1 => 0x12e2aade12ddc6bb12b7406c12ad22851293b1b7126f2db01265ca7a125d824f121e53d211ea207e11e14cca11d3aff911b25d9c11af4443117a6930116e92f3114fa8f51148eac111453c531113fcd311072c84110380ef10faba9710e6ef5910d8c4d510a438591062ad04104c0ef0103d9381102fa63b0fb37ba20f7a3e2d0f3428470f0a07790e7b54190e28f44b0de22c090dd5380c0dbf1a2d0d6667f50d649d3f0d603d620d5585710d448b8c0d232e080d0b3de60cef391b0cce9f630cbd2fc70c99170a0c8fdf120c878cdc0c758a350c3930ad0bab7a800b6cddc10b1bcd220b1a927a0a9fbd350a527e2b0a33b1500a29d0af0a05ebab09e0b102
  | 6, 2 => 0x1c3a9b481c31a7de1c23bbb71befec901bee33f81bcd7ad21bca11851bab984b1ba0fcbb1b9c39281b60ebed1b3ee86f1b3dc2fd1b2a2b181ae14a5f1a7efe611a4b516e1a46889e1a3d9d911a06094419be45ad19aa5ef6199662801968f4261961a226195834151911644818cca47a18b0635f1868507f183b260e18301aba181ef70e17c945dc17c8301817c72412179f9fec1734c73617343379172dfbb517190f9a16f2912c16f1e1b816d8642d16455f2f15dd45f515ab724a158b223d15525f6f154b657a153a2e591518fdab1515e62a14f1d94914c49aac148f5f94143e51341415655113eb7c0713c7dacc1397d12f1382255d137d07531352fa22
  | 6, 3 => 0x24f198b424d665db24d2256224b14926249b8716249b074b248a8db22484f1b924491b5e2400400423f212c323ec264123e74f6923b97cfb23ac05b423713efc232ae34722e4550d22c72bd022c0aa5122965fd0226ff65b2245b3592244f1642208b2f521de1d0021dce78a21a341612170fdeb216007be214d28f92131330f21218dda211f55d720c81c5d20b8053b209630c0201968e7200538f3200097081ff792931ff3064e1fcb3b261fbd40521f2d79201f1752fb1eebe7371e8a04f41e6d2ad91e51df251e38d01b1e20ac6f1e1776901dca61691dc32d681d9f40731d9887011d8bfcc61d7a1f711d43e9d51d2d38201d2b5f2f1ce4d0a11c5e0657
  | 6, 4 => 0x2ca640b52c9bcaa02c6e8bd52c5a5fd02c47fc492c3525272be21b4d2bdd71132bd5441f2bd2e5382ba8cae02b9099ca2b52f50b2b21c2552ae22cdc2a695cf52a3fb0662a00716729e51a4629de33df29937682291f19c2290dabdd28c7f58628b3edc0287cc45e287c8de7285d32de284ef2f02837b83b282a1b6a2828e65d28110ad527b6065627ae68f027965c082781ff892763ace22759ec60275912642748577e272b389326e8400426dec9af26dce7b126d764fa26a7d8c82693cda3266e72fd266bae4c2631100a2610e457260cd70625e4d60c25cd472525bacbef2590fabc258a5a3125871450256a85ce255adc752553d2a1250b6b7424f59d6b
  | 6, 5 => 0x34d01b2e349b86e83484217c34767d1e343e94a334224e4434058c4033f9583033f5eee33378e9c73375b14b33749c23334f2ebc334657f73330c951331c857633000279327c0401325666973245f35831f2a49931e36c6031d2fed631c138c1319293c731434acf30eb997430d5410e30d4066630ce171c30b2a76730afa85b30aabd60309c0ce3308f8742307d6870307ad9113031720e3014b11e2fe977eb2fceb8a62fc131d72f6e9cf02f37a2432f2cf8322f1584722f0faa8d2f0cd1ad2ea484632e91917f2e8da4d22e31ce162e2cea402e0c622e2dee50bd2dbc655d2d8fe0de2d8b32a72d8467262d7a7f0b2d79e94b2d71644f2d08085a2cadfd56
  | 6, 6 => 0x3d9561dc3d3e59b33d39033f3d0728d73cee3b223ce76fa13cd372863cc2d4923cc0757d3cb158343caf67193caca8273cac92b73c512cd83c34c7193c2f2c4e3c23b2963bfed31b3bd194503b2cd14c3b0bd35b3af3a2453acae8d13a7cbc833a736b333a4535573a1ca43d3a10eb7b39885f9439710a17396379e239022fa5388ae9d63870b45838674f683824a61238236ff1381c1c0338169c0938091dff37e0093537a1d8d9379ac0b637868d63376772a1375dead5372806df36faf50636bcf4db36b6e5e7367b54243634ff6f363039f2361c4ef135f6d61e35f3797735e61fde35beeb0d35b700893585957d357b73483573c0d3350734af34e02875
  | 6, 7 => 0x463f7de14620f348460f38dc460df12045f541c145e8489345dcffff45c92c9945c91fe345ba42e7459c72bb4565fe52451b9ff54507020044e2aed744c1c89d44a3e3ea44a2eebf44761e45446cb8544450174f444ae94344067a1b43f1f99343c6acb843c5721043934ea7432bbfde431c9082431c11f54316717442a973b342953a5341db4dd041d4ccb341a9607c4181883941782dc64130a52e4121e2c040f1648840e5cac440be46824031df374002eeac3fff155e3fe160cd3fd1c4cb3f960cb93f77b9993f47093e3f2532a43ee1380b3eddafa73ed6d9983ea55e613e4a42cb3e4760f33e4460b53e17754a3df499fa3de54ca73dbb050d3da32a10
  | 6, 8 => 0x4fb1e1274fac42564f5259324f2cc5764f1eea7c4ec2fffa4e9125924e8b92964e883b1f4e3739114e273e574e0866dc4dfd3f054de7f7414dd65d884db7f3b34daaea894da40d694d36a1014d2d4dbb4d024cad4cf1b3e14cad04f24ca821014c74ca4e4c6a31524c5aed144c49e4e84be721fd4be5e0114be1f4454bb9f4bf4b98e6564b86bb114b1a75664b0d87ad4b0861e54ad138834a8fd9c74a82b9ea4a67cdb24a5a7e564a3f90594a30d9ad4a19728949d3b2d549cc1cbc498bbc1f49844f91495f51e1495f094448e841c848df852848b25dcc483671cb4821430a47afd25547a09cb5474a119047283db246c2f73a46be541a468019104660bed3
  | 6, 9 => 0x58013bdc5800f6a1579aa786577aef5257758ce3574eeb0357375786572036c456f97eb956eb6ab256d2727a56b4288456a400cf568e7d49566608925664314c566131ba561e406b55c76c0e55be0fa455b4f0a055a2865c559ea9bd559d74af5583fbc355813cb1557446c555482c78551052b954ff7b3654ad4c6d544718be53ffa31553b3bf6353a2c37153960a0e537a43e453712b2f5370e1085340f94252fdb40052f0810852e95e7952cb8b5d5280a6f05264ba1f523862b25226888851f7c9e351db227051c4ee7651bbdbf2515709eb514bff2950fcc6e850e605a4509f96a45084eb3b50815e655049d6a05039c0da4ffeed4a4fd8db4b4fb3a89d
  | 6, 10 => 0x624a60d062164f6d6179a6c9616ad6cd616a0e0e615b6018612dc77360f9d2866053bbe5600dc99a5f5b9cfc5f4194495f35f0995f32b75e5f23f1465f14e9a25f01b07b5ee8802d5ec6045c5e934d325e7826bb5e37f2755da07d015d8191e85d8145715d7425945d4b0d465d44304e5d13dcdc5cf077265cd684815cb0577b5c634c935c4358d95c06c1715bf176455bf046185baced635b855a2c5b5ef81c5af95a305ad7736e5abae3285a7ba6915a7161d65a7090285a419a4d5a2044555a07de42597cd5365972fbf3596705d4592f25375910d8c9590e8606590e81e058f064ae58e8554e58e6ad6b58d9b43d58ca7ad858c255ed5862753058156647
  | 6, 11 => 0x6a7b206d6a5c62ab6a4ff6426a3d735d69e7df6069ab47f86995bba8699149af693fc9ea692cec9a690066cd68f17cbe6875676d6856c6f36849b5e66845e46f68212a0e67db1ef367cc900367a26a9a6787a0be6765095e675981e067363b0266e3a4aa66a0421166907cbe666d006266681bba6666dc7466374928662575ba6624993565eb532365daca2365ca76e765c9110d65c36bd3659a6415658c23dd6508f4f66503137764f2e73464f188c464f066a4646d84ec643ba29964214caa6411bd6f641054e863fdd4a163cf25cc63cca1eb63a313ac638755f0635bb639630cb44e62f74ac162ea8ffc62dc0f9562c09cc362af185d62a599da62a401bd
  | 6, 12 => 0x759804f17588f51a7548ab18752d1067752c2745751c6fcd74f8692074dc34d974db054e74a722877454483f7435034573d9b400738d9eb67373d4e87367f25a730c236a73061c2772a9da8972a503b17277a95f725d2ce271dfbc7671b3533f71969631716d6b9e71489c5c71329355712ddedf712daaa370e54dda70be43067078dfcc704625f36fe32c1b6fd725a26fb6c4606fb037a96fa9c7236f64f1776f4d5de76f2713eb6f14df146ef58b346e98f9146e896f086e4c09526e1a2eea6e10a2af6dd3bacd6dbf4f096da0fbeb6d8421196d7d85bd6d43ef476d107d866cd72e0f6c8815b16c57d7786c2090e16c0b5c116c019e1d6be28f5c6bb43912
  | 6, 13 => 0x7dad2f207d9e0fed7d991ba47d8ab7497d8769fe7d8244367d6c8c177d6238ab7d4b591a7d4b1ad47d2e7a517d2257847d02fd497cf871e07cf134647cd5d37b7cbe872b7ca6f7c27ca02d3b7c9354da7c64b27e7c4be56d7c3135947c19d7447bc8c0247b69352a7b597ee87b58ae657b3e03167b2a193c7b1814187af2d96f7aca7e837ab272337a86eaa179f6981079c3f3e1791604df78dcbecd78be64dd78ba7cb778a89a5578a651a678a466d27887d3717835483c782ddee4781fa0ec781e9df277f1e8d477dfe0a3779582467774510f7772ae78773a422f770573157701c09276d1c53b7673ba9e763f546176034a8c75c59f5475bc92c1759a9bf9
  | 6, 14 => 0x85c73d8685a57cb885a3918385749a2f856a635985492507851510e884e3079484de9fd184da033984d45d4e84c37c8584997640842a263e84266a318409a94183de91708350f6f2833c7ac0830f3d1582fc48eb82fb40b682c13cd182b5648b82a8300a828ebf198259891d8249c0fe822bc37882195500820ce3048201082181c0355d81bcb3dc81a67201818a64be813a346481338fbf8112a1c580ffac6b80d575de80b598d080ac3c668090e75a8090b31e80772156804e963c800c0d2b8001b3697f9ac2b37f5d8e767f4a3f247f3b1cb87f1340247ee9505e7ecdec027ec7f9f27e94abdd7e7d79617e6c085b7e5893af7e4eec457dbb74cf7db4a9d9
  | 6, 15 => 0x90f2090c90364a40902fbf03901a5f529014b68e8fee07e58fe113f68fdf97088f98636c8f64bbe48f166cc68e73f2e08e552eb38e0c87348db093b28dad524c8da777998d1e7d4a8d1122968cea72798ce77c238c57e8248c3d87d18c3932648bea66448bc8f0068ba0a9ac8b97bd508b943e0f8b9126ce8b80fb738b7cdfbf8b4597c98b2b1dd98b1cff028adccfdc8abc87638aba29fa8a8602068a49c9be89e7fe1589e6ea5889be5dcb89311f7b8913fcb488fe9ca288f4b63688da588588947207881e9dc487cb94698797af4387790ea5876de1ea8767d63f875851978714ae7786e42037868d76928647f198862cd810862a847885f787d185d3f3cd
  | 6, 16 => 0x99c6162d99b32e4e99a2a006998c85cf994b06909926396099216646991a699d9917a84298f1d2fa98e9152e98d726d198b621fe98a8847598a02c6f97dbd56397a5f61097a41a79978c849c9766fa1696d18d5196a8bc6496a255889677b6f29646843c961719f195f5ecdc95f0393695c3244b95be5ece9564724d952edaa794d420ab94d202ca94cba5689442e2f4943ae17f9434309b9431fd19942997739423b29a942092af941e1eb293d9543d93d3a2d693a1c48b93949bbe9377c982930e45b792fd633392d509b392d2a7ca92ce91d492846100928326589204abce91eb932b91b9659c91b25df9919a8c26918ecbf39149ff599125caea90f8d48d
  | 6, 17 => 0xa00fe8f49ff158829fdbde239fc48e2a9fc448529fa3b9ec9f9442529f7fac269f5110609f429f839f3f12ad9f1ccacc9f12fb509eeadd789eb9aac29ea850799e9d5b149e9a73329e968f939e6f956f9e6d4a949e3703739e21ffda9e0e6aac9d99d2b19d859a7d9d80b4429d7edd199d5117079d15ef479d150fbd9d1482589d0a80149ce3e2039ce229dc9ccc2c409cbaf34d9c9c655a9c9a718e9c6ef32b9c3d8bf59c1879679bfbe8299bf9fcf49bf455499be7766c9bcf7f479bbfe7989ba202ff9b894b9e9b7508c69b5782b89b5079709af34daa9ac3ee7f9ab30bfb9a95a8c59a8c29b49a8a6f8f9a7a5c1b9a6ac9319a1b218f99ec3b9a99cb3bf5
  | 6, 18 => 0xab0e3e9baaef51d1aa88ef75aa88688aaa86b063aa748a23aa6ecab7aa6bcb25aa42734aa9e21faca9bc4a64a9b84533a969229ca92e4470a92b7524a91d084aa9198f4da89f0f06a87ab0bda8518243a80f4fb8a80334eaa7f0f797a7df6126a7a461b3a7976885a78f1f2ea757b4d5a755fa07a6ef8d17a6c50e80a68d9bb5a602634ea5ffb161a5eee3afa5eecedda5ecc350a5cbf150a5b4fb21a5426e99a5287b13a5076053a4f40edda4e5cfaca480379da4557c46a42805eca41ad4d9a403bdbda3fb1beca3f53d56a399093ea36751d8a3583023a33f66b1a304cd06a240d1b5a1b7e4b1a1ae3550a181894aa16919dca0bba863a0aea8ada0a0352f
  | 6, 19 => 0xb38b0e67b36c8f30b366c638b33ec98bb338954db2bb88e9b28a5633b2743e41b26ed377b2427c0ab21fcbb6b1cb7437b1a84444b1a4daf7b1a3da30b17b553db1188c6fb0c2758fb0aa99b9b0a54f9eb04041acb0375b11b01df985b0030e90affbebbeaff429a6afee37c2afdbe38cafc7b0a6afb786ceafa2a0a9af889123af7024d5af5460fdaf12c046aed87ccaaebff5b7ae9a7011ae195144adf5f1aaaddcd856add29deaadbefe3fada65aedad8f2d96ad850855ad6b22efad64990fad648264ad4b4df9ad14406cacf8c0f9acccab2aac6d02b3ac4ac6d7ac46ea7eac3ef9b9ac31d9dcabe997acab67b89cab5ef0a4ab5d056fab56a11eab1b1122
  | 6, 20 => 0xbb800949bb6e9887bb6c1c67bb298edcbb0e3e8dbaf4a094bade4529bac01425baabe7b7ba67209fba395ca6ba2f32a0ba11a2b5b9f5ec8eb9eb7105b9d9ae84b9d8df2bb9d7929eb9bd9493b96d529bb90c4ba3b90c3f23b8f21cdbb8b2c522b88e7d9fb8809212b869af75b827b48ab7540012b74b0a71b7331bb5b7076a2eb6decd15b6c18ed1b6b95b19b5dd65f4b5d61797b5d25c05b5b202a7b5a60498b5a44f88b58fe44ab58dba78b56a0911b562b9dcb55f0631b551d758b548c456b4febbeab4e09519b4d5171ab4c278d4b4b71621b4a8a382b4987e6bb4882589b448b408b445222cb413ef76b41290f6b3e79809b3c72550b3c10c55b3b79946
  | 6, 21 => 0xc4491407c3dab598c3d5fd6fc3abbc83c3a3a186c3950681c29b9dc8c29a182ac28da57fc2805623c26b1ef7c245cca7c1fca273c1d60c82c1cecea6c18eba84c13f519dc13d881dc12e7cb2c12d6565c12af4bac10e1ee7c10575a9c1010df8c0dd1bd4c0d9b287c0d39b41c0b8af2cc0b1d234c0854965c04d63ffc0442667bffece45bfe34632bf6ffabebf6d94c8becc9a02be677b6bbe4e7119be3b8545be0e2060be0a6225bde36887bdca8772bdad835fbd991340bcf2d890bce40726bce09dd9bc70c110bc5bc974bc5a49a3bc4bbf16bc3d7e66bc356cc1bc2f5bfcbc20bc96bc083e8abc0182babbdfb473bbd4011abbd01716bba8e237bb94e257
  | 6, 22 => 0xcbf5fd9dcbdd9cc6cbb571a2cbb01d30cba01bb1cb9f2fc7cb9f06dacb7fe949cb36e27dcb328b81cb100c80caff0231caeee9dcca9a0e50ca514690ca456bbcca20aa4dca0de3f7c9eac643c9e179d8c9d9f348c9af4767c9229eb5c90acd61c8ff834ac8faedb7c8ef930ec8bfc8eac8763727c86fcf2dc8676da0c85ee1aac8515175c7fee13fc79a7315c77830ffc7598a4fc71f91adc6fbbb0fc6f4f7d6c6beaa79c6af9d1cc6ae12ecc6a7dd5ec67c7a11c6777860c67464f6c67091f9c65831e2c5fc3555c5fb253ec5bf74dac5aacc6ec5692bb7c55a53a0c5158c5ac5132b72c5073395c4e1510ac4dadc28c499c553c49545dac47e8e1fc46fbcb5
  | 6, 23 => 0xd4631498d446f011d4445985d3ffcfead3d2c530d3c81759d38edc68d38d5320d35a8fe7d34c720dd344c788d3363032d32a0c09d2e0fc8fd2e0127ad2a4a809d267721ad20f761ed1e0e025d1b33b42d19f75d6d19e12abd1982de6d19722a0d18cdda1d187d0d0d165e452d1167f96d0ff8c0ad0f67ca6d0e82dbad0b0e5c4d0ab8c7dd0884cfdd0481906d040244fd0367b34d00b47e1d006fa3dcfe851e0cf78fdf7cf4d351ecf460e91cf25e96bced30339ce92bb7ace5ed830ce4cc4aecde3e771cdb72832cda354cccd622658cd607536cd353886cd16008ecd0fc68accffe42bcce21dc7ccd3243accc8fe48ccb9d76dccb0eb11cc470fa1cc257ae2
  | 6, 24 => 0xdd34bb8fdd18bf01dd1515eadd0580c5dd030724dcfe48cfdcf05d87dcd2e582dc984101dc7fe90cdc72cf05dc69a731dc4d6927dc362cb5dbc130ccdb9adc85db42bd1fdb023842dae1f2f5dad4f990dac32bf7dab83e18daa5b390daa46ab2da99eaf8da557198da51f257d9ffe106d9d1d6f1d9d0b7cdd99f7e96d980993cd93ef0d1d91bc8dfd8d7ffb7d8ca03eed8c18a68d8b49307d89c3818d87993b2d82a8bbcd7dfa6e0d7ca6f5fd7c63279d7bf15c3d75520cdd70f1a9dd6fd17a7d6cf5e97d69d282dd66b4dc5d65b1d03d631f18dd5ed4e6cd57e359cd50d620cd4dc2a80d4cc38f1d4cc3432d4cbdc14d4b5ce0bd4b53c19d499c545d4690239
  | 6, 25 => 0xe6dbd8aee6be98d8e6b6983ce6722318e6121aa8e5c59beee57c54dce56670ace53ba3e8e5262b93e4b543a1e4b3a124e4aded7ee4990a3fe4905defe46a57c6e44317c4e3cb9e78e3564f9ce312772ae2f1e4e3e2ed20d4e2d9bd8ae2b7e10ae28aa203e2877343e27f4b82e275ce0fe2431af5e1f5724be199601ae1750cf1e152c467e1364204e1263e9ae0f09497e0edb9a8e0c27d81e0c26016e0ae4748e0798811e07719e4e04d72a6e02c2911e02bd928e025acc1e01f0c36e000f6c0df503134df3735cadf27986ddf15093fdee76947deb6548bde8cb441de716a96de5d20f5de5617b4de4030c5de3efa75de3b59edddffaff0dd934f70dd6a0134
  | 6, 26 => 0xee99926bee8aa0e8ee4e3a0cee32081bee27cbe0edd0af98edc39367eda33940ed6e82e5ed25ca08ed256ef7ed1c1cebed19fc25ed04b119ecf4b7bbecdc34baeccc1ef4ecaec85bec819e9aec781e65ec7204e6ec61514aec5adb12ec4606b7ec37deb4ec35edfdebe932f5ebd406ffebc1c803eb89e088eb3c6fd3eb243947eafde500ead69ea0ead172f4eab355cfeaa5c59aea9ac4f6ea8130fcea38020be9b2e964e9a03962e916f631e90dceebe8f7ede9e8c8d91be8c5061ee85e1084e817d832e7ff4093e7f47e1ce7e3eda8e7dc9c2de7db5589e7bd9fdce7a6c976e78262ede7774b27e770c54ce735c52fe731399ce7278f9fe7081170e7033dda
  | 6, 27 => 0xf8a0652ff882a432f879feacf81a6761f7d288daf7cdb544f781c999f7578697f74144bcf7257d43f70f282bf704b2b9f6ef0747f67833f2f65cbbccf64fdfc0f5f202e6f5af040cf5ad566ef582c2c8f53c4eabf53b5cb6f534869ff51dec03f5170c31f4df5d57f4bd65a9f4ac8325f4788735f3f0eb0af3dcee94f3b933eef38a4591f36af3bbf346869ef33debe5f317186bf313308ef3092083f2f05650f2cdff17f2bd1c93f2b95817f28b20edf2506dbef2179b90f2137fc6f1da8a92f1587ac6f0fad623f0ccb45ef0ca3e9ff0ac95eaf091a75bf0539d12eff20fd7efd1ae51ef89acabef3ae78fef27985fef206f5feecd9d3ceeb8e6a2ee9a3e45
  | 6, 28 => 0xfff43117ffcc9d03ff6faa79ff42e099ff18b176ff0fa4e5fec8330cfea8ad87fe6054f1fe319065fe20ade1fe197c94fe15a4f1fdfd34e7fdf9cb9afdef50aafde62a4dfd96965efd8c30a0fd716f5bfd6a1091fd296db5fd0a9f30fcdf3be3fcbf4e0dfcbaf3b4fca9a871fc8c3f6dfc624152fc44c8b7fc283582fc0dce55fbc51578fb76bd99fb609372faef75b0face07d7fa64453df9f4a984f98360f1f982d540f9219bcdf91d7336f8d5b6f3f8d21433f8a88e79
  | 7, 0 => 0x29186e5428d6cd9d28b7b111284ef2f027dd5e9b26cc10b625f45a0a258313ae244abdba23f2eb4b23bc3a9b22dd9ca4214c66442051a90c204ce38f1ee62d651dec13431d44b5ab1c5beae01b0c963c1ab8ac5719b565d919a66dcb1943b97d186c5dd0185a2a2b1816456817b655ee16a6373316463ad9163958e91619e36c15e07c8a15ae8ff1156fc0611539161d12461eb0118c6b43106662df0fc70db20f9f7bc20df60a700d4089fe0c99170a0bb0ff430b5e997d0b120399096d5347095c70c308579eff080f00b60795a7d207715fa306c15cd705ae739b059b0b8a0594355203b345850381888d035efa68035c15e301dd3755018fa1c0005183e9
  | 7, 1 => 0x4563143144fabd9644f41d0b44661717445e367d42a4d7b042953a53422df7a842275fbe41add2ab4082b7d0406beab5404087684031f7c54014b6a64003d4223f2ed2b23f087e6b3eb05f053ea55e613e429b763e3c9fad3d76e5f83c2f2c4e3c09d9fe3c04803e3be735983b4d48c63b0dd7453a7cbc833a5fb8e9389af75a370f05cb36fe234736fc7e4e36c831cd364db46034ab6a4a3484217c346e472e345938ed345551e23430462c3429a5a1333fcb4b30a2da6c307d68703040c6202f6c03422f0cd1ad2eb68aad2ea484632e5c8bc22e57c6452d4f1bbe2d26624a2d0b3c932be3d90d2bcc83902bbef35b2b6896532a9c8e8b2a7fdd4329e206dc
  | 7, 2 => 0x6c9c546d6c5211896b77f6f66a90c1b56a0ad5e069ab8c826995bba8696f52e968cf341767f615726787a0be677ee24866acff766546c2d96505540265007d2a616ad6cd60f9d28660bfae8a5ea56f395e948cb55e5d17965df839d15d844b105d624b6a5c4358d95aef6b7f5a72549f582b078f581a250b575e8cf05719467856ccb4fe552343ac54a1a6015494958f547c4b6f5468780952feffc1528e1145523f3cd552013f2e5157cf37509a8c835089a9ff50071d664f6fd5cb4f6c36f74e0866dc4c8498174bd84eaf4b6220024b4bde274a70dfc049656ec4490f2e31490a709148e9f6c24822e58747fdffd546d2512246c3f1824696c34b463c5ecc
  | 7, 3 => 0x8e4fcec28d943e6f8d6e134d8c8569708c7b4dc38c26b56e8c218fa68ba55a218b32a04a8b03fdee8ac78e468a016f8988911e0387e10ff6879923f1876dc0a48759c82787271ee1871dc1d08634cdb685fd3e0485dd984184dfda7984de9fd184a4a2648337133a81b7988c818518767e7f6fcb7e29b78a7deca0477db42a847d1800dc7cb5547f7bf1981b7b8c98f47b35d1fe78dcbecd7878e1b377aaa1ac776ab97b77357cb276e7eac776504cc475cfcb6c7589c4fe7557c264754bf8cc74685c7d7351a58f72b13d5d728c1fc371969631703c41496fa6d2936f0a97d76e9142d06de239ec6db4f8616da0fbeb6d738d916d4e52e86cd73de56cd27868
  | 7, 4 => 0xa962e3a7a91889b5a90a14a1a904a889a851b229a8270bc2a67e7151a650ab2da62ee4aba62453c0a5170262a4e5cfaca48f84a6a2c7f440a292d48aa21ca4bba2130047a196db97a1958652a074cabda02e17639f91547c9f5840cb9f475e479e9a73329e8d53559d4afa529d20215c9d0f3ed89cf12cd89bfd17b49b95b1459b89bde99a74054a9a47addd99ffdb2c98620f5397a135e5979de81296f7d6d196c7b56e95ba35b495aa51e39578a35a9560467f9409aec993e87af793bdb5d993b1d15393825304928f593e91ff33659196cede9179b1e4916e546f9141f5f090f8d48d90f2090c90cb0ee890096c868fdc2dbb8f166cc68efe3bb08e9b850a
  | 7, 5 => 0xd49b80c5d49b4c89d4204ce7d3f3557dd31dd98fd2d2935dd2c4f68cd2632d1ad1f4c782d12cf0efd0b1912dcfbca813cf600c8fce870163cd81564cccad6bd0cb100c80c795ad98c710b592c6b0cfe5c62e3ea9c5ea55e1c4e163c0c4193c32c3c15dcbc2a3927fc1a4b069c0e1c77ac009f809be66fc16be623699be012b86bdab1f0abc7c23c6bc544f51b9f5ec8eb9d3aa78b90b1695b904bdddb81aee53b8086e0cb7989143b6d6810ab6cb362eb6ae9b28b631ee78b4fb7aabb4ce3527b48fc164b4047721b31f830db29a675cb28590b6b0278771afb786ceaf57cabfae7b2993adf05bd0ad39bea2ac1fffb2ab0e3e9baaca5296a9ad1fc7a98e952e
  | 7, 6 => 0xf22af4d0f115197ff0da5903eff20fd7efc58a0aef7eeb65eeafdf8deeafd16beea23994eea04230ee9efd09ee8379feed559ffbed2bffb1ecfc6c65ec3ce714ead57825e9f601d5e9c6e66ce98c72b6e84d7c5fe83eca06e7de3c41e797c824e718df22e707fc9ee599655ee5418878e5228cf2e36f554fe3583137e3097015e2d339aae2c25726e1b00d1ae12916b5e106bd8ae0f50be4e0c13591e02c2911df9ed77adf87792adf27986ddef91588dec720cedde55a01dc91e419dc1cdc17db726faadaaf8c40da7712e5da3f6721d91faa53d88a11b3d7c1ea25d7784025d736a5c2d72cca32d6b4cd4bd62b74ecd6177c6fd5f364add5cacec8d54d5e5c
  | 7, 7 => 0xff698a0fff679edaff35a748fddbd464fdc6e3cffd89ce1bfd38dddbfc854a28fc0dce55fb3ca939fafa2682fa4cbc49f8a8b3abf7e3568cf7d27408f7892ad9f70f6671f6e4c00af67be79df66b0519f5a862cff525abbbf4aca09bf490117bf36f1f65f35ba9cbf34d38eef2fbb2b0
  | 8, 0 => 0xfd6d7d12f438b0ceef945754e96adfead1229a47c872f5e8a21300479e7b792b9c0899408159b5297fc98cc67d2307bf4a8681084a759e843ee011902957f7c71a38d8140c99170a01faf53b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x28542
  | 3, 0 => 0x50908b6425093b424ea753b014ea74229d42044c684
  | 4, 0 => 0x91418234708cb285073250e83001a40cc6111a0520d4391189fe847e98c674443508d501903ddcd4608d05089d96538c89d4250a032e8251e64fe08846848498c8068644250df673
  | 4, 1 => 0xa121a64e6a140a452c7b4860a73089c685026ca1866115b40822e6834060c9f730461f4d99b9a0311a22113f019050cc81b4ea10c742a1d15f1075b50d081142046049f6cb66989d
  | 4, 2 => 0xd1cf427e539f4848327c6943a120c640280a7e8542a150a034f324150c341a50284845b4c1f2e6
  | 5, 0 => 0x84186002870ca5a730183804040e161f6c100b3c048590160f66a5b3653ee90a271cf2f159927a11020416c2108ba56c33348b4405b012d828140d809aa3338d4d0c25019900617
  | 5, 1 => 0x50c093942a3b9d20d801a280015a18d0369f4300d6d42331cd10950239e30db91451929b80c0464a8024a01a404b8cc4f3e509902302a139a2e63068a4c8925b18cf2b64e35e5e11
  | 5, 2 => 0x41b60c6ef2c85004c10b0703a9c918094c5602060286308052000219995a8ee0a0a50e9f0e4d9107c4581192c908b9c083303d08c8af0889c652f5b06ce74f56091d2408c8a0206a
  | 5, 3 => 0x44008508b0118d22144607a82730218c280301a18c66c3106ca8272dce868dc2a39d3d222db942a9ba421833019a39ea235154f1ce030f00a3a04730cd52027f1cd400282964c804
  | 5, 4 => 0xa15085d240e28806643c18c06022a41a86868f188a93517398da9f842919271ab324c8038284550b63500c109f0a0516c041987600370a49530145b5186d383203406154db9918b8
  | 5, 5 => 0xd8469814aa0461c6a479d5b14b64ba10c86a18d866870e25e16730a0d0393f0c011aa112f8cc062a9018dcc63708cc221413d390c4b50a1c08354acc852334a010d4e984808da04
  | 5, 6 => 0x318ce92a78b5096c634354008150c044672d350a464192a39c04330ac1e04156c48c06100146c286602222646719be67a0396b9a046932008c8935b4010c68902344e35490557023
  | 5, 7 => 0x2fd49d2540a06c092d8518c08b60d9882ae68e01171299026066bc1724cc6a075404e2045b01006836c164d46301808c6d4020790e041a48a4d273208d6c9202230c6d93500c222c
  | 5, 8 => 0x68116d225ea1a34330185a8e972a191b2865c3a008b65b01007236486468640b00c286d474310c13318c81a0c019902a143a0596c63730b866631980cf0150ac8c2a4174844c8e6
  | 5, 9 => 0x18b6af4c442d83f105519030793a8841a154c0544a0c3c09e6f4388c3d30041b359d411318122414443a128972b2d850722b01222112005188b60116004280383cc60d0aa22aa93
  | 5, 10 => 0x13ab684020a221167501851807484ae01a37509c5b69f6c854208c9536e440301011dac93b8c8070f47a4106df01326053e6498d19116d27d6c02068a008781b269ca710a2e25ed5
  | 5, 11 => 0x20440b39a116c06356609c2011199ccf94f1a2d938ec95c80e28b6c84466760205daa331918dfc103518d46630a2d9fcb78e5283a153a01023433238534028f1d44e28190118863
  | 5, 12 => 0x9135156e60a1d0081c80c144ab61a32409493c845f23c184053e64a420e3b0d0a1e97063878dc08976b010e202899e678163e0d9ce9360a320b1f3cad86a045b0e03a11a01613e7c
  | 5, 13 => 0x2f8a867528a84686337dc28283339b642a044420e1f080f811b0c64800d2f201023c06a05644531023a89d6cbb742d96c63640b87218a1405211c9d9b46a04a7ad8c88308b660c6e
  | 5, 14 => 0x60d142020181244c91a20ceafe13cc912119f9653e3c5b0ce400e0205200ae0a0d4c6270e0b9cc75500500542060463e04a78cc28031a80d1611
  | 6, 0 => 0x2b4c081e41840b23814b7804415b0f02c0570aa0b2837490040b64b96072a16702c3e952c0f4f416448791e186a88910106d818784d1c0082e946988568bb36078e2071a8946ad4
  | 6, 1 => 0xe8182e3b033a1a6186c1682e032007d360b080102cd30a1d4b60a2c139ce146b3252a03028780e1d66a58a2944e28d8880183092420388059e1e64999ae062f85404371c8a8b020
  | 6, 2 => 0x80e1a8036487406030121c0a044e014061f018844c3708230668d0b0f00c366481c2c0710018b0140406192170188006055b0d482380a8e0e803030511a3c200146e20108086c7e
  | 6, 3 => 0x205c6603081243ad81c82c70541f02c0a2d1c318b6020a1506a7622901ce090f36d043d1b1440852010b4800901941384001b1408150f8e408a60f9c4c6c6318d5d43c111b40a35
  | 6, 4 => 0x12dcae710a0f40e405d2803c780c278aeaf0195806ae1c0104006108107a6c42880066e631c444591c014f20664a3520981e0206e5803258fe2c1512c2e892b9a806d73b25c6a04
  | 6, 5 => 0x6c041e2053ea5ce056110002ec941a6914302106004294590106550189c308c1b36c089402168e0af2e270a87628a818c1f7507936ec5607cc630020003e2120bc0403701b612a6f
  | 6, 6 => 0xfba4ae5f048e0783d2d8a80a1403b188ae31024cdc201b23cacdd1e9b8e2051586512206d8e004401796dc8a9508a4708f15828b603481a854054c0f51a74648884ae701a803e04
  | 6, 7 => 0x2b1600a102d8e4804001150ac1041b69d26f018559289630e404025b818b64e01878109455a34ac2101289d054310012a6562a09d4c92f20c2a5803324008a019b006021b9b01221
  | 6, 8 => 0x2a01cec5c211a96c024680c0aa603008e2be64900d43e52b54ecb602a200e7836271b095168e00a541f010705b38b5984042a018406c0580806710b15828050c084069c630180605
  | 6, 9 => 0x4c00c041f0385c7a39101601244698a8ae0a2591856da01a243a1e46b5c2e050a224b0924d01592164681028560a1f4307b4c80d92c91b0105062150611a3c6c20c08030c8107ac9
  | 6, 10 => 0x400ce2266c25000912c0116c2d0f8fc948301a5028ea1e90406d31e95008e90b811c29c4bb782c6d74a3c9c1e0f040300303a0c4a030515806391c0202e0b15104a828058a4b089
  | 6, 11 => 0x48d8c003029d1620510960f4c238a7106a850895ce215a85930210f3cc4a970c0a4e2161aa88284a370543e04699d58803318180818002347c1453999c80202900063c460240689
  | 6, 12 => 0x73a045063030740a000a00cb676743518c150ba1cac360307cb61757b9c0e992a1581203613a992034697c7a201e8f096551b85da6661b858a8e11b824ccd8419d9403d018a806a5
  | 6, 13 => 0x102016d32b92c06053a011a8830280d2e0310a1c1257368143a1e0831cf21710014ec2b1401da66702014d0333501c14281119c8c9600018086e2da9456093896cec4105010122a
  | 6, 14 => 0x50502c6c3fa0d266a580ac7a4a3007d380315174d69b3f0102c0038b5896142b82912041b814843c5b1292ac40f8ac52834490442053c355860302a2100631c0ac8637308183e4f
  | 6, 15 => 0x7102c28040195c525631a3da428698140a152a8dd406e2a164042b7900c0af41a8a84a360480cb63e4800c060305b543c2b0195c067601988280569800b62d018502e181f010c631
  | 6, 16 => 0x160a80a281820c6c980fa0cc4560a99c3ac63b000ac194b20c2c4b551e83a6a0a2d80612018dc323840a0cea0b0a0140689459e00e0a2da2c26c9059e40cb6020f5ace03717976f0
  | 6, 17 => 0x1e17cd495278a9b688372242a801f00d9418163d45656038143a544e0a4d8054bb68281f308802a3e033a4424b0a0a03a1f3616c08060fb68289a01aa592da182f47a173631dd656
  | 6, 18 => 0x5682804790a80dbe416307d062801a2434080a0286ee7360d4aa282b0a00a2a1c224d214031502869100858c564a094163a3500ccce8709bc0e0b023a5928f2d00cfc031f390a003
  | 6, 19 => 0x438106cd30f0b14694019a82e1d0f00d04b66494d84031e1d90e8d2f00828d520a38e2250f2202c0b0b34ceac61122472d36c0d4b00a38815d41f0181188381595870151a8dd7a00
  | 6, 20 => 0x280c7835048145618018202e0569869201f4e3345005028558e2c1d3257c033095cec89768ac28634600cc6c9010840c294180d241610b7c281f6116c28ba2c02412d4168100428
  | 6, 21 => 0x4bb24068d168e06c153535c2ab61b2840e070193c6a040bb2db0d30f00d6c147497528e1142a03ae4030ac783025a5d82995d094081d6012c6e634e34c28435085006be0c0952a89
  | 6, 22 => 0x48600659373b02e3b0e81164160e8080c5e0cbcc808b0a008dce70285cdc9c100116c0b2d858ee6c1b8d406e40a018dc633180d160b031a8c6764607c060b2c00ccc94019f44479
  | 6, 23 => 0x30250e034805cac032d8140650029241609113607c03632d844da25858ec212032082040b15c54360802d92bf660f096161a8142e066d8a0503c6d95c0a1d0a00cae0302bd06a9b
  | 6, 24 => 0x43143a03649a428693700c6aec0f9b8ba582a0dc60570b8511c141a8146ac959ba4d4210f96c06160f0b16e57499703e03540f5ba83021c4c6020380c50100b1c06ed42d1d00aa0
  | 6, 25 => 0x1391c303514a603e892a01c401d36058b610039e83a034481976033e860286b18081b4e92b80cda0b020a4ea17048ac2ad00316d06226897556151f0888218351d0b0431c95d5217
  | 6, 26 => 0x360c00616018b02a8d2001008144c05c0a032b010063501a48d8c94a24840080a0b030bf468d8501041a2c0a6e05024ac450224808d34d24d6e89373247872052b02e6300318285b
  | 6, 27 => 0x2ba512e80a16ca8931bb60fe201c85c040315a0c0e781500820094c0dcac780297c06030b8f8b86c2a0552e40633586ac96d09c921d1c0745a400101860ab0b9a80a6a0f8a992bf
  | 6, 28 => 0x70104680c061f7500cecc96d0a57677241c5a6563485cce6a3198cd61d0185134193037d72180407cd4082a054084c0307482b6
  | 7, 0 => 0x1c01c12161581456500311c8605288147a2f0f8641612110806e38048406025030246e44168147005001100e4a0c8ac12010304832101e1102016031185e38029102017030640a08
  | 7, 1 => 0x402c20190011c00120c8940a3c1e11c5e4923894201f110a888061e9084444058146e0b16914323000118122f028c01610030880a220801c3e050293c6e0b048200030168a84037
  | 7, 2 => 0x238b40a2d0291810381281c0c05270141609130f060442701c24490801420080c8a82e2d0c8ac0a120281488070c90812101e0483e441b864163d038c016090c81c1030090140a50
  | 7, 3 => 0x1114032300402c1208058b45625168c0783c080000c300f8404006050f46e07100640e091c0bc24081280c1205018209205058145e51180149430028202c2b279144003128200c43
  | 7, 4 => 0x18018322d1e0f0060a0491c123a081284a101891c161718020322a0402c12122102c160518024600b2392416120f8c0404e1b8bc88470c8407a0717848124f04820163d110185445
  | 7, 5 => 0x80648a420b8200a12158402c43050408e09048802c4a1c02c0a301281c601001818a22f23000201a110181225018240a200c9385a032801420441c110540b080c010190482c3225
  | 7, 6 => 0x21848320b168f08e0909000a02d00018200b180b45e51040403e070587c444f178a88e47180dc0c07000885a0902818164915824882d058408e301e81460061e8c0162a0c9140e30
  | 7, 7 => 0x281c0619081383207028bc32100f82c3e2f150a8603708110840902888322f
  | 8, 0 => 0x38200007000000e00040000e00000200200
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_74 roots_74 8 s ws hint
  | 1 => checkCutEntry dom_75 roots_75 9 s ws hint
  | 2 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 3 => checkCutEntry dom_171 roots_171 5 s ws hint
  | 4 => checkCutEntry dom_186 roots_186 4 s ws hint
  | 5 => checkCutEntry dom_188 roots_188 6 s ws hint
  | 6 => checkCutEntry dom_202 roots_202 6 s ws hint
  | 7 => checkCutEntry dom_226 roots_226 7 s ws hint
  | 8 => checkCutEntry dom_233 roots_233 7 s ws hint
  | 9 => checkCutEntry dom_235 roots_235 6 s ws hint
  | 10 => checkCutEntry dom_237 roots_237 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_238 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_74 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_75 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_171 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_186 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_188 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_202 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_226 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_233 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_235 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_237 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_238 goalM u ys) : RunD dom_238 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_238 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_216 : ∀ i, 216 ≤ i → i < 238 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 22 216 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 238 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 z5_144) (range_split z5_168 (range_split z5_192 z5_216))))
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
private theorem z6_312 : ∀ i, 312 ≤ i → i < 315 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 312 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 315 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144))) (range_split (range_split z6_168 (range_split z6_192 z6_216)) (range_split (range_split z6_240 z6_264) (range_split z6_288 z6_312))))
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
private theorem z7_120 : ∀ i, 120 ≤ i → i < 122 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 122 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split z7_72 (range_split z7_96 z7_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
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
def RootG (s : Nat) := ((roots_238.map (· &&& dom_238)).sublists.all
  (rootCheck dom_238 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_238 roots_238 goal_238 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_238

theorem low_238 : Lower dom_238 roots_238 goal_238 10 := S_238.noCircuit

def dom_239 : Nat := 0xffffffffffffffff
def goal_239 : Nat := 0xf000f10104540555
def roots_239 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_239 : Lower dom_239 roots_239 goal_239 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_238

def target (x : Fin 6 → Bool) : Bool := (17294087555772581205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_239.testBit r.val = true →
    roots_239.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_239.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_239, Avail mask256 roots_239 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_239 hfan 0 roots_239 roots_239 rfl hsup0
  set out := (execN C.gates roots_239).getD C.output 0
  have hout : out &&& dom_239 = goal_239 &&& dom_239 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_239.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_239 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_239 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_239).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_239)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_239).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_239 &&& mask256 = dom_239 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_239 = goal_239 &&& dom_239 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_239, hd63, hout]
  have hncT : ¬ IsConst dom_239 goal_239 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_239 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_239 roots_239 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_239, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_239 roots_239 0 roots_239 from rfl) hwsD
  have hL := low_239 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126994__k11_aux

theorem PEqualNP.Outside.V_meta_126994__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294087555772581205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294087555772581205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126994__k11_aux.upper, PEqualNP.Outside.V_meta_126994__k11_aux.lower⟩
