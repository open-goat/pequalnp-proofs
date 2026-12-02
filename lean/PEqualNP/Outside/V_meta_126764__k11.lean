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
namespace PEqualNP.Outside.V_meta_126764__k11_aux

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

def dom_199 : Nat := 0x8888888800000000
def goal_199 : Nat := 0x8088800000000000
def roots_199 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_199
def pairsG : List (Nat × Nat) := [(59, 63), (43, 47), (35, 51), (39, 55), (39, 47), (59, 51), (35, 55), (43, 63), (35, 47), (39, 63), (59, 55), (59, 47), (43, 51), (39, 51), (35, 63), (43, 55)]
def r1sG : List Nat := [0x3b, 0x2b, 0x23, 0x27, 0x27, 0x3b, 0x23, 0x2b, 0x23, 0x27, 0x3b, 0x3b, 0x2b, 0x27, 0x23, 0x2b]
def r2sG : List Nat := [0x3f, 0x2f, 0x33, 0x37, 0x2f, 0x33, 0x37, 0x3f, 0x2f, 0x3f, 0x37, 0x2f, 0x33, 0x33, 0x3f, 0x37]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3b3b3b333333]
def goalM : Nat := goal_199 &&& dom_199
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6c66200b289a455b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000000000000880088000000000080808080000000000808080800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc219ca32218dde7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf6ed4b93cfdb3024
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_199 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_199 goalM u ys) : RunD dom_199 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_199 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_199.map (· &&& dom_199)).sublists.all
  (rootCheck dom_199 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_199 roots_199 goal_199 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_199

theorem low_199 : Lower dom_199 roots_199 goal_199 4 := S_199.noCircuit

def dom_235 : Nat := 0xa0a0a0a00000000
def goal_235 : Nat := 0x20a020200000000
def roots_235 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_235
def pairsG : List (Nat × Nat) := [(35, 51), (43, 41), (35, 33), (59, 51), (59, 57), (35, 41), (43, 51), (43, 57), (35, 49), (59, 41), (43, 33), (59, 49), (35, 57), (43, 49), (59, 33)]
def r1sG : List Nat := [0x23, 0x2b, 0x23, 0x3b, 0x3b, 0x23, 0x2b, 0x2b, 0x23, 0x3b, 0x2b, 0x3b, 0x23, 0x2b, 0x3b]
def r2sG : List Nat := [0x33, 0x29, 0x21, 0x33, 0x39, 0x29, 0x33, 0x39, 0x31, 0x29, 0x21, 0x31, 0x39, 0x31, 0x21]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x232323212121, 0x2b2b2b212121, 0x3b3b3b212121]
def goalM : Nat := goal_235 &&& dom_235
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb2eb2c41
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000000a000a0000000000808080800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1286376d7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7649590049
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_235 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_235 goalM u ys) : RunD dom_235 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_235 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_235.map (· &&& dom_235)).sublists.all
  (rootCheck dom_235 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_235 roots_235 goal_235 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_235

theorem low_235 : Lower dom_235 roots_235 goal_235 4 := S_235.noCircuit

def dom_292 : Nat := 0xaa00aa00000000
def goal_292 : Nat := 0x8a000200000000
def roots_292 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_292
def pairsG : List (Nat × Nat) := [(53, 55), (35, 51), (39, 55), (37, 33), (35, 33), (53, 49), (35, 55), (37, 55), (53, 51), (37, 49), (35, 49), (39, 51), (53, 33), (39, 33), (37, 51), (39, 49)]
def r1sG : List Nat := [0x35, 0x23, 0x27, 0x25, 0x23, 0x35, 0x23, 0x25, 0x35, 0x25, 0x23, 0x27, 0x35, 0x27, 0x25, 0x27]
def r2sG : List Nat := [0x37, 0x33, 0x37, 0x21, 0x21, 0x31, 0x37, 0x37, 0x33, 0x31, 0x31, 0x33, 0x21, 0x21, 0x33, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x232323212121, 0x252525212121, 0x272727212121]
def goalM : Nat := goal_292 &&& dom_292
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaf4e95585086df18
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000000a000a0000000008800880000000022002200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1121fbadac5653a9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe700c549c7b638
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_292 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_292 goalM u ys) : RunD dom_292 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_292 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_292.map (· &&& dom_292)).sublists.all
  (rootCheck dom_292 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_292 roots_292 goal_292 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_292

theorem low_292 : Lower dom_292 roots_292 goal_292 4 := S_292.noCircuit

def dom_317 : Nat := 0xaaaa00000000
def goal_317 : Nat := 0xa20200000000
def roots_317 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_317
def pairsG : List (Nat × Nat) := [(43, 47), (37, 45), (39, 47), (43, 41), (37, 33), (35, 33), (37, 47), (35, 47), (35, 41), (43, 45), (37, 41), (39, 45), (43, 33), (39, 33), (35, 45), (39, 41)]
def r1sG : List Nat := [0x2b, 0x25, 0x27, 0x2b, 0x25, 0x23, 0x25, 0x23, 0x23, 0x2b, 0x25, 0x27, 0x2b, 0x27, 0x23, 0x27]
def r2sG : List Nat := [0x2f, 0x2d, 0x2f, 0x29, 0x21, 0x21, 0x2f, 0x2f, 0x29, 0x2d, 0x29, 0x2d, 0x21, 0x21, 0x2d, 0x29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x232323212121, 0x252525212121, 0x272727212121]
def goalM : Nat := goal_317 &&& dom_317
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
  | 0 => 0x1209ac56fbad0452
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfcf4ac700c5ff3a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_317 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_317 goalM u ys) : RunD dom_317 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_317 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_317.map (· &&& dom_317)).sublists.all
  (rootCheck dom_317 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_317 roots_317 goal_317 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_317

theorem low_317 : Lower dom_317 roots_317 goal_317 4 := S_317.noCircuit

def dom_324 : Nat := 0xaaaa000000000000
def goal_324 : Nat := 0xa28a000000000000
def roots_324 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_324
def pairsG : List (Nat × Nat) := [(59, 63), (53, 55), (53, 61), (59, 51), (53, 49), (59, 57), (53, 63), (59, 55), (53, 51), (59, 61), (53, 57), (59, 49)]
def r1sG : List Nat := [0x3b, 0x35, 0x35, 0x3b, 0x35, 0x3b, 0x35, 0x3b, 0x35, 0x3b, 0x35, 0x3b]
def r2sG : List Nat := [0x3f, 0x37, 0x3d, 0x33, 0x31, 0x39, 0x3f, 0x37, 0x33, 0x3d, 0x39, 0x31]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x353535313131, 0x3b3b3b313131, 0x3b3b3b333333]
def goalM : Nat := goal_324 &&& dom_324
def NN : Nat → Nat
  | 2 => 1
  | 3 => 30
  | 4 => 45
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xebb5fd87
  | 3, 0 => 0xf972a3fbd2d7dacec20e3f2ebe5f780a8d8ff1c58bc941dc867eacab85d180f27d8d8c1d72e1f3345e5d4e6a5b5ece95574d0c0153c4c18150c641ac4ae5c81b47419a1241f10ec535bace6c353abfbe2132a1f31961dcdf17fac6a311b4c3cb0eb6c9cd0eb643f609ec8e6a0984d7e10709b0b9040b30e4
  | 4, 0 => 0xd04ad001cee669f4c9c07d76c90f03a5c71d7f6cb6ef97d9b1214653ae286533ab8c51a8ab090ab194144318910a834a8819727e8527642d8035fcfc7cbb41557c6679067153e88f6a470d3a69799cc366a84fa65e6080125e5d4e6a5b5ece9559a61e7d588d366250c641ac3f1f7d7d36db7c393012b6b62f9ccdef2cbd8024263a8d7c23aded351b8ef49319ffc5071961dcdf165d887e13c60a0b0f54b1f50eb6c9cd0eb643f60874e404040b30e400c7caf0
  | 5, 0 => 0x66a84fa65b5ece951b8ef4930eb643f60874e404
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x7562
  | 3, 0 => 0x71644d6446381958e358f359110e0691359440d628535d114de585380a1cd644538dc58d6405381e1ce04473
  | 3, 1 => 0x7111ce358b328714e27d6359104de58f381648e06c9381528e0551381e58e0591359130de7163
  | 4, 0 => 0x5911c5492044e48164d1492058a481644349205914594445401628539205904816442481444740202873016445381644a4020447381e5914
  | 4, 1 => 0x8164484816440481644745913c5481650a48d6445489644e481651146164454020796302059138162854816289401c591386058a49235914
  | 4, 2 => 0x81644d4916445481f58e481644f459114248e05914811287492051149605914818591459444f481c591481f4474
  | 5, 0 => 0x816511402059139205914016445381644a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800000000000000808000000000000080000000000000002a0000000000000022aa000000000000222200000000000020200000000000000aaa0000000000000a0a00000000000002aa00000000000000aa00000000000000a800000000000000a00000000000000088000000000000002a000000000000000a000000000000
  | 1 => 0xa8a8000000000000a888000000000000a880000000000000a800000000000000a2a2000000000000a2a0000000000000a222000000000000a0aa000000000000a0a8000000000000a0a0000000000000a020000000000000a00000000000000088aa000000000000888a00000000000088880000000000008880000000000000
  | 2 => 0xaaa8000000000000aaa0000000000000aa88000000000000aa80000000000000aa22000000000000aa00000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xaa9000000aa9556556556fffaa9556556556556000556000
  | 1 => 0xfffaa9aa9aa9556556556556556556556000fffaa9aa9aa9
  | 2 => 0xffffffaa9aa9fffaa9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x410c3041624fbee34204dbad38dba99a18a08218a918918
  | 1 => 0x3cf3cf2c7245ef76e7e75bdf3cf2c72452459db9db1cb0c3
  | 2 => 0x7ef6e77ef6e7e75665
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_324 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_324 == dom_324) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_324 goalM u ys) : RunD dom_324 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_324 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_324.map (· &&& dom_324)).sublists.all
  (rootCheck dom_324 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_324 roots_324 goal_324 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_324

theorem low_324 : Lower dom_324 roots_324 goal_324 6 := S_324.noCircuit

def dom_333 : Nat := 0xaaaaaaaa00000000
def goal_333 : Nat := 0xa28aa20200000000
def roots_333 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_333 : Lower dom_333 roots_333 goal_333 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa000000000000, 35, 51)] (by decide +kernel) (by decide +kernel) low_324

def dom_334 : Nat := 0xaaaaaaaa00000000
def goal_334 : Nat := 0xa28aa20200000000
def roots_334 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_334
def pairsG : List (Nat × Nat) := [(59, 63), (43, 47), (53, 55), (35, 51), (37, 45), (39, 55), (39, 47), (53, 61), (43, 41), (37, 33), (35, 33), (59, 51), (53, 49), (59, 57), (35, 55), (37, 47), (43, 63), (37, 55), (35, 47), (53, 63), (39, 63), (37, 61), (59, 55), (35, 41), (43, 45), (53, 51), (59, 47), (37, 41), (43, 51), (53, 45), (43, 57), (37, 49), (59, 61), (39, 45), (35, 49), (53, 57), (39, 51), (59, 41), (53, 33), (43, 33), (59, 49), (39, 33), (35, 63), (37, 63), (43, 55), (53, 47), (37, 51), (39, 61), (35, 45), (35, 57), (43, 61), (37, 57), (59, 45), (53, 41), (39, 49), (39, 41), (43, 49), (59, 33), (35, 61), (39, 57)]
def r1sG : List Nat := [0x3b, 0x2b, 0x35, 0x23, 0x25, 0x27, 0x27, 0x35, 0x2b, 0x25, 0x23, 0x3b, 0x35, 0x3b, 0x23, 0x25, 0x2b, 0x25, 0x23, 0x35, 0x27, 0x25, 0x3b, 0x23, 0x2b, 0x35, 0x3b, 0x25, 0x2b, 0x35, 0x2b, 0x25, 0x3b, 0x27, 0x23, 0x35, 0x27, 0x3b, 0x35, 0x2b, 0x3b, 0x27, 0x23, 0x25, 0x2b, 0x35, 0x25, 0x27, 0x23, 0x23, 0x2b, 0x25, 0x3b, 0x35, 0x27, 0x27, 0x2b, 0x3b, 0x23, 0x27]
def r2sG : List Nat := [0x3f, 0x2f, 0x37, 0x33, 0x2d, 0x37, 0x2f, 0x3d, 0x29, 0x21, 0x21, 0x33, 0x31, 0x39, 0x37, 0x2f, 0x3f, 0x37, 0x2f, 0x3f, 0x3f, 0x3d, 0x37, 0x29, 0x2d, 0x33, 0x2f, 0x29, 0x33, 0x2d, 0x39, 0x31, 0x3d, 0x2d, 0x31, 0x39, 0x33, 0x29, 0x21, 0x21, 0x31, 0x21, 0x3f, 0x3f, 0x37, 0x2f, 0x33, 0x3d, 0x2d, 0x39, 0x3d, 0x39, 0x2d, 0x29, 0x31, 0x29, 0x31, 0x21, 0x3d, 0x39]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x232323212121, 0x252525212121, 0x272727212121]
def goalM : Nat := goal_334 &&& dom_334
def NN : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 176
  | 5 => 313
  | 6 => 62
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfaecf103
  | 3, 0 => 0xecbfc878bb4fcc858c66ef6c38a685d813561eee
  | 4, 0 => 0x6502de5764a3625d62f1f0b36088b9fc5f145c105da76e575b5400b558d9047f57b7103b5731bb7355c0e305510fb3c350139c094d20c7234cd1365c4c6098014aae4be54aa9d70146f74cc8469a3a7b421e35e6420bc9784123e7603ef8bdb93d4a969c3d104a2f3c0ea93f3b4a5f4f3b37b8be3acb62113a35987437c16d68363b43d735c6802334f4e5463372ef613176aeb7304f15352ee7b9582cdc8dc32cd393bd2adddc9a23b1ad5023658cbd213df5921fb4367a1e306a131c3005791735e37e16cca6b516555209137227e411f89fc711deb5b010c9eed50e120fc50d16aadb0ccf9a380af507c306e36b960612e77f049a781501a9759000cf5d0b
  | 4, 1 => 0xba371496b64b6270b4a80e49b2d1036db204c246b0f5bd0cb0e7b2eeb07f3546aeefe70cae687e63adcd5215ad6696b7ad4ac274ac15c357ab3baad2aa2bfbc3a6086cc4a5a74e42a4f8ffeca4d01d57a32ccb03a070b00f9edfadba9d949c409b9a1ec69b58aa8a9ab192bf9a4097889844277a96b799999638ab1593f70a3193eacfb192abf8b790fd5bc390cb6af790b04ef48e7af6088e56b7b48c5d9a528c16af388bcef61089022c2887492fa37fc52fa47e6904227d5030cd7c8d90a57b1ddb9e7ae7d7fd797f45a874be544372319b8471e87cdc713814cb6ab2bc046a8b609269d337b269829a896978a0156905da1d685440e2678c5200650f4c69
  | 4, 2 => 0xfd8d9ee6fc50205ff8c07d3cf78d14eaf73d8423f59be4a0f51a99acf1639a8fedd7d9b3ec993c1fec78173fec6b97c4ec315580ea067e45e84b1998e7b6e463e6910dfce67af706e40ea841e3ea69eddf1ddabcde8048ebdac482f3d7c8c0e8d397a562d0b18dd7cfdbdf6acf12f7e1cdd1da84cd0f9f86ccc62a50cbaef00dcbaa4359ca208441c8023f07c7fd7982c7fbd337c6cbc704c69c5340c575b6cac1a8c9adc138f47cc0c19fd0bfb4943bbf851ee6bf66e9ebbe46f353bb9a3f0f
  | 5, 0 => 0x33d8734a32720b0c3059ac23304f15353048a457303ede4d3000fe132f8d8c462ef2c21d2e62418e2de837da2c2b91282a9c83eb2a726e3e29fe480529a4df0629570337294e08e32855aa6627aa611d26d77a90241c82e52362662d213e2d622101c8b01d95f1401d8d027e1d0621b81c41f1041a12a37b19c1614918d5975718d55f871810ee551746a5d9165589d91619252716016f55152d5b3513bda60d12a2ffa00ff642d50e55da4c0e55c3c90e556ce50e4e27350db77c500ccf9a380c61d6660c5e025009939c05082a883407f8742e0799eb7606e36b96067166c90572093604cdc8f7033488e502f707c60218c03c017232fb00e61c7100b44783
  | 5, 1 => 0x6975379169404f1867915b406703d953659aeaee6589f50e650f4c6963e9760263e91f1e63e1d96e63ca2de1630dba9962634c715f9682895f79c9ed5dddff3f5d2d9daf5c771dcf5960347a57ac7275565c229d54c4b19b54a8f1a754082d8a536318d151983754514a52984ea471c24e6e59594bacaad74b737f144b072ed247dceba0472df1f2472dba2246af93cb4570f63744b58acb4381a21243575e3f4344511642701aea425c1afd42563c02410111ee40e5c02e40c4074e3f9a307e3eda94993d982fb43cf448173b15d49b39a3336d3898fe89381d64653788d60d376d987937319a733722823936186e6534b18cf5343fa6c03436ac6c33dce400
  | 5, 2 => 0x99ae004b9915544b98d8034f9871dd289755f6319719c94f967972679657b987962dff5d94db49b4946e46d293adf1df936da9bc921f7ca891d4ece48f4e37a38f06948d8e2cb0c28d5e7d9b8d1c88468cee132e8c72b3a98c196ff48b9ebb0089f2a62b89ca5ea589c72100890818918749a8de85ed5e5c85e2c76e85dc569085dc20df85d2908685c223228537d0c78292f1928289f73e81bf4361814d52b17dd2f3ae7d81e3377d30b8577cb2528e7c8967687bdecac87b03e0f3790f0865788b9a347642101375e52a6a758bc95173dc0c8e72ce1bb471ec7cdc716c82ea706b64267010ef536f53bcb16ed87ddb6b76cf616a8b60926a897aa469cd0d13
  | 5, 3 => 0xcb6e1677ca824c85c96fbec7c9572bc5c94a4541c861cdedc8023f07c7f95045c7003523c5ff165fc5d31184c4e76eeac48659f8c47ef142c46c3014c406845fc185f43bc08572eec06dbd1cc03fc7aebff30828bfd13c24bf99a8fcbd4cb8b0bd0f4d67bcd9535bbb592f8cbb2e9d27bacb0e44baa2fea2b9e50d82b8a16cd2b823ca17b6911632b6512d51b5b2311db473d4e7b3ffb1fcb1412fb6b0f6a910b0ddb490b057adaaaf7c1bc6af3a16beaef3e6b3aeb2f0edad63558dab627a47aa3ca3e0aa2bfbc3a99bdfc3a67035cba5f51107a493783da43823fba35a80b1a27ab204a1405d109fd5ac3b9e9695689d0820319bddb4989b04a8709af1eaa6
  | 5, 4 => 0xff30ff62fe51e7c2fdcf6698fbb6a05ffb88c340fae919bdfa272a76f9793d31f8daa720f80e643df700320df6300de4f6271390f5f672bbf249a3f4ef41b284ee5089daedf20397ece9a86aecc289c9ea067e45e9df2c65e9adae8fe4e9c346e4e1e9dce49a46c6e350b721e289b22ce20ab690e1d9e640e19de83ae0bba84bdf5ad339df1ddabcdedad706de9bcacade44c111dcde58d3db2e7792db0f3a70dacb8300da6252afd9f9da0dd81da977d7f27d50d6e104ead4cd85e2d43fcf4ed3f2337dd366a5e7d25bece8d24604c7d21d19a1cf02c5bfcea2ba9ecc91cf49cc318d24
  | 6, 0 => 0xffeb5998ffe25f44f42a47a1f39a7819f099d1a0ece9e03aecad7b88ebc1b196e941a418e4e9c346e2f258b1d21d19a1d0bb80d7cea2ba9ec48659f8bfae66b2b86e3ca1b6362ad1b5b2311daa8689de9feb82269e96956897eb65329719c94f962dff5d95f3fa9d93adf1df932be1ed86ec040b7c8967687b27ce9e790f08657787fbe46f0633896cec0fe86a42484068b3d3096846009264c107236086fc8c5d882bca58c83b1e5576117d519837544a1b6b3b492fa14946af93cb3d982fb43a7d757f39eda5f72f8b09542c10aa512207d5751d43ea2c1a1a0c3117585daf13889e780f2d54ea0e01eeda0cacc4c60b45e356033488e5
  | 7, 0 => 0xbfd5fa796a4248401d43ea2c
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x1926013
  | 3, 0 => 0xd95d6214013a09c3c905081401a724c3af31a014
  | 4, 0 => 0x15e0a2388035d782d9005282d862006884b0c401b2ba128802bc14685005782845a0082dd08c401b2ba1308032578285004d82d10a00af0508a4015df36688039d790850064bf05b200d95db124
  | 4, 1 => 0x1920a118802bb54259365782843a80af55e344015e0b2428020a11829005768587200af2a0b44015e3c1008020b542310063af320a00af05b244015e9362c8034e482d9005578d18200af3e0b64
  | 4, 2 => 0x105b0c0a801096180100576c88b200af05ea1401b16a11880364e6c590064ae84b26caead0815015df3600802bc1426500416c886200828d08c4015d096148027414201004142305a00d92108c4
  | 4, 3 => 0x1cf141428010961829005787050a009b05b34401b20a112802bc142750073aef90a00e53a0a14010508a10802bc1427d0073c5560a00d35e634401b2bc2428032416cc100416c906200e35e3c14
  | 4, 4 => 0x15e0a1069b2bcc6c05406c84846200d95e39b4015dca12c802bcc82890074aef90a0082f108a4015e641688036d77c85006cbf3a0a00af520a1400d9a16188036414241006caed8a200d95df214
  | 4, 5 => 0x18ebd52c802c414231005790840200aed8b0a401b34d78e80363e4231006cb284b200870508c4015eac1088032416c310063ab046200d97eabc4015e0b1428036576c99005daf05a200d9860a14
  | 4, 6 => 0x1b2bc15c80365784d9006caf1df25782d10815018eba12c8039d78f05005798d0b200b15d0964015e0a11e802bc142110057a731a200d8d95894018e0a1188032576c59006faf1e0a009905a0c4
  | 4, 7 => 0xd8b0c14802bcc82d5006c82d84a00bf5e0b5401b2bd58e8032d7a9050073aef9b200aef9a21401b6bc7828039ce82850057ab051200c15e0a140105b0a1080325f8285006cae849200d95e3c14
  | 4, 8 => 0x15e9212c8034e48285006c42586200c305a214015e0b422803a577cd900579f050a00e15df2140192bcc828035d78285005282846200d97ebc8401b26c1428036d77cd9007342586200af5609c4
  | 4, 9 => 0x15e436008020a24231006c7cd86200d965b1640105a21188036578e590057aad0b200af55aab401b23c118802bc16c0d005582d06200d909b0c4015e0a442802c417885006d42586200af050854
  | 4, 10 => 0x192bd582802bb42c450063aed8b200c9058214010522118802bc782d1004142302a00ae890964018e0b6188031d7aaf1006c9c84b200d95e341401b2ba742802bb442590064ab058200aef90804
  | 5, 0 => 0xd95e0b64205806c830108c5015eac15601406caef109b501b6bc14231406caf1e0a150002bc14229006caf31b16501cf2d782854064af05b34501b2bc14231406cbf5db16501b2bd182854000af05aa1401b2ba842594057ab05a305
  | 5, 1 => 0x15e9416cad406caef9b21501b2bc0425940008284600401b34c16c31406caed8b13501b20b65631406caf55b2950002bc16c89005782d1821501b2b4178854000d95e421401b20a12c31406cae84b115000364e82d90000c95e0a14
  | 5, 2 => 0x1b32d58231406c8284f0c501b20bc6085406caf3a0a1501b33d78285406cd35de215015e0b45e854000ae84b00401b34d76c594000d8d8b0c4015e6416cd1406caad958c50162bc16c85405faf05b34501a6bc14201405782ad0805
  | 5, 3 => 0x1b315782d9406cbf05e365015e0b442594000828460a401b35578285406c8284602501b2bcc826d406caf05b11501b2bc1425d40578301a21501b2fd799054057a705a21501b2bc14221406ccd5e0a1501b2bd56ca1406faf05e215
  | 5, 4 => 0x1b2bca8285406caf05e21501ce0b642314057ab05080501b27416cad406ccb0508c501a6bc16cd1406cae84b0c501b2ac16c31405782d9a2b501b2d578285406c82d108c500020b66831006ccb5ea96501b2ba13c594073af05e215
  | 5, 5 => 0x1cebb64259405782c10805015e9416cc1406c82d908c501b2bd57885406caee9096501b32d74259406cb95e0a1501b2dd78285405782d1521501b6bc17885406caf55b16501b2bb44259406cae84b0e501b20a140314000aed9a164
  | 5, 6 => 0x1b2bc782d94000af05b0a401b2bc14205406caf460b6501b6bb6425940579905b00501b2bc88285406c82846085015e0b63601406caed90965017ebc16c01405782d108c501b2bb66059406cae85016501b60b64231406caf320ab5
  | 5, 7 => 0x1babc160854000b15e0a14015e0a12c01406c82f108c501b2bc14219405782d9a30500036577c850000d95e436401b20b62c31406caed8b11501b32578285406cd35e6215000325782d90000c75eac14015e0b44485406caf0508a5
  | 5, 8 => 0x1b2bc17e854057aad9580501b2fd782c1406caf05da1501b2fd77c854073af320a1501b2bbc42594073af0509b501b2f578285405782d9121501cefd782854000c75e0a1401b2d5742594000af320b4401b2bc14235406cbf5eac15
  | 5, 9 => 0x15e0a11801406c82d8602501b2abc6cc14074bf5e0a150196bd5820140578284f005015e9c16cd1406daf320a1501b6fd78285406caf1e0bc501cebd582ad406cd35d5a1501b2bcc82854000d95e841401b1b212c31406cbf5e0a15
  | 5, 10 => 0x1b20a11819406ccb05b0c501cf4d78285406caed8b0c501b32d7aaf14073af055a1501b2bc1424d406caf05095500039c14231006caed8f16501b2bcb8285405782f1a21501b20a11829405782d9a16500020b61829006cd55e0b65
  | 5, 11 => 0x1b2bc16685406ccb5db16501b2dd782d94000db0508c40002bd28285006cd35e0a1501b2bb62c39406c82d900c501b2bc156854000e75d096401b2bca82d94000d90508c401b2bc14a8540416cd108c50196bc14201406cbb5e0a15
  | 5, 12 => 0x1b2bc882d94000d95e3c1401b20b618214000af560b4401b26414231406c8284d8c5015e0b668314000db5d096401b2fc14231406caed90165015e0a118294000d95d0964015db344259406dd35e0a1501b2bd578d9406daf055a15
  | 5, 13 => 0x364e8285006cc75eac1501b2bc152854000af05a214015e0b66a854057ab4a0ab501b2fd78279406caf120a1501b2bcc4259406cab0558c501b2ba136594064af05a21501b2bc16c054073af560a1501b2fd74259406caf05f215
  | 5, 14 => 0x1b2bcc82d1406cd30508c501b2ba12c4d405782f1080501b2ba12c554064af05b21501b20ab4231406caf260a150002bc14485006c829508c501b2bc14269406caf05b06501cebc160854000d95df364015e0b64229406cd35e6365
  | 5, 15 => 0x1b34d74259406caead096501b2fd77cd940416c84600501b6bc160854073af320b6500036212c3100579905a21501cebc16c6d406cbd5e0b6501b31d782854073bf5e0b6501b2bc16085405faf05a21500031d782d9006ccb5e6415
  | 5, 16 => 0x1b22414231406caf050915015e0b63c01406caf057a1501b6bcc82d9406cab3a0ab5015db212c01406cad0508c501b6fd782d94057ab05a2b501b34d76cad406caf320b6501b3157ab05406cbf5e0b6501b2bc15085406caf320a05
  | 5, 17 => 0x1b20b6181940416c8460a501a6bc16885406cd15e0a1501b2ac14231405782d15a1501b2bd38285406caf2e0b6500020b44231006caf590965015e0bc6cd1406cc55e0a1501b2fc178854073af05096501b2bc156394074bf5e0b65
  | 5, 18 => 0x1b2fc16c31406caf05521501cf2d7ab054073af0509e5015eb416885406c82e108c501b2bc16ccd406caf4a0a1501b20b042314000af4a0b6401b2bd542594000aed1096401cebd56cad406daf05096501b2bc14259406cbb5e0b65
  | 5, 19 => 0x579905080501b2bc5828540578284d805017ebc14201406c9905b0c501b34c17885406c82d8d8c501cebc14231406caec10965
  | 6, 0 => 0x1b20b64231406caf05e21501b2bc16c597657ab05b2b6d95e6416c85b65faf05b21601b6bc16c85406caf05b21501b2bc16cc1406caf050a0501cebc16c85406ccb5e0a1501b2bd582d9406caf05a2150002bc16cd1006caf0508c5
  | 6, 1 => 0x1b2bc1426d406cbf5e0a15d95e0b660858000db5e0a1401b2bc16c814000d95e0a14015e0b668857657ab05b30601b32d782d94000e75e0a14d95eb416c85806caf05b0c501b2bc16c79406caed90965d9a6bc16c85b65782d95a16
  | 6, 2 => 0x1b2bc16085765782d9a21601b2bd58285765782d908c60002bc16885006caf5a0a15015e0b642014000d95d0964d95e0b64259806cd35e0a1501b2bc1568576578301b21600036414231006caf05e36501b2bd582ad406caf320a15
  | 6, 3 => 0x1b32d7ab05406caf0509e500036576c59006caf55b2b5d95e0bc6c858000af05080401b34d782d9406caf05b2b500036416c31006caf05096501b2bc18085406caf320b6501b2bc16c6d406cbf5e0b65
  | 7, 0 => 0x365782d9006caf050a6caf05b215
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x202aaaa00000000020202020000000000aaaaaa0000000000aa00aa0000000000aa00220000000000aa00000000000000a800a80000000000a000a000000000008a008a00000000008800880000000000880000000000000022aaaa00000000002200aa000000000022002200000000000a000a000000000000aaaa00000000
  | 1 => 0x2200aaaa0000000022002200000000002020aaaa000000002020a8a80000000020202020000000000aaa0aaa000000000aaa0000000000000a8a0a8a000000000a0aaaaa000000000a0a0a0a000000000a0a0000000000000a020a02000000000a000a0000000000080a080a00000000080808080000000002aa02aa00000000
  | 2 => 0x8800000000000000828282820000000080a080a000000000808a808a000000008080808000000000808000000000000080008000000000002a2a2a2a000000002a0a2a0a00000000282828280000000022aa22aa0000000022aa22220000000022aa0000000000002222aaaa0000000022222222000000002222000000000000
  | 3 => 0xa080a08000000000a020a02000000000a000aaaa00000000a000a00000000000a0000000000000008a8a8a8a000000008a8a00000000000088aa88aa0000000088aa00000000000088888888000000008888880000000000888800000000000088808880000000008800aaaa0000000088008888000000008800880000000000
  | 4 => 0xa888a00000000000a800a80000000000a800a00000000000a2a2a2a200000000a2a2a0a000000000a2a2222200000000a2a2000000000000a2a0a2a000000000a222a22200000000a222222200000000a200a20000000000a0aaa0aa00000000a0aa000000000000a0a8a0a800000000a0a0a0a000000000a0a0000000000000
  | 5 => 0xaa22aa2200000000aa22aa0000000000aa22222200000000aa22000000000000aa20aa2000000000aa0aaa0a00000000aa02aa0200000000aa00aaaa00000000aa00aa0000000000aa00000000000000a8a8a8a800000000a8a8a80000000000a8a8a0a000000000a8a8000000000000a8a0a8a000000000a888a88800000000
  | 6 => 0xaaaaa00000000000aaaa880000000000aaaa222200000000aaaa000000000000aaa8aa0000000000aaa2aaa200000000aaa0aaa000000000aaa0aa0000000000aaa0a0a000000000aaa0000000000000aa88aa8800000000aa88aa0000000000aa88000000000000aa80aa8000000000aa80aa0000000000aa22aaaa00000000
  | 7 => 0xaaaaaa2200000000aaaaaa0000000000aaaaa80000000000aaaaa22200000000aaaaa02000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xdcfde96d9b7c77a000000000000000deffedefbbfd7fecebee5eaabed6fc0286848aa2a9294020204822081084cebee5eaabed6fc8e8ea5aaa3a92f4cc3861600944468cc3861600944468000000000000000deffedefbbfd7fecebee5eaabed6fc0286848aa2a9294403040400844408dcfde96d9b7c77a
  | 1 => 0xdcfde96d9b7c77a000000000000000deffedefbbfd7fedeffedefbbfd7fe0286848aa2a9294fffffffffffffff230216926483885fd797b755d56d6bfdfdfb7ddf7ef7b71715a555c56d0b21001210440280131411a15541290331411a15541290371715a555c56d0b71715a555c56d0bcebee5eaabed6fc
  | 2 => 0x2100121044028018c08212001000608e8ea5aaa3a92f4cc38616009444688c082120010006000000000000000000000000000000073f7dedffefff9f71715a555c56d0b73f7dedffefff9fcebee5eaabed6fc0286848aa2a9294020204822081084deffedefbbfd7fe0286848aa2a9294020204822081084
  | 3 => 0x8c08212001000600286848aa2a9294dcfde96d9b7c77a000000000000000000000000000000fd797b755d56d6b210012104402801fffffffffffffff230216926483885fd797b755d56d6b31411a155412903210012104402801bd493b355512963fdfdfb7ddf7ef7bfd797b755d56d6b31411a155412903
  | 4 => 0x21001210440280131411a1554129032100121044028018e8ea5aaa3a92f48e8ea5aaa3a92f40286848aa2a92940202048220810848e8ea5aaa3a92f40286848aa2a92940286848aa2a9294000000000000000cebee5eaabed6fc020204822081084cebee5eaabed6fc8e8ea5aaa3a92f4020204822081084
  | 5 => 0x33c79e9ff6bbb9733431e9774939872386969ae6aba9523021692648388533c79e9ff6bbb9771715a555c56d0b31411a155412903fdfdfb7ddf7ef7b31411a155412903210012104402801fffffffffffffff33431e977493987af8eb7bae7abaf5230216926483885bfcfbfbff7bbbf7fd797b755d56d6b
  | 6 => 0x23021692648388533431e9774939872386969ae6aba9523021692648388533431e977493987bfcfbfbff7bbbf7bfcfbfbff7bbbf733431e977493987af8eb7bae7abaf5230216926483885fd797b755d56d6b31411a155412903210012104402801bd493b35551296331411a155412903fffffffffffffff
  | 7 => 0x33c79e9ff6bbb9733431e97749398733431e9774939872386969ae6aba952386969ae6aba95
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbfb23eeed84b752bea03ecc88037003f173f6bfc6df7e34053d492425e2c34053d492425e2c14051149242582c00050101242482c00010000042402434053d492425e2c00050101242482c00050101242482c3f123e6ad84975234003c48000160034003c48000160034043d492001e082b122e22d848752
  | 1 => 0xebfa2eb6da4a7d2cbf802b69a021906b5a2e32da487d2415a003252480d2415800321200090bea53fcdac27f2c94a511cd242782cbea53fcdac27f2cbfb63feff84bf5abea43fcda803f0894a411cd2003808bea03ecc88037008aa00284880210034043d492001e08000401012000808bea53fcdac27f2c
  | 2 => 0xc0000190001bea3fecccdff7670003c00045fc0673407fd4965fde6f0003c00045fc0670001c00005b40250002c00041d8043fffc3fffba03f98fffc3fffba03f98415c01333200898fffd3fffbe27fbcfffd3fffbe27fbcd4ed11dd26278acfffa3efeda4b7d2fff83efe9a03790d4e810dc0203080
  | 3 => 0x415bc03257fc0f7415ac03253d80d36b5aee32dbd87d3415ac03253d80d34048c0100390081bea7ffcdedfff6f94a5d1cd25b782d3407fd4965fde6f1405d14925b582d0007c10165fc86f0007c10165fc86f0005c10125b482d0003c00045fc0672b12ee22d9d87530002c00041d80430002c00041d8043
  | 4 => 0x415fc13377fc8ff415ac03253d80d3415ac03253d80d3fffbfefedfff7f7d5fbd0fe57ff0f7fff9fefe9fb77b5d4e9d0dc07b70a5cbfbc2b6dffe1f7fffafefedbdb7d3fff8fefe9b93791cbfac2b6dbda1d3755ffd7b77fdeff544dd15927b58ad415fc13377fc8ff415bc03257fc0f74049c01007b40a5
  | 5 => 0xfffafefedbdb7d3dffad2fedbdb1d3fff8fefe9b93791d4e8d0dc0393081cbfac2b6dbda1d3fffefffffbdbfdbfffafefedbdb7d3ebfaeeb6dbda7d3cbfac2b6dbda1d3c0e8c0940392081415fc13377fc8ff415fc13377fc8ff415fc13377fc8ff404dc11127b48ad415bc03257fc0f7415fc13377fc8ff
  | 6 => 0xd5ffd1ff77ff8ffd4efd1dd67ff8effffdffffbfb7fbdd4edd1dd27b78adcbffc3b7fffe9fffffbfefedfff7f7cbfbc2b6dffe1f7cbfbc2b6dffe1f7c1fbc0b657fe0f7c0e9c09407b60a5cbffc3b7fffe9ffcbffc3b7fffe9ffc0edc19527b68adcbfbc2b6dffe1f7cbfbc2b6dffe1f7fffafefedbdb7d3
  | 7 => 0xfffffffffffffffdfffd3ffffff9ffd5ffd1ff77ff8fffffffffffffffffd5ffd1ff77ff8ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2041400081040001841400061040001441400051040001041400041040000841400021040000001400000040000000c0000002000000040000000
  | 1 => 0x6008814180220400234414008c10500130414004910500124410004810500120410000e10500034414000c10500028414000a104000244140009104
  | 2 => 0x12030814408d20510038814380a2050e01881438022050d12081030492040c02881430062050c01481430022050a01881428062040a0088142802204
  | 3 => 0xd1008817400a205d0024817400520591038816440c20590014816340a2058d01881634042048d0088163005204
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 117 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 21 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 117 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 117 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 117 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 117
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
  | 4 => 150
  | 5 => 339
  | 6 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6f0633896ed87ddb6be93c126a42484069404f18656e781063e9760262aa5d1462634c71620a96b76086fc8c5f9682895c771dcf5a85d4875a2e2a4e5927652d5705e53456e55278564ef79255d2e0c055cd51174cdf887f49306d4144612f2b4385730141c507b94103fbe13f9a307e3e9c78913e62a93e3b329b0b3a2fcebe389ccf7834b18cf533050a06311a2ae830e5ac2e2edc2ae8281c667d23f3875f2259dc892142a246213e2d621d95f1401b8162b31b24f3e71b096903165589d913daa58c133f5b6b1319af1212a2ffa00f3125d90e55c3c90db77c500c76e47e0b45e3560af782a807279f5302fa48f0023479cf017232fb0151a03f00531003
  | 4, 1 => 0xe49c1c85df865864dd6e69fbd8ed35e0d768fcfecbfec2dbcaa8b2a1ca4d337ac9c04c9fc78934ffc74eb3a5c499e5c2c46c3014c0466e3dbfd5fa79bf486de0bed40151bde7f31bbd0f4d67bce7b560bb5fdca6baa2fea2ba969090b823ca17b61aaec5b5b2311db402c05cb3b9b8eeb33b2090b03317f0af595edfae6cb6b8ad780460acc56dacaabf5dcaa96eb5a0a67035cba54a7467a35a80b1a03d893a9fd6ba419e9695689919253a9871dd289755f63194db49b493adf1df905f144a8d551fa18aa344ba89f2a62b8898bc3f86addd2186795e6785e2c76e7fbaa1317d73d4057a54244178c0518176d1df9b766b10a27264271572237f1471f582c6
  | 4, 2 => 0xfe8662c2fa936c30fa87ddc0f8ee32eaf74bd646f5e59b5af56a6c7af451b7a2f42a47a1f39cbb08f32b2a40f23037a9f12dd0fff0ec5cc3ee71bb7eee058f61ece9e03aece9a86aea6efbede941a418e8570d84e83faaf0
  | 5, 0 => 0x23ea90922373dee022f95684222581822207d57520c9d77220ae260a2015febe1eddf77a1e71ac8e1e66e73d1e44a3df1d43ea2c1c2b69b41c1c48f81be82ce21b94796b1b66c3bd1a1a0c31193e0ad01901ed0917585daf15d379e715a8ecee1586ba6114cc13be1409e11013f1403313c38a8513889e7812e06ae9126d05941170b00f10ece1c510613da3105ec07d0f3125d90f2d54ea0e01eeda0d9d11fb0cacc4c60c9173060c0376ef0be4df8a0b45e3560afd54050abc568b0a93278c0950997e0816625d06d334ae068a5b49064fbe78050fcdff04de276004a64a8d04818f330446a3260407304203de257e02f1791202dd3d7400f62c80001a3c17
  | 5, 1 => 0x5a9d3dc75a39fcc65971d7b75951971d58c83b1e5679ceaa564ef79255ab50875576117d549424e554446f17540e8ffd53e599fb52bb3465507ccbf64ff84f364fe8c6934f7e81d54f34b23c4f0cef6a4eca4e1b4eb17af04dccdb6f4c93e4464bbac5c94b5248214a733d3e47dd562d47c725b547bdae7e475f7c3b471bbfe84500230a43e473e343e43c134385b5d042e27abb427d9273417bf9f041698f9640338c2f3f4160c83f0a60f63d49f6333c422e1f3b159ccb3a7d757f38860aea36bb30263680ec0d346e893f3459653e311a2ae830c229cb2ff604e82fe5ed7e2ee06cb42d862f892d2e21d82cff07892985e5b6296cb28e28cc95df24dac050
  | 5, 2 => 0x8cd8a9da8cb634728bac209e8abe585789709639883f3acd86ec040b85799fb784622deb80303624800620777febb9e77f8e133a7f38913f7ee1bb1c7de95c9f7d3e13567b55d65b7b27ce9e7a6e728979b0351e78f618667838c10b76d1df9b766b10a2759e28966f5513826f277e146f0633896e6949906d501d826cec0fe86cda58126be93c126be5d34c6be2dce26a5fc5f76a42484069573cbe69499ee268b3d30967fb8e0867046248662bb98265f4efdc6599f0ab64c4d81264c10723643a3aa663e98c856330c43462c8468c624076ff6225253f61f1b48960c057dd6086fc8c6026d9c55dbe3a6d5d8c26675cc517245c66e6e75be370b15b05bb6f
  | 5, 3 => 0xc36e3ad0c2e3cfbbc232c7c5c14fe225c10a819abfd5fa79bf08e9cabd4fd3f7bd3227eabd250d79bc978b8cbbbf6bbbbbb80df9bb405133b9cdecdfb86e3ca1b85bf8c5b7819035b6540a16b61aaec5b50d7c26b402c05cb371b178b2f0cc73b258c95db030f000af4a7527aee54956ae737e09ad897facad498b3babe2a9cbab3f02c0aa8689deaa27d71ea7f16c8ca7a877e6a3f5dacda35c48dda0e5fa5aa0cb3e2a9feb82269f2888639e3620d89e06c5e09d0b33959cc1a42b9caf72219b9d0be59a493d049a02913199fff5a998eb1078982e49d39803cd2397efcd3696b1790a9694c4279450d3e2932be1ed90a986d48f8243a08f545cc08cfe1ceb
  | 5, 4 => 0xf17166d1f130be1ef0859cdfef93a7e2ef6c70d1ee058f61edc1fc0ced50c97dece9e03aecad7b88ec452b43ebd5dd5debc1b196ea9fd9f6ea6efbedea1bb646e9e4861be941a418e9015bf5e7be36bbe7b643fae7689f1de581ea92e5727a0ee41bccd4e2f258b1e2f22fd4e20665e2e1ad222de1326d39e1277dede0ed39d4e0cfd7e1e0520a90df865864dec5b305dcdd5b17db6fd318d9f5e024d94cba7bd9370cfdd57f6c20d338e3a6d2298f94d0bb80d7ce56de59ce1f4c6dcde02ca7cdcc7344cd65a44bcc5f73c4cbfec2dbcb31dacfcb1f7b8aca0abf29c8ddfa55c8d33504c7e17daec7802f15c697b77bc6547aa9c600c732c499e5c2c3aa5897
  | 5, 5 => 0xffeb5998ffe25f44feb0bcdefd851ec5fd6ac974fd27822cfa87ddc0fa55145af9eacf9cf9898d06f8effb16f8ee32eaf791395cf5695e74f4df8b05f4bc3a9cf42a47a1f39a7819f29ee5ce
  | 6, 0 => 0xf6e615cfef96436ae2e78f6ad3a59418ca59ff9bc600c732c499e5c2c22ef6d6bfd5fa79b7819035b61aaec5b2ecfb84b2e401309a0291319978261c85799fb77902691e6b6fde8d6a833221624076ff4d04331d43e473e3427d927338860aea2fe5ed7e2e29708a1b94796b0d15426e001a3c17
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xec0b0719e001d84c40ea0080b8c180052300781a2618619282778619e8208837a300006088102f180d4650610378678c
  | 4, 1 => 0x83448618418001203be42146dc2180181c807641000c10300037809427a281f32001e87009e80cb44ea018a12b180a60
  | 4, 2 => 0xa4018c80248035e18a0c3012ab8cd3312
  | 5, 0 => 0x3041011800013801061c01861103c44865c63001800060c218100e1802c61800815041a018000200110000a00018405c
  | 5, 1 => 0x204c118600610008c04030005218600808010218000048628219600c00c00418035b11230018c08600e180486006
  | 5, 2 => 0x1814865c605500164019708208600408378c186642188806312006007001002106006111797180500480192052000010
  | 5, 3 => 0x81218604538100c08418130000601d0c448a0001920061841061061801801860060003801811860c00d718c018286180
  | 5, 4 => 0x64420681200619a19e24030001308119000618664808c1a018448049200018000601e046306184117000180040186106
  | 5, 5 => 0x610a78678000430008600d000
  | 6, 0 => 0x6106280184005184000184106006106184106004104
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_199 roots_199 4 s ws hint
  | 1 => checkCutEntry dom_235 roots_235 4 s ws hint
  | 2 => checkCutEntry dom_292 roots_292 4 s ws hint
  | 3 => checkCutEntry dom_317 roots_317 4 s ws hint
  | 4 => checkCutEntry dom_324 roots_324 6 s ws hint
  | 5 => checkCutEntry dom_333 roots_333 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_334 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_199 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_235 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_292 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_317 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_324 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_333 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_334 goalM u ys) : RunD dom_334 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_334 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
private theorem z4_144 : ∀ i, 144 ≤ i → i < 168 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_168 : ∀ i, 168 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 168 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 176 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72)) (range_split (range_split z4_96 z4_120) (range_split z4_144 z4_168)))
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
private theorem z5_312 : ∀ i, 312 ≤ i → i < 313 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 312 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 313 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144))) (range_split (range_split z5_168 (range_split z5_192 z5_216)) (range_split (range_split z5_240 z5_264) (range_split z5_288 z5_312))))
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
def RootG (s : Nat) := ((roots_334.map (· &&& dom_334)).sublists.all
  (rootCheck dom_334 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_334 roots_334 goal_334 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_334

theorem low_334 : Lower dom_334 roots_334 goal_334 8 := S_334.noCircuit

def dom_434 : Nat := 0xc0c0c0c00000000
def goal_434 : Nat := 0x40c040400000000
def roots_434 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_434
def pairsG : List (Nat × Nat) := [(35, 51), (43, 42), (59, 51), (35, 34), (59, 58), (35, 50), (35, 42), (43, 51), (43, 58), (59, 50), (59, 42), (43, 34), (35, 58), (43, 50), (59, 34)]
def r1sG : List Nat := [0x23, 0x2b, 0x3b, 0x23, 0x3b, 0x23, 0x23, 0x2b, 0x2b, 0x3b, 0x3b, 0x2b, 0x23, 0x2b, 0x3b]
def r2sG : List Nat := [0x33, 0x2a, 0x33, 0x22, 0x3a, 0x32, 0x2a, 0x33, 0x3a, 0x32, 0x2a, 0x22, 0x3a, 0x32, 0x22]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x232323222222, 0x2b2b2b222222, 0x3b3b3b222222]
def goalM : Nat := goal_434 &&& dom_434
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9cc900fc
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c000000000000c000c0000000000808080800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x118537cb7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xced4aa90085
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_434 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_434 goalM u ys) : RunD dom_434 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_434 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_434.map (· &&& dom_434)).sublists.all
  (rootCheck dom_434 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_434 roots_434 goal_434 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_434

theorem low_434 : Lower dom_434 roots_434 goal_434 4 := S_434.noCircuit

def dom_495 : Nat := 0xcc0000000000
def goal_495 : Nat := 0x840000000000
def roots_495 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_495
def pairsG : List (Nat × Nat) := [(43, 47), (46, 47), (43, 42), (46, 42)]
def r1sG : List Nat := [0x2b, 0x2e, 0x2b, 0x2e]
def r2sG : List Nat := [0x2f, 0x2f, 0x2a, 0x2a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2b2b2b2a2a2a, 0x2e2e2e2a2a2a]
def goalM : Nat := goal_495 &&& dom_495
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf54ef5c055b366ec1d489483
  | 3, 0 => 0xb67c908855b366ec1d489483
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
  | 0 => 0xc000000000008800000000004400000000000c0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_495 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_495 == dom_495) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_495 goalM u ys) : RunD dom_495 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_495 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_495.map (· &&& dom_495)).sublists.all
  (rootCheck dom_495 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_495 roots_495 goal_495 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_495

theorem low_495 : Lower dom_495 roots_495 goal_495 4 := S_495.noCircuit

def dom_505 : Nat := 0xcc00cc0000000000
def goal_505 : Nat := 0xc400840000000000
def roots_505 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_505 : Lower dom_505 roots_505 goal_505 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00000000000000, 46, 62)] (by decide +kernel) (by decide +kernel) low_495

def dom_513 : Nat := 0xcccc00000000
def goal_513 : Nat := 0x840400000000
def roots_513 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_513 : Lower dom_513 roots_513 goal_513 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc0000000000, 39, 47)] (by decide +kernel) (by decide +kernel) low_495

def dom_526 : Nat := 0xcccccccc00000000
def goal_526 : Nat := 0xc4cc840400000000
def roots_526 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_526 : Lower dom_526 roots_526 goal_526 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc0000000000, 39, 47)] (by decide +kernel) (by decide +kernel) low_505

def dom_527 : Nat := 0xcccccccc00000000
def goal_527 : Nat := 0xc4cc840400000000
def roots_527 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_527
def pairsG : List (Nat × Nat) := [(59, 63), (43, 47), (46, 62), (35, 51), (39, 55), (38, 54), (39, 47), (46, 47), (38, 34), (43, 42), (59, 51), (35, 34), (46, 42), (59, 58), (35, 55), (43, 63), (35, 47), (38, 62), (46, 63), (38, 55), (39, 63), (38, 47), (59, 55), (35, 50), (59, 47), (35, 42), (43, 51), (46, 58), (46, 54), (38, 50), (39, 54), (38, 42), (43, 58), (39, 51), (59, 62), (46, 34), (59, 50), (39, 34), (59, 42), (43, 34), (35, 63), (38, 63), (43, 55), (35, 54), (38, 58), (39, 62), (46, 55), (38, 51), (35, 58), (43, 62), (43, 50), (59, 54), (39, 50), (46, 50), (39, 42), (59, 34), (35, 62), (43, 54), (39, 58), (46, 51)]
def r1sG : List Nat := [0x3b, 0x2b, 0x2e, 0x23, 0x27, 0x26, 0x27, 0x2e, 0x26, 0x2b, 0x3b, 0x23, 0x2e, 0x3b, 0x23, 0x2b, 0x23, 0x26, 0x2e, 0x26, 0x27, 0x26, 0x3b, 0x23, 0x3b, 0x23, 0x2b, 0x2e, 0x2e, 0x26, 0x27, 0x26, 0x2b, 0x27, 0x3b, 0x2e, 0x3b, 0x27, 0x3b, 0x2b, 0x23, 0x26, 0x2b, 0x23, 0x26, 0x27, 0x2e, 0x26, 0x23, 0x2b, 0x2b, 0x3b, 0x27, 0x2e, 0x27, 0x3b, 0x23, 0x2b, 0x27, 0x2e]
def r2sG : List Nat := [0x3f, 0x2f, 0x3e, 0x33, 0x37, 0x36, 0x2f, 0x2f, 0x22, 0x2a, 0x33, 0x22, 0x2a, 0x3a, 0x37, 0x3f, 0x2f, 0x3e, 0x3f, 0x37, 0x3f, 0x2f, 0x37, 0x32, 0x2f, 0x2a, 0x33, 0x3a, 0x36, 0x32, 0x36, 0x2a, 0x3a, 0x33, 0x3e, 0x22, 0x32, 0x22, 0x2a, 0x22, 0x3f, 0x3f, 0x37, 0x36, 0x3a, 0x3e, 0x37, 0x33, 0x3a, 0x3e, 0x32, 0x36, 0x32, 0x32, 0x2a, 0x22, 0x3e, 0x36, 0x3a, 0x33]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x232323222222, 0x262626222222, 0x272727222222]
def goalM : Nat := goal_527 &&& dom_527
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 164
  | 5 => 329
  | 6 => 68
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc899a6d7
  | 3, 0 => 0xd5aa6fe6b9b39561ac4fab2d6215bd595f7e45453582cbd31a8cdd4e
  | 4, 0 => 0x58daae8657fdf97057d1914356e236635651b601563d6f2355fd76de5489c5b051fb83275196d9ef5169102e509833cf4f905ba14ec20cbc4e096b2f4ca36b7f4ca0ba114aaa60a7482538ed4815eca64630ed834334499b4290f259419e664d3f5ce0333e8323b03e2be3033cfa840338e71c5a37cb6ce53686ad0e35e1e5ce319ff9d2306ce047301c236d300381d52fe418262d5d64332d0623862a4ed75229ebea22283ef2b22603d880258617f422d50e1d2067a6731f1602181b866984188b9305169d3861129753fb12035d691111c7631091bafe0dbb9c210d01dade0d00e5a50caa9a310c4fcf020869d44007e3695d07087be1025cc24d01cb2c25
  | 4, 1 => 0xbb65d2dfba42eecdb9e53f08b8fdb53db8d2ede9b79158c0b6aaffc1b532f2bfb446979fb3a1d05fb2dd5aa0afdfc6e5ae58facdac2bff91a868cb2ca76f5cb8a731241ea6791cbaa320d822a109c99f9dfdeb6c9d6999b798776494964b7d96936bd1e891cde12b8e4d60678ac1c56f8a6a84c28a49506f89e11d3d8797ba6287979f5886dbd4c184c5c5a38483640e82dda2218144e2bc7c9a586f7c3261337aa3ff0579fab8a278eacac0780f8b04773785c0767f7e5c7588ddca738e6ccd732739c4728272846f567e916ee2775a6e7cc20e6e2581616e044d0e6d6ffb59695e508d6880c24266804b6c65c53c71646cdd1d6038ae875fd307305a4875b0
  | 4, 2 => 0xffea79c8fd3e50ccfb3bd7adfae49700f9f24bc4f658cf51f4992664f3f78dd3f33b6835f185f945f0911b6aecdc2119eb9e65fceb8ccb26e8cc8c47e88c3bfde7457e79e61389b9e52c911de44035fdd9d862cbd9cb1fffd8086041d768fb16d3a9259dc954e904c87102f2c82a1b17c81e783dc5e5237ec49f8806c3fdef75c18c5ae7c0977d0cc025b4efbba4c79e
  | 5, 0 => 0x358660aa344e382534126ea4340cba1a32ae7477322ddcb73153d05630fd46c5309f7a892f18d7592eede4202d5d64332d0623862b5b24b12a175c1029f4813529a1126e2927a577283ef2b2282153d32584147024783d922420fce5234d7f4222e0e89e2126d65b1f751c131e7c3dc61e3702731ddfc1c61db8cd671c5ff279191890f216374f2514a44f3411a4e2bb10df5710106263381049b2530f49c7ce0dab87910cddb1e70c6007c40c38eaa70af9e2b208e5a5690881306e07f6feab07e3695d07d1ce870784eb7e06c71e2b058cc24c054e15f905118fa8047765c0045499c703da9e5001a99b1e0171947e0103a86700c7477f00a5dc2b002fa478
  | 5, 1 => 0x6ddaa9ad6b2e6e436a14ec5c69bdabaf695e508d67fce62167c105ed66ef6408657bbfb364f67adb640c0d0262566c6462277b155ee7827e5b54c30f5af4ca995ac827115a70e6645a37eecd5a10fa6e599ab0cc5973790e5927c28a575f441356d75c0056227a0e55e454e5557db2ce552c1fbb542aa9cf5289660c524c740d518a852d512074b9511fe1895087ee694fd3de224f0f68634d46afb14d2e028c4c6758e64b57f6174b00b56a4a45999a49a26794494b26e748b1777a463984964630ed8345948053453d3fa64483f613446f8b7e43dd188543c70032419e81193dc3675b3da525ef3d6c26ae3cd750453964b22f38a4f5da37cb6ce537c7678f
  | 5, 2 => 0x9b280ca19a80652a9a0e8aba99b74a0d990d1737990ade8a98a5d28e9877649497f6847f96e9026695755e11952342c494f01939937dd1f691fdf72691711b569092db248aee68f78ac1c56f8a6a84c288bf85ed8758e27186627f6f85a353ee854e6ccd84c5c5a38441e9828283046a81b628ac81956cad81197fe78117d6d87d77dbae7d404e0f7d3daf6b7c7db1e87c60f7447c583f7b7c00fece7b72a4de7a3f37f87a065c92797430f579648e8c78ab15d87894e07a786fcaa77739cdfa758e1eb17536de04751fb1e7747f4202746929dc741b38ca73efae1e73c09e90732739c472c1c4b872827284722958467136f600706fad306e4086886e31ea5a
  | 5, 3 => 0xc6bc9ba9c680d2f5c6470098c5efbfebc5516e17c3777054c31a9892c258a9b2c0b2e555c06269aebf9df3efbdfc2711bc1345bcbbc8f15bbae50b49ba2e914eb8d2ede9b8b9244bb8b58c23b8592bd5b850d3dbb5fd6934b43b87e0b1cc4032b18f0b0bb107ca73afedc748ac51ddd9abfa9d2caa3d0f05aa32d6b4aa002a76a9fffaf0a9ac8c29a95e2ceaa927d441a91f0818a77c0c2ea76edca3a7336c58a626209ea615d8b6a55162f7a4f26c9fa4e38bb6a46de1f4a43c852ca3e6794ca38f389fa375ca3fa320d822a18846aaa14ac624a029ebeba02604209ec807cb9e2b88b89dd4480b9dd20f5e9d3506a49c7090e59c7088c29bce2e339b62bb17
  | 5, 4 => 0xf92e33a3f883f918f8455454f61d662cf26f7ce6f2269544f0ac83b3f023e32bef7b7db5eee297deee3d6415ede62368edbf2f09ec0ce41aebc28fb9ebb5a36deacd0ed1ea282face8cc8c47e852ca33e611ca7ae5f70792e50aa94ce4ece9e7e1c5de90e16e9de3e10168d1e0aa2824e05f061fe007c572dfe765a6df502970dc666966db40949edb004454da2c7512d9a62a87d918a676d8879210d821ff6ed7e9caffd7687b01d6cd7fcdd642a09fd62a4269d60f7714d54b0155d517f14ad4678052d436238ad1cd8b18d181e508d177f620d0cda921d01fa27ecf4219dccd6b4b7ccd5ade22ccd9ef33ccb2fad4caa96f38c9349545c87102f2c713dc56
  | 5, 5 => 0xfd64e9dafd63c5d5fd63ad3dfd0c8528fcd38d91fcac9932fc4cc8d3f972fac4f9328f6f
  | 6, 0 => 0xf78597fff46702cfe91ef294e8f7fe35e6ee7299e358dfb7e3019f0adca76d0fdbe2f750db40949ed517f14acc1a32dec46d6471c1b62233c1288f17c08a3d43b8133194a7336c589ec807cb99f01485990d1737965a81a3960340f695b9345694f0193990ae2d3d8fa90efb8ee4993c85a353ee7799c6707739cdfa742a3103738bdf2f706fad306ece696d691378d964f67adb60b48edf5a350e4455a9b59051c9a9b75051bd7b4c0eb92349a26794494b26e747f1bb2547a02812463984964483f61340760ed238a4f5da283ef2b223714f1c19a8c93619518889191890f218f19c93163fe63815b7fe25148a57b50eb4804705118fa803535f6702bdbaaa
  | 6, 1 => 0xfca40980fc4cc8d3f93b2682f8455454
  | 7, 0 => 0xf78597ff4483f613148a57b5
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 25
  | 3 => 32
  | 4 => 39
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x1ae18d3
  | 3, 0 => 0xa12053d6e8e0d401ae3c33018d4143c30d40d401a233a300e94053
  | 4, 0 => 0x1ae53a508030ce86e9004574bc3a00c3294224018623a38803461747d006168a0e200d76dd1c40145d2f0a8035ba3825006cc2e8fa0074a0e9c401ae8ba388030d538510061b6709200a4e8e074
  | 4, 1 => 0x1b35ba508030ca508d006196d0e200d345d1c400e941c048030db3851006138504a00d739d2f400a0e140e8030d13851006174bc5200c36ce15401861ba3e8030d1385500618ce8e200c33ce144
  | 4, 2 => 0x186cba5e8030ce5e51006b86e94200c335d2f400e941c0e8030c786a1004574703a00c2fdd2840145d2f04802daf281d002f28243a00a2e8e0540186528288030cf7471006b74bcfa00d7a1d284
  | 4, 3 => 0x186f1c288035d194e9003a501c0a00c2bcf944018611c128034615051006174705200c745794401b30a8288030ba5471004a50903a6174a0e0d501868af408030d668710061a670a2007474e094
  | 4, 4 => 0x185d2f3e80346174a1005174701200d1862ba4016ce140e800e14121d0064a2bca200d71dd2f40144e140e8030c35051006b747ce20076e8e0940155d1c0e8028c838510061a284e200d739d1c4
  | 4, 5 => 0x1ae8c37480309f3851006186e94200c744e144018589c2880243a38250061b2e8e200d6bd4144018671c288035df7471004f74703a00c335d1c40185d2f1c801d2f3e75006150507a00c2e8f1c4
  | 4, 6 => 0x185d1c1c801d1f3a710061747ce200df85d284019289c288035c77471006b74bd420094e94074016da1c0e8030ba503d005168703a00b6e8e07400e8e090e80325174bd006138504200c2e97a74
  | 4, 7 => 0x18689c2080325174710061b470a200c2f1d1c401857a8288030ba4e71006182e94200c315794400e979f0e80343a501d006874d94200c345d25401865243e8035a838510061a268a200c341d2f4
  | 4, 8 => 0x1868c128801d295071004e74703a00c341d1c401ae528488030d774a1006b74a0e200c33653a401457a40a8021ba501d006174bc5a00c361d2f40185d2f308034ba5ea10061a2fcba00d7457944
  | 4, 9 => 0xbd4140e8030e082e9006174705a00c361d1c4018653a3e8030ba3861006974a0e200c2a0a0c401ae89c288030cf5e5100615070a200dd861a8400e8e080e8030ca66a100618a70a200747ce074
  | 4, 10 => 0xe97a8048030d138490061b705d200c305d094
  | 5, 0 => 0x1ae8ba388030cf74bd30ca5e904ae174cd41c5a2e97970eb86db45e71406174a0e261a3297a25c31dd2f50bc3651747168ca74903a80c315d1c4c2e97a848b868be747170d19ce97ae1a2d179c5
  | 5, 1 => 0xdd868ba38a01d2f501d3461a30dd2e174bcf895c37dd2838bb30d186e9406194a12261a270a0c5c34663a5eb868ba5e7d77619ee8e2e8c345d285dd868c338bc28ba386d70d194cce2ecc345d285
  | 5, 2 => 0xc2e97a828b865ba66714061a270a261bce979c5d185d2f50b6e8ba381d68ba38243a80c355d1c4c34652f46b85d2f508d75e174a0e2e1a30dd285dd86dba38bbb0ba382570ba38644ad15e70a075
  | 5, 3 => 0xa2e8e170eb863ba507170d17ee97ae1bf44e145c345d2e38bae8ba5ea170d174e0e2e174a121c5c34673a38b868ba6a7175e1a2e97a80c36ce1440184e14129868ca5e5168ba5e643ae1a2cce145
  | 5, 4 => 0xe941c0e986dba5e9170ba5e904a80c345d1c4d9868af28b4652f481d70d18ee97ae1747ce095b6e979c0eb868cc74715d2f38243ae1a2e8f9c501457940e945d2f381d40619ee8e26186e97a85
  | 5, 5 => 0x1868c238985d28467170d180e97ae1a325d1c5e145d1c0ebc28ba6c717561a2e97a80c345a1c4c329d2f12b86dba667170ba66704ad174bc38150186dba388030ba38253461a2bca2e1a2e999c5
  | 5, 6 => 0x16dd2f0e801d2f121d375174703ad17470c875c2e941c28bba8ba6c7170ba5e7042d174cd7875b945d1c0eb85d2f3e7170d14470a2e8c2e941c5018653a509868a4385170d15ea0a280c36da1c4
  | 5, 7 => 0xc2e979412b868c574bd7461b6e97ae8c2e978950144e140e9868af283d70c374a0e280c339d2f4d985d2f12ba30d174bd70d17ee8e2e1a2e8e035d745d2838baf0d1747170d19470a2e1a30d7945
  | 5, 8 => 0xc36dd2438b85d2438254061bce8e261a2e920c5d98689c28b868c3745d70d174ace2e1a31dd1c50185d2f3e985d284c714068c2e94261a2e911c5c2e981c12b868ba4871406cc2e94261b6e97945
  | 5, 9 => 0xc32a2ba48bab0d1747170d16470a280a321d1c4c329d1c12b86dc374bd70c374bc4aeb74bd41c5a2e8e0702bbb0d166bd70d1386ca2e7c345d2f5d18689c28b868ba6e7168c874bd22e1a30dd2f5
  | 5, 10 => 0xc345d2338b868c33851405b74703a0074704874a329d2f0eb45d33381d7461a2e8ca80a2e8e074c34599c2ea030c374a130d174bc7ae1a2a0e145c32dd2838b45d2f481d70d180e8e2e194e94245
  | 5, 11 => 0xc3462ba38b85d1c36257461b6e8e2e8c2e8e095c345d1c28b868bd747170d186e8ca80d6e97a84c344e141ea030ce7471366174704ae1a2e8e045d1868ba38bbf0d174bd70d174e4e2dfa2e8e075
  | 5, 12 => 0xc2e941c12b45d1c0e0d4061747ce261a33dd2f5c35289c28b8b0ba382576e1a2e97ae1a2e941c5c36dd1c28b85d1c282570bd74704ae174a0e075c2e9b2838b970d1385170af5070a2e2c345d1c5
  | 5, 13 => 0xdd868b338bbb0ba5ea173e1a2e8e2e1a270a135c3460ba5eb85d2c50717361a2e97ae1a30dd1c50185d1c109a28ba5e1d745174d97ae1a2e8e065c34659c28b868af28457761a2bd22e1b6e941c5
  | 5, 14 => 0x1857a82894653a381d72e1a2e8e2d186e97875c37dd3338b868ba5eb570d174707ae1b6e97875a2e921c0eb86dba6cbd68ba5ea03ae1b70dd1c5c30dd1c12b86ed1747168ba5e503ae1a3294245
  | 5, 15 => 0xc344e1412b868ba385970db96e8e2e196e8e095c329d2412bbf0d1747170db74d0e2e1a309d1c5c345d2f22b8689c281d70d16c70a2e1a2e9a1c5c36dd2f58b86bd174bd75d174bce2e1a2e97805
  | 5, 16 => 0xc344e1422bbb0d14871765174703ae1a33dd1c501862ba5e9868be74bd76e1a2e8e2f0c2e941c5c2e97a83ebab0d194e97761a2bca2e1a2bcc945c34561c28b85d2f2e25406b74a0e261b744e145
  | 5, 17 => 0xdd867ba5eb868af38517761a30d7ad17470a075dd85d2838b868c1747170d194cd7ae1a270b94501ae8ba5e99b0d1747170ba66bd42d1747038450186d3a389a28ba381d745174d8e280c2e97a84
  | 5, 18 => 0xc33dd2f38b868ba380140615070a25186e8e075a2e8e070cb868ba5a717461a329d2e1b759d1c5c36dd1c0eb85d1c121d70db74d8e2e174d8e095c36d79c28b8579c282568ba50703ae1a2bca0c5
  | 5, 19 => 0xc2e8e1712b4654874914061a2bca200c3460ba4e18689c28b868ca589170d174708ae1a30dd245d785d2f50b868ca74a17761b6e97aeec2e97895c2e979912b86dba587170d7a2e8e2e174b0e095
  | 5, 20 => 0x6174a0f9c50186daf289862ba5e9140615e504a6ec344e145c344e1928b85d2f382570dca270a2ba5ea0e075
  | 6, 0 => 0x30d174710061a2e97a450145d2f381d4000c344e144c345d2f48718000c36dd2f400030ba5e25006ec345d1c501868ba38654061a2e99af50186e5174714000c345d2f401c30d174714000c2e941c4c37e8ba5e718061a3297a45
  | 6, 1 => 0xc34653a5e918061a2e921c501868ba5ea14061a2e9794501a30d174bd406cc345d2f5c3461ba5e718000a2e97874c345d2f50718061bf45d1c5c345d2f38518000c36dd1c400030ba38253461a2e979c601868ca74bd4061a2e999c5
  | 6, 2 => 0x185d2f50714061a30dd1c501868ba507170d174bd61c601868ba385170dba2e979c6c345d2f38258061a2e8e1b501a30d17471406cc345d1c5c345d2f381db0d174d979c600028ba381d0061a329d1c501868c374bd70d196e979c6
  | 6, 3 => 0x1868ba5e714061a2e8e17501bb0d174bd4061a2e9799501868ba58714061b745d1c501868ba38254061a2e8e07501868ba6c714061a2bce14500030ba5ea13761a2e979c601868ba5e5d7861a2e979c601868cb74714061a329d245
  | 6, 4 => 0x186dba5e71406174bce095c345d335e718000c3457944
  | 7, 0 => 0x1868ba5e714061a2e8e200c345d2f4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80808080000000004cc04cc00000000040c040c00000000040404040000000000cc44cc0000000000cc0ccc0000000000cc00cc0000000000880088000000000000cccc000000000000cc00000000000000c8c8000000000000c0c0000000000000888800000000000044cc00000000000044440000000000000c0c00000000
  | 1 => 0x44cc44cc0000000044cc00cc0000000044cc000000000000444444440000000044440000000000004404440400000000440044000000000040cc40cc0000000040404040000000000ccc0ccc000000000c8c0c8c000000000c0c0c0c000000000c0c0000000000000c040c04000000000c000c000000000008080c0c00000000
  | 2 => 0x8888888800000000888888000000000088888080000000008888000000000000888088800000000088808800000000008800cccc000000008800880000000000880080000000000088000000000000008484848400000000808080800000000080008000000000004c4c4c4c000000004c4c0c0c000000004848484800000000
  | 3 => 0xc444c44400000000c400c40000000000c0ccc0cc00000000c0cc00cc00000000c0cc000000000000c0c0c0c000000000c0c0c00000000000c0c0808000000000c0c0404000000000c0c0000000000000c080c08000000000c040c04000000000c000c000000000008c8c8c8c000000008c008c000000000088cc88cc00000000
  | 4 => 0xcc00c00000000000cc00880000000000cc00800000000000cc00440000000000cc00000000000000c8c8c8c800000000c8c8c0c000000000c8c8000000000000c8c0c8c000000000c8c0880000000000c800c80000000000c800c00000000000c4c4c4c400000000c4c4c0c000000000c4c4444400000000c4c0c4c000000000
  | 5 => 0xccc0ccc000000000ccc0cc0000000000ccc0c0c000000000cc88cc8800000000cc44cc4400000000cc44cc0000000000cc44c44400000000cc44c04000000000cc44444400000000cc44000000000000cc40cc4000000000cc0ccc0c00000000cc04cc0400000000cc00cc4400000000cc00cc0000000000cc00c40000000000
  | 6 => 0xccccc4c400000000ccccc0c000000000ccccc00000000000cccc888800000000cccc880000000000cccc808000000000cccc800000000000cccc444400000000cccc440000000000cccc404000000000cccc0c0c00000000cccc0c0000000000cccc040400000000cccc00cc00000000cccc000000000000ccc4cc4400000000
  | 7 => 0xcccccc0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x38f0dd507c1ee0b551bb22e2bb4978101090002814808000000000000000d71fb2afabf59fc757bfa3e6bbcb7a551bb22e2bb4978551292242914858f77ffabfebfdbfea2644891c049286f77ffabfebfdbfec70f22af83e11f47572da34691ca5ad71fb2afabf59fc820d208b82e11a43070d810681ca0a
  | 1 => 0xd71fb2afabf59fc551bb22e2bb4978000000000000000820d208b82e11a4000000000000000820400818041084820400818041084d71fb2afabf59fc820d208b82e11a47dfbff7e7fbef7b7df2df747d1ee5b38f0dd507c1ee0b08800540140240128e04d50540a60328e04d50540a60338f0dd507c1ee0b
  | 2 => 0x7df2df747d1ee5b28e04d50540a6034d82076415024510880054014024016de24f74550a65328e04d50540a603fffffffffffffff28e04d50540a603088005401402401088005401402401450202240100050450202240100050000000000000000bafdfddbfefffaf38f0dd507c1ee0bbafdfddbfefffaf
  | 3 => 0x820d208b82e11a4820400818041084d71fb2afabf59fc551bb22e2bb4978000000000000000c70f22af83e11f4820400818041084450202240100050820d208b82e11a4000000000000000c70602a581410d4820d208b82e11a48204008180410847df2df747d1ee5b28e04d50540a6037dfbff7e7fbef7b
  | 4 => 0x8a8405c1944348528e04d50540a6030880054014024018a8405c19443485088005401402401fffffffffffffffcf8f27ef97e35f5088005401402401efef6fffd7eb7f728e04d50540a603aae44dd1d44b6878a8405c19443485c70f22af83e11f4c70f22af83e11f4820d208b82e11a4c70f22af83e11f4
  | 5 => 0xefef6fffd7eb7f7aae44dd1d44b687cf8f27ef97e35f5fff6dff5fd5fedfaaed6ddbd6eb7a7aae44dd1d44b6878a8d25cb96e35a58a8d25cb96e35a58a8d25cb96e35a5088005401402401aaed6ddbd6eb7a7baf4ddd1fc5fe8faae44dd1d44b687aaed6ddbd6eb7a7aae44dd1d44b6878a8405c19443485
  | 6 => 0xcf8f27ef97e35f5cf8f27ef97e35f58a8405c194434857df2df747d1ee5b28e04d50540a6034d82076415024510880054014024018a8d25cb96e35a58a8405c194434858a8d25cb96e35a538f0dd507c1ee0b28e04d50540a6030880054014024015d9bb76e3fb6d79088005401402401aaed6ddbd6eb7a7
  | 7 => 0xaae44dd1d44b687
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x800800204000408efddcfbfec87f38cf590fbae803f084f510f9aa803b00afcccfaf6c85f38afcccfaf6c85f38abcccba74c84d38800c402044844180c000e883211bc20400040832112c20000000012100c20000000012100c20000000012100c20c000e882001b000c000e882001b000c000e882001b00
  | 1 => 0xffffcfffeca7f3cfbffcbf7cca6d3cf3ffc177cca643c7ff38fdfa823b2473f3815788220245f730fdaa823b0454330458a023204bbeecbe74ca4d3c30a280450020024efddcfbfec87f38cf5d4fbaec87f18cf590fbae803f08c3590132c8024084f510f9aa803b0044110418a0032008c080ea86001f08
  | 2 => 0x800c702057dc4db800c702057dc4db800c702057dc4db800c702045cc4190004700017dc0d30004700017dc0d30c003e883359bc30000300013580c30000300013580c30000300001480014f557f9abfdfbd30004700017dc0d30000300013580c3fffb8fffe823f2cfffb8fffe823f2cb0aa8065402042c
  | 3 => 0x7ff3bfdfbb7bbe754333458b37b2c7bbeefbe75ffcdffbbeefbe74decd3db3eef1674dec43d30a6f04517fc0f730a6f04517fc0f730a6f04517fc0f730a6f04505ec03530a6f04505ec0351026704017fc0d730a2b04513780e71022304013780c7cf5d7fbaffdffdb44113418b35b2c3abccfba75fdcdfb
  | 4 => 0x50333050937a0c750333050937a0c750333050937a0c754333458a16b20550333050816a005b0aef06557fc4ffb0aef06557fc4ffb0aef06545ec43d30a6f04517fc0f730a6f04517fc0f71022304013780c71022304013780c77ff7ffdfbfffbf773f7f1579ffe0f77ff7ffdfadefb3574b7f45db7ff2f7
  | 5 => 0x74b7f45db7ff2f774b7f45db7ff2f770b7f05597fe0f7d43f7478f7ff6df7ff3bfdfbb7bbe777f3b55fbb7b2e77ff3bfdfbb7bbe773f3b1579b7a0e77ff3bfdfa96bb2573f3b157896a02574b3b45db37b2e7df7b3ffafb7bfcf5f733fdabb7bbc75c333ed8b37bbc754333458b37b2c754333458b37b2c7
  | 6 => 0xffffffffffffffff3fff177dffe4fff3fff177dffe4fff3fff177dffe4fff3fff177dffe4fff3fff177dffe4fff3fff177dffe4ffffffffffedeff3df7fff57fedef63df3fff177cdee43dffffffffedeff3df7fff57fedef63dffffffffedeff3dfbfffbf7cdeed3df3fff177cdee43d7ff7ffdfbfffbf7
  | 7 => 0xf7fff57fffff6ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x14206284084881081041020618410308186102042080840c1081000040000600008000080000
  | 1 => 0x12040c70820a104
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 113 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 17 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 113 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 113 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 113 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 113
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
  | 4 => 125
  | 5 => 299
  | 6 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5ac827115a70e66459e77edf59e3dc8656a8f6ae55a9b590552c1fbb54d1a5ae524c740d51f53360518a852d514b445e4d2e028c4c84138a4a011a4449a26794494b26e748f12c6248436e2847dc3aab470d717b4526138944bf5f384483f6133fe8c5af3964b22f373cc40734733ebf33bc8fe530421765303f10292f5b6cfa2ec5432e2e9ab3572bf78bbb2a2e6534234d7f422252d5af2190e6cf208a9cdc1e0fccd11d6ef20c1d34642e1ca9cd2119a8c93619518889193d866a17e29c4d1749a04416b2336816374f2514c5c0da148a57b510a03be41049b2530921247a086b85c60869b16c07d1ce87058bcd21053fc1b905118fa8020a96dd0171947e
  | 4, 1 => 0xfea114f9fd63c5d5fd0c8528f8762610f8455454f61d662cf353e0e4ed8dd87ee9ee94c4e943e80ce7039279e16cf79bdd083c80dcb0fbd3d87035e2d7e9caffd704679fd58d6336d517f14ad2b3587ad26323efd1d18dc7d177f620c6fcf0fec43eb712c0eb3902befb6809bb7e3a86b74be01bb63f0fc2af5fe463aed02d17a9d181a1a80ec1e3a70ac941a630a40ba626209ea4a635a196e9026696afd7e49612df5592a9e3088d25db9085a353ee844aac4c819c23698108238a7c7db1e8791a3316762c8240751fb1e76e4086886aa08b5e67a8908d66ef640866b63986656d0a446372338a60fe0b9d5f550b585efa817c
  | 5, 0 => 0x39b4a82b398179d2391fda1d38276005348764db3455002a32b75908325cce062eb6dfe42ea9324c2b8ecb2f2ad758212a3e506f298993db2979dab0280dd074275f80ac27495ab526ddbda2264d2f8d25eab6872576909e24310b712252d5af21c0df0c2142287420581f1d1e8512071e100e141d02552b1ca26d8b1b5e57b91b07170c1ad66fa61a7f2ef919a8c9361951888918f19c93163fe63815b7fe2515016be414aa2b37148a57b513e16c6313d2f1c8137bb11b12fea53312ea5d7e0fafcf4c0ed62a0a0eb480470c7eb32409263bbf082dc1a7072a645b06f3615b05fb4f5c048dc67d04131bbc032a173202bdbaaa0247ecf201c49e01015a31f8
  | 5, 1 => 0x73959a41737c2be1715127c670acacee70304d8d6fe0ba8c6ece696d6de053b56dd871006d3b68466c76f2876c76ea646c6fc52c6b8e3b6d6ade07796a86c6cc6a801b8d6989146e697b1830691378d9690c2ca665d3006065bf95f861777cf860b48edf60993cc65f279ffd5b3434d45aa1b1255a1c98e457e1129b5646cdeb55a9b59055702efc5554ce6f5518ee4f545f557551bc8a4e51ba7d6a5171a741513bc6d25051bd7b501d69794d44110d4cbe99934c9c0be94c84138a497a9297489b421c47b559c147a0281244fb0a4244a3c995448192e242e3fbdc42c8265a422fb9e8413d57a240760ed23fdc98c13fa96daa3c7626ce3ab7767f3a867d2f
  | 5, 2 => 0xa8286110a75a595fa6def3d3a64bf95ca6490241a5d0409aa4a49c96a44539e2a40087caa3882caba336eda0a2bfc370a293288ba1d3ecbaa1484182a0a64b4c9f487b7e9f3956f69b87d9cb9ad7a5d79aafd0da99e1100f9982b2cc971a3df896c2fd4b96873497964d623a960c586b95cc9ebe95b93456957339449320fa34912ef0b990ae2d3d9068cb508fa455918f213e5b8d962b278d7c67698d0a59078d00cf938c46d36c8b2dd3328a16374288d4b79c88bbedc58857357d87dab0f984fafe06823a8cc58221ff2b8220937380cbcf8c7f99e3e77f8af7097cb837f1792e35e377aef81f7799c67077826dd07760bb01762c824074e9ed5873ecdaee
  | 5, 3 => 0xdebae1e9dca76d0fdc1490a2dbe2f750d97f3628d8ec070bd6d89231d64597bad4cb45edd49e3af4d3fa2628d3e0fff2d381cb09d3308bfed141dfe0cfd70a20cf32f554cae6dc9cc9daae6dc98bd5f2c9795c66c605f6c9c56cd7a2c559ed84c46d6471c34b543fc275de88c243e859c1288f17c0eb3902c08a3d43bfab5915bd8fc985bd03f765bbbc050fb90dc2bfb8ce55fab826722db8133194b6f60017b6f4d43bb6b2bf69b64eb631b6182c1cb58dfe3ab4f49c64b4f34b89b35f4159b3199b32b30800acb2342b23b21b9d89b174ff85b13f891bb125f95db0b089c6b0902743af938245af849567acadceb1ac1af244abfe61b2abe958f2a98597ca
  | 5, 4 => 0xfee82b36febd4186feaf93eefca40980fb952cd1fae07afafaddb9c3f9fae2d7f98ff57df9857450f92e0719f78597fff5538be2f47e9f34f46702cff4275e87f353e0e4f1a2a128ee8b73a9ee166fb6ede75ce7ed89d471ec02ec30e91ef294e8f7fe35e820108be71b19fbe6ef9e75e6ee7299e648548fe5be5fc7e5879c98e3e7ce05e3d9536ae358dfb7e3133990e3019f0ae1392779e11f97bbe0e5b8b2e0c8bd50e0ad6b37dfce7866
  | 6, 0 => 0xe5be5fc7debae1e9cbf33e7fc8b9a011b6f4d43bb35f4159b30800acacadceb1abe958f2a768a4bb912ef0b965bf95f848bad64243afcf292a9b685c20581f1d18d43024
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x7390604402294cf28da52c806008a75a4ce29522314a2288604084f140c3301622000000245281c0
  | 4, 1 => 0x2420aa309a6181ad6ada51b00870000118ae32cab58845400a2300cd02cc21156002c40718a5
  | 5, 0 => 0x30000014032980019866319cb088221004601842114a210045108862940e194a6000a628106018a1
  | 5, 1 => 0x10d021144612d610080f000010006e18402100001942532ca1014610146908c05280cb0882530800
  | 5, 2 => 0x94621984110c0628c65108a048808404430186210129008c2118a01844000c00280004980b10922
  | 5, 3 => 0x1180600cc0294ad300c5280a0418c20010130820295e5308031800300042008c07886f0000318060
  | 5, 4 => 0xc430000008c12015c0708c3014c5180a13180200c45014a610026
  | 6, 0 => 0x2100031086300c6000040
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_199 roots_199 4 s ws hint
  | 1 => checkCutEntry dom_434 roots_434 4 s ws hint
  | 2 => checkCutEntry dom_505 roots_505 5 s ws hint
  | 3 => checkCutEntry dom_513 roots_513 5 s ws hint
  | 4 => checkCutEntry dom_526 roots_526 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_527 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_199 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_434 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_505 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_513 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_526 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_527 goalM u ys) : RunD dom_527 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_527 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_144 : ∀ i, 144 ≤ i → i < 164 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 20 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 164 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split (range_split z4_72 z4_96) (range_split z4_120 z4_144)))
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
private theorem z5_312 : ∀ i, 312 ≤ i → i < 329 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 312 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 329 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144))) (range_split (range_split z5_168 (range_split z5_192 z5_216)) (range_split (range_split z5_240 z5_264) (range_split z5_288 z5_312))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 68 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 20 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 68 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
def RootG (s : Nat) := ((roots_527.map (· &&& dom_527)).sublists.all
  (rootCheck dom_527 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_527 roots_527 goal_527 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_527

theorem low_527 : Lower dom_527 roots_527 goal_527 8 := S_527.noCircuit

def dom_576 : Nat := 0xf0f0f0f00000000
def goal_576 : Nat := 0x70f070700000000
def roots_576 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_576 : Lower dom_576 roots_576 goal_576 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a00000000, 34, 35)] (by decide +kernel) (by decide +kernel) low_235

def dom_650 : Nat := 0xff00ff00000000
def goal_650 : Nat := 0xcf000700000000
def roots_650 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_650 : Lower dom_650 roots_650 goal_650 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00000000, 34, 35)] (by decide +kernel) (by decide +kernel) low_292

def dom_670 : Nat := 0xff00000000000000
def goal_670 : Nat := 0xe700000000000000
def roots_670 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_670
def pairsG : List (Nat × Nat) := [(59, 63), (60, 62), (60, 61), (60, 56), (59, 57), (59, 58), (60, 63), (60, 58), (59, 61), (59, 62), (60, 57), (59, 56)]
def r1sG : List Nat := [0x3b, 0x3c, 0x3c, 0x3c, 0x3b, 0x3b, 0x3c, 0x3c, 0x3b, 0x3b, 0x3c, 0x3b]
def r2sG : List Nat := [0x3f, 0x3e, 0x3d, 0x38, 0x39, 0x3a, 0x3f, 0x3a, 0x3d, 0x3e, 0x39, 0x38]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x3b3b3b383838, 0x3c3c3c383838, 0x3b3b3b393939]
def goalM : Nat := goal_670 &&& dom_670
def NN : Nat → Nat
  | 3 => 19
  | 4 => 28
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf734c51dc4e7f29ba259634b945800638ea747c6840ebadd74f8c73f713e578c6b8d9eef65c77d1d620b2de15c5a75445712a44e56fcf6d6377906bb1d8e087c1bc33dba1b2225780c6b49e8
  | 4, 0 => 0xff33dd16f734c51dd6e699aec4e7f29bb50022af945800638ea747c6892fbd0e7e677e706a95b2ca683ce72464e4fa2d628c2e87602b60835c5a75445440ea684c72a5584bac52ce30acb9062836948320a23fb710fc99670b4be0ca0adcecd6082efecb05e5e78004e495b3027e462e
  | 5, 0 => 0xf734c51d8ea747c60b4be0ca
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xb18476588eca11da903c40c7882ced54198403588076940ed539da05362c479810e3059da823
  | 3, 1 => 0x1682ce0b01d9eb3
  | 4, 0 => 0xb41644b4161402c403b4e0b4b55624d59624cda064b35624dd9624b40c24b4162482cc04b41264bda0b4b40c04b41694
  | 4, 1 => 0xb4160405a0b3b40c34041603b560b4058c23059623dda0b4b41c64b41064b40c44b41684
  | 5, 0 => 0x5a0b3059623b41624
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc800000000000000c000000000000000bb00000000000000b000000000000000aa00000000000000a800000000000000a000000000000000880000000000000077000000000000005500000000000000540000000000000050000000000000004400000000000000330000000000000022000000000000000f00000000000000
  | 1 => 0xfc00000000000000fa00000000000000f500000000000000f400000000000000f300000000000000f000000000000000ee00000000000000ea00000000000000dd00000000000000d500000000000000d000000000000000cc00000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb31000fff4ceb31b31000b314ce4ce4ce4ce0004ce000b31
  | 1 => 0xffffff4ce4ce4ce4ceb31b31fff4ce4ceb31
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x243243d5d145555145145041fbeaaa2a22022a2d1c514cb8
  | 1 => 0x3e7757bef3e7f5f3477f7757aebaeb2432e3
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_670 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_670 == dom_670) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_670 goalM u ys) : RunD dom_670 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_670 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_670.map (· &&& dom_670)).sublists.all
  (rootCheck dom_670 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_670 roots_670 goal_670 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_670

theorem low_670 : Lower dom_670 roots_670 goal_670 6 := S_670.noCircuit

def dom_678 : Nat := 0xff00ff0000000000
def goal_678 : Nat := 0xe700a70000000000
def roots_678 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_678 : Lower dom_678 roots_678 goal_678 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000000000, 46, 62)] (by decide +kernel) (by decide +kernel) low_670

def dom_688 : Nat := 0xffff00000000
def goal_688 : Nat := 0xa70700000000
def roots_688 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_688 : Lower dom_688 roots_688 goal_688 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 33, 35)] (by decide +kernel) (by decide +kernel) low_513

def dom_696 : Nat := 0xffff000000000000
def goal_696 : Nat := 0xe7cf000000000000
def roots_696 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_696 : Lower dom_696 roots_696 goal_696 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa000000000000, 58, 59)] (by decide +kernel) (by decide +kernel) low_324

def dom_701 : Nat := 0xffffffff00000000
def goal_701 : Nat := 0xe7cfa70700000000
def roots_701 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_701 : Lower dom_701 roots_701 goal_701 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000, 34, 35)] (by decide +kernel) (by decide +kernel) low_334

def dom_702 : Nat := 0xffffffff00000000
def goal_702 : Nat := 0xe7cfa70700000000
def roots_702 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_702
def pairsG : List (Nat × Nat) := [(59, 63), (43, 47), (52, 54), (44, 45), (53, 55), (46, 62), (35, 51), (37, 45), (39, 55), (60, 62), (38, 54), (39, 47), (60, 61), (46, 47), (53, 61), (38, 34), (43, 41), (37, 33), (60, 56), (35, 33), (43, 42), (36, 32), (59, 51), (53, 49), (59, 57), (35, 34), (44, 40), (46, 42), (59, 58), (52, 48), (35, 55), (37, 47), (44, 47), (43, 63), (60, 63), (37, 55), (35, 47), (38, 62), (36, 45), (36, 54), (53, 63), (52, 55), (52, 62), (46, 63), (44, 62), (38, 55), (39, 63), (44, 61), (52, 61), (38, 47), (37, 61), (36, 33), (44, 42), (59, 55), (35, 41), (35, 50), (44, 56), (43, 45), (53, 51), (52, 56), (60, 45), (60, 54), (59, 47), (37, 41), (35, 42), (53, 54), (43, 51), (52, 50), (53, 45), (44, 41), (46, 58), (43, 57), (37, 49), (46, 54), (46, 45), (52, 49), (60, 58), (59, 61), (36, 40), (38, 50), (39, 45), (39, 54), (38, 42), (36, 34), (35, 49), (53, 57), (43, 58), (39, 51), (59, 62), (36, 48), (60, 57), (46, 34), (59, 41), (59, 50), (35, 32), (39, 34), (53, 33), (37, 32), (59, 56), (43, 33), (52, 32), (44, 32), (46, 40), (59, 42), (43, 34), (60, 40), (38, 32), (59, 49), (53, 48), (43, 40), (39, 33), (60, 48), (36, 47), (35, 63), (52, 63), (44, 63), (36, 55), (37, 63), (36, 62), (38, 63), (36, 61), (36, 42), (46, 61), (43, 55), (52, 51), (53, 47), (37, 51), (36, 56)]
def r1sG : List Nat := [0x3b, 0x2b, 0x34, 0x2c, 0x35, 0x2e, 0x23, 0x25, 0x27, 0x3c, 0x26, 0x27, 0x3c, 0x2e, 0x35, 0x26, 0x2b, 0x25, 0x3c, 0x23, 0x2b, 0x24, 0x3b, 0x35, 0x3b, 0x23, 0x2c, 0x2e, 0x3b, 0x34, 0x23, 0x25, 0x2c, 0x2b, 0x3c, 0x25, 0x23, 0x26, 0x24, 0x24, 0x35, 0x34, 0x34, 0x2e, 0x2c, 0x26, 0x27, 0x2c, 0x34, 0x26, 0x25, 0x24, 0x2c, 0x3b, 0x23, 0x23, 0x2c, 0x2b, 0x35, 0x34, 0x3c, 0x3c, 0x3b, 0x25, 0x23, 0x35, 0x2b, 0x34, 0x35, 0x2c, 0x2e, 0x2b, 0x25, 0x2e, 0x2e, 0x34, 0x3c, 0x3b, 0x24, 0x26, 0x27, 0x27, 0x26, 0x24, 0x23, 0x35, 0x2b, 0x27, 0x3b, 0x24, 0x3c, 0x2e, 0x3b, 0x3b, 0x23, 0x27, 0x35, 0x25, 0x3b, 0x2b, 0x34, 0x2c, 0x2e, 0x3b, 0x2b, 0x3c, 0x26, 0x3b, 0x35, 0x2b, 0x27, 0x3c, 0x24, 0x23, 0x34, 0x2c, 0x24, 0x25, 0x24, 0x26, 0x24, 0x24, 0x2e, 0x2b, 0x34, 0x35, 0x25, 0x24]
def r2sG : List Nat := [0x3f, 0x2f, 0x36, 0x2d, 0x37, 0x3e, 0x33, 0x2d, 0x37, 0x3e, 0x36, 0x2f, 0x3d, 0x2f, 0x3d, 0x22, 0x29, 0x21, 0x38, 0x21, 0x2a, 0x20, 0x33, 0x31, 0x39, 0x22, 0x28, 0x2a, 0x3a, 0x30, 0x37, 0x2f, 0x2f, 0x3f, 0x3f, 0x37, 0x2f, 0x3e, 0x2d, 0x36, 0x3f, 0x37, 0x3e, 0x3f, 0x3e, 0x37, 0x3f, 0x3d, 0x3d, 0x2f, 0x3d, 0x21, 0x2a, 0x37, 0x29, 0x32, 0x38, 0x2d, 0x33, 0x38, 0x2d, 0x36, 0x2f, 0x29, 0x2a, 0x36, 0x33, 0x32, 0x2d, 0x29, 0x3a, 0x39, 0x31, 0x36, 0x2d, 0x31, 0x3a, 0x3d, 0x28, 0x32, 0x2d, 0x36, 0x2a, 0x22, 0x31, 0x39, 0x3a, 0x33, 0x3e, 0x30, 0x39, 0x22, 0x29, 0x32, 0x20, 0x22, 0x21, 0x20, 0x38, 0x21, 0x20, 0x20, 0x28, 0x2a, 0x22, 0x28, 0x20, 0x31, 0x30, 0x28, 0x21, 0x30, 0x2f, 0x3f, 0x3f, 0x3f, 0x37, 0x3f, 0x3e, 0x3f, 0x3d, 0x2a, 0x3d, 0x37, 0x33, 0x2f, 0x33, 0x38]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x232323202020, 0x242424202020, 0x252525202020]
def goalM : Nat := goal_702 &&& dom_702
def NN : Nat → Nat
  | 5 => 2
  | 6 => 13
  | 7 => 19
  | 8 => 7
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdd2419f0cedc11bd
  | 6, 0 => 0xfd5065e5f986435debf60a37c7257505a32e4e3f645c33f55c2c40ee544aa76a52cd7b8c43ef791b4359f00c3b184e8f11e46593
  | 7, 0 => 0xff93d14ff6a9b7c8f69a2bdcf5fa1a61f355837dd2a30516d129852fbaea240eb7200186a98fc8608ba0f7c584bf332e6e60441f6a8d05666630511861a2ebdf60c80c685e4eb7941be875bd
  | 8, 0 => 0xb433ea05b393d88a95a507ef903cc33f8ec343581f3caa08009e3c06
  | 9, 0 => 0xbe37fa2f
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | 9 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0x1272880aa414405
  | 6, 0 => 0x2307a92568b96a4959eb524a060292510162c524a267b5493019aa4944067a925181a306ad4968bdaa485a4f524a368a9252099ed524606
  | 7, 0 => 0x45eb524ad17b54928dc117b1492b0011524a250460f6a92c08b9ab52580f6ad490301ed524a06001aa4880a08bdaa4998117a92523022d524a26045ee524ac08b58a4898117a9251b022f6a9236
  | 7, 1 => 0x117b549291e2f735492b800f524a05
  | 8, 0 => 0xf6a92058bdab525a2f6a92568bdac5258116a92258bdcd5258117a9255
  | 9, 0 => 0x117b5495
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00ff0000000000ff00000000000000f0f0f0f000000000f0f0000000000000f000f00000000000cccccccc00000000aaaaaaaa00000000555555550000000033333333000000000fff0fff000000000f0f0f0f000000000f0f0000000000000f000f000000000000ff00ff00000000000f0f0f000000000000ffff00000000
  | 1 => 0xffff0f0000000000ffff000000000000fff0f0f000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc08abec3d4036e4733098071d55322b00008a84350030007020000411441201f7fdd6738eafdf7abd1fffedaca6ffbc300492110420181a3c01070420845214040882600c001660311098050c0432280c826dccf9d7a6c542e268325b59ad636822798ff1f32197c6e4411ad3db49d397dd86700e0cde68391bbee52c24b62cf37d92330628593abd1d97cda4a6529cfbf77d9ff3ffe99fceef67faf3fbcdd70802298c7150208542e0001253590043000008843100200040200000114000010800298c314020844220000211510003f3f75413c2bfc91b8ccf67f8e2aacdd4080221084050008502c0001242190042cffb656acadfc7e583def8fbce3badea
  | 1 => 0x3804bb9d3560389e7e21070631d5521730049a953520381a7c21070431c45215f7fddef7bfafff7afd3fffedbde6ffbd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa7ef22c4156574f1db57dd779d157aab85ee0004056030c00905dd26110452212dff0000010326127227ffffc0007fbf0dfe0000010222022025ffae4000573525ef0000010124105207dd7780007aab7aff0180a9ce924f64b27fbfda50af777dbf480914b12db4d66feb5fc1cb79db8240b7f6eb4ed24b299014a03e3486248500fe7f56316db09b4d804025af5088da10fffffefedbefadf822887fff8554d200fffffefcd9ed8dd800003fff8040d000980426f099cc0d80000031c40040820022c4146450e1895000001d1500005810dd3bea9a8b0e24a8228862ea85545200fffbfa9cc92d84d800002efb8040220167fbd80d4431d25a00518e3ba88a
  | 1 => 0xdffebac437f6fbefadf5ffae7dd55775ddfe980427f2bbce2da5ffae71c45775adff0004056336d27b27ffffd1047fbf
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa107000000a106000000a105000000a104000000a101000000a1000000006101000000610000000000070000000006000000000500000000040000000003000000000200000000010000000000
  | 1 => 0x8c106000008c105000008c104000008c101000008c100000004c101000004c100000004810100000481000000012107000000e107000000e106000000e105000000e104000000e101000000e100
  | 2 => 0x380a207000380a206000380a204000380a201000380a200000380620100038062000002806201000280620000000d010700000911070000090107000008d107000008d106000008d104000008c107
  | 3 => 0x23006200001448c201001448c200001300a201001300a2000013006201001300620000120062010012006200000488c20400048482010004848200000480e207000480a20700038482010003848200
  | 4 => 0x4500a207003540a2070035091207003500a20700340062010034006200002540e207002500e207002440a20700240062010024006200002340a20700230482010023048200002300a2040023006201
  | 5 => 0xd82440a307004540a207004508d207
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 5 => 9
  | 6 => 309
  | 7 => 256
  | 8 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf69a2bdce1ab9dbad129852fbe37fa2fb98642e39f455be384bf332e5ed8eab23213e5a4
  | 6, 0 => 0x30adaeec2feab5592edb650b2eda00bd2ea20c0c2df685e62c96810e2b90e54a2ae5b980282d9e502826c38f282418d82622449525b2a653249dfbe22432edaf23f11321239f1275233cdc25227563ba225a7c332209be3221faaec620e1a9561f3caa081ecb5f7c1e7962e61db173d31d77e1771ce2aa2a1c72a8db1be875bd1b3f36801a1f3b6c1924d2ba179039eb177cb30d159da3f815198cd211ce873611ca653f0f4ee17b0ef413c60e32f4250dac0ea10d6db0f10c98d0c70c359d8e0bf8bf4c096abe5e08e04bb808bd0b2908a83c05089d53ff08082a8a08056c4107fbe6c90777d9af077353c9058c176d025ffba90253ca8900f3ae35009e3c06
  | 6, 1 => 0x6e9838d06df727216de6edd06c739ffa6c217d506a6087cf6a1bc5d4699d56bb69598897687ea92067685061663051186620c2e26605544c64c0be0a645c44f163fa8bec63db916e6386bf4b622783e761b1459e60e576b16088f53c6023dd035f59b7115e615ed15e5d615f5e4eb7945e1df307579edbb556f23b1a56c3fc3e5309ebef51018bf74eca4daa4cbaa82c4bd100354b234d004ada632745025efc43ea09934272d14741f7a9b440e27da440700d824034d7114002da483eeb8d483e68ca9d3ced59ba3c17f5ce3bda963c3aea26813a00d739396227a3390085ed37c0d51a3541d4f3350caf403485ec763437e27032380ba7322e350831e71aa8
  | 6, 2 => 0x9357947d91127d219050a3ff903cc33f8f20ea038ec343588ebda2d88e6cc2588ccb152e8cb39ecf8c9bd2098c75cfe68ba0f7c58b756d378ab5c4de8a4e62df8789d1798768a0d387338d59862ac49384d9131e845ee90a842b271b81871d958151cf1f808baa51806e54487e01c5a37d7758b47d6490a97d42d50a7c9b158f7c2ef6037b458d2e7acd2c7f7ab040677a1b118979eb2fb879e064ef79d6df7779aa4709794e4c777866e50877a190ca7720010c76ec2e4d76c6b1537616e0d775cea2f6744d5c7f743af45773b0fc08732975897250f7307243a21e722b4ed971ec6d1b7166f7b67141a6e27116853b705cc7bd6fa72e266efcc2e56ec4ce34
  | 6, 3 => 0xccf83437cc8dd1efcbccb24ecbb67d07cb12610cc89ef4ecc825de8bc7afdf2fc685638ac6371228c54c7089c325d596c2a0c0c6c1587479c044ccbdbfcb4b8dbf8e6d4bbed69e3ebe37fa2fbd80d73cbc1088e0bb9dd889b95790dab90ac0d2b903d4f2b88bcf51b62a98deb5e97888b58fb760b57fbbb9b4be542fb49190b0b433ea05b3cbcd3bb393d88ab1466518b0e613e4b0c685f6b02ec584adb58eeaad4fc8b2ad1bf15cacc6c9a6aa9e3565a99bcdc8a84442bea660e524a419739ba34332a7a19f9cb09e0b65a29daf07ee9d377a3a9bf0963e9b5361449abdd8199a5e3db297fd3d4397b2220f965f934b95a507ef95702dc6951a0a9f9367cdce
  | 6, 4 => 0xfe50c894fdb0b719fc991785fc295b8dfa6a674bf8b20cb8f890dab5f7e82135f7249606f667a606f6320f12f58d57b3f5083c02f405bb81f30532b4f1d1a099efd64cf0efada3cdec73bee6e8faf9bae8a1aa01e7a99ba4e7a7b673e7282a1ae5cdb9a6e5a9747ee574a298e4b1153fe46ff521e34c647ce2f17de9e237ba0be00f21e3dfba9a46df79226ede9dc89cde7b677fda59a1ced8e021e7d6b8b4e0d5b68a1cd515c5e7d3f4237ad378bef8d2e1a650d2bfeab1d20f10e5d11ec1b7d102f686d0ea863dd0e8c8f9d03c577fcd1ea671
  | 7, 0 => 0x377a231837709da036e80aa03600a33135ff6c5d353b4ef33485ec763272a9e131d4b280314aba313134a1052f5b80122ea20c0c2d44b6822d40ec4f2c5e8c5d2c0dce5c29f33b622826c38f27b583fd279bc47c26f346c025020e8a24cbd9b92461fd0f23ba810b231a6f9021944a1521207d741f4b03c71e0b49911c6f6cbc1beed3e71bb7b1301707280c169ce0f1153899de149888631345d06a12c11b5312ac4c2f11a3a0b61179eb0c104c82f50f6b99520f55e5e70ddd8bba0c640bd30b93fc150a97f1ab0a8e6c3309eda13708ecd3b0087421500854d8be081ba09a06732c74062d6bb7052b9ef503cb9a1d030e63230183c7bc010ae7c400e3b641
  | 7, 1 => 0x82252d4d81fc59fc806bb2897ef232a27e83fe817e3f04817c94154c7c2f5f037b45b70c7b1a95657a4f19fe791bb9d17640c32976373db176258d7a716c608b7024d30c6f0625646ec4ce346c8c87bf6b816bd56b4f4d136ae986db67a9d0ff67358bf166957a76658fd7e663faa34d63bc227a6204a5cf61b331c45f80eba65b059c215ad1386359889483595681a857a255275798cfaf5596fb6c55275d2a539c6cc3511754c94dee19bd4dea62284d4a50ad4d407a0e4c5761014c0680814baf10194aac3c5e4a35903248a6a9db46f169e4436637cd433e652b41c4e5443e68ca9d3d5416233ce267c83b67b10d3afe4ed23adc93333a5e3d5738df7535
  | 7, 2 => 0xbe409345be37fa2fbc1088e0bbea86bdbbac5595bb4a7542ba8440b9ba32d5aeb9c319b6b923083bb8f3222bb6a84430b549670db401642fb39fddf2b09ef0ddaba3acdaa9bdc2a5a7db9bdfa7b31818a694b7e3a660e524a63b682aa6070ed5a5d1198ea557716ea54359cda4c1e843a3c2c7d4a30e60c1a24ad368a209b34aa08b3c129feb2a979d6bddf89d5ba4a79d12e0979cdd72839c72cf1c9be856d19be1430c9b3437a09a54b42998ed880097f35ff79679e01095cbf2f095a507ef9452730993504845918de1a3900ace8d8ec3410e8dd615a88b00e64a87e248f38768a0d386e9bffe8638b31585d3f7398598a19a85499d58841f21b3827a0443
  | 7, 3 => 0xffc35a45ff9167ddfe7c3bcdfe09cbabfc0288c6fa8717e3f9e70668f9b1b3f7f883e4aaf79a9562f6fbe5ccf65bd451f365aa06f2db931cf2db7d0af1417318f0cd2b50efd1c9d0efc7f331ee476d15eddfc305ecf58e13eca92110ec9f9b98ec3bca35ea2e2913e97d3298e87f77a9e740dc60e73756e8e5c75c79e5bdd701e2f4e5a6e237ba0be197a890dfa37c5bdf036ae0dd8ca0f6dce5b67adc13210fdbf835cddb119fa0daaef6e2d86d03b6d7b8f995d68ff11dd5167136d36f9686d304bf06d2b34afbd23e4bf4d06d7dfbca88adbaca328ef0c9cf5bb7c9927d75c67a09e1c641fa2ec5a1e8b3c4ff5326c3a8d7f5c1149a45bfed88b2be95a0da
  | 8, 0 => 0xec3bca35e9a78c85d4369f1ad0460a58c5ee96e7c3c729e0be37fa2fb0753b33ae66e979aa8f4c3ca716f0c179aa470971399c1b65755a0863faa34d57ee725245025efc3bd8c2aa37e8d8272f061eb42dbe9135153c135015328dd80b87d7e6048b280d00fff5f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x321abc3ae6cce92d
  | 6, 0 => 0x5a1148c5f1460b1ca27a778a169f7d1564524aa50e4c7942b1cb26cc422112b4ed609f96d170c18a1528709e02a5235bbc7631dc656e018f
  | 6, 1 => 0x4a139421193817eed52f53156864e506be544870c10ae1cc1c382940c4538a4ea93a3540143f12d420ca2a538b1aa55065630fb304e0646
  | 6, 2 => 0x52055244e5550c1a1172b648402b6110a1210d53cb192da2a0cb604a5049e8e2535d394ae544058b9e3429194bf0c3251006494ab8aa064e
  | 6, 3 => 0x7a5023b563958c1814ec67aa282c63083a78ec04933c207311c324a92c090304431609187e335522990c0ca832970c492c90e86421e3a12a
  | 6, 4 => 0x296ea149d263910c180960c222012c563153a1c494311c31c8950a59c51ca430e729d38e00dc49286b13811cf94c3
  | 7, 0 => 0x3464c8b0c70a09206cb89185c584126828a346c89b3040b8a0a44e8c0a18e890c10409106c2083820c8a3660b99322841b122040c3844d18
  | 7, 1 => 0xa20d0b1020c801028419386c009107c61c2e04202205cd96047021b026029f1220d09103849130108840c70a081024c8a1c6848e2470208
  | 7, 2 => 0x3a1c710345c28b205ce06301040012644882238d04081030b3010c81205c488206cb86382049b3228c8f1418b9c364010c185c309041021d
  | 7, 3 => 0x322cd810c40b8a0a408983010606126021204204882a24405346458a1248211306820b1018309006450e3474d9f0a445983840b861824c08
  | 8, 0 => 0x20102000000e1008000180010c0420000040010004001
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_334 roots_334 8 s ws hint
  | 1 => checkCutEntry dom_527 roots_527 8 s ws hint
  | 2 => checkCutEntry dom_576 roots_576 5 s ws hint
  | 3 => checkCutEntry dom_650 roots_650 5 s ws hint
  | 4 => checkCutEntry dom_678 roots_678 7 s ws hint
  | 5 => checkCutEntry dom_688 roots_688 6 s ws hint
  | 6 => checkCutEntry dom_696 roots_696 7 s ws hint
  | 7 => checkCutEntry dom_701 roots_701 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_702 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_334 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_527 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_576 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_650 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_678 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_688 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_696 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_701 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_702 goalM u ys) : RunD dom_702 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_702 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 7 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 0 = true)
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
def RootG (s : Nat) := ((roots_702.map (· &&& dom_702)).sublists.all
  (rootCheck dom_702 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_702 roots_702 goal_702 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_702

theorem low_702 : Lower dom_702 roots_702 goal_702 10 := S_702.noCircuit

def dom_703 : Nat := 0xffffffffffffffff
def goal_703 : Nat := 0xe7cfa70777ff7777
def roots_703 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_703 : Lower dom_703 roots_703 goal_703 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_702

def target (x : Fin 6 → Bool) : Bool := (16703753193460299639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [9]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_703.testBit r.val = true →
    roots_703.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_703.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_703, Avail mask256 roots_703 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_703 hfan 0 roots_703 roots_703 rfl hsup0
  set out := (execN C.gates roots_703).getD C.output 0
  have hout : out &&& dom_703 = goal_703 &&& dom_703 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_703.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_703 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_703 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_703).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_703)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_703).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_703 &&& mask256 = dom_703 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_703 = goal_703 &&& dom_703 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_703, hd63, hout]
  have hncT : ¬ IsConst dom_703 goal_703 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_703 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_703 roots_703 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_703, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_703 roots_703 0 roots_703 from rfl) hwsD
  have hL := low_703 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126764__k11_aux

theorem PEqualNP.Outside.V_meta_126764__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16703753193460299639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16703753193460299639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126764__k11_aux.upper, PEqualNP.Outside.V_meta_126764__k11_aux.lower⟩
