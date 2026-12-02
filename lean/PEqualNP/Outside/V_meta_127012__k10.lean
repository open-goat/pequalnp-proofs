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
namespace PEqualNP.Outside.V_meta_127012__k10_aux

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

def dom_32 : Nat := 0x4040404040404040
def goal_32 : Nat := 0x4000400040400000
def roots_32 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_32
def pairsG : List (Nat × Nat) := [(14, 30), (54, 62), (6, 22), (14, 46), (38, 46), (54, 22), (6, 30), (38, 62), (14, 62), (6, 46), (54, 30), (14, 22), (38, 22), (54, 46), (6, 62), (38, 30)]
def r1sG : List Nat := [0xe, 0x36, 0x6, 0xe, 0x26, 0x36, 0x6, 0x26, 0xe, 0x6, 0x36, 0xe, 0x26, 0x36, 0x6, 0x26]
def r2sG : List Nat := [0x1e, 0x3e, 0x16, 0x2e, 0x2e, 0x16, 0x1e, 0x3e, 0x3e, 0x2e, 0x1e, 0x16, 0x16, 0x2e, 0x3e, 0x1e]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x363636161616]
def goalM : Nat := goal_32 &&& dom_32
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcfc9dfd32b538291
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080800000000101000001010000020002000200020000040004000400040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb4b224220909f6f6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x639adde7e7db1824
  | _ => 0
def HintB : Nat → Nat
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_32 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_32 goalM u ys) : RunD dom_32 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_32 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_32.map (· &&& dom_32)).sublists.all
  (rootCheck dom_32 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_32 roots_32 goal_32 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_32

theorem low_32 : Lower dom_32 roots_32 goal_32 4 := S_32.noCircuit

def dom_33 : Nat := 0x4444444444444444
def goal_33 : Nat := 0x4400440044440404
def roots_33 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_33 : Lower dom_33 roots_33 goal_33 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 2, 6)] (by decide +kernel) (by decide +kernel) low_32

def dom_43 : Nat := 0x44004400440044
def goal_43 : Nat := 0x440004
def roots_43 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_43
def pairsG : List (Nat × Nat) := [(6, 22), (50, 18), (34, 2), (54, 22), (6, 2), (34, 18), (38, 22), (6, 18), (50, 22), (50, 2), (54, 18), (38, 2), (34, 22), (38, 18), (54, 2)]
def r1sG : List Nat := [0x6, 0x32, 0x22, 0x36, 0x6, 0x22, 0x26, 0x6, 0x32, 0x32, 0x36, 0x26, 0x22, 0x26, 0x36]
def r2sG : List Nat := [0x16, 0x12, 0x2, 0x16, 0x2, 0x12, 0x16, 0x12, 0x16, 0x2, 0x12, 0x2, 0x16, 0x12, 0x2]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x60606020202, 0x222222020202, 0x262626020202]
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3408bea6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x110011000000002200000022000040004000400040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fdba3856cd9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1af59149
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_43.map (· &&& dom_43)).sublists.all
  (rootCheck dom_43 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_43 roots_43 goal_43 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 4 := S_43.noCircuit

def dom_55 : Nat := 0x444400004444
def goal_55 : Nat := 0x440000000404
def roots_55 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_55
def pairsG : List (Nat × Nat) := [(34, 42), (14, 46), (38, 46), (34, 2), (14, 10), (6, 2), (34, 46), (6, 46), (34, 10), (6, 10), (38, 42), (14, 42), (14, 2), (38, 2), (6, 42), (38, 10)]
def r1sG : List Nat := [0x22, 0xe, 0x26, 0x22, 0xe, 0x6, 0x22, 0x6, 0x22, 0x6, 0x26, 0xe, 0xe, 0x26, 0x6, 0x26]
def r2sG : List Nat := [0x2a, 0x2e, 0x2e, 0x2, 0xa, 0x2, 0x2e, 0x2e, 0xa, 0xa, 0x2a, 0x2a, 0x2, 0x2, 0x2a, 0xa]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x60606020202, 0xe0e0e020202, 0x222222020202]
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb68a364747859b3c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000000110000001100202000002020040400000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa54d1812feb60149
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4cc7cfd700c6ff39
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_55.map (· &&& dom_55)).sublists.all
  (rootCheck dom_55 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_55 roots_55 goal_55 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 4 := S_55.noCircuit

def dom_60 : Nat := 0x4444444444444444
def goal_60 : Nat := 0x4400440044440404
def roots_60 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_60
def pairsG : List (Nat × Nat) := [(14, 30), (34, 42), (54, 62), (6, 22), (14, 46), (38, 46), (50, 58), (50, 18), (34, 2), (54, 22), (14, 10), (6, 2), (6, 30), (34, 46), (38, 62), (14, 62), (6, 46), (50, 62), (34, 58), (34, 18), (34, 10), (54, 30), (14, 22), (50, 42), (54, 58), (14, 26), (38, 22), (6, 10), (54, 46), (6, 18), (38, 42), (50, 26), (14, 42), (50, 22), (50, 2), (54, 18), (14, 2), (38, 2), (6, 62), (34, 62), (50, 46), (38, 30), (14, 58), (6, 26), (38, 58), (50, 30), (34, 26), (6, 42), (34, 22), (50, 10), (54, 26), (38, 18), (38, 10), (14, 18), (54, 42), (54, 2), (6, 58), (34, 30), (38, 26), (54, 10)]
def r1sG : List Nat := [0xe, 0x22, 0x36, 0x6, 0xe, 0x26, 0x32, 0x32, 0x22, 0x36, 0xe, 0x6, 0x6, 0x22, 0x26, 0xe, 0x6, 0x32, 0x22, 0x22, 0x22, 0x36, 0xe, 0x32, 0x36, 0xe, 0x26, 0x6, 0x36, 0x6, 0x26, 0x32, 0xe, 0x32, 0x32, 0x36, 0xe, 0x26, 0x6, 0x22, 0x32, 0x26, 0xe, 0x6, 0x26, 0x32, 0x22, 0x6, 0x22, 0x32, 0x36, 0x26, 0x26, 0xe, 0x36, 0x36, 0x6, 0x22, 0x26, 0x36]
def r2sG : List Nat := [0x1e, 0x2a, 0x3e, 0x16, 0x2e, 0x2e, 0x3a, 0x12, 0x2, 0x16, 0xa, 0x2, 0x1e, 0x2e, 0x3e, 0x3e, 0x2e, 0x3e, 0x3a, 0x12, 0xa, 0x1e, 0x16, 0x2a, 0x3a, 0x1a, 0x16, 0xa, 0x2e, 0x12, 0x2a, 0x1a, 0x2a, 0x16, 0x2, 0x12, 0x2, 0x2, 0x3e, 0x3e, 0x2e, 0x1e, 0x3a, 0x1a, 0x3a, 0x1e, 0x1a, 0x2a, 0x16, 0xa, 0x1a, 0x12, 0xa, 0x12, 0x2a, 0x2, 0x3a, 0x1e, 0x1a, 0xa]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x60606020202, 0xe0e0e020202, 0x222222020202]
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xedb4150e
  | 4, 0 => 0x1c882c9f14664d0f
  | 5, 0 => 0xd82e20d3
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1a93
  | 4, 0 => 0xf9a48d04
  | 5, 0 => 0xd1a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888888888888000111111110000000022220202222202024444000044440000880088008800880101010101010101000220022002200220000000044444444
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xedf73aed5be63e6edf73aed5be63e6ac7618e91be23c68c6210e91a202c4020041102408411dfc9e797f61de3dfdffbeefdbf7bee1208c512a419c19
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x76dffcbf7eff2ff14095c15187e076ffffeffeffedfcf72d7ecaa76ed2cdf56ffc1dbb7f47720123c21463f23d0a9003e24480b88ebf6a3eae781f89
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def CN : Nat → Nat
  | 4 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeb873687d82e20d3d14b1000c4fc2d8f9d766b3c4bc5433e35fd47ed0193863c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xda00
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_32 roots_32 4 s ws hint
  | 1 => checkCutEntry dom_33 roots_33 5 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 4 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_60.map (· &&& dom_60)).sublists.all
  (rootCheck dom_60 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_60 roots_60 goal_60 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 6 := S_60.noCircuit

def dom_78 : Nat := 0x5050505050505050
def goal_78 : Nat := 0x5010400050500000
def roots_78 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_78 : Lower dom_78 roots_78 goal_78 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 44, 46)] (by decide +kernel) (by decide +kernel) low_32

def dom_99 : Nat := 0x5050505000000000
def goal_99 : Nat := 0x5010400000000000
def roots_99 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_99
def pairsG : List (Nat × Nat) := [(44, 60), (54, 62), (44, 46), (38, 46), (36, 52), (54, 52), (36, 60), (38, 62), (36, 46), (44, 62), (38, 52), (54, 46), (44, 52), (54, 60), (36, 62), (38, 60)]
def r1sG : List Nat := [0x2c, 0x36, 0x2c, 0x26, 0x24, 0x36, 0x24, 0x26, 0x24, 0x2c, 0x26, 0x36, 0x2c, 0x36, 0x24, 0x26]
def r2sG : List Nat := [0x3c, 0x3e, 0x2e, 0x2e, 0x34, 0x34, 0x3c, 0x3e, 0x2e, 0x3e, 0x34, 0x2e, 0x34, 0x3c, 0x3e, 0x3c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x363636343434]
def goalM : Nat := goal_99 &&& dom_99
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xde67150fbecb5e9c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000000140014000000000020202020000000001010101000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x28221205acaa5355
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf6f3ebcf4b8eb471
  | _ => 0
def HintB : Nat → Nat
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_99 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_99 goalM u ys) : RunD dom_99 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_99 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_102 : Nat := 0x55005500550055
def goal_102 : Nat := 0x10000000540004
def roots_102 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_102 : Lower dom_102 roots_102 goal_102 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 0, 2)] (by decide +kernel) (by decide +kernel) low_43

def dom_113 : Nat := 0x55000000550000
def goal_113 : Nat := 0x10000000540000
def roots_113 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_113
def pairsG : List (Nat × Nat) := [(48, 52), (16, 20), (16, 18), (50, 18), (54, 52), (54, 22), (16, 22), (16, 52), (50, 52), (48, 20), (48, 18), (50, 22), (54, 18), (54, 20), (48, 22), (50, 20)]
def r1sG : List Nat := [0x30, 0x10, 0x10, 0x32, 0x36, 0x36, 0x10, 0x10, 0x32, 0x30, 0x30, 0x32, 0x36, 0x36, 0x30, 0x32]
def r2sG : List Nat := [0x34, 0x14, 0x12, 0x12, 0x34, 0x16, 0x16, 0x34, 0x34, 0x14, 0x12, 0x16, 0x12, 0x14, 0x16, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x323232121212, 0x363636121212, 0x363636141414]
def goalM : Nat := goal_113 &&& dom_113
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcdd4ddf2121e47d6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000000000140000001400002200000022000011000000110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff393030b93846c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x191ebf35c6ca393
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_113 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_113 goalM u ys) : RunD dom_113 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_113 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_117 : Nat := 0x550055
def goal_117 : Nat := 0x540004
def roots_117 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_117
def pairsG : List (Nat × Nat) := [(4, 20), (6, 22), (0, 2), (16, 20), (16, 18), (6, 2), (0, 18), (16, 22), (0, 20), (4, 22), (4, 2), (16, 2), (6, 18), (6, 20), (0, 22), (4, 18)]
def r1sG : List Nat := [0x4, 0x6, 0x0, 0x10, 0x10, 0x6, 0x0, 0x10, 0x0, 0x4, 0x4, 0x10, 0x6, 0x6, 0x0, 0x4]
def r2sG : List Nat := [0x14, 0x16, 0x2, 0x14, 0x12, 0x2, 0x12, 0x16, 0x14, 0x16, 0x2, 0x2, 0x12, 0x14, 0x16, 0x12]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x60606020202]
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd16e99301ebf1bc1
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000140014220022110011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x898b6233022cfdd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3db638bdef62109
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 23 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_117.map (· &&& dom_117)).sublists.all
  (rootCheck dom_117 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_117 roots_117 goal_117 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 4 := S_117.noCircuit

def dom_121 : Nat := 0x55005500550055
def goal_121 : Nat := 0x10000000540004
def roots_121 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_121
def pairsG : List (Nat × Nat) := [(4, 20), (48, 52), (6, 22), (0, 2), (16, 20), (36, 52), (16, 18), (50, 18), (54, 52), (34, 2), (54, 22), (6, 2), (0, 18), (16, 22), (16, 52), (0, 20), (32, 52), (4, 22), (4, 52), (4, 2), (38, 52), (34, 18), (36, 20), (38, 22), (16, 2), (32, 2), (50, 52), (48, 20), (6, 18), (6, 20), (48, 18), (50, 22), (50, 2), (54, 18), (38, 2), (54, 20), (0, 52), (0, 22), (6, 52), (48, 22), (4, 18), (34, 52), (32, 20), (36, 22), (32, 18), (34, 22), (36, 2), (50, 20), (38, 18), (48, 2), (38, 20), (54, 2), (32, 22), (36, 18), (34, 20)]
def r1sG : List Nat := [0x4, 0x30, 0x6, 0x0, 0x10, 0x24, 0x10, 0x32, 0x36, 0x22, 0x36, 0x6, 0x0, 0x10, 0x10, 0x0, 0x20, 0x4, 0x4, 0x4, 0x26, 0x22, 0x24, 0x26, 0x10, 0x20, 0x32, 0x30, 0x6, 0x6, 0x30, 0x32, 0x32, 0x36, 0x26, 0x36, 0x0, 0x0, 0x6, 0x30, 0x4, 0x22, 0x20, 0x24, 0x20, 0x22, 0x24, 0x32, 0x26, 0x30, 0x26, 0x36, 0x20, 0x24, 0x22]
def r2sG : List Nat := [0x14, 0x34, 0x16, 0x2, 0x14, 0x34, 0x12, 0x12, 0x34, 0x2, 0x16, 0x2, 0x12, 0x16, 0x34, 0x14, 0x34, 0x16, 0x34, 0x2, 0x34, 0x12, 0x14, 0x16, 0x2, 0x2, 0x34, 0x14, 0x12, 0x14, 0x12, 0x16, 0x2, 0x12, 0x2, 0x14, 0x34, 0x16, 0x34, 0x16, 0x12, 0x34, 0x14, 0x16, 0x12, 0x16, 0x2, 0x14, 0x12, 0x2, 0x14, 0x2, 0x16, 0x12, 0x14]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x60606020202, 0x222222020202, 0x262626020202]
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 3 => 2
  | 4 => 57
  | 5 => 42
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x964e45b8697fce51
  | 4, 0 => 0xfe8edf0bfac611f5f95965dff73ee142f5222b96ee836655eb596dc4ea395b4be17ec408dd77224cd5b30ecbcf597d5bce94fc6ac66843e9bd9da288b8066f2bace2c8b7a979c9f1a5f2993ea5c4b656a3d5e3929ef2d9c89455c582936127be927bba218c2ada488b37f7c48957e2dc8239d07b804afdb77d22532a751bfbe56f3eb9ae67da90a6677c9a7a612114bd5b9680b359976d4f54786e524fdb270f4c1662a34b21c4df4aa5ade3412f721d3fcfae593ca5b5c83b85a34f380b9ad830ed88772bd60b2626ff56cf265f0a9e20a5c55f1fe1446e1df271aa16305276084b254b
  | 5, 0 => 0xff2f4bbffeaefa9bf5222b96ed5e1815e8206d5ce7242968e64005b4d19745bbcf0cd7f9c04c7a35bd9da288b92e67d4b6385b37b433e394ade303bba3d5e3929e5a2b7996d42558908c04a886e9c2f884926c83804afdb77dc08ff56f3eb9ae62e79b90610786a85d3dccc2541ff2e94e11ff55497cb5753eaa60193870716c378c4db8359d7af4347141ab2c7132f61ff693541df271aa0ee9ea8c0bf184be0a7aafd806e2fdf1
  | 6, 0 => 0x86e9c2f8359d7af4165a03e5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x38c41c18a3
  | 4, 0 => 0xb49464db9654dc1864dac834dbdcb4eed8b4728c34e38c34b188147316a4b38e64ddd644e398b4db9864dd5c64718614
  | 4, 1 => 0xdb0c44b41ca472d434e39634db8c34b2c814db1064db98b4db8c24dd5cb4dddc64b28c4472c614e58c44dda2b4cb9464
  | 4, 2 => 0xdb1644731464ddcc44e39864db1684b38c14e59c84b2d444b38c04730c14e59644dd8c44e59c94de5c64dda464dc18b4
  | 4, 3 => 0xdda264b39604db8c54731614dd9644d98834dbdc64eed864e59ca4
  | 5, 0 => 0xeeece5afb76719776a38cbbb38c35059cb526ece62d41cb39680dd9c64dd9cd32ef167197769b90a0db9864059cb0a777671979bb396bbb4dc95
  | 5, 1 => 0x59c60a737671977ab38cbbb41cb5dd9c62283763112ce5982bbb39065dd9c60a837672d3765988a0db8c34dd9c932836e62d376838cbb72cc35
  | 5, 2 => 0x37672c8bb73166506ecb2202ce51937672d0bbb39865072ce32036e58d37672d2bbb39465
  | 6, 0 => 0x37672d01bb38c9bb39665
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa2000000a2000140014001400142800280000000050000000500000880088008800891001100000000220000002200004000400040004022002200aa00aa440044004400442802a8002802a850005000500050000aa000000aa0001400000014000000002a802a80000000440044
  | 1 => 0x154015401540002a802a8028002855005500110011aa00aa0000000154014001540142a8022002a800055001100550011aa000a00aa000b54000001540002a80000028000055000000000000a800a800a800a950015001400142a0028002a002851005100510051
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1401149200caa4b52538c37834956a4070068029008000a000005009b449f69601f0936883e12c01e0044005c20002c00d004e30900d0464bbe0f69ff0fec976c12d3fc1efbfffafffffd7fd2b6b1cf21f2daeafee865ff345a952510c3782094000b818877c2e80004030000804
  | 1 => 0x1fffa3f3fc59fcbfffe7ff7f87d3ffffbfcffff7fbfffd1f9de20f44bf273ff779b7de7d147e6d833e93addbbcf4ff5fbb56d779e43efb42a022f3401974854045e60002c10a808bcc000582dbd69f69fc1f4bb7ad3ed3f83e956e4a7da6f06d2bf5dfe7bdffd7f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa95df159afca6f52bbe2b35f94dc00128020aa09154aef8acd7e53776f34fa7547d980000000000000189cd168511a621028a080822404ffffffffffffff121960b15704cd5a883a9940d642b510753281ac814800a0610141000000000000003ffed7fdf55f6ebb79a7d3aa3ecc
  | 1 => 0x1d6ffebf3dfd7dea577c566bf29bc486582c55c1330004a0082a8245d6ffebf3dfd7dfadffd7e7bfafbf5bffafcf7f5f7ffffffffffffffd6ffebf3dfd7dea577c566bf29b80025004154122ffffffffffffff52bbe2b35f94dfadffd7e7bfafbd4aef8acd7e537
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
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
  | 4, 0 => 0xed5e1815e744d1d8e64005b4d19745bbb926d8aab26d5cc19d62aaa79c6e0ce386e9c2f877ab52a2768086115aa96fe43eaa6019378c4db8359d7af40ee9ea8c
  | 5, 0 => 0xf6a5fc1ce1d84cacce1aa106c6fc8ea5c6128805b9d88637a56c3aed9f7c71e19f5e47599f2d00d69ac8fd798ac36e1585bd89af7dbd7afa5532392f4e3029dd4de0b8d239772611175ed009165a03e51198c2390b24ce3b0784a33b03e5f12b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2af7003
  | 5, 0 => 0x3008c8e000c8
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 4 s ws hint
  | 1 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 2 => checkCutEntry dom_113 roots_113 4 s ws hint
  | 3 => checkCutEntry dom_117 roots_117 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_121.map (· &&& dom_121)).sublists.all
  (rootCheck dom_121 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_121 roots_121 goal_121 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 7 := S_121.noCircuit

def dom_122 : Nat := 0x5555555555555555
def goal_122 : Nat := 0x5410440054540404
def roots_122 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_122 : Lower dom_122 roots_122 goal_122 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 34, 42)] (by decide +kernel) (by decide +kernel) low_121

def dom_136 : Nat := 0x55005500
def goal_136 : Nat := 0x54000400
def roots_136 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_136
def pairsG : List (Nat × Nat) := [(14, 30), (24, 26), (12, 28), (8, 10), (24, 28), (14, 10), (8, 26), (24, 30), (8, 28), (12, 30), (12, 10), (14, 26), (14, 28), (24, 10), (8, 30), (12, 26)]
def r1sG : List Nat := [0xe, 0x18, 0xc, 0x8, 0x18, 0xe, 0x8, 0x18, 0x8, 0xc, 0xc, 0xe, 0xe, 0x18, 0x8, 0xc]
def r2sG : List Nat := [0x1e, 0x1a, 0x1c, 0xa, 0x1c, 0xa, 0x1a, 0x1e, 0x1c, 0x1e, 0xa, 0x1a, 0x1c, 0xa, 0x1e, 0x1a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e0a0a0a]
def goalM : Nat := goal_136 &&& dom_136
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe916f6c9a0d8bf8e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000140014002200220011001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x20929e251821e7de
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbd75395eeeb1114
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_136 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_136 goalM u ys) : RunD dom_136 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_136 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_136.map (· &&& dom_136)).sublists.all
  (rootCheck dom_136 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_136 roots_136 goal_136 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_136

theorem low_136 : Lower dom_136 roots_136 goal_136 4 := S_136.noCircuit

def dom_137 : Nat := 0x5500550055005500
def goal_137 : Nat := 0x5400440054000400
def roots_137 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_137 : Lower dom_137 roots_137 goal_137 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550000000000, 14, 46)] (by decide +kernel) (by decide +kernel) low_136

def dom_141 : Nat := 0x555500005555
def goal_141 : Nat := 0x440000000404
def roots_141 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_141 : Lower dom_141 roots_141 goal_141 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 0, 2)] (by decide +kernel) (by decide +kernel) low_55

def dom_148 : Nat := 0x5555000055550000
def goal_148 : Nat := 0x5410000054540000
def roots_148 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_148 : Lower dom_148 roots_148 goal_148 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500000055000000, 50, 58)] (by decide +kernel) (by decide +kernel) low_113

def dom_157 : Nat := 0x55555555
def goal_157 : Nat := 0x54540404
def roots_157 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_157
def pairsG : List (Nat × Nat) := [(4, 20), (14, 30), (24, 26), (12, 28), (6, 22), (0, 2), (16, 20), (8, 10), (24, 28), (16, 18), (14, 10), (6, 2), (0, 18), (6, 30), (16, 22), (8, 26), (0, 10), (16, 26), (4, 28), (24, 30), (0, 20), (4, 22), (8, 28), (16, 28), (12, 30), (12, 20), (4, 2), (12, 10), (14, 22), (14, 26), (6, 10), (16, 2), (8, 2), (14, 28), (24, 20), (6, 18), (6, 20), (24, 10), (24, 18), (14, 2), (0, 28), (8, 30), (16, 30), (0, 26), (4, 30), (0, 22), (24, 22), (4, 10), (6, 26), (4, 18), (6, 28), (8, 20), (12, 22), (12, 26), (16, 10), (8, 18), (12, 2), (24, 2), (14, 18), (14, 20), (0, 30), (8, 22), (4, 26), (12, 18)]
def r1sG : List Nat := [0x4, 0xe, 0x18, 0xc, 0x6, 0x0, 0x10, 0x8, 0x18, 0x10, 0xe, 0x6, 0x0, 0x6, 0x10, 0x8, 0x0, 0x10, 0x4, 0x18, 0x0, 0x4, 0x8, 0x10, 0xc, 0xc, 0x4, 0xc, 0xe, 0xe, 0x6, 0x10, 0x8, 0xe, 0x18, 0x6, 0x6, 0x18, 0x18, 0xe, 0x0, 0x8, 0x10, 0x0, 0x4, 0x0, 0x18, 0x4, 0x6, 0x4, 0x6, 0x8, 0xc, 0xc, 0x10, 0x8, 0xc, 0x18, 0xe, 0xe, 0x0, 0x8, 0x4, 0xc]
def r2sG : List Nat := [0x14, 0x1e, 0x1a, 0x1c, 0x16, 0x2, 0x14, 0xa, 0x1c, 0x12, 0xa, 0x2, 0x12, 0x1e, 0x16, 0x1a, 0xa, 0x1a, 0x1c, 0x1e, 0x14, 0x16, 0x1c, 0x1c, 0x1e, 0x14, 0x2, 0xa, 0x16, 0x1a, 0xa, 0x2, 0x2, 0x1c, 0x14, 0x12, 0x14, 0xa, 0x12, 0x2, 0x1c, 0x1e, 0x1e, 0x1a, 0x1e, 0x16, 0x16, 0xa, 0x1a, 0x12, 0x1c, 0x14, 0x16, 0x1a, 0xa, 0x12, 0x2, 0x2, 0x12, 0x14, 0x1e, 0x16, 0x1a, 0x12]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x60606020202, 0xe0e0e020202, 0xe0e0e0a0a0a]
def goalM : Nat := goal_157 &&& dom_157
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x78a4cda2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x155540002828282811111111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2404464808a4344cd37909a7f242c1bf3faff658fffd3ed
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfcbf7f5e33fef35f381c771613fc615b080c011602d40149
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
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
  | 3, 0 => 0x91d00ac2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_157 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_157 goalM u ys) : RunD dom_157 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_157 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_157.map (· &&& dom_157)).sublists.all
  (rootCheck dom_157 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_157 roots_157 goal_157 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_157

theorem low_157 : Lower dom_157 roots_157 goal_157 4 := S_157.noCircuit

def dom_160 : Nat := 0x5555555500000000
def goal_160 : Nat := 0x5410440000000000
def roots_160 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_160 : Lower dom_160 roots_160 goal_160 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505000000000, 48, 52)] (by decide +kernel) (by decide +kernel) low_99

def dom_161 : Nat := 0x5555555555555555
def goal_161 : Nat := 0x5410440054540404
def roots_161 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_161
def pairsG : List (Nat × Nat) := [(4, 20), (44, 60), (14, 30), (24, 26), (56, 58), (34, 42), (48, 52), (54, 62), (12, 28), (6, 22), (44, 46), (0, 2), (40, 42), (16, 20), (14, 46), (56, 60), (38, 46), (8, 10), (36, 52), (24, 28), (50, 58), (16, 18), (50, 18), (54, 52), (34, 2), (54, 22), (14, 10), (6, 2), (36, 60), (0, 18), (24, 58), (56, 62), (6, 30), (16, 22), (34, 46), (12, 60), (8, 26), (40, 58), (0, 10), (16, 26), (48, 58), (4, 28), (24, 30), (12, 46), (38, 62), (36, 46), (16, 52), (0, 20), (32, 52), (14, 62), (6, 46), (40, 60), (48, 60), (4, 22), (44, 62), (8, 42), (24, 60), (32, 42), (50, 62), (8, 28), (16, 28), (12, 30), (40, 46), (4, 52), (34, 58), (12, 20), (56, 26), (4, 2), (38, 52), (44, 42), (34, 18), (34, 10), (54, 30), (36, 20), (12, 10), (14, 22), (50, 42), (56, 52), (54, 58), (44, 28), (14, 26), (38, 22), (6, 10), (16, 2), (8, 2), (14, 28), (32, 2), (56, 42), (50, 52), (24, 20), (48, 20), (54, 46), (6, 18), (38, 42), (44, 52), (50, 26), (6, 20), (24, 10), (48, 18), (54, 60), (40, 10), (14, 42), (50, 22), (24, 18), (56, 28), (50, 2), (54, 18), (14, 2), (38, 2), (54, 20), (32, 58), (8, 58), (40, 62), (16, 58), (48, 62), (4, 60), (24, 62), (0, 28), (4, 46), (8, 30), (0, 42), (16, 30), (6, 62), (36, 62), (0, 52), (8, 60), (16, 60), (12, 62)]
def r1sG : List Nat := [0x4, 0x2c, 0xe, 0x18, 0x38, 0x22, 0x30, 0x36, 0xc, 0x6, 0x2c, 0x0, 0x28, 0x10, 0xe, 0x38, 0x26, 0x8, 0x24, 0x18, 0x32, 0x10, 0x32, 0x36, 0x22, 0x36, 0xe, 0x6, 0x24, 0x0, 0x18, 0x38, 0x6, 0x10, 0x22, 0xc, 0x8, 0x28, 0x0, 0x10, 0x30, 0x4, 0x18, 0xc, 0x26, 0x24, 0x10, 0x0, 0x20, 0xe, 0x6, 0x28, 0x30, 0x4, 0x2c, 0x8, 0x18, 0x20, 0x32, 0x8, 0x10, 0xc, 0x28, 0x4, 0x22, 0xc, 0x38, 0x4, 0x26, 0x2c, 0x22, 0x22, 0x36, 0x24, 0xc, 0xe, 0x32, 0x38, 0x36, 0x2c, 0xe, 0x26, 0x6, 0x10, 0x8, 0xe, 0x20, 0x38, 0x32, 0x18, 0x30, 0x36, 0x6, 0x26, 0x2c, 0x32, 0x6, 0x18, 0x30, 0x36, 0x28, 0xe, 0x32, 0x18, 0x38, 0x32, 0x36, 0xe, 0x26, 0x36, 0x20, 0x8, 0x28, 0x10, 0x30, 0x4, 0x18, 0x0, 0x4, 0x8, 0x0, 0x10, 0x6, 0x24, 0x0, 0x8, 0x10, 0xc]
def r2sG : List Nat := [0x14, 0x3c, 0x1e, 0x1a, 0x3a, 0x2a, 0x34, 0x3e, 0x1c, 0x16, 0x2e, 0x2, 0x2a, 0x14, 0x2e, 0x3c, 0x2e, 0xa, 0x34, 0x1c, 0x3a, 0x12, 0x12, 0x34, 0x2, 0x16, 0xa, 0x2, 0x3c, 0x12, 0x3a, 0x3e, 0x1e, 0x16, 0x2e, 0x3c, 0x1a, 0x3a, 0xa, 0x1a, 0x3a, 0x1c, 0x1e, 0x2e, 0x3e, 0x2e, 0x34, 0x14, 0x34, 0x3e, 0x2e, 0x3c, 0x3c, 0x16, 0x3e, 0x2a, 0x3c, 0x2a, 0x3e, 0x1c, 0x1c, 0x1e, 0x2e, 0x34, 0x3a, 0x14, 0x1a, 0x2, 0x34, 0x2a, 0x12, 0xa, 0x1e, 0x14, 0xa, 0x16, 0x2a, 0x34, 0x3a, 0x1c, 0x1a, 0x16, 0xa, 0x2, 0x2, 0x1c, 0x2, 0x2a, 0x34, 0x14, 0x14, 0x2e, 0x12, 0x2a, 0x34, 0x1a, 0x14, 0xa, 0x12, 0x3c, 0xa, 0x2a, 0x16, 0x12, 0x1c, 0x2, 0x12, 0x2, 0x2, 0x14, 0x3a, 0x3a, 0x3e, 0x3a, 0x3e, 0x3c, 0x3e, 0x1c, 0x2e, 0x1e, 0x2a, 0x1e, 0x3e, 0x3e, 0x34, 0x3c, 0x3c, 0x3e]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x60606020202, 0xe0e0e020202, 0x222222020202]
def goalM : Nat := goal_161 &&& dom_161
def NN : Nat → Nat
  | 3 => 1
  | 4 => 18
  | 5 => 369
  | 6 => 465
  | 7 => 51
  | 8 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5300b559
  | 4, 0 => 0xf9ebd976f368e50cda134117cca8d8b1c87a4768c0a098d2a338705d900e78e18608a7ac80a4a67e7fedc740688670585305d12d403c7f8f3e1169622ca41a2728557d0218395e59
  | 5, 0 => 0x2b14f75e2ae4ba782ae286fb2a6dd4c52a4afc1b29f8237c29c73b3028f082d227a7491e2588d61e24004004223d1a2521005b1620d69a9e208cfcf11fd7dc591f488f971ded89f81c3f9f7b1b7c7e0e190a402418b2026c18a822ad1820f012176cc7dd16f80579164b6eec15b3981f1498939e149634941458928013c4274912eb80c61244249b119d529b1159c11c1132229910d853d610c3a8ba0fb436bc0e703b730d98a6310d206d650bb88b140b7777930b039c2609e6389b09451a320827b6a707ea1493078d39210714991206567a1d05e1cca9043c946e03f1723003c03f7a0366e10d023154c7021b65d0017ac1070175b81a004fb8f50007ede9
  | 5, 1 => 0x5f65741a5f44bc3c5e5372185df0d2065c9d736c5c39aeab5bd1a23f5b8dc5785b1c06ec59fea3615676c100555a96b954bb1490544efaa3544e4e27534161a952f6f62d51e4f42b51767a4c50026b9f4f8cd3264ee518c44e6bf0624c4804294aad11fa4a9270674989346a4835faca45526fa644d6f8ea44a5f17344237e2443d1f3c542a405a142853e27425af73541c45aa640d77b6d3f9720d23ed9e9073d14de5a3a5aa0103a4bf2053a4bcd383a0de23639292c6437f453d936ef63dd3573f06f3554e0e034ebde9934568ce433561fda327099bf304ae94d30452ffc2f687b5d2f3ec9d22eab98122e1a19cf2dd945062da249b92cf3cbc92b89e326
  | 5, 2 => 0x8b7b5dc789b81550898ed1ae87f2de2287759e628708d7f9860dc38085e0e928858a65bc857984ce856a9ceb8515a35884d64fb6843c2b3b821aa62681e1c528813a68fd80fe65347f9156e07f86773e7f4fc0787f25cc6a7e0bcba17da550897d1c07c37cfb1c3d7c6eaa127a8ea1da7a2bc9337a0fd6fb795a1fba78a7256b781e294b7803d67a77022bd07607b27275d0b7e4759f79dc74e9333b741406df73b395e6720e3b49704ef2a670486275703903af6ea9acbf6de9f1be6d683fcc6d297c9e6c007be76b9cb7266b95588d677aff7b6779efb1662e822264e9d73b641e1d0b63977f1e633bb2bb62bd18b762131b9460621fc7603e1a9d6020cd42
  | 5, 3 => 0xb448b408b3f4f2cfb2fc124bb2f496c9b2411c03b1bf514ab145a5a3b12af1b8b0a9493fafcfec19afb5a60faede5145ae6f40b7ad752bc3ab75fcaeaa8b200eaa13fbc2a96afb37a8937fe1a8783defa8703a10a82dd10da82b8015a8052659a795fa40a67896b5a63af4a1a4cde2e7a3918e4ea3777ed2a34d6706a2e5a51ba2cd25dfa2742ac3a1e467b8a052eeaea0529d949fd4365a9f5364589f20f8c09e4948999cacf2c89ca4dfa19c12f4339b1169a89af590a8996f9b4298f6fb33988855f597c42eca97a4610d970e20b195c4e6fd94cda56693a673fd9203817e91ea500a90c404f8909d717890743a938ef4387d8eaa9ad08e4924668d30bce7
  | 5, 4 => 0xe0c77ae5defc1a2bde660054dd996b19dd08a4b6dc4e0d44dc078f9ddb471a7ddadf2ccfda185cebd9e4bbb1d8fc3080d7f5511bd7217c63d64062b0d63208a4d5989d5ad58a65e9d49d26fad48667c2d3a6bcc7d150430ad0dab696d0bc4b28d0258244cfc54451cf497573cf3b1ec5ceb42e70ce5bb87ccdb329cbcc2e2f59c9ef401ec939a4cbc8f3cca6c89248a0c81c4140c774e515c7374301c6e41f29c6cf0029c452fbe0c3abbc83c3783498c2b25e22c1ed3a8fc1212bf3c08dfa33c002920abf9c4083bf97bae3be0f87ffbd6c4547bcf7597fbcc71c99bc898e41bba99d51ba65a208ba391b8db8b00e46b7a6d249b76cde28b6a5cb97b50af426
  | 5, 5 => 0xff4aa1edfee1a2d7fe63328efd7f1947fba093abfb8239bbfb4e5ac6fa833020f998fba6f95c51d2f89d8546f7d5b32ff7cea1e1f6d7bf4af52675d8f4a7c461f3c97e9df2f3ed95f1c4d328f147d63bf0e158bdf0b78c33f035d439efc75a5aee1c10cced436a49ed267374ec1971d4ebc2ee68eb3df1a0eb18ba1ceacf5e75e8da7f5de8b7f7ebe82d74dae726d19fe7033ddae60e1ae9e5c4d02ee52a7e32e444544de4002f75e3bd17bbe231a4bee1fd3f30e1e4cdc0e1dd93dfe18a4893e0d2cbbe
  | 6, 0 => 0x233e3cae22db36ae226651e721f898c320f8cee72034be7f1f9f9ad51ec46d371e20ac6f1e03f1c71dd343ee1d2a58f21ca9f0671c0e46851bbfa29319b565d919715fcf1943b97d18fe98be18ee2d6218ca03a417dfa02517b72a4317b655ee176efe05176294b516c23c9a16c101f216849a86162b5d691498939e13afef9c113a7a9f10dcc65110bc82da0fd3fb870fcf02680f0569e00efa62fd0d448b8c0c8c108c0c6b0b150b9b72f30b96ad760b4da78a0b1005760b039c2609f70e0409e2d53208a6e865088abbf6080cf65d07ff8c3a06ff303406d489cd058cb9a1043edab103c03f7a03b9e6c2033794160333cd4f032ffec9018e738800e7175d
  | 6, 1 => 0x455b36c445526fa6446cb85444406da443d1f3c542d60a664224afd741c788de4199e8ef41782dc641198cc13fff155e3f7531833f1c20c33ea55e613e414f1f3db5c4253c512cd83bfaa96c3bd373e63b4545c83b0dd7453a0ce6ab398f139f39063f40380ac8e036f9648336e630c336c831cd35e61fde35690c98347c0f51347536ab33f562683330c95132f4f89131e13efc31d5c3b231c95a623173b69d30d7a01830a2e4e0309e0d88309c0ce3309ac3612fedbdb42ca746b12c85c8482bffea862be23d4d2bb691f42b765e762ae876432a3ca20f2a2c0b2428fa8eab27965c082742a8a02606041d255adc75255616f82453ce1923e195862397b8ce
  | 6, 2 => 0x6b029ee46a823af86a4ff64269be318a68cf341768a0cdff68632beb672fc07d66a04211662b8017661062df65eb532365788c1264904d8463891b3c620f562461f9b5fe61917c2060fb63be608a9f4d607f7a1e6011003f5f0e35915df0d2065cf26ea15c4194285bf04618597cd536589d0f0e5821cf97581566475810a0ca57f5b2e357ccb80256655af85592dd685520dbb9549c6b2f5485f4a05472438a543eb996540c34d85189b2b250908cc04fe29b994fa196b74e5e85e74e2c69704e0866dc4c8d9abd4c89cfa04bd84eaf4bb9f4bf4bb708f84b96ba544aed78b64a70dfc04a06626949310f4348e6532b48d8c6a448b25dcc48ad984f483ef700
  | 6, 3 => 0x8e525c5e8da777998ce20b168c26b56e8c218fa68b03fdee8a2be46488f6780488f1c892884d673a884046a3882c0edd8741ab5e87271ee186e09c9386b8280d865d2c6485fd3e0485abab73858c9be4854eb8a484dfda7984a238658448fb4884443c84830753fb82b6317d8082a4517dcc33bc7cca612d7c7834747c77e20a7bcd164e7b62296b7b4d420b7aa9ae6b7a2fde8079c09e6279b910d279b44b55797a2a4579213a05790cef2a78ea5ebf78228bab7814abe37731c92f77049cf4750af48174e1340973c6f5fc730b78d6725c7890720e8b3271dddd59714d9ca8709b8e916fc7bc226f5b014e6e80dd216dc8bf2c6cb2bc186cadf69b6bb43912
  | 6, 4 => 0xb3700d85b3201203b27bb531b25e0b83b25ab3acb1ef91a4b1a7d5e5b099dacbb0588846b02713bab0030e90afb5a60faf77ca68ac1b3a35ab97c7faab53c1f0ab261b9eaae0fadfaaa6b8c3a9f111c5a962e3a7a949b59aa7b09c14a59251bda5170262a306559ca304c2b8a2a8f4e7a292d48aa248c500a2204af1a1ae35509ffedcdb9fcf63619fc48e2a9d0a80149cf465ba9cef1a329ceabd0b9cd8592c9c0cf81c9be2b2e89b89bde99a894a8699ffdb2c9953c1c498e1925598b6ee8498b6ebee98a8847597182c8a96d18d519643a50e95b3f9e79560467f9490e4e7943ae17f9409aec99370d5a992716bf8914a00fb901636a28f31d1008e59caee
  | 6, 5 => 0xd73a9255d54d5e5cd467c2f0d35a8fe7d327a0b7d2ee1009d1cd3705d1a6b91bd15793a4d087c082d023b140cf982646ceaa3ac2ce399999ce2e9e1ece118e6fcddd0b8dcdc70e88cc0e6fe5cbe7d76ccb7175c0cb100c80cae8a161c8dee06fc7a494d5c74b6eb9c6d77658c666839dc63f6d76c62e3ea9c5ea55e1c5132b72c4d85ad8c4d75ab2c3cfc1adc3b825d3c3abbc83c2806fa9c27d2582c18ac965c00b1552bfa75091bf6d94c8beae2a9fbe89a8d2bdaee5b1bc7c23c6bc0e6d45bbdfb473bbc468fdbafad075b9bfc0bcb9b45833b972ba21b90b5ee0b8b5449cb8817721b828b676b7e8663eb73ff36eb6f66483b6af038fb5209ecfb448b408
  | 6, 6 => 0xf75aee33f71415e3f6e2df4bf672afa5f66b0519f55f493df4fe3a72f4881ecef3c94952f385220af36c5683f31d601ff261da63f16a5c7ef0423d89f03f79b7efc58a0aefb0b76eef8b1f5cee9a3e45ecdc9aa5ec4aaf37ebdde8ceebaefa78eae34048ea7f712fe9fc872ce9eab42de8d83ed1e8bbef26e847bd19e70fa72ae707fc9ee7033ddae6211bb7e5ee96f9e54f670ee4b4ab42e4a80ae3e2fed1e8e252e8b5e183f8d8e0c012abe00ece27e00ecb91dfeac8fddf3735cadeb92c70dd996b19dd2e4048dc5800a5dc3fd92bdbf71ed5dbe8c48adbe65d0bdb8037cddb4b17dddb137164dacc58e3dac8b54cda363fe2da0547a8d9203cc3d7457652
  | 6, 7 => 0xff975a82ff809619ff30b509fd4f6edffc7768cdfc649d19fba093abfa833020fa458e0cf9d87793f9d09c13f96a02dff8cb3ae5f882a432f80de238f7f2c500f7cdb544
  | 7, 0 => 0xfdf6ec6cfd6d7d12f9219bcdf115197fef945754ea4e3e79e96adfeadc5800a5d84ed5efcd2bd370bb3a59e8b9f5ec8eb89ae6efb88e7d9fac1fffb2ac1b3a35a92b7524a4e5cfaca21300479e7b792b9409aec98f4fdf338d99ad0a8b03fdee8973a60385d3f3cd7d2307bf7b4d420b6c148a4b6b6d2e206304fc685f0e3591586bdc584bd84eaf4a7d49104a759e844a70dfc0466c73ce42a4d7b03eedd9b33b0dd74536c831cd33f562682957f7c71f7c0f2b1b5608241a38d81417b655ee0f0569e0033d054702274ca8
  | 8, 0 => 0x9e7b792b0c99170a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x68452a3
  | 4, 0 => 0x9962452a4826f5d3b468452904457453b1c482684f2a48e724f29462452a064826d5d3b45e57453b462573b25482682926457453b3246257452b4826d4f2b46257493b4827229264
  | 4, 1 => 0x826846294625a573b4
  | 5, 0 => 0x998829231c5995745291c5624f3f2b1059c825f3f235998262512959988714f3f5625a4f3f3b582684f4b2959982684f29599824f29175996c4f29105624f3b2928582624f2b035825d3b322959c82624f3a5624f453f035
  | 5, 1 => 0x9c624f3f0b5995e4f290b599756229235996245290b5995e534f29582574f3b1c5a0995e4529599624f472959982683f23599625a4f3f5998271544f59b99624529599624f29285624f452906588624f29065994529231c5
  | 5, 2 => 0x99623f252359962573f2559c624f3b10599624529025623f3b2310582684f290454f45291c0659981624f295997e714f295624531290659c823f231c562453f2306599624f2925588623f230656257453f0659c622923105
  | 5, 3 => 0x9c5f4f453f582623f2b23599885e4f295824f4b291859982624f2a599886245295624f473f065684f29100658e625d3b29599826c292359982623c235994f29251c575624f29065827129230659962312925599624f29205
  | 5, 4 => 0x99714529235995e57453f5826c4f2906599887129235a382624f29599684f453f5996245291f59c824f3b32599624f290d582623f3b1d5624f3f250659c82624f2b5824f2b291c599824f291a5826246290659c88624f3f5
  | 5, 5 => 0xa09962452959c75624f3f599624f493f57e624f3f3b58e624f3f2b59982654f2959c82623b23582623f3b2659c7e624f2959c824f291958c624f3f3b59c4f453f1c59982704f295624f493f3b5995e45312959962453f3d5
  | 5, 6 => 0x994f291c0b599534f291c5a09945291c599623f230b599624529045624f453f2b599714f292558268292306582724f2b295624f2910035996c4f452959982623f26599624f290b5714f45290659c7f624f2959c5e4f29105
  | 5, 7 => 0x624f3f0b06588623f3b23562534f3f0659988624f295998e623f23599713f2310582622b29265625d3f3b1059c6245292359c8862292359c8e624f3b59962452e295993329231059987624f29599625c291058e623f3b235
  | 5, 8 => 0xa382714f2958e624f3f065714f3f1006599884f291c59c825e29235a099623f25582674f2906599625d3f1054f3329100659c624f453b59c82684f295625d593b295996d4f2910562453f3b23562292310065a1996245295
  | 5, 9 => 0x8482684f29588624f3f065624f403f3b59957453f1c599824f291b59c5f4f2910582724f290659c624f2925582654f290359982644f295996c4f3f105684f4529065624f3f3b285624f3f3b0958262292303582625d3f2b5
  | 5, 10 => 0x995e2923105998262462959962512910599624f290c5995e534f3f599714f290b5997e4f33295a09971452959982625b29599684f2910562574f3b10599826229275997e622923599826241295624f3f3b255994531291c5
  | 5, 11 => 0x9c5e4f452959c824f291857e624f29065a682684f2958233292306582625c2906582622926065997e604f295997e714f3f582684f2b29599826d2923562453f310659c4f291c105997a624f2959c82625d3b59c623f23105
  | 5, 12 => 0x8262423f3b59988714f29582625d3f065684f3f100658e625d3f3b5826d4f2906599826c3f235824f3529065624f452903599826e4f2955e4f291006582574f3b32582713f2306599623f312558262574f2b5624f2b29285
  | 5, 13 => 0x824f3f340659988713f235998262423f59c82654f2959982682923599625445315996257453b5998e625d3f5825e4f2903582664f2906599906245295994533292358262463f06599883329235624f2b291059c825f29235
  | 5, 14 => 0x624f3f3b0b5996d4f45295a062453f3b59c824f3f19599824f2d2959c8229231c59982704f3f599825e5c2956245292306588622923065625745290659c624f290b59971453f235994f2918105a09c6245295625d453f3b5
  | 5, 15 => 0x99622923105825e2923065006257453b4714f453f0659c5e4f3f1059982634f295994f2916105996229252359c824f3b1c59962572925582684f290659975714f295a6824f29185824f322b2954f453329065997e5e4f295
  | 5, 16 => 0x99534f3f1c5a19c624529582724f3b295997a714f2959c88624f2959c5f4f4529582622b2923599714f3f255624f472906582683f230659982674f295624f3f10035996c4f453f5624f29280658e62574f3b5994f3329255
  | 5, 17 => 0x82623f2b2659c62453f2359982724f295995e45292359c88623f23599885e29235995e5745295996229250b59982292318599684f45295624f29100659962453f2e588624f3f3b59929231c10582623b291d5624f2925065
  | 5, 18 => 0x9c825e3f235998c624f295998229231659c75624f2958e624f2b2954f291c10065625d593f3b582623b29265825e574f3b5825f4f2903599624f290f5826257453b59983624f295623f23100659971544f4559c4f45291c5
  | 5, 19 => 0x624f452b295824f291c035684f453f065997e624f29599624f291159d99624529582623f23035a382714f3f599824f2919599826229265998262291e59985624f2955e4f45290659986624f29582624f2a065824f2918065
  | 5, 20 => 0x99825c291c5998262413f599624f291458262292306599824f35295994f33290b5997f624f295a0994533295824f29160659c5f4f3f1059c624f3f25599824f29155996229230b582625b3f3b5995e4f2925599625329235
  | 5, 21 => 0x9c4f3f1c10562594f3f3b5624f290b065998762292359982664f29562534f29065a06245290659971292310599714f3f0b5825e4f2b295a0996045295a09971453f5997e4f291c599684f3f105994f4529185825d583b295
  | 5, 22 => 0x99826e4f3f599884f33295714f29100659962452923562452906045624f3f2b285998862292359c5e4f453f5a0996229255994f45291659c824f3f1859c82624f36599824f3f34582625c3f0658229231c06599622927105
  | 5, 23 => 0x82625d2b295
  | 6, 0 => 0x9982624f4a296009c82623f23599624f3829106999782714f2960099825e292350099714f453f59971624f3f1069e9982624f29699624f4b29106009982684f29599825e4f29066a299624f45296008262574f3b582624f3b2b2969c82624f3f10699825e4f29106
  | 6, 1 => 0x998262544f2969282624f3f3b6998a82624f296a19c82624f2969982624f29056a69982624f2969682624f29066a099624f291069982624f2b29699624f4529236009c824f291c59c9282624f2969988624f292369962574f4529600624f45290659982716c4f296
  | 6, 2 => 0x9c82624f3f2368482624f3f0669c99624f453f6a79c82624f29699825e4f2923699826245292369982624f290860099624f2910599825e574f29600825e4f2906599888262292369982624f29136998262574529699827c714f2960099624f292559982624f3f2e6
  | 6, 3 => 0x9982714f453f69982624f292260099623f231059c82624f4c296a59982624f2960082624f2b295999382624f2969982624f4829699624f3f100668262504f290660082684f3f0659c82624f29036a699824f291c6998f82624f29699824f4533296a69982623f236
  | 6, 4 => 0x995e4f45295998262382923699624f2c2910699824f4b33296998279714f2960099824f29185998271623f236998b824f291c69982624b2923682624f4529066998b82623f23600994f291c1059992624f291069c827d624f2969962524f291069996624f45296
  | 6, 5 => 0x99624f31291069982624f2910699624f3f231069982714f4b3f69982714f432969962574f3f10600624f3f10065999882624f2969982624f29256a6997c624f2969c9682624f3f6a0998262292369982624f4c3f69976624f45296009c624f453f59d9982624f296
  | 6, 6 => 0xa699624f453f6a09982604f296a09982714f3f69c827c624f29682624f3829066009982622923599624f45442968271624f3f066009c825e4f3f50099824f2916582624f4b29066998273624f2969982624f2906699826a62292368b82624f3f066a099824f33296
  | 6, 7 => 0x998d82624f2960099624f290b599824f291c066009962534f29500a0996245295a282624f4b2969982622e292369982624f3f3e699824f291c1069982623f23066827c624f3f3b6a082624f290660082624f3f035a89982624f2969982623f2310699826c624f3f6
  | 6, 8 => 0x82624f3f100669992824f3329699827b624f2969982624f2923682624f290604600997e624f3f599624f4b45296998268624f2960082624f29065998b624f453f6009982625c3f59c82624f453f6a69982714f29600998229231c5999282622923699825e4f45296
  | 6, 9 => 0x99825e4f4b2969982623129236998b825e4f3f6997c624f291060082623f23065a099624f452969969624f2910682624f3f3b376998262554f3f6999282714f3f60099714f291059c8279624f29699624f45382969982716b4f3f69982624f302969971624f453f6
  | 6, 10 => 0x998262564f2969982624f290b6a099825e4f296a6827c624f296998262534f296a0998262452960099624f45295009988624f2959982624f2924699825e4f382969b9982624f29699824f29231c69c82624f4b3f69982574f291c600824f291c0659282624f29066
  | 6, 11 => 0x99624531295009c825f4f3f59979624f29106009962453f23599624f3f3b106009988623f23500996257453f582624f31290669b9982623f2369982624f433f69c99824f3f1c682624f3f2306699624f453f0668262574f3f0669c99624f29106a49982624f296
  | 6, 12 => 0x9975624f2950099827129235a682624f3f3b699624f29100e699624f4b3f106998262504f296009982684f3f582624f3f3b2b69982714f29066a09982624b296998276624f296a69c82624f2969982714f2910600994f45291c59992624f452969982624f29026
  | 6, 13 => 0x99624f4531296a099624f3f1069982624f452969982624f3f2b6998882624f2969982622923216009c824f3f1c59c9282624f3f69982624f4429600624f453f0659992825e4f29699827c622923699928262452969982716c4f3f6009c624f291059a9982624f296
  | 6, 14 => 0x99827b714f296998262453f2369982714f2923699825e574f3f6998982624f296998882623f23699826257453f699827c714f3f60082714f29065999582624f2960099624f3f2559982624f291f6a69982614f29699827c4f33296a29982714f29600624f3f3b105
  | 6, 15 => 0x82624f3f2b599827962292369982624f483f69982623f3b2368262504f3f0669982624f4b296998f82624f3f60099826c4f29599824f45291c6827c624f29066a699624f2910699825e4f3129699826245312969982624f3f3d69c998262292369982624f29006
  | 6, 16 => 0x9971624f2910699824f4b291c6998b824f3f1c69982624f4d2969c82624f290669982624b3f23682624f453f066998b624f29106a082624f4b296a09982624f2969c82624f291069c827d624f3f6998275624f2969c82624f4c3f69982624f4e2969f99624f45296
  | 6, 17 => 0x9982714f433f60082623f3b2359982624f290468279624f2906699824f38291c69982624f3f396997c624f45296999682714f2969982684f29066a49982714f29682624f3f3b066009c8262292359982623f3823699826a624f2960099714f4529582624f3f3b106
  | 6, 18 => 0x8482624f290669c99624f45296998262524f2969c827c624f3f682624f3f3806699827c5e4f29699826b624f2969982624f2e29682624f4b3f066998e624f3f3b6009c82624f3b59982624f290a699624f3f31106998280624f296a29c82624f296a099824f291c6
  | 6, 19 => 0x99624f3f0b582624f3f3b3069982624f2c296009962534f3f59982624f2907600a09962453f59979624f4529682624f3f3b236a19982624f29699624f453f3b699624f29100660082684f29065a699824f33296999282624f296a6998262292369c82624f29236
  | 6, 20 => 0xa299624f2910682624f2906056a682624f290669992824f291c699624f4b453f6a79982624f2969982714f291669982624f2f29682624f2b2906600994f3329105998b8262292369c99825e4f296a69982714f3f6008e624f3f3b59982714f452960099622923105
  | 6, 21 => 0x99827d624f2969982714f4b29600624f453f3b59962574f2910600624f29100659c9682624f2969982624f4c296a49c82624f29600998e624f3f50099714f3f10599826229232269c8279624f3f6009c624f452959982624f290369982624f3f3069982716229236
  | 6, 22 => 0xa09982714f2969f9982624f296009988624f3f59982625c382968271624f290669982624f3f246009c825e4f29599824f31291c6997975624f2968b82624f29066a6a282624f296998277624f2969982574f3f1c69282624f3f0669982623f3123699624f2923106
  | 6, 23 => 0x99824f332906682624f3f3106699824f33291069982622923066a0997e624f2968e82624f3f3b69962544f452969c99624f3f1060082624f29035998262292310699826c624f296a699624f452969982625d3f3b6999782624f296a0998262453f6998278624f296
  | 6, 24 => 0x997e624f2959982624f2921699827c624f2969996624f29106a699825e4f296998b624f452969982714f3f1060099823329235998269624f296009982625c29599624f29100b69c82624f452969982624f29126999182624f296009962453f315a99982624f296
  | 6, 25 => 0x99827c623f2360082622923065998262554f296999282714f296009c624f3f105998274624f29600995e4f29105009982713f2350082625d3f3b59982716b4f296999482624f29682624f453f3b69971624f4529682624f2910066a2998262292369982714f3f066
  | 6, 26 => 0x82624f4b3f3b69982624f37296998262574f3b6a282624f29066999082624f29699824f33292369982625c4f296009982625d3f500824f33290659c82624f4b29699827c4f291c699624f453f3160099826d4f2959c99825f4f296998b825e4f2969982625729236
  | 6, 27 => 0x99624f45290660099826c4f3f58268624f290668262574f29066827c624f3f066998262453f3169c9982623f23699624f45291069982714f3f236a09c82624f296998982624f3f682625d4f3f3b60082714f3f06599624f4529256996257534f2969a99624f29106
  | 6, 28 => 0x994f4533295998482624f2969982624f4e3f69f99624f453f6009c825f4f29500996245292350099886229235009962574529599827e624f2969982624f290e69982624f29016a082624f3f3b69b998262292369982624f432969c99824f291c682624f2923066
  | 6, 29 => 0x9996826229236
  | 7, 0 => 0x99827c624f3f60082624f29065009982714f3f5a29982624f2960099824f3329500998262292359982624f290669982624f291069982624f3f316998271624f296998b82624f296999282624f3f60099624f29105a69982624f2960082624f3f3b5a09982624f3f6
  | 7, 1 => 0x9982624f295a09982624f2969982624f38296998271624f3f69982624f4b296998b82624f3f60099624f3f105a69982624f3f69982624f45296009c82624f3f50099825e4f295999682624f2960099624f452959c9982624f3f69982624f29236998262574f296
  | 7, 2 => 0x998279624f2969982624f3f3b69c9982624f2969982624f453f699827c624f296009982714f2950099624f453f59982624f312969982624f3f236998262574f3f60082624f3f0650099824f291c5999282624f296009982623f2359982624f3f0669982624f3f106
  | 7, 3 => 0x9c82624f2959982624f3f3869982624f4b3f6
  | 8, 0 => 0x9982624f2959982624f3f5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaa0000a0a000015554000000000002aa800002aa800005151000051510000a0a00000a0a00001111000011110000088880002aaa8000050500000505000000aa000000aa000000015555555400000002aaa80000000000050505050000000008888888800000000141414140000000002a802a8000000000005555
  | 1 => 0x8080808080808080404141404041414080808082828282805500550055005500aa00aa00aa0000015401540140014002a802a80088008805500550000000000880088aaaaaaaa01100110011001100220022000000000005555500055555000a000a000a000a00015555555555540002aaa8282aaaa8000555500005555
  | 2 => 0x808000008080000054545454545454548aa88aa88888888911155551111555522222222aaaaaaaa444444454545454488888888888888891110000555500002020a0a02020a0a04040404141414140282aaaa8282aaaa85050505555555550a0a0a0a0a0a0a0a14141414000000002828000028280000404555504045555
  | 3 => 0x8888888888888889111111111110000222222222020202044444444040404048888888800000001111110011111100222220202222202044440000444400008888000000000001110111011101110220022002aaaaaaac400440044444444880088008800880110011000000000020202020202020204040404000000000
  | 4 => 0xa0a0a0a0a0a0a0a141414141414000028282828280028005050505010101010a0a0a0a00000000141414001414140028282020282800005050101050501010a0a00000aaaa000141400001414141428280000282800005050000000000000a020a020a020a02115151514141414162a28282a2a28282c444555500005555
  | 5 => 0xaa00aa00220022015401540000000002a2a2a2a282828285454505054545050a8a8a0a0a0a0a0a15151111141400002a2a0000282800005400540050005000a2a2a2a2a2a2a2a345454544444444468a8a8a8800000005151111151511111a2a20000a2a2000141415555414155568282aaaa82828285050505055555555
  | 6 => 0xaa22aa22a222a2235445544540414042a88aa8888888888d511551100000000aa220000aa2200015415541554155416a802aaaaa802aaad500550055555555aa00aa00aaaaaa015401540155415542a802a802aa22aa25500550055055505aa00aa00aa00aaab5401540154015402a802a802a8000005500550050005000
  | 7 => 0xaaaa0000a2a200015554000141400002aaa8000088880005555000000000000aaa2aaa2aaa2aaa35544000155440002aa82aa82aa82aa85550555055005500aaa0aaa0000000015541540155415402aa800002aa800005544550055445500aa80aa80aa80aa815445544555555556a88aa88aa88aa88d511551155110000
  | 8 => 0xaaaaa0a0000000015555111155540002aaaa0202aaaa0205555404055550000aaaa2222aaaa22235554444444444446aaa8888800000005555050555550505aaaa0a0aaaaa00015554101155541012aaa8002aaaa8002d555000055555555aaaa0000aaaa0a0b5554000155540002aaa80002aa800005555000055000000
  | 9 => 0xaaaaaaaaa0a000015555555511100002aaaaaaaa02020205555555511111111aaaaaaaa0a0a0a0b5555555400015556aaaaaaa800000005555555055555550aaaaaa22aaaaaa235555540155555402aaaaa802a802a805555550000000000aaaaa2a2aaaaa2a35555414155554142aaaa8282aaa80005555505050505050
  | 10 => 0x2aaaaaaaaaaaaa805555555555555050aaaaaaaaaaaa22235555555555540002aaaaaaaaaa82aa85555555555115511aaaaaaaaaa2200015555555554015402aaaaaaaa8a8a8a8d555555550505050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8c49583170678efbe26f3a2d1d05572708015010604282f14249302411051422acc9983170378e3ae8ee3a391c075707bde9d83170778e3aeaefba793c075f078c48182170278e3aa0663a091c05470704001821302708d1000610050d014224bde9c83150758e2aeaefaa793c065f0731a1c010005000c14a898074210218201d685001304602d98225b24539050a21f7fa88a3123d0c0ab9a6cedb6c2a6b0d421200820208000011004482402820088448082110250c0aa0260a090c0043050400082110250800000600010c00420473b28082021800001980c4d2602a2808576a0001100c00089024c2c328202a01b5e8882110350c0aa8a68a592c024b05
  | 1 => 0x240810010c1040000040150002073b7c19606d820c55b99c5f6e12ab87873b7c19606d820045b99c5f2e02ab8585f6e764dbd4e53d99635f3c73bf52ae14a06764cad4a53d11611718613f520e00c4c764dbd4653d9863533051bd502e15b6e764cad4a53d99631f3c633f528e10804764cad4253d10611310413d500e0f7fabeebbb3f5ddbbda6dedf6ffb6bad04003649b90651d1040410050bd102a000003648a90251d10400100403d100a0ffefda75f57f9efbfefffbff3d777f6753264244854810c11611c1c621702860fffbd8b3727f8efbfbeffeff7d2f7f2ffffbd8b3727f8efbfbeffeff7d2f7f2fbde9d83170778efbeaefba7d3d075f27
  | 2 => 0x2408080041000000000002800080fbffc3d6c7d8b6effff9effef17ebd7bfbfff7deefdaf7fffff9fffef3ffbdfbffffd9b776ffaefffbfffffffd2fff7fffffc9b756fdae2efbffeffbfc2eff5fffffc9b756fdae2efbffeffbfc2eff5ffbffc19646d8a62efbf9effaf02ebd5b421601860688200411104582c028a0588c48182170278e3aa0663a091c0547078c48082150258e2aa0662a091c044707ffffdbf7f7ffbefffffffffffd7fff7ff7ffcbf797fd3ccfffbfcfffed7afb7d73b7c3d687d830c55f99c5f6e17ab8780005435485c030c54619012481509070421603c68788300415104582c078a058bde9da71f1779efbeeefba7d3d575f27
  | 3 => 0x4003e69b92759d1040610050fd142a400003648a90251d10400100403d100a004003e69b92759d1040610050fd142a400003648a90251d10400100403d100a000003648a90251d10400100403d100a000002e68892159000402000006d0408404003e69b9275910040610010ed1428400002648890051000400000002d0008000002648890051000400000002d0008004003c2938274910000610010e814284f7fa88a3123d0c0ab9a6cedb6c2a6b0d0400082110250800000600010c004204000008200021080000020000040040040000000000000000000000000000000004003c2938274910000610010e81428400003408280241100000100002810080
  | 4 => 0x8c483c297827cf3aa0663a091e854787080034086802c330004030001285048288003c286823cf322042380816854586884834086802c73aa0603a0812850583080034086802c330004030001285048280002c284821cd22204208080680458600003408280241100000100002810080884824084800c72aa0602a08128405834212248a0a0841001100448242a8208884482c2918254d0aa0260a090e80438500002408080041000000000002800080000024080800410000000000028000808848082040218e2aa0622a081404450773b7f7deafda71d55f99d5f6e3fbb8f873b7e7de8fd871c55f99c5f6e3fab8f8bde9fe79f977dffbeeefba7d3fd75fa7
  | 5 => 0xa09181924290a42669c80c38c00a951a000101104080a02440480020800094128c483e69f927dffba4663a0d1fd547a78c483e69f927df3aa4663a091ed547878c483e69f927df3aa4663a091ed5478700003648a90251d10400100403d100a000002648890051000400000002d000808000082040218c222042080804004506fffffdbf7effef3efbfffffbfeafffdffbfff59e6edae73efbf9fffaf2afbddb0805751c6cc2e33442593120928594d2fbffe59e4ed8e72efbf9effaf2aebddb4216258e0e88610411104582c2a8a0d8bde9fc397877cffbeaefba7d3f875fa78c497c397867cffbe26f3a2d1f8557a7fffabcab7a3fcf3ab9e6fedb7eaf6f8f
  | 6 => 0xfbffc9b646f9ae2efbfbeffaf42efd5f884d493444e1ae2ee27b2b289404d557fbffc19646d8a62efbf9effaf02ebd5b0805411444c0a2244259212090049452421601860688200411104582c028a058f3b7cbf6c7f9bce77fdbcdfee57afd7ebdf9d9b372f7aeffebefbe7dfd0fdf3ff7fb89b352bdac2ef9eecefbec2aff1fe29389b242b9ac2679ca4cbac42af51ea4d989b352b5ac2ee9ee0e39cc0ad71fa49189b352b5ac2669ce0c39cc0ad71ef3b389b242b9ac2679caccfae42afd1eb5f989b352b5ac2ee9ee8e79ec0adf1fa09189b242b1ac2669ca0c38c40ad51e001101924280a02441480420c008941a8001093040a1ac26604a08288400d516
  | 7 => 0x421627ce8f88710415104582c2f8a0d80004274c8d8071040410010082d080d0421627ce8f88710415104582c2f8a0d80004274c8d8071040410010082d080d0fffffdbf7effef3efbfffffbfeafffdf4216258e0e88610411104582c2a8a0d8acd9bdbb7ab7ef3ee9ee3e39de8fd79fa891bdba6ab3ef3669ca3c38d68fd59e080135186882e3344048302092859492a091adba4ab1ed2669ca0c38c68ad59e0010258a0a80610401000400c2888098a091affacbb1fd266dca0c38c6dad59ea491bdbb7ab7ed3669ce1c39ce8bd79effffc9b756fdae2efbffeffbfc2eff5ffbffc9b646f9ae2efbfbeffaf42efd5f4a17419646c8a224535965a2d02cb45a
  | 8 => 0x804374ced82f3340450310092d584d2421637ceaf8a71d515105586c3f9a0f846163fefbfaf791415165583cef9e2dc421637ceaf8a711415105582c2f9a0d8fbffe7decfd8f72efff9effaf2febddbfbffe7decfd8f72efff9effaf2febddb0805675ccdc0f3244659212092d494d273b7e7de8fd871c55f99c5f6e3fab8f8421767de8fc871c5571945a6c3f8b0f8421627ce8f8871c515104586c3f8a0f8533667ce8fc871c51711c5c6e3f8a8f8f7feafef9fbd7d0ebdb6cfdbeefaebdd73b6a7ce8f9871041d90c5d2e2faa8d8421627ce8f88710415104582c2f8a0d8001427ce8f80710405100500c2d880d8001427ce8f80710405100500c2d880d8
  | 9 => 0x805775cedc2f3f54659312493d594f20805775cedc2f3f54659312493d594f20c057f7dfde7fbf5465f31259fd5d6f6fbfff7deefdaf7fffff9fffef3ffbdfb7bb7f7deefdaf3f55fd9f5f6f3ffbcfabdedff7dfdf7ffffeeffbb7dbfd7dff70805775cedc2f3f54659312493d594f2eedfbfffffbfff3efdfe7fbbdefff7dffbffeffecff9ff2efffbeffaf6fefddfe297affecfb9fd267dda4dbac6faf5dea095affecfb1fd266dda0d38c6dad5de0005275ccd80f1244458012082d094d2ffffffffffffff3efffffffbfeffffdfce5e3fefffafff3eb5767f8bdefde7df4a1637ceef8af33415507582d2fda4da8c4c3f6dfda7ff3ea4763b099ed5c7d7
  | 10 => 0xea97fffeeffbfff77fdb7dbed7fff5fece5f7fffffeffffff77f7fafdffdf7fffbfff7deefdaf7fffff9fffef3ffbdfb4a1777deefcaf3f5575975a6d3fdb4faacddfffffff7ffffefff3f3ddfdfd7fffbfffffeeffbfffffffbfffef7fffdff4a1777deefcaf3f5575975a6d3fdb4faa895fffeeff3fff76fdb3d3cd7dfd5feffffffffffffffffffffffffffffffff8c4d7f7dfde7ffffe67f3b2d9fd5d7f7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x14000202880102042842804000154200140002028801020428428040001542001400032288414a04284284404035420004000000800000040042804000144000040000008000000400428040001440001401a3228dc14a8428428440d035c2000001a12005c0488000000400d02080001001a3220dc14a8028000400d02182000001a0000580008000000000900080002a03fd7967f8fce382086d32f6a2b0d02a025c596238b46382086932268230d02a0214106228b02382086030208230502801ed6905f0dcc202004d32f620a0c00001e96905d04cc000000d02d62080800003ec5165a0a4a002080022b602a0100001a12005c0488000000400d020800
  | 1 => 0x102deb6b0dd54ed028001f06d72183801001a3220dc14a8028000400d02182000001e96905d04cc000000d02d62080810003ec5575a2a5a8021c0022be42a41100024c557022a528021c00222e422411000204147022a128021c0020284224110002001470022128001c000008420411000000041002010800140000084004002a03fd7967f8fce382086d32f6a2b0d00001ec4105a0848002000022b600a000000000000000000000000000000000001401eb638dc14e8428428442d635c2000001e8410580048000000002960080003e03ff7beff9fee7aa4aed72f6b7f2d01401eb6b8dd14ec428428d42d635c2801401a3228dc14a8428428440d035c20
  | 2 => 0x8e950040000209002462140382000284712affbff7fdf6ff9b99c3f87dfeb97b702821094720a2129919c208108ca14371683b3b6ffcb6badb9dea4c1d8ffd6372a83fdfd77fafdeb939c6db3feeab4f72a821494722ab12b939c60b128ca347702821094720a2129919c208108ca14372a825cdd723ab56b939c69b32eca34f706821094f20a212d91dea0c108de54372a821494722ab12b939c60b128ca3470142deb6b8dd54ed428429f46d735c3803a2fff7b6ffdfef3aa087f36f7a3b3d0102deb6b0dd54ed028001f06d7218380102c0202080502102800120401010300002c48490014045000001b0607000180142deb6b8dd54ed428429f46d735c38
  | 3 => 0x8fd7def6b8df5ded66e63df7ef735ebc8fd7c4e4b883596566e63db7e27156bc8fd7c0602882592166e63d27c21156b48d57deb6b8dd54ed46c639f4ed735cb88d57c0202880502146c63924c01154b08fd7c4f6b8875de566e63df7e67356bc8ed7c4c49803494564663db7e271469c8e97c4c490034945246215b3e270029c8c17c0000000400104421120c01000908fd7c072a8875da566e63df7c61356bc8ff7fff7beffdfef7ee6bff7ef7b7fbd8fd7def6b8df5ded66e63df7ef735ebc8fd7c032a88555a566c63df5c41354bc8d57c0202880502146c63924c01154b08ed500400802090064663c07820146848c550000080000004446380480014480
  | 4 => 0xfefd21494f22ab12fd7ffe0f928de7c7fefd21494f22ab12fd7ffe0f928de7c7fefd01084920a110fd5f7e0d908dc5c6fc7d21094f20a212dd5ffa0c908de5c3fc5d000849002010c55f780c9085c4c2fefd21494f22ab12fd7ffe0f928de7c7fefd21494f22ab12fd7ffe0f928de7c7febd21494722ab12bd7bd60b928ca3c7febd25cdd723ab56bd7bd69bb2eca3cffebd21494722ab12bd7bd60b928ca3c7febd21494722ab12bd7bd60b928ca3c7fc1d000841002010855b5008908480c2fefd21094f20a312fd5ffe0d908de5c78d57deb6b8dd54ed46c639f4ed735cb88f97def6b0df5ded26e215f3ef721abc8d57da3228dc54a946c63964cd135cb0
  | 5 => 0xed7fc12828a0d0215fde3b2cd019d5b2ed5fc0282880502147de392cd011d4b2ffffe1696fa2fb33ffffff2fd29df7f7feffe5cddf23eb57fd7fffbff2fde7dffeffe1494f22eb13fd7fff2fd29de7d7ffffe1696fa2fb33ffffff2fd29df7f7febfe1494722eb13bd7bd72bd29ca3d7efffc12828a0d1217fde3f2dd019d5b6fefd21494f22ab12fd7ffe0f928de7c7fc7d21094f20a212dd5ffa0c908de5c3fc5d000849002010c55f780c9085c4c2febd21494722ab12bd7bd60b928ca3c7febd21494722ab12bd7bd60b928ca3c7fffd3b7b6ffebfbafffffe4f9f8fffe7fffd21696fa2bb32fffffe0f928df7e7fefd3fdfdf7fafdefd7ffedfbfefefcf
  | 6 => 0xffffe1296fa0f333ffdfff2dd09df5f7ffffe1296fa0f333ffdfff2dd09df5f7fd7fe1296fa0f233dfdffb2cd09df5f3fd5fc02869807031c7df792cd095d4f2febfe109c721e317bd5bd7b9d09ca1dfefffdfbeb8fdd5ed7fde3ffdfd7bddbeefffdb3aa8fdd5ad7fde3ffddd1bddbeefffffffbeffdfef7ffebfffff7bffbfefffe5ffbea7dfe77ffebffff67bf7bfefffe17baea7dfa77ffebfffd61bf7bfefffdffeb8ffdded7ffe3fffff7bdfbeefffdfbeb8fdd5ed7fde3ffdfd7bddbeefffdb3aa8fdd5ad7fde3ffddd1bddbeefffc13aa8a5d5a57fde3ffdd41bd5beefffc128a8a1d1257fde3fbdd019d5beefffc12828a0d1217fde3f2dd019d5b6
  | 7 => 0xfebfe1494722eb13bd7bd72bd29ca3d7febfe1494722eb13bd7bd72bd29ca3d7fc3fe1094720e2139d5bd328d09ca1d3fc1fc00841006011855b5128d09480d2ffffe17befa7ffb7ffffffffd69ff7fffebfe149c723eb17bd7bd7bbd29ca3dfffffe17befa7ffb7ffffffffd69ff7ffffffc13ae9a5f5b5ffdf7ffdd49fd5fefd5fc02869807031c7df792cd095d4f2ffffe17befa7ffb7ffffffffd69ff7fffebfe149c723eb17bd7bd7bbd29ca3dfefffc5feb8a7dde57ffe3ffff67bd7beefffc17aa8a7dda57ffe3fffd61bd7beffffffffffffffffffffffffffffffffffffe13befa5f7b7ffdffffdd49ff5ffffffe129efa1f337ffdfffbdd09df5ff
  | 8 => 0xfc5fc00849006011c55f792cd095c4d2ffffe5edffa3fb77ffffffbff2fdf7fffeffe5cddf23eb57fd7fffbff2fde7dffeffe5cddf23eb57fd7fffbff2fde7dffebfe5cdd723eb57bd7bd7bbf2fca3dffc3fe1094720e2139d5bd328d09ca1d3fc1fc00841006011855b5128d09480d2ffbffffff7ffffffbffbd7fbfffebbffffbfe5edf7a3fb77bffbd7bbf2fcb3ffffbffffff7ffffffbffbd7fbfffebbfffebfffcdd77beb5fbd7bd7bbfbfcabdffebfffdfd77fefdfbd7bd7fbfffeabdffebfffdfd77fefdfbd7bd7fbfffeabdffebfe5cdd723eb57bd7bd7bbf2fca3dffebfe149c723eb17bd7bd7bbd29ca3dffebfc108c121e115bd5b57b9d09c81de
  | 9 => 0xffffe1696fa2fb33ffffff2fd29df7f7ffdfc4ecf9837975e7ff7dbff2f5d6feffdfc06869827931e7ff7d2fd295d6f6fd7fe1296fa0f233dfdffb2cd09df5f3fd5fdebef9dd74fdc7df79fcfdf7dcfafd5fda3a69dc74b9c7df796cdd97dcf2fd5fc02869807031c7df792cd095d4f2ffffe5ffffa7fff7fffffffff6fff7ffffffe5ffffa7fff7fffffffff6fff7ffffffe5ffffa7fff7fffffffff6fff7ffffffc13ae9a5f5b5ffdf7ffdd49fd5fefd5fc02869807031c7df792cd095d4f2feffe5cddf23eb57fd7fffbff2fde7dffeffe5cddf23eb57fd7fffbff2fde7dffeffe5cddf23eb57fd7fffbff2fde7dffeffe1494f22eb13fd7fff2fd29de7d7
  | 10 => 0xffffe5ffffa7fff7fffffffff6fff7ffffffe5edffa3fb77ffffffbff2fdf7ffffffe5edffa3fb77ffffffbff2fdf7ffffffe5edffa3fb77ffffffbff2fdf7ffffffe17befa7ffb7ffffffffd69ff7ffffffe13befa5f7b7ffdffffdd49ff5ffffffe129efa1f337ffdfffbdd09df5ffffffc13ae9a5f5b5ffdf7ffdd49fd5feffffe1696fa2fb33ffffff2fd29df7f7ffffe1696fa2fb33ffffff2fd29df7f7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc2040001840000020818000410200004206000084080001080000000080000000e000000180000002800000040000000600000008000000080000000
  | 1 => 0x202060003840c00070810000e1000001a2000003040c00060810000c10100014206000284080005080000091000001020600020408000408000006103
  | 2 => 0x11a2060023440800468800008c102000a22060014040c00268818004d102000982100013040c00260810004c1000009220600124408002408100012103
  | 3 => 0x500c4040a00880c14011010184c20303090404060308080c04101818022030300440402120808040610100808203001a22060034040c004888180090103
  | 4 => 0x80044060e24080c1c2410103810203070144060e0288081c04101838062030700c4040e00880c1c0110103048202050984060a04080c140610102806203
  | 5 => 0xa0244061402880c24481018484c203090904041203880c24061010480a203090104061201880c24011018404c2030801c40410028800200310184005203
  | 6 => 0x480044065504080caa061019500e2032a01a4065113080ca20610114408202280144044d12080898041019300420326004406480108082c2610185810203
  | 7 => 0x8a0104071401480daa08101b54062036a0a2406d412480da201101254122034a804406910308092203101244022004809a4049013080d2008101a4006203
  | 8 => 0x11500880e2806901c500a203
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 160 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_160 : ∀ i, 160 ≤ i → i < 170 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 160 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 170 → wireOK i = true := (range_split (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64)) (range_split wireChecked_96 (range_split wireChecked_128 wireChecked_160)))
def wireS (i : Nat) := if i < 170 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 170 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 170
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
  | 3 => 1
  | 4 => 14
  | 5 => 423
  | 6 => 561
  | 7 => 52
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xda43d5f4
  | 4, 0 => 0xfe2c16c0e9016d8c8faaef948656fc386809775546cc62fc4170a5aa38f889943823d9613697e547218d51b51f8577011bad699f18d75181
  | 5, 0 => 0x2df66c4a2db9de622db558c22d0fd0a52ca746b12bffea862b87db9e2a3ca20f26465455260b560a255adc7523289205226651e7221290ae2034be7f1f6343821eb82cc01e9363cf1dd343ee1d321e761cea42921b92c9a21b884e2a19dddbc519939a8d18a8bded17f23f0017b655ee17a429b7176294b51624069b1622c43815e17fbe14e6ce28148e4f071314611112f39987116b04e5110b2f8f10e18bce0e7170810e5a442b0dce45750d4243070cd7870b0c99170a0c66e6780b9b72f30b2af0680a6bdd9b0a30921209b84f4e09132e8708d58c7308a6e86508397ed907ff8c3a0755b3a006ff303405a3da0003c17488033d054702b3d4b301aab5f4
  | 5, 1 => 0x4ef0699d4d4b82964d19b80a4c44caa54bb708f84b2642954a70dfc04a6bab234a0bb456499dd5ac496996ff49310f4348fccaae48de906d48b25dcc489165b04853b2124824eff348025990473ad30846c2f73a468bc281466c73ce4648c9834612eefa45ceeae3444fa68344406da443ef70d343a803c842bac4d94293c21b41fca97641101b4d4041c3e93fd4fd803f7531833f6de0e93eedd9b33de2e2303d6713523ceaf6383bf29d4c3b0dd7453afbab0e3a8ee4a5399a65b5397b87f23939289039063f40389bb004389adb9537116a8536afe67f366be268359282f4358d1f843501bd083418ead031c95a6231b1c582300ad86e2ec4bce62e1b71dc
  | 5, 2 => 0x71847eec6ff677ad6f9355f96e3cb6246d9e33f86cc118566cbdb6486cb2bc186c80d06d6c148a4b6b6d2e206b029ee46a823af86a25953a69f5770e69be318a699fd79a690f0c8568a0cdff688edb5e6881cb9668632beb67b4f21a66bb23256442223563b60f3e62c56240612daea860a22ef7607d75da60542eff5f0e35915f071a285efc095a5de4f8395d7be63e5b8ace4e5b4411535a6c40b45a370fb35a081b4359c1014d595b8f7f5900de27581566475721641756f81d3c56f5dcb056d595ca55b223ce5520dbb954a4fbf853e26e0d53b32f765359cf3752d06c0b52c5a8c25261f22c521dcd5451ed77735189b2b251102ef150c460ab4fa7e672
  | 5, 3 => 0x93787a5490c176a2905ab8048f362cbe8e6a01288e525c5e8df57a388cfcca478cd5ca9f8c6ad4e98c215b008a1c6891899a1bed8978f7f088f6780486cfa04b86c5c08c867d1fca864e41908614590985f9061b85d3f3cd85c1c7968580329484443c848441a47a83ff1d9d83a0b88482c5493d82c3f79a82b6317d82af7b08819668d98061c27a805e3d937ee146997e13ca687d915c997cee11677c77e20a79d628f379b910d27995157279929d4b79488e4779213a0578ef67bc7805be8277e239ce77dd21ca7762b8117731c92f76b1508e766569f076455486761d2a19750af48174fa631e74e1340974354ad6720f100f7203cf2371f8fcff71dddd59
  | 5, 4 => 0xb8caafd9b8a0af6db88e7d9fb7467359b6cffbabb6af038fb6781890b64b3eceb529a815b4a96060b3700d85b25e0b83b1ef91a4b10525f3af449daaae08a79aad73e9e8ad54f17bac41b6deac1fffb2abc03de6ab848356a9d4a121a92b7524a91948eda901f9c0a8f8c1c8a79925d1a6fe3bb5a6a32df7a63e6a7ba63b7879a62866bfa6210e6ca611f1b8a5406aa1a4f6c332a4d5fba8a4b9f7d2a3bbe0e5a3aabd63a3097c78a1727365a053d2a29fcf63619fc62b699e7b792b9e68872c9cdf66b69bf6e2e59ab7ee949ab1aeda9a894a869a1d886599d9844e99a5797d990024da98e19255985a3fee9815c15b97d46a7f97863c21951f676894123f92
  | 5, 5 => 0xe63bc72ae5959197e54f670ee4a80ae3e42f84c8e3555554e3289260e306d11ae2fed1e8e2a6c2cce252e8b5e249b0bde1d133c5dfe7920bdd0ccfdadb137164dad059f7da36c859da1ef274d9b2f66cd9a2c025d98acbffd9203cc3d91704cbd84ed5efd7b14d04d741ae19d5cb86aad4ec90a1d45ca74ad3cfd4f5d23bbaead1747040d1744834d15793a4d02eba3ccfc42b00ce3e6b21cdd4ff6dcdaf9bd9cd2bd370cd19a739cc0e6fe5cb99841dcae8a161ca7e1225c911c2a2c84e4489c6330426c57fa768c4538a16c3cfc1adc3c689b5c2d8b26fc26bec06c114940cc0a71f07c00b1552bffdd3fdbfa75091bf94182bbe89a8d2bdaa7105b937a99c
  | 5, 6 => 0xfebb0f57fdf6ec6cfda31e71fc879f07fc649d19fc60f63afb3be278faacd150fa458e0cf954f78ff95380fff85d0596f83a313af7ac6f8df71415e3f6107c01f5933c41f416a3faf31010c9f2b85dcff261da63eff76f3cefb406b8ef5806dcedec8d46edb80420eda4151ded8af301ec4ea2d5ec296980ebaefa78ea7b327be9a36fcbe96d686ee8d83ed1e8d728bfe871eb45e8496712e6c4c34a
  | 6, 0 => 0x21fd9333209953101ffbe6041fc573c41f7c0f2b1e7626251dec13431dca61691d9568471c62e90c1b5608241af76f701ab5cd291a3d9d911a38d81418c456a2177835fd17675379175bf378161ffd6815ce39f31543760313677a97135b80331355d8d1133c174a12461eb01215da9d11f9f66110e18bce10c692c6103de8d00fcbd32f0f968ca50dec72ed0de22c090d603d620d4243070c99170a0c86ead30b281df30b193d6e0b1203990b085aea0b06c7b70af5f70b0a2a95fb0a0c15980a0050c7095110c20838bf6e07d43bd807715fa306c6225405ae739b046142ed040af7e7033d054702ae82c602587f5e0258152c024652ac02274ca8013805ee
  | 6, 1 => 0x41ec718f41add2ab417e52fb41453e96412a6f454121e2c04121374d4082b7d03f087e6b3e4ef0c73e24484a3d10620b3c5737783c2f2c4e3be4ac673bce51ff3bb55b303b90409f3a7cbc833a05754b38eb2da8389af75a37ca49303740d9d636fc7e4e3584a3573583ffcd34f514373430462c3394896a32f5f8b732af39c52ff6b15d2fa867442f8dc5592ef0b2372e0c0d922d8b32a72d4f1bbe2d2095b22bd5441f2bcc83902bbbe66f29fd525229e6068b29e206dc29c4f7562967b4182957f7c7294ebfcf29186e5428d6cd9d27ee692927dd5e9b279058002728fcbf26d2e27b2646545525f05093255d914d24376df224219b3d23a3cfc4234c314a
  | 6, 2 => 0x5c9b55a65c4358d95afa38845a8b61ff5a684d1659fb86ad590d47775900de27586bdc58582b078f581a250b580ec50a56d98d0555d6a59b552d4509552964e8546f7c4353b4240f52d2492152c8ac2f52c5a8c2528e1145523400f35084eb3b50790f2650495e374f6d0dd34f2cc5764f0fca954db1f9424d54d3a94d53f2ec4d0f740e4ce1e6e64c807f494c44caa54b4bde274ad47ae34a8681084a7d49104a759e844a5d770a4a14bcb4499dd5ac497959324968b5bc48e9f6c24853ddc14822e58747fdffd5474c8f964708af1f46c2f73a466c73ce45aa9b7a4563143145583034449ae1594391d65542a4d7b0428560cf422ef335422d7c104217d4dc
  | 6, 3 => 0x7cd4c4987b5fe0e67b35d1fe7ad17b657a88a8f4796b4569792da35578b36e5477fda36676a859d576523c357651ec3b762a943c761d2a1975d049fd7551b770748b76b174685c7d73aa5780735440ee732d23c272b78a8b722895c671d784a1715531f570ab744370a982ef709df2ce6f506ea46f04b53c6eae47a26dfa3c5a6db4f8616d9e33f86d738d916d4e52e86c8815b16c148a4b6b6d2e206a90c1b56a6c73d4692c775568f17cbe67f6157267ee39f26522410c6505540265007d2a632b548b6304fc6862a5bcad624f4f1361a2bfe96176687c6063b8d65f87fa5d5f32b75e5e8fcdf15e5fdb685e5d17965e0600795dce554d5ce8f0535cb7dc24
  | 6, 4 => 0x99061422986080ea979de81295b86a16951f676894abd28f93ad2cc493787a549373b4d792ac877d91ff336591b556ad90f8d48d90cb0ee89098614b907d728b9063fb1a9006b7dc8fdf97088f5c14c58f4fdf338f166cc68df030768dbd38b48d99ad0a8c83f8ac8c76f40d8be7ff488b47f6d18b32a04a8ac78e468ac09f018a016f8989dd40728978f7f08973a6038905b24e88d36b0887e2c9cc870bcb4186e7a18386b9d3308634cdb685d4c82285d3f3cd858032948459ddcc8450a5d4843d9b47820105b5818518768176b9758033787c80179440800e7cbe7f38021c7f0e61d27ef7826c7df199667deca0477d5dc16d7d46f9007d2307bf7d1800dc
  | 6, 5 => 0xb28a5633b1af7434b162285bb0f3a845b0c2758fb08456f8affbebbeafce7564afb786ceaf9bf0daaf93ea70af611934af3f809faf3ed52cae1cb33dadf05bd0ad39bea2ad0b7792ac1fffb2aa6ecab7aa01f449a9f8bc51a92b7524a82a848aa76663cca62866bfa5383af2a503cea2a4e5cfaca48f84a6a483a891a42880d1a403bdbda3af65cfa299ad30a2130047a1bc92ada16944b8a10acb1ea02e17639fd86c919f91547c9f56cee69f429f839ef53df79ec082bf9eb9aac29e8d53559e7b792b9e694cf49e5b84d19e0b5b939ddfdd9a9d54de909ce929d89be701279b3e33919aa366279a1d88659a1b218f99f2e1fe99d9844e99b69df99993fc55
  | 6, 6 => 0xce9d17fdce3d042ecd2bd370ccad6bd0cc5f1ea4cabd0466ca5f3207ca0de3f7c9ccff32c9ca584fc92e3ef1c9233bf7c7c68884c79a7315c6330426c61350c2c5cda1a8c3c15dcbc3b07b47c2ba090ec2a3927fc28db1a1c28d1a22c1be8c38c0e64a0ec08d2ff4bfee6fb3bf317ddfbf16e425bea2891abe06ce74be003978bd4a6355bce34f87bcb43c9abc860c49bbc868acbb868e0dbb3a59e8bb2d11edbab92fbebaab389cbaa76d7fb9f5ec8eb9d7929eb9855a28b9466bb5b90b1695b8dcd45db89ae6efb88e7d9fb81aee53b7d2b2b4b6cffbabb6cb362eb65c94dfb652e896b62d1fdbb4e09519b4cb6d34b4bffec5b3dff554b378d4a3b29a675c
  | 6, 7 => 0xea4e3e79e96adfeae8b3af92e84d7c5fe7de3c41e797c824e7659ee1e72a8d09e718df22e65ead90e64ada2ae640298ae6354671e5223ad3e4707366e4166314e1bd9cb0e171decde14ac1a1e12916b5e106bd8ae0f22cb6e0d5286ae0d1f76be0a9b7a8e02c2911e00d7f7cdf8881bcde62e16adde55a01dd789f2ddc9e7b00dc4a21ccdb8fef71db726faadad059f7dacb947adaa5b390da3f6721da1ef274da176a0bd9d1d6f1d98acbffd86d9421d84ed5efd7c1ea25d7aaabc7d70f1a9dd62c6ff9d5dbf604d4191629d3fa36fdd3ced3b0d33fdeebd26519f1d2170171d1229a47d0ee5fc9d02eba3cd02cf403cfaf19ffcf19019dcef2c42ccea83d2c
  | 6, 8 => 0xfff4aff3ff72cdf6feb9a006fdfd34e7fdf6ec6cfdd6f5e2fd962119fd6d7d12fd38dddbfcf72d02fca41bbffc9732f4fc7971e2fc0dce55fbc51578fb840c81fa9491ecf9fa44e7f9219bcdf8de3ce0f89ee378f70f6671f67be79df65de482f649acbcf60776e8f50db6acf4d5c5ecf47aca43f438b0cef4116b4ff34d38eef124f1daf115197ff0537d7beff19a92ef945754eecb5274eea04230ee25bafaed559ffbec6dc420ebe9d19beaf8e190eaefa998eae7ff0ceadc9f0bead57825ea95d253
  | 7, 0 => 0xf68850edf4d7710ff438b0cef34d38eeeff19a92eaf8e190d9f6033ed98acbffd4191629d1229a47d0c273b1cb871708c872f5e8c7611001b29a675cb0c2758fad0b7792aa01f449a48f84a6a1bc92ad9c0899409bfca26f9659465693dd575c86b9d330861b12ef8459ddcc8159b52980241e067ccd7b8e674561c5616ad6cd5f32b75e5e0f38715a5558094dc79a8a4a8681084236b4083fe85f393ee011903b5ae71032c4db0d32261acc2deafb6120b8053b1a3d9d91133c174a12ad22850fda308c0c99170a06605fe601faf53b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x52
  | 4, 0 => 0x718520707180707742752527418
  | 5, 0 => 0x4527073a1136450a49093d5b48471c160037780a415900794d730f4615453d680a141c1611270a420f15110a360353791c003b417511090a3736110e0a1f1519
  | 5, 1 => 0x176530a7b0555271139416d0445372d241801810a1177744d1d1d1176060f36360a3a145f4a3453062d21380914793718791101043b0f753605115a093f5916
  | 5, 2 => 0x708691b653a793675826f117952113c27187c1b07117921443d47140a766963111127360a5921661c1173574576690a6811561167003d114e661d2d1544025b
  | 5, 3 => 0x4b445b0079600576001b6941015024084d3d1445001e155d1c1602766974613600670566111b024c277905621c5c690619763b1537087570360a091b07190a78
  | 5, 4 => 0x7692000407d001500116c116a15691b3a7e013e791937100911180f097679765e0a62013d1108112107083751180b017659113609727f1d75118006110e4f00
  | 5, 5 => 0x700153d74377a07090a6e1808531b1443010a7509306401774500185209004a79441c711101367626117c2179110a37583d7654183f05671c7d3d1566112745
  | 5, 6 => 0x4a82117979243d2d1179691145082408476b14451c69003f3624067436736e0a68190a37240162
  | 6, 0 => 0x210500210a010f3d2e000015001729010a2c190005150a0a020a027900190608280a00081d0a03001d1112050204081104191d020f250008791f060100002b00
  | 6, 1 => 0x21160a010037000215090a0004250800140a0205000900000c00002e090005450a08150a0a011d0a3d080a16000800000d01081600220604051602080a001b37
  | 6, 2 => 0x1102010a0f01001d000a2c19081901000a791279160202451c0a0037001c0f150a000a0a01000b0032162e0f00160605061c36000a000a2e1d0a790a16000021
  | 6, 3 => 0x190215000101010019050000040f000a001d080a3679791d21090a00001624000f2116063d000a000a15370506360f1d000a051108000a05234501050005001d
  | 6, 4 => 0x40000000011001606000521010f0a190019370800280a010a093d1608012e000621000021000a080f0a1c011e1d0000000a020079001c0a0a0008053511331d
  | 6, 5 => 0x1d790a2531110a371602000e0f00081c01130a280000100519020a0c200a000a0f19281e0000241d0a220a45050801090b00002112000a1c0a08214516020a25
  | 6, 6 => 0x506261d0a0012080a0c0a00190f1d25001505011611020a790a0a45191d0a050f240019000a000a3d220110080a0a1d1b0020150a0f0121000a02210a36060a
  | 6, 7 => 0x260a0601050522090a0a0579050a0a0e02210602007900000100190a082108060009210116000a000130160008190f1900003636210a092f14190406280005
  | 6, 8 => 0x3d110a0f00000e1a190a000001020f0016002a0000211c060c2d00060413000a2c0a2d001f00010a020a2e0a002c191c04
  | 7, 0 => 0x2020a000000020002000002000a0202000a00000000000a0a0002000000020200000000000000000a0a0002020a0200030000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 31 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 1 => checkCutEntry dom_78 roots_78 5 s ws hint
  | 2 => checkCutEntry dom_121 roots_121 7 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 8 s ws hint
  | 4 => checkCutEntry dom_137 roots_137 5 s ws hint
  | 5 => checkCutEntry dom_141 roots_141 5 s ws hint
  | 6 => checkCutEntry dom_148 roots_148 5 s ws hint
  | 7 => checkCutEntry dom_157 roots_157 4 s ws hint
  | 8 => checkCutEntry dom_160 roots_160 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_161 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_137 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_141 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_148 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_157 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_160 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_161 goalM u ys) : RunD dom_161 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_161 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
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
private theorem z5_360 : ∀ i, 360 ≤ i → i < 369 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 360 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 369 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168))) (range_split (range_split (range_split z5_192 z5_216) (range_split z5_240 z5_264)) (range_split (range_split z5_288 z5_312) (range_split z5_336 z5_360))))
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
private theorem z6_456 : ∀ i, 456 ≤ i → i < 465 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 456 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 465 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96))) (range_split (range_split z6_120 z6_144) (range_split z6_168 (range_split z6_192 z6_216)))) (range_split (range_split (range_split z6_240 z6_264) (range_split z6_288 (range_split z6_312 z6_336))) (range_split (range_split z6_360 z6_384) (range_split z6_408 (range_split z6_432 z6_456)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 51 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 51 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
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
def RootG (s : Nat) := ((roots_161.map (· &&& dom_161)).sublists.all
  (rootCheck dom_161 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_161 roots_161 goal_161 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_161

theorem low_161 : Lower dom_161 roots_161 goal_161 9 := S_161.noCircuit

def dom_162 : Nat := 0xffffffffffffffff
def goal_162 : Nat := 0xfe10ee00fefeaeae
def roots_162 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_162 : Lower dom_162 roots_162 goal_162 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_161

def target (x : Fin 6 → Bool) : Bool := (18307394173306580654 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [12, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_162.testBit r.val = true →
    roots_162.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_162.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_162, Avail mask256 roots_162 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_162 hfan 0 roots_162 roots_162 rfl hsup0
  set out := (execN C.gates roots_162).getD C.output 0
  have hout : out &&& dom_162 = goal_162 &&& dom_162 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_162.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_162 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_162 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_162).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_162)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_162).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_162 &&& mask256 = dom_162 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_162 = goal_162 &&& dom_162 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_162, hd63, hout]
  have hncT : ¬ IsConst dom_162 goal_162 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_162 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_162 roots_162 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_162, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_162 roots_162 0 roots_162 from rfl) hwsD
  have hL := low_162 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127012__k10_aux

theorem PEqualNP.Outside.V_meta_127012__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18307394173306580654 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18307394173306580654 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127012__k10_aux.upper, PEqualNP.Outside.V_meta_127012__k10_aux.lower⟩
