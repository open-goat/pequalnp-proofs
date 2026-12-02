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
namespace PEqualNP.Outside.V_meta_126759__k11_aux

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

def dom_46 : Nat := 0x1100110011001100
def goal_46 : Nat := 0x100000001001100
def roots_46 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_46
def pairsG : List (Nat × Nat) := [(40, 56), (40, 8), (28, 24), (60, 56), (28, 12), (44, 12), (28, 56), (44, 56), (40, 12), (40, 24), (60, 24), (44, 8), (28, 8), (60, 12), (44, 24), (60, 8)]
def r1sG : List Nat := [0x28, 0x28, 0x1c, 0x3c, 0x1c, 0x2c, 0x1c, 0x2c, 0x28, 0x28, 0x3c, 0x2c, 0x1c, 0x3c, 0x2c, 0x3c]
def r2sG : List Nat := [0x38, 0x8, 0x18, 0x38, 0xc, 0xc, 0x38, 0x38, 0xc, 0x18, 0x18, 0x8, 0x8, 0xc, 0x18, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1c1c1c080808, 0x282828080808, 0x2c2c2c080808]
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbf823850ba75045e9e7f220e6a939c283f55979433d326ac
  | 4, 0 => 0xba75045e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3d87ac3d59d80f427aa3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88008800880000044004400000000022000000220000010001000100010008000000080000000400040004000400000220000002200000000011001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffefabb45cfcfcb45c03034ba31054
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x46cd00c946cd21300000decfb932ff36
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_46.map (· &&& dom_46)).sublists.all
  (rootCheck dom_46 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_46 roots_46 goal_46 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

def dom_47 : Nat := 0x1111111111111111
def goal_47 : Nat := 0x100000001111111
def roots_47 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110011001100, 20, 28)] (by decide +kernel) (by decide +kernel) low_46

def dom_55 : Nat := 0x1111000011110000
def goal_55 : Nat := 0x100000001110000
def roots_55 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_55
def pairsG : List (Nat × Nat) := [(48, 56), (28, 20), (52, 20), (28, 24), (60, 56), (48, 16), (28, 56), (52, 56), (48, 24), (48, 20), (60, 24), (60, 20), (52, 16), (28, 16), (52, 24), (60, 16)]
def r1sG : List Nat := [0x30, 0x1c, 0x34, 0x1c, 0x3c, 0x30, 0x1c, 0x34, 0x30, 0x30, 0x3c, 0x3c, 0x34, 0x1c, 0x34, 0x3c]
def r2sG : List Nat := [0x38, 0x14, 0x14, 0x18, 0x38, 0x10, 0x38, 0x38, 0x18, 0x14, 0x18, 0x14, 0x10, 0x10, 0x18, 0x10]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1c1c1c101010, 0x303030101010, 0x343434101010]
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd9a84b47bfb71638b4a863c65263dbc117442225166a5435
  | 4, 0 => 0xbfb71638
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3547ac3f61d80f427ab3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000880000044440000000000022000000220000010100000101000008000000080000000404000004040000022000000220000000000011110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffdfb5ac5afcdeac5a032153a5204a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x45d900d145d90a060000f5f9ba26ff2e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
def RootG (s : Nat) := ((roots_55.map (· &&& dom_55)).sublists.all
  (rootCheck dom_55 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_55 roots_55 goal_55 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 5 := S_55.noCircuit

def dom_102 : Nat := 0x444400004444
def goal_102 : Nat := 0x444000000444
def roots_102 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_102
def pairsG : List (Nat × Nat) := [(34, 42), (34, 38), (14, 46), (34, 2), (14, 10), (14, 6), (34, 46), (34, 10), (34, 6), (14, 38), (14, 42), (14, 2)]
def r1sG : List Nat := [0x22, 0x22, 0xe, 0x22, 0xe, 0xe, 0x22, 0x22, 0x22, 0xe, 0xe, 0xe]
def r2sG : List Nat := [0x2a, 0x26, 0x2e, 0x2, 0xa, 0x6, 0x2e, 0xa, 0x6, 0x26, 0x2a, 0x2]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0xe0e0e020202, 0x222222020202, 0xe0e0e060606]
def goalM : Nat := goal_102 &&& dom_102
def NN : Nat → Nat
  | 3 => 19
  | 4 => 28
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff2f2090fbbca098f9813a87e81a9f41cdd8cc54987004da94d0a681902a85857273247c52a024bd4c53ee8d47859b3c42df7a40385edd22369f5b583565aa8603d5418c036e89710139f6ce
  | 4, 0 => 0xe9543873b37b9282aed571869a7dae2796445b6994d0a681902a858584c6698f7a4f9d686c55188d5f506a404d32a2e248f9502447859b3c43cbbc6542df7a403fbca1c13f7d366a377b5e4a353f82922a4bebb217535fe312055efb0cecabff0b7fd1cf03d5418c00c69dc700ac1403
  | 5, 0 => 0xb37b928294d0a68147859b3c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x935877ab0f0c11dd84361007991ceec19dd643bc9872600eee61de8436b0877390f3261de2c3
  | 3, 1 => 0x7200ef649dec83
  | 4, 0 => 0xbda4c405e4c3ddd844049803bc9ec4bc9814bc9804d5e4c4bc8e64bca074e5e4c4bce474c5d84405ce43bb0e44bc8e54
  | 4, 1 => 0xbc9474bc9874930e04bb1244bd984405d843030803bb0804bc98a4bc9824e5d844bc9894
  | 5, 0 => 0xbc987405d84305e4c3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80880000808901100000011202200000000404000004040808000008001010000000002000000020000444000004440808000008081010000000002000000020000440000004400880000008001100000000002000000020000000004444
  | 1 => 0x444400004400888800008081111000001012222000002004444000000448888000000011100000111022200000220044400000404088080000880910000001100220000002000440000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfff1cb1cbe34e34000e341cb1cb1cb0001cb1cb1cb000e34
  | 1 => 0xffffff1cb1cb1cb1cbe34e34e34fffe34e34000
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb6eb6e246366246246044fbbc99401491b2a3222023229b8
  | 1 => 0x6d7767edf6d7f6f6477f76d7767cdd4d5445445
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 29 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 29 0 = true)
def wireS (i : Nat) := if i < 29 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 29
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_102 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_102 == dom_102) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_102 goalM u ys) : RunD dom_102 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_102 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_102.map (· &&& dom_102)).sublists.all
  (rootCheck dom_102 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_102 roots_102 goal_102 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_102

theorem low_102 : Lower dom_102 roots_102 goal_102 6 := S_102.noCircuit

def dom_111 : Nat := 0x4444444444444444
def goal_111 : Nat := 0x4440444004440444
def roots_111 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_111
def pairsG : List (Nat × Nat) := [(50, 54), (34, 42), (34, 38), (30, 62), (14, 46), (50, 58), (50, 18), (30, 22), (30, 26), (34, 2), (14, 10), (14, 6), (34, 54), (34, 46), (14, 62), (50, 62), (34, 58), (34, 18), (34, 10), (30, 58), (34, 6), (14, 22), (50, 42), (14, 26), (50, 38), (30, 46), (30, 54), (14, 38), (50, 26), (14, 42), (50, 22), (50, 2), (30, 10), (30, 18), (14, 2), (30, 6), (34, 62), (50, 46), (14, 58), (14, 54), (34, 26), (34, 22), (50, 10), (50, 6), (14, 18), (30, 38), (30, 42), (30, 2)]
def r1sG : List Nat := [0x32, 0x22, 0x22, 0x1e, 0xe, 0x32, 0x32, 0x1e, 0x1e, 0x22, 0xe, 0xe, 0x22, 0x22, 0xe, 0x32, 0x22, 0x22, 0x22, 0x1e, 0x22, 0xe, 0x32, 0xe, 0x32, 0x1e, 0x1e, 0xe, 0x32, 0xe, 0x32, 0x32, 0x1e, 0x1e, 0xe, 0x1e, 0x22, 0x32, 0xe, 0xe, 0x22, 0x22, 0x32, 0x32, 0xe, 0x1e, 0x1e, 0x1e]
def r2sG : List Nat := [0x36, 0x2a, 0x26, 0x3e, 0x2e, 0x3a, 0x12, 0x16, 0x1a, 0x2, 0xa, 0x6, 0x36, 0x2e, 0x3e, 0x3e, 0x3a, 0x12, 0xa, 0x3a, 0x6, 0x16, 0x2a, 0x1a, 0x26, 0x2e, 0x36, 0x26, 0x1a, 0x2a, 0x16, 0x2, 0xa, 0x12, 0x2, 0x6, 0x3e, 0x2e, 0x3a, 0x36, 0x1a, 0x16, 0xa, 0x6, 0x12, 0x26, 0x2a, 0x2]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0xe0e0e020202, 0x1e1e1e020202, 0x222222020202]
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 3 => 11
  | 4 => 19
  | 5 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe1f7209d9f3f5b95871830e074b3d52273b3da05678393456487a5fe5887eb414ec2ccaa2ccbddae208874d6
  | 4, 0 => 0xcbd571bab24f0cdaadbc9f1ca5bef4618d5e8e25810fabb47208ba0c6b25a9395c8511f05b04b1cf4890652f4303c85c41ad545c1caed634183bc96b0e398d880a2b474e084c12c5044e6ff8
  | 5, 0 => 0xc81643bcaca20534
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x5180e8d51c96a39a8472814dcd51d1a5393487248cdcd29ca263
  | 4, 0 => 0x48a33934a34935854935424928624935054b4943493541493daa4928614028603945434ac9aa4bc943493da546a8604
  | 4, 1 => 0x934a04934e549c9434
  | 5, 0 => 0x935434049a53
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880888088808880910111010000000022002200220022004400440000000000808880880088008901010101010101020202020200020004040404000000000800080008000800011101110111011102020202020202020404040404000400008800880088008801100110000000000200020002000200000000044444444
  | 1 => 0x888888888800880111111111010101022222222020202024444444404000400888888880088008911111110000000022202220222022204440444044004400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffffffffff0f30d157b267f0cf2ea84d980000000000000f30d157b267f0cf2ea84d98f0cf2ea84d98000000000000f0cf2ea84d980f30d157b2670f30d157b2670f30d157b2670f30d157b2670f30d157b267000000000000f0cf2ea84d98
  | 1 => 0xffffffffffffffffffffffff0f30d157b2670f30d157b2670f30d157b2670f30d157b267f0cf2ea84d98f0cf2ea84d98
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd577b2cfe77a40702249e03a457132cde53a40702249e03ababecf32fadd2ab84f30f89d20b00f00f01d20b00f00f01d00300200e018ffcffdff1fe7d547b0cf0762454130cd0522ba8ecd321ac520800d0010052a884d3018859f0fd0b60fc0
  | 1 => 0x65f13fcdf53f6af86f79f8bff5f7bfcff77f65f13fcdf53ffafeef7bfaff60f02f49f03f6ff97ffdfdbf65f13fcdf53f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa100610021000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 24 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 24 0 = true)
def wireS (i : Nat) := if i < 24 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 24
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
  | 3 => 3
  | 4 => 3
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe759bacbaca205342391e707
  | 4, 0 => 0xe759bacbd82e20d3c81643bc
  | 5, 0 => 0xe759bacbd82e20d3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x7
  | 4, 0 => 0x2
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 16 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_102 roots_102 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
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
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_111.map (· &&& dom_111)).sublists.all
  (rootCheck dom_111 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_111 roots_111 goal_111 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 6 := S_111.noCircuit

def dom_143 : Nat := 0x500000005000
def goal_143 : Nat := 0x400000001000
def roots_143 : List Nat := [0xcccccccccccccccc, 0xffffffff00000000]
namespace S_143
def pairsG : List (Nat × Nat) := [(44, 46), (14, 46), (14, 12), (44, 12)]
def r1sG : List Nat := [0x2c, 0xe, 0xe, 0x2c]
def r2sG : List Nat := [0x2e, 0x2e, 0xc, 0xc]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xe0e0e0c0c0c, 0x2c2c2c0c0c0c]
def goalM : Nat := goal_143 &&& dom_143
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xbc6d4bed488e93763f250fb7
  | 3, 0 => 0xd0f35ee6bc6d4bed488e9376
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x82e242
  | 3, 0 => 0x393208e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000000100000001000080000000800000000005000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_143 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_143 == dom_143) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_143 goalM u ys) : RunD dom_143 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_143 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_143.map (· &&& dom_143)).sublists.all
  (rootCheck dom_143 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_143 roots_143 goal_143 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_143

theorem low_143 : Lower dom_143 roots_143 goal_143 4 := S_143.noCircuit

def dom_144 : Nat := 0x5000500050005000
def goal_144 : Nat := 0x4000400000001000
def roots_144 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_144 : Lower dom_144 roots_144 goal_144 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000000050000000, 12, 28)] (by decide +kernel) (by decide +kernel) low_143

def dom_148 : Nat := 0x5050505050505050
def goal_148 : Nat := 0x4040404000501050
def roots_148 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_148 : Lower dom_148 roots_148 goal_148 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000, 6, 14)] (by decide +kernel) (by decide +kernel) low_144

def dom_152 : Nat := 0x505000005050
def goal_152 : Nat := 0x404000001050
def roots_152 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_152 : Lower dom_152 roots_152 goal_152 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500000005000, 6, 14)] (by decide +kernel) (by decide +kernel) low_143

def dom_174 : Nat := 0x5500550055005500
def goal_174 : Nat := 0x4500440005001500
def roots_174 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_174 : Lower dom_174 roots_174 goal_174 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 12, 14)] (by decide +kernel) (by decide +kernel) low_46

def dom_178 : Nat := 0x550000005500
def goal_178 : Nat := 0x440000001500
def roots_178 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_178 : Lower dom_178 roots_178 goal_178 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500000005000, 10, 14)] (by decide +kernel) (by decide +kernel) low_143

def dom_191 : Nat := 0x5500550055005500
def goal_191 : Nat := 0x4500440005001500
def roots_191 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_191
def pairsG : List (Nat × Nat) := [(44, 46), (30, 62), (40, 42), (60, 62), (14, 46), (40, 56), (40, 8), (14, 12), (28, 24), (60, 56), (30, 26), (14, 10), (28, 12), (44, 12), (40, 58), (14, 62), (44, 62), (28, 62), (40, 46), (44, 42), (28, 56), (44, 56), (30, 58), (40, 12), (14, 26), (60, 46), (40, 24), (30, 46), (28, 26), (60, 58), (40, 10), (14, 42), (30, 12), (60, 24), (14, 8), (30, 10), (44, 8), (28, 8), (60, 12), (30, 24), (40, 62), (40, 26), (14, 58), (28, 46), (28, 58), (44, 58), (44, 24), (60, 42), (28, 10), (44, 10), (60, 26), (30, 56), (14, 24), (30, 42), (30, 8), (60, 8), (28, 42), (44, 26), (14, 56), (60, 10)]
def r1sG : List Nat := [0x2c, 0x1e, 0x28, 0x3c, 0xe, 0x28, 0x28, 0xe, 0x1c, 0x3c, 0x1e, 0xe, 0x1c, 0x2c, 0x28, 0xe, 0x2c, 0x1c, 0x28, 0x2c, 0x1c, 0x2c, 0x1e, 0x28, 0xe, 0x3c, 0x28, 0x1e, 0x1c, 0x3c, 0x28, 0xe, 0x1e, 0x3c, 0xe, 0x1e, 0x2c, 0x1c, 0x3c, 0x1e, 0x28, 0x28, 0xe, 0x1c, 0x1c, 0x2c, 0x2c, 0x3c, 0x1c, 0x2c, 0x3c, 0x1e, 0xe, 0x1e, 0x1e, 0x3c, 0x1c, 0x2c, 0xe, 0x3c]
def r2sG : List Nat := [0x2e, 0x3e, 0x2a, 0x3e, 0x2e, 0x38, 0x8, 0xc, 0x18, 0x38, 0x1a, 0xa, 0xc, 0xc, 0x3a, 0x3e, 0x3e, 0x3e, 0x2e, 0x2a, 0x38, 0x38, 0x3a, 0xc, 0x1a, 0x2e, 0x18, 0x2e, 0x1a, 0x3a, 0xa, 0x2a, 0xc, 0x18, 0x8, 0xa, 0x8, 0x8, 0xc, 0x18, 0x3e, 0x1a, 0x3a, 0x2e, 0x3a, 0x3a, 0x18, 0x2a, 0xa, 0xa, 0x1a, 0x38, 0x18, 0x2a, 0x8, 0x8, 0x2a, 0x1a, 0x38, 0xa]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xe0e0e080808, 0x1c1c1c080808, 0x1e1e1e080808]
def goalM : Nat := goal_191 &&& dom_191
def NN : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 128
  | 5 => 313
  | 6 => 72
  | 7 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x87deb50f
  | 3, 0 => 0xf773ab5edb107672b05fd3248f0968b24242c774
  | 4, 0 => 0x78ad77597795ead7775f2fa675402e527455818573b6c1446fae95f46f29d9b56e8b1974670c699863222750629c7f825efbf1885d9538495b6e20155acf5fd45a273d3659887cf557f7fb3e4f011d384ee0c5e2496d7b1748a80aa0489a4bd4463f995d413ed2b7409361b33da975263d0ab4e53c7bd9d63c1c578e3bc85d353b456398368eacf534d0baf933407c2f30a22bf224d5a4b12438a3a21ec60e441e59af941dbaef531c6ca7a01882fd8c171dff37167f3ef612a56fcf1218e07d11c1b147117a203c1071d7b40eb4c7e10dd054e80baad14f09fe8a03092e3e8008cf1b1d0831edfd08305adc063a083b054f034004b042ff021e2188017f6147
  | 4, 1 => 0xff373d6afe9e5f01fbde25daf89162fef62dbebef58efe7df536c22ef49801edf3bd11ceebbf90dfebbc3ccbeb20d09eeb1d7c8ae8a967fbe1edd23be1c88fc9e129cf88e0ff811fdc420fceda8cdf6cd8b7b37cd64e642dd5e4f9a7d5afa3ecd50e05b1d1e7ae1fcf12b3d0ce73f38fcdd25554cd43c77fcca5073ecaaeb49dc8a6ad84c47f249ac45224c9c3e06459bfe529a9bfc1d515b2ea8344af735297aed49256aec3d280a47162afa3d2a26ea2e0a39c9ead7aee9e0ebaad9b0818e098ffdf839744812e9687f299957488d792d7f1d38f24e9fc8c9887568af1c14e8835d4048386df317dd9b4fa7cf7ade17b9131e27af271a178f85b5478dccdb6
  | 5, 0 => 0x38faa4e638ca2de7386c87eb385be4a5383dc75f382b6da6372c578a3656113d35b750fc3461a54533c2e504339e86173311406332ffc5d631f9fd3c3003c6e02fe36f8a2f65069f2f44af492eb993ea2e1ad3a92d25f4e82bd590062abe4cdf29aab448290bf407286babc127a946da27112be426a9e83626a382c424c80d6624294d2523a5266922baaef322a88034221beeb22209bff321a2bc1e21707bfd1eb6642d1c480d401ba94cff1afdda4a1addfee91a5f1a0917555dc315c2fbc6148b4f9b144cbd90144325d713ed8d3a13ec8f5a13a465961375c99a11bf640a10c8513a0f1a44280d4f9f3e0cc26cd40cb0defd0cab0ab80ab445bf009103f0
  | 5, 1 => 0x77d744397693318f7551a20f748ca72073da9b7b733bdb3a73387ee26eb8589b6e6635a96de259786dc775686b6fec0c68b148866872e5f568306eb56812884567554ffe64b1f5f963889760632227506283670f605361045fb4a0c35f09e49e5d748be55b6830995a60b21d5669528755c01f3e54f58ee654773f605456cea5534669f052e0b16151d052e6510d33b84dad6b5e4d4ab7a84d18ea374cf0a77d4ce3582f4c7a29f64c51e73c4c28418b4b74c0674b4e2afe4b4b45bb4ac1c1144a27556447fb8b934619e9bf457b297e455640e344aa3f73439f292a430068e94204659e416c5a434005de443f671e033edf299e3ede39623e3f79213a75ae53
  | 5, 2 => 0xaefc1452ad822df5ad0457eaac588547ac5147a6ab33fb28ab1b9296ab129e04a911fb9fa85f2436a7c063f5a66767cea63d3c2ba59e7beaa5742d81a4970b0ca3f84acba29f59eca231fcb9a2302290a19e3fafa06db1849f018bce9e62cb8d9e32aa2c9d93e9eb9d1bfcf99c8889be9be9c97d9bd1ca039a9a72839a59a609991e4fe1983f1ee4970bc816966d07d5954cd96194e8e4cc94de14ff94ae1920947c3e6693010828926247e78eb56d0a8e9a58a68d3e1e8c8be015848bd4e34a890d5baf88c5490f88a43dd5883667b988057d9487960d318396baa482d746cc81c831be7d3bde027c46d95e7bc443c27b29973c7b2593e07a4cf544789ad02a
  | 5, 3 => 0xd95dce47d8bf0e06d7e2c56fd771b204d767a36cd744052ed6d2f1c3d6a15fe7d68d8cdfd609bab7d6029fa6d5eecc9ed57e9f0cd551c7f3d444a12fd40ae33ed3a5e0eed357d2fad2eb2c94d2520ee4d2352a04d1f73794d01f7db1cfe07b60cfc5f094cf6cca9bcece0a5ace17e3fccd7923bbcd43c77fcd098234cca5073ecb5a4778caa11e58c9c732e8c89f1ae3c6dc339fc63d735ec5cdd1d7c4629c68c3abe9ccc22c7930c13cde94c13bf7d3bcbc29b2b9f8f5cbb9f7375fb95a358ab8841944b7e55903b7bf1775b65b138cb4e36143b4c67c63b427bc22b2f57563b2bd456eb25742f3b21e852db1b882b2b1197d87b07abd46af9ad493af793a7d
  | 5, 4 => 0xfe6834b0fe5a5104fe13eabdfdc9746ffd6f5148fcd09107f985a734f8e6e6f3f8b23fa9f51e6f50f4f7dfdbf47faf0ff4591f9af359a399f1ca5bc0f174815cf0d5c11bef7f1a45eeabcd9dee0e4de7ee0d0d5ceb86919deb7f32fbeb738f9aeb2d6ba4ea8eab63ea49467fe9aa863ee9a7b5dfe93497a5e8c8f519e895d764e7f91d01e6a6e634e69df1a2e60dc884e60825f3e4f68609e2a793a7e208d366e1d14a09e0ff811fe0a0eae7e060c0dee0225eaadf9b26d1df839e69de0ea220dde453b7dd459376dca1985adc35f0b9dc02d819db973078dae1914bda8cdf6cd9ee1f2b
  | 6, 0 => 0xd8c169f2d3bd8d00cbea7b04c6dc339fc63d735ec2353370bd26ec0bb9e795beb7cb8cd3b63f0822b2bd456eb21e852db0324e2ab029d9fbafa21806af0357c5aebdf2e1ae7bcd63ae1f32a0ab1b9296aa8274e6aa7cd255a5c8a78da5742d81a5159749a4d56d40a4c685cfa40fd333a2ad7a259f018bce9e62cb8d9bdc4fce9a5cdf32987f8fa092bb2c5a8d13c7458cb5310d86a125927e6da22d7dcee1ec7acfbfee7731f1d07693318f73ede6df7179044c6adc143066a6a91b4e4642df4d8208114c0ab99333aa535732343c4d2d25f4e82c8734a7237e9100203157071f4313051a34cba014c58eac109ceded0d402dbf0813d58c0775154b01d46564
  | 6, 1 => 0xf4787342f3d9b301f32e404cf28f800bf12c3aa1ec1df33ceb182f26e639a26b
  | 7, 0 => 0x7c4039357731f1d07693318f6a3d53ef5ed18b94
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
  | 2, 0 => 0x17252
  | 3, 0 => 0xcd28a394b8f1d69860eb2e4c7399a53
  | 4, 0 => 0xb2e59a1450689874bb5a7184accd08f4ad319a1480cd0874acfd7214acd518a4424c8074ad3999d4504c80749ccd2074accd09c4accd41c4ad056a14ad056a84
  | 4, 1 => 0xad38f134ad39aa14acb940b49ccd79e4ad259284ad296234acd90904accd4084ad390954ad394154ad399a94ad399a04ad050954ad054154acb918a442689874
  | 4, 2 => 0xad297214ad2972849ccd48749cccf074ad38c134ad399a64ad3999f4ad4d9a149cb11874ad398a34acdd40b482b5087482b54074ad39092492a09874ad391954
  | 4, 3 => 0xad254154ad297234ad259a94acccf99482b9087482b94074acccf9046684507466a05074acb90904ad419a149cccc074b3050934acd50904ac8498a4aca098a4
  | 4, 4 => 0x9cb91874b3499a14b284d1349d2999e4ad399974aca90934668c5074ad41093482cd09b4a6cd4074b729728482ccf8749cb908749cb94074acccf9a4ac8c98a4
  | 4, 5 => 0xacccf0a4ad519a1482cd0834ad519a84acb118a46684d9a492cd4874ad119a14ad119a8466a05874ace19a14ace19a8466a90874a0cd0874a0cd4074aca098b4
  | 4, 6 => 0x9ca0987466848074acccc0a482849874ad1d7284ad39921492b94074ad399284ad3971e4ad359a14ad059214ad059284ad0571e4ac849904aca13934ad399a44
  | 4, 7 => 0x9c8c9874accd30a46684d034ad2d7284accd0894accd4094acb908a4acb940a4ad399234acd508a4ad459a14acd540a4ad459a84ad397184ad519a349c849874
  | 5, 0 => 0xad3a53342a024b3501d20b35e84f2d682b10935ad3a53350b059af507940569cccf25682f94045ad399ac46b5a4c15ca16b4a82cd0ad682cd4115ad2a0b350b5a4b35ea140569cb11a00ad254134
  | 5, 1 => 0xad059a808b5eb4166856b33427882d682cd8a15accd41e20b5a0b362a16b4162a11ad69ccd0905ad25fb350b5a0a13c4d6b4150789ad69d050935ad059a946b5a741504d6b4166a02ade82ed9a85
  | 5, 2 => 0xad0509826b059a83c1d6b4150609ace82cd08759d059a80eb7ab4166856b417cb942d695059a35ad059a13eb5a0b3507d6b4966a03ac166b10875015a73330959f33502960ac508c3ad682cd0845
  | 5, 3 => 0x82cd4a10ea02b415c852b4e828c9ac166a54075b73a53350a02b415ca1005982cd0a566684c105accd41820b7ab4e66856f569ccd4280accd08a4ad39f2e50a02b3350292b4e94cd1ac16684f075
  | 5, 4 => 0xad259a816a02b5366a12b4e66b90ad69ccd7285ad4ddb350b6eb41667960b342603ac166a0c075ad0509320a02b41667d00569cb90a00ad397284ad399a320b5a0b35c856b4166b942d69f059a15
  | 5, 5 => 0xad4a73342b059a80e156f569ccd1a80accd18a4ad259ac50b05f280e116b4282cd0ade82cd7a15ad059a11cb5a14166a16f4166bd42ce82cd1875af5a0a126b5a0a1344d6cd682cd0ad6a0cd4215
  | 5, 6 => 0x1599aa4297ab3342696b4e66b91a80ad419a14015a833509059a10e1160b3501c22c16684d075015a72e4697ab3342416b3e66a942c166a5187582cd0900eb7ab41424d6b4166ad0adead054135
  | 5, 7 => 0xb75a72e50b5a0b350896b4982a09ad682ed9a15ad059a12eb5a0b3505d405666a05a00b2cd09a4ad05e3342b76b4e66856b4178cd42dbaccd40a5bd059a10eb7eb4166a16b5066a11ade82cd4075
  | 5, 8 => 0x93059a80eb05a33421d614166843ad69d0599e585059a80eb4a0b3421d6b526684d2d9accd09a5ad5673342b5a0bd66a16b4156849ad692cd4105ad39db350b599a120396b52668482c166843865
  | 5, 9 => 0xacf99a120b6e0bb66a16b5066bd0ad6a0cd7a85c15a0b342b76b3342416e5682cd0ae0ad059a85bb5a0af42b5a0b342516b4166a0a2dead259a85ad220b350b7ab5266856b4782cd42d682f19a35
  | 5, 10 => 0xad059a802b6ab41504d6ec166843ad676cd4105ad059a118b5a4b35ca1405682849a5682a11135bb599a134b76b3350696b416678c2e0ad399a15c15a73350b5a74166616d4166bd4280ad257284
  | 5, 11 => 0xad399a814b5a1c16685673e66a03ad697059a15ad399a126b5a73350056b4166bd0ad682cd4245b5599a820b5a0b342296b4166a052c17ccd0875015a72126802b4e504d00566684825682cd0815
  | 5, 12 => 0xad160b342b5a2c166a16b4066a10ada82cd4075aca109320b5a7415c856b4e82b942d69d2d9a8501059a10e95a7335e85404166a03a569ccd7a85ad059a100b5a0b350016b4e668452c176cd4075
  | 5, 13 => 0xad05d3342b7eb4966a16b4b82cd1ab350848075ad059a10eb5a0b3501d6b41668c52d69cfd9a15015a72326905421261d6b4166a06ad682f98285ad4e0b350a02733421d30569ccd1a809ccd4074
  | 5, 14 => 0xad059b050b599a126416b415e849ad6508c9905ad3a0ae46b5a73a66a1405680cd0a56668480c5ad399af46b6e0b35e856dc166bd42d69ccd0875ad399a80ea02b2126412b4e668c5280aca09904
  | 5, 15 => 0xaccd7a120b599af50416b5082cd0adbad05093501399a30e95a84166a16dd682a09ad6668480a5015909a2696e7335ea16b3350405280aca0d134bb5a0ac42b5a1c1424d6b4166c10abe66a08075
  | 5, 16 => 0xcd0900e9059a1261d403350403a416684381582a11930eb059a80e056dd69ca09adbaccd0905b7599a820b599a1344d6c5682cd0ad666a0d135b15a0b350b5a73360a14041424c3a0082a09874
  | 5, 17 => 0xb7059a80ea019a1341d003350683a5aad056285ad059a13ab5a0ba668d6b4166a0ead682cd40b582cd7a10eb059a8481d59a846403ac166bd4075ad05fa126b599af42696b335ea0d2d69cfd9a35
  | 5, 18 => 0xaccd0900eb5a34166856b3350403ad68d059a85ad399ac42b6e733501d6ed68284c2ddad054185accd4101ab5a0a1261d6b498ecd42d682a09875ad399a30eb5a0b350596b4166a012db82cd0875
  | 5, 19 => 0x566684d075bd59fb342b59cb342696b3350683ad682cd4a15ad059a950b5a0b342816b4166a102c17ecd0875
  | 6, 0 => 0x15a4c166a14056a5059a15ad4a0b35085af5682cd4236017ab416685405ead059a85015a0b342696f5682f99a86ad059a84641805682cd0905bd5a0b3508580569d059a35ad05f335041805682cd0985015a0b350616b4166a10906
  | 6, 1 => 0x1059a8421d40567ccd4105ad059af5085805666a10905ad059a8424d805682a109350002b4e66850000ad399a84016ab4166a14000ad059a140002b4166a1005682ed9a85015a73e66a1405682f99a150176b4166856ed682cd4216
  | 6, 2 => 0x2b3342692b4166a108760002b335069005682cd7a1501599a84641405682cd7a850105f33501d4000accd0904015a0b3424d4000accd4104ad05fb35085805682a11935b75a0be66a18000ad0509340002b41504d0000ad399a34
  | 6, 3 => 0x2b4966a12b4166b14216ad059a8461d805682cd0875015a0b3501d6b417ecd4236015a0bf66856b417ccd407601059a8461d405bad399a8500020b3421d000082cd4074ad05fbe66a1ab4166bd4236016eb416685405bad059a85
  | 6, 4 => 0x15a0b34279405682cd41e5015a741668540569d059a85ad059ac508d805682cd6215015a0ac508d6b4e82f99a86
  | 7, 0 => 0x5682cd4235015a0b342802b4166a12b417ccd42d682cd4215
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000a00000015400000000000002a0000002a00000050000000500000002a0000002a000000440000004400000028000002a80000001000000550000000000aa00aa00000000015400000000000002a002a000000000050005000000000008800aa0000000000540054000000000088008800000000000005500
  | 1 => 0x22002200200020004400440000000000880080008800800110010001100000022000000aa00aa0044000000440000008800000080000001000100010001000200020000000000040000000400000002800a8002800a8005000500550055000a000a000a000a00140010001400100008000802a802a800000550000005500
  | 2 => 0xa000a00000000001400100014001000280000002800280050000000500000008a008a008a008a01100154011001540220022002a802a8044004400440044008000aa008000aa0100014401000144020002880000000004000400055005500800080008000800100000001000000008800880088008801100110011000000
  | 3 => 0xaa000000000000015001500150015002a002a002a0000005400540044004400a800a8000000000150011001500110028802800288028005100500011000000a000aa00a000aa0140015401400140028002880280028805000500055005500a000a000a000a00140014001400100028002800280000005000500040004000
  | 4 => 0xaa00a000000000015401100154011002a8022002a0022005500440050004000aa008800880088015401100000000002a8020002a8020005500400040004000aa008000000000015400440154000002a8008002a8008005500100055000000aa000a00aa000a015400000154015402a8000002a8000005500000050000000
  | 5 => 0xaa00aa00aa0080015401540154000002a802a80280028005500550050000000aa00aa00880088015401540100010002a802a80088000005500550010001000aa00aa000a000a015401540000000002a802a002a802a005500540055004400aa00a800aa0000015401400154014002a8028002a8020005500500055000000
  | 6 => 0x5500550055004400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6126714c5ade8f5202631044ad606561264148129a89161264148129a891202631044ad6065202631044ad60654100704c584c8f44100704c584c8f45791cad99529d9216918a9185215025791cad99529d925791cad99529d92478048d89408c92101182010121100101182010121100410040481008890
  | 1 => 0xb87fb7276bf736da86e35266ad626db87f872323b3309b87f872323b3309dfd9cefbb529f9a985986232121308985986232121308b87f872323b3309a86e05222292209985986232121308202631044ad60655791fadddd6ddf60000300448440640000000000000005791fadddd6ddf66126714c5ade8f5
  | 2 => 0xa86e05222292209dfd9cefbb529f9adfd9cefbb529f9a9ed98eb3a52170a478078dcdc4ccf667a679dcdedecf75791cad99529d92478048d89408c9267a679dcdedecf767a679dcdedecf7202631044ad60655791cad99529d92478048d89408c92068008908400402b87fb7276bf736db87fb7276bf736d
  | 3 => 0x884804222000208ffffcffbb7bbf9bbeff8fb3a7b370befee4dfab69ae9ba86e05222292209dfd9cefbb529f9affffcffbb7bbf9bb87f872323b3309fffffffffffffffffffffffffffffffffffffffffffffffffcffbb7bbf9bffffcffbb7bbf9bffffcffbb7bbf9bbeff8fb3a7b370befee4dfab69ae9b
  | 4 => 0xa86e05222292209dfd9cefbb529f9adfd9cefbb529f9adfd9cefbb529f9acfc84cfab408e9a884804222000208dfd9cefbb529f9acfc84cfab408e9a884804222000208beffbfb7eff776fbeff8fb3a7b370bbeff8fb3a7b370b9ed9beb7ed6576edfd9cefbb529f9a9ed98eb3a52170a9ed98eb3a52170a
  | 5 => 0xfffffffffffffffbeffbfb7eff776ffffffffffffffffbeffbfb7eff776fefee7dfefedeeffefee7dfefedeeffb87fb7276bf736db87fb7276bf736da86e35266ad626da86e35266ad626dffffcffbb7bbf9bffffcffbb7bbf9bbeff8fb3a7b370bffffcffbb7bbf9bffffcffbb7bbf9bbeff8fb3a7b370b
  | 6 => 0xfffffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x12088418a8c309512088008a0c00159238849ca8c389500008410a8430919e3807dc08838c40c00075008030c09e3807dc08838c48c3007d408038c0ad742ff55803dc0214428215000500a07024951803c80000004100803080ac7027d51803cc0ad742ff55803dc00d040f7048031c08c3007d408038c0
  | 1 => 0x408004100b032a040800000030022041840c304b033a0418408204300320edf42ff55b03fe0418408204300320408000000300220000004100803080000000000000000000000000000000ffff6fff5f87fe4ffff6fff5f87fe4ffff6bef5784f64f3ff68af5784f24edf42ff55b03fe09e3887dca8c38d5
  | 2 => 0x9000a07801b00009000a07801b00001410083b08a00001000003800afffffbeff7fcf7fbe7bf7dfbcffcdfbf7ffffffcffddfb27bf08fb4fcc1f9e3897dca8fb8df0c009750a87b0db00009000a07801bad74bff5f87bddb00009000a07801b00001000003800a4d840f704b033e0418408204300320
  | 3 => 0x40835002073c22ab27bf49fbcffc9f324bf00bb4fc41fb27bf08fb4fcc1f120bd00aa4fc01fb27bf08fb4fcc1f41849c30eb7b3bb41849820e37833b9e3897dca8fb8df12089418a8fb09f0c009750a87b0dbad74bff5f87bddb00009410a87b09b00009000a07801b00009000a07801b00009000a07801b
  | 4 => 0x4083d002a77c23bf3fff8aff7fcf3ff2fbf08fb7fce3f528bd00aa7fc23ff2fbf08fb7fce3f528bd00aa7fc23f61c7f823f77c73b4083d002a77c23b4083d002a77c23b61c77823573c72a61c77c335f3f7aa61c77823573c72affff7bef57bcf6eedf77ff75f3ffea61c77823573c72a40835002073c22a
  | 5 => 0x73cff82bf7fc73f73cff82bf7fc73f528bd41aafff2bf528bd00aa7fc23ff2fbf08fb7fce3f528bd00aa7fc23f538fd82ae7fc33f528bd41aafff2bffffffbeff7fcf7f528bd00aa7fc23ff3fffcbffffffbff3fff8aff7fcf3f73cff82bf7fc73f61c7fc33ff7f7bb61c7f823f77c73b61c7f823f77c73b
  | 6 => 0xf3fff8aff7fcf3f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x122041840c3081061010c2001440420818410004206084081080821000000600008000080000
  | 1 => 0x12440648800e102142062840850808a100
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 97 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 1 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 97 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 97 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 97 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 97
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
  | 3 => 1
  | 4 => 179
  | 5 => 427
  | 6 => 73
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x3432d826
  | 4, 0 => 0x5e6c4c015e0082895d748be55cf678085a93cf8859ea877753fd5a9652aed71a510d33b8508662c44f5420d24d3d9db54cc1aa394a72c21048c29dfe4823ddbd47fb8b93465d5ede441f0a9742c348e74211b9b7416c5a43412204804005de443f671e033bdd1995393221f838ca2de7382b6da6381d0866377e4825372c578a368d974935efecb43540297934a16938339e8617338d443432ffc5d62fcef0142f52fc982f302fd32eb43c572cf054182c352abf274fb5b824f97a622187cb05216c17471fcdd2921aa7ee841603e65814eb7dd113c8cd340c72038f0b3149530b1b49940ab445bf0a928912095fc9c207f59af50414236f012fc431011aca4c
  | 4, 1 => 0xa6284246a61c4cc3a59e7beaa5742d81a4d56d40a3503ce3a241e35b9f018bce9e62cb8d9bdc4fce9b442fb69af8664a9a59a60995e93258926c88a691cebefb912ffeba8eee26ad8e8629bb8a53010d89122b3888b1b0788727b2c58512d8ab83e319b3821753fd81e8b27c81c11a2a7e6da22d7e073af67dcee1ec7dc3a9b97c7a530b7bc9134b7b4e787779fbcd437731f1d076bdee537693318f755671987498e80873d73f23737495b8730d91e3715c518c70562ef86fcb25916eb8589b6e2cf8dc6e19985a6a9ceea86a4b8156693bf44167dce77567c8e90367648b9566b68fbd666da9576608f975656e933b6283670f61370cd860068b9e5e891e02
  | 4, 2 => 0xfdb9eddbfba62c53fb8e42c8fb134475f83ca471f830add8f7ef17aff7b6c140f7accb42f5f667f1ed5f10acea49467fe9aa863ee3fb07a0e07ca5a7e060c0ded9ee1f2bd9602a33d8c169f2d854afdbd767a36cd68d8cdfd5f5b1a7d5eecc9ed31e3441d01f7db1cf80bd70ccb385abcca5073ec6276702c422ae25c3de8abac256d46ac1281fbbc09a8464c04d1b36bf2314d4bc5ecd8bbc2b6da2b9f8f5cbb95a358ab6bdc0abb53554cfb2bd456eb21e852db044285faebdf2e1ae1f32a0ab05c5dfaa67059ea63d3c2b
  | 5, 0 => 0x2add4b592aba415d2a3e8b182a1b811c29c7879f29ac4927286095e5281d30ba27c1d5a4277e707927600886270a869926c14845266f5c6b25f46efa23a9f44d237e9100230b340c22dfd0bf20d1bbbc205b50f01ff9224e1b57039a1b3e1fdb1b10a0551a7966391a602eed1a34cba019f9c53619960b5f195a6ad718db3619178acc3d13c8cd3413a1ef2e137f9de713032eed11e720e311aca80e11319028109ceded0f4f85e90eb0c5a80bfab1cf0aefe6470ae35ad80a5ee45c0a5829ce09b9698d08888e060813d58c07753e0b0775154b070e117606a50f6b063e0b960512dec9030db15b02c0fc4b028a74ad026ec0ef0207ed4501ebb46c01d000ae
  | 5, 1 => 0x537ede7953717b4a52a7a9af523c886c51d5032651c365f951c0ccb151330dc451220c704f43aff94f2fa2844ef4e9c24e90e2434e20c8524d86d79a4d4667894d39f5714c9b35304c361ce04c0ab9934c0a66844b6bf9524b00d80f4ad600264aaf6abd4aa0e01c499b1c06484edc4b47d8471047b01c0a465d5ede44e01bd0427be7584165a55d3f9fd69d3f5a663b3ebba5fa3e8fe2473e646bf03dd8754c3d0f7c8c3c70bc4b3b1e783d3a5014cd39fac200395c01bf392cb51038a1200d38025fcc37f2f22b37109f8c367b5bc935c5319f3526715e32659f5230eee17030ec0bc130e1118e3056ca7a3050212f2fb80a392c8734a72c5193d72c047453
  | 5, 2 => 0x7ba8191d7b845a807b6e802f7b5c98b07a8c81617a86d39f79edc12079e1d40179a8c6fb794313c078e31bcd78445b8c77fc0fe977dd57b77731f1d07693318f768dc07173da5391736f324e72df858872d0720d72cb2650726d169e7217c48d7179044c7112007770b517916f5210146e19985a6d4399376c6397636be21bb06a9ceea86a3d53ef69b96c3b6865d6d3679dccaa66b68fbd66a6a91b660d3bf16607e8da65966d9b641335b8624c9be35f704bd55f2f79de5efc00f25ed18b945ea1f0a05e90b99d5e6b245d5e5d40b15e4711085e03305f5d4e92af5cc913dc5ad9b01c5ac9705857a0eb0a55215efd550383f654bdb86e543cc00053d87f1f
  | 5, 3 => 0x9bd164819bbd80dd9ac10c1c9a5cdf329a3cb09c9a245761999df05b99489e4a987f8fa098188bcb97fb2f0297c4dbb6975081a2965d8ca595993e36944a248b93dd7e2592abae2e91fb54c191dcaee0913dee9f90dddfef9099142290892b598f86722e8f29535d8eee26ad8e7643198ddcd5ef8d2633b18d13c7458c9f5e4b8b51071988f651b188579170882688ce880ee7f687b862c0877dab67872aebee86f74cf086a12592868c2bad86715bb086371cd385d29b6f85985c92848ba3b3837be99282f7fa63828cd9208238868b820b704b81e03b708171f7da8129717d80d3379980bf766d7f74e3de7e6da22d7e1f423e7dcee1ec7d4ff3567c403935
  | 5, 4 => 0xbae2af84b97a0735b947710ab8db46f4b8a8b0c9b86a4d14b858c557b7cb8cd3b7ba0516b73c8577b6ddc863b68cfd82b63f0822b57914beb4795884b4286b50b3da9843b3cc3a46b21e852dafa21806af15734aaf0357c5aebdf2e1ae1f32a0adf86a3cad9a31b5ad59a9fbad2f1072ad176f12ac30ef48abb28765ab4b8390ab213527aa8274e6aa7cd255a9f917afa94191d8a8a2d197a82ffcd1a5c8a78da5be4d95a561a3b8a544bfd9a51f8d54a5159749a4d56d40a4ae9374a499998fa476d708a30d14dea291cd38a2681541a1c95500a1988f8fa1933c78a18c0922a0af524fa018de2da010920e9f36df5f9e62cb8d9d2e174a9c8f57099bdc4fce
  | 5, 5 => 0xe7b0a13ce72e1917e711e0fbe68f58d6e49c75b7e457c5c8e3fdb576e378f6bae2895b3ae1ea9af9e11e13bee0022aa6df7e2bb9df5d8cc7de6e7198dc15ee1dd9602a33d81aaaa7d7e63be2d4b307b2d44c7604d2b912b9d24c6c53d1e8e043d06f5e31cf41bb1fcd98418bcd2a4cc7cc6b8c52cc147ef7cb75beb6cad192bacabb8737ca548362c9bff547c836213dc8152c6ac687e9acc58f76aec45ef107c4096bdac4088c16c3d6156fc3c3dc27c36aab99c1d87548c0ffc3f7c04f299ebfe1073ebf9434fcbf073d30becb670abe2d26a3be2ca6c9bd524f58bd26ec0bbcccdbb9bc882bcabc5e8b37bc59fe02bc4c8b42bc2b6da2bb212619bb1dfcfd
  | 5, 6 => 0xff61214afec26109fdbb90c3fd752a7cfc240c2ffbb4239ffb854beefb6c8878fb15635efacdc837f8582f57f8137f68f7b96f16f7b12977f71bb4cbf667cfbff4cb76dcf4b2ed1cf4787342f458dccaf4432207f433d934f42cb69bf4142cdbf3d9b301f39518f3f32e404cf2bae358f28f800bf253df83ed74ad37ecd5ecf6ecd54247ec368206ec1df33cebb6ef67eb7f32fbeb6927bceb0f176aea98fa68ea85c9d3ea705729e83673b4
  | 6, 0 => 0xbcccdbb9bc882bcabc2e1b78b4b05f6baa23deaea476d708a46c757da23c5eaf9e26f4b59c8f57099820f9689741b1ca965d8ca5920ceded90892b598fea6b18884ac1d1837be99282fcfafc80d33799807cc7947deeb3977d4ff3567cdef9767c40393579edc1207828c51d7693318f747d59f9726d169e71ce565d70fa15b66fea5b956d97e3806bb4f0806a3d53ef69d6501a690e45f16798093f660d3bf16607e8da658e4d5b647e933a5ed18b945a0cb06259b20b3a539dffbf532f0fb7527badf4511900f850addfb54b9f98504b6bf9524b00d80f3f161bb23eaafa6f375431ea333f32142c6e4feb2afe544a26c1484522dfd0bf19960b5f0b1e2ac4
  | 6, 1 => 0xfb854beef83c87b1efb36f50ef2f6e4eeb7f32fbdf29555bde6e7198dc180d06dacdda10
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x550c5a9415a20009c00b0175a96a84286841c75aa8a1581602802041d001ac60802a71a06942490
  | 4, 1 => 0x8288b956646814843887181d6825008020b04de802c8330c44aad445a2d52540e2c0755a6c7b156a
  | 4, 2 => 0x586b19c0581ca4840809c4000408122ca14b2b04a12084d0084088850e001c64
  | 5, 0 => 0x2802060600800130000700c030000b014e780d2b000e51800000011054e718c00001440954038403
  | 5, 1 => 0x1140000e01848b20008284a50040171420180071b80420ea838c0038c0719e20000050160180c00
  | 5, 2 => 0x8c0028c2b02cec9a4020149320000001401a9610000000ca008c7001ce0a8e630542450d33580a1
  | 5, 3 => 0x4b02308a62c205810c0942001000044052017650011504b0892050040000c03030aa0852000000
  | 5, 4 => 0x3c0100409020c0c04560582006000082a004ad445ac20285912420428c90080e0042295816a08000
  | 5, 5 => 0x280202388738c1100007041010303008e200420b1a14a01404002230000c2960b22ce700e29482c0
  | 5, 6 => 0x210319401581709c0e3000e0000a01802018115a8007404eb00160
  | 6, 0 => 0xc00084000802000400080010000000400080000042100020080000042000400080201800100c60
  | 6, 1 => 0x10002308000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 1 => checkCutEntry dom_144 roots_144 5 s ws hint
  | 2 => checkCutEntry dom_174 roots_174 6 s ws hint
  | 3 => checkCutEntry dom_178 roots_178 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_191 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_144 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_174 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_178 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_191 goalM u ys) : RunD dom_191 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_191 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_120 : ∀ i, 120 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 128 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120)))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 72 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
def RootG (s : Nat) := ((roots_191.map (· &&& dom_191)).sublists.all
  (rootCheck dom_191 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_191 roots_191 goal_191 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_191

theorem low_191 : Lower dom_191 roots_191 goal_191 8 := S_191.noCircuit

def dom_192 : Nat := 0x5555555555555555
def goal_192 : Nat := 0x4540444005551555
def roots_192 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_192 : Lower dom_192 roots_192 goal_192 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 6, 14)] (by decide +kernel) (by decide +kernel) low_191

def dom_195 : Nat := 0x555500005555
def goal_195 : Nat := 0x444000001555
def roots_195 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_195 : Lower dom_195 roots_195 goal_195 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 12, 14)] (by decide +kernel) (by decide +kernel) low_102

def dom_200 : Nat := 0x555500005555
def goal_200 : Nat := 0x444000001555
def roots_200 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_200
def pairsG : List (Nat × Nat) := [(36, 38), (34, 42), (34, 38), (44, 46), (40, 42), (14, 46), (40, 8), (14, 12), (34, 2), (14, 10), (36, 4), (32, 0), (14, 6), (44, 12), (34, 46), (36, 46), (32, 38), (32, 42), (40, 46), (32, 4), (36, 6), (44, 42), (44, 38), (34, 10), (32, 8), (34, 6), (40, 12), (32, 2), (14, 38), (40, 10), (14, 42), (36, 12), (34, 0), (14, 4), (36, 0), (14, 8), (44, 8), (44, 4), (14, 2), (40, 0), (32, 46), (36, 42), (32, 12), (40, 38), (32, 6), (32, 10), (44, 6), (36, 2), (40, 4), (44, 10), (36, 8), (40, 2), (34, 8), (34, 4), (44, 0), (14, 0), (36, 10), (40, 6), (34, 12), (44, 2)]
def r1sG : List Nat := [0x24, 0x22, 0x22, 0x2c, 0x28, 0xe, 0x28, 0xe, 0x22, 0xe, 0x24, 0x20, 0xe, 0x2c, 0x22, 0x24, 0x20, 0x20, 0x28, 0x20, 0x24, 0x2c, 0x2c, 0x22, 0x20, 0x22, 0x28, 0x20, 0xe, 0x28, 0xe, 0x24, 0x22, 0xe, 0x24, 0xe, 0x2c, 0x2c, 0xe, 0x28, 0x20, 0x24, 0x20, 0x28, 0x20, 0x20, 0x2c, 0x24, 0x28, 0x2c, 0x24, 0x28, 0x22, 0x22, 0x2c, 0xe, 0x24, 0x28, 0x22, 0x2c]
def r2sG : List Nat := [0x26, 0x2a, 0x26, 0x2e, 0x2a, 0x2e, 0x8, 0xc, 0x2, 0xa, 0x4, 0x0, 0x6, 0xc, 0x2e, 0x2e, 0x26, 0x2a, 0x2e, 0x4, 0x6, 0x2a, 0x26, 0xa, 0x8, 0x6, 0xc, 0x2, 0x26, 0xa, 0x2a, 0xc, 0x0, 0x4, 0x0, 0x8, 0x8, 0x4, 0x2, 0x0, 0x2e, 0x2a, 0xc, 0x26, 0x6, 0xa, 0x6, 0x2, 0x4, 0xa, 0x8, 0x2, 0x8, 0x4, 0x0, 0x0, 0xa, 0x6, 0xc, 0x2]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xe0e0e000000, 0x202020000000, 0x222222000000]
def goalM : Nat := goal_200 &&& dom_200
def NN : Nat → Nat
  | 3 => 11
  | 4 => 66
  | 5 => 72
  | 6 => 15
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4b7bc16de84f8acc58f7b81b3f9a25b95d685b591b0d84d8f96a6fc72a047ee6f4ac8be4865fc833350d3c3
  | 4, 0 => 0xd7ac7ad8d11365d4b3e93c9aa66947c9a35aa4049f0c5cb59d9bb2eb9c632a7a97e7e9878d2f09e67c24a50479851637740eb96272c974296f394d5e6ea9c75e652a874d63d582a861161cc760801e066070736f5d90d70d59cbb2cc50affc40496c219948b5201e486ce4fd468f6bb94530b3db4185abc440a7392a399ceb3434610d33306f7f5e2caeb84629ff005529ac06002875658825b740782107835b201c61ca1ff059861fa4c58c1ef94bce1e341bc21d5149901ba4c5ab1af60b9116550ca612b81ef910ae87aa1080df130fc5e2b80f433d6b0f3e5f820c726e1b0a09c70709e1979104cc0f9c04855bbd042edf790357d7a2025ca40e00d64418
  | 4, 1 => 0xe9034049daf0bd50
  | 5, 0 => 0xaf86fed2a83f8049a7798139a6130e28a3640df3a34a57bc94bb5e27909948f19069bd968bee3df585dcc62b848b737e7cef55427c53c8107a0c3593748e1da86f4cd4266a8f842e671b1aba669df659651c839a59bfb17c554ff893548fd237521cfcb251728feb4e0931564ac4eede48ef37bd4615bdcd4286097841a604e440100e8c3f154bb437ba965b36604986350e895c325e7eab2f7ca9c32b6b58052a97cd7e298a2fbc28346dc22701b0a022b655d71fd336281eb48afc1c52a9351c26fae81bf887a118fd7e5916227638135909be132cfacf0d19efa50bc5f7d208b7540d08a8b586087d07390748fa3c0261ba3a0159b316004c0d9300477dec
  | 5, 1 => 0xedafbf67ecac28c4ec9d8a3de398439dd0a94b13c330f281b92e31d3b0b951cd
  | 6, 0 => 0xf007c948c1821dfaadd82a4b86717dc47ede6bd8757a2e40662cfb1261d03a9152830763528120304a21cfc9474c2e0d3677dc1a265277da03b1bcf7
  | 7, 0 => 0xd9456f18c59b7b69
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 39
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x423a50e11a2270909738480b1c43a58d79b22708d90384f869c2606ce31b1e6588823
  | 4, 0 => 0x84b940848cb940f49308e96484c9417484ed416484b86864846c882484ddaa849308d9143a6c882484b141146a88d9348500689484cce96484d4b0e484d54154
  | 4, 1 => 0x504448246ab46824846cc11484b8688484d531648484d91472d5416490d5116484dda8d484b8c9148474d924846c88348474d9345c44202484d158d45c8888f4
  | 4, 2 => 0x8d08e9b484b919148f08e9649909f8d48474c9646a74b024846cc91484d5725484d4b11484e8e964850468b48444484484d539648474b05484f550d484c17284
  | 4, 3 => 0x82a8682484d4f164006c88230108b113846cb1148474b1248474b134950a08d4848888941a24282484d50964502428249708d91484d599f484c8d9145c888824
  | 4, 4 => 0x84d521b480b86824
  | 5, 0 => 0x84d57291ab097283a3166426aa0b2c278d5416582d570d04b09aae1a05612e50747a806aa0b0246aa0d9604a01aa8120921355ca542c270d468956ab958d04b09aae1a2d66355c34128084344854
  | 5, 1 => 0x84b8e9b22b09fb56635612e44748ac266b950d58b09aae1ab0970d0a0963425ca0eac27ed59a850108e9b2c9321351a255ab35ca012800108d91384cd72a50b099ae1a15612e501412806a344824
  | 5, 2 => 0x109aa22c90972822256135505812c26ab968d584d598d12ad570d040165426ab86ac26acd416584b941c22b09ab35025404280b86a00850550d484c572822ad57280401404268b86a4a84d57285
  | 5, 3 => 0x84d572814b1a12e5045404250444a4c84cd70d56cd570d04b09a8d1215612e504462b55ca868250109711089221355059612e50447ac26aa0c1656ab952804b09eb55c355aae1a1412c25ca86855
  | 5, 4 => 0x84d572816b0941b2c15404250242a426a6cb0750109a9d2c909aae1a2961355ca002c384b86855
  | 6, 0 => 0x109aae54a161355c3412c26ab940258505aae1aa02135505921355cac6a806ab8682484d572b50a01aae500921355c344a8084b8685484b941d22a0212e501525c26ab86ac26ab950d5
  | 7, 0 => 0x84d570d484d57284
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x22aa00000000444400015554888800008889050000010500aaa00000aaa1414000155542828000028285000000550008080000080801540000155402a8000002a80440000004400800000008000000001555400000002a80000000005050
  | 1 => 0x88800000808110100001101220000002200440000000000808000008081010000010002020000000004000000040002aaa00002aaa545400005454a8a80000a801515000004002a2a000000005400000054008aa800008aa915500001050
  | 2 => 0xa2aa0000000141400001414282800002800505000004000a0a000000001400000014002800000000004444000044448888000088011110000101022220000200044440000040488880000008911100000000222000002220444000004400
  | 3 => 0xaaa00000a0a1554000014002aa800000000554000005540aa800000aa01545400015456a8a80000000550500005505aa0a00000a0b540000015556a8000002a80550000005000aa00000000015140000151428aa800028aad15500001155
  | 4 => 0x555500005500aaaa0000a0a1555400014002aaa80002200555500004040aaaa00002a2b555400004556aaa80000282d55500000400aaaa000000ab555400000002aa800002aa8555000005500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7fffb5afffed5fbcffffefd7fbef9b4fffb4ad7fac59946c2348070a40973dbf85af9fcd576b93dcb7f8f5bf66393d812f8f495628908ca740412f0430000102804106534b7058b9bcd07534b7058b9bcd07430000102804106000000000000000080004a500012a0080004a500012a0080004a500012a0
  | 1 => 0x80004a500012a04b0004b528053a6080004a500012a0000000000000000080004a500012a0080004a500012a0000000000000000080004a500012a0f7fffb5afffed5ff7fffb5afffed5ff7fffb5afffed5ff7fffb5afffed5ff7fffb5afffed5fa4b48b024642058f7fffb5afffed5ff7fffb5afffed5f
  | 2 => 0xf7fffb5afffed5f9c6c27ed070b6a99c6c27ed070b6a99c6c27ed070b6a9946c2348070a4098c2407a506032a88424030006020084b0004b528053a64b0004b528053a64b0004b528053a64b0004b528053a6430000102804106430000102804106430000102804106080004a500012a0080004a500012a0
  | 3 => 0xbcfcafef474b6f9bcfcafef474b6f9b4fcab4a474a459acb48fa746432f8acb48fa746432f8ffffffffffffffff7fffb5afffed5fefb7dfb7fef7bfee7b7db12fef695eacb48fa746432f8acb48fa746432f8acb48fa746432f8a4b48b0246420589c6c27ed070b6a9ffffffffffffffff7fffb5afffed5f
  | 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffb5afffed5ff7fffb5afffed5ff7fffb5afffed5ff7fffb5afffed5ff7fffb5afffed5ff7fffb5afffed5fbcfcafef474b6f9bcfcafef474b6f9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x80010410005ffff4ffaf983fc04f504bf85082cc06215c2296593485bfffaff7bfb1f57ffff6ffefba3fd29dea2dd69a20b525162618e5a222d290aa24068a20312bfff8ff3bd91f45ae9d8e71a591d05a08d8401a511105200580012511005ffff4ffaf983fc05162418a58022c0621542286183480
  | 1 => 0x2005b005277d03f90aa34068a6c33a102230060a6c23a00003004026c03a20059001255d02d00009001045c02d00009001045c02d00001000004c028ffffefffffb3fd7dffa6ffedaa2fd25162618e5a222d2102220060a202120000200402200125162618e5a222d2efddcff9f593dc56215c2296593485
  | 2 => 0x9001045c02d6215d22965df4ad4000d009445e0ad00009001045c02d00009001045c02d40005008404e0a800001000004c028b0afb407af7d33f1022b0070e7c23f2005b005277d03f0000b005067c03f90aab4078e7c33fa08db405a77d13f0000b005067c03f3027b0072f7d23f1022b0070e7c23f
  | 3 => 0x6215f22d67ff4bf4000f00d467e0bf0000b005067c03f7167f18f7f7f2ff5162f18f5e7e2ffdffa7ffedaeeffa00003004026c03addea7ddeda6ebfa9dea3dd69a6cb7affff7ffefbefffa5162718e5a6e2fa4000700c426e0ba00003004026c03a7237f22f6fff6bfefdddff9f5dfdedefdddff9f5dfded
  | 4 => 0x5162f18f5e7e2ff6215f22d67ff4bf4000f00d467e0bf1022b0070e7c23f2005b005277d03fdffaffffdefefffefddfffdf7ffdff9deabdd79e7cb7f1022b0070e7c23fae9dbe75a7fdd3f0000b005067c03f7377f3af7fff6ff5162f18f5e7e2ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3081800001840800000c202000006100000002880000001040800000820200000410000000108180000084080000042020000021000000000018000000008000000002000000000
  | 1 => 0xc01100000501080000009a20600004c1030000248818000124404000092200000048103000024080000003840c00001420600000a1020000050808000028400000010206000008100
  | 2 => 0x9804900004912080c009008406003808203001c03101800e00880c006890400003049201001824900000c02080c00500c406002806200001401101800a008800004008406001808203
  | 3 => 0xb01002181809113080c04809a406013408200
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 77 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 13 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 77 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 77 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 77 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 77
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
  | 3 => 3
  | 4 => 67
  | 5 => 133
  | 6 => 16
  | 7 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x97c32e273b2666142701b0a0
  | 4, 0 => 0xcdcc9533c746c9a1c59b7b69c4d2cdd8c4028729bbd07dd3bb9e36adb816b856b55f7c40b3533e5fae3eda1aa6367548a48e730aa1b588918e72e9d188b936cb809ca3ff7f1ef8447ede6bd87c01b5f870d6a08a6f0b0e5e68ff64de662cfb1261fb661958ef201e52c393cf528307635141b3ea4e0931564a21cfc9480da68a45905de4456b36af428609783a5f3da739c287a2371afb2f369bbef33677dc1a34c2f14e2edc15c92eb6aab32c9c152f2bb6b1f82a97cd7e291bbfd51f6feb811ecb120f1c52a935184bb5a217a6e710159536a51464541511f5d4ab113d635b0ea99b190b6979e908a8b58605da3ec105aacfb00578888a0364c03800477dec
  | 4, 1 => 0xff87c5d7ec9d8a3dcebb4a93
  | 5, 0 => 0x4a4463a34a21cfc9476bda56474c2e0d471eeb6d44d249f543c997ca4278ca7141d3be993ed72c813de5c48f3da705e53ce66bb13c972be73bea649e3bd8aa7e3b3454bd3a5f3da7371afb2f3677dc1a33693855333f032632b291a42ec5493a2eb6aab32c79e84a2b2f2c5c2b13c0242ae15afa29e3228e28cbae532664a50525f7efa3223dc72920db40681f089df51bd462cc1b9427cc1a85838a18cff49b18a1007017a6e710167c81f915e03c0d155c8d3f14c5bbb812a8842b112826ac106883910ddf2e570ddaf1d30d465fda0c2942790bc4109f092b428107e84cea06c2d9e40578888a04fdc6c50422736b03b1bcf702d28e4a01b2999000fa74a3
  | 5, 1 => 0xe71ebf28e5bb65f4e4083db1dc7825fdda1dd4ffd9bb4256d9456f18d4d6c6cfcb48830fc59b7b69c42b66f7c1821dfac0268f20b5913e77add82a4bad988931a8203bae9f9010259d0f5e1e9b04c19396595d5a95e679339497395292691a798fba1a448fa0640d8cb527c87e81edef7d8ef9897c8ce3817890fc9076e94ab4757a2e40756f168874064b22737a4fe272c78a156e7b6fba6a5a76ce6732141a666241e4664f8eec662cfb1266248dda645e02316377059f62fc32aa61d03a9161aa3a8860f1230a60e429f960cdab725af621bc59ab2e04559e627c5388206b52830763528120305133951451234c194f74639e4e4f4b854e4262ef4af808c6
  | 5, 2 => 0xffaf160ff007c948eeffcd45edd8af04e932bf97
  | 6, 0 => 0xdd72ead4d96802f2d9456f18c59b7b69c44c091aba375f737890fc9072c78a155720b1b73ed72c813743dafd31af75a21b93d660137976b012a8842b0a72a17e
  | 7, 0 => 0xdd72ead4c44c091a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x284b3
  | 4, 0 => 0x3940c54df8a419e84a502a5a9dfb5fa419aa1a79168708de301bf216e0153718051448a2a6218c3061a4312ac932c7df
  | 4, 1 => 0x1e952
  | 5, 0 => 0x30c30c48431200f20648564b2c205530014410530c40865700030131228164218e19074514c144084304312306202088
  | 5, 1 => 0x48504c1c420349249259931309700030250e1001054524054846c44855124845d231c01209230010158448648c5cd
  | 5, 2 => 0x1360b485
  | 6, 0 => 0x3000001001000000040
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 37 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_102 roots_102 6 s ws hint
  | 1 => checkCutEntry dom_152 roots_152 5 s ws hint
  | 2 => checkCutEntry dom_178 roots_178 5 s ws hint
  | 3 => checkCutEntry dom_195 roots_195 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_200 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_152 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_178 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_200 == dom_200) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_200 goalM u ys) : RunD dom_200 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_200 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 66 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 66 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 72 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
def RootG (s : Nat) := ((roots_200.map (· &&& dom_200)).sublists.all
  (rootCheck dom_200 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_200 roots_200 goal_200 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_200

theorem low_200 : Lower dom_200 roots_200 goal_200 8 := S_200.noCircuit

def dom_202 : Nat := 0x5555000055550000
def goal_202 : Nat := 0x4540000005550000
def roots_202 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_202 : Lower dom_202 roots_202 goal_202 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000, 52, 54)] (by decide +kernel) (by decide +kernel) low_55

def dom_207 : Nat := 0x5555000000000000
def goal_207 : Nat := 0x4540000000000000
def roots_207 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_207
def pairsG : List (Nat × Nat) := [(50, 54), (52, 54), (60, 62), (48, 56), (50, 58), (60, 56), (48, 58), (52, 62), (50, 62), (48, 54), (52, 56), (60, 54), (50, 56), (60, 58), (48, 62), (52, 58)]
def r1sG : List Nat := [0x32, 0x34, 0x3c, 0x30, 0x32, 0x3c, 0x30, 0x34, 0x32, 0x30, 0x34, 0x3c, 0x32, 0x3c, 0x30, 0x34]
def r2sG : List Nat := [0x36, 0x36, 0x3e, 0x38, 0x3a, 0x38, 0x3a, 0x3e, 0x3e, 0x36, 0x38, 0x36, 0x38, 0x3a, 0x3e, 0x3a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3c3c3c383838]
def goalM : Nat := goal_207 &&& dom_207
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7228e99816255eee
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000000141400000000000022220000000000001111000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2824aca61111eeee
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf5fc4b87ebd71428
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_207 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_207 goalM u ys) : RunD dom_207 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_207 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_207.map (· &&& dom_207)).sublists.all
  (rootCheck dom_207 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_207 roots_207 goal_207 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_207

theorem low_207 : Lower dom_207 roots_207 goal_207 4 := S_207.noCircuit

def dom_212 : Nat := 0x5555555500000000
def goal_212 : Nat := 0x4540444000000000
def roots_212 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_212 : Lower dom_212 roots_212 goal_212 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000000000000, 40, 56)] (by decide +kernel) (by decide +kernel) low_207

def dom_213 : Nat := 0x5555555555555555
def goal_213 : Nat := 0x4540444005551555
def roots_213 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_213
def pairsG : List (Nat × Nat) := [(50, 54), (36, 38), (34, 42), (52, 54), (34, 38), (44, 46), (30, 62), (40, 42), (60, 62), (14, 46), (40, 56), (48, 56), (50, 58), (50, 18), (28, 20), (40, 8), (14, 12), (52, 20), (28, 24), (60, 56), (48, 16), (30, 22), (30, 26), (34, 2), (14, 10), (36, 4), (28, 12), (32, 0), (14, 6), (44, 12), (34, 54), (34, 46), (40, 58), (48, 58), (36, 54), (36, 46), (14, 62), (52, 62), (32, 38), (32, 56), (44, 62), (28, 62), (32, 42), (50, 62), (48, 54), (40, 46), (34, 58), (32, 4), (36, 6), (44, 42), (28, 56), (34, 18), (44, 38), (34, 10), (32, 8), (36, 20), (44, 56), (52, 56), (52, 38), (60, 54), (30, 58), (34, 6), (14, 22), (50, 42), (32, 16), (40, 12), (50, 56), (14, 26), (50, 38), (60, 46), (40, 24), (28, 22), (48, 24), (32, 2), (30, 46), (30, 54), (48, 20), (52, 22), (28, 26), (60, 58), (14, 38), (50, 26), (48, 18), (40, 10), (14, 42), (50, 22), (36, 12), (30, 12), (60, 24), (34, 0), (60, 20), (14, 4), (36, 0), (14, 8), (50, 2), (28, 4), (30, 10), (44, 8), (50, 16), (30, 18), (52, 4), (28, 8), (44, 4), (14, 2), (48, 0), (30, 20), (40, 0), (52, 16), (60, 12), (28, 16), (30, 6), (30, 24), (32, 58), (40, 62), (48, 62), (36, 62), (34, 62), (32, 46), (32, 54), (36, 42), (40, 26), (48, 26), (36, 56), (50, 46), (48, 22), (32, 12), (44, 54), (14, 58)]
def r1sG : List Nat := [0x32, 0x24, 0x22, 0x34, 0x22, 0x2c, 0x1e, 0x28, 0x3c, 0xe, 0x28, 0x30, 0x32, 0x32, 0x1c, 0x28, 0xe, 0x34, 0x1c, 0x3c, 0x30, 0x1e, 0x1e, 0x22, 0xe, 0x24, 0x1c, 0x20, 0xe, 0x2c, 0x22, 0x22, 0x28, 0x30, 0x24, 0x24, 0xe, 0x34, 0x20, 0x20, 0x2c, 0x1c, 0x20, 0x32, 0x30, 0x28, 0x22, 0x20, 0x24, 0x2c, 0x1c, 0x22, 0x2c, 0x22, 0x20, 0x24, 0x2c, 0x34, 0x34, 0x3c, 0x1e, 0x22, 0xe, 0x32, 0x20, 0x28, 0x32, 0xe, 0x32, 0x3c, 0x28, 0x1c, 0x30, 0x20, 0x1e, 0x1e, 0x30, 0x34, 0x1c, 0x3c, 0xe, 0x32, 0x30, 0x28, 0xe, 0x32, 0x24, 0x1e, 0x3c, 0x22, 0x3c, 0xe, 0x24, 0xe, 0x32, 0x1c, 0x1e, 0x2c, 0x32, 0x1e, 0x34, 0x1c, 0x2c, 0xe, 0x30, 0x1e, 0x28, 0x34, 0x3c, 0x1c, 0x1e, 0x1e, 0x20, 0x28, 0x30, 0x24, 0x22, 0x20, 0x20, 0x24, 0x28, 0x30, 0x24, 0x32, 0x30, 0x20, 0x2c, 0xe]
def r2sG : List Nat := [0x36, 0x26, 0x2a, 0x36, 0x26, 0x2e, 0x3e, 0x2a, 0x3e, 0x2e, 0x38, 0x38, 0x3a, 0x12, 0x14, 0x8, 0xc, 0x14, 0x18, 0x38, 0x10, 0x16, 0x1a, 0x2, 0xa, 0x4, 0xc, 0x0, 0x6, 0xc, 0x36, 0x2e, 0x3a, 0x3a, 0x36, 0x2e, 0x3e, 0x3e, 0x26, 0x38, 0x3e, 0x3e, 0x2a, 0x3e, 0x36, 0x2e, 0x3a, 0x4, 0x6, 0x2a, 0x38, 0x12, 0x26, 0xa, 0x8, 0x14, 0x38, 0x38, 0x26, 0x36, 0x3a, 0x6, 0x16, 0x2a, 0x10, 0xc, 0x38, 0x1a, 0x26, 0x2e, 0x18, 0x16, 0x18, 0x2, 0x2e, 0x36, 0x14, 0x16, 0x1a, 0x3a, 0x26, 0x1a, 0x12, 0xa, 0x2a, 0x16, 0xc, 0xc, 0x18, 0x0, 0x14, 0x4, 0x0, 0x8, 0x2, 0x4, 0xa, 0x8, 0x10, 0x12, 0x4, 0x8, 0x4, 0x2, 0x0, 0x14, 0x0, 0x10, 0xc, 0x10, 0x6, 0x18, 0x3a, 0x3e, 0x3e, 0x3e, 0x3e, 0x2e, 0x36, 0x2a, 0x1a, 0x1a, 0x38, 0x2e, 0x16, 0xc, 0x36, 0x3a]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xe0e0e000000, 0x1c1c1c000000, 0x1e1e1e000000]
def goalM : Nat := goal_213 &&& dom_213
def NN : Nat → Nat
  | 4 => 49
  | 5 => 147
  | 6 => 130
  | 7 => 70
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf8b42f6df6257140f57299aeeb7c0af8e9ea4807e60f9133de64bd5fdc65a80fd1150cbccd029f94c45550cdbbc63e25b986fa9fb8880951b4463341a56bf5f9a549207fa4a11ceca1241a5a9f7f2b149c2044b794786a7892acfb5b9049dfe48830deb387b88c188788af2b7924cfe16cf6a79868bf2d78676079e766e027ca608139205eb5cd625b14bf5b461a3ae440458a873a22a3b4375f61f1371bf3563448465933adf2ad2f363a211fd331a61f33e00b19744a0018cc1a780fc8b8560ad8ad2f
  | 5, 0 => 0x673c33d364ca76f864bb32be628d13256116e1cd60f0a9d4603e1a9d5f0143425d8940425ab03a1f5a5899485a08368c57d92b5856bcece254e644b4546b69e251a78ddb5065502d4f3bf80e4cbec8d8497d331948a1dd00481414fb46ddcb0a4267f88f41d25f453fd8ef933f84cf7f3d97f8533b973c973a7eafbd39052a5538da98df348f0902326f56ca308821073070417a2e29b1522bfaa61e2b1ba74229c2b8d5267234cf23c59fcf22810493224eee4621361b821f776b5b1cf8c63d1c08a96e1666ab1b1589a972145ef398141ce7020d308f5109762dc10892da01081b304a080ebed206f6c65403cf182e037151680321ba3b00dbab490085b629
  | 5, 1 => 0xda39423ed6ae849dd5f5d7fcd56cf6f9d406716ad3591377d2679b64cfdd0512cfa9881dcedb63a0cbc21b0acb9aec67c89374bbc6acbc03c5798195c52fd1f6c0e7f657bfe9d030be826141bda70b28b9460f03b76d26b7b4de1dbbb48bd28bafe96475af1f58c6ae4402adac6c8ff6aaef4bb9aad9b34eaa1752c2a8aaa81aa4b1986ca40089d69acd03d79ab44a479a94229e9a24d44f98cacdf794d2060f91bc604c8e4e5fa38d305abb8967c57c88ff9881872455e48340d38c82657d738100ed2a7f304ad77e7b5be97dcd524079d44d0179bc6a6d799c9006775757e2746b9dbc738204c6731d56477053b24f6db0e47f6a557c6969bba1c368529361
  | 5, 2 => 0xff4189e2ff3d2208ff157f6ffc29840cf9fa78d8f8abb657f67562c7f4a7c461f46610dff2b85dcff23705abf0d52c44ecc67b91e735cd7be3a01546e29decbde258f90ee05c2911dfc18cd8
  | 6, 0 => 0x71dfbc7671212e76702a16686fc7bc226e68c6946d67ead66c007be76b207e9969d1430b67a26a9a64169ab762af2bc860d5fbae5cf26ea15c9d736c5c4b809a5c19583d5bf046185857cdf45669f0b8534c234d5115cfbd50341d774f413d3c4f067dd54bb9f4bf4a82b9ea48a7372548a2b9ca46c2f73a45a1aa1d432f2ebe41a9607c3fff155e3e40823c3d3e59b3381c1c033735c44136f9648333cc26433030888b2f8680cb2d08085a28110ad527965c082763ace222e4550d22c72bd0214d28f92145b73e1fccb4751e03f1c71b338b2f1ab7556e1847781e16d8642d1397d12f1295a8a6128cfaac11b1a4930edf19570b77c02208e46fa300df8984
  | 6, 1 => 0xf882a432f7cdb544f6e8a696f2cdff17ecd56762ea5ace83e7033ddae13af426e025acc1dea2b8d2dd05ea69dbc6e5c9d9d0b7cdd91bc8dfd7d93fa2d57d8bc2d47ef07fd35a8fe7d285f554d11e8665cdc378e9c8763727c8515175c728f1c4c6ce12bcc461c465c43091afc1bb7deabdc63b2ebdac654dbd75d872bb8eaa15bb46cd3eb5994af0b4febbeab4a8a382b2aedf22afd3cab4ae495cd2ac939a15ac47fad1aa748a23aa4ebff1aa4b6cf0a34249f69fc48e2a9fb1e99c9c72cc3b9ad498dd97dbd56395dcf8b0930e45b7909ea2728e8949288d0fc3c089ee9fe189db83b888ca1e4887117d9983c24cec8112a1c5770573157454483f7373d4e8
  | 6, 2 => 0xff520562fd301c04
  | 7, 0 => 0xe5228cf2e2d339aadde55a01dc1cdc17db1c1704d7c1ea25d72cca32d54d5e5ccb100c80ca0de3f7c5ea55e1c1a4b069c00b1552b9d7929eb7989143b6b9c533b4e09519af57cabfae1cb33dadf05bd0a904a889a51702629e8d53559cf12cd89b89bde99aa3662799ac43889739c82995b3f9e79409aec9916e546f8c26b56e8c218fa68b03fdee87e10ff68634cdb67878e1b37557c264728c1fc36c52118966a0421165eb5323571946785520dbb95242a5304bd84eaf4a70dfc041782dc64014b6a63b0dd74538eb2da8370f05cb36c831cd3430462c2d26624a2be3d90d2bbef35b25291fd01c5beae0186c5dd01816456815e07c8a11b6feb80de22c09
  | 7, 1 => 0xf7e3568cf67be79df07d65a6ee8379feead57825e718df22
  | 8, 0 => 0xf9219bcdef945754b9f5ec8eb88e7d9fa92b7524a4e5cfac9e7b792b7fc98cc64a8681083ee011902957f7c702274ca801faf53b
  | 9, 0 => 0xc99170a
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x74bd10044854704474b920449ee8f1a49ea8f0e4ace9115474acf0449f0579c474bd00445e7870449e78a8e49ee97a74ad097a249f097244ace972249ee971e4
  | 4, 1 => 0x7488a8449f0579e476e97a2462bd20e49eccf0e45e8870c49ee56244acbd10e49ee97a049eb920e49ee971d49ebd21249ebd20f49f057a249ee151e472bd2044
  | 4, 2 => 0x9ebd20d45e8870449ee57a249ee921649e88a8e47478a84482bd20449ee972249f052154a8e97a249ee939549ec97a449ebd20849ee172449f05724474bd10c4
  | 4, 3 => 0x74a8f044
  | 5, 0 => 0x9ee97a420b3e5bd4e5567ba5eb0e2cf80e97a459ee97a400b3e12f483967ba5e88aaca7a90a845ab3d7a41ca01d2f441127b85ea922cf96f16245a13dd2f48b3e1ac482d5dba5e9022cf98bd2135
  | 5, 1 => 0x9ef9d2f48b3d9af4839404f7478aa4f74e57a45013e0af4893dd2f3c1167ba70bcf2cf7490a8e58690a9308b3dd2f480967ba5ea912cf86f161b59f15e2f48b3e1bd48615d2f48101acf82bd6245
  | 5, 2 => 0xab3dd2f44b59d2f58915eba5e8822809ee951e4013d7a21c93dd2f588967af483862c47a90a8459f25eaf44a01d2f3c1127bd7488aabd6e6ca845ad3d7a41cb3e53d50555d2f483822cb7a78a845
  | 5, 3 => 0x74e17a408b1deaf4a1167af48384acf86f121959f21e2f48b3e5a22a295e9b2a1c22cf96f17a259ee97aa3cb3dd2f483167cc7a6caacf7490a8459ee9c242ab3e13a5e8967bb74bd22cf96bd2135
  | 5, 4 => 0x9ee97a948b467ba48555d2f485422cf8690a9359f2deaf4eb527ba5e9167bd7478aacf74bd209598f521508b3dd2f480d67c35e6c9acb5e88504500e92150895a7b85e91663d5e6c22cf94f17a45
  | 5, 5 => 0x74c17a408b3de395e91405674bd124f9678a8a59f2d7a416a027ba5c911d2f549022cf8abd20b596f559e08b2deaf401161af484c22cf74a921557ae979e08b5a7ba5e89404f5e78724f74bd61e5
  | 5, 6 => 0xad3dd2f3cb3d7a42a39402f4838223a5eb120459f0d79b16b25eaf48115eba485422809ee57a449f31e2c48a027a42a3927ba5890aacf82e97a459ee97ae48b3d7a41c1165af3c2822cf70bd20e5
  | 5, 7 => 0x9ebd5241cb3e13a549165a42a2822cf7ce9215596f17a408b0d7a416115d2f481012cf7abd20659f25caf48b5a7c25e91613a5e9022cf7abd21459ee962a48b55d2f481167ba5e8872d69ee97245
  | 5, 8 => 0xace97a408b59d385e91404f7488aa559ee96245866ca8a08b3dd2f441161bc5e6c22cf74e17a25a13d7a41cb5a7ba485567c97ab122cf74bd2195a33dd2f48b3e5bd5e8167ba5e90d2c77a90a845
  | 5, 9 => 0x12dea22a1167ba5e7872cf5eb120e5
  | 6, 0 => 0xab2deaf4811a9cf98f57a46013e13a5e9161bd60bcd8469f0deaf488180559ee97a4596f57ac4811a7c378bd20b686f52192a11a8c37a90a84600027af4839004f74bd62459f31eaf4889804f92f57a459f2deac4855a7cd7abd6a46
  | 6, 1 => 0x86f56242a11aac37abcd8469f2deaf4865a8cf96f57a4686f52222a11a94f86f5215686f57ac3611804f8ef521559f19eaf5891a7c77abd204696f57a40809804f96f17a459f0deac3655804f86bd20b59f0dfbc5e91a1bd4a90a846
  | 6, 2 => 0x27ba5e8928cf86f579b69f29eaf4811a1bd48542026013e5bd44556acf96f56246015a7ba5e9167c37a9d21569f2deaf4411a1bd5e6c2026a70dea42a11a7c37abd6a269f31eaf4879804f86f179b586f5a2f481180477abd2045
  | 6, 3 => 0x86f521e2a11a7c37a9921569f2deaf5871aacf86f561b69f0deb55e71a7ca7abd21560129eaf481167c37aa111569f31eaf486da7c37a90c9569f2deaf4455804b7abd1045010de2f481167c37abcd996013e53d485567ce7ad17a46
  | 6, 4 => 0xa50deaf5891a7c378bd222600027ba5e7921bd486ca846013e1bc5891404f74bd20e5013e5bd3c5561bd5e90f8469f31eb55e91a7cb7abcf046010deaf461167c77abd62469f2deaf4809a1bd5e90c84686f52150805a7c378bd2216
  | 6, 5 => 0x13dd385e916acf94f57a469f31eac4855a7cb7a90a8469f0deaf4e91aacf86f521969f0dead4855a7ca7abd6246ab3e5bd5e89a7c37a90a8269f31eaf586d80447abd20459f2deaf5889a7c37abcd8269f0d7a4324d804b7abcf045
  | 6, 6 => 0x9f0deaf4845a7c37a6ca846013dd2f4855400074bd20449f0d7ac484d804f98f52155012dea42a1161bd5e9100469ef57ac4815a63d5eb120469f31eaf481180009ee92154013e63d5e6d61bd5eb52046013dd2f481167c37a90c826
  | 6, 7 => 0xa33e1bd3655a1bd5e6ca84686f57a53c11a7c378bd21b6013dd2f549167cc7abd2196010de9b2a11404f86bd213586f54242a11a7c37abd21769f2deaf5879a7cc7abd21c6a33e5bd4855a5bd5e90a8460131eaf481169cf86f51156
  | 6, 8 => 0x96f582f4811aacf98f56246
  | 7, 0 => 0xab3e1bd5e90db80013e1bd365540539f0deaf44d3e1bd5eb121b7013e1bd5e6c23009f0dea84855804f96f57a42ac0004f98f57a4500025bd5e90228000027ba5e9100009f2dea42aa027cc7abd6246013e5bd5e90234f86f57ac4879c04f86f57ad48c027c37abd2026
  | 7, 1 => 0x10deb05e9023009f0deaf586da7c37abd22208e021bd5e9520469f0deb05e902380ab3e5bd5e91a7c37abd2a408e027cb7abd624601467c37a90ab0086f57a42a11a7c37ad57ac48e000437a90a8459f0deaf485423809f0deaf3655800086f579b08a027c37a90a846
  | 7, 2 => 0x27c378bd22d39f0deaf4855c05586f57a408c029c37abd20469f0deaf5890e38086f57ac481180539f0dea42ad3e1bd5e911157010deaf48882300a53e1bd5e91804f86f5a2f48c0004f8ef57a45013e1bd5890ab00ab3e1bd5e6da7c37abd62408e027c37a911156
  | 7, 3 => 0xab3e1bd5e9113cf86f57a43611c0559f0deac48d3e1bd5eb1222700027c37abd1a8086f57a40805a7c37ad97a408e021bd5e90f046013e1bd5e90cb00a33e1bd5e91804f86f521e2ad3e1bd5e90f04700027ca7abd228086f57a40809a7c37abd62432e0004f96f57a25
  | 7, 4 => 0x27c37abd21b2ae021bd5e90d84600027cb7abcf2d39f0deaf5891c0437ad97a408c027c37a90d956
  | 8, 0 => 0x27c37abd62469f0deaf4889a7c37abd2156010deaf4811404f86f521559f0deaf4811804f86f579b5013e5bd5e9167c37abd21b69f0deb65e91a7c37abd21e6ab3e1bd5e91a9cf86f57a46
  | 9, 0 => 0x4f86f57a45
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa22aa0aaa2aaa015445540154455402a88aa80280828005511550000000000aa00aa0aaa0aaa015401540154015402808280028082800050105005511550000aaaa0000aaaa0000444414145454000028280002aaa800000005555555500000000aa00880000000001414141400000000222222220000000000551155
  | 1 => 0x80808080a0a0a0a101010101010101020202020200020004040404000000000222222222222222215545554155455542828282aaaaaaaa85050505505050500a0a0a0a2a2a2a2a141414141554555428282828282828285050404555544440a000a00aa00aa0014001001540110000808080aaaaaaaa8055115555555555
  | 2 => 0xa0a0a0a0a0a0a0a141414141400100028282828202020205050505000000000a000a000a000a001400100014001000280020000000000045454545454545458a8a8a8a0a0a0a0b151515140000000222222222aaaaaaac444444444444444888888888080808111111110000000022002200200020004040404055555555
  | 3 => 0xaa88aa88a888a8895415141554151416a802a802a802a805500550050005000aa008800aaaaaaab5401100154011002a802200280020005500440000000000aa000000aa0000015151515151515152a2a2a2a222222225454545400000000a0aaa2aaa0aaa2ab415545540154455682aa8aa800000005050505055555555
  | 4 => 0xaaaaaaaa000000015555515155540002aaaa8282aaaa0205555505055550000aaaa8888aaaa88895555111155540002aaaa222282820205555440055554000aaaa8080aaaa80815555010155540002aaa802aaaaa82aad555000055554444aaaa0000aaaa00015541514155415142aa82a282a8022005550545000000000
  | 5 => 0x15555555554011002aaaaaaaa82828285555555550004000aaaaaaaa888888895555555501010102aaaaaaa82828282d555555500551155
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7fff0d56526e3357a7fbfdefea92bcbf7fff0d56526e3357a7fbfdefea92bcbf7fff0d56526e3357a7fbfdefea92bcbf7fff0d56526e3357a7fbfdefea92bcbf3efd091452663315a6e9dceeca92381f3efd091452663315a6e9dceeca92381f44880852104020000793012c2202002a3b770504422e1357a068fcc3c890bc95e5fb04c23a59024b61fbe5ddfb8186b665eb04421048024301d3a5cd2a0084a2a17304802a19024b6068e4d1d98186948000e2a9a8914c8850040210156542408000e2a9a8914c8850040210156542408000e2a9a8914c8850040210156542408000c28928910c08500000101161024000000000000000000000000000000000
  | 1 => 0x8000e2a9a8914c8850040210156542408000c28928910c0850000010116102408000c28928910c0850000010116102400000000000000000000000000000000077ef3d72954cf3e30fd7b7ef2e1ecdaa7fff0d56526e3357a7fbfdefea92bcbfbb77e7adeabf5fdff06cfed3ddf5fed5bb77e7adeabf5fdff06cfed3ddf5fed53b772524c22e53d7a06cfec3cc94fc953b770504422e1357a068fcc3c890bc953b770504422e1357a068fcc3c890bc959a14e3adeab75d9cf02c5a12d5f57a558102e6a9a8994cca500422111565c6c08000e2a9a8914c885004021015654240b367e7a9a89d5fcb5044b6d31d75cec0ffffeffffaff7fdff7fffffffff7feff
  | 2 => 0xc488fafbbdd1eca85f97033c376f436ac488fafbbdd1eca85f97033c376f436ac488dadb3dd1ac285f93013c336b036a448818521540a0200f93012c220a012ac000f2ebad91cca859160310356d43608000f2a9ad91cca858040210156d434000001000050080200800000000080100bb77c78d6abf1f5ff068fcd3d9f1bed53b770504422e1357a068fcc3c890bc953b770504422e1357a068fcc3c890bc958810e2adeab34c9cf02c4a10d5e572558810c28d6ab30c1cf0284810d1e132558810c28d6ab30c1cf0284810d1e132550810000442220014a0284800c08030158000c28928910c0850000010116102408000e2a9a8914c885004021015654240
  | 3 => 0xc912f6efefbbccfef93e6b11f5edf7f5bb77f7adefbfdffff86cfed3ddfdffd5c102f6ebad99ccea59162311356dc7e0c102f6ebad99ccea59162311356dc7e08000f2a9ad91cca858040210156d43408000f2a9ad91cca858040210156d43408000f2a9ad91cca858040210156d4340000010000500802008000000000801000000f2298580cca018040200046c4140cc98fafffff3ecbcffbf4b3cf7ef737fcc98dadf7ff3ac3cffbb493cf3eb337f4c9818565762a034afbb492ce28a313fffffffffffffffffffffffffffffffff7fff1d56576eb377affbfdefea9abdbf7fff1d56576eb377affbfdefea9abdbfc488fafbbdd1eca85f97033c376f436a
  | 4 => 0x7fff1d56576eb377affbfdefea9abdbf5e9cfb7fd7e6fdb4bfbf5b2ee6fe797fde8cfbfffdf7fdbcdf971b3e377f7b6b5e8cfb7fd5e6fdb49f971b2e267e796b9a14fbbdefb7fdbcfe2c5a32d5ff7b5d1a14fb3dc7a6fdb4be2c5a22c4fe795d9a14fbbdefb7fdbcfe2c5a32d5ff7b5d9a04fbbdedb7fdbcde041a32157f7b499a04fbbdedb7fdbcde041a32157f7b491a04fb3dc5a6fdb49e041a22047e79493efdfb3dd7e6ffb5beeddeeecefe795f9a04fbbdedb7fdbcde041a32157f7b491a04fb3dc5a6fdb49e041a22047e7949c488fafbbdd1eca85f97033c376f436ac488fafbbdd1eca85f97033c376f436a448818521540a0200f93012c220a012a
  | 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfdf7fffbf7ffffbfdfffbfbbfffffffdfdf7fffbf7ffffbfdfffbfbbfff7fff1d56576eb377affbfdefea9abdbf7fff1d56576eb377affbfdefea9abdbf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7340ffffffef7bdb6cf990447ff7e01b70407ffefee53a936cd990447eb3e01b704052508ce138926c9190447623401b40400000000108100c1010444000001b5340efffff2f7bd96cf990445bf6e01b50406fdcde253a916c9990445ab2601b704052508ce138926c9190447623401b30007ffefee4328360c980003eb3e00028a055f3fad90632a473a448bf8182b62300bdfffbce434b006880002fd5a000208055f3fad80202a06384003f8180843300ffffffee73cb60e980003ff7e00003008001010a41480020000001440000300052508ce03082608180003623400013004089402e62886029000011e0200030007ffefee4328360c980003eb3e000
  | 1 => 0x787e52508ce13cb26c91bb7cf623437b587e400000212cb06c113b7cd020037b487e000000010c300c103b7cc000037b487e000000010c300c103b7cc000037b2400bf76bfc0114703c480802e1fcc00f7c1fffffffffbdfffffd4c77ffffc9fb781fffffffef3cff3efc4833ffffc84b48152508cf0b086f387c483362b5c84a781bfffffded34f93eec4832fdffc84b781fffffffef3cff3efc4833ffffc848781adaf731ec34d936e448309dcbc849781ea8d453ef3cdf3af448311fe7c84a781902321dac14e93664483254d9c8487818001011ac14c93264483014c1c843700ffffffee73cf63ed80803fffec007340ffffffef7bdb6cf990447ff7e01b
  | 2 => 0x787e52508ce13cb26c91bb7cf623437b487e000000010c300c103b7cc000037b587e400000212cb06c113b7cd020037b487e000000010c300c103b7cc000037b283e100000c0042200002b38a4010360083e00000000042000002b3880000360083e00000000042000002b3880000360dfffedaf733feffdff7f7fffd9fcbfffcfffadaf731fcf7d9f7e7fffc9dcbfffccff000000118c349f167fffc0081ffffbfffffffffffffbfcfbff7ffff7f3ffdbff4089403feeb8fc3b7f7fd1e033ffd8ff40000031acb0fc137f7fd02013ffc8ff000000118c309c127f7fc00013ff88bf00000010842090026f3b800013e47b7effffffef7ffb6cf9bb7cfff7e37b
  | 3 => 0xffff508940ffeebeff3f7ffff5e93fff8fbfadaf731ec76d936e6fbb89dcbfe4afbf902321dac56e93666fbba54d9fe4acbf100000d0842693066fbba4091fe4bfbffffffffef7eff3efefbbbfffffe48fbf8001011ac56c93266fbb814c1fe48cbf00000010842493066fbb80081fe48cbf00000010842493066fbb80081fe4871f80000102c14c13044bb3004c1d40fbff52d9ccfffebafcbbff7ff7e373ffdbff4089403feeb8fc3b7f7fd1e033ffc8ff000000118c309c127f7fc00013ff787e7ffefee53eb36cd9bb7cfeb3e37b787e7ffefee53eb36cd9bb7cfeb3e37b487e000000010c300c103b7cc000037b7b7effffffef7ffb6cf9bb7cfff7e37b
  | 4 => 0xccff000000118c349f167fffc0081fffdfffaa0c0537fdfddf9e7fffc07e7fffdf7fea0c0527fdfd7f9d7bffd07e7f7bdf7faa0c0527fdfd5f9c7bffc07e7f7bdfffea8d453ffffdffbf7fffd1fe7fffdfffaa0c0537fdfddf9e7fffc07e7fffdcff42000431bcb4ff977fffd02a5fffdfffaa0c0536fdeddb8e7fbfc07e7feddf7fea0c0527fdfd7f9d7bffd07e7f7bdf7faa0c0527fdfd5f9c7bffc07e7f7bd75fefffff2ffbdd7ffddbf75bfefd5bd75fea8d452efbcd7bad5bb751fe7d49d75faa0c0526f9cd5b8c5bb7407e7d49ffffd2518dfbfdfeffb7fffff76f5fffcfff8001011bcd7c9f367fffc14c1fffccff000000118c349f167fffc0081fff
  | 5 => 0xcfff8001011bcd7c9f367fffc14c1ffffcff52508cf1bcb6ff97fffff62b5fffccff000000118c349f167fffc0081fffdfff4089403feebcff3f7fffd1e83fffdcff40000031acb4ff177fffd0281fffcfffadaf731fcf7d9f7e7fffc9dcbffffcff7ffefef5beb7ffdffffffebbffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x208080000008418000000420a000000210400000010818000000840800000042020000002100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x488100000024404000001020a0000006106000000308280000018410000000c2060000006102000000308080000014414000000a208000000510300000028808000001041400000082080000004103
  | 2 => 0x808200000038418000001c20a000000e103000000708100000038404000001c200000000d10500000068820000003440c000001a202000000c10600000060828000003040c00000182020000009103
  | 3 => 0xc011008000401880c0001090400000008d10200000468808000014441000000a0208000004d105000002688180000134404000009820a000004c10300000260808000012040000000242080000011104
  | 4 => 0x1a061018000d018814000680c40800034062030001a021020000c03880c0006012406000300620300012031018000901080c000309840a000180c2050000c021028000600881400030044080001802203
  | 5 => 0x1c061028000e02480c000701040a00038062050001c031018000e018804000700a40a00038052030001c021028000e01080c000700440a00038022030001c011008000d040810000681c406000340c205
  | 6 => 0x24011020001113080c000881c40a000440e20300022031028001101880c000809a40a000404d203000202690080010120800000801c40a000400e2030001c269028000e1308140007090400000380d205
  | 7 => 0x2c0290200016010810000a8a040800054122040002a0310200014144810000a024408000485020400024261028001213080c0009090400000481020400024069020001202480c000901040a0004806204
  | 8 => 0xa0049010004d1308140026898406001340e2030009a049018004d0088140026804406001300e20300098049018004c01880c002600440a00130022030002c2890200016140810000b0224080005810204
  | 9 => 0x1220210180090134814002a8244080015410204000a80910200054044810002881c40a001440e203000a2061008005102480c002801c40a001400e203000a0069028005003480c002801a4020014009203
  | 10 => 0x1aa08102000d501081000688904000034409203001a203102800d101880c006880840a0034404203001a002902800d001480c006800840600254502040012828902000940348100048898406002440c203
  | 11 => 0xb1222618185890134c142c0481860616024043030a81c049818540e020c142a03012606141340e3050a09a071818504d024c0c008a80c4080045404204002280310200114014810008a0084080035450204
  | 12 => 0x4a81807181a540c018c0d2a0201c60695010063034a09a26182a504d038c15282680460a940484c3054a02026982950d1024c0ca8048086061a2500d3040c9a82898206412034c10320301a6081814406304
  | 13 => 0x8a09a04981c504d020c15b28a00a608d9150113046c8280918236016140c11a80201260698034123044c01a081822600d018c11300680860895340043034a89807181a544c018c0d2a26004606950400e303
  | 14 => 0x15903850304ac81a281825640a140c12300201a6091513009303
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
  | 4 => 79
  | 5 => 291
  | 6 => 927
  | 7 => 442
  | 8 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc252a39bc1bb7deab48bd28bb2f626bfb0184f90ad6acbada7148f9ca1a60b5ba0b547159ffdeab09fa1865f9e4712429c095f7b9a24d44f95dcf8b0932415e9903690258f4c2cb98e1921f18503e0e483c10d6e830ed285821a1d8a7c387c8b792d80646d98cb616817521567c5078e67b4d0495cd89dfb5c19583d511e30a55064c3624ec81bde4e7f6e484caaadaa4934c46a46c4680a466e34ac46640d174101bae73f6513633d6856473c9048ca3716c0ad35a60ff5342842e633c7e7f33316a8323070417a2f7a9cda2c2a571a2c073670290124af282de32027cf868825e25aee253fab6b1cc74e9f17ce69c81664ff8b128cfaac1017524e04291b62
  | 4, 1 => 0xff9346a0f5b0a4c6f2b9ce9ff186c3d7e356c624e10ffaa6e01da97bdfe2f4d7d7856de5d4f68b44d4928a30d11e8665cb3c3bc2c676aa4fc59382c9
  | 5, 0 => 0x3c22e8c13b0dd74538469c55356e3b2333f61ac3334d0a4532d9bbc832b1da433086febd2f96f83a2f4bdb692dc504422da421db2c10dfd02be3d90d2bbef35b2b38c3fd2ad627762aacbbae290124af25dca8b825291fd024dab97023fb251723e747cd23a3dbb3239e964b2376b34d2243c4ab206bab492033efbf1fb99bb61e3e7c611c5beae01ae88824191c46a918a86489162e9c7d162d766e1577b0f514981c9c1427cf631399ec9c12451934118250201144135d0fa79f870f8e97c50f0bf0630d9693b50c99170a0c11a58a0bfc64f90ab8bc8609d97f3509455c0e0897f7df07eed8dd07304af605e5a8c104c4c6e80422e8fb036580eb004c5a5c
  | 5, 1 => 0x8034f0857fa2a4317ec6aecf7eb7c9837e759e9d7c7ddf727c2b99027b2dbab17a3ef2557a1f672b79a5026e77ae751e7767bb9576d7ec13733e47a76c9714e96c27f01a6c0a6dad6b7cad8b6af87d2d6abc5eb06ab7bf446a41f9f36468577563db3f2c6300e8865cee3f435a75d0e95a33b39656beef4c5520dbb9539de00b51140dc050d3b54550b93eaa507a64aa4fac42564f583a934eddbd264d5a3b954d292f5f4cc04ef24bf9b3154b015ef54a70dfc04a2cb8b8472b2e264726bec746d80bb446c4680a461b3b6d45c0056c44d3f532445c8c5643fb54c1434eb9e84339ce34420dbff84170acca3df7331a3d89b7c13d072a563c9409073c2dcf11
  | 5, 2 => 0xb749b388b71d5c1bb6b9c533b4e09519b419c6afb40292c8b1af1696b19bfdd7b17fbe7fb0e33766b0df132fb078f80ab02df0d8aec07fc2ac99b78fab86cc0baa1a0829a988dd53a95b17aea873f15aa80a1e3ca7b7086ba74b1aa0a62f1736a4b6be34a46f5ccda3c2a910a39406b4a2d2b549a164d500a0b54715a09e89a59fb727a79f22a13b9f04de7d9ec4d67c9d5a22439cf3d1429c7204ff9c3ee5359be2a2219b8a00569928a7bb98c4e3b59853fff09808c33d977e41089739c8299730b5c094b6042090808d558e8e154c8e8949288cd54dbc8b6b2e4e898ed1ae881b388d86cac410863af48e85ddc10e83f0592b83a191a58320ca7b82ce5016
  | 5, 3 => 0xed9d3c49ec251e1aeb1718fde9ec99afe94b62f4e93a5568e72eaf54e57dc629e45a38cce3555554e2ed4050e2167f98dfeb8158dfe11802dfa44ddadf930f3edf1120acde7a5ea7de617a64dcb454c7dc69752fdbb41082db1c1704da10d871d9fac01cd8e641aed8d2ca68d6d8e981d61abdaed60285a8d5311c09d51190dfd50c2c8cd285f554d141e17bd08878ddcf38541cce054ae2cdddb2f0cd514c4ccbe6b52acb6ac1b5ca29ef9ec9ad0d88c6806496c5d87ce4c5ae8864c52217dcc4a368efc41b93c4c3f60afcc2ae6a01c1ded900c0421baac00b1552bffdd3fdbdc960aebd75d872bc5f128fba4a050db9f36cf6b8d51063b8be2029b7eff377
  | 5, 4 => 0xffa8e7e8fee1ffa0fe56065bfde2de08fd6859c8fd2066b5fd0044c4fbc1a1d6fbb90bc7fb55b40bfaa79c61fa9e57a6fa41f355fa2c9470f996c650f8f62950f8c9d0b5f8bc31d7f83214c0f5883af6f501f312f4027870f3ac1fcaf349839df2f54d12f2cf6fe7f2b9ce9ff261dfb7f07d65a6f051f2ebef44207dee7fd58dee49f30beddd6722edc482df
  | 6, 0 => 0x11ea207e11c0d3cf11bdc91111b6feb810faba9710e1f04310d5a569103e2b06102fa63b0fcf02680fb37ba20efa62fd0eeed6aa0eba33a50eb222920de22c090dd3dbe30db5f1e10d448b8c0d232e080d1b819a0cdcb9440cc8b9940c99170a0c8c108c0c3d96c90c202b750bab7a800b8b84f60ace5dce0a601c680a049f0609f3cc5a09e0b10209c3bbe20953658708e8b7260854d5110824601a073a248507231fcf070092c906c5d209069e44e20671ed75064abe9e05619231055c6c6904a311ae049c53d7046142ed043edab104294a4904206e2403fb84a403242bbc0246e28202274ca801faf53b0192db44017ee7c80105f5c000d539d80082243e
  | 6, 1 => 0x22ad7109228f759c226ff65b22599ba0220fe44d21a3416121720eab2120d18c20f8cee7207e9f861f5b853f1e7626251e6be7861e51df251e09178f1dca3ed51db7a6f31d9f40731d15026b1d034bef1c9a30e21b86b2901ad9cc7d1a8afe011a7efe6119b32e9019aa5ef61909810218f89e7e187edffb186c5dd0184bbfa118172fd7181645681800ae5017dfa02517c83018179f9fec1794c085177673b1173c0c851734337917190f9a16c23c9a1686284a163ac9dc15cf5c7614dcd51514c49aac14a3ef3a144cb51513eb7c0713de42ea13afef9c1392bb8d138372d1135e8d1f133c804b12e7204b12ab824c12a4b5a612a1467012592443123648e9
  | 6, 2 => 0x3378e9c7333381d4331c857633126f6132ef5d1032da5bb732b613af32af39c53210798431f7e48831f2a49931d2fed63172ecc830d5410e30c6358230beee32309c0ce330950607307ad911306fb57630437bca2fedd6c72fd73eab2fac99822eb249422e31ce162e1b71dc2df307d52dcef0012dbc655d2db5b7582d6c200a2d26624a2c85c8482c3b8c512be23d4d2bcc83902b8ea5a92a2c0b242a00716729804a332957f7c7291c2a4a28b3edc028682d62278fcb51275790002742a8a0272b389326a94a5f26a7d8c8269f15002679b96f2610e4572606041d25bacbef256a85ce254c7ae62505470324ca5c942406f7b523919e25234c314a22db36ae
  | 6, 3 => 0x444ae94343dac25e439662c643934ea7435709ca4354f8eb434eb9e84348c0ba431705fa42548c764224afd741e8008d41d4ccb341cf1c4a41962cbc41782dc64121e2c040349f504002c73e3fdde18c3fd2bdf13f9a70c73f98b3b63f2532a43f21b2683f1c20c33ee011903ecbdd173e4ef0c73dfba2d23dc0fd6b3da32a103d9362f23cee3b223cc9b00f3cc0757d3c64e7cb3c512cd83b6326ae3b4545c83b0bd35b3acae8d13a7df89a39b18da2398f139f39885f9439839a17396379e23933b751391acb9d3864d2373832c1f2372806df36c831cd3666eba6363ea1a235e61fde3584a35735690c9834d70fb434335a4b3430462c33f61ac3339da8a9
  | 6, 4 => 0x53cf9e79539ebd56535c9ecd5313a70752f99dbd52b8016651f7c9e351ed77735172f333512b0020510ade2f50fcc6e850f93537508b07005084eb3b50790f265035273d500b32bd4ff924524fdcb5234f97a7cb4f7a97884f2cc5764f1cb44d4efd79424efbbc314ea2e5664ea037d74e883b1f4e5e85e74e4c8cc04db1f9424d6fdcdd4d67cbca4d5eab4d4d5a3b954d2d4dbb4d024cad4d00c2bb4ce55aa84bd84eaf4ba607b94b89f2e14af340014af25fe14aed78b64aaf11574a8681084a5a7e564a3f905949917edd48b25dcc48ad984f487dd41847b6c9444698ccbc468fb42f467125d6460647aa45f541c1454f256944969dad446cb8544450174f
  | 6, 5 => 0x669cd1ef6663bdae664fb29f662b986d6624993565eb5323654eacc864904d84643473d7641054e86378b9b2631877f6631689ce62c5624062c09cc362bcbbfd623d6a9d61f9b5fe61f5778a61e48eaa61d0b7ec619ba59a612dc77360d21a07608e089b6053bbe5601d232e5fee0f7b5fcd79d35f6e3b385ec355f15eb73ad95e9398f05e8fcdf15e2ad3935e1246ad5e05ede15cd54f545ca4babc5b8951055b79ee515b5ef81c5b34e7345ae323b85a4954de5a117ffd597cd536592f2537590e81e058deddcf583577ed581566475810a0ca57ccb80257701a565740477a572036c456f97eb95664314c559ea9bd559d74af552d450954baed915456f3c7
  | 6, 6 => 0x7ab272337aa9ae6b7aa1d55f7a3508737a2fde8079f6981079c09e6279b85e6a797a2a4578ea5ebf78e552db78dee95778dc7fe67805be8277ae751e76d1c53b7664350b76523c357619243276034a8c7588f51a74f8692074cba3e47444c898738fd9aa736cd9f67368cfa6720e8b3272060af6712daaa370e54dda70d40adb70ab7443709600416fc4d8136fb6c4606f8b2fc76f3e44116ef58b346e289eab6dfa3c5a6d754f286d54d1cb6d511bed6cb2fdf46c79b4226c21c9426c07c3376bb439126a90c1b56a38905d6a2c697569ac5d5969abc66969a44c466999480f693fc9ea6926662168f17cbe68da9bce68718a5b683268ce672fc07d66a04211
  | 6, 7 => 0x8d7fde6a8d4eabb48cfc241f8cc7fdc78cb1d7d18c9ba65a8c94acac8c83f8ac8c218fa68be7dcb48b7de8518b276bb38af1db7b89dac09689a92fe589a472f688e81d3e8878ec88884d673a883f88618797af438767d63f87271ee1871d08cc86e4553386e09c938670c2b48634cdb6862cd81085c73d86854d935484e77474842a263e83a191a58304813282fc48eb828ebf198195c532816b23b780b598d08090b31e8082a451804d91ff800e7cbe7fc98cc67f4575897eee38427ed961ed7ed888657eb755197e87b4c37e7d79617e5893af7e1cd5ef7d991ba47cbe872b7cb7da467ca02d3b7c9fb3377c1adfd67bf975ad7be4f4307b69352a7b0bbbd1
  | 6, 8 => 0xa0f7f996a0f759a7a0ccd7a4a0bba863a07e329da06072629fa59a419f908aa79f429f839efcf94c9e7b792b9e3752239dda3b2a9d4dd3a49d1482589d0a80149c6dc9c29be701279b89bde99ae742589adcaa209aa366279a95a8c59a6096739a1b218f99f9bf6b99cb3bf599c6162d99af56d399ac43889953c1c4990bcffc98a884759858395c979de8129790d5bc9643a50e95959ff79531419294a6c42b9442e2f4943ae17f93d9543d93d3a2d6938f68ea938d2eb992fd633391b25df99194512c916cbf4d9169cf2991475464912a07439111c3c190f8d48d90364a40902d822c8fdf97088f81cc838f49c3728e9681408e1efd948df030768da77799
  | 6, 9 => 0xaed87ccaae3e4d01adad323fada26d5ead6b22efac6c8ea6ac6859fbac401158ac389fffac31d9dcab97c7faab58b65aab261b9eaa6ecab7aa42734aaa26d7a4a9f8a789a9f29b7ca976a667a94ed03aa92e4470a92b7524a86ed877a847ecaea80334eaa7bb41d7a7ba7c0da7aaaf16a760bbe8a750ca0fa69a200ba687ec6da602634ea5cbf150a5b4fb21a59251bda52bcd47a5170262a4e5cfaca4e4ffcea4de4eb0a4d98933a4cb1d88a4c3d815a483a891a459e054a3a24136a39960d9a3925165a358806ea3583023a3469179a306559ca2f27165a2e32719a2b6cfaca240d1b5a217b91da1ae3550a180fa22a16919dca164d500a154afd2a12126c9
  | 6, 10 => 0xc08f2109c0854965c059a091bfa55631bf6d94c8bf317ddfbf21d3b6bf08c46bbecc9a02be96ad05be6ce4c8be3b8545be17574ebdaee5b1bda1557cbd934d47bccdd0aebc7c23c6bc0e6d45bbcf9721bbc468fdbbc139c4bba8e237bb94e257bafad075baf4a094bab30a89ba67209fba2f32a0b9f5ec8eb9d7929eb90c4ba3b8b1d8b5b8a97b08b88e7d9fb8817721b7eddfe4b7e8663eb7540012b70b81f1b5ef70cab5d61797b58fe44ab58e4f7fb56cf383b448b408b427bc99b426e090b3f8a8e6b3b32d8cb378e888b366c638b2bb88e9b2260a6bb1a3da30b12c188eb0588846b0424db6b0030e90afce7564af5fa20aaf583767af33a48aaf01c98d
  | 6, 11 => 0xd327a0b7d2c84910d2be3c1ed26519f1d2170171d19f75d6d1939e94d0e3555ed0aac6a6d0aa4ca2d087c082d01753ddd00d3792d00b47e1cfe851e0cf8ba40acf73ce95cf38541cce91349ece8e207fce5bb87cce2a0096ce1aec2ace118e6fcdaf9bd9cc5f1ea4cb7175c0cb100c80cafc71dccad8b364ca96f26dca7d597bca0de3f7c9e179d8c980c2afc97ed976c8ff834ac85ee1aac7e29e07c7bb4755c7b364b2c7a49bc7c78eca92c77c1925c74b6eb9c748e112c6cf3312c68a796ac67464f6c64e3609c61f20cdc612a84dc5aacc6ec51ea9b9c5132b72c4dea446c45e4bbac40084bfc3abbc83c3950681c3654095c2805623c26b024bc1c95f9d
  | 6, 12 => 0xe60b9b44e5c6f9b7e56670ace4e0943de4b543a1e4a84713e4a3214be4905defe46fda14e3fd5f5de3858f93e36c5f3de2f1e4e3e19b9b5ae130227fe05d5bc7e02c2911e023a8d5dfeac8fddfdb1ed4df3735cadf262fe6dec91222deb65f5bddc13771ddbe502eddb2d33edd996b19dd7df4a5dd3c44cadd2e4048dd1515eadd0a31ecdcc9f60fdc17da39dbc130ccdb449a95db1c1704dad55d7bda458df9da3f6721da0547a8d9e061f6d9d1d6f1d980993cd95c0e29d940ae91d8c18a68d8b49307d8597d25d8377f3bd835c9bed830f2e6d7fd335cd7faf296d7cbdbaed7c1ea25d7b26a7ed71e4fd0d5273227d446f011d42a0383d38edc68d344c788
  | 6, 13 => 0xf879feacf7daf7c1f7ac6f8df7943e38f74144bcf70ee4faf702950ff6e7b623f6e2df4bf6c9e178f6917121f67be79df67abcecf672afa5f62a6d4cf5398726f51dec03f4fe3a72f4bd65a9f4b9febef4184c1cf40b4f8ef3c12341f3a3ec26f324f7ccf2bd1c93f26d1039f2520fd8f22dd52df0fea3d5ef945754ef3b0535ee9a3e45ee358b8cee2c1a9dee25bafaed68b1b5ed3aa52becca297eec8b406eec781e65ec5d2bf0ec0b87eceb89e088eb88da73eb776096eb243947ead69ea0ea9ac4f6ea63d143e9d3687de9a03962e92959b0e8c56a00e8c09d8be8bbd80ee82492e3e7bdb7ebe798d239e7278f9fe718df22e70fa72ae704235de6722318
  | 6, 14 => 0xfffe2373ff975a82ff93d258ff6faa79ff572b2aff30b509fea8ad87fe631606fe3473aafe21ec2dfdf87f50fdbfaf99fd989407fd647821fcda8e4efc7971e2fc7323d6fbe6792afbc1a1d6fb55b40bfaa1968bfa6cd1cbfa60b367fa57949df9d87793f9654372f95d325ff94a3a3ef9219bcdf8d74d7bf8d5b6f3
  | 7, 0 => 0x267fab5423f2eb4b226651e721db51da1f7c0f2b1ee62d651eb9d5f81ea18bd81e20ac6f1dec13431bb1da701b5608241a2c5dcf19b565d919a66dcb1943b97d17b655ee16463ad9163958e91619e36c156fc0611499ba7413afef9c133c174a12a1467012777e3312461eb011abeee711100f4410f7918b0fda308c0fcbd32f0fc70db20f9f7bc20f9ab6450f1004450f0569e00ec7ac510d603d620d4089fe0cbc72200c99170a0c8f8ce20c5338110b5e997d0b281df3083b58230838bf6e083179fb080f00b6080324a107715fa30718dce906c6225406c15cd706605fe60629c0a705ae739b059b0b8a03b34585036994cd02587f5e01ad06c90043396a
  | 7, 1 => 0x47fdffd545093d4044fabd9644f41d0b446617174391c33842a4d7b04236b408422df7a841453e9640d4c2e940c995974082b7d04003d4223fe85f393fd77cb53f2ed2b23ea55e613e55aa113da594033d76e5f83c2f2c4e3ba36ba43b5ae7103a7cbc833a6b1b713a5fb8e9389af75a37f56e2136fe234736fc7e4e36f7b8d134ab6a4a3490b0e3346e472e345551e23441efc133f562683330c95132c4db0d328a33f032261acc31c95a6231888e10306ed0592fb477982f6c03422f04ff6d2eb68aad2deafb612d8b32a72d81c1522d70dece2d4f1bbe2d0b3c932bcc83902b6896532b28e93b2a7fdd4329e206dc29186e5428b7b111275849e826d2e27b
  | 7, 2 => 0x6de239ec6db4f8616d4e52e86c56590c6a90c1b569ab8c82696f52e968cf341767f615726769268a674719b6674561c567347f416505540265007d2a64ec89ae6454f5736304fc6862c4cd1060bfae8a60483034601e48095ea56f395e1f4b135e0f38715dce554d5da4eeb55d844b105cb7dc245c4358d95b9ef24d5aa8de4d5a7c86e05a555809586bdc58582b078f58264212572ec52756f90c6b56ccb4fe54c0ecfc5494958f52feffc151a32d725157cf37509a8c834f6fd5cb4e0866dc4df35b904dc79a8a4d54d3a94ce1e6e64c8498174c7fd29a4bbb3c214bb708f84b4bde274ad47ae34a8681084a7d491049656ec4490f2e314822e5874815e8f9
  | 7, 3 => 0x9761a33596cb22e996c7b56e9659465695ba35b495aa51e39560467f93e87af793dd575c93bdb5d993b1d1539196cede9179b1e4916a777190f8d48d90cb0ee88f4fdf338f166cc68e9b850a8d99ad0a8d6e134d8c8569708b32a04a8973a60388911e038863088287271ee186b9d330861b12ef85fd3e0485dd9841857d8633850e409184dfda7984a4a26481d9896c81b7988c8176b97580241e067f28e16c7f03d98a7e7f6fcb7e29b78a7deca0477d1800dc7ccd7b8e7cbc990a7cb5547f7bf1981b7b62296b7b4d420b7b35d1fe7aa9ae6b78119120776ab97b76e7eac776bb935a75cfcb6c752b6af774685c7d731bbd6f72b13d5d7284e5f0725c7890
  | 7, 4 => 0xb89ae6efb81aee53b76246e4b6e1c6c4b6cffbabb6cb362eb4fb7aabb4ce3527b498a206b41dda91b3f8a8e6b3a0afafb378d4a3b29a675cb28a5633b28590b6b210874caf93ea70af84222caf6a0245af3f809fad39bea2ac1fffb2ac1b3a35ab6e3632aaf9db27aaca5296aa6ecab7a962e3a7a6c29ad1a67e7151a650ab2da62ee4aba62453c0a503cea2a4e5cfaca48f84a6a403bdbda3a24136a30812ada306559ca2c7f440a292d48aa1bc92ada1958652a16944b8a02e17639f7764109f5840cb9eb9aac29e1895e69d4afa529d20215c9c886d839bfd17b49bfca26f9a74054a9a47addd99ffdb2c99e1e87c97a135e597a0fc31979de8129774de78
  | 7, 5 => 0xdf8881bcdf74b22cdef91588deccbe1bdc5800a5dc4a21ccdb726faada3f6721d9f6033ed9d1d6f1d93b0483d733f118d70f1a9dd6b4cd4bd5f364add5e93bbcd49b4c89d459facdd4204ce7d4191629d2f8d1add2632d1ad0c273b1d0aa4ca2d037b560cf600c8fce4f93c6ce14dabfcd81564cccad6bd0cc662034cbf33e0ecb871708c79a7315c795ad98c7611001c6b0cfe5c6847878c6330426c62e3ea9c4193c32c401fdd4c3c15dcbc283c206c1c2af5fc17fe893c0125ca2c009f809bf471f27bf456216bed1e104bea2891abe012b86bdd4d419bdb6f6c4bdab1f0abd4a6355bc7c23c6bb3a59e8bb1071bdb9f5ec8eb90b1695b904bdddb8c779fd
  | 7, 6 => 0xff35a748fdfd34e7fd676151fd38dddbfd34185efc7971e2fc0dce55fbc5db42fbc51578fb3ca939fb1051ccfab9f06ef9b78f6ff8a8b3abf89ee378f7d27408f7892ad9f77f7000f6fd0ad0f68850edf66b0519f5a862cff55f493df501f312f4d7710ff490117bf39b2412f34d38eef2fbb2b0f2cf5b43f19c03f3f115197feff19a92eeafdf8deeafd16beea04230ee6b2fdeede17b04ec3ce714ea4e3e79e9f601d5e9c6e66ce99a8effe84d7c5fe7de3c41e7d99207e797c824e707fc9ee531d6a5e4f63585e3097015e2c25726e18a77d5e106bd8ae0c13591e068bd5ce02c2911e0006a45
  | 8, 0 => 0xfd6d7d12f438b0cee96adfead1229a47c872f5e8b0c2758fa21300479c08994085d3f3cd8159b5297d2307bf651aa8af616ad6cd5f32b75e4a759e8420b8053b1a3d9d911a38d81412ad22850c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x97d6df8f2ab68f5db932617291c6d56172533f613dc78f01ba75bc90ad5ed78f5a5ec5538fbb91493f47613d668f17bde0e0496167d92a20ad8f3dc675c43d46
  | 4, 1 => 0x531dbb1709755a66056175d801c53d
  | 5, 0 => 0x5c4109deda8d5424492975c947d4b0739e46573201a22a2e322b2b401d170801014d8fdf2ea11d091c5e46ca05537191611f0405322acb1cc817322047012ab8
  | 5, 1 => 0x329f8f0f725c1f2e0129cfc0081ccd1d0ed98fd00808ce09cc2a20c8534970092acd5375e42a20c23309328f6f2a8f21ad018f32173291e38fcbcc095b5e0729
  | 5, 2 => 0x8f0952a3610113010920d291010225968f8f47a01f2e53d13d173d2120c209be32493b2a25322e099e46ac1f1c292aae08b78f00c4378f5509292e8f57e1012a
  | 5, 3 => 0xd28f2a538f8f32d32a0ad1362d0929b72a3d082996097aca6946be01d209012932d62a1bdd53ac0807d132cf2a0d08121f2318bf09d3afc9c3d88fce911e5ed0
  | 5, 4 => 0x3de2db292b53d3dcdfc1c80029724929668fc975a409327225012a8f4b612a08296129
  | 6, 0 => 0x1f10099a5b56a89f190d01544529299b00a18a29290120040029099e4901022aa65c2d49470132250992018c515444995e4629851f54475e203a305b3e1fa105
  | 6, 1 => 0x40aa472b423c3c2a0b3592003e620855a01f088e359401011b475b006929b05e2a7393424e956b0108472b422a8606a05f09a12da97e06a15e2aa709a0819406
  | 6, 2 => 0x129950b42495454a15c5e555c01000a2347096468210023649e0a560268294d002042790119470111002b7612635560122d292da1425e9e0168002a76400a
  | 6, 3 => 0x771f2a2a580901ab460008326a0019704009a15e2a400843018a156c424e0302a12b015b060a9f552c47a92a2ca1355e2d0801992b6f8d0240015500097b0568
  | 6, 4 => 0x216d1f9f6e2a2c000209a1652c08542a05435b682a23405b54290905570000550107602a071f002a41690101290b2b0c9e470140422906074f3e2d5c461f549e
  | 6, 5 => 0x949e6b94700929a059002b325b5c000200098b008700022a420729a157010169543c1b2a25092ba1195b490803406308872a54550801128eab2baa19088769
  | 6, 6 => 0x5802000428742060d42010144060209020109071f3721aa5b84070a85472b2a09696a55448b479f012d09050646012a0a7d92022992296d5b004008292029b5
  | 6, 7 => 0x882c4a1f6a00a1099d2d2c499307490d4602555f372b7a950b086a7c022b01011b005b8b9e1b98a15e00842a27685f9f061200a15e8648022a072b194fa05e8a
  | 6, 8 => 0x1b2c541f2a00682d54000c011f9f1b54352a742503b42988545b489868b20b0284477b01290708465c0a6c5c402d5c9e194f40000220b3081b40125498498940
  | 6, 9 => 0x3e09475b6b1b0201584c429f55a307252a5b35434a1a2ba88c5e5ba009a6002b03079e00a07831a59f125b0901407f0108860949af540201092c890102015721
  | 6, 10 => 0x2a4776290a54aa09032a5b5600002a2c49b1402d558c2a5155375cab941a9baa5707312969422c01015c02090042072aae87762c88502a090008554020050901
  | 6, 11 => 0x8a2d018409020029077a4200a1085e2a5e0601015c00420ba040548200495642b55b00293708464803020094559f2a655c8da0095c06422a490055951b9ea86c
  | 6, 12 => 0x1f4664074548985c01068434564c68029d3555ab405c096c0193230d55770d8646000119017a00067c8555832b093c19765002475e22128d79aa4a002ba03e02
  | 6, 13 => 0x58002d002d4c01405429466f072946232b084021624a4700a89e7700a6512f6854862a54a0632d8988009f8d01a72c2c5c269f07381268692ca15e024108235b
  | 6, 14 => 0xa1402a6d08550208214600258802089c0108060909691b000d2a075b39595b
  | 7, 0 => 0x14201b000b0200102d19160d121b2c2d0d372d262d01000b011910012c1005373826280b0d192c3412041900032c372c012601030134350b12012d2214021914
  | 7, 1 => 0x2d26021422120b012238052334380028031b02141003200d19262d1b013510123526022d010d1b0b140b2d0d00161010190d0200232c340002221b2d2d340d05
  | 7, 2 => 0x34192d2001352c230520010012192c10220b002c00230b19010500382c2c0037260b000b0d203726372614342c0b1b2d340d19161416340505000c001b2c3522
  | 7, 3 => 0x14281b002d1b2d2001221438142802190d033503202c020d350d000b0b1b200d231b37102d000016231910052c00160210380d28000102372619012c16382835
  | 7, 4 => 0x160028191b341901220014120b2c2d0102021619380b0d222c1b022d010237072603310b19010b0038120d19282c000b0210340b00020007071b1238010128
  | 7, 5 => 0x30038280d2302010d02002219023501201635012320010212021619102c23010b191b0d37262c2d07220d22100501190b23122c372600341900000d1a032c12
  | 7, 6 => 0x34192c2223023720190201142c1b001b072c0b002d2212030b2c050b3828370b010b0200341002003537261b1b19051b1000142d34223423020d
  | 8, 0 => 0x503050303030505050305030303050303050304
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 6 s ws hint
  | 2 => checkCutEntry dom_148 roots_148 6 s ws hint
  | 3 => checkCutEntry dom_191 roots_191 8 s ws hint
  | 4 => checkCutEntry dom_192 roots_192 9 s ws hint
  | 5 => checkCutEntry dom_200 roots_200 8 s ws hint
  | 6 => checkCutEntry dom_202 roots_202 6 s ws hint
  | 7 => checkCutEntry dom_212 roots_212 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_213 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_148 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_191 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_192 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_200 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_202 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_213 goalM u ys) : RunD dom_213 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_213 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 49 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 49 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 147 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 147 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144)))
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
private theorem z6_120 : ∀ i, 120 ≤ i → i < 130 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 120 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 130 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 70 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 22 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 70 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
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
def RootG (s : Nat) := ((roots_213.map (· &&& dom_213)).sublists.all
  (rootCheck dom_213 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_213 roots_213 goal_213 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_213

theorem low_213 : Lower dom_213 roots_213 goal_213 10 := S_213.noCircuit

def dom_214 : Nat := 0xffffffffffffffff
def goal_214 : Nat := 0xcfc0ccc00f551d55
def roots_214 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_214 : Lower dom_214 roots_214 goal_214 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_213

def target (x : Fin 6 → Bool) : Bool := (14970190286642552149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [13]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_214.testBit r.val = true →
    roots_214.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_214.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_214, Avail mask256 roots_214 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_214 hfan 0 roots_214 roots_214 rfl hsup0
  set out := (execN C.gates roots_214).getD C.output 0
  have hout : out &&& dom_214 = goal_214 &&& dom_214 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_214.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_214 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_214 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_214).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_214)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_214).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_214 &&& mask256 = dom_214 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_214 = goal_214 &&& dom_214 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_214, hd63, hout]
  have hncT : ¬ IsConst dom_214 goal_214 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_214 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_214 roots_214 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_214, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_214 roots_214 0 roots_214 from rfl) hwsD
  have hL := low_214 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126759__k11_aux

theorem PEqualNP.Outside.V_meta_126759__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14970190286642552149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14970190286642552149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126759__k11_aux.upper, PEqualNP.Outside.V_meta_126759__k11_aux.lower⟩
