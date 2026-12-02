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
namespace PEqualNP.Outside.V_meta_126737__k11_aux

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

def dom_151 : Nat := 0x8888
def goal_151 : Nat := 0x880
def roots_151 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_151
def pairsG : List (Nat × Nat) := [(3, 11), (3, 7), (15, 7), (15, 11)]
def r1sG : List Nat := [0x3, 0x3, 0xf, 0xf]
def r2sG : List Nat := [0xb, 0x7, 0x7, 0xb]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xf0f0f070707, 0xf0f0f0b0b0b]
def goalM : Nat := goal_151 &&& dom_151
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x795045d73ff9440b08c2c547
  | 3, 0 => 0x795045d759c2f30208c2c547
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe2e4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800808008080088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_151 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_151 == dom_151) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_151 goalM u ys) : RunD dom_151 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_151 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_151.map (· &&& dom_151)).sublists.all
  (rootCheck dom_151 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_151 roots_151 goal_151 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_151

theorem low_151 : Lower dom_151 roots_151 goal_151 4 := S_151.noCircuit

def dom_152 : Nat := 0x888800008888
def goal_152 : Nat := 0x8000000880
def roots_152 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_152 : Lower dom_152 roots_152 goal_152 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800000000, 11, 43)] (by decide +kernel) (by decide +kernel) low_151

def dom_203 : Nat := 0xa0a0
def goal_203 : Nat := 0x2080
def roots_203 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_203
def pairsG : List (Nat × Nat) := [(5, 7), (5, 13), (15, 13), (15, 7)]
def r1sG : List Nat := [0x5, 0x5, 0xf, 0xf]
def r2sG : List Nat := [0x7, 0xd, 0xd, 0x7]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xf0f0f070707, 0xf0f0f0d0d0d]
def goalM : Nat := goal_203 &&& dom_203
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd2a65a5073f795e267876532
  | 3, 0 => 0x73f795e2678765321d33c449
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0xd238b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0008080202000a0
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_203 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_203 == dom_203) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_203 goalM u ys) : RunD dom_203 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_203 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_203.map (· &&& dom_203)).sublists.all
  (rootCheck dom_203 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_203 roots_203 goal_203 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_203

theorem low_203 : Lower dom_203 roots_203 goal_203 4 := S_203.noCircuit

def dom_204 : Nat := 0xa0a00000a0a0
def goal_204 : Nat := 0x8000002080
def roots_204 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_204 : Lower dom_204 roots_204 goal_204 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a000000000, 13, 45)] (by decide +kernel) (by decide +kernel) low_203

def dom_250 : Nat := 0xaaaa0000aaaa
def goal_250 : Nat := 0x8000002a80
def roots_250 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_250 : Lower dom_250 roots_250 goal_250 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800008888, 5, 7)] (by decide +kernel) (by decide +kernel) low_152

def dom_252 : Nat := 0xaaaa
def goal_252 : Nat := 0x2a80
def roots_252 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_252 : Lower dom_252 roots_252 goal_252 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888, 5, 7)] (by decide +kernel) (by decide +kernel) low_151

def dom_329 : Nat := 0x303000003030
def goal_329 : Nat := 0x101000003000
def roots_329 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_329
def pairsG : List (Nat × Nat) := [(4, 36), (5, 13), (4, 12), (37, 36), (45, 13), (45, 44), (4, 13), (4, 44), (5, 12), (37, 13), (5, 36), (37, 44), (45, 36), (45, 12), (5, 44), (37, 12)]
def r1sG : List Nat := [0x4, 0x5, 0x4, 0x25, 0x2d, 0x2d, 0x4, 0x4, 0x5, 0x25, 0x5, 0x25, 0x2d, 0x2d, 0x5, 0x25]
def r2sG : List Nat := [0x24, 0xd, 0xc, 0x24, 0xd, 0x2c, 0xd, 0x2c, 0xc, 0xd, 0x24, 0x2c, 0x24, 0xc, 0x2c, 0xc]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2d2d2d0c0c0c, 0x2d2d2d0d0d0d, 0x252525242424]
def goalM : Nat := goal_329 &&& dom_329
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
  | 0 => 0xba383030ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5ca9ebf60252fdad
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_329 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_329 goalM u ys) : RunD dom_329 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_329 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_329.map (· &&& dom_329)).sublists.all
  (rootCheck dom_329 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_329 roots_329 goal_329 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_329

theorem low_329 : Lower dom_329 roots_329 goal_329 4 := S_329.noCircuit

def dom_363 : Nat := 0x333300003333
def goal_363 : Nat := 0x111000003300
def roots_363 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_363 : Lower dom_363 roots_363 goal_363 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030, 32, 36)] (by decide +kernel) (by decide +kernel) low_329

def dom_462 : Nat := 0xcccc0000cccc
def goal_462 : Nat := 0x44c000004cc0
def roots_462 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_462 : Lower dom_462 roots_462 goal_462 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800008888, 14, 15)] (by decide +kernel) (by decide +kernel) low_152

def dom_469 : Nat := 0xcccc00000000
def goal_469 : Nat := 0x44c000000000
def roots_469 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_469
def pairsG : List (Nat × Nat) := [(34, 42), (34, 38), (35, 39), (47, 39), (43, 42), (47, 46), (34, 46), (34, 39), (43, 46), (35, 38), (35, 42), (43, 39), (47, 38), (47, 42), (35, 46), (43, 38)]
def r1sG : List Nat := [0x22, 0x22, 0x23, 0x2f, 0x2b, 0x2f, 0x22, 0x22, 0x2b, 0x23, 0x23, 0x2b, 0x2f, 0x2f, 0x23, 0x2b]
def r2sG : List Nat := [0x2a, 0x26, 0x27, 0x27, 0x2a, 0x2e, 0x2e, 0x27, 0x2e, 0x26, 0x2a, 0x27, 0x26, 0x2a, 0x2e, 0x26]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2f2f2f262626, 0x2f2f2f272727, 0x2b2b2b2a2a2a]
def goalM : Nat := goal_469 &&& dom_469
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
  | 0 => 0xb9383028ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6571dbee088cf773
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_469 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_469 goalM u ys) : RunD dom_469 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_469 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_469.map (· &&& dom_469)).sublists.all
  (rootCheck dom_469 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_469 roots_469 goal_469 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_469

theorem low_469 : Lower dom_469 roots_469 goal_469 4 := S_469.noCircuit

def dom_551 : Nat := 0xf0f00000f0f0
def goal_551 : Nat := 0x50d0000070c0
def roots_551 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_551 : Lower dom_551 roots_551 goal_551 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0, 14, 15)] (by decide +kernel) (by decide +kernel) low_204

def dom_554 : Nat := 0xf0f0
def goal_554 : Nat := 0x70c0
def roots_554 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_554 : Lower dom_554 roots_554 goal_554 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0, 14, 15)] (by decide +kernel) (by decide +kernel) low_203

def dom_557 : Nat := 0xf0f000000000
def goal_557 : Nat := 0x50d000000000
def roots_557 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_557
def pairsG : List (Nat × Nat) := [(37, 39), (47, 39), (37, 36), (47, 46), (45, 44), (37, 38), (45, 46), (37, 44), (45, 39), (45, 36), (47, 44), (47, 38), (37, 46), (45, 38), (47, 36)]
def r1sG : List Nat := [0x25, 0x2f, 0x25, 0x2f, 0x2d, 0x25, 0x2d, 0x25, 0x2d, 0x2d, 0x2f, 0x2f, 0x25, 0x2d, 0x2f]
def r2sG : List Nat := [0x27, 0x27, 0x24, 0x2e, 0x2c, 0x26, 0x2e, 0x2c, 0x27, 0x24, 0x2c, 0x26, 0x2e, 0x26, 0x24]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x252525242424, 0x2d2d2d242424, 0x2f2f2f242424]
def goalM : Nat := goal_557 &&& dom_557
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x501ff582
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000c0c000000000a0a000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1bd6a6057fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5361cb58103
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_557 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_557 goalM u ys) : RunD dom_557 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_557 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_557.map (· &&& dom_557)).sublists.all
  (rootCheck dom_557 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_557 roots_557 goal_557 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_557

theorem low_557 : Lower dom_557 roots_557 goal_557 4 := S_557.noCircuit

def dom_558 : Nat := 0xf0f00000f0f0
def goal_558 : Nat := 0x50d0000070c0
def roots_558 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_558
def pairsG : List (Nat × Nat) := [(5, 7), (4, 6), (4, 36), (5, 13), (4, 12), (37, 39), (47, 39), (15, 13), (15, 7), (37, 36), (47, 46), (45, 13), (45, 44), (15, 14), (4, 38), (5, 39), (4, 14), (4, 13), (4, 44), (4, 7), (37, 38), (5, 12), (45, 46), (15, 39), (37, 13), (5, 36), (37, 44), (5, 6), (45, 39), (15, 46), (37, 7), (47, 7), (47, 13), (45, 36), (15, 12), (47, 44), (15, 6), (47, 14), (47, 38), (45, 12), (4, 46), (4, 39), (37, 46), (5, 44), (5, 14), (5, 38), (45, 38), (15, 44), (37, 6), (45, 14), (15, 38), (37, 12), (45, 7), (47, 12), (47, 36), (47, 6), (5, 46), (37, 14), (45, 6), (15, 36)]
def r1sG : List Nat := [0x5, 0x4, 0x4, 0x5, 0x4, 0x25, 0x2f, 0xf, 0xf, 0x25, 0x2f, 0x2d, 0x2d, 0xf, 0x4, 0x5, 0x4, 0x4, 0x4, 0x4, 0x25, 0x5, 0x2d, 0xf, 0x25, 0x5, 0x25, 0x5, 0x2d, 0xf, 0x25, 0x2f, 0x2f, 0x2d, 0xf, 0x2f, 0xf, 0x2f, 0x2f, 0x2d, 0x4, 0x4, 0x25, 0x5, 0x5, 0x5, 0x2d, 0xf, 0x25, 0x2d, 0xf, 0x25, 0x2d, 0x2f, 0x2f, 0x2f, 0x5, 0x25, 0x2d, 0xf]
def r2sG : List Nat := [0x7, 0x6, 0x24, 0xd, 0xc, 0x27, 0x27, 0xd, 0x7, 0x24, 0x2e, 0xd, 0x2c, 0xe, 0x26, 0x27, 0xe, 0xd, 0x2c, 0x7, 0x26, 0xc, 0x2e, 0x27, 0xd, 0x24, 0x2c, 0x6, 0x27, 0x2e, 0x7, 0x7, 0xd, 0x24, 0xc, 0x2c, 0x6, 0xe, 0x26, 0xc, 0x2e, 0x27, 0x2e, 0x2c, 0xe, 0x26, 0x26, 0x2c, 0x6, 0xe, 0x26, 0xc, 0x7, 0xc, 0x24, 0x6, 0x2e, 0xe, 0x6, 0x24]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xf0f0f060606, 0x2f2f2f060606, 0xf0f0f070707]
def goalM : Nat := goal_558 &&& dom_558
def NN : Nat → Nat
  | 3 => 3
  | 4 => 80
  | 5 => 135
  | 6 => 19
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee54214c1e0ae9e50aaa2b00
  | 4, 0 => 0xe1ad425ddaec43c8d985ec64d73e1e5dd0f46663c8bd9445c5438698c4c40069b7250a52b3fba84ab31f558db301cbb5b003aa2caf955a75a9d3df30a5805f76a1b49977a132916c9206af0f90be737b900fee9b8d23efd58c6827fb8a2c96f282d7d5ef7e7764a87b9fcfdc7ac37d1f6aecb51868f5f4a461b3f8696076f3dd5e6193415e2358975cba9b7450bb87684d6136ce4b83b03348b33fc43abb5814384cce332fe8bc072922ce21291bab7928544eda28467b642817071d25f8c813223873351db6ed0e199158a6177e23451777009d1765d72812c50b600ef1d0b60ebebc990d8544350cab87380b46ff450974851f09503ed108eb6a6f07f26f53
  | 4, 1 => 0xfe297897fbf36550f99f006ff9579c44f911a10df7a8e5c4f529564ff4319b32f064294eec90eea4e8245dc9e75d8986e6375050e5918d41e521430be21be4ef
  | 5, 0 => 0x717d94e4713f4bfc6f86d4706eef7ec56d1df4226c41a1656b3328ae692af32c68b0030f67e7487567ad3b8e5fd5145e5e56aa515e27e2f45a90d3505790bc6b55f34c4255385ede508add884e3c8a6b4ce6de5349e0bf5349c4efa248ec287447b917be47a43b8d447006bf40b114263bf5c83f3a25b86339eb264038a9413937f6512537539e8136dbe36e367f265b35ff90b1335fca7d301c39082fe8bc072f39a2cb2e29fb762afa96082922ce212891e89828467b64246706be1f53e0e91e5032141d73df571afedcee1a323de91955eb2c17c9907917c4d65116adf171139eae9f0d3310250cab87380ae1ed7909acc9c905e5995203430a7e012c816d
  | 5, 1 => 0xf2a7c34ef27754b7f03e2e99ec90eea4ebb49be7e806767ce7a4b8aae70f626ce66f94fae141ce65e0e86ae7e0aafa2adda05e6cd9e50c44d6dc608bd671776ad388b918d15b0919d0835afccf127037ce788d00c953b9d5c7ed6271c49828e0c3a68f24c38f3c50bd6dc55bb7250a52b6c0b3d2b6933102b5e5753ab374e64baf642735a8347a1aa1e35692a186cb9aa1054f939f473e5a9d9887da9d532cc79b18f8659632b3869587a2b393e7d583911afe73903eabb68e7ee63b8e273a698d4d2b9c8c26f2668b10e52187df44a2879ce473864b80b6849fd951844af73b8119155e806e251c7e7764a87de64c417b5e9a477a15f7f879cd3d44787593ad
  | 5, 2 => 0xfd5946c3fb12fd45fa19955af6f5091af6cdeb00f659e560f49e83c2
  | 6, 0 => 0xfb12fd45e7a4b8aada1c11f4cf127037abd53b687ea621c379785b2e5aa917724cbe205e3ef253952f188a33288d2e70265dc732246706be1e5032141d73df5716adf1710bdb556407bd6139
  | 7, 0 => 0xbdb5564
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 39
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x315a38d38e086c87083
  | 4, 0 => 0x7ac531947a9cc8547a9cf1047a6460846a78c88468c531947a78b8843c384034689cf1047a9d1994686460844e64a0047a9c7094629cc80464b938e46878b884
  | 4, 1 => 0x4e88700468c539744e7870245a9cf0e4509c70c47a7870844e7c70c47a38608474c53994683860847a9c70c46a9cf0e47c9cf0e47a78c8846c78c884543860b4
  | 4, 2 => 0x7ac538e44e4870c47a64a0844e6460047ac4c88468a870c4769cf0e47aad38e4587870847ac53994769c70c47678c8847a9cb9447ac539747a9c68c4589c70c4
  | 4, 3 => 0x7acd38e4323040343c385884689cc0c476c539941c3058847a6440744e7870044e3860b44e3860043c644004689cf0f47abd399468c138e4649cf0e432305884
  | 4, 4 => 0x1c304034789cf0e46878c0847a9c98e400c938e37a9cc9647ac4c95476c538e47a9cb8c44e38603468a538e47ac570e47a9cc894689cb8c47a8870847478c884
  | 5, 0 => 0xd138e18801a1e3221139e32541abd689c70c57ad0f1910ae1a271c315cb44e3862807a9cf19468c539918ab939e1c0d4034323042344e78708568c539a1ca01ea7323120343c68ca807a9cf174
  | 5, 1 => 0x6878c9410ad139e32195a314e3862b44e78c91568c4f1910af5ca73c395a2b4e787280683860847ac539e32ad17271c315eb44e7872807a9c70c470d139e1ca01e9e32211a314e78cab4569c70c5
  | 5, 2 => 0x68bd39e32ad139e32295a2e3c3842b44e80f1954e78d1906b01a2732315eae4e7872b43c6440654e88f0e06ad18a73c395a273230528068787084689cc9518ae5a1e1c21403d4e78723f689cf0e5
  | 5, 3 => 0x7ad139928a016273c391eb4629ccab44e7070c580d138e18b01a1e32215a1e32203a80769cf194689d10e18a9cf0e182d5a271c3052b44078c8856878c9510ad139e36395a273c3832bd4e78c955
  | 5, 4 => 0x68c571e1cad139e32255a223c3842b44e78c98568cd39e1cb01ca73c395ea74c78cabd4e88f0e55cb139e1ca01ea73251003d629cca40689cf0e5689cc8c12a9cf19180d5a274c78cab44e7870a5
  | 5, 5 => 0x689cf0e12ad138e182d5a273c6872804e78c8047a9cf192ead139e26395a273c64b2a73c38603568c4f192aad139e325d5a27427872804e6460b4689cd0e18ad0f1a32215a27263862b4629cc945
  | 5, 6 => 0xf53a21c901a1e3255403a4e78ca344e7870c5689d20e18a01399180d00273c385a3d689d10e5689cf190ab01a2e3c395a1e323042804e3860b482d139e1cad13a53c39539e32201ab44e8cf195
  | 5, 7 => 0x629cf1906af539e32215a313c6872804e3860340078c8806801a273c611a273c6442b44e78701568c539a32ad18a744395bb43c6442b43c386085689c70c06af539e1c315a27323042b44e78e8e5
  | 5, 8 => 0x139e1c0d00344e6462344e3860857ad139918ae539e1c0d40344e78ba273c64a035
  | 6, 0 => 0x689cf0e18ad139e32315a273c68cab44e88f0e580d139e32ad139e32555a2e4e787280689cf0e472d139e1cad139e32515a314e78ca80689c70c400d0f1910801ea73c6500344e78ca3d689cf195
  | 6, 1 => 0x1a2732311a273c6442804e78c834
  | 7, 0 => 0x689cf194
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5050000050f050500000505050500000404030300000303030300000000030000000300020200000202000f0000000f000c0000000c000a0000000a000300000003000200000303000000000f0f000000000f05000000000a0a0000000003030
  | 1 => 0xc0c00000f0f0c0c00000c0c0c0c000004040c0c000000000c0400000c040c0000000c000a0a00000a0a0a0a00000a000a0a000008080a0800000a080a0000000a00080800000808070700000707070700000000050f0000050f0505000007070
  | 2 => 0xf0800000f080f0500000f050f0500000c040f05000000000f0300000f030f0300000f000f03000003030f03000000000f0000000f000f0000000c000f00000005000f00000000000e0c00000e0c0d0d00000d0d0d0000000d000c0f00000c0f0
  | 3 => 0xf0f00000d0d0f0f00000d000f0f00000c0c0f0f00000c040f0f00000c000f0f000008080f0f000005050f0f000003030f0f0000000f0f0f0000000c0f0f0000000a0f0f000000000f0d00000f0d0f0d00000c0c0f0c00000f0c0f0c00000d0c0
  | 4 => 0xf0f00000f050f0f00000f000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1003b000a2fc01f0000300000f401600000000000000071b7f825f7fda3f61b448255501a2041240821040180071b7c825f709a293093f004f3fc23f0000000000000003093c004f3082293093f004f3fc23f3093f004f3fc23f904bb142aafe19f8048314208f6196904b8142aa0a1891003b000a2fc01f
  | 1 => 0x9e4bb7daaafe5df8e4807da08025c00e00069800004400e00069800004408e4807da08025c08e4807da08025c0ffffcfffff0bfe9effc4fff5d03fe0effc4fff5d03fe0cf6c0ffb0c03dc0cf6c0ffb0c03dc08e4807da08025c071b7f825f7fda3f61b448255501a203093f004f3fc23f1003b000a2fc01f
  | 2 => 0xcf6c0ffb0c03dc0cf6c3ffb0cf7dd6cf6c0ffb0c03dc04f240eb90401c40fffffffffffffffeffc4fff5d03fe07fb7febdf7fde7f6fb44ebd5501e60cf6c0ffb0c03dc0cf6c0ffb0c03dc04f240eb90401c404f240eb90401c40cf6c0ffb0c03dc08e4837da08f65d68e4807da08025c0bedbf7defbfe7ff
  | 3 => 0xeffc7fff5df7ff6effc4fff5d03fe0effc4fff5d03fe0effc4fff5d03fe0effc4fff5d03fe0effc4fff5d03fe06fb47ebd55f5e767fb7febdf7fde7f7fb7febdf7fde7f6fb44ebd5501e607fb7cebdf709e696fb44ebd5501e60cf6c3ffb0cf7dd6cf6c0ffb0c03dc0cf6c0ffb0c03dc0cf6c0ffb0c03dc0
  | 4 => 0xeffc7fff5df7ff6effc4fff5d03fe0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffffdfeee7d7717feffdfe2e757616fc7fd7a2e557606868888f07261a9c840880a06041204028888d05261898000000101020888cd56252da98c3674956250d898c1630100200d08881618400002020002040280085012208986bb10b5c92b299b6ab10b50923289a0100001c10a0989028008501220898
  | 1 => 0x7bf77f5f9fbedfb7977770f8d9e563787777038d1e462104674030d0c4607877570285164023021520204124000100201d18a89e90000201118288e80100200d08881610100201d18a89e90000001010208880100200d0888161feffdff2f777e9e944ed4a26545604ffffffefefdf777feffdff2f777e9e
  | 2 => 0x33a9fadf5efbdf9feffdff2f777e9efc7fd7a2e557606944ed4a26545604b6a9daf27673e9cb6a9daf27673e9c9688d8f27661e9c9408d0a2644160432a9dad25673c983029d282445340032a9dac246534101008d08244414007977771f9dbedebffffffefefdf77732a9dac24653410fd77772fad9e767
  | 3 => 0xffffffefefdf777b6effee36f5f674fd7ff7afeddf767fc7ff7a3ed5f666b46ff6a36d5f664954ef4af6dcd765feffffe3ef5f67696cefcf37f6defcdd5ef5afedcd767dd5ef5afedcd767954ef4af6dcd765944ef4a36d4d664ffffffffffffffffd7ff7afeddf7677bffffdfdfffdfb7bffffcfcfdf573
  | 4 => 0xfefffff3ff7fefeb6effef37f7fefc
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840800a1000024400008103001840c0061020018400004103000840c0021020008400000004000000c0000020000004000000
  | 1 => 0x34482000134408048100003840800a103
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 66 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 2 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 66 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 66 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 66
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
  | 4 => 84
  | 5 => 141
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf911a10dd5d46c3e6067ebf731a2cb55
  | 4, 0 => 0xbfbb02ddbb01eaf8b7d330b7b648b795b647330cb3aafca5b284af86b1fae98bb04b8449ad0094aaa7b21379a73750d4a7117ce6a4b02da2a3b43fdca3ab59eba186cb9a9afa078a9ac7faf993e7d5838fcb19108c055b9688c263e887310882806e251c7732d162727c508871372744692af32c6800ed2767a9b47b66ef6223606ecf255e298eed5b4d5509597b97e358629b0d56e15c5c541837a64e02172d4a39f08047d6ed0740b114263adf040239eb264036c12032363e63142feda4db2f188a332c47d29e25760af51e5032141d73df571bdc3d5516adf171130d30230c370aef0c19e3600bdb556405e5995205de76aa02bb934401c042f4012c816d
  | 4, 1 => 0xfd5946c3fb12fd45f95b0e7ff5260152f3c08fcbf2d91289efcffb54ebb49be7e892b660dceebcc2da1c11f4d89596e6d61a6775d388b918d0835afccd43d1d2c9a01b44c953b9d5c7ed6271c49aa1f0
  | 5, 0 => 0x6ffb552d6fb947a56e91ccf36e132c086dddc9a46ccc2d3c68f359bf674d3e2266063f5665cfc318657bb37f624ebbc45e20bdb25c7aa2155b33a3495aa917725a3a62f4599a9ebb5984d812563b265f54d4388d4dff59e04d5865934cbe205e4bb249f64a6b4b2a4a27694a499afc0148bc7ff344aa13a643b5d41a40a0990b3ef253953cefe6343c66cfed3afe39fc395f112b36d4388a363e6314347bd87b321d4a273130633f2f188a332c617a422c09e66e2a7c2d602965b00928e9d402288d2e70265dc732257b20692154f2081bb51ec61b418e4f19c2029615956f130cdf04390bdb55640a3c4f1207bd613905d1fad20554b3c9054ff9a101abeaa3
  | 5, 1 => 0xe0cea618e089e24cdf40e51fdcc40bafdbf5bf8bdb3e3f86da1c11f4d9c3f466d8cbf3f1d8ca615ad5fe1dc9d5dd46f1d3b27dd0cf4fe0f4cef15859cd9c3a43cd00f9cacb4d495bcb2b81bcc7e0f15dc6d64c5dc5a77946c574f60ac562c5acc192cac4be9cd7c6be29003abc03b050ba84f13cba63299dba315265b8fcd239b8f1f58fb6a7d775b3ca3bb9b353b474afc68557aec1f403ace96aa5abd53b68ab3b5831a79a6fc7a6489e7fa60a07f9a4b02da2a301e39aa216ce989f2dc8219d68d76f9d3214e99b33e48895bf9d6a92963b629212ea2d8978bdd084f7454b820af8497fb7d6e47ea621c37c0a098b7ab12b5f79785b2e7964690077c412e8
  | 5, 2 => 0xff2aba86fc3da01dfc16ac1af58e8f6cf509a2b3f507a9ecf48c5baaf23e09fef23bf135ef76dc26ee68b68bee67768aeb05ccca
  | 6, 0 => 0xcef15859cb4d495bcb2b81bcbc03b050b3ca3bb95e20bdb25c7aa2155b33a3495984d812321d4a272c09e66e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xa5294
  | 4, 0 => 0x91b0604676806020c0d21c0b61064681a00900129c07094922412d69c6831d65792675b44122c04
  | 4, 1 => 0x72803690702ca320b5a74ace8
  | 5, 0 => 0x24900c1a31808700c0320400040a05ac002852303469290610040e0000300065014610880300400
  | 5, 1 => 0x24f008c6d18068010100806018009234a32ac671840070da158c03194002382320c2b71c2120080
  | 5, 2 => 0x604651848439c21
  | 6, 0 => 0x31800318000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_204 roots_204 5 s ws hint
  | 1 => checkCutEntry dom_329 roots_329 4 s ws hint
  | 2 => checkCutEntry dom_551 roots_551 6 s ws hint
  | 3 => checkCutEntry dom_554 roots_554 5 s ws hint
  | 4 => checkCutEntry dom_557 roots_557 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_558 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_204 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_329 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_551 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_554 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_557 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_558 goalM u ys) : RunD dom_558 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_558 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 135 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 135 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 19 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 0 = true)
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
def RootG (s : Nat) := ((roots_558.map (· &&& dom_558)).sublists.all
  (rootCheck dom_558 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_558 roots_558 goal_558 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_558

theorem low_558 : Lower dom_558 roots_558 goal_558 8 := S_558.noCircuit

def dom_616 : Nat := 0xffff0000ffff
def goal_616 : Nat := 0x55d000007fc0
def roots_616 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_616 : Lower dom_616 roots_616 goal_616 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 2, 6)] (by decide +kernel) (by decide +kernel) low_558

def dom_619 : Nat := 0xffff
def goal_619 : Nat := 0x7fc0
def roots_619 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_619 : Lower dom_619 roots_619 goal_619 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 14, 15)] (by decide +kernel) (by decide +kernel) low_252

def dom_623 : Nat := 0xffff00000000
def goal_623 : Nat := 0x55d000000000
def roots_623 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_623 : Lower dom_623 roots_623 goal_623 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc00000000, 37, 39)] (by decide +kernel) (by decide +kernel) low_469

def dom_624 : Nat := 0xffff00000000
def goal_624 : Nat := 0x55d000000000
def roots_624 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_624
def pairsG : List (Nat × Nat) := [(32, 40), (34, 42), (34, 38), (35, 39), (37, 39), (32, 36), (47, 39), (41, 40), (43, 42), (37, 36), (47, 46), (45, 44), (34, 46), (32, 44), (33, 39), (32, 38), (34, 39), (32, 42), (43, 46), (37, 38), (33, 40), (34, 36), (41, 44), (35, 38), (45, 46), (35, 42), (43, 39), (41, 42), (37, 44), (45, 39), (34, 40), (33, 36), (45, 36), (47, 44), (45, 40), (47, 38), (43, 40), (47, 42), (32, 39), (32, 46), (35, 46), (33, 44), (37, 46), (41, 39), (33, 38), (33, 42), (41, 46), (34, 44), (45, 38), (45, 42), (35, 36), (43, 38), (37, 40), (35, 40), (41, 36), (43, 44), (47, 40), (47, 36), (33, 46), (37, 42), (41, 38), (35, 44), (43, 36)]
def r1sG : List Nat := [0x20, 0x22, 0x22, 0x23, 0x25, 0x20, 0x2f, 0x29, 0x2b, 0x25, 0x2f, 0x2d, 0x22, 0x20, 0x21, 0x20, 0x22, 0x20, 0x2b, 0x25, 0x21, 0x22, 0x29, 0x23, 0x2d, 0x23, 0x2b, 0x29, 0x25, 0x2d, 0x22, 0x21, 0x2d, 0x2f, 0x2d, 0x2f, 0x2b, 0x2f, 0x20, 0x20, 0x23, 0x21, 0x25, 0x29, 0x21, 0x21, 0x29, 0x22, 0x2d, 0x2d, 0x23, 0x2b, 0x25, 0x23, 0x29, 0x2b, 0x2f, 0x2f, 0x21, 0x25, 0x29, 0x23, 0x2b]
def r2sG : List Nat := [0x28, 0x2a, 0x26, 0x27, 0x27, 0x24, 0x27, 0x28, 0x2a, 0x24, 0x2e, 0x2c, 0x2e, 0x2c, 0x27, 0x26, 0x27, 0x2a, 0x2e, 0x26, 0x28, 0x24, 0x2c, 0x26, 0x2e, 0x2a, 0x27, 0x2a, 0x2c, 0x27, 0x28, 0x24, 0x24, 0x2c, 0x28, 0x26, 0x28, 0x2a, 0x27, 0x2e, 0x2e, 0x2c, 0x2e, 0x27, 0x26, 0x2a, 0x2e, 0x2c, 0x26, 0x2a, 0x24, 0x26, 0x28, 0x28, 0x24, 0x2c, 0x28, 0x24, 0x2e, 0x2a, 0x26, 0x2c, 0x24]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x252525242424, 0x2d2d2d242424, 0x2f2f2f242424]
def goalM : Nat := goal_624 &&& dom_624
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x83373c06
  | 4, 0 => 0xa35467ae547df3d65007d8e74f7cd6ef4c0bd0d719f1ec930a6f63f70487a68c
  | 5, 0 => 0xca58d992
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xb833
  | 4, 0 => 0xba324cba34ba544a7504ba734b7314ba934ba634
  | 5, 0 => 0xba754
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xffcc00000000ff0000000000f0f000000000dddd00000000d0d000000000cccc00000000c0c000000000aaaa000000008888000000005555000000003333000000000f0f0000000000ff00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x73efc93f6fe51dcea796907e5a881b802c4c10bcc42039431d640fd2353dab78300002a00000440c75902748d4a2a9c0c0000a800001103fffbf9fdfee27ec63ac013a06840548000101808047604e714dfb16e56baac7a767de8677bf8d7ac34b7c0d2bbf23f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3dbbfffe7fdffddf5b65cf6cb6ac7b07db377f2ed7b7f9f3ffffffffffffffff6cddfcbb5edfe7c3816fbd05f1faabc502577209637517000004201200a02c0000084024014058ffffef7fb7fd7f4f8fd2085f41c0aa84499101a250900c1d24d1849a4a9c27c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd2cafc91ca58d992983ef54e82d4af474e08561721a17069
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x254
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_469 roots_469 4 s ws hint
  | 1 => checkCutEntry dom_557 roots_557 4 s ws hint
  | 2 => checkCutEntry dom_623 roots_623 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_624 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_469 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_557 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_623 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_624 goalM u ys) : RunD dom_624 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_624 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_624.map (· &&& dom_624)).sublists.all
  (rootCheck dom_624 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_624 roots_624 goal_624 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_624

theorem low_624 : Lower dom_624 roots_624 goal_624 6 := S_624.noCircuit

def dom_625 : Nat := 0xffff0000ffff
def goal_625 : Nat := 0x55d000007fc0
def roots_625 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_625
def pairsG : List (Nat × Nat) := [(2, 10), (32, 40), (5, 7), (1, 9), (4, 6), (3, 11), (34, 42), (2, 6), (34, 38), (4, 36), (5, 13), (35, 39), (0, 8), (4, 12), (3, 7), (37, 39), (32, 36), (47, 39), (41, 40), (15, 13), (43, 11), (15, 7), (43, 42), (37, 36), (47, 46), (45, 13), (15, 11), (45, 44), (15, 14), (41, 9), (0, 9), (0, 36), (4, 38), (2, 14), (34, 46), (32, 44), (5, 39), (0, 10), (2, 38), (2, 11), (33, 39), (0, 6), (4, 14), (2, 42), (1, 11), (1, 7), (32, 38), (4, 13), (0, 12), (4, 44), (2, 7), (34, 39), (32, 42), (0, 40), (3, 39), (4, 7), (1, 13), (3, 6), (43, 46), (37, 38), (41, 13), (33, 40), (34, 36), (34, 10), (32, 8), (5, 12), (41, 44), (34, 6), (35, 38), (45, 46), (35, 11), (3, 9), (3, 10), (35, 42), (15, 39), (41, 11), (5, 9), (43, 39), (37, 13), (5, 36), (41, 42), (35, 7), (4, 8), (37, 44), (5, 6), (1, 8), (45, 39), (15, 46), (37, 7), (2, 8), (34, 40), (33, 36), (33, 9), (43, 10), (43, 9), (47, 7), (41, 8), (47, 13), (45, 9), (45, 36), (15, 12), (47, 44), (15, 6), (45, 40), (47, 14), (47, 11), (47, 38), (15, 9), (43, 40), (45, 12), (15, 10), (47, 42), (2, 46), (0, 14), (4, 46), (32, 39), (0, 42), (0, 11), (0, 38), (0, 7), (2, 39), (1, 39), (0, 44), (4, 39), (32, 46), (0, 13), (34, 14), (35, 46)]
def r1sG : List Nat := [0x2, 0x20, 0x5, 0x1, 0x4, 0x3, 0x22, 0x2, 0x22, 0x4, 0x5, 0x23, 0x0, 0x4, 0x3, 0x25, 0x20, 0x2f, 0x29, 0xf, 0x2b, 0xf, 0x2b, 0x25, 0x2f, 0x2d, 0xf, 0x2d, 0xf, 0x29, 0x0, 0x0, 0x4, 0x2, 0x22, 0x20, 0x5, 0x0, 0x2, 0x2, 0x21, 0x0, 0x4, 0x2, 0x1, 0x1, 0x20, 0x4, 0x0, 0x4, 0x2, 0x22, 0x20, 0x0, 0x3, 0x4, 0x1, 0x3, 0x2b, 0x25, 0x29, 0x21, 0x22, 0x22, 0x20, 0x5, 0x29, 0x22, 0x23, 0x2d, 0x23, 0x3, 0x3, 0x23, 0xf, 0x29, 0x5, 0x2b, 0x25, 0x5, 0x29, 0x23, 0x4, 0x25, 0x5, 0x1, 0x2d, 0xf, 0x25, 0x2, 0x22, 0x21, 0x21, 0x2b, 0x2b, 0x2f, 0x29, 0x2f, 0x2d, 0x2d, 0xf, 0x2f, 0xf, 0x2d, 0x2f, 0x2f, 0x2f, 0xf, 0x2b, 0x2d, 0xf, 0x2f, 0x2, 0x0, 0x4, 0x20, 0x0, 0x0, 0x0, 0x0, 0x2, 0x1, 0x0, 0x4, 0x20, 0x0, 0x22, 0x23]
def r2sG : List Nat := [0xa, 0x28, 0x7, 0x9, 0x6, 0xb, 0x2a, 0x6, 0x26, 0x24, 0xd, 0x27, 0x8, 0xc, 0x7, 0x27, 0x24, 0x27, 0x28, 0xd, 0xb, 0x7, 0x2a, 0x24, 0x2e, 0xd, 0xb, 0x2c, 0xe, 0x9, 0x9, 0x24, 0x26, 0xe, 0x2e, 0x2c, 0x27, 0xa, 0x26, 0xb, 0x27, 0x6, 0xe, 0x2a, 0xb, 0x7, 0x26, 0xd, 0xc, 0x2c, 0x7, 0x27, 0x2a, 0x28, 0x27, 0x7, 0xd, 0x6, 0x2e, 0x26, 0xd, 0x28, 0x24, 0xa, 0x8, 0xc, 0x2c, 0x6, 0x26, 0x2e, 0xb, 0x9, 0xa, 0x2a, 0x27, 0xb, 0x9, 0x27, 0xd, 0x24, 0x2a, 0x7, 0x8, 0x2c, 0x6, 0x8, 0x27, 0x2e, 0x7, 0x8, 0x28, 0x24, 0x9, 0xa, 0x9, 0x7, 0x8, 0xd, 0x9, 0x24, 0xc, 0x2c, 0x6, 0x28, 0xe, 0xb, 0x26, 0x9, 0x28, 0xc, 0xa, 0x2a, 0x2e, 0xe, 0x2e, 0x27, 0x2a, 0xb, 0x26, 0x7, 0x27, 0x27, 0x2c, 0x27, 0x2e, 0xd, 0xe, 0x2e]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xf0f0f060606, 0x2f2f2f060606, 0xf0f0f070707]
def goalM : Nat := goal_625 &&& dom_625
def NN : Nat → Nat
  | 4 => 3
  | 5 => 87
  | 6 => 341
  | 7 => 180
  | 8 => 20
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe4d7ce8760e90f131b721600
  | 5, 0 => 0xc1049790bdbeb276bbdcca76b61cb933b5fa7933b567522db2d406ccb0df9cd2ad68b639ad3050e4ad045489ad037579a34b8d01a00048469d440c4b99f65227994b24279858390b952b1c4e8c7ca81986db470f8672819c8604b6ae84cbaff583263494829f35f1814e7f588043fa9a7c39bf537c277b6078cc219a786dc6c0779fc605759589fa74c8e1016eb0357e66e98d07656cc0ad5e7235285dd493ee5c77a4f65ae80b2859be054958b1791457474a98566055cd500d447f4e9912e4440d94eb3c316dd736b59b3c36b4bc2c365bc01733b2471f304f458e27d7edaf1fdd77a31a60dbef183b7e6015d92694122dc39a09870e8108feecfa08bcc408
  | 5, 1 => 0xfee09524fc2a12cbfb6eba1cf9ed3efef84affdff8231b26f5b244a5f368addbed00900bea13b7ebe79e36bcded7623dda745c41da668852d9be8b32d6e7a229d3dc3896d28581d5d222ec9bd1ef3073d09099a0ceb00872ccba1e3d
  | 6, 0 => 0x35f163973400e6f3331e190f32f67c0032731c7c319a6be531568d0c31364430311d329c2f7931982e9663b42deaa53a2cd3ec302cced7b12b87770a2b6c6c0c2b6077f6291d79a627b91a122638925825d550ac24e5917422f97e82224a02d21fb93f411f9e12291d6aac491cc906401c6435c01c1f2c001afb959e19592c14194a20171936d610184a1d8817b9864b173a7eb31673e04315b6647714d49efd1451ae6112f3178e12c15dc7127bf8c711958b271042f0a0102e12661015036d0fb99ff60dee37fb0ca0a5620b5c12cf0b2c56a00b00a9aa0ab8b97109cbf06a088762a507c2428e07baffa2065d7da305353e5e027e0540006e62e8000c61f2
  | 6, 1 => 0x67fd0a9567410995667202b26658f8946616cfa263c6548f62657a41624a8f4a61f8db77608c78265f10b2e15ef73f025dae100b5d83e51d5bf3f2be5be6cb335bc69b995ae23bcb5ab09a95565a86705625c89f55a2a075556ff8b7516c626e5084d2bb4f7eb5964f6a8d274f3abcab4f13b5634ef7528f4e11a79c4dae70c04bf578e04be98c6f4be588764a8c00084a4ec00f489f355b465417d645c70ab44391b9cc437622bc42fe5f4042fc5ada428e172440a1732b40594fc7402fc06d3ec6770e3c19bdd03b26d2b43ab80dc43aad7dcd3a8599143a48ad4d38d3f7d838d108ad3814c293377e315b373c0a20366a0d42363e10e7363d31d736305869
  | 6, 2 => 0x96f435c0962b14479605a4c494dddabc94dd9d5393b5cbb1933bf7c9927d8a18918457a68f850bf28ec841908e083f988dce35cd8b23584a8a8ceb3389f7fbc788ebe56b88e17f9c881a5182876a569f8762c3e286b6598a867012d98663bcba862adb2186085943858735568532173b850246bf84643010846280d783838a13834534f082f0feb881d8046e81bcd7568072afbf8006dffd7f3ff9317e3df12d7e07ade57d37833d7d3521fb7ccd03947a68e2b579b63bd2795943e077bae78976b337ae7617ad4975e12d5a7540f2467513a54f74d18e8573a548486e127c366d9cfc3a6ca921ab6c7d25506c7c46406b8547cd6b48439569fab0fc68e7ef8a
  | 6, 3 => 0xc0dab955c09f887ac02b3da5bfe19f1cbfccd538bf3be04cbea909b0be5965ebbca2d123bc24632fbbd0492fbbcc40c2bb2e9f88b940d6cdb8b4edc8b84216c2b6a80914b65ac316b5a2f408b47c2ccdb3fe7b55b32b835ab2a397e8b27df39bb228b8a4b07e66f1b0306cc9af76c5faaec8e120ae09cb05ad9adac9acf12be4ac2116deaba8b76eaa848fd7a94c0af5a9037209a8e73a75a8cec452a86c0463a7e5cfe1a7996183a5facd3ba5d072b3a4875896a45f851aa314574ea2b25658a0ebc566a0e8ff4da0d4b3169fbbaadf9fa14ee39e7318ba9e112c7e9d0eb9269cf79f539cb1171b9c1938909b199988998977239880de4e984f1d96979f7eae
  | 6, 4 => 0xf02704c5efd795b2ef337c28eea67d0bed421d77ecf4f036ec16c0f4eb8fab93eb438a1aea274c68e926e1aae8bd0804e7f042b8e7ea8010e75f56bee563fa1de51407cce507f589e49d433de4784961e43552a9e330404de0dc44c2dfc71524de3a8a9add8fc2e2dbada215db79ec3edb61b97fdb48d195dabab6f9da548d51d8cdd173d7326a7cd6927b3bd5c7d25ad1577f64d098c201d0314163cea3e91dcdc57779cc7481eccc0a4118cacd4a06ca88d0a5c987905fc97314a4c8df5367c867349cc83a2353c80708a5c7eab09fc733d069c5e519bcc5b271fec5a3ae04c5626eb0c4eb5f49c49b152fc4695477c44398a1c40eaa68c2c6cc47c216282f
  | 6, 5 => 0xff94526bff72f83bfec4ec02fe461d0efe24fcc1fb39a5defb0c9d10fadb820cf8c34a19f826bdbbf80b90a3f7d8e8e5f5d8007bf53684baf4f98a48f4d1b43af4070372f383db48f11a11e5f105962af049fedf
  | 7, 0 => 0x68f4ceb26837ce9a67d2fe1a66c97f405cee5e055ba028a858bf552d55ae3e4a5580c95555659c3d52909054522bbfd44e9c2b0e4d81105f4a9c291149b9123c4970cc8e4617139e45dc8d8145812a0a44ecac6d42be05b73fe1c5723d3837b338551ee1348c761633ec86d5312d15c82f41e4922d8b4cfd2ac1145c29ce8d86287d5e9126e19bf926cd203e2616333a23f7e924233f255622bc7a4a21de4b0821c360111f7033c91f337dd01e8492181db20a241d26e0d219fcdcbd18e4d82f15aafbc615118c4414b23fdf140214ae115886ef0ffda3820f4215a10e7023560d8a786309c790d6097b227806a6168f0641460f0628cfec057ad9f9053fdb7b
  | 7, 1 => 0xbbbc499cbbacd8dab83c4765b79f8e82b784616ab751b9acb51efb52b37fd439b2fcac0fac6dc0fdac515e29aba98c89ab087c5aab028499a8d480a0a86fb020a835d8cba7a8cba9a6c673b7a3ae2370a38c974e9dfb7ec59db35b619d0893a99c2082a89b6bd24e9812195e9727f45997097d9294d83cf5946612fe934b6f31915af28d907824a990253ae58eb098a68bed52b387fdaa9c84db3f778355181c832394b582a57ae6823f9d0e81607a1981454d018112a54380538a1c7fe9b84c7fa40e6c7ec1478a7d912c127c62342f7c1ba1ea7a58c20d7855a1387620d9db73774c1c71f6c462704d23286fb56d036eef96c16d13ab906c7b909a6b0cda83
  | 7, 2 => 0xff45136cfe68c6bdfe2ebeb0fcfb5a7dfb6b3818fa629f43fa30de8bfa0b22b5f5a92930f1ebed43f0960363ee8098a7edb8d4bbed329c60ed04d362ec224d2aeb9f369fe9f8bff7e8d5bbe9e8457dafe772f5bbe645f105e6208924e36264dde34b7d3be3477942e2e6acbbe1e8a0f2df321008df16e2f0df139509deaec489dd60eb97db97fcc7da270f2ed8310eedd7c2ee4fd6b34f7ad61b42b8d4bc95c9d3887c6dd1e789e0d182b960cea5639bcd6708c2caa52767c532dce7c3f1ca22c2ce5cd8bfbf85dbbf0eb150bbd776b4
  | 8, 0 => 0xe9475e4de2354b11ddfd62dfd975ad84d37ae575d0d157b6a7be4e76a2db35a48151f4be7f3856a27bde9db26bca2ef067219c70578aea253f42ac8c3c6da0a33c08d02314f99a1c14de6d04058fe465
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | 9 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x6735280f4675f352245f35280b4
  | 5, 0 => 0x675f3b352857a67443b0657b604d180b57c604d180b57a604d1a0b56043180b0057a674d180f567624d3b0f56b604d180b57a604d310b57a604d1d0b567604d310057a603b210b5675f4d353057a7560180b57a4d3b0f0b5
  | 5, 1 => 0x6718140e0057a67604d1d57a4d3b250b560413b140b57a5f4d180b57a603a140b5625f4d3b0b5846035280b54d3b2d0b0057a6031140b57a676019145603b130b0057a676039065676031140053b140e0b005846735280e5
  | 5, 2 => 0x7a675f473b57a5f3b0b0657a3b2d240b57a603c140b56018140b0057a4d3b1f0b567625f4d1857a6018130b5603b2a0b0057c603b280b54d443b0b005676018130057a673b280f57a18140e0b500675f3528468603b140b5
  | 5, 3 => 0x7a67603b1556b6760181457a604d190b57a67601d14567605f352857a504d180b57a5f3b280b567504d180057a4d44180b5603d3b140b57b603b140b57c603b140b584676035225686760181457a674d18125674d3b350f5
  | 5, 4 => 0x7a60352a0b5675f4d352c5604d3c0b0057a675f4d3457a443b0b0657c604d3c0b57a675f281854d180e0b0057a6f675f3b57a69603b0b57a67604d1c57a674d3b25567625f3b2855f4d3b350b57a4d3b170b57a4d352d0b5
  | 5, 5 => 0x7a3b2d140b5846760352357a6967601857a60390b0657a675f3b225675f4d351857a675f3b065
  | 6, 0 => 0x7a62604d180b67a603b140b0567a604d3b0b0a67a67604d352267a603b140b0867a604d3c0b0667a67604d3a2767a67604d353367a7567603b0b67a67604d453867a676022181467a67604d300567a6760514d1867a67604d393067a67604d3b0767a67604d3e3b6
  | 6, 1 => 0x847a6f67603b6007a67604d1957a6d6760181467a67604d3a1867a67603b1e14667604d3b260067a67604d3c0b67a7167604d186846762603b28684604d3b350b6007a67504d1857a67604d46186604d3b180b0067a604d3b2b0b6007a675f3b28567604d180b006
  | 6, 2 => 0x7a67604d3a1967a67604d3a3067a71604d3b3067a7167604d3067a73675f4d3b6007a604d3a0b5604d3b300b0067f7a604d180b67a676035181467a676028181467a7767604d3b6847a6760281867a786760281867a6f67603b1467a604d3b260b67a604f3b0b066
  | 6, 3 => 0x7a604d4c3b0b67a60423b140b67a604d3b160b6786760453b0067d7a603b140b67a7567603b1867a60554d3b0b6007a6967603b57a676035301466760423b1400667604d3b1600600675f4d3b3557a67604d3b0c66760554d3b0067c604d3b0b0668567604d35286
  | 6, 4 => 0x7a75603b0b567604d473b006604d3b0b060067a60453b140b6847a67603b2268467604d351867a7867603b2267a67604d3f0567d604d3b0b086847a67603b0667a7860453b0b67a7367604d1e667604d3d3b0b67b67604d3b0b67c67604d3b0b66760453b14006
  | 6, 5 => 0x7a604d3c0b58467604d353068167604d3530667604d30180067a73603b140b67a7267604d3b600604d180b0057367603b140067a604d1e180b67a7867604b3b67a7567603b3067a67604d3b3167a67604d261867a604d473b0b67a604d48180b67a6760584d3b6
  | 6, 6 => 0x7a67604d3a2867a60544d180b67a67604d181666760544d18006857a604d180b6604d3b280b006604d3f3b0b0067a67605d4d1e67a6765603b1467a604d3b290b66d6b67604d1867a6c67604d1867a604d30180b6827a603b140b67a6d67603b1468562604d3b0b6
  | 6, 7 => 0x7a675f5e4d3b67a604d180b0667a675f4d3b0b6007a756760185007a674d3b0f57a676035281467a603b140b0067a676045181467a675f4d3b0f67a786760352867a786760451867a67604d3b1a68567603b351467a67604d4c1867a7367604d3367b604d3b0b056
  | 6, 8 => 0x7a67604f3b0667a67604d3b1066d67604d18006856762604d1867a7667603b14667604d3b1e0067a603b16140b6826762603b1467a67604d3b2b600604d3d3b0b5007b604d3b0b5007c604d3b0b5604d3b0b050067a67603b140567a67604d3b0a67a7267604d396
  | 6, 9 => 0x7a736760301467a7867604d3a67a604d35180b67a604d28180b67a604d3b0b046604d3b140b0067a67604d391a67a6f604d3b0b67a604e4d3b0b6006b67604d18567604d281800678604d3b0b0067a6d604d180b66f67604d3b0067a604d3b1e0b6007a67604d315
  | 6, 10 => 0x7a6a604d3b0b67a6760524d1867a674d3b2d0b67a7367604d3967a6764604d1867a67604d352668467603b3528667603b140b0067a67604d3a1467a62603b140b67a67615f4d3b66d6b67604d3b67a6c67604d3b66a67604d3b0067a675f4d3b2c67a67603b31146
  | 6, 11 => 0x7a6760403b1467d67604d3b0867a6760564d3b67a79675f4d3b67a604d180b086007a67604d1a57a604d35300b67a604d3b0b0967a7167604d3a67a675f4d3b1867a66604d3b0b67a67603b3a1467a6760593b3067a7167603b1468167604d3b2e67a67601814006
  | 6, 12 => 0x7a67604d1e1867a675f4d3b3068462604d3b0b67a676042351467a604d3b220b67a67604d453a67a604d3b330b67a71604d453b67a67604d3b036007a5f4d3b0b57a7467604d3b667604d3b2200667604d3b3300667604d3b06006604d453b0b0067a604d180b056
  | 6, 13 => 0x7a604d18140b66d67604d3b0067a67604d3b2f6847a604d180b67a604d300b0567a78604d180b67a604d4b3b0b67a604d3b2a0b673604d3b0b00667604d18140067a6e67604d3b67a6f67604d1867a604d493b0b67867604d180067a604d3b0b0767a604d3e3b0b6
  | 6, 14 => 0x7a60483b140b67a6766604d1867a7867603b2667a67604d3b0167a603b18140b67a603b280b0667a65604d3b0b67a676018140b67a6760534d1867a6a67604d1867a6d604d3b0b667603b18140067a67603b2a0b67a7367604d3a67a676260181467a674d443b0b6
  | 6, 15 => 0x67603b30140067a67604d3b0267f7a67601814667604d451800685604d3b350b67a67604d4a1867a6760524d3b6007a4d3b2d0b500603b140b0057d7a604d180b6604f4d3b0b0060067625f4d3b500846760352857b67604d3b0567a6f604d3b306007a676031145
  | 6, 16 => 0x846762604d1867a67605d4d3a67a67604d390b67a757367603b67a67604d221867a604d35280b67a604d3f350b67a67604d331867a603b30140b66a67603b140067a67604d180667a604d45180b6007a675f4d1857a67604d3b0d6007a67603a145605d4d3b0b006
  | 6, 17 => 0x7a67604d3b1167a76604d3b0b67e7a603b140b6006867603b1457a67604d3b3267a7867604c3b68262604d3b0b67a67604d3b2067a7867603b166857a603b140b6006760413b1457a67604d392f67a6763603b1467a604d3b390b67a6a603b140b667604d3b05006
  | 6, 18 => 0x7a67604d351e6007a603b2a0b57a67603b371467a67604d3b1960067601814005007a4d443b0b57367604d300067a604d3b360b67a676048181467a603b140b066847a6760473b67a604d3f0b0567a67604e4d3b67a786760473b6847a603b0b0667a7067604d3b6
  | 6, 19 => 0x7a604d3b3a0b67a67604d3b0967a67605c4d3a67a67604d3a0b67a71604d3b0b67a676030181467a604d180b006856762603b1468067604d352867a67604d3b1b67a6d67604d306007a6018140b57a6760534d3b67a604f4d180b68567604d351867a73604d300b6
  | 6, 20 => 0x7a67605a3b26667605d4d300067a67604d1e0568567604d353067a603b35140b67a603b28140b67a603f3b140b67a60453b0b066847a603b280b67a67604d180567a78603b280b6857a67601814667603b28140067a67604d391867a6a6760181467867603b28006
  | 6, 21 => 0x7a605d4d300b67a67605b4d3b67a7667604d186007a604d390b57e7a676018146
  | 7, 0 => 0x7a7867604d3b357857a7367604d3b77a67604d3b18007007a6760483b146007a67603b18146007a6765604d3b67a6762604d3b0b700827a604d3b0b6007a6d67604d3b6007a73604d3b0b6007a67604d1814600847a67604d186007a7867604d186007a67604d4b3b6857a67604d453b7007367604d3b006
  | 7, 1 => 0x7a67605a4d3b307007a67604d3b396007a6a67603b1467a67604d3b30007007a605d4d3b0b6007a67604d35286007a67603b30146007a604d3b0b006007a67604d451860067605d4d3b0067a67604d3b3026700007a603b140b5007a604f4d3b0b6008567604d3b356000067603b140057a67604d3b35147
  | 7, 2 => 0x7a67604d1800600007a6760181450067604d3b0b006007a62604d3b0b67a6760574d453b7007a7367604d3067a67604d483b0b77a67604d3b180b77a6762604d3b187007a7667604d3b6007e7a67603b1467a67604d453b357857a67605d4d3b700826762604d3b6007a67604d3b05600857a67603b146
  | 7, 3 => 0x7a67604d483b187847a7367604d3b77a787367604d3b77a67604d3b0b067007a67605d4d30600007a67604d3957a67604d3b28007857a67604d3b0b7007a67603b35146007a67603b2814600847a67603b286007a7867603b2867a67604d3b300b7007a67604d3b3a6007a7167604d3b67a6762604d3b307
  | 7, 4 => 0x7f7a67604d186857a67604d3b1877a67604d3b301e77a6762604d3b2870000604d3b0b0057a67604d483b307007a67604d3b266007a604d483b0b6007a604d3b180b6007a67604d180b6008467604d3b356827a67604d3b1470067604d3b18006007a6762604d186827a7867604d3b77a7367604d3b147
  | 7, 5 => 0x7a6760423b146007a67604d3b166857a67604d3b307007a6760554d3b600857a604d3b0b6827a67604d453b7007a604d3b300b67a7367604d453b77a67604d3b14007807a67604d3b28700007a67604d3a57a67604d3b350b77a67604d3b280b77a67604d3f3b0b70067604d3b300067a7867604d3b007
  | 7, 6 => 0x7a604d180b5007a7367603b1467a6762604d3b147000067604d180057a786762604d3b7007a67604d473b6007a67604d48186007a604d3b0b06600007a7567603b57a67604d453b007007a6760453b1467a67604d3b0b057837a67604d453b7007a786760453b67a67604d3b0b087007a67604d4c3b6
  | 7, 7 => 0x7a67604d3b302877d7a67604d3b0b7007a6760544d186007a604d3b350b6007a604d3b280b6007a604d3f3b0b67a6f67604d3b28700857a67604d1860067604d3b28006007a67604d3018600827a67603b1467a67604d3b140b700856762604d3b67a7367604d3b007847a67604d3b0b77a7867604d3b0b7
  | 7, 8 => 0x7a6d67604d186007a67604d3b1e67a67604d3b302e77a67604d3b181477a7367604d3b0b7847a67604d3b1877a7867604d3b1877a736762604d3b7007a604d3b0b056007a604d3b0b0867a67605d4d3b0077a67604d453b0b7857a67604d3b287007a67603b140067a6762604d453b77a67604d3b35307
  | 7, 9 => 0x7a67604f4d3b0b7007a6a67604d3b67a67604d3b30147007a6762603b146847a67604d3b307817a67604d3b3077a7867604d3b307007a604d3b140b6007a67604d35186007a67604d2818600847a604d3b0b6007a78604d3b0b60067604d3b14006007a6f67604d3b6007867604d3b006827a67604d3b0b7
  | 7, 10 => 0x7a67604d3b336007a67604d3b066007a604d453b0b600007a675f4d3b50067604d453b006007d7a604d3b0b6007a67604d353067a67604d3b352877a67605d4d3b0b7857a67604d3b1477a67604d453b187007a6766604d3b67a67604d3b0b007857a7867604d3b77a6762605d4d3b7007a67603b140b6
  | 7, 11 => 0x7a7367604d483b77a67604d453b30700846762604d3b6007a67604d3b226
  | 8, 0 => 0x7a67604d483b67a67604d3b1867a67604d3b0b67a6762604d3b67a67605d4d3b67a67604d3b006007a67603b145827a67604d3b67a7367604d3b67a67604d453b67a67604d3b146847a67604d3b67a7867604d3b67a67604d3b3567a67604d3b286007a67604d185
  | 8, 1 => 0x857a67604d3b67a67604d3b306007a604d3b0b50067604d3b005
  | 9, 0 => 0x7a67604d3b5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f00003f3f0f0f00000f0f00ff000055ff00ff000033ff00ff000000ff00ff000000cc00ff000000aa00ff0000000000ee000000ee00cc000000cc00aa000000aa0088000000880077000000770055000000ff0033000000ff00000000ffff
  | 1 => 0x5f0f00005f0f55ff000055ff55dd000055dd55aa000055aa5577000055775555000077775555000055ff5555000055553f0f00003f0f33ff000033ff33cc000033cc3333000033333030000030302f2f00002f2f22aa000022aa11ff000011ff
  | 2 => 0xaa0000008800aa0000000000a0f00000a0f0a0a00000808088ff000088ff88cc000088cc88aa000088aa88880000888888880000880088000000880080f0000080f080c0000080c0808000008080777700007777773300007733770000007700
  | 3 => 0xaaff0000aaffaaff000000ffaaff00000000aaee0000aaeeaaaa0000aaaaaaaa0000aa00aaaa00008888aaaa00008800aaaa00002222aaaa000000aaaaaa00000000aaa00000aa80aa880000aa88aa880000aa00aa220000aa22aa000000aa00
  | 4 => 0xccff0000ccffccff000000ffcccc0000cccccccc0000cc00cccc00008888cccc00004444cccc000000cccccc00000000cc880000cc88cc440000cc44cc000000cc00c0f00000c0f0c0c00000c0c0bbbb0000bbbbbbbb00000000bb000000bb00
  | 5 => 0xf0f00000c0c0f0000000c000eeee0000eeeeeeee0000eecceeee0000ee00eecc0000eecceecc0000cccceecc0000aa00eeaa0000eeaaeeaa0000cc00ee000000ee00dddd0000dddddddd00005555dd550000dd55dd000000dd00d0d00000d0d0
  | 6 => 0xff880000ff88ff8800008888ff550000ff55ff5500005555ff5500000000ff330000ff33ff3300003333ff3300000000ff000000ff00ff000000cc00ff000000aa00ff0000005500ff0000003300ff0000000000fafa0000eaeaf0f00000f0f0
  | 7 => 0xffff00005555ffff00003333ffff000000ffffff000000ccffff000000aaffff00000000fff00000ffc0ffcc0000ffccffcc0000ff88ffcc0000ff00ffcc0000ccccffcc0000aa88ffaa0000ffaaffaa0000ff88ffaa0000ff00ffaa0000cc88
  | 8 => 0xffff0000ff00ffff0000ccccffff0000cc00ffff0000aaaaffff0000aa00ffff00008888
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffff10017e37bbdff7ffffffe0557ffff7fb10017e232bddf77d7beee05559ebffff00001f3ed3dbebffffffc081ffffffff00001f3ed3dbebffffffc081ffffffff00001f3ed3dbebffffffc081ffffd10900001f0a43d9ea5c49ce0081c9e3d20800001d3ad3dbeb58711c0081cd6ed00800001d0a4259e818410c00818942c30100001f3ad3daeb4c39d60080cdedc1010000060203d8c24c08c6000049e182000000193ad3d22b4031100080cc2c80000000000203d002400000000048207fff00001f3cd00be9bfffffc081b7df7fff00000634918bc3fffeffc00177ff3fff00001b3cd1832bf7fffbc081f6bf2ff7485002b4958203e7bef3d42876bd
  | 1 => 0xf7fb10017e232bddf77d7beee05559ebffff00001f3ed3dbebffffffc081fffffdff0000060603d9c2ffceefc0017bf382000000193ad3d22b4031100080cc2c7fff00001f3cd00be9bfffffc081b7df7fff00000634900bc1bffeffc00137df7fff00000634918bc3fffeffc00177ff7dff000006040009c0bfceefc00133d3f7fb308d7e632bfdf77d7beeea5559ebffff208d1f7fdbfffbffffffea85ffffc101208d06430bfcd24c08c62a0449e13efe208d197dd82739b3f739ea85b61e0804208c015cd022088284110a80a614f7fb308d7f7bfbffff7d7bfeead5ddef8200208d197bdbf63b4031102a84cc2cffff00001f3ed3dbebffffffc081ffff
  | 2 => 0xffffe0c12c24140000003f7e00000000b7afe0412824140000002b5600000804effe81dcd422088284111faaa6140000effe81c84420080000001faa8000ffffdf72ffbef7dbefffffffd5fbffffc101df72e68227d8c64c08c6157a49e18200df72f9baf7d22f40311015facc2c8000df72e08227d006400000157a48208000df72e082265004000000157a08000000df72e080240004000000157a00000804cf72819cd4020882841115aaa6140000cf728080040000000000152a00000000cf728080040000000000152a00007fff208d1f7dd82ff9bfffffea85b7df3efe208d197dd82739b3f739ea85b61e0000208d00410824100000002a040000
  | 3 => 0xffffffffffffffffffffffffffffffffffffb7afff7ffbffffffffffebd7ffffd008b7affd4b6a7dfc18410c2bd78942c301fffffffbfffeff4c39d63ffecded8200fffff9fbfff63f4031103ffecc2c8000fffff9cb6e743c0001003ffe88008000fffff9cb6ff43e4001003ffec8208000fffff9cb6e743c0001003ffe88008200b7aff97bfa763d0031102bd68c0c8200b7aff97bfbf63f4031102bd6cc2c8000b7aff94b6a743c0001002bd688000000ffffe1c96c241c0000003ffe80008000ffffe0c32ff4164000003f7e48208000ffffe0c32e74140000003f7e08000200fffff9f9fc263d0031103ffe840c0000ffffe0c12c24140000003f7e0000
  | 4 => 0xffffdf72ffbef7dbefffffffd5fbffffffff9722ff3ef3dbefffffffc1d3ffffc101df72e68227d8c64c08c6157a49e1c000df72e4822658c4080004157a0940c000df72e48227d8c6480004157a4960c1019722e6022258c40c08c6015209c1c1019722e60223d8c64c08c6015249e1c0009722e4022258c4080004015209408000df72e08227d006400000157a48204101df72e6802408c40c08c6157a01c10000df72e080240004000000157a00000804cf72819cd4020882841115aaa6140000cf728080040000000000152a0000befefffff9fffff73ff3f739fffffe3e9008b7aff94b6a753c1041082bd788020000ffffe0c12c24140000003f7e0000
  | 5 => 0xeffe81c84420080000001faa80000000effe80c00420000000001f2a0000c301fffffffbfffeff4c39d63ffecdedc101ffffffcb6ffcfe4c09c63ffec9e1c000fffffdcb6e7cfc0801043ffe8940c101ffffe6c32ffcd64c08c63f7e49e1c101ffffe6c32ffcd64c08c63f7e49e1c000ffffe4c32e7cd40800043f7e09408200fffff9fbfff63f4031103ffecc2c8000fffff9cb6e743c0001003ffe88000000ffffe0c12c24140000003f7e0000fdffdf72e68627d9c6ffceefd57b7bf3fdff9722e6062259c4bfceefc1533bd37dffdf72e6842409c4bfceefd57b33d30000df72e080240004000000157a00000804cf728084040000828401152a2210
  | 6 => 0x8000ffffe0c32ff4164000003f7e48208000ffffe0c32ff4164000003f7e48207dffffffe6c52c2dd4bfceefff7f33d37dffb7afe645282dd4bfceefeb5733d35008b7afe441282dd418400c2b5701423efefffff9fdfc273db3f739ffffb61e3efeb7aff97df8273db3f739ebd7b61e1008b7aff94968253c1041082bd780020000ffffe0c12c24140000003f7e00000000ffffe0c12c24140000003f7e00000000ffffe0c12c24140000003f7e00000000b7afe0412824140000002b5600000000b7afe0412824140000002b5600000000b7afe0412824140000002b5600008200fffff9fbfff63f4031103ffecc2c0804effe81dcd422088284111faaa614
  | 7 => 0xfdffb7afff4f6a7dfcbfcfefebd7bbd3fefeb7affd7ffa7ffdbbf73debd7bf5effffb7afff7ffbffffffffffebd7ffffd109b7afff4b6bfdfe5c49ce2bd7c9e3d208b7affd7bfbffff58711c2bd7cd6ed008b7affd4b6a7dfc18410c2bd789420000ffffe1c96c241c0000003ffe8000c101ffffe6c32ffcd64c08c63f7e49e1c000ffffe4c32ffcd64800043f7e4960c000ffffe4c32e7cd40800043f7e0940c101ffffe6c32ffcd64c08c63f7e49e1c000ffffe4c32ffcd64800043f7e49608200fffff9fbfff63f4031103ffecc2c8000fffff9cb6ff43e4001003ffec8208000fffff9cb6e743c0001003ffe88008000fffff9cb6ff43e4001003ffec820
  | 8 => 0xd008fffffdcb6e7dfc18410c3fff8942d109ffffffcb6ffdfe5c49ce3fffc9e3d008fffffdcb6e7dfc18410c3fff8942d208fffffdfbffffff58711c3fffcd6ed008fffffdcb6e7dfc18410c3fff8942d008fffffdcb6ffdfe58410c3fffc962
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2030fa9776255bc3b13198a0665c346b0030da8576251bc1a03018a06454106b4bca6559ab76a51bcacd677390a3fb952bc82c5fdb76f49b5bcde351e2abff9c0bc804488952a4184acc635180a3cb940bc804488952a4184acc635180a3cb940bc804088942a41048cc615180a3cb040b4804080840a4104848415180838b000bc80440815224180acc63510022c9940bc80440815224180acc63510022c9940b8800008142240000cc21100022c8040b8800008142240000cc21100022c80400400448081080184a0042418081039000c00448891280184a84624180a1439400800048891280084284220080a1429460a26b57f33659cb9385b6a2763874bd
  | 1 => 0xd437fbb576ad1be7a4331cae7d54306bdfdff5f9afffa73feeff6f7f99e7fbd7dfdff5f9afffa73feeff6f7f99e7fbd7df9ff1b1a7ef2727a4ff2d3e1966f847d457f5f92ebd833fee334e6f99c533d3f457fdff7ebdd3bfff33ce6ffbcd37dbd4d7f5f9afbf833feeb76e6f99e573d7d457f5f92ebd833fee334e6f99c533d32430fab7762d5bc7b13398a86e5c346b2fc83cffdf7ef49f7befe359eaafff9e2fc83cf7d77e749f3befe3596a2efd9e240038bf5e2cd08771238008ea8d360a2400203a0808c006510380088a8926002030da8776255bc1b13098a0665c146b2b880806d142748011cca110622acc0c0fc834f98f7ea41f6aef635988a7fb96
  | 2 => 0x200200000008400000108004100020000000000000000000000000000000002bc8044a8952e4185bcce35182abcf940b8800008142240000cc21100022c8040be806488952ac584acc73d184b3cbb40be8064081522c580acc73d10432c9b40ba8020081422c4000cc31900432c8240ba8020081422c4000cc31900432c8240b28020000402c400048119004128820002002000000084000001080041000200bc804488952a4184acc635180a3cb940bc80440815224180acc63510022c9940b8800008142240000cc21100022c804f457fdff7ebdd3bfff33ce6ffbcd37dbf417f9bf7eadd3a7f5338c2efbcd364bf417f9b776ad53a7b5338c2e7b4c344b
  | 3 => 0x2be80e4ed952fcd85bccf3d1e6bbcfbc0bc804488952a4184acc635180a3cb940b4804080840a4104848415180838b002be80e46d1527cd81bccf3d1663acdbc2ba80a06d1427cc011ccb190663acc2c2b280a0650407cc011489190661a8c280ba8020081422c4000cc31900432c8240b28020000402c4000481190041288202b0808065040748011488110620a8c080b8800008142240000cc21100022c8040b0800000040240000480110000288002ba80a06d1427cc011ccb190663acc2c2ba80a06d1427cc011ccb190663acc2c2b280a0650407cc011489190661a8c2820200a06500058c0110090806618042820200a06500058c01100908066180428
  | 4 => 0xdbffc748a9d3af78cedc7ff795f3cbf59bdd844889d3a6384edc6b5581e3cbd4dbffc740a1d32f788edc7ff71572c9f5db7fc70020c12f708c585df7155289619bfd860081c32e700cdc79d50572c964db5fc54020d127388e584f77114289d19bdd844081d326380edc6b550162c9d49b5d840000c126300c58495501428940dbbfc300a1c32f6084dc3db61572c865d077c74020910b788e105ee7155001f1d037c30020810b6084101ca615500061dbcf054889d2a4384ecc675791a3cb94dbcf054081d224380ecc67571122c9942fa83abfdf6efcc771efb198eebffe2e0f0810a80c48a404606a011888878a0224203ab7562c58c7312390886e1c342a
  | 5 => 0xdfcf056889daa43c4ece675f99a3cb94d4070120008800240402040e19000000fbffcf46f1d37ff89fdcfff7777acdfdfbffcf46f1d37ff89fdcfff7777acdfdfb7fcf0670c17ff09d58ddf7775a8d69fbffcf46f1d37ff89fdcfff7777acdfddbffc740a1d32f788edc7ff71572c9f5bb7d8e0650c17ef01d58d9d5675a8d68fbbfcb06f1c37fe095dcbdb6777acc6ddb3fc30020c12f6084581db615528861f037cb0670815be095109ca677580469dffff7f9afffaf7feeff7fff9df7fbf7df5ff5f92efda73fee7b4f7f99c7bbd3d477f7f92ebd8b7fee335eef9dd533f3d437f3b126ad0b67a4331cae1d543063dfcf257889daa43e4ecf675f99a3eb94
  | 6 => 0xffbffbb7f7ef7fe7b5ffbdbe7f7efc6f9fbd92a085cb2e6424fe399c0d76c866f477ffff7ebddbffff33deefffdd37fbd457f5f92ebd833fee334e6f99c533d3945594a80c8982346c32484d89c50342f437fbbf7eaddbe7f5339caeffdd366bb415b8bf5eadd2a77533880cebcd364a941590a80c8982246432080c89c50242f437fbb776ad5be7b5339cae7f5c346bd437d3a024890b64a4321cae1d540063b4359aa654895ae43532988c6f5c046ad417f1b126ad0327a4330c2e19443043b415b8b756ad52a73533880c6b4c344a941590a0048902242432080c09440042ffef0f6ed9dafcfc5fcef7dfffbbcfbcffcf257a89dae43e5fcfe75f9babef94
  | 7 => 0xdf5ff5f92efda73fee7b4f7f99c7bbd3bf5dbcbf5eedf6b77d7bc95debcfbf4a9fdd94e88ddba63c6efe6b5d89e7cbd69fdd94e88ddba63c6efe6b5d89e7cbd69fdd94a88dcba6346cfe695d89e7cb469f5d94a80cc9a6346c7a495d89c78b42fffffffffffffffffffffffffffffffffffffff7f7ff7fffbfffffff7f7efdffffffffb7f7ef7ff7bdfffdff7f7efd6fff7fffb776ed7ff7bd7bddff7f5ebd6bdfffd7e0a5db2f7caefe7fff1d76c9f7bffd9ea6d5cb7ef43dfef9dd6f7ecd6effbffbb7f7ef7fe7b5ffbdbe7f7efc6fffbffbb7f7ef7fe7b5ffbdbe7f7efc6fff3ffbb776ed7fe7b57b9dbe7f5ebc6bdfbfd3a0a5cb2f64a4fe3dbe1d76c867
  | 8 => 0xff7fffbf7eedfff7fd7bddffffdfbf6bdfffd7e8addbaf7ceefe7fff9df7cbf7df7fd7a82cc9af74ec7a5dff9dd78b63bffd9eaeddcbfef47dfef9ddefffcf6ebf7d9eae5cc9fef47d7ad9ddefdf8f6a9ffd96a88dcbae746cfe79dd8df7cb66
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x20820000001040c0000008200000000210600000010828000000841000000042060000002102000000108000000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x50830000002840c0000014204000000a10000000048818000002040c00000102040000006106000000308280000018410000000c206000000610200000028820000001440c000000820c0000004105
  | 2 => 0x240818000004841000000222080000010104000000708300000038414000001c208000000e103000000708100000038400000001a208000000d1030000006082800000304100000018206000000c102
  | 3 => 0x4021018000034441000001a0208000008d10300000460818000023040800001182000000051104000002808200000134418000009a208000004d10300000260820000013040c00000922060000048105
  | 4 => 0xc021018000600880c0002818408000104820500004469018000223080c000109a406000084c2030000424901800021208140001090406000081220400004071020000203080c00010104060000806204
  | 5 => 0x14031018000a01480c0005008406000280220300012041018000801480c000311a406000188c2030000c261018000612080c0003024408000180e2040000c069018000603080c00030124060001808203
  | 6 => 0x1c029018000e01080c0007004406000340e20400018041018000c01080c000511a406000288c20300014269018000a13080c0005092406000284820300014069018000a03080c00050124060002808203
  | 7 => 0x22051018001101880c000811a406000404d2030002024901800101208140008014406000384c2040001c249018000e1208140007090406000380c2040001c051018000e02480c00070104060003806203
  | 8 => 0x2a6810200015140810000a898408000540e2040002a0310200014344810000a0a2408000504d204000280710200014018810000909a406000484820500024241018001203881000090104060004804203
  | 9 => 0x9a021020004d01080c002489040600124042030002c6890200016340810000b0a240800058502040002c2690200016130810000b02240800058102040002c0690200016030810000b00a4080005804204
  | 10 => 0xa86890200054040810002a01c408001500d204000a806102000540088100028918406001440a203000a2021020005100880c002811a406001400d203000a0051018005002480c002681c408001340c203
  | 11 => 0x122021018009100880c004809a406002400d20300120029018009001080c0046918406002340c20300118269018008c03480c002a9a240800154d0204000aa0810200055038810002a8184080015402204
  | 12 => 0x1a803102000d4014810006a0044080034449203001a207102000d102880c006880c4060034405203001a201101800d00388100068014406002505120400122269018009113080c00488184060024406203
  | 13 => 0x22a0310200115010810008a804408004504d204002282610200114038810008a01a408004500c204001aa28102000d5040810006a80c4080035405204001aa02102000d5008810006a0a24080035011204
  | 14 => 0xc1a20318206055344c10302889a608181440e3040c0a20318205810234c0c2c0809a606151400a3030a122031818508d028c0c284680c606141340a3030022a2610200115038810008a81a408004540c204
  | 15 => 0x4c0aa0718226055008c11300a81c608594500c3042c9a801182164d0038c10b26800460858058d03042c02a071821548c028c0caa46004606540440a3030c8a80718206115130c10306a80c608183440e304
  | 16 => 0xac80c68182464d4008c12322a01c60919150023048c82807182460d5018c12306a804609180540e3048c02a0318245406230c0daa28014606d50400a3036a12203181b5091008c0da808814606d404406303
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 134 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 6 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 134 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 134 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 134 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 134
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
  | 4 => 6
  | 5 => 235
  | 6 => 1376
  | 7 => 515
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff6148fdb9c794dd72de444865d958bd2ae0c46626f3ca83
  | 5, 0 => 0x476dc3854617139e43f221f94262012341407c8040ad79b8408a4be7402f538f3ecd4c473ec6770e3e14902e3c3030743b936fde3b576e793ad637c43acf56263953a82938312f9e37e6978736e1979733be2d5d31d40abc31364430306b983d27e82adb27203f0d26f805aa25faa62424e591742432e2a723b76f8622918768207d931d204a4e5a1e8ecab81e8492181c9554f11c5fa0731bb371851b48d48319fcdcbd1672297a159ddd41133e051b12f3181e1243c0bd112f477a10a1f6990f39b6430c2babd70b255ae50adcf8610a5e6023090730eb073913640695055904cac7da0477379f04350ead042af6c50340c5480190eb71001f8d1000139507
  | 5, 1 => 0x8113fafa7f49b2087d37833d7cef275b7c1ba1ea79e253c479b9ac0d787aefd9787268e577bae789770358ca75de05bb71d67a4b71707f3d6e71d4736d4342546ca921ab6c7d25506c7c46406c64c1d26b37f80a6b25f6186a95b286693245b6683703fb6818e9096732503d66a59be06658f894662a3ec1651916d264d5e5496261d7ac60efa84b60e50b525f79190d5f74b4745ed574385cbb54975ba028a85a0750f459e153d059db549959da7589589d606c56313fa355a501b75537c87454798a2c5450beb3538acaa95374feeb53488d0053000b8a512985a950738117500eb0974f7aac614e8a87304bf578e04bac8a1e4abc3ce24888e7db482e713e
  | 5, 2 => 0xc90765e4c88001b2c5377bcec4a0b78cc43f1bc2c3844a5bc303d07fc2c6cc47bc800e5fbb2e9f88b9572646b85004d0b84216c2b755151bb73b5f6ab56d0ad9b4cf1942b38becc7b34756cfb2ff0d51b1a1c7eaaf406b75ae4c5171acdb020faca1496ca94f847aa92a700ba835d8cba69dfedba3ae2370a37f78c9a3642272a1bb6a9c9d895f299c645c199c2757e19c2082a89b6526269a7500f5990300c398ed7b7898a165a39895198a988a3f889642b70495dcf28a9540a321943ce217940fa6d6940ec7c691c4a4c091b0906a8ec4d1c38e9b76988d26087a8b8311df8b1f78d88ac073d08a0f46648891dbd788590cb18659fe3084644f22823f9d0e
  | 5, 3 => 0xffe798acffe6b99cfe461d0efe1a58fbfc536ffbfa0b22b5f9c36bf0f9199392f902073af7e14a6df7c28ea3f3863c8af1ba680ef14de362ee9f340decc9fd54ec9f3d46eba44c57eb8ec6e2e95376dbe6f05935e507f589e4869cc6e441866fe1c17158dfff4806df5fec3cde842d4ede108e62ddfd62dfdd384654dce4b619d9fe69ebd43cfaead230ea6ad1031e81d08e6f96cf54833bce5ca39ecbf62bb6ca032d45c9d730eac9d651da
  | 6, 0 => 0xf218f5a0e8c6c060e88dd680df09feb0de2e4dc0dbb5ba00d8a78630d3ff6870cce63120cce29c00c6266cb0c2e373e0c1b28770bdc0e820bd190890bc014940b31ea9b0b10396d0b0c4c850a85101b0a350da909ca2f7909c790d60990187c098b4d370988474d097b22780975abfc0968ea90092d169308d2d43707a6a24307956c2106e1bf7806a21296066da5f0062f2ed1058fe4650577dcef056137be0514dc9304e60a0004559a0804407216043f57a203b7968403a449d30392b8e9038afbb3035aea8f0352d49f02ec552c02ccca40028586c3025a0a1d024cf25e022a85e801e607500171f03a012b009400edfc5c00e903b9008d2738007e1eec
  | 6, 1 => 0x1c60e7d91c139a9b1bf470101b37de001b3266bc1b130ee71b0c39401ae97c461aae3e671a63140a1a58787e19e066be197e6ec9196f1ee619530258192a54c9190a959e18f440f11845b2d3181f43a517da745217d9327e17d08f531736ec3116dcb76216afde93166de8e6163e9e611603506515da11fe15acb72715aa106a1569adc714f99a1c14de6d0414abc5461489883e143fcb42143f18e61435616113bdfd78134bd363130e81c8126bcac9124cf714123fce6e123f239b123eef5e115886ef1156186d11444490110a812c1108d4d810bf218c109d549f10858ef41047ecf1102112420ffda3820fb8b96f0f9401e00f8615460f7c6e260f3c7a51
  | 6, 2 => 0x26e19bf926cd203e26b5e28d25d101fb25aa274c256ed3c32565c53425013f4b24f8a00924c565e92445765f23f8145523e9c98723e2980523cd840723941d5b238fdf0023625ab6235a81492312c33d230c7d9822fa2c5b22e4e79222cc3c7722a96a1522a6255a229797a22278b91d2261c5f422583b17223807c6221b0c0222186b3421eaa55f21de4b08212e498e209b4ff62091f630205e97e6205ddc19201256331fe04fd21fbdc1041f9ac4421f6d56951f57c60f1f35f3c21ee177821ee02dd91e7778df1e5e5bd41e1b95bf1de38f9f1ddab7b31dc24d771db20a241d7bf64c1d739e831d6753d01d43eef41d3667181cd7ff681cd3b5f21cd0dba8
  | 6, 3 => 0x306555bd3042cb2d30378bb4302f8ce2301c35003003566f2ff352832f8af6042f64f1df2f64e3912f3d66202f01bb342f00d7642ecb472b2eaf2b872e9caf902e8b00b22e0a8cdc2df243902db5bf032d699a7e2d55b0c42d0bc9922ce9c64b2cdde00d2ccb24ed2ca97c632c999f432c62f80d2c38f39d2c29638b2c06f89e2bbcac362bbb15d22bb5f4c92b7c8cba2b5124492b13ed9b2b04df932afc895b2aed6c152ad6e9632ad312412ac1145c2a8e38012a7ed6b22a7de32c2a18242a2a0b91be29bd076e29afe9e22988f4a6296f9ffa294187fd28bd821a28b930c12877f1b82846b1d62842b0512809ad9e27ff330127db42b22723449526efd9e4
  | 6, 4 => 0x3b7c11803b76e4a33b6bce423b576e793b2eca0a3b133f053b034c3f3ae9ce7c3adf3fa83aad94143a9251ee3a547f923a3ec1b33a1ad8d53a07fc2a39e4241039c54d58395285c7391d5b6838f470d438bc91da38355f5837fa585a37f66e1737a4360f376aacd63763c8813758758537268366371896cc36cefbd736b08dcd36a852593619d2643593237a358321713581cf543542544b35368836352727333521824334cad06c348c76163420c14f33ec86d533d0a50a33ada9fd333abcca332843c93301db3132df595332510655323d745e321806a0320acca031c77a733169ae3c3165f221315cb0ff31531556311dcebd3084cbab30748fec30730705
  | 6, 5 => 0x46b0fd4046afff254672af5f46671f6b464c7b3d4634c66d4625a08e45fd787845dc8d8145cfb2b645c9a95745a34336459c1d8845812a0a457f4817456d393945448baa453203e4450e77d24508c8af44e47dfd43f3695f43eb9c0043daf33c43b7739a4386f19642fc45d2424fa5db424539e541d06c1e40b127b2402f25ad4005a8fa3fd834593fbbd1853f84ea353f63e6a53f6310d93f42ac8c3f155dd73ef4a0a73eb5ede93e72efb63e6f38e83e6bd96b3dec0ade3dc4c75f3d95d1eb3d8289b63d6e2c573d38b3ed3cb61ca33c971ff33c6da0a33c699caa3c5b1d4e3c08d0233bf950ce3bf267513be2ca0d3bd19a6c3ba6b5dd3ba04c273b80ccf0
  | 6, 6 => 0x5329f93752dc314052d8680352909054522bbfd45202ca43519e13445142afcd5133291d50d3c35450c82f3e50c704344fefb5604fe91c144fa254d74f45f8dd4f36a8fa4ed543ef4ed2d6c44ebf8eaf4de5a2874dbfe9434d81105f4d5c69ff4d3f764f4cef03354ceb61594cc2d9d84cb46cdf4caf98704c7076614c499bb24c4079e34be64e944bd7f7e54bc470c14ba6bac14b38b29b4b3137db4b0c16cd4b0a01de4aeed4c64aca54fc4abc2d084a9c29114a6f9d344a671a064a4c8d4e4a448f5a4a10727c4970cc8e48fe57f14860061a484382db4832244b482dd17c480ea6f1473cbb66472d45c84725903846ea479546ccef4046c8754846b4251b
  | 6, 7 => 0x5f347ba65ef7d2df5ea2fed15e39395d5e0f9ac35dee83095dab79635dab52715cee5e055cb65ad25cae4a125c625a425c518a525c4dc60a5c2ffecf5c16ee815be1c8b15bdeb5865bce2dcc5ba028a85b9368795b883f5c5b29b3015aff5cf45abac54f5a8c2bac5a71dad95a6795f75991c4d759729a4c5966bcbc5959fbf95929e4ca58fc99d558f816ee58e90e9258c1b66f58b3d62458818b0d586daf6e58118ce657e5053057a8497457a800f8578aea2557733f9356f5181f562f311655bdcd8d5532f47f54eae4f154e8324a54c8b62f54a1ebf05491a72b547061935460e8b7545da673544ebf1b5389d78b53767504535a8c1f53320c15532edde4
  | 6, 8 => 0x6cd9f4b06cb94d9d6bf35fce6bca2ef06b7e1d866b4bdbc06b2d61ab6b18fcd36b15673a6adf9a686abdef546a1dc2d66a060f8469b4314e6985b7716979d13369405ffa6939400e69361a1c68c366726886623a685ab5446833f4b1681479506768cb3267219c7066f6b30566cfb79666c42665669d1fcd66515bfb664c25a5662a814c65fe5af165fb3f7065b3d081652c7bf3647f185d643a9899642eeec9641b4c94640f0f6763ffc1c263f7f190637f0924634917dd634254ed6330994e630cc18962fe4fc861d226a7618ee9e06173da8060f148a660d57b6560d17c1e6070ebc76033e78f6026d5da5ff763025fa6fdf85f8b66bb5f8491825f54f3ab
  | 6, 9 => 0x76d7e5da76ccd8397689d415767fc3f97654268e76244b0c75c2ae4b75a781337557fc177553144e75347fec752a9aed75082a0e74ffd1837490f7cb7446ee6573774c1c7356f247734f0cd67329465972d94a83729c83647281564c727e08657266b21e7248faa8723fd76f723e996672396ec0722cd1ce721937e57206e5e271f6c46271e1419571ccea3671cc7133719b3353716e3ff1715e2f1b7135788a70cb5ef370be075c70b6bc1b70565af170491f2f6fc4a5d16fc495596fc260496f9dcc576f99da086f98faf86f93bac36f0270236ef90e7d6eef96c16ea190fe6e8bec006e5f70c66ddefcc36db822146db1b9656d91828a6d2b11b26d023db5
  | 6, 10 => 0x84319e29840076bf83ff3c1183c280558383750b83702627835da4d38355cf388351cb3f82cc691e823f9d0e819f81f9818a2f988180a3e8816493d98151f4be81003caf80b654e680a99e7a808f1b5b800c196e7feb15de7fa40e6c7f91d1e87f8cc0867f710cce7f62b4217f3856a27e92fcda7e92ae627df748e37dd653f27dcfb63b7d95eb8a7d504f137d31d4147cf0cbe37ce24c877c9c049c7c7887547c0ec7ef7c07fc297bde9db27baff10b7b8a7b787b7f4d847b6395e07b4b28767b0c15be7ad601e67ab2745c7a0b477f79b06461796f9388794b81fc78cea3c0785ab0c47855a13877d3a45477b46d71773843f97737bd06772f819276dbe085
  | 6, 11 => 0x900a2c4e8fcd28168fbdd8338f8672588f75dc348f64d83a8f21860d8ed5ab748eb4426e8eb098a68e54612c8e4828b88e25bdcb8dce9b868dcd129f8d9b51e78d2ff2708cf5ae908cca56bc8c6645748c5101008c3ae6ca8c36e9578c2210848c1f46998c12e91f8c1199e38bed52b38bead2528be914818be4cc038b59ae0e8b4d8a9e8b118aaa8a9f430f8a9af1c58a90ef2c8a66c2f28a59b2ad8a408c3589c0735d893dff188916b7d089139c8c8905058a88e182a488bf4757886df93588036d4d87ffd5a087d1552287848a6186ff062b85ec493485afaf3685a0bd70856f65578556609f8542367584db3f7784c5bcaa8472cb39845425a084521144
  | 6, 12 => 0x9cd1e4529cb109e29c8bb0799c2757e19c2082a89be412859bc5e5059b4ff8989b07f8709abbc7df9a75f02f9a1089eb99e14a2b99cbf04699c2fb3c99b1140399ae42f099abb96b99934348996760a899454893993dc5af992db4d998ed7b7898ba0b5b98af961998aa4ed79866aba3982961c097c271aa97adbcb89799b0bb96dc081a96610f80960b4c0295ca5a1c959408149573551c956568359540a321953b45e194c489d294bd933894246b8d93b60d1d938c0397934b6f3193451e3193412b5493273317925650e1922e99b191a642939199320c918396a7915af28d914fc9709146b2d4910c52b990cdf0b490a9c5df9095dd57907824a99065cdd9
  | 6, 13 => 0xa8488fcfa7fe29d8a7fb1289a7e86e84a7db9f2ca7be4e76a7bae2b5a7b173aba7ab6a4ca76c880aa6d9b773a6b40f0aa64a3e39a6257e60a5f7f6b0a59a76aea589ca69a4fdbdcba4f21c9ba4e290b3a4c4559aa4c2fa4ba4afe8f5a44d6ddca4470ef7a426fadaa40e30b5a36816dea343de46a3332d5aa2f61766a2db35a4a2aaa62fa289c070a285e7f3a2209275a1da96b2a19aaeeda171ee6fa1704155a16c3686a11365d4a0f4ebbfa0de0382a0cd8fffa05adb58a00bc0bb9feb4a129fd7adf39faef6e69f8110d19f74bc289f2a2e0a9f0c3b679dfb7ec59dc749459dc57b0a9d758d3e9d4d8f379d36b4d29d35794b9d3204329d0893a99ce595d4
  | 6, 14 => 0xb626eda6b61a1033b6189adfb60b84aeb5daaa3eb5b83f51b5b1ca26b56b9880b559476bb548be64b53f10cab52dd36db511444eb4faf66db4bdf235b4883016b47d6dd6b4218f70b3e48b38b3d2fd2bb3c969a5b2ff0d51b2daa725b2ca0451b2b25d85b277edbdb22053b9b1ef0574b1baf451b18415ccb1717a88b15f024bb11c7d80b104dc88b0d45261b091542eb010bc9faff53db3af4a9b6faf170be7aed0c42aaeb5846bae8418a5ae1be28dadd6f87aad9a75f8ad675019ad672ee0acffce0dacb28ca5ac8e6261ac85df33ac635487ac1fbb3aac054cbfab8622a0ab4aaa4faacd60d8aa9981e9a9fc634aa94f847aa9495659a91e7c5ba84b4d93
  | 6, 15 => 0xc38718e3c376940bc323efd3c2dbc82fc252acbcc226b132c1b25c66c18068ddc15d6461c1557cc2c0f5c059bfbf85dbbf51a549bee2be15becb223bbe7e781cbe787175be5d603ebe5c4c56be2b87b8be04b30cbd9dcd88bd98df36bd3900e2bce272ecbcc168acbc865b24bc15134cbbde0667bb9344f7bb77394abb5d311fbaf63e73bac5380bbab2167bbaa0503aba933a09ba4c0f55ba37939aba2ab198b9f6c2c1b9ed7d79b9e8d267b9d5aae3b9902437b98a0a69b8e1de6fb8de24e3b8dcd071b87f2c70b860723ab859688eb853fe54b83c4765b824fd7db82354b6b80356b0b7fea5c9b77f34adb7625c80b75b5db7b751b9acb744daa7b6a998b2
  | 6, 16 => 0xcd5ba52bcd342c67cd14a0efcc93431fcc903f51cc7dea63cc751239cc71c452cc6a83cbcc24b9d7cc10829bcc0cf3d2cba47c9ecb5f2527cb36eb97caf0d516cabf1ae0cabb8a9fcaaffd9dcaafa204caac5fc0caa52767caa05d87ca4432e0c9d730eac9d651dac9a03ac0c967368ac8f62c10c8e1bb57c8ac770cc8303d1ac824bfbec7f6e972c7eccc91c791691ac7853e77c76a2f79c7689abcc756fa31c70e3ce8c6d76fccc6d60c5cc63a11c1c6208537c61d720cc60d5eadc5dd3577c5c537f8c5aecc9bc5a10eb9c56dc0c7c559cacbc53d8c08c5211d98c4ffdb04c4f818f7c4e010bdc48c5bd7c41a36d8c4117ec3c3d08adcc3cc50d2c38d12ce
  | 6, 17 => 0xd94d0915d94700ddd8faa5b2d8eb9d66d8cbd31fd8a89942d88e7128d8536ba0d7c2ee4fd7706210d733c09ad6b34f7ad6287913d6169a2bd57680fad553c822d420e3e7d41860b9d40006c2d3d29e6ad3cbb645d3ae3228d3ad4e58d3a4204ed3922140d38d051ed37cf448d37ae575d2d58148d2aab521d29fc851d24f51aad20ac5e0d1e35a86d18640c2d17462e7d1097e9cd0ff53e2d0fd9281d0d157b6d0a61bdcd08351f3d06145d8d0515167d00292edcffd0b6dcffb2ec6cff923f1cfdc64d0cfa8b546cf7af00acf785167cf4d643bcf46d03bcf3b839ecf37c7dfcf054fc3ceca8ad7ce291258cddcbfbfcda75362cd7ea5d3cd6970b2cd6708c2
  | 6, 18 => 0xe32707bae30d902ee3075879e2d48ce6e25ccc7ce2354b11e232d1c0e22ade9be225bb8fe21b08ede1f189e4e1e8a0f2e1be5abce18695f3e15947abe0eb83bbe030e0aee01420bde0016ad1dfe418d6df4a1c8cdf1ea0d6df0f9110dee43b32deaec489de82adfede5a4849de1cd909de069c6dddfd62dfddf432acddccbb59dda32940dd610e79dd60eb97dd53887add38391bdcfdfee0dcf34483dcdb3feadc8d77f3dc4d143edbed0874dbdb78dedbb410f6dba184cbdb97fcc7db8c6b62db657eb1db414ac4db29c1d5daf79778daefcb4edaccf9beda87dbb5da6eeecbda36196eda09dab5d9f61036d9df6eb4d98186fad9807c73d975ad84d9568233
  | 6, 19 => 0xef1eb05aef1d5d0def0a9c04eef2025feea96a11ee305f10ee075b1fee03d179edcc9347ed698ceeed6437e8ed54e805ed08d471ecbb009bec849a59ec224d2aebd5d86feb9faf35eb9f4f6aeb8cedf9eb6f8da8eb1a927dea95a7b2ea5989c6ea4fba2ae9e52e42e9c36439e9c0510ee9a8a9b5e9a5ab94e9475e4de919ed6ee8eb3cb1e8d00f99e8c96761e8ba681ce8b97ee0e8b56b6be88e90bce85f04a5e8457dafe7c0ce8ce78f0dd4e76951fee6bd360de6a641a4e66bcf2be6506356e645f105e6135f1ee610f9a2e5fb03b0e5f786cae5efe1c4e5963330e5553b68e54bdee2e4ae2a13e45d2a7fe42db610e41a4f2ae418dcaae406db61e39f6915
  | 6, 20 => 0xfa1933f9fa1139a2f9be67b3f99d597df975dc0cf906e46df905b447f8ff8670f8fa985bf8c3769ef885d502f87fd4adf7cc09e0f7c3c2e9f78ba577f753d51ff74823d5f725c01ff71d06d6f7196e11f6ddd4a8f6dc9948f6d951c1f6891439f6062c82f5f2c7b9f5ee6ab5f5d4d24af5899a35f4fbf238f4c6adedf49a530af42ca7bff40445d8f3f81f52f3c39fa4f39f7558f39f0860f386ff35f379b7baf365579cf336fe24f30eb42cf2f1a6adf29e0ac4f27d00e0f237a8edf2015edef1f97541f1f0aaeff1ebed43f1e63184f1dc9d60f1c9d71cf1c8b647f1be3ba7f18f7146f174442ef14d1ceff14b846ff0b9db06f0aecf5ff058d161efb05c7b
  | 6, 21 => 0xffe5ed26ff5c4f38ff0488a2ff034658fe84a9ecfe52269afe438c4cfe2abab7fdf660c8fda9f5a5fd9febcffd6ebdc5fd5bd2cbfcfb5a7dfccec7c2fc68e0b6fc55c88dfc495cb3fbcfd930fbce529ffb87bd84fb78f6cefb6b3818fb49219dfb2154dffb0f75cefae8a7acfabc845ffa629f43fa4df55efa30de8bfa2bc86f
  | 7, 0 => 0x1c8c6d131bd883b61bb76bd81af698e819e066be19ba1ec419756bba18c9ab1717fa5bd417ed45a317e3da93175bcd9e1720d1bf16cbddfb167dd838160fcc4615f49f2e158fceae14bc681a14abc54612a80b8812a2c9fe12550207117b9b0a11517b4b112d08c50fdb77810f49110e0f37dd2f0f1082c50dff79080d2f80320d066b980ca19b180bde243f0ba2fd1609e86dfb09dfeacd09bd6021097385df094cab3008df91c3084d284806fa6a96069e79f606779f470639a976062b20790612cec7060909e405eddccc05427a1e0514ee4f049d523e0447b54c03eda5ec03a449d30352024a0349ac3002a510990257c965023c9c4d0144182d008b727d
  | 7, 1 => 0x3815205b37bdd50337ba676537397a4e36b08dcd369b9063365ed8e43654b14c3645a9003602a4dc35fb084335d42d9435ad773a3587aec6342dd78033e95c0132dabc3132cc106d32b0e355321432e1315a125c315275c3312b9b143111e8b030e710b830d6ffe23059e93d30521c54302f8ce22ffa94c52f60ded22f3d66202ece6e812eaeba5f2e6961b52db05b7e2d7d106b2d532f8b2d2846762d183feb2ca0dbd52c267a9e2b3f99ab2ac37c4c2a8e380129cbcfec2966ff6c29116a5128fe883828b930c1282fd1562823b51a27ff330127f7ce23243e54b4242e517f241a322623941d5b2318160b21bbc3782194e8c9212ac2e41facb8561f1124c8
  | 7, 2 => 0x54bf01675494817d547fcbb95406ddd253e95e6253e31fd3539d73c7532edde4530390905224739151eabfb351dc9fc351d3815550d3c35450cb25784fd121974f45f8dd4f36a8fa4eccc6904e7a1c6b4c7768a74b8a6aaa4b82ce114b5bf3624b0f74944ae581bd49692ff5494c888f49425546489a59ed47971c9c46266215460f770545e89c56456c5a9345512d7b44e9196e443e8d7143aa6ef042b403ca41596a6a413b5f0540f974af40c3c81340a89afb407063f94058deb63ff40e363f84ea353f42ac8c3f144ed93e98d2273e8882fa3d6e2c573d1f024d3c699caa3c62f9e53c4a71d63b576e793b28c1d23afeaca03adc66a73aad9414384fac78
  | 7, 3 => 0x7857196b77af344e759fbe6d752a9aed74b7e80b7436c2fc73d4318673740099735d5bff7353b39b726164867234d19e71ef27c971d89de471c84d1a71bd70cc719924807167d63b70aa25dc7047c66a6eb024076dfce96c6d0c0ef76cee0d7a6ce534486ce0611a6ce020e06c9685eb6b4aab856a9a7a28697534116779fa3d67243b1366e558d1662cdfd16451e801643bcb12638da07f638866ec637a6c02626ee82d6199633c60e5074d60d0de4360b4f629604660c65f8491825f507eba5e850c2e5cd99eb85cb65ad25b7628385af420615ad8f3495ac8c95f5929e4ca59285e3958da824558a11c4f58808c99583c4bcf58310c3855d9e04754ce0150
  | 7, 4 => 0x9929642998fa57c198e7d3eb98cdbe3e98c5d9dc97945ce79774e46f96c12d4b96ac9161964cb5f7963188df958f6af2951c7dbf94891ce493eaa56c93e75aab92f7893492ce85cf928010ea920c23b390824f63903964ed8f977ff88f21860d8ebfa1028e7b60388d9cd6c78bf6bb2a8aafbc5e8a37eba78a2872cb8a25308789bd03a789202c7387659d58870a39e186e30040853d32d1843d23988387b1bc837dbab6826826e8820e193782035668819f81f9819395d9816ad549804e88cc7f3856a27df55b907dd631057cf4cfdc7cb1d1a97c8fff5c7c7d61477c3a39737b34c34d7b0c15be7b00d6f17ad601e67a2ae74279baf373794e7baa7946e4da
  | 7, 5 => 0xb98a0a69b817ab25b7f960b1b73e4428b6cca5e6b656a56fb6522288b587319eb56b9880b4d26842b4b73b2ab469ededb37837a0b3515cf1b317d927b2ce1606b1c4b535b0b497b9afab1719ae962dd4ae223ad8ad1d1118ad1c22b5ad01e400acaba055ac662464ac3f49b5ab05233caa738359aa585641aa0e7879a91e7c5ba892be35a8640d78a848e060a82e3c32a8076183a7be4e76a58c2fe5a568b28ba530e5ada50cf6aaa4f920a9a4ddf391a426fadaa413b06aa3f167cea3a686d7a37fac28a30461a0a16a22aba145a79aa0b0688b9fa9b1759dabbec89da04c4f9d85706a9d84e4199c21b0549bc5e5059b0231099adb565a9a099c70994ca46b
  | 7, 6 => 0xdc175a6adbed0874dbe19e49db51547dda8bdfaeda56ce15d8de0600d8bda17ad7662388d6a58d96d6825908d628af5ad4fed372d4ab1eebd491179fd42c471fd3ae3228d3975d0cd34df61bd344bad9d2e049c2d2ad1fe8d134b39dd0d157b6d08351f3cfd813ffcfc0bdb8cf99e309cf937a5acf73437fcf423319cf0cd2a7cef53eedced404c9cdb0a6fcccafed12cc6d2730cc0856b0cb5b9228ca851d4cca55b684c9c5acbcc8a932b8c8a5e75ac70e3ce8c70858adc6d3dccdc660f9f5c5bbd83fc5a0ab27c48a553dc400a038c2e989f0c1e0c77ec1d923f7c0d914bec095c867c066cd23be2f86ffbdcaf761bdc0bc7ebd5bebfeb9e02942b9c6c625
  | 7, 7 => 0xfe6d716efd31b98dfc9b85adfc4d7feafc1c99c2fbc9b57dfb710033fb2154dffb1f86a4faa79ad1fa8c0fccf93e1e1ff8333900f7ce6880f763b84bf75095aff72122fdf71d06d6f6af1dfef6a54d38f69f542df365579cf2ee13aef14d5bc6f004eaafefb05c7befae6121ee27fc4eee03d179ed387f54ed2fdec6ed1d4acbeccb0e46eba23452eb7fc965eaf55d81ea5d9077ea4fba2aea312f18e9fccae0e990f4f1e96d180ee874b84be78a70b2e7827e65e6bc1dcde5926511e57737f9e5543860e4de95fbe366e958e34654cee1ccd6d3df3c9290df2a736fdf1b7ab2df0f4657df0398c0dee86ba8de5a4849de30f886dcbcbfbbdc9e6a1edc466ec9
  | 7, 8 => 0xffba396cff78601fff34a24c
  | 8, 0 => 0xec19ac9cdb303c9fcec1e1d5cb56f506bcaa8a54983672413b576e792c66de4128b59dc20bf0396e058847cc05616d1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xce7a4f1f09849
  | 5, 0 => 0x1310016f780875fe2b0ebe800200e811082b74438541c270321e0233ba4ce2b7830c3a060e83498541d0a9faa02a8d0003477399f7021a17dce2b0c01c04ea0402c3e15180214d01
  | 5, 1 => 0x74a161202410800a027a3c59020819d840108442e1a0110072050303401ecf87c8adce0306024300b803946889808aa09051a39454061839c1a85040713c080412492f37381dfc30
  | 5, 2 => 0x1a00057065b81856ef1a08010e6788300a197a0202f0924870221c753cd6e430a11072141001856eb5a2793c4676880180603972142b060303ae47a88e19070b8e4ce1c18330388a
  | 5, 3 => 0x4120aec150e988f51d02c00170b8610a34060c1c8f2013f1ee140441860e801060521d1507410f6042a02e061cc22170d
  | 6, 0 => 0x228158a1d06075a40237908f805398700aba05aa0e0b800074d806330448079139383c080b970180303028025c2e020000031a81687d0e19c04620e838da1e0e80892730a800da4a
  | 6, 1 => 0xe89ce6005b09c00b61388ce299060004e270c818c0790e09c3a1c15938040215008067d5f0b01e8c081f05417388098e2a000acfa2b20178040700018d40127139a0052f9cc3073
  | 6, 2 => 0x44b554a7c3e0002a6d011f83a020f20ca2950302d6c020002c3a03008e40a020280c04bb3eb0904010e80150061f8004e1d011a43a07300e846474187418b215aa4001501014042a
  | 6, 3 => 0x4978308a2d80800a905809b00510000b0660100400273f1887415399a404270f1f02a58519bc0456010a868202485c00874b9080c5215820625c0100cda8d089cd3a156d0a04c00
  | 6, 4 => 0x1d000e604381440a013eb3c041c0287000050a87004000e1718206010143002271b4da8e0108c4c0800840000200899ae566f820da73341f4d0020e808381c03288101d2400456a3
  | 6, 5 => 0x13004826e39814e61c410184e0503b180008040bc1806500203c06289b4041c02818040101104a6aa140202c01270e9720c150c00e0b00a199402030e1c0c01aaa4046b05938b801
  | 6, 6 => 0x38060faa74f85c180b0122cc819530086ce2498040a0000081149e158180405399f0fa7d3aae4102b530717cc131174467f6b0602a5a03814887c2980456082e0181001258a8101e
  | 6, 7 => 0xe8401d6281c04a026a240402011b4380b11814e089038000c1d2507894020c980060057078b800028202a39159cc4c5f1981804481501ce2420d870686d2e12c3c06060a80291
  | 6, 8 => 0x2aa40a2d049717ca00101800814e0a82a7303968002a0b804000001094007936815526b5482d02ba02874d4020381800a5330240a010f1b4103052040b8791501c042701809685c
  | 6, 9 => 0x4f1600e15150080a026497c00b300014006d21830fa1c011087e672e000b805300a8ca002181c2e0515854300138018301d030302ebb3e8180c005f84888263502cda6d389dce6c7
  | 6, 10 => 0xc1acb8000100804060305d14b10e05ce4130e0054a09039c1ba075e9603c2e15080be830e808162b0c30056265d8042c5f0b814be395938c0605601c0d25c22aac04080001c0470
  | 6, 11 => 0x158600e07008011e7b11b380a1e340194664548a8382a11808c427008180ecb131fc3ca201120126b02a8c22061401946750000400051300c181e0098400285fb2868740397cbe34
  | 6, 12 => 0x100cda025a079b6700d0000249031043a170811d48232e1b418020bae4e4b90300838020293c561d2e0083c0513800da0603a795ebc04a70560201adc0c8b0002cda680e8812c80
  | 6, 13 => 0x3e0a00c2a130a438060115c0c151502c3ca627188005d06138fe060326006bc008989c3d118005453318099428039717c4b291b804002f800202a101c1581d2e064e602011855a4e
  | 6, 14 => 0x280d050700492804dd019cce645018ac300b100a82e2a01814de26030082e5f048d80c005400040b82b870460903018be0602880e04e00274561e0e0009c80408d00c70002f5bc02
  | 6, 15 => 0x182420c00e0084c34080216c550116ca05f0497c38795c0300c591d1403a1c030080018029e42e1e2f9f1807e380e41870513840a3a009f09402012c018366289c205e3ea30006a
  | 6, 16 => 0x2874f6052115c7e6701aa420650f070a4c738015745f2cb6802150301832065f89c4e020bb0830173b9383ac94a098721c118143a59001f00408040a97c06019b55205408041626
  | 6, 17 => 0x381cce66813870fa1e693040e922d93800101302438011436460c0010785637158140c050c0a80a1d2c0040c0a04b5000063d805921e0d01c16260017c0a02140c0060b010083a87
  | 6, 18 => 0x3000ea0813088121c2700804540001cb87d038740a01651f45600508059a1c608a4d60113014aa1d0a818f86d0605db805058e9a62705800040c008180c02001040c67272f45c1c
  | 6, 19 => 0x117cf8262b0704eb0000000c261500074d15b9f00cb74e8d0e0804d0004605130607c072913cf6055497cbe052a28cc8340a8006c2b6a8609c9e3e13938390005c067002820e02a
  | 6, 20 => 0x1581c0c080582000a95b8204e5d038e41250029856a3a0a8189c6503060101c04020100103124dc022385d481c6f824320039014167703019c4070e00800b82913c4c0100044b49b
  | 6, 21 => 0x48758e261505cfa060130802735e2400a010100854633f9f11000620317c025697cf000
  | 7, 0 => 0x120542a020101804020185436050f0000005010082400000a00c05090142a151406c00241a0c42a240300c00150a8145e1b1a0d06202188841c050007850050280c0a12108380028
  | 7, 1 => 0x1e07836340000062281d8004824018005e051d81402120006c3601018186415030a01c050100868091a00c0a310a8000402010d0621e01800002f028080a3b19000342f178480028
  | 7, 2 => 0x10c436000f0c476001d8242401028000a28030000a320a8002412000005012140bc3c3c0a8540000178000c3b010180a0000000040200058340214008040612014081e028780434
  | 7, 3 => 0xf000340202818003b028c8241a0f0843c0e0287812280907876151d8185028010f05006010c806210481434320489000091a084041e14090040200000500512014041e0106c1c32
  | 7, 4 => 0x24621e140000005000841c090f00476090d0f034241d8ec04000f0082432108a03c3c018f00c0504808641e000083402010240a05170083c021e0080a1a01008000602808503c
  | 7, 5 => 0x1402050d00c121b030841c2f1e0f00a1a000140a1e178140001008683405000005006000841c1e0f0a40c090a818420e028c80a28140001203028006406010c82a05048247834
  | 7, 6 => 0x140146215030f05e15010f00209000000402028480a1a10854040a000d012090d0c42a1e0301476051a0c43c2817800480902814500910838641b0282404320a80c12051a0c4781e
  | 7, 7 => 0x48540000010900c02048a03603010085e020d80800050481812050a818023b0100868241880c762f03014040010814362f01814420e0000c1c1b0a8544215070841c000900c0434
  | 7, 8 => 0xec0024
  | 8, 0 => 0x180c06030180c08030180c0603
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_250 roots_250 6 s ws hint
  | 1 => checkCutEntry dom_363 roots_363 5 s ws hint
  | 2 => checkCutEntry dom_462 roots_462 6 s ws hint
  | 3 => checkCutEntry dom_558 roots_558 8 s ws hint
  | 4 => checkCutEntry dom_616 roots_616 9 s ws hint
  | 5 => checkCutEntry dom_619 roots_619 6 s ws hint
  | 6 => checkCutEntry dom_624 roots_624 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_625 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_250 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_363 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_462 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_558 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_616 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_619 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_624 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_625 goalM u ys) : RunD dom_625 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_625 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 87 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 87 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 341 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 341 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144))) (range_split (range_split (range_split z6_168 z6_192) (range_split z6_216 z6_240)) (range_split (range_split z6_264 z6_288) (range_split z6_312 z6_336))))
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
private theorem z7_168 : ∀ i, 168 ≤ i → i < 180 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 168 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 180 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72)) (range_split (range_split z7_96 z7_120) (range_split z7_144 z7_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 20 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 20 0 = true)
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
def RootG (s : Nat) := ((roots_625.map (· &&& dom_625)).sublists.all
  (rootCheck dom_625 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_625 roots_625 goal_625 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_625

theorem low_625 : Lower dom_625 roots_625 goal_625 10 := S_625.noCircuit

def dom_626 : Nat := 0xffffffffffffffff
def goal_626 : Nat := 0x55d555d07fff7fc0
def roots_626 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_626 : Lower dom_626 roots_626 goal_626 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 0, 16)] (by decide +kernel) (by decide +kernel) low_625

def target (x : Fin 6 → Bool) : Bool := (6184944017252253632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_626.testBit r.val = true →
    roots_626.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_626.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_626, Avail mask256 roots_626 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_626 hfan 0 roots_626 roots_626 rfl hsup0
  set out := (execN C.gates roots_626).getD C.output 0
  have hout : out &&& dom_626 = goal_626 &&& dom_626 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_626.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_626 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_626 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_626).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_626)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_626).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_626 &&& mask256 = dom_626 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_626 = goal_626 &&& dom_626 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_626, hd63, hout]
  have hncT : ¬ IsConst dom_626 goal_626 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_626 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_626 roots_626 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_626, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_626 roots_626 0 roots_626 from rfl) hwsD
  have hL := low_626 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126737__k11_aux

theorem PEqualNP.Outside.V_meta_126737__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6184944017252253632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6184944017252253632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126737__k11_aux.upper, PEqualNP.Outside.V_meta_126737__k11_aux.lower⟩
