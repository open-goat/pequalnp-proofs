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
namespace PEqualNP.Outside.V_meta_126883__k11_aux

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

def dom_55 : Nat := 0x1100110000000000
def goal_55 : Nat := 0x1000010000000000
def roots_55 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_55
def pairsG : List (Nat × Nat) := [(44, 60), (56, 60), (56, 40), (44, 40)]
def r1sG : List Nat := [0x2c, 0x38, 0x38, 0x2c]
def r2sG : List Nat := [0x3c, 0x3c, 0x28, 0x28]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2c2c2c282828, 0x383838282828]
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xefaeaacd87e578ca29a857d1
  | 3, 0 => 0x87e578ca29a857d12651017c
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe234b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800000000000004000400000000000200020000000000000110000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_65 : Nat := 0x1111000000000000
def goal_65 : Nat := 0x1001000000000000
def roots_65 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_65
def pairsG : List (Nat × Nat) := [(52, 60), (56, 60), (56, 48), (52, 48)]
def r1sG : List Nat := [0x34, 0x38, 0x38, 0x34]
def r2sG : List Nat := [0x3c, 0x3c, 0x30, 0x30]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x343434303030, 0x383838303030]
def goalM : Nat := goal_65 &&& dom_65
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x570bc00a1355d27f047e3691
  | 3, 0 => 0x570bc00a3a09b078047e3691
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8242e2
  | 3, 0 => 0x82e4ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800000000000004040000000000000202000000000000011000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_65 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_65 == dom_65) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_65 goalM u ys) : RunD dom_65 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_65 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_65.map (· &&& dom_65)).sublists.all
  (rootCheck dom_65 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_65 roots_65 goal_65 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_65

theorem low_65 : Lower dom_65 roots_65 goal_65 4 := S_65.noCircuit

def dom_70 : Nat := 0x1111111100000000
def goal_70 : Nat := 0x1001010100000000
def roots_70 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_70 : Lower dom_70 roots_70 goal_70 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110000000000, 48, 56)] (by decide +kernel) (by decide +kernel) low_55

def dom_114 : Nat := 0x4400440000000000
def goal_114 : Nat := 0x4000040000000000
def roots_114 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_114
def pairsG : List (Nat × Nat) := [(46, 62), (58, 62), (58, 42), (46, 42)]
def r1sG : List Nat := [0x2e, 0x3a, 0x3a, 0x2e]
def r2sG : List Nat := [0x3e, 0x3e, 0x2a, 0x2a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2e2e2e2a2a2a, 0x3a3a3a2a2a2a]
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfffd416e86c54f16816988c1
  | 3, 0 => 0xfffd416e86c54f16209da093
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
  | 0 => 0x880000000000000100010000000000002000200000000000000440000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_114.map (· &&& dom_114)).sublists.all
  (rootCheck dom_114 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_114 roots_114 goal_114 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 4 := S_114.noCircuit

def dom_129 : Nat := 0x4444444400000000
def goal_129 : Nat := 0x4044044400000000
def roots_129 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_129 : Lower dom_129 roots_129 goal_129 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440000000000, 38, 46)] (by decide +kernel) (by decide +kernel) low_114

def dom_170 : Nat := 0x5050505000000000
def goal_170 : Nat := 0x5040004000000000
def roots_170 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_170
def pairsG : List (Nat × Nat) := [(44, 60), (52, 60), (36, 38), (52, 54), (46, 62), (46, 38), (36, 60), (36, 54), (52, 62), (44, 62), (44, 38), (52, 38), (46, 54), (46, 60), (36, 62), (44, 54)]
def r1sG : List Nat := [0x2c, 0x34, 0x24, 0x34, 0x2e, 0x2e, 0x24, 0x24, 0x34, 0x2c, 0x2c, 0x34, 0x2e, 0x2e, 0x24, 0x2c]
def r2sG : List Nat := [0x3c, 0x3c, 0x26, 0x36, 0x3e, 0x26, 0x3c, 0x36, 0x3e, 0x3e, 0x26, 0x26, 0x36, 0x3c, 0x3e, 0x36]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2e2e2e262626]
def goalM : Nat := goal_170 &&& dom_170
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
  | 0 => 0x90ab6313030cfcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3db6353dfbc2043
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_170 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_170 goalM u ys) : RunD dom_170 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_170 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_170.map (· &&& dom_170)).sublists.all
  (rootCheck dom_170 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_170 roots_170 goal_170 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_170

theorem low_170 : Lower dom_170 roots_170 goal_170 4 := S_170.noCircuit

def dom_195 : Nat := 0x5500550000000000
def goal_195 : Nat := 0x5000050000000000
def roots_195 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_195
def pairsG : List (Nat × Nat) := [(44, 60), (46, 62), (56, 60), (58, 62), (56, 40), (58, 42), (44, 40), (46, 42), (56, 62), (44, 62), (44, 42), (58, 60), (56, 42), (46, 60), (46, 40), (58, 40)]
def r1sG : List Nat := [0x2c, 0x2e, 0x38, 0x3a, 0x38, 0x3a, 0x2c, 0x2e, 0x38, 0x2c, 0x2c, 0x3a, 0x38, 0x2e, 0x2e, 0x3a]
def r2sG : List Nat := [0x3c, 0x3e, 0x3c, 0x3e, 0x28, 0x2a, 0x28, 0x2a, 0x3e, 0x3e, 0x2a, 0x3c, 0x2a, 0x3c, 0x28, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c282828, 0x2e2e2e282828, 0x383838282828]
def goalM : Nat := goal_195 &&& dom_195
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1e607bcd
  | 3, 0 => 0x4f900160099b0725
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
  | 0 => 0xaa0000000000000140014000000000002800280000000000000550000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x993c66c3993c66c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2b0f2b0fd4f0d4f0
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
  | 2, 0 => 0x79de9b01
  | 3, 0 => 0x79de9b014e4c4181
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
  | 0 => checkCutEntry dom_55 roots_55 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_195 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_195 == dom_195) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_195 goalM u ys) : RunD dom_195 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_195 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_195.map (· &&& dom_195)).sublists.all
  (rootCheck dom_195 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_195 roots_195 goal_195 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_195

theorem low_195 : Lower dom_195 roots_195 goal_195 4 := S_195.noCircuit

def dom_203 : Nat := 0x555500000000
def goal_203 : Nat := 0x54500000000
def roots_203 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_203
def pairsG : List (Nat × Nat) := [(36, 38), (36, 32), (44, 40), (46, 42), (46, 38), (44, 42), (44, 38), (36, 40), (36, 34), (46, 34), (44, 32), (46, 40), (36, 42), (44, 34), (46, 32)]
def r1sG : List Nat := [0x24, 0x24, 0x2c, 0x2e, 0x2e, 0x2c, 0x2c, 0x24, 0x24, 0x2e, 0x2c, 0x2e, 0x24, 0x2c, 0x2e]
def r2sG : List Nat := [0x26, 0x20, 0x28, 0x2a, 0x26, 0x2a, 0x26, 0x28, 0x22, 0x22, 0x20, 0x28, 0x2a, 0x22, 0x20]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x242424202020, 0x2c2c2c202020, 0x2e2e2e202020]
def goalM : Nat := goal_203 &&& dom_203
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x66820991
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x154000000000282800000000444400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1b9f3fffca18
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x62b0028b379
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_203 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_203 goalM u ys) : RunD dom_203 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_203 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_208 : Nat := 0x5555000000000000
def goal_208 : Nat := 0x5045000000000000
def roots_208 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_208 : Lower dom_208 roots_208 goal_208 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000000000000, 52, 54)] (by decide +kernel) (by decide +kernel) low_65

def dom_212 : Nat := 0x5555555500000000
def goal_212 : Nat := 0x5045054500000000
def roots_212 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_212 : Lower dom_212 roots_212 goal_212 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444400000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_70

def dom_213 : Nat := 0x5555555500000000
def goal_213 : Nat := 0x5045054500000000
def roots_213 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_213
def pairsG : List (Nat × Nat) := [(44, 60), (52, 60), (36, 38), (52, 54), (46, 62), (56, 60), (58, 62), (56, 40), (58, 50), (58, 42), (56, 48), (36, 32), (44, 40), (46, 42), (46, 38), (52, 48), (36, 60), (56, 62), (36, 54), (52, 62), (44, 62), (58, 54), (44, 42), (44, 38), (52, 38), (58, 60), (52, 50), (56, 42), (46, 54), (36, 40), (36, 34), (46, 60), (56, 50), (36, 48), (46, 34), (52, 32), (44, 32), (46, 40), (58, 34), (58, 48), (56, 32), (58, 40), (36, 62), (36, 42), (44, 54), (36, 50), (56, 54), (56, 34), (58, 38), (52, 40), (46, 50), (44, 34), (52, 34), (44, 48), (58, 32), (46, 32), (52, 42), (44, 50), (56, 38), (46, 48)]
def r1sG : List Nat := [0x2c, 0x34, 0x24, 0x34, 0x2e, 0x38, 0x3a, 0x38, 0x3a, 0x3a, 0x38, 0x24, 0x2c, 0x2e, 0x2e, 0x34, 0x24, 0x38, 0x24, 0x34, 0x2c, 0x3a, 0x2c, 0x2c, 0x34, 0x3a, 0x34, 0x38, 0x2e, 0x24, 0x24, 0x2e, 0x38, 0x24, 0x2e, 0x34, 0x2c, 0x2e, 0x3a, 0x3a, 0x38, 0x3a, 0x24, 0x24, 0x2c, 0x24, 0x38, 0x38, 0x3a, 0x34, 0x2e, 0x2c, 0x34, 0x2c, 0x3a, 0x2e, 0x34, 0x2c, 0x38, 0x2e]
def r2sG : List Nat := [0x3c, 0x3c, 0x26, 0x36, 0x3e, 0x3c, 0x3e, 0x28, 0x32, 0x2a, 0x30, 0x20, 0x28, 0x2a, 0x26, 0x30, 0x3c, 0x3e, 0x36, 0x3e, 0x3e, 0x36, 0x2a, 0x26, 0x26, 0x3c, 0x32, 0x2a, 0x36, 0x28, 0x22, 0x3c, 0x32, 0x30, 0x22, 0x20, 0x20, 0x28, 0x22, 0x30, 0x20, 0x28, 0x3e, 0x2a, 0x36, 0x32, 0x36, 0x22, 0x26, 0x28, 0x32, 0x22, 0x22, 0x30, 0x20, 0x20, 0x2a, 0x32, 0x26, 0x30]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x242424202020, 0x2c2c2c202020, 0x2e2e2e202020]
def goalM : Nat := goal_213 &&& dom_213
def NN : Nat → Nat
  | 2 => 1
  | 3 => 14
  | 4 => 79
  | 5 => 74
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9c295975
  | 3, 0 => 0xff1112b8eab3a21cd6f1be0ac1348b3ebc6eab5a81a059287c5e229b7445afda6dc130cc62a44099549baa244ad4cce941b4a06924522c67
  | 4, 0 => 0xc87526cac35bef9fc35291cbc16ee639bd278befbbc987eebae504c6b7dd412bb54eeddaafaad668adf2691ea6695f41a5d79c82a4b64a61a3fa4c02a3b6db58a1566fc59fc41f729c63b47097abacb1959e82d58e56b2ab8c6498218739e5aa803e5a287f3d54f17e4e8a837825e7677418747373075ccd72dc750e6eaabc096c422b326b5abde66a294e48656c5cf264a96a4c633379db60a225945d7c4c615d20606f56e2028556db485954a0ac024dbb1bd94962600e495d5e304924b5b8491bf4c94549f003450db3d9410382083c2f2fd439d9774d38eda68e35e5e2f32fe9c7562f4db4fe257c06b124572e452202edca164a2c8014334d8f02673757
  | 4, 1 => 0xfbfcefd3f10ffe95ed5fd6c7ea4accfae8857496e6a0c884e286fbd6e13998ced4eaa44dd3db4e75d1744822cec61866cd56a3a5cd3b06aecaaf1687
  | 5, 0 => 0xdfe1c9e5d6cf0ee6d5ef1610cd952432ccd2318cc965b844c3e3bc9bc35793a9c16ee639c155694abb4d5fc1b9567378b7e52647b14d7cf8adf76afcad72b743ad367b19a5d9f65da4ec31dda15b71a39e50ec8098128e969455249292627b208c44d5988b958af7873ee788863e3fea7825e7677761395672e176ec6af8ccef6957e08566e2e09864ae6c2a62e87df561c4b98360a727725d814e3f5568db7e5563d9a053f7b7d85047571d4ec98fc44e4d3e464c6a23a94962600e41ec5e6340d646a135edc80f357f6ae5345c01652b7b590b2997ad7927d154952643a8e22250a7f0161b305e1459d95814384f6d11e638460bdfa29808036b43048c7bb0
  | 5, 1 => 0xff4b6db3fdc74a15f67f79ebf48bf006ed40143ee9016eb7e8672168e7661c31e0f11fbde04eaea7
  | 6, 0 => 0xfc7debd2f46d9cd8ee67072ae04eaea7c9ed80c3b9567378a5def83b8ffa1bd5677434f35568db7e496a452a3ef7d6262997ad79217f3ab80e02bd9d
  | 7, 0 => 0x217f3ab8
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x1c32
  | 3, 0 => 0x9581cda1c137850cc060726103ce5650375838e574e365324e7610360920d840536101cce2433
  | 4, 0 => 0x75a615468a141494b142495d6954a1a4c9495e605489a54946153894698285495a546479a141454e3034995242461538b494e24249952c24
  | 4, 1 => 0x54a0814718305495a244481a6054949142499a549495a2484698389494d1424615282495a4054615308495a407461538c4018389395a4854
  | 4, 2 => 0x95624247da615468c143495f695430508146982c548185424958389460c142485a141495a509494c14248d838c4695283468e24149e56904
  | 4, 3 => 0x95a40f454c0c2468914146983054959549468d141489a54a461538a46152c246da30546982454698345469524046985514995282468b1414
  | 4, 4 => 0x1e6053695243481854e45490814798545494a142495a589460e3054615242461754e46952c34695481498c1424025687354b0814
  | 5, 0 => 0x8da615316591a549502654c092569854b501a549050069854c402568a1525615302595a54e2d40698549495a54a156554e302569530205406952c1402579a15006953034
  | 5, 1 => 0x95a549056469530159553050965695282502585a1525695308569854e316569538c502568e25256985495a6569525409552824961695154089a54c401854e31256953895
  | 5, 2 => 0x2554b090095a24549616954d65595302502568d150069854a495a4cc1565695245595a305096895a549595854e314095a2c54025305092571a305569538c05656954ca5
  | 5, 3 => 0x95a5d5394068c141495a615294081a615402554909256954cb595a54e295a54c141501a60c15256952c259554cc094095a3054964695294095a552469854c15406952814
  | 5, 4 => 0x95a60c154054c081401a6152d2579a545595a38c15656954c9501854c090085a541495a54909409553024
  | 6, 0 => 0x256954cc595a54c094095a54b402554c0900961695402568c15256953055025695292569854c595a54e316591a54c501a54c050069854c4025695310095a5494
  | 7, 0 => 0x95a54c4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa02000000000000140014000000000022a2a2a28000000044444444000000008080808000000000444444440000000080808080000000005550555000000000a8a0a8a000000001454145400000000282828280000000050005000000000000aaaaaa0000000001540154000000000002aaa800000000000550000000000
  | 1 => 0xaa808080000000015445544400000002a880808000000005505550500000000aa0a0000000000015401540000000002a802800000000005500000000000000a888a8880000000141554154000000028282828000000005050500000000000a0a000000000000141014100000000028202020000000005010501000000000
  | 2 => 0x2aaaaa80000000005555505000000000aaaaa020000000015554015400000002aaa8000000000005550555000000000aaa0a0a0000000015540000000000002aa22aa2000000005544444400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x11200080508800aaac103490d07011cc5c3e59a2267f08c502e49220635088400249000601073afd1b6ddf9caf33a3c1a65dd980f553efcb6f2f8fee441c3c10a2207e0553efcb6f2f8fee441c3c10a2207e0441c3c10a2207e0bbe3c3ef5ddf81f1122c0a650d880eaac3c36f0d57815aac103490d07011
  | 1 => 0xcc5c3e59a2267f0fffffffffffffff77bffdb6fff9fefeedd3f59af277f1441c3c10a2207e0eedd3f59af277f1eedd3f59af277f1441c3c10a2207e0aed12f492f07351bbe3c3ef5ddf81fbbe3c3ef5ddf81fbbe103c95d8f01b11200080508800aaac103490d07011884002490006010bbe3c3ef5ddf81f
  | 2 => 0xfffd3fd9ffaf7fbffffffffffffffffffffffffffffff553efcb6f2f8fee553c3c90f2a87eaffffffffffffffffffffffffffffff553c3c90f2a87eaeedd3f59af277f1cc5c3e59a2267f0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x400821b00730000400821b0073fffffff7dfeffdc71dfc455dfe635c401540011be405c8e203baa2019ca3000000082010023ffffbff7de4ff8cffffbff7de4ff8cbfeabff6c40bf80bfeabff6c40bf801020a2028403280ffffbff7de4ff8cefdf1df55a4cd0c5db8b7c69c07a841020a2028403280
  | 1 => 0x401540093bf407f9e20fbaaa5bbef30000400821b0073bfeafffee5bbff3a242483861b85731020e20aa5b32f30000400821b00730000400821b007371dfc45dfff637fefdf5dfd7bfcd7f401540093bf407f0005400923f007b0005400923f007b401540093bf407f401540093bf407f0000400821b0073
  | 2 => 0xb267ea3be7fb7fbe25748397bfc57fa247483963f857befdf5dfd7bfcd7fa247483963f857b5035e20bbff72ff401540093bf407f0005400923f007b71ffe65ffff73ff71dfc45dfff637f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x308080018400000820c0004105000208080008418000420a0002101000108000000018000000a000000400000018000000800000020000000
  | 1 => 0x90011000e120800011820c0048101002408000038418001420c000a10500050818002840400142000009106000488280018418000c20a0006103
  | 2 => 0x12004201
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 42 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 42 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 42 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 42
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
  | 2 => 2
  | 3 => 28
  | 4 => 161
  | 5 => 180
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xc6750f66a169dd9d
  | 3, 0 => 0xfbfcefd3fa5eb02cf6d86c15eff42644e03db2d7da93fd97d553796fd27b8ad6d1cd3a4ccc1ed38bc6750f66bd2c7e3fb2fd942998214c7695f3d295914afec58eafa4d58e19a6ef8c0a7a9d66fe1e056425b7135503b6ff495d5e3048667a17463c9de441d454533f1a854a045196e0
  | 4, 0 => 0x6425b71362a0446b61c4b98361c25fa86114266e610a326f5d53ea3158fbb3ad5563d9a0546cf5875458285252431954512b525d4f93e36f4ec98fc44e3a108e4ddacfc34a400388488aedef45c22d5644fae3a643cf61df4397c36843531aee3ef7d6263b74e4c2357f6ae534b4f38f315bd6a52fa7523b2efba6722df2f2412b7b590b2a450c132997ad7927d1549527cefaba25da7f8023f24f2e22a99a1a217f3ab820942d72205782f31fd9a65e1951f01b161b305e14c02456144c85ff12591ac3101bde040e9226810e872fb60e02bd9d0ccc70a50b3997980af75a4608d0bdec08af170c085cb13408036b430679b3c006652b9c059fd886048c7bb0
  | 4, 1 => 0xc9d43bb9c970c48dc6d2df32c6572f44c61ef3dec54927afc4db33ffc1ae5b74bf040f99bdb1b840bd797baebd2c7e3fb965efb9b9567378b954199db59bd87ab4109be0b14d7cf8ad367b19acfac1bbabf8291fabcd5b08a889f269a8860300a6359020a5d9f65da57b090ca569ecf6a4a3a965a2023e8da1fa4e05a027be899e50ec809ab620459a20225f98128e9696f4c2ea96d677ed914afec590a290e1901ae05f8ffa1bd58e5079ba8da4cdf18aa496ab88026d9e86b10c36863be60f844c256081bd9e8879b0310d78f0510d7844a54478238d8c76aff6f673049975728c62b670d7de4c702c3283701cf0e76d08d6056c34d63e6ac79d0e69dd2c44
  | 4, 2 => 0xfdc74a15fb0905b9f6d86c15f67f79ebf4d869b4f38e8f4ff1d0a619ee67072aecb002a7ec442e47eb19407ee9ed07c9e9e665c8e8672168e6ab951de52ad813e4a9f36fe4415c69e266b1b5e04eaea7dd3329dcd8bc7bcbd8254efbd6cf0ee6d5319d45d3838526d27b8ad6d205f384d0a4090acd952432ccd2318ccb9be494c9ed80c3
  | 5, 0 => 0x5182b7eb5090bb844ca2cfae4a8175eb49bc2a12499e5916496a452a487848c347804e1d477b603246699ff644bff9cd4269032a3ef7d6263cb7034d3c3431b23ba3d18f3b2a9e5e39f3bf1938bdd3e0376b23df36e940d23393ba30322d741831c4d00e3183ecea30aba0aa30a9e56527c2ed4225da7f802542a3ab22934827217f3ab820baeb082053016f1ccb89c719f687401652119c1549602814f2229d14ab966014a93c8514632ca413657ca60fe27afe0e02bd9d0d8ce92f0d409d470ccc70a50c321a430b71abac0acc94df0aab67480a8bb1bb088a0fd40839b9190747bcb206cb9bc30684d8800679b3c004965e930398c96d02dee785020588e6
  | 5, 1 => 0xb48c7e70b090647cae926736ace8c10dac2e39f9abf8291faabcf7aea877f1bba72a7ad3a5def83ba415d349a06148949f1208129cdbe2e39c215bcf9835f6fa98173cf59599e04294ef16e3945159dd90cb612d906df78d9031bb638ffa1bd58ef369698dc419f88d8834698cd6a4228cb03bd18ad971438a46ab2388bcf4b288026d9e8744250f852bcf6e84ecd061814c2cca7cd45da07b0dcee07accebbc76cd5b4e76aff6f674552e1b735bf25f72f55c1f72c6c4ad72b478fb70d7de4c702c32836d61db256bf9d4846bdc46f96bb834fc6afdade86a2e5026693980346934f7bf677434f363c3d43861a985175f78df045de17c0156c9e8a45679ec39
  | 5, 2 => 0xfe0553f9fdd72189fc860f99fc7debd2fb9b0cf8fb8056acf8c33308f794d1e0f625459df5f38339f5ece138f4e07f55f46d9cd8f2cd5debf1d88b35eedae2e2ee67072aeb4f3ebde9e665c8e974f40ae6b5c5f9e6a1f1f2e47a086ee28bfdb4e1417deae04f8183df8a0096df22755edb2c954ed97aba35d8d25944d7dbbf9fd79fbe61d5f876efd5bd8c3cd36ca4f2d25daab4d23eb555d205f384d1624774cc0b02a4ca615c7bca04acd8c9ed80c3c932f9afc57cb171c1a253eabd6068a8b954199db6aad9f7b50133ceb4bc5527
  | 6, 0 => 0xf5ece138d79fbe61d1624774ae926736ace8c10d9f1208127cd45da072f55c1f72b478fb63c3d4385f78df04487848c3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x6de
  | 3, 0 => 0x7c37157db4005db6db6de6ce41b41b6df81b7e079b
  | 4, 0 => 0x6c22136c72002c004745c3842c358760831569b6033c339b5967472405831905d009c0c35507110010c30106c70432c4
  | 4, 1 => 0x1d641c60f78300711b0d215b70139704e1055c85c321b01b21001b3830c30ca5d520e14c3df1036d81400400032023d0
  | 4, 2 => 0x186c36c36c33431c381b0d524e09c6431404410c070570f3d4
  | 5, 0 => 0xdc1443030804c02081050456000c209154238e3016c04d81800c21423c14450150c12400531070470033c100111b0c2
  | 5, 1 => 0x15c0000011411420c71430c10c51010d53800471440421030c10052056db00509800200300f3053ce0870851450180c1
  | 5, 2 => 0x6c30c54400c514b0000c10d50096c15804420880c315b1000010000490c059608100100115c70e
  | 6, 0 => 0x1045140005041
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_70 roots_70 5 s ws hint
  | 1 => checkCutEntry dom_129 roots_129 5 s ws hint
  | 2 => checkCutEntry dom_170 roots_170 4 s ws hint
  | 3 => checkCutEntry dom_195 roots_195 4 s ws hint
  | 4 => checkCutEntry dom_203 roots_203 4 s ws hint
  | 5 => checkCutEntry dom_208 roots_208 5 s ws hint
  | 6 => checkCutEntry dom_212 roots_212 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_213 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_70 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_129 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_170 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_208 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_213 goalM u ys) : RunD dom_213 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_213 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 14 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 79 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 79 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 74 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 74 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
def RootG (s : Nat) := ((roots_213.map (· &&& dom_213)).sublists.all
  (rootCheck dom_213 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_213 roots_213 goal_213 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_213

theorem low_213 : Lower dom_213 roots_213 goal_213 8 := S_213.noCircuit

def dom_284 : Nat := 0xa0a0a0a000000000
def goal_284 : Nat := 0xa080008000000000
def roots_284 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_284
def pairsG : List (Nat × Nat) := [(53, 55), (47, 63), (37, 39), (45, 61), (53, 61), (47, 39), (37, 55), (53, 63), (45, 63), (37, 61), (47, 61), (47, 55), (53, 39), (45, 39), (37, 63), (45, 55)]
def r1sG : List Nat := [0x35, 0x2f, 0x25, 0x2d, 0x35, 0x2f, 0x25, 0x35, 0x2d, 0x25, 0x2f, 0x2f, 0x35, 0x2d, 0x25, 0x2d]
def r2sG : List Nat := [0x37, 0x3f, 0x27, 0x3d, 0x3d, 0x27, 0x37, 0x3f, 0x3f, 0x3d, 0x3d, 0x37, 0x27, 0x27, 0x3f, 0x37]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2f2f2f272727]
def goalM : Nat := goal_284 &&& dom_284
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x77f1af025ceb7e43
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000000000000a000a0000000000080808080000000002020202000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1091ad2a0c22f3dd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfdb479af9e70618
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_284 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_284 goalM u ys) : RunD dom_284 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_284 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_284.map (· &&& dom_284)).sublists.all
  (rootCheck dom_284 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_284 roots_284 goal_284 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_284

theorem low_284 : Lower dom_284 roots_284 goal_284 4 := S_284.noCircuit

def dom_308 : Nat := 0xaaaaaaaa00000000
def goal_308 : Nat := 0xaa88088800000000
def roots_308 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_308 : Lower dom_308 roots_308 goal_308 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000, 43, 47)] (by decide +kernel) (by decide +kernel) low_284

def dom_332 : Nat := 0x300030000000000
def goal_332 : Nat := 0x200010000000000
def roots_332 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_332
def pairsG : List (Nat × Nat) := [(41, 57), (56, 57), (41, 40), (56, 40)]
def r1sG : List Nat := [0x29, 0x38, 0x29, 0x38]
def r2sG : List Nat := [0x39, 0x39, 0x28, 0x28]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x292929282828, 0x383838282828]
def goalM : Nat := goal_332 &&& dom_332
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfe9b210f602f985d1b675e41
  | 3, 0 => 0xfe9b210f7b96f69e602f985d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe2e0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000000020002000000000040004000000000000030000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_332 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_332 == dom_332) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_332 goalM u ys) : RunD dom_332 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_332 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_352 : Nat := 0x303030300000000
def goal_352 : Nat := 0x201010100000000
def roots_352 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_352 : Lower dom_352 roots_352 goal_352 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030000000000, 48, 56)] (by decide +kernel) (by decide +kernel) low_332

def dom_414 : Nat := 0x3300330000000000
def goal_414 : Nat := 0x3200010000000000
def roots_414 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_414 : Lower dom_414 roots_414 goal_414 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220000000000, 40, 41)] (by decide +kernel) (by decide +kernel) low_55

def dom_431 : Nat := 0x3333333300000000
def goal_431 : Nat := 0x3201010100000000
def roots_431 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_431 : Lower dom_431 roots_431 goal_431 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 32, 33)] (by decide +kernel) (by decide +kernel) low_70

def dom_482 : Nat := 0xcc00cc0000000000
def goal_482 : Nat := 0xc8000c0000000000
def roots_482 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_482 : Lower dom_482 roots_482 goal_482 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880000000000, 58, 59)] (by decide +kernel) (by decide +kernel) low_114

def dom_496 : Nat := 0xcccccccc00000000
def goal_496 : Nat := 0xc8cc0ccc00000000
def roots_496 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_496 : Lower dom_496 roots_496 goal_496 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888800000000, 58, 59)] (by decide +kernel) (by decide +kernel) low_129

def dom_532 : Nat := 0xf000f0000000000
def goal_532 : Nat := 0xa000d0000000000
def roots_532 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_532 : Lower dom_532 roots_532 goal_532 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c0000000000, 41, 43)] (by decide +kernel) (by decide +kernel) low_332

def dom_553 : Nat := 0xf0f0f0f00000000
def goal_553 : Nat := 0xa0d0d0d00000000
def roots_553 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_553 : Lower dom_553 roots_553 goal_553 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c00000000, 33, 35)] (by decide +kernel) (by decide +kernel) low_352

def dom_600 : Nat := 0xf0f0f0f000000000
def goal_600 : Nat := 0xf0c000c000000000
def roots_600 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_600
def pairsG : List (Nat × Nat) := [(44, 60), (52, 60), (36, 38), (52, 54), (53, 55), (46, 62), (47, 63), (37, 39), (45, 61), (53, 61), (47, 39), (46, 38), (36, 60), (37, 55), (36, 54), (53, 63), (52, 55), (45, 63), (52, 62), (46, 63), (44, 62), (44, 61), (52, 61), (37, 61), (36, 39), (37, 38), (44, 38), (47, 61), (45, 60), (53, 60), (52, 38), (46, 39), (53, 54), (47, 62), (47, 55), (46, 54), (53, 39), (46, 60), (45, 39), (47, 38), (52, 63), (44, 63), (36, 55), (37, 63), (36, 62), (36, 61), (46, 61), (37, 60), (45, 55), (44, 54), (37, 54), (53, 62), (46, 55), (45, 62), (52, 39), (44, 39), (45, 38), (53, 38), (47, 54), (47, 60), (36, 63), (44, 55), (37, 62), (45, 54)]
def r1sG : List Nat := [0x2c, 0x34, 0x24, 0x34, 0x35, 0x2e, 0x2f, 0x25, 0x2d, 0x35, 0x2f, 0x2e, 0x24, 0x25, 0x24, 0x35, 0x34, 0x2d, 0x34, 0x2e, 0x2c, 0x2c, 0x34, 0x25, 0x24, 0x25, 0x2c, 0x2f, 0x2d, 0x35, 0x34, 0x2e, 0x35, 0x2f, 0x2f, 0x2e, 0x35, 0x2e, 0x2d, 0x2f, 0x34, 0x2c, 0x24, 0x25, 0x24, 0x24, 0x2e, 0x25, 0x2d, 0x2c, 0x25, 0x35, 0x2e, 0x2d, 0x34, 0x2c, 0x2d, 0x35, 0x2f, 0x2f, 0x24, 0x2c, 0x25, 0x2d]
def r2sG : List Nat := [0x3c, 0x3c, 0x26, 0x36, 0x37, 0x3e, 0x3f, 0x27, 0x3d, 0x3d, 0x27, 0x26, 0x3c, 0x37, 0x36, 0x3f, 0x37, 0x3f, 0x3e, 0x3f, 0x3e, 0x3d, 0x3d, 0x3d, 0x27, 0x26, 0x26, 0x3d, 0x3c, 0x3c, 0x26, 0x27, 0x36, 0x3e, 0x37, 0x36, 0x27, 0x3c, 0x27, 0x26, 0x3f, 0x3f, 0x37, 0x3f, 0x3e, 0x3d, 0x3d, 0x3c, 0x37, 0x36, 0x36, 0x3e, 0x37, 0x3e, 0x27, 0x27, 0x26, 0x26, 0x36, 0x3c, 0x3f, 0x37, 0x3e, 0x36]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x2e2e2e262626, 0x2f2f2f262626, 0x2f2f2f272727]
def goalM : Nat := goal_600 &&& dom_600
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7cf61d5a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0000000000000f000f000000000003030303000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x24801116045821aadb342ee9c3a0d61f3efbf5177f7f39f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfc3fff2f38fff37b5828fb2238fe93630800e02038e01303
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
  | 3, 0 => 0x382ecbf0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_170 roots_170 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_600 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_170 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_600 goalM u ys) : RunD dom_600 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_600 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_600.map (· &&& dom_600)).sublists.all
  (rootCheck dom_600 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_600 roots_600 goal_600 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_600

theorem low_600 : Lower dom_600 roots_600 goal_600 4 := S_600.noCircuit

def dom_631 : Nat := 0xff0000000000
def goal_631 : Nat := 0xd0000000000
def roots_631 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_631
def pairsG : List (Nat × Nat) := [(41, 43), (41, 40), (47, 43), (44, 40), (46, 42), (46, 43), (44, 42), (41, 42), (45, 43), (46, 40), (45, 40), (47, 42), (44, 43), (45, 42), (47, 40)]
def r1sG : List Nat := [0x29, 0x29, 0x2f, 0x2c, 0x2e, 0x2e, 0x2c, 0x29, 0x2d, 0x2e, 0x2d, 0x2f, 0x2c, 0x2d, 0x2f]
def r2sG : List Nat := [0x2b, 0x28, 0x2b, 0x28, 0x2a, 0x2b, 0x2a, 0x2a, 0x2b, 0x28, 0x28, 0x2a, 0x2b, 0x2a, 0x28]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x292929282828, 0x2c2c2c282828, 0x2d2d2d282828]
def goalM : Nat := goal_631 &&& dom_631
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47cc91f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000cc0000000000aa0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fdf251a6d87
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1cfa9125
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_631 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_631 goalM u ys) : RunD dom_631 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_631 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_631.map (· &&& dom_631)).sublists.all
  (rootCheck dom_631 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_631 roots_631 goal_631 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_631

theorem low_631 : Lower dom_631 roots_631 goal_631 4 := S_631.noCircuit

def dom_640 : Nat := 0xff00ff0000000000
def goal_640 : Nat := 0xfa000d0000000000
def roots_640 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_640 : Lower dom_640 roots_640 goal_640 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc0000000000, 41, 43)] (by decide +kernel) (by decide +kernel) low_414

def dom_641 : Nat := 0xff00ff0000000000
def goal_641 : Nat := 0xfa000d0000000000
def roots_641 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_641
def pairsG : List (Nat × Nat) := [(44, 60), (58, 59), (41, 57), (46, 62), (41, 43), (56, 57), (56, 60), (47, 63), (58, 62), (45, 61), (41, 40), (56, 40), (47, 43), (58, 42), (44, 40), (46, 42), (58, 63), (56, 62), (56, 61), (41, 61), (45, 63), (46, 63), (44, 62), (44, 61), (41, 59), (56, 59), (46, 43), (44, 42), (47, 61), (45, 60), (58, 60), (47, 62), (47, 59), (56, 42), (58, 43), (41, 42), (58, 57), (45, 57), (46, 60), (45, 43), (46, 40), (45, 40), (47, 42), (58, 40), (44, 63), (56, 63), (41, 63), (46, 61), (45, 59), (56, 43), (58, 61), (41, 60), (46, 59), (45, 62), (44, 43), (44, 57), (47, 57), (45, 42), (47, 60), (47, 40), (41, 62), (44, 59), (46, 57)]
def r1sG : List Nat := [0x2c, 0x3a, 0x29, 0x2e, 0x29, 0x38, 0x38, 0x2f, 0x3a, 0x2d, 0x29, 0x38, 0x2f, 0x3a, 0x2c, 0x2e, 0x3a, 0x38, 0x38, 0x29, 0x2d, 0x2e, 0x2c, 0x2c, 0x29, 0x38, 0x2e, 0x2c, 0x2f, 0x2d, 0x3a, 0x2f, 0x2f, 0x38, 0x3a, 0x29, 0x3a, 0x2d, 0x2e, 0x2d, 0x2e, 0x2d, 0x2f, 0x3a, 0x2c, 0x38, 0x29, 0x2e, 0x2d, 0x38, 0x3a, 0x29, 0x2e, 0x2d, 0x2c, 0x2c, 0x2f, 0x2d, 0x2f, 0x2f, 0x29, 0x2c, 0x2e]
def r2sG : List Nat := [0x3c, 0x3b, 0x39, 0x3e, 0x2b, 0x39, 0x3c, 0x3f, 0x3e, 0x3d, 0x28, 0x28, 0x2b, 0x2a, 0x28, 0x2a, 0x3f, 0x3e, 0x3d, 0x3d, 0x3f, 0x3f, 0x3e, 0x3d, 0x3b, 0x3b, 0x2b, 0x2a, 0x3d, 0x3c, 0x3c, 0x3e, 0x3b, 0x2a, 0x2b, 0x2a, 0x39, 0x39, 0x3c, 0x2b, 0x28, 0x28, 0x2a, 0x28, 0x3f, 0x3f, 0x3f, 0x3d, 0x3b, 0x2b, 0x3d, 0x3c, 0x3b, 0x3e, 0x2b, 0x39, 0x39, 0x2a, 0x3c, 0x28, 0x3e, 0x3b, 0x39]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x292929282828, 0x2c2c2c282828, 0x2d2d2d282828]
def goalM : Nat := goal_641 &&& dom_641
def NN : Nat → Nat
  | 2 => 1
  | 3 => 9
  | 4 => 146
  | 5 => 209
  | 6 => 37
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x60b9cbd6
  | 3, 0 => 0xf5a1f199cb53af02c89993cfbaeae18d9d429f17943662c85c5b6a395670c4dc3a804a0a
  | 4, 0 => 0x6b151c396ab70d1d69fb411868eef415672855f7600b23ec5c096f615bc53d9d598c0c9a5892ae6256a7b6de55dc52e75577d8e7553d4a91550219e652b94da252b051da48a52629461d72ac43c61c7940f6a81c3fbd88123fb048903f4533173b34339939c1a77636dbf18c362f321535353060342085b73342902433305cb03326dbc2330a03e4329a2363314285b33079ffe83061c84f304b74172feaccdc2fb3d8fe2c8aec922bb7e3c42a210f432905690928f272da2896a6f32766c8fc2681141925018dc922178fa11f61c1ba1f2073941d2721571977d9e2180c10041798af2216bdbeaf155a2f2312d2c3390ab50bda08490b19024bca4f01611099
  | 4, 1 => 0xe6e40fece6cfa048e65953f5e60c3dafe44a5eaee40b35dedef8b370dde5b22adddac2afd40f745dd265be8ed22bacd7d16d0a43ce875459ce17b8decdde531dc72fe328c1e0a9cdc0b0cbd6c04209c0bdcc761abd56b719b7b916b3b4e838ceb1233cafb0e2b1fcb0ad79ebaa7e2606a85bf03aa799d04aa6738538a1f702919b77eb3f986e0fc89804b7f696c387c59529504b9373574991fb7e698fbb662f8efeeb778e71acb98deb13848c1f66208b7c67178a2dca9b893c4edd864532d0857bbe8a856c10b983fe4fc881c60f6d8019a3227df7534b7df22e6e7bb698ab796e35037791568f7724c589759114f77309a90d7136246f7086da0b6be224fa
  | 4, 2 => 0xff1d72f3fc916c5ffc429b20f953b55af75245c7f5b3ba30f4c8ed45f4740353f3e77179f3aa3d1df30ce503f2329223f0e3c7c1ee5319abed63273eeb66c9f7eb230f04e9f94f1f
  | 5, 0 => 0x437fa42541ea1be440f8383b3e9eaca03d7fe71d38c61bc538464afb3802900837fd2fd4354f03bc33d6eacd32dbc5783271ba1c31fd6da5306029ce2fb01ac32f7601bb2eb6190e2cd4b3182ac5332e296bb58a29498974283dc7442766c8fc26aa4e4423a1f7f122fa060222f2c700229d402d22985a8822178fa121cfea382146b99920e7b1aa20a3a7b820729a18201969642001fcc71e8276771cc8a4e71ba9b29518e2aa6818b31f5b18a15c42184383f417736dfc16a80a05139ea75411a3b3cd111997d00f478d1a0edb17d10c6a9a5d0c53abe70c350c810b82d5df0b6b8abb0abde8180ab50bda08367c2e04d936310435f4880190a9d8010cf596
  | 5, 1 => 0x9630ec79930ee0e6916b57d4906e48b08f8893cd8f227c9789bd19c4893c4edd887fd425886b78d58827f34887aefe1d8759a4de83122cc482ce71d17fc61b7e7efca7387e9e2ac87e982d387e48a3f57d7f38767cae626e7a3ba2e0786cb53477334c8d759114f7757627f77489a9b473ab2cc9738a73f47309a90d711d12fb70821da16f11fda56e278bd56daafacb6d0b5ca26c8a91bb6c6cb2f56bb9bbb36b238266699375ae6865876866dcabe5661cb4af63a96b67614219d3604260205fb2443d5cc9a3ee5b339c255a6743f95a02ac5659f881e3598c0c9a556edce154d1527050aa06154ce509f64c313a884a2aeec3481f999f4500f655447187ce
  | 5, 2 => 0xe416dc9de0667239e05088f6e0149603df22b25ade9894abdc9ae733dc1128c1dbde6c7bda439100d9e75ae7d936e021d91a0cb4d8d116dcd7e765bfd7c64a00d7669ad8d75bab5dd695c4d0d55ff9d5d4cfba07d40e58e6d16d0a43d0f8bdccd0ddd0ccce7151e2cdd1041dcaedf2f1ca982587c8acef5dc798a18cc779b10bc75f3bcbc751eccbc6684163c11d411fc0b0cbd6c04209c0bfe92a11bf7068f5be9d1437bbce07c4badd66c6b9c2f26eb7055f18b6deffedb539a729b506f7e0b27f8bf6b139ff61ae69217cabc373caaa7e2606a8918ff4a84cb2cba3ff0eb4a3589ffaa11ab8f89ff46de69d8c4aae9a53a1f6996b45b598f24c9098046867
  | 5, 3 => 0xffb7eca9fe76ec7cf937ae76f6473bd3f555582af40edce9f34284bdef4cb284ee7689bbedac9334ebb696a9ea64b06fe9f408efe92f2abfe5e96821e4e7b2a5e4a3f7b2
  | 6, 0 => 0xd9957eb1d8a39b08d29af562ca79a67ac7f23a90c7216488bfe92a11ba9e29cdb9c2f26eb81dfce5a3ff0eb49fe1defb80da8d8c7c9315727c4f5a7f73bc8b8e6f11fda56d0b5ca26c8a91bb6bb9bbb3661cb4af63145e5c61e670165f9d9d5d53796a914a2aeec33e81df03381f954e20e7b1aa202b36f21b50d2e616498d95152a9b430ab50bda08c875c805eb830b0435f488
  | 7, 0 => 0x5f9d9d5d0435f488
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 32
  | 4 => 39
  | 5 => 39
  | 6 => 39
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x6092
  | 3, 0 => 0x1464913014488b30144d913014498b300788893014e88b300405893a2e9b8f4007ca093
  | 4, 0 => 0x125d29128020ba582500513c54a20098e8f0940125d1512801d1e202500516e505a00a2edd1e400e8f09028028b73651004e88e84a0088b0a09400e961e128028b63c5100516078a200b94613a4
  | 4, 1 => 0x1628c974801e3a3c25003a3e242a00a2e92034014561e228028ba4839004974242a00bb2560940144f14148028bc7479005174dcea0092e9109401728c4288028be3c61001e2a504a00b8e8f094
  | 4, 2 => 0xe9a1e12802a513c51005db9464a00a325b94401464c8588028c474d90060a278a20074b0589401728c174800f141215005160505a00b0e9209400c961e1280161e322500513c502a00a2e8f894
  | 4, 3 => 0xe939e128028c4741500513c405a007478b894014623a1480223a2a250051931dd200a545d1e4014623a2a8028c7749100512a505a00014480b301728ba168028d090910053a2e8f200a2f8f144
  | 4, 4 => 0x78a1012802ec98cb100242a504a00a325600401528c474802dd192e9005196e92200a2e8f1340144f1402802ed18a910060a311d2009ce8f09400b0f141280223a121500519f11d20074b0f894
  | 4, 5 => 0x145d1e0c8028ac48350058a290a2000144f1130090a090a802e4480e9003a3c244200b878a094009111412801e3a4825003a5c784a00a2e8f1140145d1e108028c47ce9005ca278a200b925d094
  | 4, 6 => 0x17223a128028c42a51005ca311d2007478a8940172894168029d13c51004574904a0074dcd8940145d37168028c47405003a5a784a0088e960940146748488016141625003a6c784a0074784864
  | 4, 7 => 0x145d2410802a3a3c25005da3254a00bd45d24401728ba6680289e284d005da324aa009c78a0940181d1e128028c17455005174dd2a0000e8f89300e8f090a8028ba602d003a66b04a0074785094
  | 4, 8 => 0x1461ba6e8028ba442d005188b05a00a2e948b400e96201280289e284500516278a200b901d1e401464242a945d2c3c3d403e74784a00a2e8a8b400e920910801b9e2825005c48504a00bb464a24
  | 4, 9 => 0x5da2b05a00c1768c94
  | 5, 0 => 0xb345d2c3ca028ba3c05273a58784a80a33a23a474b131e12a028c4585128ba587892d188e96095af45d2c36b4673a488d403a58784a5158911945bb45c2c3ca028ba587928ba5878d2d19d29d1e5
  | 5, 1 => 0xa2e8f1512a02e51747928c474b152d188b0f145a32633a58a028c974a5005182e9623a6eb0f09500e9215128028cc747928ac3c508280a325d154a2e961e00b45d1e2a5140517478825aa2e961e5
  | 5, 2 => 0xa2b121412a028b25879003a48242a5da339d1e501768c958945d243c556ed15878a280b8e8f09400e9222128028c9748928ce88e8f2dca2b0f145b945d263cb668ba485540513c54a25d74b12095
  | 5, 3 => 0xa339d1e2cb5e8ac3c5168ac3c58a2ba5878c095014642c488028ba582d2ed174dcf2ddb945d245a301d2c3cb45d2c48096fd192e962d190e96245a2e8f090ab4673a48256fd174b12280b145d244
  | 5, 4 => 0xbb4623a58b568ba58796e5174e0f2dca311d2c574b120908ae961e2a25405188e8aa5174911955b945d1e30ae961e362568ba58785a80a2e9a1e4a2e961e36b45d37586d5d3858784ad7a339d1e5
  | 5, 5 => 0xb3464ba58a028ce747928ba5894f2d188e8f155b345d2c48a028ac3c5128ce7478d2d174b0f09574b0f090aa024ba58251d2c3c504adca2e8f1b500e962412945fba587968ba6ab0f2d188e96285
  | 5, 6 => 0x144f1420945bac3c516e517478a2d174dd31e5014521528945d242a255d2c48784ad188e96165a325d2c3ca0273a3c252ed17478aad15878a125a2e962400b65d2c4825402c3c504a519cb0f145
  | 5, 7 => 0xa329d2c3cb82ed174796e5174e4f2dca2e921e5a325d2948b5e8ba3c556e59a2e92280b944f1440145222289728ba3c2568c97490aad17491109574b151e12a01d373c25005c74904a00b9464ba4
  | 5, 8 => 0xa2b0f1b28a028c57491005174dcda5192e960b50111d2c1294674474b168ba58905a80a311d2c4a325d2c46a028ac282d005174d8f25ca2e951e5a2e961e38b5a8ba58796ed192b122d186e961e5
  | 5, 9 => 0x145d1e14945eba58796eba58784adc74b0f09501728c474801d1e2a252ed174b0f2d9a2e95a4588e961e12b4561e2a515d2c3c243a80a2e8f154b945d1e38b45d386e7968ac3c505ad19ce8f1b5
  | 5, 10 => 0x14671e28803051747928ce74784ad9a2b12145b94623a3cb4561e2825403a3c242a009ce92094bb45d242aa0162428251eba58784a80a2e8f054a325d2c12ae97ac3c25405174cd625174b0f1d5
  | 5, 11 => 0xa2e9b9e12ae961e12094054a2e8f25774b0f09574b0f1612b4673a48796edca2e8f2d15890f145bb45d2444b45d373c5168ba587812d19ae961e592e962412ae96213c256cd19ce922d18901d2c5
  | 5, 12 => 0xbb4561e30b45d3754796e57a2e8f2dca2e8f165a2e9c1e2ab4623a58556e5192e922e0bb45d245a2e8f182ab4673a547940517ce8f25188e961b5a2b151e28b45d363c6d40516e78a200b9452144
  | 5, 13 => 0x517478d955
  | 6, 0 => 0x1464ba58945d2c3c51405174b1225174b0f155a2e961e36b45d38587968ba5878c280b945d1e40145d24449768ba589168ba6eb0f280a2e9215400e961e1294673a587968ba5898f280a2e961e4
  | 6, 1 => 0xa2e962412b768ba58796e5174b0f280a2e8f154a311d2c3ca028c474b128ba58911ad174b151e50145d373c802e51749128ba5890f280a339d1e4b345d2c48a028ac3c5128ba58784a8074b12094
  | 6, 2 => 0x57a2e961e5a2e961e2cb464ba589140519ce92200a2b12144
  | 7, 0 => 0xa2e96244a2e961e4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000f0000000000070007000000000005000f000000000005000d0000000000050005000000000003000300000000000000ff00000000000000fc00000000000000f000000000000000dd00000000000000cc00000000000000aa000000000000007700000000000000550000000000000033000000000000000f0000000000
  | 1 => 0x5500dd0000000000550055000000000055005000000000005500440000000000550000000000000054005400000000005000f0000000000050005000000000004400cc0000000000440044000000000033003300000000000f000f00000000000f000c00000000000f000000000000000d000d00000000000c000c0000000000
  | 2 => 0xcc00ff0000000000cc00fc0000000000cc00dd0000000000cc00cc0000000000cc00880000000000cc00000000000000c800c80000000000c400c40000000000c000cc0000000000c000c00000000000aa00ff0000000000aa00aa0000000000aa0000000000000088008800000000005500ff00000000005500f50000000000
  | 3 => 0xf400f40000000000f300f30000000000f000ff0000000000f000fc0000000000f000f30000000000f000f00000000000f000c00000000000f000000000000000dd00dd0000000000dd00cc0000000000dd00000000000000dc00dc0000000000d500d50000000000d000d00000000000cf00cc0000000000cd00cd0000000000
  | 4 => 0xfd00cc0000000000fc00fc0000000000fc00f00000000000fc00cc0000000000fc00a80000000000fc00000000000000fa00fa0000000000fa00f00000000000fa00c80000000000fa00000000000000f800f80000000000f500f50000000000f500f00000000000f500d50000000000f500550000000000f500000000000000
  | 5 => 0xff00fa0000000000ff00f80000000000ff00f00000000000ff00cc0000000000ff00c80000000000ff00c00000000000ff00aa0000000000ff00880000000000ff00550000000000ff00500000000000ff00440000000000ff00330000000000ff000c0000000000ff00030000000000ff00000000000000fe00fc0000000000
  | 6 => 0xff00fc0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x20108010021008284039a0790c3cb5d8807340f218796bb0006281642072962000c502c840e52c4402980280c3831d3ffcebf4defc6b4eeff197e1bcf0d289dfe32fc379e1a513b74255067383422668842a0ca1048441f2946a9b1181694e5f3a7d05bf18c3b8342450033830025974a95414ec230a9008400801080414
  | 1 => 0xdbad7aafbdcff3d7835ae5593b9fa5af06b5cab2773f4b5c016a9564627a96a000c502c840e52c5835265513387842f7f8cbf0de786944e0d091400ce0c0099a291aaba84363150052255110868429975b95515ef273a900e681e430f2d76000c502c840e52c40018a059081ca588003140b210394b10004081440012102
  | 2 => 0xfffbbffbfbf3ef3fbfd67fd7f3c7ce2f6ea4eaaee70f8c5cd148d55d421b18a1a08182ba0026304001020510004840a68842a0ca1048444d148d55d421b18a9a210a83284121113442150650824223ffcebf4defc6b4e9f2946a9b118169400000000000000003400100640004203fffffffffffffffeff7bff7fef7fbeb
  | 3 => 0xdfeb3febf9e3e717ffefdfaefffb7bf7ffcebf4defc6b4eeff197e1bcf0d289fff3afd37bf1ad3bbfc65f86f3c34a2668842a0ca1048440000000000000000dbad7aafbdcff3d7345ab55f589ee7a8003140b210394b16dd49d55dce1f18bdbad7aafbdcff3d7b74255067383422668b56abeb13dcf54d16ad57d627b9ea
  | 4 => 0x9a2d5aafac4f73d5bfd67fd7f3c7ce2f7facffafe78f9c5cd148d55d421b18a1e4a1d6be0226704001020510004840bffcebf4defc6b4eeff197e1bcf0d2899a210a832841211000000000000000037f8cbf0de786944eff7bff7fef7fbebdfef7feffdeff7d7b75af55f7b9fe7af06b5cab2773f4b58006281642072962
  | 5 => 0xffffffffffffffffbfdeffdffbdfefaf7fbdffbff7bfdf5cd16ad57d627b9ea9a2d5aafac4f73d5345ab55f589ee7a8f97b75ff98f9ffb0d062c17d20739e2c1ad72ac9dcfd2d7835ae5593b9fa5ae00b54ab2313d4b532ef7abe6bdf6f77000c502c840e52c44039a0790c3cb5d8003140b210394b16ff59ff5fcf1f38b
  | 6 => 0x6ff7bff7fef7fbeb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7a61f7e1e01f86d2e003ce82003b09052107c706007e080a420f8e0c00fc1014001e141001d80126002cc00001309052107c706007e080242048e0c00b010000000000000000029083e383003f040121024706005808004200840400101014001e141001d80028003c282003b0004000580000026000a420f8e0c00fc10
  | 1 => 0x3cd41f9dd885fab278a03d2ba10bb524a140020702100a49628044ae842a14928500081c084029258a0112ba10a8524a140020702100a494280040e042014924c4091d188562304880102a210a84226c645b838462732ebd30fbf0f00fc36c7a6097e1e01606d864400c40c00009952987c787807e092253048f0f00b012
  | 2 => 0x74e6ff1f1ee7fb34c9cdd23e3dcec669d39bfc7c7b9fecd3273748f8f73b19a60e6e10b0ee62334c0c5c0060dcc0629839b842c3b988cd1220740a8873a18824c4e91d18e763304081c00201cc06235ebffdf8fdeff5b61d7f0b517bd12b6c32be062277a054c814dc2141cc44248f3507e776217eac9e280f4ae842ed49
  | 3 => 0x2c59e895f1ff479376b3edc3c3fd3fb4f377fe77e7fffec966ef4cefcffb3d93859f681e1fe9f9250b3c103c3fc0f24a167820787f81e4942cf040f0ff03c97cf6ff9fdee7fbb6d9edd33fbdcec76da1cb820f1b980e5b67b74cfef73b1db3c50fe95d0e7db9250a1c10381cc07279f9ba5fc7b9d8df3a737f8f8f73fd9a
  | 4 => 0x6cffe99fffff67b6d9ffd33ffffecf6da1ef820f9ff81e5b67ff4cfffffb3db68ffe18beffe27b6d0f7c107cffc0f2fafff87afbff89fff5bdf071f3ff03efebffe1ebeffe27ffd6f7c1c7cffc0fbda3ff862fbff89ed9e2cff4af8ffefc92859e081e1fe079278b3fd2be3ffbf24f167fa57c7ff7e4942cf040f0ff03c9
  | 5 => 0xebffe1ebeffe27ffd7ffc3d7dffc4fffadef838f9ff81f7f7fff4ffffffb3ffebffe1ebeffe27ffd6f7c1c7cffc0fbfafff87afbff89fff5fff0f5f7ff13ffff7bfef7f7ffdfdfd6f7c1c7cffc0fbfbdefa3dfdffd1f7fdbdfb71f3ff4fefefffe9ffffff67fff6f7edc7cffd3fbfadef838f9ff81f7f7fff4ffffffb3ff
  | 6 => 0x77fff4ffffffb3ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840400061000001440800051010001041400041030000841400021030000840800021010000001400000040000000c0000002000000040000000
  | 1 => 0xe01480428052010013441400491050012440c000e10500028414000a10300028408000a1010002840000091050002040800061050001840c0006102
  | 2 => 0x8d01080d3408202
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
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def CN : Nat → Nat
  | 3 => 22
  | 4 => 279
  | 5 => 299
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf43b46f1f22b309ae96ae3bae2ebcc68db2a3b7ad22bacd7cbac9585c9e2eef8a2b752e696c387c58b6b0832802a957e6887d4025a66533a5912d4635293bd115125485b4a0d10b3368ca1f1340132b82998f95107ef6781
  | 4, 0 => 0x36903243363a1531348a44b932ce43ad32c354323274aaa931f59f732fed3ebf2fcfc9242fb01ac32e9feb2d2d182b502cd4b3182c5bacef2c44e6d62c1b0c112b328d9d2a3f724a29cc5cc52945fbf227e7954226aa4e4426559bc625e5f48825deacea245ff23f241ae68d23a1f7f12318d0f0230a531a22db46f022c6e4a021a0885e2112903a20e7b1aa2051785d202b36f21ec5c1641e8276771de0daed1d9bcf3b1ba9b2951ab50f621a5746e3198e9c9418e2aa68186d455d16a80a05152a9b4311ee2e0b111997d00eefac880edb17d10d6832ae0c53abe70bf6c21508f7556508df1273069eaabb05f1a3cc05960b6e0435f4880155be39001f9369
  | 4, 1 => 0x744a533d730057f7720fb2da6ff801a46f11fda56c8a91bb6c8140a569e35d3369aa5b6c699375ae6874309c66bae9be661cb4af649604e763145e5c620653905f9d9d5d5efdfd3d5ac363d25a6cf15e5a31a43f5867d84557ccd01857b59e4456a42269569b00db55d2568c5535cc70552904eb53e73be851e8917a50d8399a4ecb82d34ea9ed994e329e264c4b70964c313a884b67d6304a273d0349431a434941d998493e204f45cc5944451fcbed449d36af43fefe6f439da08442fb940f4237491d404f5b7a402b08883ff5c2763f84d3103f72deb33f2ef2ca3e8c687b3d7fe71d3d0f49953bb831cb3ad064d3394d5aff39426b8438c61bc5380d5129
  | 4, 2 => 0xa798e35da71339f8a6dec2b6a40ccefea3ff0eb4a3a224e2a32ab1f1a2aad691a11ab8f8a061ee5c9ff46de69e6cdc089c3b628d99f72d1c98391bf396f51f9296f4886096ebbafd96df97619562416e94aef552940c1e219374f9fe91e88ac390f56f708f34087a8eaa38f98bf695248b92d4468b6973718b1b81d38a76581e8a1dc1e389ce5569895e7f94885699fa8825482e87f495f786d713aa85f06c6e84b0ccd184028fe883dccfd0834f3e1783122cc482ce71d181f54fba8137479b80f5f97580c1e2907efca7387d7f38767d259f727cca37287c9315727c4f5a7f7bb921327a54fea77a42cb3e7a065925775b00d1772fb50476b15f0e75ed25d6
  | 4, 3 => 0xe6d11c46e64a9b08e5de00f3e4e7b2a5e4a3f7b2e44316f4e413b5a4e2183e48e0e3675fe05088f6dfcb83b6de79d599de5582a7db717f46db670f5cda64500dd8e94602d8646de0d7d66b55d7669ad8d75bab5dd5344f53d4d5ddd8d46f7ecbd44871eed1e812e1d0f8bdccd0bdbfdfce7151e2cbac9585cb68fb8fcb42a56fcaedf2f1ca79a67ac7f23a90c77b2bf1c75f3bcbc5b5779ec3fb670bc3dbd971c36dd2eec2342666c12392f3be17ebf1bd3f7f7bbc4c5330bb82f77ab9c2f26eb8abc494b881c102b7a654fcb6712431b5796aafb4b0c060b485d7bbb42f93fdb38cce75b202a9b0ae69217cad92514aaa2e6299a8e7a0efa8d720d2a87c5c4f
  | 4, 4 => 0xff054889fe91d4affe0d80b2fb5c16bbfaede34dfab66ef6f9d484ddf8d596f0f830f271f55ed5f1f3be10a4f3624abcf2caf551f218c612ef92cb0aec5d1845ebfa54b4ea64b06fea47dd45e9eda69fe954c1f2e81ab8b1e77b51f4
  | 5, 0 => 0x34fd2786344f23d7344a2523340b43dd32fb4ab732f384d132ce43ad32c3543232a164a8323ecfff307b1dcf2f93feff2de032ff2db9a85f2d98f6372c2748002a321a022941b6f02938acf22899b671282a2208275965e026bb273e26559bc6260d1c3c257a32ea251feb94242cd041241498322411f76922e975ea22c6e4a022b995a022364c48202b36f21ec793e51d9bcf3b1d9580e01ca2a8651c8b3bc81c84e9f41c5c2f9e1b50d2e6197c93a1184d10351735b09916498d9516450f9b1605d2a2152a9b43152225f01385a5ba12332c7611ee2e0b0fc5f8490b7e11190a0d90b608c875c806b7084805eb830b050cce6f04c590f501af8a42001f9369
  | 5, 1 => 0x6c8140a56c3a1c036ae71e6e6aaf35ef67d2433267a6df9c66efd8ee64c9ecdf64a46b1464301e9d63145e5c61e6701661532be06115b3ee60c8fd9a606f78906040df065f9d9d5d5e7a06405c749e6b5b873c3e5a77216d58ce60f2580d166355fb32335383950453796a91532e94e351f29f9b5100bbf250f3f1f14fa541f34f7685be4c4aee674bb921d34a20ea3645cc5944459accb04496d394447a36264479457642fac24041d1a8b640c9b21b402212ab3fff4b363e81df033dc9073a3d76fe7f3c9fd2693bb831cb3aef92953ace3b2939aae60939a8267839729c23381f954e380d512937c99f5337c5e4d63755d572370973e0366a45d036678b72
  | 5, 2 => 0xa2fb9e6ba1d88b4ba0743281a0689f2a9fe1defb9dcf8dee9d7d0c7e9d6048d79ca3c10a9c6f185399e987d899d60b8c99b817b1993064b3980085279691e9e996769753950fcf4d93a6722c93873e2393288ef79133e37d90ee53a48e3098ee8ddb6c028dd962f18dc3e0a28b6973718afba7d48a76581e89f42c7b87e1bf57862cdc0385b7f53e841b289283a57019834f3e17817c75fa812596b280da8d8c802d5dc3801adb4e7e5a6fd57ddbb2807dc428bb7c9315727c4f5a7f7a42cb3e7a070119795e98dd74b99ab274588593741ac83073bc8b8e72db16d172622de971b1366a718ce3787112238070c78c28702b27b36f8d5df26f6e0e846e40203e
  | 5, 3 => 0xd00e4bfccff15289cdf06779cdda0e1bcdc9d6becd4dd26dccc27933cc79cc55cbf1bd0bcbd68b7bcb68fb8fca79a67ac98f34aac94e300fc7f23a90c781cd15c7216488c68b2b3bc67aeae1c5d63668c4c38e1dc3cd303dc30429e2c2b838f9c2880fadc22dd80bc0c4d9eac07945f4c060c667c00c13e9be85c913be5573aebd587014bd4e18ebbc939c1dbb7880f1ba9e29cdb9e1af15b9b874eab8f1faa9b81dfce5b69b44fab641b3ebb612a7c1b5602ab8b45e4f74b343a70bb299228bb257d465b202a9b0b094fe7bb07cb638b05e8228aee11366ab4f5f73aad00ff3aacab247aaa817eda95de820a71339f8a6d67c36a660f64da5b49d37a5929798
  | 5, 4 => 0xfd572464f81bec2ff6abbf50f58c491cf4980d88f3811e66ecd300a9ec9b8c52ec19ac78ebf55986e9c96244e92b8977e88082b7e676e5a0e5e7b2abe5de00f3e3d321aae2c14db3dfb8f760def4a58ade4af92fde37107cdc423661dbee2c9ddbb78fbdda64500dd9ffd60dd9b9ce27d99f3abdd9957eb1d8e77b02d8a39b08d7fabe47d7e8af7ad7d66b55d78bdbfcd69845e4d63e12f8d5fbd1a9d4040480d29af562d251ff8ad1c3c94c
  | 6, 0 => 0xdc423661bd4e18ebb9e1af15aee1136699e987d864301e9d61532be0344f23d732f384d11605d2a2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x5505405951a000e1cc31e54054038e7cc
  | 4, 0 => 0xd2100880084416ce58c4c600031701604719854c3565420001c62c820309618f2876064831c020720884054d089007
  | 4, 1 => 0x9704d1c808039838668651714d00110618000600858c1cf4013d61c718c20705f1c420c59038005b31501504a617207
  | 4, 2 => 0x870cf20832020e1c60070066cd00730d09554a3ca1c740609520a58620e38a00255710845820f1831dd04c0c70881de
  | 4, 3 => 0x9504e4071c060601754d10f0000081c14180185c76000d519c6511c305030018700700621634830a2022010151c3387
  | 4, 4 => 0x61c008d30134008e08e21f58818d34c6c7
  | 5, 0 => 0x10011c30c20020060800031811080c20010071c65c808210f0430021015c00cd1cf1d80411801c30c12074064c3200
  | 5, 1 => 0x810d758d04c1810c80470000c518208a20018018800005b4400470463c02071c70472040c70435c719820000d0870c6
  | 5, 2 => 0x2082180031c34000c70c80022011830062060441c00400420c61830071c608840a0000831802083c04480801c81c8308
  | 5, 3 => 0x1030c70c12021c70c21060c71163400180820070c65810073031061c130001b0405880873010c0181207048200204204
  | 5, 4 => 0x60001c328204000309108704458c3081811c00db180007182200206188083007
  | 6, 0 => 0x430410c20420c2
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_195 roots_195 4 s ws hint
  | 1 => checkCutEntry dom_414 roots_414 5 s ws hint
  | 2 => checkCutEntry dom_482 roots_482 5 s ws hint
  | 3 => checkCutEntry dom_532 roots_532 5 s ws hint
  | 4 => checkCutEntry dom_631 roots_631 4 s ws hint
  | 5 => checkCutEntry dom_640 roots_640 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_641 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_414 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_482 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_532 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_631 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_640 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_641 goalM u ys) : RunD dom_641 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_641 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 146 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 146 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split (range_split z4_72 z4_96) (range_split z4_120 z4_144)))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 209 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 209 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 37 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 37 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_641.map (· &&& dom_641)).sublists.all
  (rootCheck dom_641 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_641 roots_641 goal_641 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_641

theorem low_641 : Lower dom_641 roots_641 goal_641 8 := S_641.noCircuit

def dom_649 : Nat := 0xffff00000000
def goal_649 : Nat := 0xdcd00000000
def roots_649 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_649 : Lower dom_649 roots_649 goal_649 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 32, 33)] (by decide +kernel) (by decide +kernel) low_203

def dom_650 : Nat := 0xffff00000000
def goal_650 : Nat := 0xdcd00000000
def roots_650 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_650
def pairsG : List (Nat × Nat) := [(36, 38), (33, 35), (41, 43), (37, 39), (47, 39), (41, 40), (47, 43), (36, 32), (44, 40), (46, 42), (33, 32), (46, 38), (33, 39), (33, 43), (36, 39), (46, 43), (37, 38), (44, 42), (33, 40), (44, 38), (41, 35), (46, 39), (33, 34), (41, 42), (37, 35), (36, 40), (36, 34), (45, 39), (45, 43), (46, 34), (37, 32), (44, 32), (46, 40), (47, 35), (45, 40), (47, 38), (41, 32), (47, 42), (36, 42), (41, 39), (33, 38), (36, 35), (33, 42), (44, 43), (37, 43), (44, 39), (45, 38), (45, 42), (46, 35), (41, 34), (37, 40), (45, 35), (44, 34), (37, 34), (47, 34), (45, 32), (47, 40), (46, 32), (36, 43), (37, 42), (41, 38), (44, 35), (45, 34), (47, 32)]
def r1sG : List Nat := [0x24, 0x21, 0x29, 0x25, 0x2f, 0x29, 0x2f, 0x24, 0x2c, 0x2e, 0x21, 0x2e, 0x21, 0x21, 0x24, 0x2e, 0x25, 0x2c, 0x21, 0x2c, 0x29, 0x2e, 0x21, 0x29, 0x25, 0x24, 0x24, 0x2d, 0x2d, 0x2e, 0x25, 0x2c, 0x2e, 0x2f, 0x2d, 0x2f, 0x29, 0x2f, 0x24, 0x29, 0x21, 0x24, 0x21, 0x2c, 0x25, 0x2c, 0x2d, 0x2d, 0x2e, 0x29, 0x25, 0x2d, 0x2c, 0x25, 0x2f, 0x2d, 0x2f, 0x2e, 0x24, 0x25, 0x29, 0x2c, 0x2d, 0x2f]
def r2sG : List Nat := [0x26, 0x23, 0x2b, 0x27, 0x27, 0x28, 0x2b, 0x20, 0x28, 0x2a, 0x20, 0x26, 0x27, 0x2b, 0x27, 0x2b, 0x26, 0x2a, 0x28, 0x26, 0x23, 0x27, 0x22, 0x2a, 0x23, 0x28, 0x22, 0x27, 0x2b, 0x22, 0x20, 0x20, 0x28, 0x23, 0x28, 0x26, 0x20, 0x2a, 0x2a, 0x27, 0x26, 0x23, 0x2a, 0x2b, 0x2b, 0x27, 0x26, 0x2a, 0x23, 0x22, 0x28, 0x23, 0x22, 0x22, 0x22, 0x20, 0x28, 0x20, 0x2b, 0x2a, 0x26, 0x23, 0x22, 0x20]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x212121202020, 0x242424202020, 0x252525202020]
def goalM : Nat := goal_650 &&& dom_650
def NN : Nat → Nat
  | 3 => 3
  | 4 => 20
  | 5 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdab742909f15e9f00a7581cb
  | 4, 0 => 0xeb37d48cd12fce34c34388f3bd5c6e06b2e05dd2aeb86af0a35467ae983ef54e94b064989457989e83221e976e91f08e6613d72f5efe869044f6803833f9f2eb3012963b21a1706919f1ec9312fd6d53
  | 5, 0 => 0xca58d9926613d72f4c0bd0d73fb602d2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xda73741040ca73
  | 4, 0 => 0xecb74ba974eb434e7514ba744b8754edb74eb724eb974b9764b7644e9714b9874eb534e7414ba754
  | 4, 1 => 0xb9704b7404b7654eb934
  | 5, 0 => 0xeb7540eb9740eb744eb9755
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff0000000000fefe00000000fafa00000000f0f000000000f00000000000eeee00000000ee0000000000cccc00000000cc0000000000aaaa000000005555000000003333000000001111000000000f0f0000000000ff00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf3dbe8bfb8ba8b74ffffffffffffffffffffffffffffffffeffdfa6fff2bcbd9e3d9e82fb82a8b50dbefd5bf79f5be7ed3cbc0bf38b08a748341002b20208a508341002b20208a50d9eed5be59d5347e26112a41a62acb817cbeffd4dfdf75af24102a40860a41811002059000d434260c2417404745748b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd049c651286a3647c7bffea3dfbfa5f34097b8a1939f85f100061880829581900000000000000007c7bffea3dfbfa5f0c009c601082a2447c7bffea3dfbfa5f0c009c601082a24424093a821930f05edbf6c57de6cf0fa183840015c20405a083840015c20405a0efff9e77f7d6a7e6f2fb639aed795c9b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xca58d9924f7cd6ef4c0bd0d7473db80b0f8d21b1
  | 5, 0 => 0xe82b4fe325adfc7a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x240
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_203 roots_203 4 s ws hint
  | 1 => checkCutEntry dom_631 roots_631 4 s ws hint
  | 2 => checkCutEntry dom_649 roots_649 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_650 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_631 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_649 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_650 goalM u ys) : RunD dom_650 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_650 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 20 0 = true)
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
def RootG (s : Nat) := ((roots_650.map (· &&& dom_650)).sublists.all
  (rootCheck dom_650 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_650 roots_650 goal_650 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_650

theorem low_650 : Lower dom_650 roots_650 goal_650 6 := S_650.noCircuit

def dom_657 : Nat := 0xffff000000000000
def goal_657 : Nat := 0xfacd000000000000
def roots_657 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_657 : Lower dom_657 roots_657 goal_657 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa000000000000, 48, 49)] (by decide +kernel) (by decide +kernel) low_208

def dom_662 : Nat := 0xffffffff00000000
def goal_662 : Nat := 0xfacd0dcd00000000
def roots_662 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_662 : Lower dom_662 roots_662 goal_662 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000, 32, 33)] (by decide +kernel) (by decide +kernel) low_213

def dom_663 : Nat := 0xffffffff00000000
def goal_663 : Nat := 0xfacd0dcd00000000
def roots_663 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_663
def pairsG : List (Nat × Nat) := [(44, 60), (52, 60), (58, 59), (36, 38), (33, 35), (41, 57), (52, 54), (53, 55), (46, 62), (49, 57), (41, 43), (56, 57), (56, 60), (49, 51), (47, 63), (58, 62), (37, 39), (45, 61), (53, 61), (47, 39), (41, 40), (56, 40), (47, 43), (58, 50), (58, 42), (49, 48), (56, 48), (36, 32), (44, 40), (46, 42), (33, 32), (46, 38), (52, 48), (36, 60), (58, 63), (56, 62), (37, 55), (33, 57), (33, 39), (36, 54), (56, 61), (41, 61), (33, 43), (53, 63), (52, 55), (45, 63), (49, 61), (52, 62), (46, 63), (44, 62), (33, 51), (44, 61), (49, 59), (49, 55), (41, 59), (52, 61), (56, 59), (37, 61), (36, 39), (58, 54), (46, 43), (37, 38), (44, 42), (33, 40), (44, 38), (47, 61), (49, 35), (45, 60), (53, 51), (53, 60), (52, 38), (41, 35), (46, 39), (33, 48), (58, 60), (58, 51), (33, 34), (53, 54), (52, 50), (47, 62), (47, 55), (47, 59), (56, 42), (46, 54), (58, 43), (41, 42), (37, 35), (36, 40), (58, 57), (45, 57), (53, 39), (49, 50), (36, 34), (46, 60), (53, 57), (45, 39), (45, 43), (56, 50), (36, 48), (46, 34), (37, 32), (52, 32), (44, 32), (46, 40), (47, 35), (58, 34), (45, 40), (58, 48), (47, 38), (49, 32), (41, 32), (53, 48), (56, 32), (47, 42), (58, 40), (52, 63), (44, 63), (36, 55), (33, 61), (37, 63), (36, 62), (33, 55), (36, 61), (56, 63), (33, 59), (49, 63), (41, 63), (36, 42)]
def r1sG : List Nat := [0x2c, 0x34, 0x3a, 0x24, 0x21, 0x29, 0x34, 0x35, 0x2e, 0x31, 0x29, 0x38, 0x38, 0x31, 0x2f, 0x3a, 0x25, 0x2d, 0x35, 0x2f, 0x29, 0x38, 0x2f, 0x3a, 0x3a, 0x31, 0x38, 0x24, 0x2c, 0x2e, 0x21, 0x2e, 0x34, 0x24, 0x3a, 0x38, 0x25, 0x21, 0x21, 0x24, 0x38, 0x29, 0x21, 0x35, 0x34, 0x2d, 0x31, 0x34, 0x2e, 0x2c, 0x21, 0x2c, 0x31, 0x31, 0x29, 0x34, 0x38, 0x25, 0x24, 0x3a, 0x2e, 0x25, 0x2c, 0x21, 0x2c, 0x2f, 0x31, 0x2d, 0x35, 0x35, 0x34, 0x29, 0x2e, 0x21, 0x3a, 0x3a, 0x21, 0x35, 0x34, 0x2f, 0x2f, 0x2f, 0x38, 0x2e, 0x3a, 0x29, 0x25, 0x24, 0x3a, 0x2d, 0x35, 0x31, 0x24, 0x2e, 0x35, 0x2d, 0x2d, 0x38, 0x24, 0x2e, 0x25, 0x34, 0x2c, 0x2e, 0x2f, 0x3a, 0x2d, 0x3a, 0x2f, 0x31, 0x29, 0x35, 0x38, 0x2f, 0x3a, 0x34, 0x2c, 0x24, 0x21, 0x25, 0x24, 0x21, 0x24, 0x38, 0x21, 0x31, 0x29, 0x24]
def r2sG : List Nat := [0x3c, 0x3c, 0x3b, 0x26, 0x23, 0x39, 0x36, 0x37, 0x3e, 0x39, 0x2b, 0x39, 0x3c, 0x33, 0x3f, 0x3e, 0x27, 0x3d, 0x3d, 0x27, 0x28, 0x28, 0x2b, 0x32, 0x2a, 0x30, 0x30, 0x20, 0x28, 0x2a, 0x20, 0x26, 0x30, 0x3c, 0x3f, 0x3e, 0x37, 0x39, 0x27, 0x36, 0x3d, 0x3d, 0x2b, 0x3f, 0x37, 0x3f, 0x3d, 0x3e, 0x3f, 0x3e, 0x33, 0x3d, 0x3b, 0x37, 0x3b, 0x3d, 0x3b, 0x3d, 0x27, 0x36, 0x2b, 0x26, 0x2a, 0x28, 0x26, 0x3d, 0x23, 0x3c, 0x33, 0x3c, 0x26, 0x23, 0x27, 0x30, 0x3c, 0x33, 0x22, 0x36, 0x32, 0x3e, 0x37, 0x3b, 0x2a, 0x36, 0x2b, 0x2a, 0x23, 0x28, 0x39, 0x39, 0x27, 0x32, 0x22, 0x3c, 0x39, 0x27, 0x2b, 0x32, 0x30, 0x22, 0x20, 0x20, 0x20, 0x28, 0x23, 0x22, 0x28, 0x30, 0x26, 0x20, 0x20, 0x30, 0x20, 0x2a, 0x28, 0x3f, 0x3f, 0x37, 0x3d, 0x3f, 0x3e, 0x37, 0x3d, 0x3f, 0x3b, 0x3f, 0x3f, 0x2a]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x212121202020, 0x242424202020, 0x252525202020]
def goalM : Nat := goal_663 &&& dom_663
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 78
  | 6 => 95
  | 7 => 52
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe64a6a29a4803525
  | 4, 0 => 0xe7a88b94e4fd95e8d5bde605d2064a2acac3888ec15a25e5ba7186dbb347f832944ab03a8481e10b59f5d1fe4382085742ddb11f3d298a0b393eaee53668dcae1d163d0515d3e69c129d7afe0e2e68270dd61c14
  | 5, 0 => 0xcb7160ecc387b488bd60dea8ba10ac60b6e9b9c2b6e6b0c5b6783f9eb53e141ead69df0dabec534eaa1d8b1ba6e90851a6496b85a598e3eda29f9678a0e551df9a61283993e31be0905168fd8f0645b08ba495fe8b5ed6938ab22686887a115480283d4074d78f9d730b84ca6e833c206dbbcdcf69f1971e642d7c5a6405bce660daeaa86025882b565097e15381c075535ef8e1515b5d0f4fb789c44f91a2d94b38a93e4a4b80904a3cad2344e029c2432fbec2429bf3af3ee469e23c1c00a7366a950335e061e533bdeb3f2fba4acf2f3de8582a46e317272ae52024f3c0231c3087a915ddacd0144f6d7f0f915c6f0d6beb970bde85f60af9907f0a3520ea
  | 5, 1 => 0xfece573df9869ef0f3aa1833f28dfd94eabc73d4e1b97f39e1044eabe080b7d4df13e2a3dd2419f0d9d2efd8cefef0fdce59eed4ccdd40ae
  | 6, 0 => 0x9a83dae297a5e0d7977c547c9562e6bd93a23331910cd2ba90ea63668f9a3f0289cd3e7687ab4ec186b8df498462834e808baa518049cd8879da7036796825d778a38f8173f5a7486eaf45256b14b79069c28692633d8f6f6332a2166054a80b5f2475705ed8eab25bd507ad5affb9ce59bb99ee5995b303598dea6e53f2f23350daaa364e25f1a74ca003d94bf8c3964b234d0048f894bc47e23b314613cf7d43ea0993432b9430406821f73f60f84a3f36778539be5af932714dc630dd6b4128fb55c728a8ff1a2209be32206bf01819fad7f219342574147726f312f95b5e11c177470c98d0c70a72d1520916e92b08d2676707e53eb903b9ab7b02aa9050
  | 6, 1 => 0xfc7c04c2f8bf4e04f7bcc4e6f1966fc3f0a2684dee94b657e6ee2ce3d8c20f0fd20f2dcbd193baaeccb41f89cbbada4ecb05a9c0caf36bfdca8212e9c0edc9ecbc5f8a0fba391a58b75f2374b572bc01b556830fb4fb1b7eb0b95ea3b027bbbdaf9cf417ad1c3fbfab46e014ab390086a97097d0a3757273a19f9cb0
  | 7, 0 => 0xfcfab673f69a2bdcf3184440f0cd2b50eca92110e2f4e5a6dfa37c5bdd8ca0f6db97cad8d4c8c7d2ca328ef0c6fa24c0bc1088e0b53d10b0b14a8104ae3c2676aba3acdaa660e524a63b682aa519d95fa487eb0c999e4f2c8fa8ebf48f6a35a38ba0f7c58a4dddb285d3f73982a79fab7da38e4679f948386d36b2406ab5fde86a8d05665df7025d57a2552755275d2a551612a552fca4e64dee19bd4d33fd2b4766fc9f3b67b10d35fa1eab32ff65f12c0dce5c25020e8a2338359e1c72a8db1727a897169ce0f112aa5a2f0183c7bc
  | 8, 0 => 0xe9a78c85d4369f1ab433ea05ae66e97995a507ef903cc33f79aa470963faa34d57380d552f061eb4153c13500b87d7e6009e3c06
  | 9, 0 => 0xbe37fa2f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1a29246eda263
  | 4, 0 => 0x76d1602476e5606476d1628476d1603468b1493472d162947ed9492476b0303476d0989476e1a2c476d17ac458a4e86476d1612476e5a09476dda2c46288c894
  | 4, 1 => 0x68c5613476b098647674486476d1614476b0c864
  | 5, 0 => 0xeda2c268edb2c2635562426100ab63a5c48157eedb2c28aed2191211403b68744a365890980500eda2c328d961d1a055b1526400abb6c90a0957674b100ca01db968b11b3148644abb6ed12165
  | 5, 1 => 0x6cc561320ab0e9008055b243c240abb68b0e99576d921212ad961d20015b2432240ab65890f01576d961420aedcb42c415dac48742abf6cc5613576e5a2c3aad962424055da42c181abb6c78b895
  | 5, 2 => 0x7eedb1312aedb34584d5db448581abb6cb0910576cd6213aad961920055db4587432bb3a58807576b099008aeda1626415fbb6cb0928068b149d476d161d26ad921312055fbb584c22bb5890e865
  | 5, 3 => 0x76d162426ad962226055db4485812bb6c88c8956c90e9102aed9a43a255db9485832bb669d21d576d161d34aed9ac48655db25890cabb6c9098a576d561d2ead961320055b13202c0abb72d16245
  | 5, 4 => 0x1b2c48500aac3a5c201576d16253aaed9ac3a415b2c3a5c02bf6cb149357690b130caedaac484d5dac48743a962640201576d94a43ca01dac3a191b16264002bb6ca52125
  | 6, 0 => 0xd961d2e055fbb6cb121366cb8e962005800076d161d476d962b48759b305890e8167aedb2c48659db65890981680edb2c3a5d80362c4c801576d92203e75803b6ca9213500edb2c4851403b72d1216576d921d12059dba6690e966
  | 6, 1 => 0x76d962948659f3b6c90e89600edb2c4849603b6cb121366c74b10180580365890c81576d17243a59803b4874b0756c74b1320059f3b6cb1219676d95243a4d9db65874801676e5a243a59803b6c74b89500eda242c4d5db658a4e976
  | 6, 2 => 0x6cb96243a05803b6c90989500edb2d58755db658a5213676d121d2c4d803b6cb121c500d96242605403b6c90f09576d95243a61803b6874b10576d94a43a259db64880e81600edb243225403b6cb121e500ed99d2c41403648744815
  | 6, 3 => 0x6cb121d26059db64878e89676d96293a41803b6cb0c90500fddb6584d5db64874c89600edb243a294036587480157cedb2c3a419db34884e96676d121d2c19803f76d8e89576d8b1320399b2c4874c81676d921d2c21803f76d96195
  | 6, 4 => 0xedb243a455db62c4c801678edb243a259db65874b89600eda2c48755db64874b0f676d921d36259fbb6cb0e99600ed9ac4875403b6cb0990576d969d2c419db64874989600d92203a055db44874d16676d982948759b242c4c8016
  | 6, 5 => 0x1db34874b07676d962432059db63a5880f676d962426259db65874d90676cd21d2c419db65874990676d961d2e059fbb6c5899066cb121d12059db65874c90600fdb2c5275403b4874b0657eedb2c3a4d803b6ab121d5
  | 7, 0 => 0xedb2c5290eb0000edb2c4865403b6c74b1320c000365890e81500f9db65890eb3b6c90e962005c04076d96243ac0003b6cb0e97500edb2e3a5883006c90e972c05803b6cc16243ac0003b6890e9650001db34874b28000edb162641403f76d96243ac01b243a589816
  | 7, 1 => 0xedb2c48749b0000edb2c3a41403f76d921626cedb2e4874b01700d921d2c400b0076d96243a659f3b6c90e9620e01db65cb121d60001fbb6cb0ea8076d92162605800076d962426a01db65a90e96600edb1d2c40730000edb243a25403b6c74d9620c01db63a5880c6
  | 7, 2 => 0x76d921d365883bb6c90e962641c0365c90e9602cedb244674b13700edb2c48744b3b6c90e972c05c0006c90b1302afddb64874b13700fddb63a58830000edb2440755db64874b1302e01db65890e9b600edb242c4c830076d8e962005803b6c9119626cfddb65c90e967
  | 7, 3 => 0xedb2c48740b0000d8e962005400076d95243aa01f3b6c74b106
  | 8, 0 => 0x1db65c90e96600edb242c4d40364874b0157cedb243a599db64874b10676d92233a599fbb6c90e96676d921d2c05803b6cb121d576d921d2e599db64874d96676d921d2c4d803b6c74b105
  | 9, 0 => 0x3b6c90e965
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0c0c000000000f0f0000000000000f000f00000000000c0c0c0c000000000a0a0a0a000000000505555500000000050505050000000003030f0f0000000000ff33ff0000000000ff0fff0000000000ff05ff0000000000ff00ff0000000000cc0ccc0000000000330333000000000000ffff000000000000ff0000000000
  | 1 => 0xeaea000000000000cdcdcdcd00000000cccccccc00000000ccccc8c800000000cccc000000000000cc00c00000000000c8c8c8c800000000c8c8888800000000c0c0c0c000000000aaaaaaaa00000000555555550000000037373737000000003333333300000000323232320000000015151515000000000f0f0f0f00000000
  | 2 => 0xfeccfccc00000000fcfcfcfc00000000fcfcf0f000000000fafafafa00000000fafac8c800000000fafaaaaa00000000fafa000000000000fac8f8c800000000faaaeaaa00000000fa32f23200000000fa00f00000000000f0f0f0f000000000f0f0000000000000f000f00000000000f000c00000000000eaeaeaea00000000
  | 3 => 0xfffff0f000000000ffffcccc00000000ffffc8c800000000ffff050500000000ffff000000000000fff0fcf000000000ffccfccc00000000ffc8f8c800000000ff33f33300000000ff00ff0000000000ff00fa0000000000ff00f00000000000ff00cc0000000000ff00c80000000000ff00000000000000fefefefe00000000
  | 4 => 0xfffffafa00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x28052a0209140c040930410c07a0ba0428052a0209140c040930410c07a0ba0448054a0201340c800940030c05b09c2400040a0001100c000800000401808004724060000820128480744660421026308d350ace319c0d015d0b018ebda0990d08050a0201140c000900010c05a098047a416002082412848174476846303e30f7f8e475dee072fde6fefef35a1726fbf7e8e0345ce072f4a6f4def34a1526fab7e8a0345cc07274a6b4dcf34a0522dab7e8a0345cc07274a6b4dcf34a0522da00000000000000000000000000000000f7e8e0345ce072f4a6f4def34a1526fad7f255ddb2eb938bf64f26f2f85b4539401255c9a22b818b504b2200b05a4521
  | 1 => 0x2000a0004c002034003048000204228008071b8a211f8d021901010ca5e8d90400061b88211b8d0218010004a1c8c10400061b88211b8d0218010004a1c8c10400040a0001100c00080000040180800400061b88211b8d0218010004a1c8c10400021188200b810210010000a04841000002110000038002000000000048400000021188200b810210010000a048410072c2f511ce63b2bea2746e70425f66b08d3d0aee319c4d415d8b918fbda0994ffffdee77dff47efdeffeffff5fb7befffff9e477dee472fde7fefffb5e373efbf7f8e475dee072fde6fefef35a1726fb8d3d0a6611944c414d8a918f1da0984f7a456a0209341e848974476c47b0be34
  | 2 => 0x161fc9a31b8d0b580b2004b1cac10585be9ffdf7dbed7b7e8bb897b9cfc1cf85be9ffdf7dbed7b7e8bb897b9cfc1cff7faf5fdfeebf3fff6fffef3fa5f67fb200ab1a86c0be17610b1d801a24c63c272caf531ce63f2fea2f4fe71425f66f22008a0204c00607400b0d801020422c2001215c9a20b810b500b2000b04a410172c2f599ee6bb3beb2756e70e25f67b0f7faf5fdfeebf3fff6fffef3fa5f67fb001215c9a20b810b500b2000b04a410185ba95fdf6cbe17b768bb893b84f41cb000880204400607000809801000400c2001215c9a20b810b500b2000b04a410100021188200b810210010000a048410072c2f599ee6bb3beb2756e70e25f67b0
  | 3 => 0xadbfbfffffdfed7f7fbbf99fbfeffbcf280fbbaa6d1fed7619b1d90da7ecfbc6280fbbaa6d1fed7619b1d90da7ecfbc6280daa224d146c7409b0d90d07a4bac6280daa224d146c7409b0d90d07a4bac68dbf9ffff7dfed7b7f8bb99fbdefd9cf08171fcba31f8d0b590b210cb5ead90508171fcba31f8d0b590b210cb5ead905ffffffffffffffffffffffffffffffff48175fcba33f8d8b594b230cb5fadd2548175fcba33f8d8b594b230cb5fadd2508171fcba31f8d0b590b210cb5ead90508071b8a211f8d021901010ca5e8d90408071b8a211f8d021901010ca5e8d90408050a0201140c000900010c05a09804f7fefffdfffbfffffefffef7fbdfe7ff
  | 4 => 0xffffffffffffffffffffffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x90028b0f5b765a945154042127c02e34100088064b024a100154002106802a249006048143b60000d150042031700e249002030b187658945154040021c0241410000101435208941154042000402e348007fefe18a45241e0000001ffb000088007eefe18a45200c00000017fb000008007effd53f41284d00004217f700e300225fffe9cc97bd5ac2410d1deb920d88227ffff9cfd7bd5fc2414d1fff924d88227fffe9ced7bd5ec2410d1ffb920d80221fb7e9c497bd52c2410d1ce8920d88222130b9c7d79d57c2414d0a1c924d80005ecf400800200800000015e300000800777f994f411c5f4000440f97904188006048100b40000d000040031700400
  | 1 => 0x7ff80000430ba8120bfffbbc0006ebe4fbbfffff9cfffbd5fd77bcddfff9e5dcfbba130b9c7ff9d57d77bcdca1c9e5dc7bb811038c5be9d53d77bcdc80c9e5dc7bb80002080be8100977b89c0080e1c479980000000280000153a80c0000c1047bb81101845ba9d53d77bcdc8049e5dc7bb80101845ba9941d77bcdc0049e5d46bb810008409a1412c23b8dc8009c1c87ef80101c753099617fd7f74004f6eb48107fefe38acf669e802808bffb0914b8447eefe7ba4562ac28843237fb61a230445ecf46380062a828843235e361a23044000006300042a0288432200061a238007eefe38a45628c00000037fb010039007efff5bf65a94d15404217ff02e34
  | 2 => 0xfffa130bff7ffdff7ffffffea1cffffffffa130bbc7ffdff7fffffdea1cff5df7ff81002ac0bed7b2ffffbde808ff1cf7ff81101e75badff3ffffffe804fffff7ff81101e75badff3ffffffe804fffff7ff80101e75badbe1ffffffe004ffff77ff80000630bac3a0bfffbbe0006fbe77ff81101e75badff3ffffffe804fffff7ff80101e7538dbe17ffff7e004fffb77dd800006302842a03dbeb2e0006db277dd800006302842a03dbeb2e0006db276ff81000a409a56b2eabfbde800fd1cb6ff800002009a42a0aabfb9e0006d1c36dd800002000842a028beb0e0006d1036dd800002000842a028beb0e0006d1037ff81101c75ba9d73ffffffc804feffc
  | 3 => 0x7ff89806ef0bef7b2ffffbff868ffbeffffa9b0fff7fffff7fffffffa7cfffff7ff89907ef5befff3fffffff86cfffffffffeefe7baffe3acbfffbbf7fb6fbe77ff888066b0bee3a0bfffbbf0686fbe7fffa1001e73fa56b7ffbfffea14fdfeffffa130bff7ffdff7ffffffea1cfffff7ff81101e75badff3ffffffe804fffff7dddecf46382862a83dbeb2f5e36db27fdde048163b6842ad3dbef2e3176df277dd800016312842a13dbef2e0046df277dd800006302842a03dbeb2e0006db27fdda00016336842a53dbef2e2146df277dd800016312842a13dbef2e0046df277dd800006302842a03dbeb2e0006db27fffa130bff7ffdff7ffffffea1cfffff
  | 4 => 0x7ff89907ef5befff3fffffff86cfffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x208200000010400000000420e000000210400000010810000000840000000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x50818000002442400000122100000009107000000488300000018424000000c2100000006107000000308300000018410000000c206000000610200000030800000001440c000000a2040000005100
  | 2 => 0x2488300000120424000009020c0000012109000000708400000038418000001c208000000e103000000708100000038400000001a200000000c100000000508480000028420000001420e000000a106
  | 3 => 0x4888480000240424000011a20c000008c10700000460830000023041000001182040000051109000002808480000134420000009a20c000004d10000000260838000013041800000982000000049109
  | 4 => 0x1c029010000e014800000700840000038022000001a031000000c018800000500c4120002806206000120510480009028818000480c4120002406208000120310300006008800000280c4000001006200
  | 5 => 0x240490300012018824000900a4040004804200000224610300011120818000880c400000404d20000020031000000e124818000709040c000380a2060001c049040000e024818000700c40c0003806200
  | 6 => 0x2c4810480016144824000b0a041200058492090002c2410480016024824000a92041200054482090002805104800122348180009118408000488c20200024269030001202882400090124120004809208
  | 7 => 0xa004904000500248180028004400001340a2060009a049040004d024818002680c400001340220000098051030004c0248180026004400001240a206000920490300048024824002401240c0005891209
  | 8 => 0x118049038008c018818004600c4080023006202001180290100055024824002a122412001500a209000a804904800512348180028918408001440c200000a20490300050234818002801a400001400a206
  | 9 => 0x1a204903000d0028818006801240c00340062000012a2810480095008824004889840c0024409209001202690300090134800004801a40000240092090011a051030008d024818004680c40c0023048200
  | 10 => 0xb0a00498305811230c182c0889060c160248d3060b0122418305809038c182c0480c60c152404d3000a9180318305448038c18008a8924120045409209002282490480114028824006a1224120035051209
  | 11 => 0x2a82404983150d1024c18a84681260c540488d3062a0124698315009038c18a80481460c1a244093090d0a80498486848024c24340489061218028123090c0140318485890134c002c4801a6001623409306
  | 12 => 0x8c81404984c548d018c1a280480c60cd8244093096a0124698326402048c25320100c61298144093094a898049832504d024c19282680c60094134023004a01a0318016416024c24b0488126125523409306
  | 13 => 0x15802406309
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 65 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 1 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 65 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 65 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 65 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 65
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
  | 2 => 1
  | 3 => 2
  | 4 => 33
  | 5 => 293
  | 6 => 842
  | 7 => 450
  | 8 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x9a0af62d
  | 3, 0 => 0x89d5714203b9292f
  | 4, 0 => 0xffbfe1f2ff0ba328f4ce158ef2854b9ee934d93bddf7e17cd868dbb1d3a643d3cd6e7e3ac4fae0d3bd603e54bd1c7c87bce29beeaff3b97ba2f4a015867a574a85dc2a05803ce78e754231286a47d3b15078a2435077b78149245fab2daa41d82c6684d929888ace22ef7cb1206bf0181d26d4f6122c777f05daccc001da75cc01c3c4b8
  | 5, 0 => 0x32d4ac483293af5731e8d339317d5f8730dff13430dde20130540a722f826a1c2dad6aca2cb9077b2ad7255b2aca5e022abe6a7f2aa61c682a234e812a20fc2c29f588fa28fb55c7286d3d9c2683021025f02bc825339dd924bfed5824a3fff6247e3b5c1fed3bb61e49f5681d2b4d021d1e19f71c72a8db1ba6548b1b0b4a581a1a3a1c1983dde518995ef11727a897169ce0f11667dfee15fa74ee15c7ce7315b41040152d2696147b860012d08e1d127efa2111929e9c10b4b7b9109adf621016e1430f9bdb710f0abae50ce854c00cb652660ad3a9940acbe0ff0ab9b2c90a49a42208d2676708cc7df3060e6abd038a080903540bc300cb4a470039fd92
  | 5, 1 => 0x6f6415ad6d4882c86d36b2406cfa1e936a73dcb669fc8477696dc1dd692779d966b0b292668f876a65ee2fe664ab34fb6405bc1163126aee6175ac8f6165b24e61448726609efca96054a80b603954a15df7025d5ca83c0c5c1274685995b30359397f4557651b9654edcc7754d4da8854af5d8e52fca4e652d7615d4fbcffe44f89da444ef2428d4dca6c354d33fd2b4ca003d94c7f5b064bdb826e4b7d2b024aa873524aa057be49f36f0046a0dd4e456341c64480f07143e5a370422859f741fc93633f3a8e4e3f04e80b3ef9fab23d4595893d26ae683c0fbf533a27ea7e39be5af9389d540335a079df3582f28a355d0b9f3519952b33c8d89832ff65f1
  | 5, 2 => 0xa401f215a2bae9e2a108013e9efb58d89eaa5b909d84d1539d42fd0d9c4623779c21dbc59bfbf4da9a6ef321999e4f2c989deb4e97322d05972571db972073ce96c5dc4b9659340a94d2ea6494a64b6693058c70928a73dc9269994891791315913a149d9060f2d88ca0f18d8bef14598ae1e00689c7e4bb89a91060899e230787e5c1f887e0c3eb86e6533c86c028fc84adea1084a36bfd83ff3d0083c5dc8d8281100d81709ff18126ccf08121cee380271adf800133f47e5418c27dd3b7737da38e467d4047f87ceb64817c43a0517bc449af7bc0097a7a5e732479a90e8678cb7f167788f021777009397722bcc6771dbeb9756e3a2d722bc07d6f8c8f59
  | 5, 3 => 0xd7b0cbc9d7a2d483d6ec6ed7d6933caed44ab9bad3e7ac14d350a53dd2bc4678d279cf56d229604fd1a9e6a9d14107f1cf3e18f8ce3539c2ccedc096cbfbc2fdcb664753caa5c4f7ca328ef0c9f9d153c93f561fc77f71dfc646aa7ac62e9936c62660a8c392a1e1c137a571c1019996c0a9ba7dc07e02bfbf3b45f5be37fa2fbc31b109bc2abb64ba54dfbcba105df8b9ffa63cb9eac575b9e2bfc5b94fca4cb923354ab7eace3cb755e457b65be91fb53d10b0b4a9007bb44804a5b39fa652b1375392b0406c9caffb9612af0548c5ad403fa8ad2e6e48acf5164bacc48136aca3a6a2ab6eabd7a94da72ea6fd9817a623ab93a5a3d146a501389ba4cbad9b
  | 5, 4 => 0xfffbd003ff2e016eff12d901fde12e8ffdddfa6afbc06794fb125bebf7d8fdd8f751c60ef69a2bdcf5f7bfd9f4dfb063f3184440f30313a3f2944fccf270b928f1dce1ddf0ed93daf07f3b4bef94b01fee8c0461ed9f425ded512f56ed43b988ece9bac7ecdcc001eca323e8ec6c1861eafc518ae3af4457e2ec6581e29d31fadbde3cf2db0beae0d9fe9a3fd9a23254d95db090
  | 6, 0 => 0x1085bcce10800ba50f5dad0e0f34f8ee0ef51b380ed746e00e9138e80e8289950e6ef1c00e4a222a0da0429a0d9c0b1c0d993a4d0d23986d0cfa8ab70ccd83440ca5baa20ca2a6980ca198250c9ba7310c4129d10bf8bf4c0baffad20ba415a50b87d7e6093a647408e04bb808dd009708da21f508c9fae808bd0b2908a64a05089d53ff07c4e15a0777d9af075697e106ed2a6306cbd03b068567d4066553bb065409360530bd46050ca56d04dcfd7e04d336b6049bc628046df31304461200043a9b7703f6e80b03b6110e038d188c038aaf1a037efaa40377600e02f432fe029e966e028cee67025fde6602034bc90183c7bc00ab25e1009e3c060093cb17
  | 6, 1 => 0x22a14b83225a7c332201d88c21faaec621a7bd762136a811212d2299211c144620e1a9561fe1bcfa1f4051bd1f38c63b1f3136c01efccd2f1ede454f1e87d6961e7962e61e74a8d11e537da91e22b3651dfe0caf1dbf46541cb6d8481c4b240b1c2c10a21c07250b1bf3f4791bcafbf71aed59c91a9a6b131a87f15c1a4b378c1983c531197604f919694f371961bd38193b9b141924d2ba1920681418b28f621894c52817f245c8179d4a77175a066916ba629016a9cacc1641c089162d98d915801206153c135014e221e11445ca32143d185d137ea94512eb42de12c11b53126e98b1120db36e12012db111e5f64511e4659311ce873611a1d9b81133df59
  | 6, 2 => 0x35fa1eab35e04007357e86173564101d3549a8b235449d833540680e353ef6a83534911434e869f734b4f47434b15a3a3464ba733436f2c833e5963c33c46b143354c74f32ff65f132ddd92b31e71aa831beb63c31b6561b31700e3d30adaeec305e84f72ffbcb6d2f061eb42ee184d72edb650b2ec3fd822ea51b152e824b862d3058a02d264d822cb8ab422c505b6b2bf60e812bcca8342b373ec92ae5b9802abe6a7f2a69b2a629f72aa6293cd66528bfc03e282d9e502826c38f27fa99c627a07ea3260b353525b2a65325a15bce2559994d253ca6f525016df624a10aeb249dfbe2242945932387ee0f236637642338359e232e553b230a191322cc282f
  | 6, 3 => 0x47e4be3147d3576b4740dce546a7108146a41b28467d5684460378a545972c874539e5ea4501d77944a3c00044a0b0f7446daf2a4404e76343e36ce8431167b842973aed428fdb86425d314842405691420c734741ffa0c541aa728b40e6e285406e0a5c4023a0333ff88ecd3f713e2f3f4db8dc3f3b7b503f20dbbe3eb0b8a33e436cf33e42e2713e25687a3dc1fb693d62ec753ced59ba3cd8bc723cb913b33c9919ca3c67aad53c07757d3becdd4a3be837c43bba66453bb1b43e3b8bd4433b583e383b4147113b184e8f3b00b3753ab1bf163a00d73939b925f6396227a33956c3cf394c4e4c3936da8938dfea583879345f37849157366bf11e36546b95
  | 6, 4 => 0x5cf00ecf5ce1a36b5cddf9e25cbc750f5ca5b56c5c7a35e65c659f9c5c2c40ee5bca8e955b3597775ad926db5964dcb859035a52579edbb557795ebb57380d5556a5393255c5e19d55a4b67555275d2a55109c0654676f88544aa76a541cf4195352e0b8534ffa7a5332e8d452ddbf9a5238292552174e91511e530c51018bf750fcf3bd503443614fe1b20f4fa857564f1aea804f08e86f4ef388d34ede1a204eca30674e9244804e2ed76f4dee19bd4d9e44fd4d94bf854d6215d24ce6af8b4cb30fe34c4466bb4bebbf1c4b92eb424b3f0cf94b12027b4adc45bd4a8491614a3aafb64a1c5d614a145e2f49bcd9b849a3b68f48fe0adc4858834148477d1d
  | 6, 5 => 0x704b09d46fe0cf4a6edc52986ea53bbd6e2bc1b86e223c406dd27d906da0fa126d97749a6d4e7f716cc922386c5a16166bb555c86b95a0576b6ae75f6b2602156ab5fde86a8d05666a3d64cb6a29985569c95ff4692b65196822033167eb329867e646b5676850616719dcf4667b07416620c2e26615364e65e056fa659e7775653e5df465078d5a64c0be0a6477864e63faa34d63f4ba7d63e9071363e668c562c5d6b96292909b625605ec62430ba66205256c61ea640761b1459e610335f760c1a63760b1edbe609e20256088f53c6034351d5f7a1d075f73f3445f59b7115f58f1df5e6ef8475e1df3075e0c2bb95d7ad6755d65a18a5d4fc8e55d3f81d0
  | 6, 6 => 0x85c859d985a4dbca84c3731f8455adcf84116ab383f13ca5838d481081afe4f081871d95814df1fe8126ccf08121cee3810074ec80b4a2d3804f43a8803704bc8034124e7fc804df7ec76f9f7e6c373c7de476f57d7758b47d6490a97d42d50a7d3430dc7d2d85b37d2887a67d06e7857c2ef6037b8193967b37cd317ae4ecd579f9483879e2a90d79aa4709786060827842e886782c587077a190ca76ec2e4d76c6b15375c761b875133435744d5c7f743af457740ad0a4739f7e1c7376c1fc736d3c84732975897324777c72ff6ca1726c9aa07243a21e722b4ed971ef42c271c3eb4e7141a6e271343c627104410c70e508db70b90cbb70af5d8a7055cdd3
  | 6, 7 => 0x9813412e980a8b2997fd3d43975f88ac96c5dc4b96a501b7964f311d962386d395c4a0ad95a507ef95a3e90894c87112943da96c940415ca9367cdce9357947d9338e5c8932c2a9e93272c9192cc950e923c44be92306dc4922e03ee9229ec16918a3782914b906591445bf790e6ebcf90d8868f9050a3ff904dbee9903cc33f8fff5b458ffbf8f28fe9d4a38fd9b5db8f1ac4e98ebda2d88eaaa8928e59bdf98e1e62a68e034d2a8d40cd608cd5c1698ccebc638caa1e708ca0f18d8c9bd2098bfad2638bf3acfd8bde6ed28bdb90308ba0f7c58a037f12896694b387f5cd1c87c29039876b05768747803b874458228741d9c086eaee9886d3f101862377f7
  | 6, 8 => 0xaba3acdaaba28df3ab42d901aa98ef0baa6b62ccaa00be07a9e0009fa9a0bb74a99bcdc8a94eed30a944243fa93ca10aa929e1c0a926c710a913209ca8cb39f9a83ae9a9a7e01180a7bc0f11a7b3fb0fa77a51b4a6a617cba67b835ea660e524a5fcbdf6a5a2b9bea56bfffaa487eb0ca4563ad1a438164ca3d4ba93a39ff7d8a308b88ca29adff4a285906ba20b21e1a18e9d97a1649a68a0befe24a0b277aaa05d4434a056ab07a04c829d9fe722c39fbfd46b9eaa5b909e5d305d9d6745be9c9395c29c50c4229c3758009c347dee9b3a82469abdd8199a8ec83b9a701f289a21c7ee9a13715699efe19099ab390798daed5e98c1b30298a6449698155bb3
  | 6, 9 => 0xbc6fcff4bc51718fbc248b64bb6ad4f7bb41feb8bacc4061baa3c650ba9e99daba617e3ab99e9cc3b95790dab8c66b45b8843556b85b49e9b84b16edb8317427b713420cb706714bb689e0fdb6375b80b633b1f5b61ad75ab5e97888b58fb760b56b2517b4b7c456b49190b0b433ea05b40bca9bb40154bfb37a2550b36a82e3b35a4992b352fd5ab351b758b340b134b3118582b2f8b070b2513c2ab249efc3b2272b0bb20c78b6b1e6fbbcb101a841b0de20bab0535914b02ec584affeae07afe098a9af7cff59ae8a911aae66e979ae38ad04ae1781dcadf204e2addc23e3add8cabdada40802ad890f9dacc6c9a6aca3a6a2ac5e8350ac231401aba75e4c
  | 6, 10 => 0xcf744ac7cf34084acec526e2ce3b6219ce301912cdb09f6ccd8bc4b2cd85ff9cccb5de14cca6e91bcc9e644fcc613865cc3256e0cb3bb59bcb0b105aca855200ca5e672eca294a83c9d7965bc99e82ddc89ef4ecc8659f28c85dbc9dc80631dac7dad782c7a21f32c7257505c641e144c62ecb8ec5f9fcebc5b35e46c57ba444c5460ee2c51d0d50c50de182c43acb61c3e850c0c3e6cfefc3cac96bc3c72598c3a828e6c3a38d69c3a2acedc344e5c9c25039ecc24f2717c23551f9c214940dc1587479c06b8a0dc0315530bfc53668bf93c78abf8ec97dbf8e6d4bbefbb236bebbd480be650870be4c14cfbe37fa2fbe0221b0bd218882bcea51b5bc7a2849
  | 6, 11 => 0xe6c91b26e6c32c97e635e24be5577427e5558544e54479e1e4c1672ae43d5c82e3f4df6ee347338ae340e0b6e335a358e2fcb21de2f17de9e226e206e1fa79dce0aca306e0a9ea5de0340a45e01fa122dfd2e581dfba9a46df79226edf604d5cdea83e1fdea696bfde9abfc5de7b677fde5c6188de04d6c5ddf57086dd4bc4eddcce146bdcab7b6cdc664af3dc2d7079dbde3cf2db97cad8db1bb23bda77d84ada4067a9d9c709b3d8ad3d80d7e4f5b5d768ddc3d75c6269d5b68a1cd58d6e68d532d6e5d4b01849d4a7a767d49445c5d4762c2fd4369f1ad3fe61f8d3dca659d3dba685d299f571d20f10e5d1e92ba8d0f45a62d0ea863dd03c577fcfc1bea1
  | 6, 12 => 0xfc991785fc43ee4bfc295b8dfbe7515afaf961b2faa2ff05fa0168fef957892cf8c8d551f8a4f330f890dab5f883c808f8365ef6f8050c77f7ad7a80f7a35287f74ecabaf6a715b7f6193e94f5a22146f58d57b3f4a53baaf401170df3dfb69bf3c37ec7f1fe789cf1eff368f1adabcef14aece2f0f64990f0a0e64bf0767d35f00a49d9ef5b8451ef09cc66eea45c78ee970e92ee7771ebee71b2cbee277050ede39aa0edb79e80eda91ad8ecb31d09ec6da345ebf60a37eb2e22dbeb1a3f56eaadfa87eaa2f024e9a78c85e92c71a7e9143416e8e5d70ee8d76ce0e8a1aa01e87f77a9e874229be852e10de7a99ba4e75a1913e738153ce7282a1ae6ea754e
  | 6, 13 => 0xfffbd003ffc0985fff816d1bff7bd783ff2c104efeff8e3afe7e1c94fe50c894fe07c885fcfab673
  | 7, 0 => 0x1f6cf0271f4b03c71f350dfe1e0b49911ded807f1cf2b0081c6f6cbc1be875bd1bb7b1301ba5e9e21b5d70c11b37ef831acb43011a89ccf817e5154617ab5c8b17a01b461707280c16fe9ae116fc453916f4128c154253d7153899de1360bf2c1345d06a133e749e12c11b5311170797104c82f50f8562080f6b99520f55e5e70ddd8bba0d7b70380ca2a6980c63ee900b87d7e60b3803260b2e7dae0ab715de0aabea8a0a97f1ab09eda13709857d4508ecd3b0087603e60854d8be07b6b39507795454075697e106d0ed3a06732c74062d6bb7056b029a05617d22052b9ef503cb9a1d023a6f20019ea58c0193655d010ae7c400e3b64100ab25e10074abd6
  | 7, 1 => 0x455c4e624504c39f43bd3620436637cd433fe356433e652b4317018d417ab9d040aba5a640a2202e3e68ca9d3d9ccef03d5416233c7356053afe4ed23adc9333398ba7ec38df7535389fd28d381238ee37d380e636f76a3c36e80aa036bcbb6c35ff6c5d355d7c92353b4ef335314e4634954e653485ec763272a9e131d4b28031a48ecd30bbad372ffaba632f5da9772f5b80122ea51b152ea20c0c2de4c7fd2cabe8f52c6f884c2c5e8c5d2c07b1f42babcda02b3ab83b2b3132c32ae83d9a29f33b62294f13f1293cd6652826c38f2817c77127c3567e279bc47c26c52342260b353525bbc15a2461fd0f23ba810b237a15232324783e21435fb81f842230
  | 7, 2 => 0x68f5c79967a9d0ff6748550067358bf166c08539663051186601991664cf1ebe63faa34d63586a7d628bf10762893d9b62826b8f6244439b61a2ebdf61688b6560c80c6860a276b55fa4e00a5e4eb7945d09eeba5b8f412e5b059c215b0103e75af1d5d15acb4def5a75b10a595681a8592e238b586c585f58040f1757af3f025798cfaf56d55afc565b712b5637e45155a449525596fb6c550a1315543ebfe054299297539c6cc351db05c451d76795511754c95051f55a4e4fd3ad4e3ee1e84dea62284de77d124cd999df4c93ebb04c5761014c4466bb4c0680814baf10194aac3c5e4a35903249fc9ef749754e5948a6a9db481d619c46f169e446e2fe80
  | 7, 3 => 0x8eecf1488dd615a88c0614088b00e64a8a38227889cc15098928a06187e248f38768a0d3873841068638b315860a37d58600b25d8598a19a857495ab853bdd5b8538b5de84c2aa5684bf332e83db9f6d835e04a8827a04438278c5bc81fc59fc8160e3c1806bb2897f3976ba7ef232a27e83fe817e3f04817d2d85b37d2887a67cad872e7c94154c7c55fc6b7c2f5f037b45b70c7b0e6eec7a4f19fe79eb2fb8791bb9d177b3f9117640c32975f5081275594c9274a02f74740a8eb773cd701e71ce1a7b71a588c4716c608b7071f1527024d30c6fa636df6f0625646ec4ce346ded173d6c8c87bf6c36a6f96be7880d6bb140056b4f4d1369d936536989d2fe
  | 7, 4 => 0xb3b2fcbdb39fddf2b23ef9d3b1dc3297af4769f7aef28b73aee4ab0bae50a886ada40802aca6e72fac9b148daab687d4aa4dd12ba9bdc2a5a98fc860a96a8ffaa8b6fcaca7ae170fa7614eaaa6c29f14a6712b09a54359cda53e5009a4c1e843a4742f52a462d94fa3c2c7d4a0a42a7da08b3c129f139a559e8cb5ba9e0e265d9dd2f74c9d6bddf89d5ba4a79d54586f9d12e0979cfa0b859ca92e719c4054e89c347dee9c06781d9be856d19b3437a09ae583169abe3b869a54b4299a00091c99ddc60597f35ff797da25d29745e00b96a501b795cbf2f095a507ef9350484592dcdbcb92cc950e92523cb39249d6729230178f91fe735391e0ac54900ace8d
  | 7, 5 => 0xd7b8f995d68ff11dd5fede92d3813a53d36f9686d304bf06d2a30516d2868317d129852fd0ae602ad0a4dab2cf7fb46ecf11bd0fce19c9cecb7e6a78ca88adbaca35655ac9927d75c8bc96d7c8a9a1e5c83db53cc80631dac7a41044c67a09e1c673e01ec6651ff1c56ee521c51d0d50c4ff5326c4658e64c3a8d7f5c2ca7b6fc2358451c1ba1709c11d4dd5c1149a45c08df127bffd74e7bfed88b2be95a0dabe8979d2be409345be37fa2fbd1595acbcc5ce77bc7242d0bbea86bdbbac5595bafebc6ebaf536f6ba8440b9ba32d5aeb9ddac74b9c319b6b9810f83b83cbd2eb7a68fd6b78d1fc7b6a84430b662937ab61d8631b5d08381b5a7b4ceb3f6192a
  | 7, 6 => 0xff93d14fff9167ddfe1b09e2fdc518eafdb11b70fc1e1a49fc0288c6fbb6c730fa8717e3f883e4aaf84b7d3ff7df29f3f79a9562f74b0f84f6fbe5ccf6a9b7c8f5fa1a61f51e4f80f4ba1757f466ce78f35b2501f355837df2de5bacf2db7d0af15e293df1417318f12ee540f0ee8578ef36bc36ee476d15ee3a0dc5edf84320edf6ac2becf58e13ec9f9b98eac5081aea786b8eea2e2913ea23b14ce990329fe97d3298e930de0fe87f77a9e740dc60e73756e8e5c75c79e237ba0be207c0a0e19b6bc8e0441545df036ae0de027222ddab8145dc6ab97fdc13210fdbf835cddbed3bd2dbe4cd89daaef6e2d9d67bcfd9c5cecbd86d03b6d834293cd7e4f5b5
  | 7, 7 => 0xffc35a45ffa63170
  | 8, 0 => 0xec3bca35c5ee96e7c3c729e0be37fa2fb393d88ab0753b33aa8f4c3ca716f0c18ec3435871399c1b6f75f0c057ee725245025efc3bd8c2aa37e8d8272dbe91351f3caa0815328dd8048b280d00fff5f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x8b
  | 3, 0 => 0x8b8b
  | 4, 0 => 0xce657d9290c0ac60bb538fc00511bdc6bcb005053a054fcb440505cc607f8f7b59
  | 5, 0 => 0x2600000cbf605d180e119f81c8bb85bf1d4d190f60a94dbfaac78fcd92a1b9c405ba01a0491d1692aa1dbe1111bf121d93a812054fbf7cbaabb74f7c050c8c7d
  | 5, 1 => 0x7f1d45a6110135af92c5b91c641cae7ac311c24c6a7a1fc21d8bac228d870a5d22bfb161d03a05163c11bbb9c5a959aecdc7114f92592bc4b50eac401239be72
  | 5, 2 => 0x425959829a5d0acb40590e475cc74411c1505cca0a1140ad3a59b48bcb405844605d0d0511ac50139792b8b60505350598267f66a69f60bb0e038f1d4f05ad15
  | 5, 3 => 0x3a7f0b1da9130cb2054f92011d0e5dcb10ab5e0e1605018f12be272bbf1d4409054fa7af0cbf4f0586110d4268c9aab20511600f6395cd11b31dba4d1d057f05
  | 5, 4 => 0xcf961836cd0f653a636229c56904633a4496a8c33d296465053a0105ab915d60cc0e86a7af
  | 6, 0 => 0x4c211d5f5202768e05177a4d4c085112276c084602481d131a4c77174896271d9e4620a043159f809d749643271492517e0a050471955142280226055e6d239c
  | 6, 1 => 0x32a961350274c5b294611291d01950448434207135295004227999e121414220751051d713d291d837a4c9211025a1d273796139d11928808001642543d2608
  | 6, 2 => 0xa45b0413282012111c047100295b734146720e4801510454130c2e92260e475f31034d1c1d115104040f01940277a29f4c68809d2a710f2954967e1c8a111312
  | 6, 3 => 0x1b4c030212020e067e01164825504c1403521728151d4291151156520316023a291118431d5000011d505a5f1151577e51999e2720504c54923d12223474041c
  | 6, 4 => 0x4248572a0212345473117e481c548e1e5a4342880416545b5f84737a1d791c28515f480401155a0a130792492150540a1ba51427121c46512607041505117e04
  | 6, 5 => 0x5092950139951d144293310215021b149ba20a462804541c1c291c5a500e4805011554392c0151049643270317142171050780219176439c4a11541395125203
  | 6, 6 => 0x5a1948070112834c14031d117e0211124e287605923d54774c706b00481c52315e5b3f05783548548e71434850421d3c96082792849c501c205011031d310413
  | 6, 7 => 0x1b14147811679f967e230295427129509919028928074271151b42129554423e1152914d1d22150773133a5f5b0450935f511b46621105394814520004024b42
  | 6, 8 => 0x4902245a01115b7e50181d1d0220050228077a075a5f4362711202455b1c4c281379117c0a565f4d1312115f209a1b48010018a34351112a7e9612110714120e
  | 6, 9 => 0x51930427190e04832828155611541c27967c4c1c158455229d52502c4a7e1d1542187e044c7874927e22160e35485643574c04385250757e0a6e528042525f92
  | 6, 10 => 0x961b0c43273d435271184143150299041195284229351b7248465413117e114c1669041192710e79355b035112123c417c9252042214515f52395f09295f3343
  | 6, 11 => 0x2255111d5b125f7142075a9273501b11020843265a2150799215212943110174923546111d6a1603137e11a104012114144b1c42831a52760308514c5f04504c
  | 6, 12 => 0x747c504235462695467a044b515a5f04462720285515433a832911042031920315110411113a040419754a7e1c545756087e3033075f54166f5b0e294e9f4852
  | 6, 13 => 0x41b2742481116500361
  | 7, 0 => 0x707023b252420202a000e08240a0e2f0e3b1726032d2a3d130a020a13023513311703001a0726320e323102311b130832030a0413022513201726240417023d
  | 7, 1 => 0x17020a203231073b0210042604032a32170008031002000e073d17350e2a04260a2d100620042026342f062513020a3d3b030407251b0404022a2d2617042d02
  | 7, 2 => 0xa041026062034352c1002340a3420253b0035202d2403170e17022a103432021302022a0202070007130a0a042617082a0a261b080306042f3d2f1b13351320
  | 7, 3 => 0x2426022010030a20200a07020e3b171b0a242a002f3b2513340734351313080217310213130a133d3103322a0e3525032d24042f13083d201717243d26030826
  | 7, 4 => 0x61303200432063d030e020e26312a340e3d262a2a0817170608353526350e2a0304130726341003073204132f25201b0e31002513312307240217252f2a322d
  | 7, 5 => 0x31311026043b04102007340a07072a3b1b172d2424040332170202042a03202f020202040a342d130a3b090a173d26040726042f35260a1b241b071b252d1025
  | 7, 6 => 0x42d24172a070402263b060a26342a20202f250a34200620103b351b102a2f000213132a040400021334040731322a0e262d2f1b263517130a2f3d030a200208
  | 7, 7 => 0x3103
  | 8, 0 => 0x600000906060000060006060600000006000006
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_213 roots_213 8 s ws hint
  | 1 => checkCutEntry dom_308 roots_308 5 s ws hint
  | 2 => checkCutEntry dom_431 roots_431 6 s ws hint
  | 3 => checkCutEntry dom_496 roots_496 6 s ws hint
  | 4 => checkCutEntry dom_553 roots_553 6 s ws hint
  | 5 => checkCutEntry dom_600 roots_600 4 s ws hint
  | 6 => checkCutEntry dom_641 roots_641 8 s ws hint
  | 7 => checkCutEntry dom_650 roots_650 6 s ws hint
  | 8 => checkCutEntry dom_657 roots_657 6 s ws hint
  | 9 => checkCutEntry dom_662 roots_662 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_663 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_213 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_308 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_431 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_496 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_553 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_600 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_641 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_650 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_657 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_662 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_663 goalM u ys) : RunD dom_663 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_663 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 78 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 78 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 95 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 23 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 95 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 52 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 52 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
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
def RootG (s : Nat) := ((roots_663.map (· &&& dom_663)).sublists.all
  (rootCheck dom_663 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_663 roots_663 goal_663 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_663

theorem low_663 : Lower dom_663 roots_663 goal_663 10 := S_663.noCircuit

def dom_664 : Nat := 0xffffffffffffffff
def goal_664 : Nat := 0xfacd0dcdaadddddd
def roots_664 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_664 : Lower dom_664 roots_664 goal_664 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_663

def target (x : Fin 6 → Bool) : Bool := (18072116056693792221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_664.testBit r.val = true →
    roots_664.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_664.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_664, Avail mask256 roots_664 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_664 hfan 0 roots_664 roots_664 rfl hsup0
  set out := (execN C.gates roots_664).getD C.output 0
  have hout : out &&& dom_664 = goal_664 &&& dom_664 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_664.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_664 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_664 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_664).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_664)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_664).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_664 &&& mask256 = dom_664 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_664 = goal_664 &&& dom_664 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_664, hd63, hout]
  have hncT : ¬ IsConst dom_664 goal_664 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_664 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_664 roots_664 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_664, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_664 roots_664 0 roots_664 from rfl) hwsD
  have hL := low_664 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126883__k11_aux

theorem PEqualNP.Outside.V_meta_126883__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18072116056693792221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18072116056693792221 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126883__k11_aux.upper, PEqualNP.Outside.V_meta_126883__k11_aux.lower⟩
