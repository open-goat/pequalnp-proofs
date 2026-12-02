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
namespace PEqualNP.Outside.V_meta_126584__k11_aux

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

def dom_118 : Nat := 0x55
def goal_118 : Nat := 0x41
def roots_118 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_118
def pairsG : List (Nat × Nat) := [(4, 6), (2, 6), (2, 0), (4, 0)]
def r1sG : List Nat := [0x4, 0x2, 0x2, 0x4]
def r2sG : List Nat := [0x6, 0x6, 0x0, 0x0]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x20202000000, 0x40404000000]
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdce6f1eebeaab68521defe06
  | 3, 0 => 0xdce6f1eea6d650eb21defe06
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe2e0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa110885
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 7 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_118.map (· &&& dom_118)).sublists.all
  (rootCheck dom_118 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_118 roots_118 goal_118 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 4 := S_118.noCircuit

def dom_119 : Nat := 0x5500000055
def goal_119 : Nat := 0x4500000041
def roots_119 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_119 : Lower dom_119 roots_119 goal_119 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_118

def dom_122 : Nat := 0x55005500550055
def goal_122 : Nat := 0x55004500410041
def roots_122 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55000000550000, 36, 52)] (by decide +kernel) (by decide +kernel) low_119

def dom_127 : Nat := 0x550000
def goal_127 : Nat := 0x410000
def roots_127 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_127
def pairsG : List (Nat × Nat) := [(20, 22), (18, 22), (18, 16), (20, 16)]
def r1sG : List Nat := [0x14, 0x12, 0x12, 0x14]
def r2sG : List Nat := [0x16, 0x16, 0x10, 0x10]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x121212101010, 0x141414101010]
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa7ad64013e3cb7da320b76ef
  | 3, 0 => 0xa7ad640192141449320b76ef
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
  | 0 => 0xa0000110000088000050000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 23 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_127.map (· &&& dom_127)).sublists.all
  (rootCheck dom_127 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_127 roots_127 goal_127 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 4 := S_127.noCircuit

def dom_128 : Nat := 0x55000000550000
def goal_128 : Nat := 0x55000000410000
def roots_128 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_128 : Lower dom_128 roots_128 goal_128 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55000000000000, 18, 50)] (by decide +kernel) (by decide +kernel) low_127

def dom_131 : Nat := 0x550055
def goal_131 : Nat := 0x410041
def roots_131 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_131
def pairsG : List (Nat × Nat) := [(4, 6), (2, 6), (20, 22), (18, 22), (2, 0), (4, 0), (18, 16), (20, 16), (4, 22), (2, 22), (20, 6), (18, 6), (2, 16), (4, 16), (18, 0), (20, 0)]
def r1sG : List Nat := [0x4, 0x2, 0x14, 0x12, 0x2, 0x4, 0x12, 0x14, 0x4, 0x2, 0x14, 0x12, 0x2, 0x4, 0x12, 0x14]
def r2sG : List Nat := [0x6, 0x6, 0x16, 0x16, 0x0, 0x0, 0x10, 0x10, 0x16, 0x16, 0x6, 0x6, 0x10, 0x10, 0x0, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x20202000000, 0x40404000000, 0x121212000000]
def goalM : Nat := goal_131 &&& dom_131
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6cb3dce3
  | 3, 0 => 0x7618a19a36a2d282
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
  | 0 => 0xa000a110011088008850005
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a55a5aa5a55a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf0f0f0ff0f0f0f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xc369242b
  | 3, 0 => 0xc369242b1ebf1bc1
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
  | 0 => checkCutEntry dom_118 roots_118 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_131 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_131 == dom_131) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_131 goalM u ys) : RunD dom_131 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_131 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_131.map (· &&& dom_131)).sublists.all
  (rootCheck dom_131 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_131 roots_131 goal_131 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_131

theorem low_131 : Lower dom_131 roots_131 goal_131 4 := S_131.noCircuit

def dom_134 : Nat := 0x55005500550055
def goal_134 : Nat := 0x55004500410041
def roots_134 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_134
def pairsG : List (Nat × Nat) := [(18, 50), (4, 6), (36, 38), (2, 6), (20, 22), (2, 34), (18, 22), (36, 52), (20, 52), (2, 0), (4, 0), (36, 32), (18, 16), (20, 16), (4, 38), (2, 50), (18, 54), (2, 38), (36, 54), (20, 54), (4, 22), (2, 22), (4, 52), (36, 6), (2, 32), (20, 6), (4, 32), (18, 6), (18, 48), (2, 16), (18, 34), (36, 34), (20, 48), (4, 16), (36, 48), (18, 0), (36, 0), (20, 0), (2, 54), (4, 54), (20, 38), (20, 50), (18, 38), (36, 50), (2, 48), (18, 52), (36, 22), (4, 48), (4, 34), (18, 32), (20, 32), (36, 16), (4, 50), (2, 52), (20, 34)]
def r1sG : List Nat := [0x12, 0x4, 0x24, 0x2, 0x14, 0x2, 0x12, 0x24, 0x14, 0x2, 0x4, 0x24, 0x12, 0x14, 0x4, 0x2, 0x12, 0x2, 0x24, 0x14, 0x4, 0x2, 0x4, 0x24, 0x2, 0x14, 0x4, 0x12, 0x12, 0x2, 0x12, 0x24, 0x14, 0x4, 0x24, 0x12, 0x24, 0x14, 0x2, 0x4, 0x14, 0x14, 0x12, 0x24, 0x2, 0x12, 0x24, 0x4, 0x4, 0x12, 0x14, 0x24, 0x4, 0x2, 0x14]
def r2sG : List Nat := [0x32, 0x6, 0x26, 0x6, 0x16, 0x22, 0x16, 0x34, 0x34, 0x0, 0x0, 0x20, 0x10, 0x10, 0x26, 0x32, 0x36, 0x26, 0x36, 0x36, 0x16, 0x16, 0x34, 0x6, 0x20, 0x6, 0x20, 0x6, 0x30, 0x10, 0x22, 0x22, 0x30, 0x10, 0x30, 0x0, 0x0, 0x0, 0x36, 0x36, 0x26, 0x32, 0x26, 0x32, 0x30, 0x34, 0x16, 0x30, 0x22, 0x20, 0x20, 0x10, 0x32, 0x34, 0x22]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x20202000000, 0x40404000000, 0x121212000000]
def goalM : Nat := goal_134 &&& dom_134
def NN : Nat → Nat
  | 3 => 5
  | 4 => 32
  | 5 => 40
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x51573da232aef98d1aa819d40bde150d0448f925
  | 4, 0 => 0xf84595e7f4e0b624f318b035f2e769b2f157a10eee836655de7dd6f1dbe76e3fcf597d5bc47690efbd9da288b6aed16fb1d3b99ca5f2993ea53319e0a3d5e392936127be8c2ada488845ef4186db5a4e86cf1a5b7d22532a78cfad076087719859df478b3582d2573024f3cf2bd60b26226c4c320caf28a8084b254b050c8df6
  | 5, 0 => 0xff2f4bbffeaefa9bf5222b96e8206d5cc6128805c04c7a35bd9da288b9d88637b92e67d4b433e394ade303bba3d5e3929f7c71e19e5a2b7996d42558908c04a88e9f8cac84e0479784af011484926c83804afdb770456e53659cd088656b8a0562e79b90610786a85d3dccc25101f7444e3029dd359d7af4347141ab1ff693541df271aa175ed009165a03e50ee9ea8c0bf184be0b24ce3b0a7aafd803e5f12b
  | 6, 0 => 0x86e9c2f8359d7af4165a03e5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1e6cf301a1c3375640b401d60730171c33
  | 4, 0 => 0x1d5931d0074c1c3402154f1d1d58f2c7501e54f290058a0c0401e75c3d007d63c7401d59011007953c7401d6cf1d005870c0475640a0d4070f1c0400f1c1011d5881c35
  | 4, 1 => 0xf1c5010074f347401d5470d0075c1c3401d44f1d007470c1401d1c50d005923c7401d6470d0001a3c730163c7011d58f282501f58f29003cc1c0401a3ca1d007561c34
  | 5, 0 => 0x1d5903c7501d3ca1c150217563ca501d3ca1c5501d5943c750007563c7401d58f387501d5943c8500074f307401d58f284501d58f287500058f28040217563c750207563ca501e7563ca501d58f1c65
  | 5, 1 => 0x1e7563c7501d5903ca501d58f1c350007561c3401d5943ca50163ca1c0501d58f207501d58f1c057563ca1c360007553c7400075c3c7401d58a1c3500074f1c1400074f1c5401d54f287501d70f2875
  | 5, 2 => 0x1d58f283501d3cc2875000756283401d58f288501d58f1c4501d58f247500058f1c040207563c75
  | 6, 0 => 0x7563ca401d58f1d1d58f2875
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a000a1400140000000028002000280020500000005000008a008a008a008b1001100110011220022000000004000400040004022002200220022440044000000008800000088000100010001000100a000a000a000a040004000400040002a8000002a80000000550055
  | 1 => 0xaa00aa0080008154015400440046a802a8000000055004400550044aa00880088008954011000000002a8002802a8002d5000500050005aa000a0000000154000001540002a80000000000054005400540054a800a800a000a150015000000002a0022002a002251005100510051
  | 2 => 0x2a802a8028002855005500440044
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbb976f0db8db2c21205202102212201908104108844032102082110446890f24724d288d121e48e49a4000000000000000000000000000bb976f0db8db2c2120520210221220190810410885dcbb786dc6d96446890f24724d200000000000001cec6b52fb675777b7eb7f7bf77b
  | 1 => 0x10902901081109772ede1b71b6584240a404204426637697b2bb379446890f24724d20000000000000331bb4bd95d9bca234487923926900000000000001189ca56824c54400000000000007fffffffffffffbb976f0db8db2c2120520210221331bb4bd95d9bcddcbb786dc6d96
  | 2 => 0x2ee5dbc36e36cb2a7c5cf9a79aed
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x40cb8015fe83bc809700013d0611032e0057fa0ef2060c0007d01d0bfbfffff7ffcff453f032aff01fe887e06007e0128045c00abf405e5d607e6a807f009ac0145500260145803982018c020200000400180bf347fea017c423a40fcd400f8023829c67c1271708403a2ab0365a
  | 1 => 0xefff8bbfff93fffeffffd53ffe97bdfe2eaa7e4d2f9ffc7fafff1ffe3ff8bb5ff83ffc6ff17413f0697ffd7ffabedff8ffbafff54dbfa1ef758baa9b1342e3eb1cc1f6c74585d628826c0c0f16fc0caffc1ffe2df8195ff83ffc4bf03013f06978b7e0657fe0ffaef5ff3fff7fde
  | 2 => 0x3bffe2efffe4fff7ffc5dfffc9ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x28408000a1010002840000091020002440400061020001840400061000000840c00021020000840400021000000000c0000002000000040000000
  | 1 => 0x3400920100230404004910000120404000e101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 34 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 2 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 34 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 34 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 34 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 34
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
  | 3 => 7
  | 4 => 64
  | 5 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd184ab20c47690efb8973ce2671573b3608756c215c2d8f30fb59241
  | 4, 0 => 0xfaa33010f95965dff9186b44f73ee142f5222b96eb596dc4dd77224cdcb9cecdd9923745d62c8f9bd5fb4918d19745bbce3f5e09c3bbf3bec191b657b26d5cc1ac8563f6a69ffa60a20169769b8263d29764f30f9455c58293de853c8987528686e9c2f884e0479784af0114804afdb77a5915557979cb6a7731d8b775c83d3d726fabba70456e536f3eb9ae6d2af4d467da90a6677c9a7a612114bd5dfb70ac59976d4f5553b25c5467153f50b521724a361bce4991ddeb4464f8394433b1b63fcfae593ca5b5c83ca0e4b837a680ac359d7af42fca1ef52d33b643290ccd51247bf53920a5c55f1f8ba60d1df271aa1bdeacd0163052760ee9ea8c0ce06f2b
  | 5, 0 => 0xe7242968e1d84cacd62c8f9bd5fb4918d19745bbcf0cd7f9c191b657b6385b37a56c3aed9f5e47599f2d00d69ac8fd798ac36e1586e9c2f885bd89af7dc08ff57dbd7afa6f3eb9ae5532392f541ff2e94e11ff554de0b8d2497cb575397726113870716c2c7132f61198c2390784a33b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1cc739e87
  | 4, 0 => 0x2100d4910694d6e2000220800398c4090c4130802122f300cf698842350a400e62a0662280439207
  | 5, 0 => 0x20c02000060000000464100662188401860
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 5 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_128 roots_128 5 s ws hint
  | 3 => checkCutEntry dom_131 roots_131 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_134 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_128 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_131 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_134 goalM u ys) : RunD dom_134 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_134 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 32 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 40 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 40 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_134.map (· &&& dom_134)).sublists.all
  (rootCheck dom_134 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_134 roots_134 goal_134 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_134

theorem low_134 : Lower dom_134 roots_134 goal_134 7 := S_134.noCircuit

def dom_182 : Nat := 0x22002200220022
def goal_182 : Nat := 0x22000200200000
def roots_182 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_182
def pairsG : List (Nat × Nat) := [(5, 21), (1, 33), (17, 21), (37, 53), (17, 49), (37, 33), (5, 53), (1, 21), (17, 53), (1, 49), (17, 33), (37, 49), (5, 33), (37, 21), (1, 53), (5, 49)]
def r1sG : List Nat := [0x5, 0x1, 0x11, 0x25, 0x11, 0x25, 0x5, 0x1, 0x11, 0x1, 0x11, 0x25, 0x5, 0x25, 0x1, 0x5]
def r2sG : List Nat := [0x15, 0x21, 0x15, 0x35, 0x31, 0x21, 0x35, 0x15, 0x35, 0x31, 0x21, 0x31, 0x21, 0x15, 0x35, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x252525212121]
def goalM : Nat := goal_182 &&& dom_182
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb360ccca4ceb3cbe
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880088000000022000000220000800080008000802000200020002
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x28280514b8694796
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdf7aebdd61cd9e32
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_182 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_182 goalM u ys) : RunD dom_182 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_182 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_182.map (· &&& dom_182)).sublists.all
  (rootCheck dom_182 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_182 roots_182 goal_182 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_182

theorem low_182 : Lower dom_182 roots_182 goal_182 4 := S_182.noCircuit

def dom_237 : Nat := 0xaa00aa00aa00aa
def goal_237 : Nat := 0xaa008a00a00080
def roots_237 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_237 : Lower dom_237 roots_237 goal_237 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 5, 7)] (by decide +kernel) (by decide +kernel) low_182

def dom_243 : Nat := 0xaa000000aa
def goal_243 : Nat := 0x8a00000080
def roots_243 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_243
def pairsG : List (Nat × Nat) := [(5, 7), (1, 33), (3, 35), (3, 7), (37, 39), (37, 33), (5, 39), (1, 7), (1, 35), (3, 39), (3, 33), (37, 35), (5, 33), (37, 7), (1, 39), (5, 35)]
def r1sG : List Nat := [0x5, 0x1, 0x3, 0x3, 0x25, 0x25, 0x5, 0x1, 0x1, 0x3, 0x3, 0x25, 0x5, 0x25, 0x1, 0x5]
def r2sG : List Nat := [0x7, 0x21, 0x23, 0x7, 0x27, 0x21, 0x27, 0x7, 0x23, 0x27, 0x21, 0x23, 0x21, 0x7, 0x27, 0x23]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x252525212121]
def goalM : Nat := goal_243 &&& dom_243
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb52dbf267062b2d0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000000a0000000a088000000882200000022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2830b871060cf9f3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdf7662d9ebdd1422
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_243 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_243 goalM u ys) : RunD dom_243 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_243 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_243.map (· &&& dom_243)).sublists.all
  (rootCheck dom_243 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_243 roots_243 goal_243 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_243

theorem low_243 : Lower dom_243 roots_243 goal_243 4 := S_243.noCircuit

def dom_329 : Nat := 0x3300000033
def goal_329 : Nat := 0x300000001
def roots_329 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_329
def pairsG : List (Nat × Nat) := [(1, 33), (1, 0), (37, 33), (4, 0), (36, 32), (36, 33), (1, 32), (4, 32), (5, 33), (37, 32), (36, 0), (5, 0), (4, 33), (5, 32), (37, 0)]
def r1sG : List Nat := [0x1, 0x1, 0x25, 0x4, 0x24, 0x24, 0x1, 0x4, 0x5, 0x25, 0x24, 0x5, 0x4, 0x5, 0x25]
def r2sG : List Nat := [0x21, 0x0, 0x21, 0x0, 0x20, 0x21, 0x20, 0x20, 0x21, 0x20, 0x0, 0x0, 0x21, 0x20, 0x0]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x10101000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_329 &&& dom_329
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2efdd135
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3300000000c0000000c2200000022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x118d3fde6b47
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd40001125
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 38 (i % 16)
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

def dom_334 : Nat := 0x330000
def goal_334 : Nat := 0x210000
def roots_334 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_334
def pairsG : List (Nat × Nat) := [(17, 21), (20, 21), (17, 16), (20, 16)]
def r1sG : List Nat := [0x11, 0x14, 0x11, 0x14]
def r2sG : List Nat := [0x15, 0x15, 0x10, 0x10]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x111111101010, 0x141414101010]
def goalM : Nat := goal_334 &&& dom_334
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd81abd80c2816dc8c0b0ab08
  | 3, 0 => 0xc2816dc8c0b0ab08ab175b50
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x8238b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000022000044000030000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 22 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_334 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_334 == dom_334) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_334 goalM u ys) : RunD dom_334 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_334 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_334.map (· &&& dom_334)).sublists.all
  (rootCheck dom_334 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_334 roots_334 goal_334 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_334

theorem low_334 : Lower dom_334 roots_334 goal_334 4 := S_334.noCircuit

def dom_335 : Nat := 0x33000000330000
def goal_335 : Nat := 0x33000000210000
def roots_335 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_335 : Lower dom_335 roots_335 goal_335 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33000000000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_334

def dom_336 : Nat := 0x33003300330033
def goal_336 : Nat := 0x33000300210001
def roots_336 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_336 : Lower dom_336 roots_336 goal_336 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33000000330000, 5, 21)] (by decide +kernel) (by decide +kernel) low_335

def dom_340 : Nat := 0x330033
def goal_340 : Nat := 0x210001
def roots_340 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_340 : Lower dom_340 roots_340 goal_340 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x330000, 5, 21)] (by decide +kernel) (by decide +kernel) low_334

def dom_343 : Nat := 0x33003300330033
def goal_343 : Nat := 0x33000300210001
def roots_343 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_343
def pairsG : List (Nat × Nat) := [(5, 21), (1, 33), (17, 21), (37, 53), (20, 21), (36, 52), (17, 49), (20, 52), (1, 0), (37, 33), (4, 0), (36, 32), (17, 16), (20, 16), (5, 53), (36, 53), (20, 53), (1, 21), (17, 53), (4, 21), (4, 52), (1, 49), (36, 33), (1, 32), (17, 33), (4, 32), (1, 16), (37, 49), (17, 48), (5, 33), (37, 21), (20, 48), (4, 16), (36, 48), (37, 52), (17, 0), (37, 32), (36, 0), (20, 0), (5, 0), (4, 53), (1, 53), (5, 52), (4, 33), (5, 49), (20, 49), (17, 52), (1, 48), (36, 49), (4, 48), (36, 21), (5, 16), (17, 32), (20, 32), (5, 32), (37, 48), (36, 16), (37, 0), (1, 52), (4, 49), (5, 48), (20, 33), (37, 16)]
def r1sG : List Nat := [0x5, 0x1, 0x11, 0x25, 0x14, 0x24, 0x11, 0x14, 0x1, 0x25, 0x4, 0x24, 0x11, 0x14, 0x5, 0x24, 0x14, 0x1, 0x11, 0x4, 0x4, 0x1, 0x24, 0x1, 0x11, 0x4, 0x1, 0x25, 0x11, 0x5, 0x25, 0x14, 0x4, 0x24, 0x25, 0x11, 0x25, 0x24, 0x14, 0x5, 0x4, 0x1, 0x5, 0x4, 0x5, 0x14, 0x11, 0x1, 0x24, 0x4, 0x24, 0x5, 0x11, 0x14, 0x5, 0x25, 0x24, 0x25, 0x1, 0x4, 0x5, 0x14, 0x25]
def r2sG : List Nat := [0x15, 0x21, 0x15, 0x35, 0x15, 0x34, 0x31, 0x34, 0x0, 0x21, 0x0, 0x20, 0x10, 0x10, 0x35, 0x35, 0x35, 0x15, 0x35, 0x15, 0x34, 0x31, 0x21, 0x20, 0x21, 0x20, 0x10, 0x31, 0x30, 0x21, 0x15, 0x30, 0x10, 0x30, 0x34, 0x0, 0x20, 0x0, 0x0, 0x0, 0x35, 0x35, 0x34, 0x21, 0x31, 0x31, 0x34, 0x30, 0x31, 0x30, 0x15, 0x10, 0x20, 0x20, 0x20, 0x30, 0x10, 0x0, 0x34, 0x31, 0x30, 0x21, 0x10]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_343 &&& dom_343
def NN : Nat → Nat
  | 3 => 9
  | 4 => 139
  | 5 => 234
  | 6 => 35
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xefbd5631beb300589cd3bbf69c24f1e872b4fd586901d2695754d7b54f26a75e0c62aca2
  | 4, 0 => 0x6e31e6366be0a4906ac7a52c66fe9c49663dda6561d0f64b5cee09695942fd6757a3a01d556f635e549187e8520d251a5205003450ee199f4ee1745b4e29e9ba4da21ff34cd340b74ba3b053479fba344611f2b542171971413383ba3fd276c93f3f25cb3eb70b303ae4f2d23a49d6063a3a5dff38b4157937b37cad36afb86c36364abb2f72f4222e9e800f2e6907502ddb9a4d2d75759b2c3efd262c0b04cb291ca9d428c7d7f226c37ae5260e56e2255e63a323b1ac9222d1617b1fee04c01d86f82f1c0e0ae21b12bbda1b041e101aaf104c1905ae7015eb53f415b9b4c4147c9ab510342a6c0ef3f9f20b93ebb10768d93f0610457803132b3c029142bb
  | 4, 1 => 0xeb086ee9ea63d8b0e7e0fe91e4dfa44be2969545e28364f9dfd23dd9de02e8c5dd735a3ddd37077dd85f956ed6f4792ed635a55ad3542b69d0670042ce09c21dcd200c19c5e526f7c28e98c9c15a5967bd5ee795bc046943b7dc9e61b3e56f27b33224d5b01adbd5ac182bbcaadfc946aa9af9caa9fe9584a8dbf73aa1586ee8a15505b59deac4ab9987c24a98c852d7977287c1975919d9970e5b5896bd27ea95af6d39930e45a89224398890ae8d2f906503ed900ebce98df385a88cdb4f1a8a50030388e149c4883b44738790e5ce850e0baf8498d97b80c24fa87fc3a2637f451db67a41eb767a1270a779351234783c844676e90e7574c8075b7454769c
  | 4, 2 => 0xfdee549cfcf4aeaafbce4b41f5bcdcb7f3ecd472f30d8aa2f1ee64d2f072736befae41fcef7816d2ebcdda56
  | 5, 0 => 0x4217197140bfce8c3f31e3973b7ac2f33a4ee8e83a0d0c6c39e77a4b38757c8237ccb90c3705655b36364abb351cceee331e176b327f83aa2dec35e62b036c1e2ab2403f27e0b94527ab1d9b26eefdce26ab0c9825b902d22565e2c3250de9b424a02f0b22d1617b2160a34c2137b913201ece1c1fd7d42d1fd67ffd1e0a0de61d86f82f1d2fb9c51b041e101aa851ce18bfa49a15b9b4c414fa455113e5bcc012082b0311e15fb30eb0ab080e8389b50e4fbeb20e08a1950d16f04c0cbdc1b70c7f8a400c3214040a10324e096641bc090d41940857a374077bc7cd075c4b44049afbc3046d36ed0464d099030df0d6021496b7015f101e013ffe29009ebb8a
  | 5, 1 => 0x840d9e81839acbb983155a177f1e82e97eed98e47ec335357e6526017e4ddff67ca1684c7afae4f779d4199d79a8069b7697e296755b8ceb752131fd745d9d4f7324b6c271eecf31714b851a701ec6ec6fb9df936f7981466c433f4a6bf8c6ec6be034766bbd76846b137e656898884a68903cd067ffccd06718e0e1665c001165a4c4fc6412f10b6338793b61bb8757611196c5610f55656005355a5b16fdfe5a692c0c574ddc63570c449d56d8ee6f556f635e556bfe4954573df55446b9bf52966ff252006d105157a5685052d9444f861de34b4206824b2c5c114a2f72cd492ba604488595d947d7c578479fba3445e46cea45b9884242622f6242386d6c
  | 5, 2 => 0xced67d7ecd200c19ccda0243cc03b751ca5bdc34c9d4126dc90de6e3c7ab57cbc7983d17c4bc4374c48ddc12c3d1acaec2f7c45dc24dd3cbc1efc497bf0a5919bddb19f2bc046943b6f920bcb6b6e9ccb4cc497fb3e56f27b3a07328b39692a6b3466e8cb2683d35b10327e4b02fd033afc842daafb0f63baf6ad30caf1e1b92adfc0540acc8ba1ba933f049a86b5994a7355e98a59b46f6a3337ebaa190561da15505b59f681b2d9f0353f59b6fabe69b0fbba79a3c006099a3f2869736108a96cc6dd9943c833c942fdf56926ebcf5921d466e921a22e591ca0f41918704c69182048d90b03f1690ae8d2f8ca570e38c661ce68840b692866cda1285b4a40e
  | 5, 3 => 0xff509277fce8ca3bfc8c3b0bfc554187fbba17ddfb507563f9d3e5ebf6446321f51992a0f46e76c0f38331f8f3669ec0f31b00eff14015edf119d7b2efae41fcee276a15eddc3f9ced8c8b58ec8fda2bebf5aca1ebcf6e66ea63d8b0ea50a864e9a21e54e7ef68fee0222593dfa16307def65ed0de02e8c5dac0af20d91ffbe3d6ebbf24d6c7ad02d69b1e86d5972a32d4969b93d420e6cad2246b8fd1a155d8d17d43b6cf1e7bb9
  | 6, 0 => 0xfb507563f5d9f915e7ef68fee28df28bd6ebbf24d1a155d8c3d1acaebb63d611a7355e98a2dcff129f0353f59c09c6a79a3c00609736108a8e3a1d7d8ae29d8280ccee3d7e65260177ec0a576d7208676d4bca2c6be03476531db19e52f99f7c5052d9444e565e094b506e3343ca2f91327f83aa2f78610622d1617b1d86f82f15d5e50012fe6053003f90fb
  | 7, 0 => 0x9f0353f5531db19e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 39
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x13a3923ab09b924ab08d1249c9cd1349d09ba34a93939340151e2d30152342301528c93
  | 4, 0 => 0x139727348027423049005478b8520084689074016612e02802ac25c69004e445092005c9cd07401527121480271a242500549cc57200a93a0ae49d09ba024a02cbf5c8900549d249200af393924
  | 4, 1 => 0x13a49a2480274930490058aeb93a0092689074013970a02802a425c11005ca8f17200b338d09401467493480274c80690059af0172005c283814015e73f2480211c3449004e8468920084b91054
  | 4, 2 => 0x9d1120e80212e440900555c9d12009c6890a4a93a12e26a027315c69004e60b8d20034485074015e72e288027415c69005584dd720062b8d0740138d141280274c3429004e80689200b35d70a4
  | 4, 3 => 0x15272724802746846900549ca93a0086b838140166bc25680271a2849005484a49200a939709401517294e80272744490054a3097200b33a49a4013a41a24802ac2444900579cb862009ce11124
  | 4, 4 => 0xb91140e802a2e141d27426e8892809cb9381401089070280171a121d00549d0172005c9c381401527495c802bd584b9005484f0924e84b8d1350139fa22493a11f3449405478b93a009cd570a4
  | 4, 5 => 0x13939a2480272a4e69002734483a4e84dcf925015e74924802a4e84b5004e5c685a009d2970a40166bc224802a4f84b9004e64b93a00a93970a40166bae4e802a2e4e950045846892009d089014
  | 4, 6 => 0x15612e44802731344900385c883a00ab09dae4015e12e0080171a141d00549eb852009d0171a40166bbf5c802c5784b900405c683a00a9397144012571a0e802bce5c9900579c4852009314d124
  | 4, 7 => 0x155f2e44802a4e5c9d005484483a4e4e88d12501517270e8024a2241d005496f172009cb8d144013971a1e8028ce92890054a30892009d08d08400b8d140e8027426a490050846892009cd57274
  | 4, 8 => 0x2a2e522900435c683a009d08e924013a54224801112141d004e88689200aab910a4013a52e4e802a4e8449005484b832009d011124
  | 5, 0 => 0x13a1315c69404e84b8d065013a13b5c81404e76b93a2500027425c05005aa93a12e5016612e5269404e5c88d0a5013a11a241d404e84dd7225010971a0e19404e84b95a25013a1345c69404e950971a5000212e0e05004e9308d125
  | 5, 1 => 0x272e4e6900549d09bae5000211a241d004e5ca4d0a5016672e4e6940005c9cd074013a1375c7d40009d3211a4013a11a24294000b35e12e4013a13b4449404e84889105013a12f5c6940425c890075016674d8469404e5c9cd0a5
  | 5, 2 => 0x109722241d404e72b93a25010971a2c1d404e5c9cd145013a11a2e49404e5c9d11f501467425c894000af3970a4016613c5c6940009d08d1240139727345d405584b911f5015272e3429404e849d1125015274b84b940599d08d125
  | 5, 3 => 0x27315c69004e84b910e5016e7423449405a9d0971a5015274d84b9404e84b8f1a5016e72e4e6940589d0971a50139e2e342940529d0971a500027493449004e84cd71a501397ae3429404e84b9112501527425c0d404e8488f925
  | 5, 4 => 0x13a11a2435404e84e97225013a1375c59404e84dd71a500027426ab900549d097125012e12e341d404e84b8d045015e7425c9d40426eb8d07501527425ca940009c6890a4013a4ae4449404e84b8d005010971a0e1140549d09eae5
  | 5, 5 => 0x13612e341d4000a909707401667405c89404e84b901a501397274469404e84b8d035015a7425c8940549d0970a5013a11a2441404e5c8890a5013a1244449404e84d971a5000272744490059af097225015e7425c7d404e5c68b0a5
  | 5, 6 => 0x16672e442940009d2a12e401467425c6940005c88507401527425c5d404e990971a50172a4e84b940579d09fae50002a4e84b9004e849cd125016272e4e8940579cb910a5015212e526940009d0172240166a4e84b9404e8488d125
  | 5, 7 => 0x2bce8449004e84dd72050109dae441d40549d08d125016612e34654000af397274013a12e3449404e850171a5013a12e5069404e84b951a5015272e4e69404e84a4d125010971a241d404e84f571a50139bae3429404e5ca539a5
  | 5, 8 => 0x13a13c344940425c9d1075013a12e4485405984b8d075000272e4451004e5c68c8a5013a4ae3449404e84b961a50139e2e4e6940425c6838150002a4e5c29004e84b8d0e5000272e3425005ba93a12e5010971a141d405484f171a5
  | 5, 9 => 0x1397273459404e5c9d29a501467424449404e84b8d145013a12e447d404e5c685075013971a24294000af39fae40002727344900425c88f87500027425c69004e84ed71f5010971a2e1d40599d0971a5013a1224049400084b8d074
  | 5, 10 => 0x13a11e344940005c685074016272e4e6940559d09722501527425c9d40009d0171a401399ae4e69405b84b8d075013a11a2c4940009d2571a40139727444940579d0972b5013e7425c69404e76b910a501527425c8940599d0171a5
  | 5, 11 => 0x139bae4e694000ab097224016672e4e89404e5c88f8a500027385c8900005c9d1074013a12e3669404e5c68b8a5015e7424449404e84dd7175013a122243940009cb8d0a4015e7425c8140579cb93a259d09722344980599cb8d0a5
  | 5, 12 => 0x109727341d40579d097125013a1355c6940009cb8d1440109722341d4000a909729400027424449004e9708d125013a12e3441404e5c9cd155013e72e3429404e84dcd1250166742444940009cb93a24013a5ae4e69400084889074
  | 5, 13 => 0x15212e341d404e6ec571a5013a12e3e69404e9b08d125013a11a32494000a93a1124013a12e4479404e5c6cd0a5014e7425c6940589d097225013a6ae4e69404e5c9cd1950002a4e5c9d00009d251124013a11a2445404e84b939a5
  | 5, 14 => 0x139727341d404e5c9cd125013a5bc5c6940549d0971650002722242900549d0971a5013a12e44014000a909e2e40146742344940009cfd7224
  | 6, 0 => 0x9d3612e34b3a12e346540549d0972009d0972249d2e12e34b3a1375c696cce84b9128084b91074af3a12e44b3a12e444967425c68b2809d08d12401397273493a12e4481674278b8d280af3a12e4
  | 6, 1 => 0x9d0972234a027424449004e5c9d12009cb8d0a4b73a12e34b3a12e447d67425c68ba809d0971a49d0972744b667425c6940425c683a4e84b8d0a59d09dae44b3a12e341d67425c6892809cb910a4
  | 6, 2 => 0x1527425c6967425ca4d2ce84b939a5
  | 7, 0 => 0x9d0971a49d097224
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x800cc000800cc20002000200020400040004000400033001100330000cc000c00cc00033000000330000c0000000c0000030003000300000000cc00cc000000033000000000000c800c80000000300030000000008800880000000130013000000004400440000000030003
  | 1 => 0x8000800080008130013001300134c004c0044004530013000000004400cc004400cd10011001100114400440000000110001001100014400000044000100010001000104000000040000030033000300330c000c008c008c30003000300030c000c000000003000000030000
  | 2 => 0xc000cc00c000cf0003000300030c000c000c000430003000300000c000c0008000830003000100010c000c0000000030001000300010c0000000c000030000000200000c000000000000230023002300238c000c008c000e2002200220022880088008000822000000220000
  | 3 => 0xcc0000008800033000000200000cc0000004400033000000000000c800c800c800cb2003000320030c8008800c8008b2000000320000c400c400c400c71003100300030c400c4004400471003000310030c4004400c400471001100110011c4000000c400031000000300000
  | 4 => 0xcc00cc000000cf3003300000000cc00c000cc00c33003000300030cc004400cc00473001100110011cc000c00cc000f3000300330000cc000c0088000b3000300030003cc000c000000033000100330001cc000000cc00473000000330000cc000000c400033000000300000
  | 5 => 0x33003300330011cc00cc00cc00033003300310031cc00cc00c000c33003300300000cc00cc0088008b3003300220000cc00cc008000833003300110011cc00cc004400033003300100010cc00cc000c000f3003300010001
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbfbfbf7efffdbede10430820569845180000000000000007fefbff7eefbefbbbfbfbf7efffdbedf7f3e7eddbbeb3caede78edbb52c67148410c20815a6114678f5ff936f7eebae80c181224414c351e3d7fe4dbdfbaebb86a3dc1a219649128b1ad106b4ca28eb0cbad265efcd75941114a0c10c92480410c20815a61146
  | 1 => 0xa5902928d0008412b4dfadae5ffef7d949394b1c12cd6580105002200408820ffdf7fefddf7df76a49ca58e0966b2c008280110020441020202040800120904040408100024120a49ca58e0966b2c10101020400090485fdfdfbf7ffedf6f28b1ad106b4ca28e10430820569845180000000000000000010400811041044
  | 2 => 0xffdf7fefddf7df77efbcf7dfa967bae75d394bbe52cd75c63a52076c841aab8a79a296cd0819453ae9ca5df2966bae21c2801b24204514292729638259acb04040408100024120000000000000000000000000000000056d8d69c7da6534f082184102b4c228d5b635a71f6994d3e9640a4a340021048010400811041044
  | 3 => 0x2080102208208800000000000000010101020400090480000000000000000ffffffffffffffffeffdf7ffed77fbf7b7c7b6e7ed3b9efa0306048910530d4f7de7befd4b3dd73efbcf7dfa967bae75d394bbe52cd75c7bef3df7ea59eeb9524e52c704b35960a49ca58e0966b2c10101020400090482020204080012090
  | 4 => 0xbf9f3f6eddf59e570e1400d9210228a3dffbefffdaeff7efbef3df7ea59eeb9526ed2d726bb79e8a49ca58e0966b2c121871244ad398eb20306048910530d4082184102b4c228c104308205698451800000000000000020306048910530d45064d293263a69a880c181224414c3510101020400090482020204080012090
  | 5 => 0x6bb7697fdb5dbefcc76ac0fdb28b75f9efbcf7dfa967bae7df79efbf52cf75ce3a52076c841aab8afbbad7cfbcdb6df0e5500f9651269b29e68a5b34206514eba72977ca59aeb8c74a40ed90835571ae9ca5df2966bae23cae11f2ef34db74385003648408a28
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x54e271f057c01e84a004e000a580090a9fd407dcb401e80637808f927c03f02c6f011f24f807e0489c023e08f003c08000000000000000637808f927c03f02861801d288146a2b043000051028c05400200002005000a80040000400a0015000800008014002b0c2003a41000d402184007482001a80430800e904003500
  | 1 => 0x80600801f803bffeff3feffc0ff8bffdfe7fdff81ff13cf3fc16bbf00ae2eff599ff6fa07f455feb13fe5a40f680a79620b4948045057fac4ff96903da0ab15880f2820614010011010004002802002202000800507bfbb8fbbfe03f42f7ff71f7ffd47eafefeee3eeff80fd09c79dc095df00521598bb0039c203040
  | 2 => 0x4ce89ff8c7bf9f7e10111c11007f02f42022382200fe05e84044704401fc0bd08088e08803f817a10011c10005702a02002382000ae05404044704401fc0bd08088e08803f817a10111c11007f02f42002382000ae0547bffbbfbffefff5ff7ff77f7ffdffebea014ec01a5bf097d4029d8034b7e12f88053300482fc05d
  | 3 => 0x390fee0db07f81fa721fdc1b60ff03f6ec5fb83ce1af8741c83f7069835c0e8580afe08d2ff85fe3015dc1120ff03f5602bf8234bfe17f8c057704483fc0fdaffd8fffad3ffb7a53db1c5b4a7f22f6bfd63ffcb4afed4558ec707d41ff0bdaffd8fffad3ffb7b5feb1ffe5a57f6a2ac76383ea0ff85e9486c706d01fc0bd
  | 4 => 0x7de7fffd77eb9fd4f3cffc5aefd72baaec7fb83ee1ff87e9c87f706d83fc0fdbfffefffbd7ffbfb7fefdffe7ad7f7a3ffffffffffffffffdffff17fffffaff79effe2df7ff95ffffeffffeffd7ffa9e79ff8b5dfae5755ffff7ffdebffdfdbf1fefdfb87febfb763fdc1f70ffc3f6ec7fb83ee1ff87e9c87f706d83fc0fd
  | 5 => 0x7ffffffffffffffffbfffe2ffffff5fffffffffffffffffde7bff8b7dffe57fbcf7ff16fbffcaff79effe2df7ff95fef3dffc5befff2bfde7bff8b7dffe57ffffbffffbff5ffeafbf7fe2f7febf5d4f3cffc5aefd72babffdffffdffafff57ffbffffbff5ffea
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x50820002840c00142040009102000408200018410000c206000610200010820000840c0004204000000400000018000000800000020000000
  | 1 => 0x24812404004910200240820012040c001c206000d103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 93 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 29 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 93 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 93 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 93 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 93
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
  | 4 => 127
  | 5 => 196
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc9b2846da3b0641e
  | 4, 0 => 0x777dbb9176f5f1ca74eef24072f5d4b671eecf317106146e701ec6ec6fde8c906ecbdfb46dee32b76be034766b26cbec6a218bc667ffccd0679ee58366829ade656b648c642983f36412f10b61477da7603289655eb557735c034323585c042a5572cc91556d21fe53fdfcb553daeb61531db19e5022b8b24f861de34d9fde934cfe35604b506e334b28b90148557547483c746e47b8da78463a4c8641a702df40807a8f405419173ededbe53a881b3039f1a3cd38b33724387c2c1b27a8300423f8ea39220890601d8a61621d40a6491b39a6bf16417e8b1521ac2d13e5bcc013a47a3b118b18af0c1879550becd450090d4194062782c3013ffe29003f90fb
  | 4, 1 => 0xfcdcb627fbba17ddfa2014bdf8724d90f66d6d31f6446321f631771af46e76c0ef982e8deea029c6ee54bba8eda259eced93d0c0eca13355ea50a864e8a8c40ee0c29d41e0256274dff0feb4dd797021dce2359bd91ffbe3d6ebbf24d1a155d8d19f1478cf1e7bb9ca5bdc34c9d4126dc9d1d10dc8001a69c4dddc6cc44e8815c3d1acaeb53d98e6b2683d35b00f264aaba4e69caa5e06b6a7c6f7bfa768857ba1bf94fea190561da0ecddce9fe39f0c9fc08db89f0353f59bb4799e99c312b29736108a9637aa2e921d466e8c661ce6870237cb86dfe5ab84bc4f9f840d9e817ec335357c405b167bc3854f7a395b8c79be6d6977ec0a5777beefcf
  | 5, 0 => 0x56f75cbb56ce8db556aba0ff53d09ebf531db19e52f99f7c4fd3e7194e565e094da9cebe4d8e01644c97e02a4b506e334ae6cb8249993ea3498305ba46891a9e45c804bc459c623643ca2f9142547b2640807a8f3bfcec263b9440633aa43db93a8737bb3a28aaad39526b1838047cdf352615a434e74be632683d9f310eaa3a30eb0bad2fb744172f7861062e4515e12e3039ea2dc26444294166cf28a6d1822877faf822e366a2218c6610216627d51f23d96e1ca013171b1623371ac65dad19ee6e7719bf22a515d5e500154d8b38147cf6c512fe60530ffe99410ee4b6930d5c6fa30b5e20870b311ce80ab42ff50713fd2505a104c60220c818003f90fb
  | 5, 1 => 0xa95d150ba74f3805a65cc303a55a7396a3bc34fda2dcff12a122077da0100a4a9f665ec99dbc7bfd9cd07d699c09c6a7987d8281957ee0fa94c44d039478ed019459893a92406120917461428fbbe6888fafd1e88e3a1d7d8c6ad9ca8c308bbb8ae29d828ab57c2f8a18879d89e3d40188b0f93c87e0c91e853421cf84804e4e84634850836685f682e2c01580ccee3d8072b6c97da86cc17d28448c7cd0ae047ccdac8d7b9ce66e7999797777ec0a5777c7f835743a9d59737cab926f7e33ba6e3242466d7208676d4bca2c68a49cea66829ade65d410ce657e86c164f671a06456366d60e317c45c85b73d5ba45e105aca58ea59b5a49f5716361b571385f8
  | 5, 2 => 0xf8724d90f6f7bcfbf6c43e4cf67c8d0bf66b4e06f5d9f915f34c4140efae9e0cef765a83ee0cb5aaee01d7f4ead6dbdcea30e67ae7387514e5e9db8fe51af4b3e392beafe28df28be25f738ae2092b43e09e5e4be0322ecae0022bb9e0020de7dfdb40d4dd5bc478dd5a0399dcc1f4a4db095b77d8ba8cb4d8162e12d6c83fd9d5964ae1d33e3717d30bbc3dd1f79618d19f1478d165110bd09fa90cd0868d64cec8626ccec2af77ceae456dcd4c5f39c9d1d10dc76309acc718bdfcc62288acc2b6d996c1314df5c0d81f60bf68808fbed6e78fbb962576bb63d611b8b5596cb88baae0b87f2e42b8091c2fb4b91933b3a9b9deb36af020b03bd8c4a9f456be
  | 5, 3 => 0xfd9d6363fcad947ffb783d66f9b9bf87
  | 6, 0 => 0xefae9e0cc718bdfca9f456be8c308bbb6f7e33ba42547b2634e74be6218c6610
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2b5
  | 4, 0 => 0x4e60385a5014e73cca2108ea9b484428821ccea1443339c2b100803b4e4108af7826761ce73d0f0
  | 4, 1 => 0x50c23ce1595e86016801e8424ce99114099285414e52940858568394c059e6129c9554d40515c7
  | 5, 0 => 0x14e51944439404510a42cc82110e269d800902510807028e799c44030e52344079d02208e211004
  | 5, 1 => 0x14e8380022a88201c2709440014020044011c02680072b0253948229142994e211ce724c252bc80
  | 5, 2 => 0x2148421d0461c47288e000084014803b4a0090a0100e72100203d87214483d04b090aa290e80cce4
  | 5, 3 => 0x11480
  | 6, 0 => 0x2108210882
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_182 roots_182 4 s ws hint
  | 1 => checkCutEntry dom_329 roots_329 4 s ws hint
  | 2 => checkCutEntry dom_335 roots_335 5 s ws hint
  | 3 => checkCutEntry dom_336 roots_336 6 s ws hint
  | 4 => checkCutEntry dom_340 roots_340 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_343 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_182 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_329 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_335 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_336 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_340 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_343 goalM u ys) : RunD dom_343 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_343 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 139 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 139 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120)))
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
private theorem z5_216 : ∀ i, 216 ≤ i → i < 234 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 216 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 234 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 z5_144) (range_split z5_168 (range_split z5_192 z5_216))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 35 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 35 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_343.map (· &&& dom_343)).sublists.all
  (rootCheck dom_343 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_343 roots_343 goal_343 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_343

theorem low_343 : Lower dom_343 roots_343 goal_343 8 := S_343.noCircuit

def dom_454 : Nat := 0xff00ff00ff00ff
def goal_454 : Nat := 0xff00cf00e100c1
def roots_454 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_454 : Lower dom_454 roots_454 goal_454 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 0, 2)] (by decide +kernel) (by decide +kernel) low_343

def dom_456 : Nat := 0xff000000ff
def goal_456 : Nat := 0xcf000000c1
def roots_456 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_456 : Lower dom_456 roots_456 goal_456 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 0, 1)] (by decide +kernel) (by decide +kernel) low_119

def dom_458 : Nat := 0xff
def goal_458 : Nat := 0xc1
def roots_458 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_458 : Lower dom_458 roots_458 goal_458 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_118

def dom_461 : Nat := 0xff000000ff
def goal_461 : Nat := 0xcf000000c1
def roots_461 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_461
def pairsG : List (Nat × Nat) := [(5, 7), (4, 6), (36, 38), (1, 33), (2, 6), (3, 35), (2, 34), (3, 7), (37, 39), (1, 0), (37, 33), (2, 0), (4, 0), (36, 32), (4, 38), (5, 39), (2, 38), (1, 7), (2, 7), (1, 35), (3, 39), (4, 7), (36, 39), (2, 35), (3, 33), (36, 33), (36, 6), (3, 6), (37, 38), (2, 32), (1, 32), (4, 32), (37, 35), (5, 33), (5, 6), (36, 34), (3, 34), (37, 7), (37, 32), (36, 0), (3, 0), (5, 0), (2, 39), (1, 39), (4, 39), (4, 33), (3, 38), (1, 6), (5, 35), (2, 33), (1, 34), (36, 35), (36, 7), (5, 38), (4, 34), (37, 6), (3, 32), (5, 32), (37, 34), (37, 0), (1, 38), (4, 35), (5, 34)]
def r1sG : List Nat := [0x5, 0x4, 0x24, 0x1, 0x2, 0x3, 0x2, 0x3, 0x25, 0x1, 0x25, 0x2, 0x4, 0x24, 0x4, 0x5, 0x2, 0x1, 0x2, 0x1, 0x3, 0x4, 0x24, 0x2, 0x3, 0x24, 0x24, 0x3, 0x25, 0x2, 0x1, 0x4, 0x25, 0x5, 0x5, 0x24, 0x3, 0x25, 0x25, 0x24, 0x3, 0x5, 0x2, 0x1, 0x4, 0x4, 0x3, 0x1, 0x5, 0x2, 0x1, 0x24, 0x24, 0x5, 0x4, 0x25, 0x3, 0x5, 0x25, 0x25, 0x1, 0x4, 0x5]
def r2sG : List Nat := [0x7, 0x6, 0x26, 0x21, 0x6, 0x23, 0x22, 0x7, 0x27, 0x0, 0x21, 0x0, 0x0, 0x20, 0x26, 0x27, 0x26, 0x7, 0x7, 0x23, 0x27, 0x7, 0x27, 0x23, 0x21, 0x21, 0x6, 0x6, 0x26, 0x20, 0x20, 0x20, 0x23, 0x21, 0x6, 0x22, 0x22, 0x7, 0x20, 0x0, 0x0, 0x0, 0x27, 0x27, 0x27, 0x21, 0x26, 0x6, 0x23, 0x21, 0x22, 0x23, 0x7, 0x26, 0x22, 0x6, 0x20, 0x20, 0x22, 0x0, 0x26, 0x23, 0x22]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x20202000000, 0x30303000000]
def goalM : Nat := goal_461 &&& dom_461
def NN : Nat → Nat
  | 3 => 4
  | 4 => 31
  | 5 => 19
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x768b861d6308fb0917c155be0cf41e43
  | 4, 0 => 0xeba6a7eee86ccca9e7213d63e689259ee2e3a75be08831c1d9af7c32d888bf3dd2dbecf6d0a42455c66acd71c3f7380bc153f67abcce8befb4132a9fae665858ad7a1efda31c62bd93bf3a4c933855518ca2f33189c0792b7448fb716a8ba7d963b5a6325994e06d4addbce4455355fd44700f3f101c3c8c0b96d201
  | 5, 0 => 0xe91adc70dee40c6cdb6b3943cb872bd7c9fed59cba6e77ceb7349c89b6f5a4a5a85d267fa7119739a0788b979504eb0792bf07eb901bc65a8a925ca183e791e17cbee5c5630cbc934c934d07
  | 6, 0 => 0x9b5b931976e5fe7b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x65e83041213cb5434056093
  | 4, 0 => 0x41ab02033183500d5184806a8c540414912028f69901983d280a4127405a0d52028d31101983da8083dc940520f42020f489019935480a29264
  | 4, 1 => 0x3326ad0196a8c80a2d264a41aa1a83148250148b4c80a4e0940660a4a020d5010148c1280d660d4065ab3203327b50147a4c80cc1694
  | 5, 0 => 0x520a4a5e906a96928356b4835465051ab3203306a901482d280a460d4cd20d52d20d59969283dab48354950660d5a02907a50106a8480a41ed4
  | 5, 1 => 0x520d6296928354a0a35464
  | 6, 0 => 0xa41aa4a41ab4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xee000000eeee00000000cc000000ccc0000000c0aa000000aa55000000553300000033300000003011000000110f0000000f0f000000000500000005030000000300000000ff00000000ee000000000f
  | 1 => 0xff000000faff000000f0ff000000eeff000000ccff000000c0ff00000011ff00000000fe000000fefc000000fcfa000000faf0000000f0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbf4f9eeef33f1ff23200018440001400081228814ca84780000000000000000bf4b96eeb2350f528168d2229b95e15bf7edd77eb357b87eef932ef9660f50740b061110cc0e00c441b3441a67c2be000000000000000000020400208508502009100080140411cd9ffc5ba6ff6bee993e78b34cfc57c9106cd10699f0af8
  | 1 => 0x1fff7efff7debdebf77c9977cb307a83dfbfcfff7fdfaffd1b348bf27faa5be8326003a45900941166c1874cb303a830c9800e916402504ffffffffffffffffbfeddffeffd7f7dfffefdffefbd7bd7eef932ef9660f507
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe9fff87e3fff8bffd1bdf06c4f6715b3a7eee1e8e7fe0fb90b0dc241c77c1974036784607fd0b537f930f73f005e95858111e171801f04000000000000000016000781c0007401bd3c8f6f8e20f9a33a7902df1c412344f4403d8e0003a4016044785c6007c1022420e9030986a4c0484012061300498800038000001a00
  | 1 => 0x1dffff1ffffff97ffbfffe3ffffff2fff7fffc7fffffe5ffeffff8ffffffcbffdffff1ffffff97fffb7bfedf9ecffb6776f7c5bf3d9e56ce9fff87e3fff8bffd3f770f473ff07dd85dfe138fffe2df90b0dc241c77c197
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa1030a1000910406104061030610005104051030210402103021000000400003000020000100000
  | 1 => 0x8d103491000e1030a104
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 27 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 27 0 = true)
def wireS (i : Nat) := if i < 27 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 27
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
  | 4 => 51
  | 5 => 31
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf5056f6af216fe35ed80d166eb325cc7e2e3e85be232f0c9db6b3943db476594ce294fa0cb872bd7bf08eb71b9693a0bb6f5a4a5b2b80e9daa777a54a983e374a85d267fa71197399b5b931995b65b208877471585d24db483e791e17ea6ce1f7cbee5c57c0c25fb7b75b3af7a0a866579b8818576e5fe7b6f49a5ae6ec2c0b36d63ec1a6c28188f6829b51162a8485c5d7fdeae53af94224c934d07441d62b3400583363e9727f53a55d9562f39ff8423a60008212c8bb61ab22426155231e014447681118564770e38f5ca
  | 5, 0 => 0xcbe70da2c5e6928cc4a547d2b207580ba7717904a58940fea25e47989b5b931996ca60898fe2317a8ac538fc76e5fe7b708f56696985ef776696508f661cc8035e2627a45cd2ec6255a6b4f64fb4811b413380713e9ef9553e9727f53bfcf2ea3bfc7fd13bca168f385d57c42d5445f02b6625b42b3eec7d195b4b5b
  | 6, 0 => 0x8ac538fc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3942000aa100b26bd220c966548b380a003b8706298d914e808232204092a4ea
  | 5, 0 => 0x1c02010800000019000100e0380040104400080
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 5 s ws hint
  | 1 => checkCutEntry dom_243 roots_243 4 s ws hint
  | 2 => checkCutEntry dom_329 roots_329 4 s ws hint
  | 3 => checkCutEntry dom_456 roots_456 6 s ws hint
  | 4 => checkCutEntry dom_458 roots_458 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_461 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_243 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_329 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_456 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_458 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_461 goalM u ys) : RunD dom_461 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_461 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 31 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 19 0 = true)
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
def RootG (s : Nat) := ((roots_461.map (· &&& dom_461)).sublists.all
  (rootCheck dom_461 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_461 roots_461 goal_461 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_461

theorem low_461 : Lower dom_461 roots_461 goal_461 7 := S_461.noCircuit

def dom_463 : Nat := 0xff000000ff0000
def goal_463 : Nat := 0xff000000e10000
def roots_463 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_463 : Lower dom_463 roots_463 goal_463 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_128

def dom_465 : Nat := 0xff0000
def goal_465 : Nat := 0xe10000
def roots_465 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_465 : Lower dom_465 roots_465 goal_465 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa0000, 16, 17)] (by decide +kernel) (by decide +kernel) low_127

def dom_468 : Nat := 0xff00ff
def goal_468 : Nat := 0xe100c1
def roots_468 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_468 : Lower dom_468 roots_468 goal_468 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 0, 2)] (by decide +kernel) (by decide +kernel) low_340

def dom_469 : Nat := 0xff00ff
def goal_469 : Nat := 0xe100c1
def roots_469 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_469
def pairsG : List (Nat × Nat) := [(5, 7), (4, 6), (5, 21), (19, 23), (2, 6), (20, 22), (17, 21), (20, 21), (18, 22), (3, 7), (1, 0), (2, 0), (4, 0), (17, 16), (18, 16), (20, 16), (17, 23), (18, 23), (3, 23), (20, 23), (5, 23), (1, 7), (4, 22), (2, 7), (1, 21), (4, 21), (2, 22), (4, 7), (3, 6), (20, 6), (18, 6), (1, 16), (19, 22), (2, 16), (19, 7), (5, 6), (19, 21), (4, 16), (17, 0), (18, 0), (3, 0), (20, 0), (5, 0), (19, 16), (1, 23), (2, 23), (4, 23), (1, 6), (5, 22), (17, 7), (18, 21), (18, 7), (3, 22), (20, 7), (17, 22), (3, 21), (5, 16), (19, 6), (3, 16), (19, 0), (2, 21), (1, 22), (17, 6)]
def r1sG : List Nat := [0x5, 0x4, 0x5, 0x13, 0x2, 0x14, 0x11, 0x14, 0x12, 0x3, 0x1, 0x2, 0x4, 0x11, 0x12, 0x14, 0x11, 0x12, 0x3, 0x14, 0x5, 0x1, 0x4, 0x2, 0x1, 0x4, 0x2, 0x4, 0x3, 0x14, 0x12, 0x1, 0x13, 0x2, 0x13, 0x5, 0x13, 0x4, 0x11, 0x12, 0x3, 0x14, 0x5, 0x13, 0x1, 0x2, 0x4, 0x1, 0x5, 0x11, 0x12, 0x12, 0x3, 0x14, 0x11, 0x3, 0x5, 0x13, 0x3, 0x13, 0x2, 0x1, 0x11]
def r2sG : List Nat := [0x7, 0x6, 0x15, 0x17, 0x6, 0x16, 0x15, 0x15, 0x16, 0x7, 0x0, 0x0, 0x0, 0x10, 0x10, 0x10, 0x17, 0x17, 0x17, 0x17, 0x17, 0x7, 0x16, 0x7, 0x15, 0x15, 0x16, 0x7, 0x6, 0x6, 0x6, 0x10, 0x16, 0x10, 0x7, 0x6, 0x15, 0x10, 0x0, 0x0, 0x0, 0x0, 0x0, 0x10, 0x17, 0x17, 0x17, 0x6, 0x16, 0x7, 0x15, 0x7, 0x16, 0x7, 0x16, 0x15, 0x10, 0x6, 0x10, 0x0, 0x15, 0x16, 0x6]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x20202000000, 0x30303000000]
def goalM : Nat := goal_469 &&& dom_469
def NN : Nat → Nat
  | 3 => 3
  | 4 => 16
  | 5 => 21
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbc94ca819576722683a6a8ed
  | 4, 0 => 0xfe43bfdee65e22f2e24fd0f4d8a2ca4dbc075b63bb8cd1deb31772229f98e2f4847e04035885da2746c7ae374213f0681d7bb68b1bf65d231190ebe100026e39
  | 5, 0 => 0xe504fa74ba33a9609e3fba769907ccfb9492b3cf90e68c9d8cfd23018a1670c087f6a35c7638776c6874ab80677736625885da2736e414e73625ad032db4891315ceec2711c09a29081393820495166a02b797b9
  | 6, 0 => 0xb98739f587f6a35c1475c3a9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xd608da911cc413
  | 4, 0 => 0x59ca148a0e1439420499ca149b54246ad07404da236a0e0491ca1489ca148946147b4e549b54546aca346b0e54694604
  | 5, 0 => 0x8b5472ac60d3954113982808b4e54045a51a45cd39962d3942a089ca148b9a72ac5a731140d59ca808b5074034e502026d39522d3948b1698a35
  | 5, 1 => 0x11398a156ace62ab4e628162d3982b369cc55
  | 6, 0 => 0x22d39901169ca9169cc55
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfc00ccfa00faf000f0f000c0f00000ee00eeee00ccdd00ddcc00ccaa00aa5500555000503300331100110f000f0000ff
  | 1 => 0xff00ccff000fff0000fc00fc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3d78572ee91d9771bfcf7df6edf6dbbc090a314152c485380200200200880a00040040040110141ff7ef77f56ddbd76f6f14ebaa43b5ac1ebc6bb77ecedbba3d38532ea90c9631bf4e757644d49934816315137656cd9002042202a4890a2c2c7acd156f369ce00810880a922428bf6f5cebead3b7ac3591f52a9ff41e17
  | 1 => 0xbdfc57aee91fd7f1fbfaef5fd6bfbfe2537056ab005f0f41fbd6fbf7ededbbf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe5ffe03afffe07ffcbffc075fffc0fff97ff80ebfff81fff2fff01d7fff03ff61aae0220ebe03d9cbffc075fffc0fff97ff80ebfff81ffef7bffeffcffff3bc4f7e01af9fe067642b9c0502efc0b377a8c7f5fa207e9962518009744001323b081fe50601f98834003f8a0003f00068007f140007e004a2a87cc78a01e13
  | 1 => 0xeffff07fffffc7fef755ffce1d7ff7b1aeabc19c3aff0f672fff01d7fff03ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x488100018410000c206000610100030800001440c000420800021030001081000084040004200000000400000018000000800000020000000
  | 1 => 0x9a029020e01480c0118208004d1040007082000284100014206000a102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 20 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 0 = true)
def wireS (i : Nat) := if i < 20 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 20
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
  | 3 => 5
  | 4 => 59
  | 5 => 52
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf6eacd4ec28d2cd7605ff3cd4a7b73eb3b05b936
  | 4, 0 => 0xf6556792f62a832aef141b18ecb6bd4be83d18ebe57f63d1d9968e05cf042006cce452a2c192712fbb2626b2b98739f5b8d84046b60e9a9cb55c152db3eecd38aad1d0aea805f76ca7c90e05a5c5b9bba44b68b7a33e31b29d73896d95ebdc4d906d6f639001da968ce715008a1670c087f6a35c87adca8f7e6f956f7ae5b22f79413a15785844d07638776c72bad21e5f451fac5b567e67561d33f645546f9d43ca60c1435130c242317f0039a42a1b2fd456772db489132b370f301dda236118fad2ad18bd542115ceec2714c41c4413e0678d11c09a2910a0e8670a3360e608139382068739b40410c037
  | 5, 0 => 0xfe74e93bfe4b2921f77349d7e75ece4ee3cd0d69e34c9af2d3bc31ecd0b7ba92cec15479cce452a2ccba9288c804797dc2772336bf0ce86ebe8db99ab98739f5b9049c2fb5ce37b5a7c90e05a24e0c74a22b9b539f2723f99e46a6be9b50d43d9673e2e491ce6cf68d7c51d589d416e18774059670bd75db6de027f769c03da4643321505f451fac596372ef58438048521f5dd5435130c23c4f915e3afe828e39a42a1b35f802e932a28ab72eaabba02903e0702439d6f9208ec73c17c19d31155da40214dd318b1475c3a90051eb12
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x7bd956
  | 4, 0 => 0x19e169c628a06521a28400ee3c10b3150192467501865d4c83a262a40e0000e6340e761986
  | 5, 0 => 0x1890031c42300e0084240802002021004c23004608807108e1085001850108801
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_131 roots_131 4 s ws hint
  | 1 => checkCutEntry dom_340 roots_340 5 s ws hint
  | 2 => checkCutEntry dom_458 roots_458 5 s ws hint
  | 3 => checkCutEntry dom_465 roots_465 5 s ws hint
  | 4 => checkCutEntry dom_468 roots_468 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_469 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_131 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_340 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_458 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_465 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_468 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_469 goalM u ys) : RunD dom_469 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_469 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 21 0 = true)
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
def RootG (s : Nat) := ((roots_469.map (· &&& dom_469)).sublists.all
  (rootCheck dom_469 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_469 roots_469 goal_469 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_469

theorem low_469 : Lower dom_469 roots_469 goal_469 7 := S_469.noCircuit

def dom_472 : Nat := 0xff00ff00ff00ff
def goal_472 : Nat := 0xff00cf00e100c1
def roots_472 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_472
def pairsG : List (Nat × Nat) := [(18, 50), (5, 7), (19, 51), (4, 6), (36, 38), (5, 21), (1, 33), (19, 23), (2, 6), (20, 22), (3, 35), (17, 21), (2, 34), (37, 53), (20, 21), (18, 22), (36, 52), (3, 7), (37, 39), (17, 49), (20, 52), (1, 0), (37, 33), (2, 0), (4, 0), (36, 32), (17, 16), (18, 16), (20, 16), (3, 51), (4, 38), (17, 23), (2, 50), (18, 54), (18, 23), (5, 39), (3, 23), (37, 55), (2, 38), (17, 51), (5, 53), (36, 54), (20, 54), (19, 55), (20, 23), (18, 51), (5, 23), (1, 7), (36, 53), (4, 22), (20, 53), (2, 7), (1, 21), (17, 53), (4, 21), (1, 35), (2, 22), (4, 52), (3, 39), (4, 7), (36, 39), (2, 35), (1, 49), (3, 33), (36, 33), (36, 6), (3, 6), (37, 38), (2, 32), (20, 6), (1, 32), (17, 33), (4, 32), (19, 50), (18, 6), (19, 35), (1, 16), (37, 49), (18, 48), (19, 49), (19, 22), (2, 16), (37, 35), (18, 34), (17, 48), (5, 33), (19, 7), (5, 6), (36, 34), (3, 34), (37, 21), (20, 48), (19, 21), (4, 16), (36, 48), (37, 52), (37, 7), (17, 0), (18, 0), (37, 32), (36, 0), (3, 0), (20, 0), (5, 0), (19, 16), (1, 23), (18, 55), (2, 23), (17, 55), (2, 54), (1, 51), (20, 55), (3, 55), (4, 23), (36, 55), (2, 51), (4, 54), (2, 39), (5, 55), (1, 39), (4, 53), (1, 53), (4, 39), (5, 52), (20, 38), (37, 51), (4, 33), (3, 38)]
def r1sG : List Nat := [0x12, 0x5, 0x13, 0x4, 0x24, 0x5, 0x1, 0x13, 0x2, 0x14, 0x3, 0x11, 0x2, 0x25, 0x14, 0x12, 0x24, 0x3, 0x25, 0x11, 0x14, 0x1, 0x25, 0x2, 0x4, 0x24, 0x11, 0x12, 0x14, 0x3, 0x4, 0x11, 0x2, 0x12, 0x12, 0x5, 0x3, 0x25, 0x2, 0x11, 0x5, 0x24, 0x14, 0x13, 0x14, 0x12, 0x5, 0x1, 0x24, 0x4, 0x14, 0x2, 0x1, 0x11, 0x4, 0x1, 0x2, 0x4, 0x3, 0x4, 0x24, 0x2, 0x1, 0x3, 0x24, 0x24, 0x3, 0x25, 0x2, 0x14, 0x1, 0x11, 0x4, 0x13, 0x12, 0x13, 0x1, 0x25, 0x12, 0x13, 0x13, 0x2, 0x25, 0x12, 0x11, 0x5, 0x13, 0x5, 0x24, 0x3, 0x25, 0x14, 0x13, 0x4, 0x24, 0x25, 0x25, 0x11, 0x12, 0x25, 0x24, 0x3, 0x14, 0x5, 0x13, 0x1, 0x12, 0x2, 0x11, 0x2, 0x1, 0x14, 0x3, 0x4, 0x24, 0x2, 0x4, 0x2, 0x5, 0x1, 0x4, 0x1, 0x4, 0x5, 0x14, 0x25, 0x4, 0x3]
def r2sG : List Nat := [0x32, 0x7, 0x33, 0x6, 0x26, 0x15, 0x21, 0x17, 0x6, 0x16, 0x23, 0x15, 0x22, 0x35, 0x15, 0x16, 0x34, 0x7, 0x27, 0x31, 0x34, 0x0, 0x21, 0x0, 0x0, 0x20, 0x10, 0x10, 0x10, 0x33, 0x26, 0x17, 0x32, 0x36, 0x17, 0x27, 0x17, 0x37, 0x26, 0x33, 0x35, 0x36, 0x36, 0x37, 0x17, 0x33, 0x17, 0x7, 0x35, 0x16, 0x35, 0x7, 0x15, 0x35, 0x15, 0x23, 0x16, 0x34, 0x27, 0x7, 0x27, 0x23, 0x31, 0x21, 0x21, 0x6, 0x6, 0x26, 0x20, 0x6, 0x20, 0x21, 0x20, 0x32, 0x6, 0x23, 0x10, 0x31, 0x30, 0x31, 0x16, 0x10, 0x23, 0x22, 0x30, 0x21, 0x7, 0x6, 0x22, 0x22, 0x15, 0x30, 0x15, 0x10, 0x30, 0x34, 0x7, 0x0, 0x0, 0x20, 0x0, 0x0, 0x0, 0x0, 0x10, 0x17, 0x37, 0x17, 0x37, 0x36, 0x33, 0x37, 0x37, 0x17, 0x37, 0x33, 0x36, 0x27, 0x37, 0x27, 0x35, 0x35, 0x27, 0x34, 0x26, 0x33, 0x21, 0x26]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x20202000000, 0x30303000000]
def goalM : Nat := goal_472 &&& dom_472
def NN : Nat → Nat
  | 2 => 2
  | 3 => 28
  | 4 => 70
  | 5 => 161
  | 6 => 215
  | 7 => 85
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdd62c229c03934b6
  | 3, 0 => 0xf5087e2be92f3e2dce16c1acade06171ac9622d09e3a22149c47fe03966daa148d9f820c8925ce5a817c3d7372c262d66b609eef69e981965ea9a5075b21fe5459751e4d516f86944ea9bc704ba1063c49aba1f842c4efd6426b0ef22b6aa60120afdd841c650711130d4ae103f1f8e3
  | 4, 0 => 0xe3603e29da266e41d615f000d450539ed3a01a5ed1584639ceecf743cc9533adc576c812c1961e4cc0ca34c7be0135cab8ace1b8b67b2703b64c2631b2c1593bad2c61f7ab9820ada75db76ba5b0d7649edac2819d2de27a97dcbf5395284ac19267ff209262809d8f59ca698c3677f489fc03f18901509987fde11f867db403834761da7e4bdc1e7398986d716aec206dd92b8d6d08583b66d9ed795d85c7e75bf833eb58c4cfa957b0b2d156c60f0e52a7fab14ee28ac93ab30b3434056b9331ef24bf31e50322245e7f4a1c6507111ab8270a1a527ac31956ddae14f1714113e371fb12b28f510fecc52d0fe463b10f3782820dcd4eeb0b5bd62306665d9e
  | 4, 1 => 0xfeff4073f8d1dbe7f5c0b89df231c148f04ee6fdec536a41
  | 5, 0 => 0x5ea588325da05fb55d0fa1db5bb3bfe859558942586f8ed057978f3a55f7edfb54efa1ce540b62af529732cd525e82a8509aac614bf07c864a1f21cb4870c8914647abc6443831bc42b804a03f81b2773d30940b3c8aa0143c1788253a097c023645c79035ea857532f2737532adf4dd31818d1c30dc015f2d60dbb02ccb0dd72c3d93262bc1667b2b54922e27f0bf59267fe192233a40142304ab772274c76b1e75b9211e3ad8f519cf5d0919c01884198459b018bee10715127ecd14bfd2bd13eb036e1179c29f115f8efa0b770c090a649bdf0a3ceee109ee9d5809ca2c02092f8c3f07e5676a07a9a89605fc7b0705bd1d4a04b5c1b504103d43006aeb42
  | 5, 1 => 0xc7002607c6718d58c03646d9ba14e4a4b9a1d09fb8bb2e7fb6bbe1a1b60e87bcb523b04db3fb13a6b374ca05b1fb093ab0276b67b00fe81faf449461af2a60bcaebf0a96ae68660aae6645efacea52bfa5747a58a21dbb75a070db6ea02058209951f235994c87019660bede937a9d369214dab28fd6d88f8fd221c98e61eadf8ce83b8389fc456b84e64cbb84ac047b83bbb73281b118af8081e0337d82412f7b89f7407a15a5717930f7337836740d75481618748861d86f7b10cf6efa740f6e1f1d5b6d7c60c46b0935ec6a3a593668a0c02867f086e867c82679677079be6756461966f3e02166be5f796643a6e16569a64c6360c432630b6fa65fadd45f
  | 5, 2 => 0xff414acdfe95dc2dfd78a621fd0d4ffbfc65a5e5fbdb0305fb2a5a03f8d160c4f79be7d9f6fe1d48f3c2bfbdf173fa99ef8b724eef50e4daedc942c0eb167b98e9699b91e79acc66dffb8357de20672edb958380dae54a40d97c568bd7d44dc4d37f26c2d117293ad0892a73d041a761d02773bccc74bcb0cb71d31fc807a8cdc7a9665b
  | 6, 0 => 0x5a15f57c590756e858676d6257e7a625561b999b560165f653a151a94f420e374e1d600c4c4b7f924aa7df9f48dbc078486d09e146de7537448b570742d3526b414eabe440f5f74e3bd9b31c3a8db83539d8079f352cbec63470c4aa33525a5331ba4fd130d3d0d43022213b300d6fca2f95c6212c912aec2b7d77e429338fa52786af9e239705a722b25769212a7749200d40031cd552d01b8d11f11b87f9fe1b69650318fc710518bef2811893647f182a5eb71696a5e5167c7240148a9622145421f712e6967e1045b34c103fbfaf10094b840e98d3450dd53ef80cc68bdc0c64589f09bd739107cd543607c07d9f07add95a0558697903ef0b0602d38adc
  | 6, 1 => 0x9b98809d9a4d351997456303968bc8ff95a71ac19595c064957b8cbf92fa8c9091e29a399130b64c9070db0e8f9cf1498d6a55b48c332f018bf1345d8bc5a65b87ce24e9877acfe884a7568d840c3d0f833a76a483348307832e744d8308f50582b6caa4829913d18255682980e95838800895367fee61917e5bb52f7e41818a7e183e857e0a91b67d0086f879e8b27b7886a01976387b2d748b9b267248d8596ff657536f0d565b6eb5a9a06de4b9b46c21b6ea6a509f886a1087d669b7aa68699d76c3692e3a6f66f3044166e1a9e466c7763f665eb0ee6281f4a761e2ae81609ab9246096229e5fe7905f5e9e82b55e14206e5d3d1ddd5d118fdb5aee58b9
  | 6, 2 => 0xe89b7a7ee7f99561e64cb55ae5d67fa2e4299f9be2858b6fe0df468ae0a23494dbe219bbdb095d11da5d6195d72b9a76d71166d1d6811e1fd5f1b1f2d4d43e18d17cb9b2d162860dd0e75936ce59e88ccd67af7ccd5b806dccad0885cba7a49ccadc697dca91aef8c7ac9fa9c7011277c6660508c569dcdcc236d18fc1f76de7c04a8de0c03bc4bebf42bb6dbe8d4395be5107c9bd0373a5bce0638eb7624c2fb5c815c3b13524f1af40c947af06e65cadac65cbad93e940aba94b15aa80ae6ea9fc6b0ea93c9e1ea9226a79a8d3ce67a753a14ba5ca2f29a5affb84a41d4f22a4031b7d9ffd8ab59f85ee449f7716079f6c84159c35d3f49c2852fd9bfa1520
  | 6, 3 => 0xffbb53d9ff9b6fb6fe1d0b97fc189303fbc0e648fba6b2a3fba28315fafc5b89fa74a5cef91da478f75bdc30f4672533f3fe40e9f2fd588ef25160e2f1f0cc3feff54a50eda5f5ccec979aebeba3f5dfeb0f6215ea485a85e9341ae9
  | 7, 0 => 0xa93cb40fa542467ea52812d9a0dd3c669b722c75990c61559727560292bb6ebc92b57b1f927f06f4910e8eb58a2394ca87e8588e86b568b9856379f182112b2680acfaac8092c7077e36a1b87dc654b379ebcb4579d197a076dce0a3768e2ffe7673fc5974e14ff774c71c52701bb13c6cbe15f56b1135ee5d7bdf5459a155e658884692584fd6aa582448a853f27522535d14a649074e7a40c6c3393c7becc639f23b4437fe1d8c2bb2598e2a057987283fea9926930a921e286fb21c3177671bd8c2d1183709d6180b7bd41570480013d1ffbe13c0a56113a671bc1212acb91065ccb20fe011240a5e13fe0a1c195a09f08b58027e50a600d1709f00804d26
  | 7, 1 => 0xfadd1be6f64c3086f3a1be04f3763002f0bb180bece08e9dec2d65d8e982f356e9576554e7d6134fe55b1352e2a34922d891550bd6128b22c5095a34be4f6e8cbc67f6b4b3498c44af70b01eaf45221cace6fe9c
  | 8, 0 => 0xfc6186b5f903eb6ef7570b67bef1a8369661eed3963660d167d0cec227b801ee236d2b7b2352f7d6199d11720322b61c003c1023
  | 9, 0 => 0xa5e2e6eb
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
  | 2, 0 => 0x9200ac042
  | 3, 0 => 0xb100f1c9784cde1726602c492b124e1d83c20ec364276249338cb801d88abce84e92724990392b819ce924cec3e307397043
  | 3, 1 => 0x932099bd788cec495c7257103b14e49c9260cd193127622913b125f1d89d24e7130876249e3
  | 4, 0 => 0x6eb8f004848c9834a6783804013a49339d24e134b0f971e4b14d9ab49cb83014689098349c7898849cd90934ad39a134b1157014b14cc0749d25c934b14dca14
  | 4, 1 => 0xb14e29349cb83054788cf134b108f014a73a4934a13a5244786cc1349d14981400f11933a7459ae49d1499149cf97184b0d8f1149d25f134b14d70649d24f134
  | 4, 2 => 0xb3397064b07838140161f1e3b0f8f1c4013a4ae39d2571c4b0f8f1349cb8f084b15a11e49cd972149d2571349d1571f49cf11934a7389864a71570049d157ae4
  | 4, 3 => 0xb15a39349d157114a13a12349cf8c134b14e11849d25f2e478b91934b158f074b14e2ab4b159a2e4b14d01e49d261134b14e6c549d2571e4ab4e2ae49d08b934
  | 4, 4 => 0xb0d979e4b14df1e4b33a2934b14df9e4a73a4ae4b159ca24
  | 5, 0 => 0x9cd8f1322b629b9304d6c535c606a80a7397064b14dc9e22b3a13e3c4d67335cace2d39cb8e065a73a2ae56b39b2e30056c535c98c2d374b8f00501629c55c8d171e340d6c538ab8e2ce6878d135
  | 5, 1 => 0xb14dc9e2aad0f1c260d6c508478e2d35c7868058e78d1306b6299e263567425c8c9aa43c4c6835ad38f131ab4d7263c0167393c649ace6c789815b14d31e26a9921e260d6c535c783ad69c98f135
  | 5, 2 => 0xaf4dcae3cb4db2e3c0167365eb8f2d8a6d8f135b14dcad3cb4e73e5c7969ce3c4c5ad8a731c985a138f1c0eb4e73f5c796c535c7862ce84789815a6e171e00b0971e340d672e5078e2d8a6e0f135
  | 5, 3 => 0xb14da9e1aab931a300d69ce66b95ad8a6ad31e59c98d1826b629c23c4d673e72789ad39c98c135b14daa63ca029ce8a4d284e8478d2d39d14e135a731c9e00ae4f1c260969ce72b90ace6cb8f9e5
  | 5, 4 => 0x78b8f1b26b629ab4a79571e341c1ad372acf0050139f1e26802c538479284e8470c2b9346098355c68c0d06b39f1e384d671e344c3ad8a708f1c5b14d59e1ab4e71e261d671a304c6ad39c6098d5
  | 5, 5 => 0xa73a2ae54b397283c05684e9478e2a638609835b14dd2e3cb629b6567969ce5ca0f2d29d08f135b14e5b93cb09e1e344d4f1a26341a80b33a2ae4a13a11e36b39ca1384d531e344c1ad8a6e159e5
  | 5, 6 => 0xb14da2e3cb4e8b85c79611e344c1ad3a2b929e5b0b931e02a02c533c1d2c533c703ad99cd97185b13a11e34b61dae3c0567365c788ad39d04f1353c7098706b667455c796c5376b8f29c304c6835
  | 5, 7 => 0xa73a2ae26b62b2e4c796c395e780ad39cf8f1359cb939e02b61c2e3c056c5372bcf2ce8ab959c59d0971e02ae571e020169ce7e789ad99cd8f135a7397273ca02742464d2c393c4c0ad85c786815
  | 5, 8 => 0x9cecf1302a027455c0529ce76789ace7cb8f135b14e12e3cb629b944796c4c72780ad89c78d0758478d9306b629c73c4d6c5672789ad8acb8f0d59d08f1926b61b2e3c05672e3c2c0ad39ce50935
  | 5, 9 => 0x8478e1304b38f131a0569ce68789ad39d362ae5a13a1243ca01e1e364d2c5698e4f2ce8ab8f0159ce572138b3931e26056c3956780ad39d1570659cb8f0702b629ae3c2d404e7cb8f24e7cb8f1c5
  | 5, 10 => 0x4e3c703805
  | 6, 0 => 0x64c171e380da84e72b8f1a6014e7363c4d404e3c7098759cc981e384da9ce6c78e136b13971e3831acce5c98f1c69ce171e38019c9e3a709836b0e572b3c71ac5372b8f006b139c1e384da71e3a7098d69ce57ae3c05a72e3c706806
  | 6, 1 => 0xa73a11e384d80427878e1350078e131a0d6bce72b8f1c6b339c2e3c71a7395c78e1569d31cae3c05a7427278d136b3629b95c7980263c709835b14dcae3c4dac5372c971e6a73a1393c4dacce7278e136b33971e3835802e3c703835
  | 6, 2 => 0xb14e6395c79ae58a6e571e6b539c9e344da7423c74e136a13971e3835a7395cacf01601667365c796c4e8478e1360161cae3c056dd39ce4f136a1397263c71ac395c78e016a939c9e384d804e8478d1359d31c9e380180539d08f135
  | 6, 3 => 0xa745cae5679a73b72b8f0169ce571e383d80423c7098359ce559e384da72e5678e0d6a739cae5279804e8478d935a739cae3c45a72e5698f1c69ce571e3851a74264b8f1c69d0dcae3c71a1393c7098369ce4f1c264980589d08f1c5
  | 6, 4 => 0xb34e72e3c35ac507278e136a73971e2635a9ce72c8f136a73992e3c35a7395cb0f1a6a13a6393c71a7ce72b8f1c69cb931e344d80539ced71e5b34e72e4c79ac4e74b8f1c69cb95a53c71a9ce5c98f136a73992e4c79ac5372b959e6
  | 6, 5 => 0x9cb931e3a71a7395278e136016271e381d67396478e9369ce4f1c2645804e5c98f0159cb931e3805a7365cacf1c6a739cae3c55a84e84b8f1c672b8f1a260da8395c78e0069d2dcae3c71a72e3c6898d60139dae3c056cd39ce4f136
  | 6, 6 => 0x9cb8f1d3835a7324c78e136b14e8b95c79a73962b8f1c6a739b2e3c4da72e3c709876b14dcae3c05a7325c78e076a94e7393c4dac5388e571e672b949e380da9ce72b969e60139c9e2605404e5c7868159ce4f1c2605a72e3c706816
  | 6, 7 => 0x9cb8f1c1c35ac535c98f1c698e571e340da13c5c78e1365c78e131a0d9cb23c70983664b8f1c1a0da74c7278d1369cb931e3839a7323c7098d6a139c9e344da9ce98e4f1369ce561e384d9cae3c74e0365c98f1c260d992e4c78e036
  | 6, 8 => 0xa73a12e3c71a9ce72acf136a73972b3c35a9b95c78e0069ce57ae3c718058a6e4f13501629ae3c356c537278e136b14d71e38359cae3c7070369d0971e344da7395c78e166a73972b4c79804e6cb8f015a73a12e3c4d8058a6b931e5
  | 6, 9 => 0xb14db2e3c71a7325c78e0a6a73a5b95c7980539cb8f0b598e4f1c260da7425c78e9c6a73971e382da84e3c7098d6b13a12e3c71a9ce5cad29e601629b85c79404e84b8f1a5a13931e384dac5370b8f1c6014e7425c79405372b8f005
  | 6, 10 => 0xa739c9e2605a9ce5c786816a73a2393c4d8058a731c9e5b339cae5679ac4e5c98f1a6b14e6393c71a9ce7278991684b8f1c260da73964b959e6a7397263c05a7395c78e1269d0991e384da9ce6cb959e69d0971e364d8058a6d971e5
  | 6, 11 => 0xa73931e384d8058a6e559e5b14dcab3c7180539cb8f075a73971e381dadd8a6e571e69ce971e3801ac4e70b8f1a69ce571e3401a9ce7278e936010971e380d6c4e7278d136b13971e34358000a73a2ae49ce4f1c263d80539d1571c5
  | 6, 12 => 0x9ce571e3845a9ce72bd71e69cb931e3801804e3c6898d5b13931e384d80539c7898d59ce571e2605a9ce3c7098d600b931e340d6c4e5c78e076013931e344d684e8478e136b141cae3c71a84e84e4f1c6014e7263c4d404e5c78d075
  | 6, 13 => 0x2c4e98e4f1a688e4f1c260dac4e3c7098d601427423c7140393c68983500b8f1a1a0d67263c74e136
  | 7, 0 => 0xb9627395c78e38072b8f1c260d803964b8f1c06c0274c72b8f1a6013971e384c6b009ce591e384d804e64b8f1c1ac029ce98e571e6a73a6395c78e3809ce572c3c71804e72b8f1d38c0272e4c78e136013992e4c78e3000139cae3c05404e72b8f1c02c027395ca4f1c6
  | 7, 1 => 0x27425c78e2da9ce571e384ded4e72c971e38e029ce72b8f016014e74472b8f3009d0971e384d804c72b8f1c06c0274c7278e13601427393c709b4e84e571e384dc0539ce572b3cd4e7395cacf1c70002c5372b8f280b14dcae3c71804e72b8f1c1cd6274c72b8f1c7
  | 7, 2 => 0x1627393c709b00b13971e3835800072b8f1a06a027447278e13600027393c689a80013971e343540589cb931e38c000539ce4f13500029ce5c786a80a739c9e384d80539cb8f1c1ac0004e5c98f1a500029ce5c98f280a7397263c71ac4e88e571e38e02c4e72b8f1a6
  | 7, 3 => 0x16274c7278e30000e4f1c260d40005c78e0d06a0004e3c7098d500017263c701a80b339cae3c7180009c98f1c26a000539cd971e5000272e3c703a809cc982e3c7180539cd971e38c02c4e70b8f1c60139c9e3a709b4e72c971e384dc04e72b8f1c00c022395c78e036
  | 7, 4 => 0x139cae3c689b00b34e7395c7980539ce571e26c029ce72c971e6a739cae3c709b80b539c9e384dac4e72b8f1c00e027395cacf1c600027423c709a809d09c9e384d805a9ce571e34c0284e72b8f1c6016e9ce72b8f34e98e571e384de74c72c971e38f427395c78e137
  | 7, 5 => 0x139cae3c74e137b3627395c78e3d89ce571e384dec4e72c971e38f3a2395c78e137
  | 8, 0 => 0x4e72b8f1a5014e7395c7969ce72b8f1c69d31cae3c71a7395c78e1369ce592e3c71ad4e72b8f1c600e571e380d404e7278e135013971e3835404e5c98f1c5b139cae3c71a74472b8f1c6
  | 9, 0 => 0x4e72b8f1c5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000a000f000a050005000500050000ff000000ff0000ff000000f00000ff000000aa0000fa000000fa0000f000ff00ff0000f0005500f50000f0000000f000003300110033000033000000220000300011003100000000ff00ff00000000ff000f00000000550055000000000f000f
  | 1 => 0xcc00cc00dd00ddcc00cc00cc00ccaf00af00af00afaa00aa00aa00aaaa000a00aa000a550055005500555500050055000533003300330033110031001100310f005f000f005f0f000f005f005f0f000f000f00ff0f000f000f000f0f000f000f00000f000f000a000a0f000f00000000
  | 2 => 0xf000f000f500f5f000f000f000f0f000f000f000a0f000f000f00000f000f000a000a0f000c000e000c0f000a000f000a0f0000000f50055f0000000f00050f0000000f00000f0000000a00000ee00ee00ee00eeee00ce00ee00cecf00cf00cf00cfcf00cf00ce00cecc00fc00cc00fc
  | 3 => 0xff000f00af000fff000f00aa000aff000f000f000fff000f00000000ff000000ff0055ff000000ff000fff000000ff0000ff000000f00000ff000000aa000aff000000aa0000fc00fc00fc00fcfc00cc00fc00ccfc00cc00ec00ccfa00fa00fa00fafa00fa00fa0000fa000000fa0000
  | 4 => 0xff00ff00050005ff00ff00000000ff00fc00fe00fcff00f000ff00f0ff00f000aa00a0ff00cf00ff00cfff00cf00ee00ceff00cf00000000ff00cc00ff00ccff00cc00ee00ceff00cc00ee00ccff00aa00ff00aaff00aa00f000a0ff000f00ff000fff000f00ff000aff000f00ee000e
  | 5 => 0xff00ff00ff00f0ff00ff00ff00aaff00ff00ff0000ff00ff00fa00faff00ff00f000f0ff00ff00f000a0ff00ff00ee00eeff00ff00e000c0ff00ff00af00afff00ff00aa00aaff00ff00aa000aff00ff00a000a0ff00ff000f000f
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x828157261259dec4c4b0a896ac2a8cc500282c04000a44102108204708809101efff6ab9e7a6315fffdbc37963e7357a6d560099e5a4210b1a4343284345203aaac542b9c7a4304fd491c33822672472efd742b9e7a4314fded3c3386367247affffffffffffffffffffffffffffffff7d7eacddedae653b3b4f776f5bd5f33b6d560099e5a4210b1a4343284345203a7fd6c2d9eda4316b5ad7d7285375627a2ac44299c5a4304b5091c328026520727d5680d9eda4212b1a4757285355623adffbffe63afbdff4effefddffdbadfef92a9ff661a5bdef4e5bcbcd7bcbadfc5553aac44280a45302b4e34475990d30982a97f26125bded4e5b8a8d7acaa9dc5
  | 1 => 0xd53bad643a4bcf34af4e3c577992d78d80292d24124bce14a508285728829585aae97faf96fffedce5b8e9ffaceebde7aac153ab96f5baccc4b0c9b8a46e2ce68281532212519ac4c4b08890a42a0cc4553eac54690a45333b4f36475b91d3191028ac44080a4430210c34471890d3017fd6d2dbedb431eb5af7d7a8d77d6a7a7d5680d9eda4212b1a4757285355623ac7bf7f36735bdfd7fffbaad7efab9dddd7bbff663a5bdff4effebcd7fdbadfcdcffb7fa632fbdfd4effae9dfedaa9def82a97f26125bded4e5b8a8d7acaa9dc5000015061059ce80002028868c0888858281532212519ac4c4b08890a42a0cc400000000000000000000000000000000
  | 2 => 0x7d7eacddedae653b3b4f776f5bd5f33b7d5680d9eda4212b1a4757285355623a384480d9cda4202b100557281255623230048059cd04202b100516201255621028440099c5a4200b100143280245203200000000000000000000000000000000384080c98ca420280004552810546222553aac44280a45302b4e34475990d30955128040280001200a461400511042081000804008000020000414001010420000000000000000000000000000000000aae97faf96fffedce5b8e9ffaceebde782a97f26125bded4e5b8a8d7acaa9dc582a97f26125bded4e5b8a8d7acaa9dc582a97f26125bded4e5b8a8d7acaa9dc5ed7f2dbdf7efef1fbf4b6b7f6bc7b5bf
  | 3 => 0x82a97f26125bded4e5b8a8d7acaa9dc58281532212519ac4c4b08890a42a0cc482a97f26125bded4e5b8a8d7acaa9dc500000000000000000000000000000000553abd46385bcfb02b6e3cc7dd98db8d92a9ff661a5bdef4e5bcbcd7bcbadfc5100095461859cea000243c869c18ca85100080400800002000041400101042008281532212519ac4c4b08890a42a0cc40000110210518a800020088084080884fd7fadfdffefef3fbf4f7f7f7bd7f7bf9029ad641a4bce34a50c3c573892d78580292d24124bce14a508285728829585ffd7d3fbfff5bbefdef7dfb8f77f6efe3004915bdd55aaab10251ea0965d6a941000914218518aa000241c8094184a84
  | 4 => 0x202c2c1dc50e641b310922670ac5b11120040019c504200b1001022002452010fd7fbdffffffefbfbf6f7fffffdfffbf7d5695dffdfdefab1a677faedf5deabf2844119bd5f5aa8b10214ba8864d28b692a9ff661a5bdef4e5bcbcd7bcbadfc582a97f26125bded4e5b8a8d7acaa9dc5000000000000000000000000000000009029bd661a5bceb4a52c3cd7bc9adf8582a97f26125bded4e5b8a8d7acaa9dc580293d26125bce94a52828d7ac8a9d85bac1d7ef9efdfeecc4b4fdbebc7eeee7384080c98ca42028000455281054622292a9ff661a5bdef4e5bcbcd7bcbadfc59281d7661a59dee4c4b4bc96bc3acec582a97f26125bded4e5b8a8d7acaa9dc5
  | 5 => 0x7d5695dffdfdefab1a677faedf5deabfbac5d7ffdffdfeefd4b5ffbebe7feef73004955fdd5deeab10253ea69e5dea95ffd7d3fbfff5bbefdef7dfb8f77f6efe7d5680d9eda4212b1a4757285355623a384480d9cda4202b1005572812556232aaed7fbfd7fffedff5b9ebffaeefbdf720040019c504200b1001022002452010aaed7fbfd7fffedff5b9ebffaeefbdf7aac553bbd7f5bacfd4b1cbb8a66f2cf6a285533bd755bacfd4b18ab0a66f2cd428440099c5a4200b1001432802452032a2ad7f3fd75ffedff5b9aaf7aeefbdd5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x600841006836fa81e08020813c480445000001fe6b1a5350000000011fa01001d4a000ff03ec0dffbc88804843e6155ad4a0000903ec0dffbc8880484246155ad4a00009036c09d9bc88804842461452d4a0000100e40cafbc8880484046055a94a20bf734c3142e1d5ad05cdda6cbba94a001f720c3142e1d0a80485da6831a94a0000100c0042e1c0880484006011a400001fe202211d1800000001fe0004040000008002001d18000000002400040000001f620021000000000001da0000000020bf734c31426095ad0149da2cbaa00020bf634031000015250149da0caa0000001f620831426010200001da08308000001f620021000000000001da00000
  | 1 => 0xb4fffff723cf1e2e3d8afefffda6979fb4fffe0103cd0e2e3d8afeffe006979f67efdfff7f7efbd1fcfdf9bdbfee7ce767efde011464a881fcfdf9bca04e6ce6634fde001424a881e0f579b4a0486ce4981021feeb9b577e030206435fb19319081021feeb1b5350030206031fb192014b0001fefc32f1d1c27501001ff96860080001fee8125150020000001fb10000f00841fe6bbeffffe08020c17fe8155d600841fe6bbffff7e18220813fe8974d600841ff6bfefff7e888a0813fea154f600841fe6b3efbd1e08020813fe81445600841086b3efbd1e08020813e481445600840084b3cebd1e080208122481445600840084b3cebd1e080208122481445
  | 2 => 0x9ff7bff7b4c3142e1f7fdf7eddb7ebba9ff7be0194c1042e1f7fdf7ec017ebba9ff7be01944100081f7fdf7ec017eab29ff7be009401000817775f7ec015eab09ff7be01944000081e7ddf7ec01768b29ff7be0194c1042e1f7fdf7ec017ebba0ff7be01944100001f7fdf3e8017eaa20b57bff6b483142603775f369db1eba80b57be009481042603775f368011eba80b57be009401000003775f368011eaa00b57be009400000002755f36801168a0f7fffe0117edaeaffdffffffe04efffff7fffe0117edaeaffdffffffe04efffff4ffffff6bfffffffd8afeffffee97dff4fffe094bfdeffffd8afeffe24e97dfb4fffe0103cd0e2e3d8afeffe006979f
  | 3 => 0x6b5ffffeff3efbd1e2f57fb7bff97ce56b5ffe08df3cebd1e2f57fb7a2597ce56b5df5feeb3efbd1e2a52fa33ff934456b5df408cb3cebd1e2a52fa3225934452b5ffff6fc93f62643777fb7bdb9ebad2b5ffff6fc13f20043777fb7bdb9eaa52b5fff00fc13f20043777fb7bc19eaa52b5ffe00dc11e20043777fb7a019eaa52b5ffe00dc10e20042757fb7a01968a52b5ffe00dc10e20042757fb7a01968a5bffffe0197cd0e2e3fffffffe017ffbfbffffe0197cd0e2e3fffffffe017ffbfbffffe0197cd0e2e3fffffffe017ffbffffffe0194e5acaffffffffee05feffefffffe009425a889f7f77ffee05deef42b5ffe009401a00043777fb6a019eaa4
  | 4 => 0xfffdf5feeb3efbd9f6a52feb7ffd3455fffdf408cb3cebd9f6a52feb625d3455bffffe01dfddee2e7fffffffe01fffbfbfffff01fcd3f62e5f7ffffffc1febbfbffffe01dc50e2085e7dffffe01f68b7fffffffffffffffffffffffffffffffffffffe09dffdefffffffffffe25ffffffffdf408cb3cebd9f6a52feb625d3455bfffff01ffdffe2e7ffffffffc1fffbfbffffe01dfddee2e7fffffffe01fffbfbffffe01dfddee2e7fffffffe01fffbf6fffff01fc77fa81ffffffbfbc5feee76ffffe01dc75ea81ffffffbfa05feee76b5ffffeff3ffbd1e3f77fb7bff9fee56b5fff08ff3ffbd1e3f77fb7be59fee56b5ffe08df3debd1e3f77fb7a259fee5
  | 5 => 0xffffff09fffffffffffffffffe5fffffffffff09ff7ffbd9fffffffffe5ffef7ffffff08ff3ffbd9f7f77ffffe5dfef5fffffe09dffdefffffffffffe25ffffffffffe09dffdefffffffffffe25ffffffffffe09df7debd9ffffffffe25ffef7fffffe09dffdefffffffffffe25ffffffffffe09dffdefffffffffffe25fffffffffffffff7efbd9fefdffffffff7cf7fffffe09df7cebd9fefdffffe25f7cf7fffffe08df3cebd9f6f57fffe25d7cf5fffffe09df7cebd9fefdffffe25f7cf7fffdf5feeb3efbd9f6a52feb7ffd3455
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x408180000018408000000c200000000510200000010830000000841400000042080000002103000000108100000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x688180000034408000001820c000000a1060000005082800000284100000014206000000a10200000050800000002441800000122080000009103000000488100000024404000001020c0000008104
  | 2 => 0x26080000001244080000092200000004810200000240800000004840c0000022206000000e106000000708280000038410000001c206000000e102000000708000000034418000001a20a000000d104
  | 3 => 0x4061030000034440c00001222060000090103000004688300000234414000011a208000008d103000004688100000234400000011820c000008c104000004608180000230400000009a204000004d100
  | 4 => 0xc0510100006024808000300a40400018022020000a2410100005038808000281a404000140a20200004469020000223081800011184060000848202000040910180002038818000101c408000080e203
  | 5 => 0x14061030000a0248100005010406000280620000014029028000a00881800050044080002802203000140110100006234808000309a40400018492020000c2410100006120800000301c404000180d202
  | 6 => 0x1a241010000d024808000601240c000289020300014469020000a2308180005118406000284d20200014091018000a04480c000501c40c000280e20400014071018000a038808000501a408000280d202
  | 7 => 0x2246902000112308100008918406000448c20000022071018001102080c000880c404000400e2060001c461000000e1208080007090400000380a2000001c049010000e0188000007004404000348d204
  | 8 => 0x2c089018001534080c000a920406000548c2030002a091018001502880c000a014406000488d204000244610180012134808000901c406000480d20400024069010001201480800089224060004490203
  | 9 => 0xa20690100051030818002811a404001400d202000a005101000500288000028012404001348c2000009a249010004d120808002681a40400134022020009207101000490348080024804404000588c203
  | 10 => 0x128071018009400880c0048918406002440e200001220690100091018808004880c400002404d202001202690000090038818004801a40400240052020011a069028008d02481000468044040023009203
  | 11 => 0x1a205103000d1024810006880c4040034405205001a201103000d0120800006801440800340092060012a681018009504880c004a82240600254102030012a061018009500880c004a0244060025011203
  | 12 => 0x22a469018011523080c008a81440600454092030022a041018011500880c008a0144060035490203001aa08901800d502880c006a8124060035408203001a848901800d404480c006a0144060035009203
  | 13 => 0xc9204898186490230c0c324801c606192400a3030c1aa0518185890034c082c2881860c161340d3020b01a269810580d120c082c0681460416034063020a9a0241800548c038c00286881460c1424406302
  | 14 => 0x2a01a269811500a134c08a80501c604540280d3022a014031811500a008c08346a1226061a350113030d1a8049818688c048c0c34460226061a230023030ca284698186514028c0c3268122606193400a303
  | 15 => 0x4c01c48981a600e048c0d300702260698038023034a8240698125406134c092a0301c604950180d3024a80c011812504d034c09280689a60494034063022c9a8089819540c028c18aa0601260c5503002306
  | 16 => 0x8a0140698136514028c0db20b122606d9058113036c82805181b640a244c0db205024606d9028113036c81401181b5405234c15a84880c604d4244063004c9a001181a6412044c0d300b1186069804491303
  | 17 => 0x5640a340c0eb20501c607580448c303ac02207181c6408230c0e320401c607190200a3038c81004981c6402230c0e320101c607190080a3038c1aa05181c600a044c0e2a031186011403448302
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 93 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 29 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 93 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 93 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 93 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 93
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
  | 2 => 1
  | 3 => 8
  | 4 => 63
  | 5 => 406
  | 6 => 1241
  | 7 => 411
  | 8 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x5b21fe54
  | 3, 0 => 0xec5f3d06de6def5ba75db76b9edac2819baac3a8777e399b299e7b4003955456
  | 4, 0 => 0xfd9462a4fa1c1a88fa0b8f10f846a7faf3b80436f0be40a0eb167b98ea75db2bea3d1cacea314abde586bd0fddd12bd6d6811e1fd5e07db2d5618771d37ad6f9d34b4d76d2379479c7ac9d5bb6253aadb1c3b58aafae60eaa7727338a21dbb759b2354c1988f4b1b96502cfe8ea6c8098d4c270c8ab7eef4886164457e82dae77da0157377a65f187124b2ff6ceb969b6965735068a0c02867f086e86311019f61d09e5a5ef7307249ac71ec4955ee3448f9e6243b7a241b3adce9c03a02db0a38dda1d7389af61d3796e5e336d7d95835ee84413285a38f303495821b05068b158a78170beff78c09dcd18206e4941005a3cb260550126404e4ba0d
  | 5, 0 => 0x280af2fe27f5624027928b2d259fc3ed248f3d6f248890bc236d2b7b236166f2235975a92312bf9c23094f5b22736fca2189f0032089bfbc2065317d203c0cbf1f4b523c1e84cc591e71c9931e67cd051e0aeef71d660c3b1d5d81cc1b31810f1af05cbd1ab679d218fc71051758de8b164b7c73163041e4160ad16615f058a614f06757148a9622144d062412e314db12b890ab12710d9911f2cb071183ef961056d917104df7da10022fb10f60ac3d0e849b720cd867670972852f0958518a08098a5e07e0943b07140f910482f8f40472a867032d44800303dfd9027e50a60246b8e601ddb03901c37c94015eb38400f8965700eca9f300e4c66d0055dd3f
  | 5, 1 => 0x4f3997864eea78204ebfc3254d728f684d015eec4bc9f9774b60905e499d0d884976348148b688794800ad6047e68de347cfb86a46e93143460cf50b4558ed3242d3526b4295c26d40625e98405998b34030e9753fed36fc3fc343363fc2aeb73f9a6a393f275a2b3e8da0463bf9fdcf3ba248183abd2b843a6bc24b390a903a38392e9537d4a014365d3edd3648ddfe36430b3835acf4f3347704cd33c0ed5033370f7432a9363b316fa7d330e1ec9430046dee2eec39012e1fb4572da7015d2d7e66182ce3c5992ce2d9a52cd7d0932cc8a6002c912aec2c8d24d42c4389d32c29562e2b65b24e2b52dde22a3cd70b2955966829338fa5292e2a09283fea99
  | 5, 2 => 0x74af622c74952e8774262653740d03b27372169e72d6d621704a5814701bb13c6f735ec46dfe06276cbe15f56c1d75886babc7316adf48236a6000596a1087d668a9d5b7688961e9683655f568116bda67ab9aa5669471b06513cf8a64e8f41e64610b7363e6cfbf63acc3d563763b1c63499564632b1b4d622296cd60d6c3516096229e601635005dc43a345d657c085c794b1b5b4761875aa1b17959c94e3c59a7fbdf591223e6588846925856392257e7a62557dd534e57aa162756e755fa56a9591b555ac73a54e3ae5f5483ce0b53ab07dd53a928d7538ce4aa52f099b9528a7d9b526cbad351d0c76951bd65db51b693c4518613185094fe4b4f90ad73
  | 5, 3 => 0x9840be6297d050829727560295f456ee9558d04b94e3231b93fe319492bb6ebc92b57b1f921ace4f91bdafeb9057ccf08f46991d8f0e34268e6b6faa8d8cc6ce8cb2aa518bbb146b8b0d9ad68aff62ab8a9b60f68a62abf7896f42c488fd70a38896a5d288011c09873dc5af86ffe2fe86e2961a865a09288593ceee85799b498296a1148213c270810b979d804226e5803a29987ffcd0ad7fe9b5387e86b6d17e36a1b87dedae067d2cafb67d0086f87cc58af37cc2f6fa7bf546c27bef53257bc3b4e57b4faa107aecfa9579ebcb4579d197a078bad4d377f4128b773d23d876b80a2a768e2ffe7689940676826b757673fc597659fa7875d35bec74c00fa9
  | 5, 4 => 0xc412aa83c397399bc2cf5423c11f0aaabe8d4395bc17e4d6bc02d580baf1a1adbadfab3dbaaeea05b694d4cab645dfadb55ee4a4b53fd67ab480f897b3373983b2a761a2b201495db1a705bcb0de57bdb0ce0fe9b0a435bdb0872f05af2508b6af06e65cae82e5e1adc2b5fcad8eb27eac64bf5fabb3c16daba94b15ab08aaa8aae0ec5eaac79080a8f4b413a8eff6dea8c63ce0a7287159a60cc117a5e2e6eba57fa6d0a542467ea52812d9a4f1cbeca4d79847a421f4f5a4050008a2b69676a22b8d0ea1e0c7a8a1c10daca18aeca1a0dd3c669f7145629ec31c9d9e8f662e9d69e3479cc688bc9bfa15209bad004a9b722c759b6581569b21b1e39a8a9ad0
  | 5, 5 => 0xf01948ffeda5f5ccec6ee61fec60adf4ec0ddd35ebe5a2d9ebb828aceb9df507eaafdc7fea485a85e9341ae9e904bbcde8f683a2e8d8f94ce8b01a6ee7f99561e7c306c2e613a679e5d67fa2e4abd087e28bf070e26b3da1e1eb5003e1e80ea3e1c75f93e0b55fdde032dde7dedd720adedc18eede4ea350ddf5446edcb9b50fdc851ef3dc1db74fda5d6195da1fd197d9b8417fd80fc7efd6e4eb37d6cab792d620c34dd6128b22d5c01b4cd53fa9b8d4f826a6d30ab9bbd1b7c9a7d1490ddad12430b1d0218b7bce68eb80cd62e453cd14d12ecc45b614cba10c23ca1997d6c9aa9889c91cdd4ac7b04ca1c77045cac6d49805c646dcc6c5141640c4a86d6e
  | 5, 6 => 0xffa26b26ff4bb650fed5a1fbfc8b60e1fc189303fc10fb61f97d79fcf94df975f9414837f92dc59af918e3d6f80d9630f742f978f70aa7cdf6552ffef5e7d20ef484df75f37a77cff31229f5f2c9b04ff2549637f1172d39
  | 6, 0 => 0xb3bbeec0aaf61a90a9982c90a5e13fe0a471ec90a2084000a1c195a0a14032d09f08b5809de895c09b2fb5a09a7cef70972852f0958518a0941266a092c0e44092996a00893e0840861319b08384a230811f40a08098a5e07f3401707c3c9630790ff9c073e02a9073894f4073509310721bfeb06f4f0f9065caa5705c2aad805b0569a05ae41e2052c8614052c7e4104e9a55004bbf4cb03c71d9703ab41e0035050550322b61c02f39b3e02edbe8102d6e978029bc7f6028215af0267e20a025a5548024a52df024021a3022c078f01fcdb2801d0fbc601cee2fa01b57b67018699b0015eb3840138de810093e0a1007c73930042bd28003c1023002d69bf
  | 6, 1 => 0x179e4a3f1760dd5a16ec612216c96e0f16a4de10160c6234160b66b41605731715fd656715ca6790158e7f771517936a150bd8f514f1a55014ec478514dcf4de14b85b83149089bf1473f0731464d7531441eea01416609e13fa6b8e13d1ffbe13cedd8c13946fc0138315631368e1be133262f9132c6f5c131bfa1812f7772312e3a9b81296e294128dd4b911d05d1d11b9f82311a9267b10f1d9f410e81b8410e61e5710d7a64f103d2b7a101a0e9c0fd06be30fa281260f9171e80f88fb370f8070a30f663cfe0eaca0b00ea70b700e995a330e3447020e0315ab0dd6056f0d8bfcdd0d8586aa0d751e1b0ce325ef0c9d45110c8ccfdc0bf8afcd0b6b61cb
  | 6, 2 => 0x25baa75525b93abb259f0716259976df24ff542024f5cf302485f879242d345e2400a81123e5580c23e0efc1236d2b7b236793bc2352f7d622fb7ba6228159f921a25fb021801965215b482c215430a320c6e21c2092b5ff209193381ff49c451fb5d19e1f804df41f0c86831ef91fba1ec2246d1e16395c1dfdace51deadfb41d62cd811d373f7f1d351ab81cfc4fc41ce10ed01ccd02ae1cb580ce1cb1a2c91c9700fe1c341b021be920b21b450ede1ae3feaa1ae17c581a774dfa1a762e691a7115d51a5c816019c12acf199d1172195524a7193a4065191c95421869743c184f4097183a9025183709d61815f6ca17fcb75317f979d817cdebd6179f89e7
  | 6, 3 => 0x31ca217d31c166cb31a73326319ac4263186520a313917b33133241630b99d2f30b8edaa3082f97a306bb45a303d92bd30320025301996a7301972212fd26d512f0ff4d52ecf6e292eb53a842e68a0ac2e297cdd2daf5faa2d8282c82d7a4ba42d3d4bf02bb2598e2badaf612ba7bbc42b906be92b6fdbd52b65b24e2b5bf8922b43082f2b3f48702b144a952b11cf122af423922ae44ae52aace84e29ff020229c4b64e29aa82a9299e2cc92968ff2e2937ac552919a3ff28dca08c28c26ce728923e7628780ad128178a2a27f14cc227b801ee27b6af4e2767875c2703b6cb26f831bc26acc4fa269d1cb72697b0652682e91226671b0726557a94264ce762
  | 6, 4 => 0x3fcbbfa13f5ae55d3f4634eb3f2c01463f2af5043f2a14363f219b903f048ba63ee8828b3ecccb883eb297e33e7fa0ab3e59069f3e3d11b73e38dd493ddbece33dce40bc3cd1a8033c8a24f13c4f2ad53c3e5cc83c2338303bbf7f773b973c6f3b707c193a9f0c6e39f23b4439cf7d0b39b4ab46398853b5396af5ab390a903a38fba47c38dcc86a38c384bb38adfd32387c17d53846084737b98dfd379323e6374c65fc373dea70360d5a6435acf4f335a4fef935955c24357f2d2335345f7b351ea747351d0f4834fcb17f34ae8a153451a9d83435889f341cc12c340014ec33f4ef693385ed6e336e46d23354132d32c3e4a3325e87b632533aaa32099913
  | 6, 5 => 0x510a82ca50d83a2d50b6276f4ff6684f4f8cf1b04f87eb1f4f08f1d64ef2d06d4debdee94dd713ec4dd628764d952e304d010f924cda2d654cbff9c04c41f4bf4bf6dd5f4be931384be8487d4a81fee049ae208d494901c349074e7a48f7da3448e76afc48e4597848c9be7c4866ecf248447cd347ac06ec4791d34747842720477f15a4476859764713af884700410b46d030c246b92040465399b045f286e44599d24e4440e88143910b5e436c7203431d830343192178430a135c42f6052042ca771e42ca5b7542c8d915429459c5428e66284287af7d42796b1f41f5b4f541c21e98410799a840a0b0874089333b402f434a4024898f3fe8a3493fce9c8b
  | 6, 6 => 0x5d8290785d7f18815d796c975d7133a25d56fffd5cf08ee25cd779de5c4907235c134cd35bb90c1b5ba866b65b8e33115b24f2685afa0a465af416a95aa854365a8e20915a66700e5a3b399e5a12fd78598100db5962831a595aa6a759153dd958c60c1d58a92b845890221358884692584ab69457dcf94e57adc6a05750106956feecf056a68068569dd68d5692bc1a56897f5f567154d85629d1c656120ec855f7db2355f00b99559afae6556b57625558d2bb553286cc5506f8ca54b59cb054742ae95459e304542a3a9f53f2752253a1199952fee5e352d6de0e52b762d152b47381529a3fdc523d5f9f521fef5b51d84cad519ad5ad515205dc510aa6c8
  | 6, 7 => 0x6b2c80576b2551fe6ad3a5f06a3f452b6a38c2326a2511866993544369428e05691bd7f068c866b268af83fa688be22b6863a7cf67d8fdf367d0cec267afbafc67aa494b678df1d6673ae81067302e5567046a8266f4480f66efac1a66795c2865e4f2be65dda23c65cf0a81656acb6b652f4a3f652cac0765011e0564b1368e64610b73643343a3641974e563b0c7ff639210d36364e489631bc0e1630115a762e99f1f62cb243d6220913261bc0a156171e12960dcb3c860db804460769a71606f2b22605c66cc601635005fe86d305fbe1fd75f65f18c5f2f707f5ef32aa95ee044da5eb4915e5e9ec8ac5e4444f25e2a114d5de372dd5dd4483c5dcd3876
  | 6, 8 => 0x79b8b4e879a3ed95793b342178fb07b7783eeb3e7824b79977a6fcfc76e4448976dce0a376cfd501769f50a57651888a760da77475ed9ceb75cbacd075a25e7c75a01ece755d836274a70f7c74a3bff97490341974898c54743a77ad73d2106573ad78dc734d998572dbea287259347571be67f0719707dd7149743570f1a600706ae22d70561bff704398d36ff960496fee07316f04cbc76ee530a36ee1b23f6edbbea26ed669646e8a1b9e6e6ed1356e59f2806e2de41c6e0280db6da462a66d80e2086d7d85e36d66ae636ce22f526ca07b6e6c8104156c3d99c56c2fe09c6bbfe13e6bbf09616baac7546b85be836b70d9b56b70512a6b6c3f126b580e59
  | 6, 9 => 0x83f8eb6e83e6eee783e69d4c83deb7c983d77f9683bb0f4a839a3bab83626563830ee8a282f544e382f22f0382e0a6b282aa5c5f82a68ba282137956820b072d82092a6e81fb9c0781d3b81481d39b28811fdb7680f1761f806f6aae8055370980260c867fcd1dba7f9da1597f830b6b7f8193347f7038d77f60c37d7f5605327f1cc3b47eb1706c7e86b6d17e69ed5a7e5f85ec7e1d1c697e1c0ff07df05e117ddf03b47dd62b647dd48cde7dc2402f7d88c4b57d76d1867d67265e7d11aa5c7d037fe97cfc66f87cd9d6ca7cb975dc7ca69fac7c89c1b17c6748877bf01c1b7b8fa49a7b60147f7a9c5efd7a7b7e987a5410e57a28d1657a19363f79be213a
  | 6, 10 => 0x8fd40b788f8401728f82bda48f36d0428f2725d88ef9f2ad8e7062e78e5ec3e48e36e8ae8e16abe78e100f488df5dba38de11d3b8db0d2218d8500ee8d50220f8d2b57b78d27fdf38d133fc78cd560158cbf682a8c97895d8c0914c78be8409f8bdb21368bc0ed918b9f52108b2ca3068af0e4328ad94d678aae05938a97428a8a76b5698a3b609889e604cc89d8032889a1d619892a728788f7d34388c7503d8882a615884cb2ea8843c1e187e8588e87aac890873ceed1867ca252861e251485eb762b85e4e92685ce489e85ccd74085c0362485a6027f8593ceee8525e9f384c2d9848495f13e847296988460513084536ba984507ccc843ff53f842b36d7
  | 6, 11 => 0x9bb2b4429b70914b9b349c779aefce899abf5f489aa01a279a88f3ed9987bc709964d93b990c615598ced15798ca0cb698afd91198a865fb985dee8c98402300980072f997ec6c14979aac6a9786a9669761ed0497358e2d9727560296e9c60496c484f59661eed3963660d195eb5ff8959c931f9591b5889588ae2695550778953ce5fd94a6ca969499093e9491b8bc941ee1eb93ef7e0f93e7c7bc93b0ee0093a195a1930822aa92e2ce6692e058eb92c7ed4c92b57b1f92adb9a792aa94f69277eb219246275392429e08924176f6923ef7d89230f6c492230ff791b52c279131eb1d90d0feb790cb0b1a904e32cb9046e2499043fa5a9025f7a98ff305d4
  | 6, 12 => 0xa9ec4b78a9a53b7ca98b07d7a96ded2ca911101ca8ff2411a8f59d02a8cd4cbfa8c598eda8b6ded6a8865c76a8854ffda879d73ea82b803ca7068c25a69a4b19a6630a2aa65b137ca6377c28a60cc117a5e2e6eba5d61b4ba5bbe7a6a5a1cebaa5713716a504b680a4f701eaa4ea82dba4aac68fa496bbefa42b874da357d679a33da2d4a332bcbaa2788004a25e4c5fa2103d09a1f60964a1e4af07a14d2b48a105a836a0fbf99da0eb7491a09fac68a08bf4cca028835a9fd521739fcaea4a9fa04b419f58c82f9f3e948a9ef576069ef2cc619e5126ac9e3798599e1cfa8f9dfdb56e9ccae8139c9cae909c3e876a9c0601429bcc267e9bbb89d39bb4d83c
  | 6, 13 => 0xbb8606edbb84ac52bb58854cbb3a4e59bb39402bbab500ecba700d75b9ebfdb1b8e470deb8d2fa4db7261a46b6f53a3bb6ed2802b6176c05b5fa0f17b5ed8aa6b4d44326b4c1c42fb4b6e1f0b480edc0b45f220eb433a2b9b4196f14b3979ef4b364f025b3498c44b2e16fcab2a753d8b2573bafb238cea5b20b8191b1dbee68b161f471b0ee3cf9b0d41b38b0ba74b7b0956fc7b036174db022753baff00714af589515aeb94543ae4fef87ae3721ebad877491ad5a0655ad0c653cad02d6c3ace8a31eacd132e9acd02670ac7656afac3a71beac1b7ddbac06fc34abee60bfabe710a0abca3007ab8fe291ab6bf5f6aacecb23aa6e0a29aa6388b0aa20f1be
  | 6, 14 => 0xcc7d14fdcba260b5cb7efe93cb6d95a4cb5fefc1cb45bc1ccb2c43e9cabcec30ca724c08ca3e6180ca2edb65c9fde526c9a42ffbc975fc7bc97375c8c95430a7c94157b6c7cea8a2c75c7c7bc7342820c7173f2dc712050cc621c89bc5d27a3ac5cc869dc5595988c550e95cc50e6bb0c4cbca36c46c387dc437da08c3cb5c9fc340f5a8c3166bf7c311a608c2dc60e4c2d2d611c2c72e99c1fbbe41c1f4929ec18fd5b8c07e4f20c05025cebfa20898bf0ca81cbef810dabef1a836bea5bec2be9fcb25be98f3a0be91de38be77aa93be36d424be2dc43cbd32e6f4bd24aec9bcc3f17cbcb645d6bcb53994bca837e5bc67f6b4bc2a66b6bbced012bbc75647
  | 6, 15 => 0xd9252b6cd908778ad8ff3acfd88fcaf0d8847e74d86da96bd853c50dd815588dd7daf9e6d7d9d4add7d31f0fd7c6197dd7b6f5c1d79d4208d78be3cbd72b5820d6c0c964d6a9c838d6a57379d6128b22d5ffa68dd5d4fb24d5c79025d54c997ed5322fa9d52a2ef1d4f4bc97d44682d9d444f47dd43f84bed430c4f8d4281b1dd42413bad410911dd3fbaf59d3f447e4d3cdff2fd3b3cb8ad3461684d32be2dfd30af858d30ab9bbd2ee223dd2df6a56d2b5907fd28fd1cad25a1b65d1ed7350d1d50832d1b7c9a7d15dd9b4d12c9684d11b23bdd11262dfd0cd2591d00ae9a0d00141c8cfe84ad8cfd36617cfd13db3cef2c38dcd80acdfcd3761baccc78c6c
  | 6, 16 => 0xe5a00b77e59b5ebbe591a04be5812b16e51d8354e479f0aae465ade3e44360a3e41f254ee3e66958e3a3bce3e375daafe3428134e31d2a35e31c469de2f50ffbe2ec55e1e2bcef96e28c7419e28bf070e2482a5be23dc374e2340504e2238fcfe199a7abe156680fe156004ae137b06ae1357747e11c5563e0e79b51e090e36de076afc8e074c476e00e60cedfcfc096dfb58cf1df889740df803082df6cfee0df2b043cdeff763aded7e65ddea49429de66f858de08878edde6ab5cddc1047cddb2cc51dd5c651bdd44994ddcc35c1cdc9cc4dedc2f9535dbd83e8adbcb44b2db7670e9db4eb082db38a8c2dabf1cf6dab92959d99d9163d95ddd8ad93f2997
  | 6, 17 => 0xf1130d67f0ed9ce9f0afd4c1f092a579f07e8623f06c8c1bf0558296f04cfc7cf0447a19f043ec38f032c8d7f00e0dedeffb3dedefc8557eefb49827ef8b011fef214c6dee94fa1cee9330f8ee2182a1ede69525edc0be9ceda9f870ed45f4b8ed350a32ed2bc113ed1a66b6ed1497f4ece650f1ece08e9decb00bb1ecad9808ec74a29aec5c8e22ec425a7dec2d65d8ebf915c5eb69c1b4eb4f8e0feaa6bd03ea9d81b5ea83ba28ea5da88be9e6352ee9d907e1e9c44732e982f356e975e829e96766f5e9280fd0e90e69d6e90a2d20e8fda6bee8e0eaa0e8b55c9ee8a9b2a9e865353ee78d2e7fe7873ae2e7706dace726f1fee6d6ca53e67ce273e652ab42
  | 6, 18 => 0xfc6186b5fc5e6debfc5db892fc0c5c98fbfcff54fbb0ef91fbad6f40fb36659efa62bf82fa488bddfa43ba6cfa3ca624fa2b1cfdfa22727ffa18a78dfa140641f9f9d29cf9de27f6f9c3f451f9b2df48f903eb6ef8c743faf8b1fba6f88a3b3ff8889246f8634b01f849175cf805ff41f7c18625f7570b67f7251d9cf705ef89f705243bf6eaf096f6b66afaf69c3755f682bf22f5ecb87df5d32840f5cb55adf5aefc29f5a7cb10f551a598f54c9191f531418cf4d8aac2f4c72bf4f397ec04f377e17bf36ba934f35514f5f3375a94f332952df2da4729f2d1ca8cf2cbd76ff2c01384f279ccb2f26f1bb9f25f990df237e8aff231540cf1807f3af17a8737
  | 6, 19 => 0xffec8cf6ffa26b26ff9dbde6ff936efeff813c11ff6b5c3fff3c825eff368ec1fece6c48fead95f5fea8c4cbfe8e9126fe8be800fe6b0232fe650e95fe2e9a6afdc3ecf8fdb56cfefd3bc33dfd218f98fd1de77ffcc2c847fcbe222bfc8ef1affc6bed2d
  | 7, 0 => 0x2485f87923c2e6b8237b63a623415b6d232f9b7d231567d822166f98221606b121ce839f21a2a1cf2182bb76216887d11cd880781c29bcc41bda94ab1b3fc82619f1da7f19b1e6cb198658c9195f8174194ad16e17b2a16d17a9b9cb176dd38516d8e31016bdbeac16ad550e16175111153da8bc1505006114a6b23414872d8c141b4aa413c367f912c3ee3b12bc9db912b9b5ca1249c6e811d60545110cd5c310aca41e1085cab810710c500ffabc5e0e7be9980e50dca60d4f08d70ba228d00ac26e5a0a5f367908922b2d0835f19406f55670066ea6de064e77b902e5261e02c8ced0029d40ce0211824901e5f4470138461700f0143800d5415c00c30f67
  | 7, 1 => 0x5245951b51b0349f4f577b814f3d47dc4e90445f4e2c26c54e181c254dd5ab314cb41cf04c28cb2a4ba99e664b26645649a9e390483fbe5d47cf14f8479e5ac5477f15a4463ad9dc460f4bda45876178453cea09447179b143f7124542c499aa4241a02e42191045416dcc4a410799a83f9a6a393f689c733f5ab9a13f1df3553d22f5d73c61b92137b848e436a95e293639c19a34df97ca34b409c833531ba132abd2bd300f6a4c2f7892332f542f782f28a1762f0d06222e91394b2de1b1662ce3c5992c6206e82c2660292c1af6ec2b5888332afc17e62afb0b6d2aa13bac2a6e16e5284bd6bb27e3a8ba277a71f0272081ff26f831bc25cd91e924ee3b74
  | 7, 2 => 0x72c2b7ec72883256727d77ed725ca4547171fa216fbbb0286f8996196edab9be6ed249926eca933f6e6ed1356ddf7d246dc599e96d05db7a6ca2f0206c5436476c14b6a06beba3996b70d9b56b56a6106b454bb36adaf0ae692e10a768c866b268111a2b67933ec465e65ebd65d3afb5656acb6b64b37ee463cc237f63bdeb6463069edd62ed09bc62b8a4db62457c0661f5ebf261a0bfac60769a7160490beb602887c15f12804e5ea08a5d5e74fc5b5d6f512d5bb4e5075ad9765e5a3bd4ed5a080500582cb4a057f475df57e3e8db56baafed568436f9566a03545643ba9f55bbd1f4550dcfe654cfd6d55496da9853a251f453206d325276fd385246f923
  | 7, 3 => 0x95d4b45e94777ece944bf0cc941ee1eb93bb1ec893679564928fca0c91f62c1391225c2090aa027290494c0c8ffb421a8fd40b788f1cbef18f1300818f028b4c8dfb50e08d251d198c5f2bff8be8409f8bb6e1da8a68fb87895fdb3b873043c08672ae14863cd907861e25148555411e854ca4e884f7d11f84d010b88399aa59838c081b81b23dce8186991e8175d606811e803b80df900d80b304608086db77802b286e80055dc77fb17ead7dac210e7cd87af27cb261947c89c1b17c53e3667c1bec2b7ad906717aa7035f7a374195797adfab792c266a791a63dc783eeb3e7824b79977cdffa47550029974ef882274ada41f73f63aaa7342a81b73259031
  | 7, 4 => 0xc1975700c14286f8c120ea1dc0f55c1bbf95a6f1beb41838be98f3a0be254cb7bde63789bd073831bca28e85bc5f6c20bc45387bbc1842cabaf1d345ba931e1dba81b0f9b9c2216cb944f33eb81aba69b5e40242b437223bb33e5d05b2fba125b28f5217b19cac3db1452999b017b92fb014fb2cafec2b2dafd47cfcaeadde77ac3a71beabad67c5ab525bfcab07f9e6aaad0c3caa817e3aa96ded2ca912d827a8dcd677a82ef62ba72ff670a6bd2373a6a2efcea5e2e6eba3e41fb8a3c9ec13a22b8d0ea2103d09a1a05f139eb9b91a9ced096a9c14f6c19b17ebb99ae7da409adf2fac9a1405af99ecf514992e50c8978194659661eed396245ed595f8d0d3
  | 7, 5 => 0xeb082094eadbf83cea8085d1e9b0a380e9a5e9c5e96a037fe91abde0e847c2ffe7aa854de5da9ff9e540dfade2ec55e1e28bf070e25e28a0e1dbacfce1cf7d16e1a3ef14e114841ce0ba0062e096023fdfe6ef12df48f99fde659d0dde3a0f0bde1e2226dd1e0fa6dc6253a6db8af949dacab1a6daa6184bd8a77292d887ca38d7a7b4ebd6949a0bd52a2ef1d495aacbd437aebfd3806238d37d4eead36b5dc9d3461684d33cc59fd32be2dfd1cdf8fbd0c2cf46cf4fe8d5cb6151a6cadca862ca81c85bca21c25cca141635c978fa51c975fc7bc94d6c4fc87aabadc5933e73c53e9485c5109df3c24c3ed9c229f7fac220b0d7c1ead472c1d0a0cdc1bbf05b
  | 7, 6 => 0xfffe8025ff936efeff793b59ff53ef57ff286155ff1c5b1cfee96144fea4568cfe51a01efc33dcaafab4a6aefa86fca3f912e86cf8e75a6af8c743faf7197b69f5c354f5f56c9b62f208b3b4f08f8a09eff69d78ecb5009bec090fb3ebabc705eb919360eb33ae96eb20c6ba
  | 8, 0 => 0xfab4a6aef150752eede69525d8f9f269d1cd36f1d0a1e235bf98b147ba2e0454a5e2e6eba5a556eda3f876e682092a6e6e21827555bbd1f444608fe23ed527902932dee32659db281249c6e811927a610ed4e76f0893e084
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x106
  | 3, 0 => 0x5e411a2bc88af1a306
  | 4, 0 => 0x16da2f10941146d16896d7e9e51bcde4d18244146d1689f1307f3828cd4d268b64fcd17a411a252689f1a2bf793c024a35e28da31152b41a27f3f369a0f51aaf20ca35fb4c6a7c
  | 5, 0 => 0xe3dd52321d1c03204828ac42d610a9958be2f9f0e4391f855ea017b3dcc8f87db6204211cbf9db0e77bbc340b293b1d6e9380ae2915893a814ec4d210ca8f38168850d529657c06
  | 5, 1 => 0x5f829301b209c202bf0f16634fa54afdf261853e8f01b02c3c467c6121152213e3d14ae45fbdce4003a395f09e7689c2423713ac36f55fb0c1a9e0bc1cead46ac70f90f5fc21a281
  | 5, 2 => 0x391d0006435184b8453e0c8fa6a7a1d5c70c422fdec7053148c270732fcfed80d3e5d4a28647436e16ba9c72ba85a8d8c9e84829f2a34f1c1d43a7c3bc4e833ba9630278cbb0c205
  | 5, 3 => 0x7ba10d2bf873e1dec25797ce0bf82968e0a510815f61b0514836d66fa1042012e27a24280e3b84e7076a11d11c21afca4ff383b9e8eb1a885ea582026838615f99824203dafccabe
  | 5, 4 => 0xe3e40a328daa474d020afcb26d7ba7802614f3e036655fc794c5e83be8e0e282b8210bf09350e01a549aa26037b99d0a0d0b869f6a6601c03a6431bd8b2a36b86ce0ee4398456fb
  | 5, 5 => 0x5f949ea6b13aeda8d56b985f90f0d815dd000dafdfab9482ecc8d65fbe46a7e10849ae614242e12f97b341b8dd7c319f6d86c3a1b6d551a980b036f3edf464090c1a05a0945d7ebf
  | 5, 6 => 0x22ca5530297e61821a8e0bf51918c270010d57eac3f39c0c88
  | 6, 0 => 0x37869488a119e4d2305014c96830685c34a4550cd7e0d12018c80b0200038203b0bc0cb315a0c02096427c1c304e0f4941c29814382828b2cc4445501c4053388140883552643e83
  | 6, 1 => 0x29ac93e844f8354a9b08948080a281812e210f074760b28124a0632493c9a4852a6d7e260ea5036261d990a27601188465628a741a1c0685c34a5221c80820130680a212993c6a4f
  | 6, 2 => 0x144c41c1aa75124f131c842195f094360115aa8124f551302a460d17058ab3b2a440820d054a039298b0960d1aa0cec391b058a605008100233102a8024c2b828ce0746144944c
  | 6, 3 => 0x1d1c8e81518295362055098363915948349617870508347254ec0d41ac0649a41a54082313264123b102a43ca12d1086a06298041c18289897a75150800020608e41c040c0712a28
  | 6, 4 => 0x1c93c341a010801ca91d940c04d43070364429a4924152a06c12270e2759a5c5e9a016090015c34000e0d440570da840c2029a0cc034111e4debf029800a204b8703828008715009
  | 6, 5 => 0x4a910ca0510810000441aa86ca9100342e463894442230b20d8c1c410d5541a0d130ae4f6308c466a002083c041ca704e2406aa05651252941a1d530243495551e954934882c8e1e
  | 6, 6 => 0x10004380d0b818028b0d08038281ca95364c2b8440479132a91a1a0081098c65527d1a23158d5540d55271385a210bc12000214092a9158812a8f15a5438950e0a0401a1aafd2a56
  | 6, 7 => 0xb284de0d0285c3409279004005008347c23000aca81c4a1ac0e091005c987b4213c90bd1318808760f0344035310680a230f0359cc9158a0344f0594c4071552509e0d0b8ad0839
  | 6, 8 => 0x1018034b82c10000b756a952c1b3c800a60125af41a505518056a54a9a8380938814021c1c86c601a37aa5081d530e446450320c2cbd28880c4011ca0c02991189910932e88c0a1c
  | 6, 9 => 0x6870a2171c928680900a0d54441188d7a2c1e0540a7348898aa680da7c406f27934004800a0c4083069b8dc10159bcdc92271654830328b440aa0d10c1a964e8784e2b540acc250
  | 6, 10 => 0x318e440a8029d81c912c810aa680c05c34344d82c38ab0b9d422ca070615484381841a044332950824b024560d02148468a3c81038695f80506202a9a038860e2715494058052c2c
  | 6, 11 => 0x688cec0d2808402760d3313e51311bc402b0d9c460a84e1bcd2535506428a505afcde01299c04c7442a547606260192a0906abc2e1a4d8912aa4031582c3518295361a2e1404804
  | 6, 12 => 0x29940c0c100a5ce26420a549c4e1015040100e08c460501930aebd029445a62260252a5131110a0604485c00502820cc04f54a44de0528140c01c27aa8e04c052481aa7220001202
  | 6, 13 => 0x52804a6040d0804c1a0588c465a030086801588ad54262a870501c00b1c0a7905afc021b4d9c00a0a028690cae0020d2e7608aa5064c2b9cce693218687406008812a55030686a71
  | 6, 14 => 0xd069261c0685cae830014c0c3538a1ca22705980ec5410098c0a54d931284f5502d549f532a8a61105868a0041588044833714470a54db3c1a17132694a1a008681c1c66af40c1c
  | 6, 15 => 0x1180154230e1bd381a00218401b4e1e404a93781c2cc615aa816061120042cb06924d4aa1cafd2e4f0e0a0ce850d0813e15182501a685501440510218840a9288140c641d86c0c4f
  | 6, 16 => 0x93088572b1313220070701275110544061648c12c9010940de601587154204a94082503026c6a0d0ba541a0d290ac400b06aaccaab0d8006a3b2c8ad5444059c40c324d0683c61
  | 6, 17 => 0x432d8a2444a8d40a1c5a1d4506f0eaa846300d8706aa5079cc0272379d046201a960460252954d0b5290342ec42088034715b8a0cc4e1c8c14244159702e6f068c934265e88c6a59
  | 6, 18 => 0x4004762319010641a2615d541c1a8a072723a140c02014b146a760e0705020068a4e2aa2818038283100950262e0040c200692c0c79069106a0d0113002052b94008602783434a9
  | 6, 19 => 0x915af4d8261c984346f38934903052a6d480407130ae2b15a944005
  | 7, 0 => 0x783c1e070600a1e0f0101c1818814082409838182c020b00c39070d81807000346e04028b408170f0940a1e048c40404008084020158b86231168006e310d0541c0c188380036
  | 7, 1 => 0x8001c18188380800160002630170000e0e028702c2c020780c1e170dc4800020b80006070103406188381813020dc0e0d000c40831020b0261e0204c262e0f01c5a2403868481e
  | 7, 2 => 0x307060160608c720e188ec56001885808061804c1a17000000009038dc6e39100780c200f0105c00000ac3800028241c0c170800a05100ec602d000383006150000006120144826
  | 7, 3 => 0xf03818261b8906e000208c00040d0385818070101a0002098022e188083413160184831098806e15060102605010800e0403818461e020183c000f018720d0b8780e1e0c0103c24
  | 7, 4 => 0x10781c0c0f0b80a22030b86c0d0b8c40c0e028140c2c0308c6e06158040c0e110306c04058b004240d0540802030900c0e0c00c1c18020346213160c07637038b034000f0641c0c
  | 7, 5 => 0xb8022e030e4023700000080602060580e060600013000181a000301c4404028b85c0b028dc0c04020dc0c1c0e01050051b00062040201c1c0e1a8302600000181c04060383005
  | 7, 6 => 0x4c382806800082d0604c3c080f0682a050f0d43c2e000900004070601a37
  | 8, 0 => 0x2000080402010100602010180406010000402020080004
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_134 roots_134 7 s ws hint
  | 1 => checkCutEntry dom_237 roots_237 5 s ws hint
  | 2 => checkCutEntry dom_343 roots_343 8 s ws hint
  | 3 => checkCutEntry dom_454 roots_454 9 s ws hint
  | 4 => checkCutEntry dom_461 roots_461 7 s ws hint
  | 5 => checkCutEntry dom_463 roots_463 6 s ws hint
  | 6 => checkCutEntry dom_469 roots_469 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_472 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_134 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_237 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_343 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_454 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_461 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_463 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_469 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_472 goalM u ys) : RunD dom_472 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_472 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 28 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 28 → Z 3 i = true := (range_split z3_0 z3_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 22 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 161 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 161 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144)))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 215 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 23 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 215 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 85 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 85 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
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
def RootG (s : Nat) := ((roots_472.map (· &&& dom_472)).sublists.all
  (rootCheck dom_472 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_472 roots_472 goal_472 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_472

theorem low_472 : Lower dom_472 roots_472 goal_472 10 := S_472.noCircuit

def dom_473 : Nat := 0xffffffffffffffff
def goal_473 : Nat := 0xffffcfcfeee1cec1
def roots_473 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_473 : Lower dom_473 roots_473 goal_473 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_472

def target (x : Fin 6 → Bool) : Bool := (18446691090705796801 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 11]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_473.testBit r.val = true →
    roots_473.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_473.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_473, Avail mask256 roots_473 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_473 hfan 0 roots_473 roots_473 rfl hsup0
  set out := (execN C.gates roots_473).getD C.output 0
  have hout : out &&& dom_473 = goal_473 &&& dom_473 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_473.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_473 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_473 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_473).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_473)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_473).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_473 &&& mask256 = dom_473 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_473 = goal_473 &&& dom_473 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_473, hd63, hout]
  have hncT : ¬ IsConst dom_473 goal_473 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_473 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_473 roots_473 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_473, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_473 roots_473 0 roots_473 from rfl) hwsD
  have hL := low_473 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126584__k11_aux

theorem PEqualNP.Outside.V_meta_126584__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691090705796801 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691090705796801 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126584__k11_aux.upper, PEqualNP.Outside.V_meta_126584__k11_aux.lower⟩
