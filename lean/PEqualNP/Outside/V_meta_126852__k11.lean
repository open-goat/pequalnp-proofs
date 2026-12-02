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
namespace PEqualNP.Outside.V_meta_126852__k11_aux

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

def dom_170 : Nat := 0x888800008888
def goal_170 : Nat := 0x880800008000
def roots_170 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_170
def pairsG : List (Nat × Nat) := [(11, 15), (7, 15), (3, 35), (11, 43), (39, 47), (39, 35), (3, 15), (11, 47), (7, 47), (3, 43), (7, 35), (39, 43), (11, 35), (39, 15), (3, 47), (7, 43)]
def r1sG : List Nat := [0xb, 0x7, 0x3, 0xb, 0x27, 0x27, 0x3, 0xb, 0x7, 0x3, 0x7, 0x27, 0xb, 0x27, 0x3, 0x7]
def r2sG : List Nat := [0xf, 0xf, 0x23, 0x2b, 0x2f, 0x23, 0xf, 0x2f, 0x2f, 0x2b, 0x23, 0x2b, 0x23, 0xf, 0x2f, 0x2b]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727232323]
def goalM : Nat := goal_170 &&& dom_170
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4d40a4175531ade
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800000000880000008800808000008080080800000808
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x28301089ad3252cd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdfbcebdb61d39e2c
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

def dom_204 : Nat := 0xa0a00000a0a0
def goal_204 : Nat := 0xa02000008000
def roots_204 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_204
def pairsG : List (Nat × Nat) := [(7, 15), (13, 45), (5, 37), (13, 15), (39, 47), (39, 37), (5, 45), (7, 47), (5, 15), (13, 47), (13, 37), (39, 45), (7, 37), (39, 15), (5, 47), (7, 45)]
def r1sG : List Nat := [0x7, 0xd, 0x5, 0xd, 0x27, 0x27, 0x5, 0x7, 0x5, 0xd, 0xd, 0x27, 0x7, 0x27, 0x5, 0x7]
def r2sG : List Nat := [0xf, 0x2d, 0x25, 0xf, 0x2f, 0x25, 0x2d, 0x2f, 0xf, 0x2f, 0x25, 0x2d, 0x25, 0xf, 0x2f, 0x2d]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727252525]
def goalM : Nat := goal_204 &&& dom_204
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaabd8aad1086b5e1
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000a0000000a000808000008080202000002020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2830060ab8b1474e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdef6ebdb63999c66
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_204 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_204 goalM u ys) : RunD dom_204 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_204 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_204.map (· &&& dom_204)).sublists.all
  (rootCheck dom_204 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_204 roots_204 goal_204 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_204

theorem low_204 : Lower dom_204 roots_204 goal_204 4 := S_204.noCircuit

def dom_228 : Nat := 0xaaaa0000aaaa
def goal_228 : Nat := 0xaa2a00008000
def roots_228 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_228 : Lower dom_228 roots_228 goal_228 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800008888, 13, 15)] (by decide +kernel) (by decide +kernel) low_170

def dom_311 : Nat := 0x3300000033
def goal_311 : Nat := 0x2300000001
def roots_311 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_311
def pairsG : List (Nat × Nat) := [(1, 33), (36, 37), (5, 37), (1, 0), (4, 0), (36, 32), (1, 37), (4, 37), (36, 33), (1, 32), (4, 32), (5, 33), (36, 0), (5, 0), (4, 33), (5, 32)]
def r1sG : List Nat := [0x1, 0x24, 0x5, 0x1, 0x4, 0x24, 0x1, 0x4, 0x24, 0x1, 0x4, 0x5, 0x24, 0x5, 0x4, 0x5]
def r2sG : List Nat := [0x21, 0x25, 0x25, 0x0, 0x0, 0x20, 0x25, 0x25, 0x21, 0x20, 0x20, 0x21, 0x0, 0x0, 0x21, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x10101000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_311 &&& dom_311
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8df49ac62efdd135
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000030000000308800000089100000011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1122fdb6aa4d55b2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe700c649c7b638
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 38 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_311 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_311 goalM u ys) : RunD dom_311 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_311 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_311.map (· &&& dom_311)).sublists.all
  (rootCheck dom_311 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_311 roots_311 goal_311 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_311

theorem low_311 : Lower dom_311 roots_311 goal_311 4 := S_311.noCircuit

def dom_356 : Nat := 0x333300003333
def goal_356 : Nat := 0x232300000101
def roots_356 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_356
def pairsG : List (Nat × Nat) := [(9, 41), (1, 33), (44, 45), (36, 37), (13, 45), (5, 37), (1, 0), (4, 0), (36, 32), (12, 8), (44, 40), (9, 8), (9, 45), (1, 37), (1, 41), (4, 37), (36, 45), (12, 45), (5, 45), (36, 33), (1, 32), (9, 33), (4, 32), (44, 37), (44, 41), (12, 40), (13, 37), (13, 41), (4, 8), (36, 40), (5, 33), (1, 8), (9, 40), (9, 0), (13, 8), (36, 0), (12, 0), (44, 32), (5, 0), (44, 8), (1, 45), (4, 45), (4, 33), (9, 37), (12, 37), (12, 41), (36, 41), (4, 40), (5, 41), (1, 40), (44, 33), (9, 32), (5, 8), (12, 32), (13, 40), (36, 8), (5, 32), (13, 33), (44, 0), (13, 0), (4, 41), (12, 33), (5, 40), (13, 32)]
def r1sG : List Nat := [0x9, 0x1, 0x2c, 0x24, 0xd, 0x5, 0x1, 0x4, 0x24, 0xc, 0x2c, 0x9, 0x9, 0x1, 0x1, 0x4, 0x24, 0xc, 0x5, 0x24, 0x1, 0x9, 0x4, 0x2c, 0x2c, 0xc, 0xd, 0xd, 0x4, 0x24, 0x5, 0x1, 0x9, 0x9, 0xd, 0x24, 0xc, 0x2c, 0x5, 0x2c, 0x1, 0x4, 0x4, 0x9, 0xc, 0xc, 0x24, 0x4, 0x5, 0x1, 0x2c, 0x9, 0x5, 0xc, 0xd, 0x24, 0x5, 0xd, 0x2c, 0xd, 0x4, 0xc, 0x5, 0xd]
def r2sG : List Nat := [0x29, 0x21, 0x2d, 0x25, 0x2d, 0x25, 0x0, 0x0, 0x20, 0x8, 0x28, 0x8, 0x2d, 0x25, 0x29, 0x25, 0x2d, 0x2d, 0x2d, 0x21, 0x20, 0x21, 0x20, 0x25, 0x29, 0x28, 0x25, 0x29, 0x8, 0x28, 0x21, 0x8, 0x28, 0x0, 0x8, 0x0, 0x0, 0x20, 0x0, 0x8, 0x2d, 0x2d, 0x21, 0x25, 0x25, 0x29, 0x29, 0x28, 0x29, 0x28, 0x21, 0x20, 0x8, 0x20, 0x28, 0x8, 0x20, 0x21, 0x0, 0x0, 0x29, 0x21, 0x28, 0x20]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_356 &&& dom_356
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa73d6342
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x333300000000c0c00000c0c111100001111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x48440a82189050cfff5f6fc7fcf87bc34a4f6b833cb878c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf36fff216ffff53f00001b000487b03ccdfa80ffb2500fc0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
  | 3, 0 => 0x917cb1b5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_311 roots_311 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_356 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_311 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_356 goalM u ys) : RunD dom_356 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_356 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_356.map (· &&& dom_356)).sublists.all
  (rootCheck dom_356 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_356 roots_356 goal_356 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_356

theorem low_356 : Lower dom_356 roots_356 goal_356 4 := S_356.noCircuit

def dom_426 : Nat := 0xcccc0000cccc
def goal_426 : Nat := 0x880800008000
def roots_426 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_426 : Lower dom_426 roots_426 goal_426 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800008888, 14, 15)] (by decide +kernel) (by decide +kernel) low_170

def dom_453 : Nat := 0xf0000000f
def goal_453 : Nat := 0xb00000001
def roots_453 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_453
def pairsG : List (Nat × Nat) := [(1, 33), (3, 35), (34, 35), (1, 0), (2, 0), (34, 32), (1, 35), (2, 35), (3, 33), (2, 32), (1, 32), (34, 33), (34, 0), (3, 0), (2, 33), (3, 32)]
def r1sG : List Nat := [0x1, 0x3, 0x22, 0x1, 0x2, 0x22, 0x1, 0x2, 0x3, 0x2, 0x1, 0x22, 0x22, 0x3, 0x2, 0x3]
def r2sG : List Nat := [0x21, 0x23, 0x23, 0x0, 0x0, 0x20, 0x23, 0x23, 0x21, 0x20, 0x20, 0x21, 0x0, 0x0, 0x21, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x10101000000, 0x20202000000, 0x30303000000]
def goalM : Nat := goal_453 &&& dom_453
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf5c548dda0489875
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000c0000000ca0000000a500000005
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1824fbb6a54b5ab4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe700c649c7b638
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 36 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_453 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_453 goalM u ys) : RunD dom_453 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_453 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_453.map (· &&& dom_453)).sublists.all
  (rootCheck dom_453 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_453 roots_453 goal_453 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_453

theorem low_453 : Lower dom_453 roots_453 goal_453 4 := S_453.noCircuit

def dom_498 : Nat := 0xf0f00000f0f
def goal_498 : Nat := 0xb0b00000101
def roots_498 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_498
def pairsG : List (Nat × Nat) := [(9, 41), (1, 33), (42, 43), (3, 35), (11, 43), (34, 35), (1, 0), (2, 0), (34, 32), (9, 8), (10, 8), (42, 40), (1, 41), (9, 43), (34, 43), (10, 43), (3, 43), (1, 35), (2, 35), (3, 33), (2, 32), (42, 41), (1, 32), (34, 33), (9, 33), (11, 41), (11, 35), (1, 8), (42, 35), (10, 40), (2, 8), (34, 40), (9, 40), (9, 0), (34, 0), (10, 0), (42, 32), (3, 0), (11, 8), (42, 8), (1, 43), (2, 43), (10, 41), (34, 41), (2, 33), (3, 41), (2, 40), (9, 35), (1, 40), (10, 35), (11, 33), (10, 32), (9, 32), (42, 33), (3, 32), (3, 8), (11, 40), (34, 8), (42, 0), (11, 0), (2, 41), (10, 33), (3, 40), (11, 32)]
def r1sG : List Nat := [0x9, 0x1, 0x2a, 0x3, 0xb, 0x22, 0x1, 0x2, 0x22, 0x9, 0xa, 0x2a, 0x1, 0x9, 0x22, 0xa, 0x3, 0x1, 0x2, 0x3, 0x2, 0x2a, 0x1, 0x22, 0x9, 0xb, 0xb, 0x1, 0x2a, 0xa, 0x2, 0x22, 0x9, 0x9, 0x22, 0xa, 0x2a, 0x3, 0xb, 0x2a, 0x1, 0x2, 0xa, 0x22, 0x2, 0x3, 0x2, 0x9, 0x1, 0xa, 0xb, 0xa, 0x9, 0x2a, 0x3, 0x3, 0xb, 0x22, 0x2a, 0xb, 0x2, 0xa, 0x3, 0xb]
def r2sG : List Nat := [0x29, 0x21, 0x2b, 0x23, 0x2b, 0x23, 0x0, 0x0, 0x20, 0x8, 0x8, 0x28, 0x29, 0x2b, 0x2b, 0x2b, 0x2b, 0x23, 0x23, 0x21, 0x20, 0x29, 0x20, 0x21, 0x21, 0x29, 0x23, 0x8, 0x23, 0x28, 0x8, 0x28, 0x28, 0x0, 0x0, 0x0, 0x20, 0x0, 0x8, 0x8, 0x2b, 0x2b, 0x29, 0x29, 0x21, 0x29, 0x28, 0x23, 0x28, 0x23, 0x21, 0x20, 0x20, 0x21, 0x20, 0x8, 0x28, 0x8, 0x0, 0x0, 0x29, 0x21, 0x28, 0x20]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x20202000000, 0x30303000000]
def goalM : Nat := goal_498 &&& dom_498
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2f86a567
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f00000000c0c00000c0c50500000505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x620089490a04924ffee7efcf6bdcdbc362a5e9cf0b4cda4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf17fff11b7fff93f000283001407e03ccfd940ffe8500fc0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
  | 3, 0 => 0x1aaa567f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_453 roots_453 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_498 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_453 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_498 goalM u ys) : RunD dom_498 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_498 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_498.map (· &&& dom_498)).sublists.all
  (rootCheck dom_498 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_498 roots_498 goal_498 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_498

theorem low_498 : Lower dom_498 roots_498 goal_498 4 := S_498.noCircuit

def dom_539 : Nat := 0xf0f00000f0f0
def goal_539 : Nat := 0xa02000008000
def roots_539 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_539 : Lower dom_539 roots_539 goal_539 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0, 14, 15)] (by decide +kernel) (by decide +kernel) low_204

def dom_563 : Nat := 0xff00000000
def goal_563 : Nat := 0x2b00000000
def roots_563 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_563
def pairsG : List (Nat × Nat) := [(36, 37), (34, 35), (34, 32), (39, 35), (36, 32), (39, 37), (36, 33), (34, 33), (38, 35), (38, 37), (38, 32), (39, 33), (34, 37), (36, 35), (38, 33), (39, 32)]
def r1sG : List Nat := [0x24, 0x22, 0x22, 0x27, 0x24, 0x27, 0x24, 0x22, 0x26, 0x26, 0x26, 0x27, 0x22, 0x24, 0x26, 0x27]
def r2sG : List Nat := [0x25, 0x23, 0x20, 0x23, 0x20, 0x25, 0x21, 0x21, 0x23, 0x25, 0x20, 0x21, 0x25, 0x23, 0x21, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x222222202020, 0x242424202020, 0x262626202020]
def goalM : Nat := goal_563 &&& dom_563
def NN : Nat → Nat
  | 2 => 1
  | 3 => 9
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa5c445a5
  | 3, 0 => 0xe1b622a2d942fcfbc8fdd524bd3d9148a5c445a5673b9eee6498bc453153fa9d154e8eea
  | 4, 0 => 0xd942fcfbc27e7d61bd3d9148a47dba717eff7e267e3ec28c6d600fb13cf50de13153fa9d
  | 5, 0 => 0xd942fcfb
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x5103
  | 3, 0 => 0x974309753098730972305103751040b6530951309213
  | 4, 0 => 0x9753976540972397524a975497504b97549753409513
  | 5, 0 => 0x9753
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfc00000000fa00000000f000000000ea00000000cc00000000c000000000aa00000000a800000000a000000000550000000033000000000f00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffef79ef79cf28dfaecf2888288828882877d720511086
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x332b7beb12217beb210a00007beb332b12218414def5edde
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 12 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 12 0 = true)
def wireS (i : Nat) := if i < 12 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 12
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_563 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_563 == dom_563) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_563 goalM u ys) : RunD dom_563 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_563 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
def RootG (s : Nat) := ((roots_563.map (· &&& dom_563)).sublists.all
  (rootCheck dom_563 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_563 roots_563 goal_563 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_563

theorem low_563 : Lower dom_563 roots_563 goal_563 6 := S_563.noCircuit

def dom_564 : Nat := 0xff000000ff
def goal_564 : Nat := 0x2b00000001
def roots_564 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_564 : Lower dom_564 roots_564 goal_564 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_563

def dom_565 : Nat := 0xff000000ff
def goal_565 : Nat := 0x2b00000001
def roots_565 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_565
def pairsG : List (Nat × Nat) := [(1, 33), (36, 37), (3, 35), (5, 37), (34, 35), (1, 0), (2, 0), (34, 32), (39, 35), (4, 0), (36, 32), (39, 37), (1, 37), (4, 37), (1, 35), (2, 35), (3, 33), (36, 33), (7, 35), (2, 32), (1, 32), (34, 33), (38, 35), (4, 32), (38, 37), (5, 33), (7, 37), (34, 0), (36, 0), (3, 0), (5, 0), (6, 0), (38, 32), (39, 33), (34, 37), (4, 33), (5, 35), (3, 37), (2, 33), (6, 35), (6, 37), (36, 35), (3, 32), (7, 33), (6, 32), (5, 32), (38, 33), (39, 32), (38, 0), (7, 0), (2, 37), (4, 35), (6, 33), (7, 32), (39, 0)]
def r1sG : List Nat := [0x1, 0x24, 0x3, 0x5, 0x22, 0x1, 0x2, 0x22, 0x27, 0x4, 0x24, 0x27, 0x1, 0x4, 0x1, 0x2, 0x3, 0x24, 0x7, 0x2, 0x1, 0x22, 0x26, 0x4, 0x26, 0x5, 0x7, 0x22, 0x24, 0x3, 0x5, 0x6, 0x26, 0x27, 0x22, 0x4, 0x5, 0x3, 0x2, 0x6, 0x6, 0x24, 0x3, 0x7, 0x6, 0x5, 0x26, 0x27, 0x26, 0x7, 0x2, 0x4, 0x6, 0x7, 0x27]
def r2sG : List Nat := [0x21, 0x25, 0x23, 0x25, 0x23, 0x0, 0x0, 0x20, 0x23, 0x0, 0x20, 0x25, 0x25, 0x25, 0x23, 0x23, 0x21, 0x21, 0x23, 0x20, 0x20, 0x21, 0x23, 0x20, 0x25, 0x21, 0x25, 0x0, 0x0, 0x0, 0x0, 0x0, 0x20, 0x21, 0x25, 0x21, 0x23, 0x25, 0x21, 0x23, 0x25, 0x23, 0x20, 0x21, 0x20, 0x20, 0x21, 0x20, 0x0, 0x0, 0x25, 0x23, 0x21, 0x20, 0x0]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x10101000000, 0x20202000000, 0x30303000000]
def goalM : Nat := goal_565 &&& dom_565
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 38
  | 5 => 47
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x424ccfec
  | 3, 0 => 0x8b97cd9e5706fd5c5274dabf371e112e22494201062f36a2
  | 4, 0 => 0xfb0077e4e2e3e85be1b9a204dac7c652c8c1b441c61f9078b195839ea41c4815a1913974a1505bc791cec1b38db15799873b57d277574a6674fe4647700a614867f191b661393b45602653dc54704fbc4e1881c64bd83e9e47461c013fb1ecb23918e11038ae230f2f2ca73c2a95cdbe27ecaa9122f99dd81e3e64a9187a354d171a8343137678310d06d6490b96d20108d15a6b05a809aa
  | 5, 0 => 0xf6c67d1dea9a108ce91adc70e7213d63dee40c6ccb872bd7c2139100bf3dac73bd92f583baf0d1bab6fd1efdb506dc6fad76257ba666c4e0a62c6e2da1a9fbda98ed895795f3f7ba8a925ca18a6dc320855d9d9d8105c61f7c0c99146d592d156c288ba8658f800660b52ca4607287885edcd0f9596af1854f171cd3472bb1a8413380713e9ef9553dd0dff93695578b2ffabb1e1f670f001cbdebd313f3affc130fa5eb0f8653f40a1d5da50a1bca090899992c04bbd7c301d8178b
  | 6, 0 => 0xc4a547d2ba6e77cea71197399b5b93198ac538fc717e631c661cc8033bfcf2ea195b4b5b
  | 7, 0 => 0x76e5fe7b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x132443
  | 3, 0 => 0x2ba18302a55330234c93ad424440235d334cc2454
  | 4, 0 => 0x2b8d4250089434940278973500a625d4402271751008a14cf40226974d009d74d040225d30500ae7855402b8d7510089750240275d54d00acc24540174c50d009a28574
  | 4, 1 => 0x227574d00aa25d3402b897190089d6d7402ba153100ae258c40215d315008a14c9402b554010099750540285544d0089b5d4402689425009a25cc402b9173100aea5544
  | 4, 2 => 0xad43091540ae261740144c91500ae589940225d30d008933094
  | 5, 0 => 0x228574d2b89a5cc5ae25cc296b8973cc58a15d44d409a25d44ae28543d6b89a5d458975133d6b89750150225d4352ba1751158a17d7516b8975125ae25091d6b9d75545
  | 5, 1 => 0x22513252baa25d450225d3312b89730958a05d44d625d44cc5897513396b857505502ba15512b8a15095ae78a15d625d44c95ae2857316b8942485ad750f156b89e5d45
  | 5, 2 => 0x225d44cd5ae8894256b89754c502b509152ba225cc502b88c252b89750058975544d6b8975035ae250c2540ae27574a225d44d6b9625cb5ae2757516b5d42455
  | 6, 0 => 0x2b8975545ae88975140ae2509402b897312b89750c50225d44d2b8975095ae2857516b89750f5
  | 7, 0 => 0xae25d44
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800000088880000000055000000ff55000000555000000050440000004433000000333000000030220000002215000000150f0000000f0d0000000d0a0000000a05000000ff05000000050300000003
  | 1 => 0xee00000000ec000000ecea000000eaea000000c0ea00000000dd000000dddc000000dcd5000000d5cc000000ccc4000000c4c0000000c0aa000000aaaa00000000a8000000a8a0000000a0a000000000
  | 2 => 0xff00000000fe000000fefe00000000fc000000fcfa000000fafa00000000f5000000f5f4000000f4f2000000f2f0000000f0ee000000eeee000000cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc51844480a120902000800002401fbffefffffb7f9d53cd99eaa6d232a71323844c0455471625a203404110c29493b158822185282260a0040208420a05230093062aa9b4820232141ce87a840464282980d40008404022a04af8f7f3baf7cbf4200220414406800000000105021
  | 1 => 0x83800e12c01321dff7dfbdb627739fed9f3aaac96f3d9838544090083800602801201ff7fbef7bebf5bfeff7def7d7eb7fdbcf9deeafd2efbbcf5adb13a9df671e35b227439ecc1c2a2048062ac326615592d810004000012018ab0c998142433154092302048440800200000900
  | 2 => 0x83840e32c41b25fffffffffffffe0e1038cb106c97fffffffefafdef7ff77efaefe5f07080c4508340bffdefeff757ed7ffbdfdfeeafdaf7f737afacfe57efee6f5f18bc2bbfefbf7beecfef7dde7ad6d89d4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x10052000898228200a40011304531da00fc4c037063b401f89806e00000000000000000000000000003bfeb7ffdd9f758401240500380a2892dc0e4670178ed007e2601b83dff6dfd7fe3faebb691f8dcc7f43095b404cf822b8ed007e2601b831da00fc4c037073fc4bfabb06e1
  | 1 => 0x3897fc0ecff23e300ed01513e478e25ff03b3fc8f9c4bfe0767f91f3897fc0ecff23faeda47e3731fd0401480022608a63b401f89806e0100520008982280000000000000000000000000001c4bfe0767f91f3897fc0ecff23e300ed01513e4782009202801c050401240500380a
  | 2 => 0x79fffe0ffffb3e712ff81d9fe47ce25ff03b3fc8f8c03b40544f91e3897fc0ecff23e712ff81d9fe47f3da92fecc1f750401240500380a2892dc0e4670161004901400e028e25ff03b3fc8f9c4bfe0767f91f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x12440800481020003040c000a1020002440800081020001840c00061020001440800041020000840c00021020000000c0000002000000040000000
  | 1 => 0xd100880d24482021112080c400e2030d120808280620206008808140c203
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 44 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 12 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 44 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 44 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 44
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
  | 3 => 1
  | 4 => 29
  | 5 => 62
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc8a3d539
  | 4, 0 => 0xe728b7bbd23bc857d014bf7ecc322b68c7eb42c4b6fd1efdaed266ddad704d97ad09c3ada71197399b5b93199338555188942f0f7f9298e77eae48777cde2aef76e5fe7b717e631c6a8ba7d9693bc2fb65f3339c58689651503f1997472bb1a83c8941d5350a568f33fbe89208d5642408603f2a
  | 5, 0 => 0xd6deb3a4cbf0d4b4b4a36266b09efc93a221b480a0baef279504eb0793d55c928e51c0628cc6215f8c56714c8ac538fc866d617e829bbc42821fa1487cde2aef786cfdee76e5fe7b7493bc3c6ec2c0b36c47d0d26a0f71126985ef776888f0826696508f661cc80364167b03630cbc9360217ee15cd2ec625c9a88a15bf16a365b91be725b6a853b5af99ce25976a32e58689651527662764fdbba524fb4811b4986e4194616133b45105ad94220bbf13e691b6933d3763032bdd7c32dcdf17d2c645ddf2b85da572987e3141ca27fa61be1c40c1a2964b70f308f110b03113107bb7a7805db597a04bc685404b4edfc03cf180803ae1c64
  | 6, 0 => 0x76e5fe7b708f56695e2627a43e9727f5385d57c42b6625b42b3eec7d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x12
  | 4, 0 => 0x5042ac8114962804ee369004b8a16b12c4
  | 5, 0 => 0x16304823900714c4791831208a22089111c4031081044421002110e71200002d807bc2100407
  | 6, 0 => 0xc4210842
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_311 roots_311 4 s ws hint
  | 1 => checkCutEntry dom_453 roots_453 4 s ws hint
  | 2 => checkCutEntry dom_563 roots_563 6 s ws hint
  | 3 => checkCutEntry dom_564 roots_564 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_565 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_311 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_453 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_563 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_564 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_565 == dom_565) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_565 goalM u ys) : RunD dom_565 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_565 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 38 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 47 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 23 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 47 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
def RootG (s : Nat) := ((roots_565.map (· &&& dom_565)).sublists.all
  (rootCheck dom_565 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_565 roots_565 goal_565 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_565

theorem low_565 : Lower dom_565 roots_565 goal_565 8 := S_565.noCircuit

def dom_591 : Nat := 0xff00
def goal_591 : Nat := 0x8100
def roots_591 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_591
def pairsG : List (Nat × Nat) := [(11, 15), (13, 15), (14, 15), (12, 8), (9, 8), (10, 8), (12, 15), (9, 15), (10, 15), (13, 8), (14, 8), (11, 8)]
def r1sG : List Nat := [0xb, 0xd, 0xe, 0xc, 0x9, 0xa, 0xc, 0x9, 0xa, 0xd, 0xe, 0xb]
def r2sG : List Nat := [0xf, 0xf, 0xf, 0x8, 0x8, 0x8, 0xf, 0xf, 0xf, 0x8, 0x8, 0x8]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x90909080808, 0xa0a0a080808, 0xb0b0b080808]
def goalM : Nat := goal_591 &&& dom_591
def NN : Nat → Nat
  | 3 => 14
  | 4 => 20
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd8484119a5d5c79e9710311e885b5cd64f50c48248872c38408b2e023c1a944b2f4eedce2ab6fc4a2089574e1f7f23dc1d5bff761bf165ca
  | 4, 0 => 0xd8484119a5d5c79e987193419710311e969377e487cde16469f7b1e565ff19c66420fe695b321b6556e16ec14a22ed67482c9a793b5d56e72c1bd86f17b073ec122fccd0037af888036a3650016460fb
  | 5, 0 => 0xd8484119a5d5c79e122fccd0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x20d49c1a53814865208e0d41b9223820870798e2d49b54938a4875614e4d49a9243
  | 4, 0 => 0x835274824e448356949c1a54834e5482d244835204a41a946a4404a412446a4414a41a548352546a4a24824a44835234
  | 4, 1 => 0x41a93041a539c1a94040a43
  | 5, 0 => 0x41a93041a53835254
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xee00ce00cc00c000bb00b000aa00a200a00088005500330022000f000c000a00
  | 1 => 0xfc00fa00f500f400f200f000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfb7db5d25404adb24aa9329220280156c2da2929b1921891
  | 1 => 0xf6fedf76e76e6de64e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1c71c71c71c7fff1c71c71c71c71c7e38e38000e38000000
  | 1 => 0x1c71c7fff1c71c71c7
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 22 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 22 0 = true)
def wireS (i : Nat) := if i < 22 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 22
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_591 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)], [(0xa0a0a0a0a0a0a0a, 3)], [(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_591 == dom_591) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_591 goalM u ys) : RunD dom_591 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_591 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 14 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 20 0 = true)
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
def RootG (s : Nat) := ((roots_591.map (· &&& dom_591)).sublists.all
  (rootCheck dom_591 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_591 roots_591 goal_591 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_591

theorem low_591 : Lower dom_591 roots_591 goal_591 6 := S_591.noCircuit

def dom_592 : Nat := 0xff000000ff00
def goal_592 : Nat := 0xab0000008100
def roots_592 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_592 : Lower dom_592 roots_592 goal_592 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_591

def dom_611 : Nat := 0xffff0000ffff
def goal_611 : Nat := 0xab2b00008101
def roots_611 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_611 : Lower dom_611 roots_611 goal_611 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 7, 15)] (by decide +kernel) (by decide +kernel) low_565

def dom_615 : Nat := 0xffff
def goal_615 : Nat := 0x8101
def roots_615 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_615 : Lower dom_615 roots_615 goal_615 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00, 7, 15)] (by decide +kernel) (by decide +kernel) low_591

def dom_619 : Nat := 0xffff00000000
def goal_619 : Nat := 0xab2b00000000
def roots_619 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_619 : Lower dom_619 roots_619 goal_619 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000000000, 39, 47)] (by decide +kernel) (by decide +kernel) low_563

def dom_620 : Nat := 0xffff0000ffff
def goal_620 : Nat := 0xab2b00008101
def roots_620 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_620
def pairsG : List (Nat × Nat) := [(11, 15), (9, 41), (1, 33), (44, 45), (36, 37), (42, 43), (7, 15), (3, 35), (13, 45), (5, 37), (13, 15), (11, 43), (39, 47), (34, 35), (14, 15), (46, 47), (1, 0), (2, 0), (34, 32), (39, 35), (4, 0), (36, 32), (39, 37), (12, 8), (44, 40), (9, 8), (10, 8), (42, 40), (3, 15), (9, 45), (1, 37), (11, 47), (12, 15), (44, 47), (1, 41), (9, 15), (4, 37), (36, 45), (10, 15), (42, 47), (12, 45), (9, 43), (34, 43), (5, 45), (10, 43), (7, 47), (14, 47), (5, 15), (3, 43), (1, 35), (13, 47), (6, 15), (38, 47), (2, 35), (46, 43), (3, 33), (36, 33), (7, 35), (2, 32), (39, 43), (42, 41), (1, 32), (34, 33), (9, 33), (38, 35), (4, 32), (44, 37), (11, 41), (44, 41), (46, 45), (12, 40), (11, 35), (38, 37), (13, 37), (13, 41), (4, 8), (36, 40), (39, 45), (5, 33), (46, 15), (1, 8), (42, 35), (10, 40), (7, 37), (39, 15), (2, 8), (34, 40), (9, 40), (9, 0), (34, 0), (10, 0), (42, 32), (13, 8), (36, 0), (3, 0), (12, 0), (44, 32), (14, 8), (46, 40), (5, 0), (44, 8), (11, 8), (6, 0), (38, 32), (42, 8), (39, 33), (12, 47), (1, 45), (3, 47), (4, 15), (36, 47), (10, 47), (1, 15), (9, 47), (2, 15), (34, 47), (4, 45), (1, 43), (2, 43), (6, 47), (5, 47), (13, 43), (44, 15), (38, 43), (42, 45), (10, 41), (14, 43), (34, 37)]
def r1sG : List Nat := [0xb, 0x9, 0x1, 0x2c, 0x24, 0x2a, 0x7, 0x3, 0xd, 0x5, 0xd, 0xb, 0x27, 0x22, 0xe, 0x2e, 0x1, 0x2, 0x22, 0x27, 0x4, 0x24, 0x27, 0xc, 0x2c, 0x9, 0xa, 0x2a, 0x3, 0x9, 0x1, 0xb, 0xc, 0x2c, 0x1, 0x9, 0x4, 0x24, 0xa, 0x2a, 0xc, 0x9, 0x22, 0x5, 0xa, 0x7, 0xe, 0x5, 0x3, 0x1, 0xd, 0x6, 0x26, 0x2, 0x2e, 0x3, 0x24, 0x7, 0x2, 0x27, 0x2a, 0x1, 0x22, 0x9, 0x26, 0x4, 0x2c, 0xb, 0x2c, 0x2e, 0xc, 0xb, 0x26, 0xd, 0xd, 0x4, 0x24, 0x27, 0x5, 0x2e, 0x1, 0x2a, 0xa, 0x7, 0x27, 0x2, 0x22, 0x9, 0x9, 0x22, 0xa, 0x2a, 0xd, 0x24, 0x3, 0xc, 0x2c, 0xe, 0x2e, 0x5, 0x2c, 0xb, 0x6, 0x26, 0x2a, 0x27, 0xc, 0x1, 0x3, 0x4, 0x24, 0xa, 0x1, 0x9, 0x2, 0x22, 0x4, 0x1, 0x2, 0x6, 0x5, 0xd, 0x2c, 0x26, 0x2a, 0xa, 0xe, 0x22]
def r2sG : List Nat := [0xf, 0x29, 0x21, 0x2d, 0x25, 0x2b, 0xf, 0x23, 0x2d, 0x25, 0xf, 0x2b, 0x2f, 0x23, 0xf, 0x2f, 0x0, 0x0, 0x20, 0x23, 0x0, 0x20, 0x25, 0x8, 0x28, 0x8, 0x8, 0x28, 0xf, 0x2d, 0x25, 0x2f, 0xf, 0x2f, 0x29, 0xf, 0x25, 0x2d, 0xf, 0x2f, 0x2d, 0x2b, 0x2b, 0x2d, 0x2b, 0x2f, 0x2f, 0xf, 0x2b, 0x23, 0x2f, 0xf, 0x2f, 0x23, 0x2b, 0x21, 0x21, 0x23, 0x20, 0x2b, 0x29, 0x20, 0x21, 0x21, 0x23, 0x20, 0x25, 0x29, 0x29, 0x2d, 0x28, 0x23, 0x25, 0x25, 0x29, 0x8, 0x28, 0x2d, 0x21, 0xf, 0x8, 0x23, 0x28, 0x25, 0xf, 0x8, 0x28, 0x28, 0x0, 0x0, 0x0, 0x20, 0x8, 0x0, 0x0, 0x0, 0x20, 0x8, 0x28, 0x0, 0x8, 0x8, 0x0, 0x20, 0x8, 0x21, 0x2f, 0x2d, 0x2f, 0xf, 0x2f, 0x2f, 0xf, 0x2f, 0xf, 0x2f, 0x2d, 0x2b, 0x2b, 0x2f, 0x2f, 0x2b, 0xf, 0x2b, 0x2d, 0x29, 0x2b, 0x25]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x10101000000, 0x20202000000, 0x30303000000]
def goalM : Nat := goal_620 &&& dom_620
def NN : Nat → Nat
  | 4 => 10
  | 5 => 175
  | 6 => 273
  | 7 => 94
  | 8 => 10
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc85001cc99639142928877b8839bfda8691b2a045263f85b3315a9ab2cce049e2009842f1f501002
  | 5, 0 => 0x462f305e4398814f4262beaf410e66e640887aab4073a6203f8ab51f3f38f3553eb8edba3b3b0b3739d196ea388bd12136a7e2be36193c79346ecf4e32d43a3d32aaf47d324bcc6b3193abcc2f7c6b452bf4170f25c3589225b7955122dc33a322dab2da2260adb0213a2bfb204584941f4c6a5b1e78a1af1de106f91d0c8e191cda68c41c9c8a891b337c1a1b1a990a1afdee741af286ee1a14f97d1a10c38b192682e6189f57ec1661c13d1641670415cbd77d1515ae3e143587cd1392c59811b369fa0e762abb0e5641c00d61097f09f7f2bb0905b1770794242c06cbbfce0631958a0624ec68040a0cd602a0bc1301d8df5001c97a47016fb0fd0082e15f
  | 5, 1 => 0x898b26e189423c698788139286db470f858b390e83fb146883653f6c8349cc3c832930b382de14728268b47681446b4c80d130fa8080238a804326087f546ac47cc42e657c9a8fb57c277b607b5a76937a1d572e799ec52778ae9053779fc60577988ed377937d8c736d25e873503acb707e1421704075776ade518f692ee89268c3edda6868e1b5675b35e06543f55965028c0a6304ccae5eddfce15b242d1858a23cee5870300357e0dd875713872455dcc28f52d4182d528583b8522ebfbd520c43a151dd8f7351a019055185590050fb062e500d447f4f8cd5924e3160f54d168a5e4c2ce5f34b7ce1384b602ef34a126a104752ef0746a0e04c468bd44c
  | 5, 2 => 0xfe853154f6c1fcc2f34a6a3feec9236aeb72a1e7e8653708e6d94c3be5ce87f9e3dd81ade1f3a54dd698b338d26b0165d1d38a2ad0f65662cc692638c34c6083c2db052bc2aeec89be201601bc4b0027bb849c0cb8eb5254b76b74fbb7323898b69e77fbb5d5fba2b296760fafe4e142af7f764dadd73dd5add307e3ac9a5a6bab6ea1a5a922f38aa8cb228e9f506d3f9bf2d90498d402959827716e95bef56a94de24bb937d66ff8d137b178c83403c8c2ff1698a84411a8a1cb4ac
  | 6, 0 => 0x23edfdc7232955f52301f354227557fa21e353fe21074a23201256331f9e12291e6483521da25f031d8a50a51c139a9b1b5f9adc1a8df55c1a6a4a2b1a68948719caa54219a50bc1195e0274181b0db517f2685e17a516d4177c3c3816afde9315ac59581559673c13fc808112f6657512c15dc7123608d911ed40cb11bcd69e115fceec11245d8e1100b5f30fb695700f30d7020f2a314a0cce63120cb8ef060c9d23ff0aec0c210adf02e80abb33b80a0831df093047db092d16930923517c07d4066807baffa207a6a24306bde076069e79d9068ca26d057104a1053891a105361b0c0391a4f7025a0a1d021a9763018b3ef6017d8302008d27380012f3a3
  | 6, 1 => 0x4a671a064a448f5a49bc95e448bb0d304888e7db482dd17c477af40e46671f6b45bf42a24538097444245b4443ec380f4386f19643289393420694b941e1853d41893648406068d93fbda6c43fa9db503f63e6a53ef4a0a73ecd3b8b3dfbcb0a3dd50fb43dc4c75f3dbf6d523d8289b63c752ac63c39cde43ba6b5dd39592f0b38e899f3388d4bfb371896cc36b25e0b3628e5bd3593237a3434db8e33d0a50a33ada9fd32ff9e0730dadd022f7931982eff09292da4ff9c2d699a7e2d20e6362ce3197e2c2393a52bbb15d22adf57cb2a7baee528f9de4e28315f902827061b2744aa93272f113026efd9e424c565e924bcc620249a15122445cec324424416
  | 6, 2 => 0x800c196e7feb15de7f9823c27e82fa437d73d1577bfb93247bbfbdee7b84d4597b67ecf27a39bea47a35fb0b79f6962379ba3374796f938877b46d7177748f8c7761b51477398d4476dbe08576856fca758a8c7675630e0a7446ee6572ca5e157281564c716e3ff1714daedc70cb5ef36f29e8a66f18113a6ef5b34a6ebbc7d96e889acc6c8a615a6b324b8f69e0ebdb689bc4516813567f6728f6966700c68a66c42665657ecc5b643589ab634917dd60805e5a5ff763025f8068225c0581cd5ae93ae45aae514f582439a557d54cb356d3635a565a86705601bdda554397535470619353a8910d52b15e9c4fefb5604fb8063b4f96ee5d4e8931f14df0b598
  | 6, 3 => 0xc00b4f31bec440dbbbcdf3e0b9eb386fb9c29e7cb855fa5fb768974bb381d9fab11b5a91b1068606af664f3baf21df34ae4b5bc5addad0dead675019ac2041c3ac054cbfabb25aa3ab8622a0aa7a3043aa771343a9fc634aa934affca91eb107a815ca05a589ca69a4c2fa4ba487ed92a2f61766a1704155a0ad4f9b9f48979b9e0189459c8bb0799b19998897016c8b96610f8096093e849422bb7e9278aeda91cd0be190ebb72c904fc08c8f8672588e89fa008dced4148c8dc84e8c2210848c1199e38bd521648aa3a3718a1fdd4989c8d21889b962cc89451ec287a519878774439086ba020785b73f74851fce87843e7086823124e4821bf4bb81dcde95
  | 6, 4 => 0xfaaf9492f3f81f52ebc30154ea31a50de6995140e5470061e456e83ce43e36b0e25383a1e1362bb9e110f407d98186fad956cdc0d0d89fb3caa5aecfc96eed77c66fa275
  | 7, 0 => 0x794e7baa7750c05c74126c6670aa25dc6eef96c16ccdcd166b2fc32c6975341160d0de43604338f95d0c34a759dec8c055d9e04755659c3d54bf0167532edde451eabfb350ec74e050d3c354502e92734c7768a74b8a6aaa4617139e3fcfbbf33f84ea353eeadb903d6e2c573b388eb53afda520396f66ea380f40673752c90a3321440532acd744321432e130e710b830dc03ee2f60ded22e016b932ca0dbd52ba0e59d212ac2e4207043811ff92f211f7033c91bd883b61bb76bd819fcdcbd18c9ab1714bc681a115886ef0fdb77810f49110e0f0fbf240e0202b80bde243f0bca58cb09dfeacd09bd6021097b2278069c1e6a04b0da3b0352024a02a1645a
  | 7, 1 => 0xff36778bebfaccd8e412e5d9e3be9f8ae1ccd6d3df1b7ab2d9e1654ed9437609d6825908bcb27791b83c4765b7e37ecfb6522288b5317743b4b73b2aaa0e7879a568b28ba522d89fa3ae2370a16a22ab9774e46f958f6af29480ddad8d9cd6c78bf27ac28a37eba7837dbab6819395d97c1933297b86ccb6
  | 8, 0 => 0xec19ac9cd975ad84d0d157b6cb56f5068151f4be7bde9db26f36f0fe14de6d040bf0396e058fe465
  | 9, 0 => 0x3b576e79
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
  | 4, 0 => 0xd3222364b119a314d32221b468c88884d385f1b4d38988d4d38a53148cd188848ad0e084cb91f354
  | 5, 0 => 0xd39559b10ba72b6221562b668c842e5686c8885d396c3646b9a29b10016c5368c48ae5b315b005caf9b0200b7e2b45a0574dcaf14dae9cb91b175c509f3668ba72e2806d74e596d8fad8ab4da295
  | 5, 1 => 0xd5964456cb61a1b220574e89114dae572d88805d2d991110b96336682171557cd802eacb89f1b5cb89b344cb96c406cd174e59720dae2c0f9b345d359b2d22b99b34222162b1362002e9cad888f5
  | 5, 2 => 0xd3962b65eba72be360974e5b088dae9cb6cd915d308d9110b161b6100174e56c5caae9c4f989b5d5a2c1b22a02c34664534e5c529b2b668c488858b09a1b10b7ec34624574e5b118daeab11621b5
  | 5, 3 => 0xd38aabe36b55b34222174e5806c42e5b14da265d3971361abaf2e26c997445362002eacd14d885d99723e6cba72b6324574dcaf15b2e5c4d8b965b108d9100ba6c447c6d74e56c443ae5b13a29b5
  | 5, 4 => 0xc4f9b3402ba62c3362172e47cd802df8af9a315d3a24456cad8888020172d89f15aae9d189f1b5cb6201b00ba72d892d976e5b100dae9bf619915d3462b610b96cb6220172c88ad0dae9acd88885
  | 5, 5 => 0xcb89b1700b962b4542174e5b0d912e9cb6db115d395fbe6cba72d86c5574d888a4dae7b0d0d915d5a2c3622b89f3c6cd16c36664402d868c4d915d9971362ebaac4588d96c5384d14ae5b0d95805
  | 5, 6 => 0xd3965be36b622c4686d749b22200ae56cd15885d396c1b28b9713e686d74c56c4c42e536444005cb7e2be6aba72c56c7974e5b26c8ad8a6d14a75d9971364cba72d86c3974d88af4dae5b115b0a5
  | 5, 7 => 0x8b08d8800ba6c44364572d88cd9a2d836440805caddb2b10ba6c33364572e26c9802eacb6201b5d36229b24b96c406c017458686c8aedcb620365d9627c562b8b03e6c016c4568c842e66c444005
  | 5, 8 => 0xd38b03e36ba731b222172d89cd88ae5c539f365cb622b45cb95f36680974e5b11502e9cb14d855cb61d3422ba72e2365d72d368a442e5b714d805c4f9b3462ba6c5736455b31222002e9cb89b255
  | 5, 9 => 0xcb7e2b43eb96dc56c01713e78d802e9cb14d875c4f9b0100b161b6682174e1b114dae98ad8e085d395b1704ba589b222174e5c4d8aae5c4f9b355d396c3628ba72e24c6d6ab6222002eaca6c8885
  | 5, 10 => 0x197136685d713e6cc402eccaf9b025d389f3c36ba72e2946d74e27c6c0ad88b10d8056cd088802b9713e360174e8364442e9caf9b155d315b2810ba72b64c097665c4f8dad884d0d915
  | 6, 0 => 0xd3971586c5db4e5b090d916d396c453631806ccb89f365d395b111019b2c56cd08886d396c45365db565b9622b66d396c453e6db4e8b96229b6cb15b1b1001b4e5a6f9b086d3962b83621b4e5bf69b116cb7ec4536018065b14da295
  | 6, 1 => 0xd395b111821b4e5b141b266d39713e6c6db2deb1160b66cb622b66841b4e56c5c8886cb629be6c01b2c56cb44006cb7ec366845b2dfb1156806d3962b65621b6658af9b086cb622b436218069cb6259b5d396c1b3445b4e5c515f1b6
  | 6, 2 => 0xd3a2c3636458065c4f9b005cb627457cd9806ad1622b65cb622b668c1b4d88ad99086d3962be70d9b4e5b06c8886cb6ac366845b2e2b0d9a296d3622c46c6db2d88ad149b601a72c88a6d74e58a6c4036d3a2c453645b3588ad9a086
  | 6, 3 => 0xd39714f7cd9b2d88af9b356d3969c55221b4e5c561b266cb626456cd1b4e59b15b086d396c454c6db4e5b0a4d916d39ac362221b2c57cd84006d3962b65821b2d86c446006d39713e6cb5b4e58ad96826d3963c56c19806acb60d915
  | 6, 4 => 0xd396c3e6c61b4e5b76229b6cb626c56c01b4e5a6d94886d396c478a6db4e5c514d886cb7ef457cd9b4e58af9b03601a73d8364572d88b05b346d396c4c8a61b4e576d8888601a72db8ad974e5b0d98116d396c4f6c45b4e5c4f9b306
  | 6, 5 => 0xd396c537c6db5658ad8d886019629b100174e5b115b2e6d39a2b63621b2d8a6d94806d3963b62221b4e5b11520c6cb8ac453601b4e5b13e2a66cb622b66891b2d876d88806cb72c45686db4e7b0d88886d396c3b6c41b4e5b0e9b116
  | 6, 6 => 0xd996c457c6db4e58ae5b116cb8ac366845b2df8af9b346cb6ac456c01b4e5b0d8d116019a2b6100174e58ad96906cb622b60801b4e5b0d92186cb76c456cd1b4e5b0d9211601a72c572d974e58af8d9a6d396e583645b4e8b9622b66
  | 6, 7 => 0xd396ed86c45b4e5b06cc116d3962be36218069b11621b501a72c88ad974e5b06c88c601a72b6562172c56ca4400601a72e27c6d72d86cd0d916d3971365aa5b665c561f366cb622ad360180656cd08885cb622b86c018068b115a1b5
  | 6, 8 => 0xd396fc56c5db4e5bf15b1f6cb628456c01b4e5b13629b6cb8ac3e6c01b2d89914d806cb622b60401b4e5a6d88886cb622be36018069cb623365cb622b60601b4e5b12229b6cb61b342241b2d86cd1691601a7458364574e5c57229b6
  | 6, 9 => 0xd3971365a45b4e5bb15b2d6cb15c366821b565c56229b60196c4e8ad94069caf9b025d396c456c75b2c56cd04046cb6229b3401b4e5a915b086cb15b080c01b4e5c76229b6cb61f366845b2d8a6d88806cb7e2b66821b4e5b12a29b6
  | 6, 10 => 0xd1622b63601b4e5b0d97116cb7ec362201b4d8ad15b116d396fc56c99b2c570ddb086cb6229b1001b2e28af9b346d3962a93621b4e5b961b116cb622b66831b2c56c444006d396c362e19b2d88ad9a176d996c4f8ad9b4e58ad88086
  | 6, 11 => 0xd396c363045b2dab0d88806cb8ac365201b4e56cb48906d396ec57cd9b3588ad84006d396c362e45b4e5b0d8f916d39713e6c5db4e5b101b1b6d39a2b652218065b0d0d915d596c455a6db2d88ad88006d396c538a91b4e5b115b2b6
  | 6, 12 => 0xd396c533645b4e56c444026d596c457c6db4e5b115b2c6cb629c568b5b2d88ad9a266cb61b34524580698b0db085d3963c56c11b4e58b05b086d396c488ad9b4e5c4d96a66d396c508a6db2d88ad98006d396c453609b2d89f15b006
  | 6, 13 => 0xd3a31588a6db2d88ad8d006cb622b64801b665bf15f366d396c364c45b4e5c4f9b266cb623c56cd1b4e576e5b116d396c4a8ad98067b0d9a115d39629b1019b4e5b0edb0c6d396e453621b4e5c515b1f6d596c4c8a6db2d89915b006
  | 6, 14 => 0xd396d583645b4e5c56149b6d396c456c85b565b114d886d3963456c21b2e2b0d8880601a72d96c4572d88ad8b966d39ac453621b4e5b114d906d395b1b2221b4e5b96201b6d396fd83645b2e4b115b006cb7ec4568b5b4e5c4d88886
  | 6, 15 => 0xd395f362221b4e8b115f1b6d396c456c2db4e7bf61b11601a6c36664574e5b13e2ad6d396d586ca58069cb91f365d396c456c35b5e5b115b266019713e6cd174e56cb48886d396c45606db4e8b11569b60195b1110014068b114d805
  | 6, 16 => 0xcb622b64c01b2d88ad9a026cb622be686db4e58ad8488601a72e26c9972d3a515b086d3962bb6c21806ad16229b501a733622217665b115b26601a729b222172d88ad8b806d3962b618218069cb89b175cb8ac45686db665b115b176
  | 6, 17 => 0x34e5b115b256
  | 7, 0 => 0xd396c456ca48b80d3969c56c218069cb61b1b22da72d88ad8888700034e56c444280cb622b668b58000d3a2c4536a034e5c561b11601a72df8af9b300d396ed88ad98069cb6229b30c034e5b114d916d396c457cd93380cb622b6686d8069cb92c456cc000658ad9a085
  | 7, 1 => 0x1a72c56c202300d396c456c19b4e5b14e2be6ce034e5b9622b66d396c478ad843e9cb622b65299c069cb8a2b65ac034e5b0f9b11601a72df8ad84369cb629c56cb5c069cf622b622c032d88af9b3460196c538ad80300d396c3622418069cb61b2d22c00065b0d88805
  | 7, 2 => 0xd396c538ad84380cb629d28ad98069cb622bb6cda72dfb1160b6701a72d86c444300d396c538a6d8000d396c1b22a032d88ad9a08601a72d88ad8c300d3971457cd98069cb622b618c034e5b115b17601a72d88ad8fb000196c45686d74e5bf622b65ae034e58ae1b086
  | 7, 3 => 0x196c456cb40300d996c457cd9b4e5c5622b660fa72d88ad969b70196c456c6c0300d396fd88ab5b4e5c5622b65ae032e2b115b006d3971588ad8db80d396c478ad98000d39ec3622ba72d8a115b2d701a72d88ad93300d396c365245b4e5b115db622e034e5b115b096
  | 7, 4 => 0xd396c456cb54b80cb622b610018069cb622ad36c03565b115b1b600032d88a6c02e9cb622b63621c069cb629b652c034e5c56229b6d396c4f8af9b380d396c4d8ad9b4e5b115f365ae032d88af9b006d396c4c8ad8dbe9cb622be6c6df4e5c5622be6ce00069cb89f365
  | 7, 5 => 0x65c5622b668da72d88af9b17701a72d88ad98300d396c4f8ad98069cb6ac3622da72d88ad969170003565b114da80d3a2c456c6db4e5b115b2948fa72d88af9b08701a72d89914db00d396c456c098069cb622be36c032d8a715b346
  | 8, 0 => 0xd396c457cd98065b115b005d396c456c6db4e5c5622b66d396c538ad98069cb61b1150196c456cd174e5b115b296d396c456c218069cb6229b5
  | 9, 0 => 0x69cb622b65
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2f2f00002f2f2e2e00002e2e2a2a00002a2a2222000022221f1f00001f1f151500003f3f1111000011110f0f00000f0f0d0d00000d0d0c0c00000c0c0b0b00000b0b0a0a00000a0a05050000050503030000030300ff000000ff00000000ffff
  | 1 => 0x5f5f00005f5f5a5a00005a5a57570000575755f5000055f55555000055555050000050504f4f00004f4f4444000044443f3f00003f3f3f3f000000003c3c00003c3c3b3b00003b3b33f3000033f333bb000033bb333300003333303000003030
  | 2 => 0xa3a30000a3a3a2a20000a2a2a0a00000a0a08f8f00008f8f8c8c00008c8c8a8a00008a8a8888000088888808000088088800000088008080000080807f7f00007f7f777700007777747400007474737300007373707000007070666600006666
  | 3 => 0xc3c30000c3c3c0c00000c0c0c0400000c040c0000000c000bbbb0000bbbbbaba0000babab0b00000b0b0afaf0000afafafaf00000000aaaa0000aaaaaaaa00008080aaaa00000000aa220000aa22aa0a0000aa0aaa000000aa00a8a80000a8a8
  | 4 => 0xeaea0000eaeaeaea0000c0c0e0e00000e0e0dddd0000dddddcdc0000dcdcd5d50000d5d5d1d10000d1d1d0d00000d0d0cfcf0000cfcfcece0000cececccc0000cccccc440000cc44cc0c0000cc0ccc000000cc00c8c80000c8c8c4c40000c4c4
  | 5 => 0xfafa0000fafafafa00000000f8f80000f8f8f5f50000f5f5f4f40000f4f4f3f30000f3f3f2f20000f2f2f0f00000f0f0f0500000f050f0300000f030f0000000f000efef0000efefeeee0000eeeeeeee00000000ee0e0000ee0eecec0000ecec
  | 6 => 0xffff0000c4c4ffff0000c0c0ffff00008080ffff00005555ffff00000000ff550000ff55ff330000ff33ff0f0000ff0fff000000ff00fefe0000fefefdfd0000fdfdfcfc0000fcfcfc540000fc54fc000000fc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb36f99285fe74688f4a79eccfe072fa7b36f99285fe74688f4a79eccfe072fa70323182851814688a0878a0cf2010f870323080811814600a0068a0c62010706b47ffd31efe718def5a317ffffb728bfb77ffd39ffe75edef5a79fffffb72fbf04106411a00018560100013301b00018b06f99204fe70088f4a316ccfe0728a7b04c91204e66008854a114c09c0628a1b04c91204e66008854a114c09c0628a10023182041810088a083020cf20108870023182041810088a083020cf2010887b04c81000e660000542014c00c0620200023080001810000a002020c6201000689fd7ac8627979036fbbac34507f32d463f7bc6ad5ad4ecaa6affb5df6934fc7
  | 1 => 0xfcfffdf7efe799fff5fb57ffffb7e8bf4cb37cf7e18199ffa1db433ff3b1c89ffcffedd7afe79977f57a57ff6fb7e03efddce7dfae7ef9775f78fdf30dfef278fcdce5d7ae669977557855f30db6e0384c9064d7a00099770158413301b0c018f8ef99e64fe781a9f4fb56ccfe07e8a7f8cc81c60e668121547854c00c06e020b77ffd39ffe75edef5a79fffffb72fbf940841112a421014510004a209242038b75cf539fe665ede55a59df39db62fb907337c39f1815edea1878b3ff3b10f9f0fb36ed9b1997f57ab1eab3f63f9175e07337e19f1997e56ab87ab3f73f917de07336c19b1815e56a1068b3f63b1071e07106419b0005e560104893301b00718
  | 2 => 0x3230a0811996600aa06aa0c6249174603230a0811996600aa06aa0c6249174603000208101866000a04a80000481740b06f9b204fff2088fea336ccfe4f38e7b04c93204e7e20885ea134c09c4e38e100231a2041992088aa83220cf24918c700001220401820880a812000904818c1000010204000008800810000900008810000002000000088000000008000080100000200001820000a00200000481040fffffdffffe7dffff5ffdfffffb7efbfffffeddfbfe7df77f57edfff6fb7e73effdce5dfbe66df77557cddf30db6e7384fb36cdfb181df77a15ecb3f63b1c71e4f9064dfb000df77015cc93301b0c718fbef89ce1fe7c721f47edecc6e07e726
  | 3 => 0x48a30ac60199a121aa5a620c6249d046488002c60018a1210a5860000048d040488000c600008121005840000000c0004000000600008020004040000000c00007337e39f1997edeab87ab3ff3f91fdf07337e39f1997edeab87ab3ff3f91fdf07106619b0187e560b04a93301f81758b36f9b285fff6688fea7beccfe4f3fe7900803000a52200058000480084c302003231a2851996688aa87aa0cf2491fc700000200001820000a00200000481040000002000010200008000000004810000323082811814688a0068a0ce2010f070223182051810688a087020cf2010d87020200201180068880040208a2000d0303001228501866880a85a80090481fc1
  | 4 => 0x4ba31aee5199e7a9aadfea0cf249dfc7488002c60018a1210a5860000048d0404b8002ce1018e7210a5ce8000048d740fcdcf7f7ee7eb9ff5ff975f39dfef8f9fcdcf7f7ee7eb9ff5ff975f39dfef8f9fcdce7d7ae7eb9775f7875f30dfef0784c9066d7a018b9770b58613301f8d0584c9066d7a018b9770b58613301f8d058f8ef9be64fffa1a9fefb76ccfe4ff8e7f8ef9be64fffa1a9fefb76ccfe4ff8e7f8cc93e64e7ea1a95ef974c09c4ef8e1f8cc81e60e6681a9547854c08c06e821f04c91264e6680a854e154c09c06e8a1700081260c0680a8104050c08c00c821488012e64018a1a90ad960009048d8c1f8cc83c60e7ea1215e7874c00c4ef060
  | 5 => 0x4fb37efff199ffffabdfeb3ff3f9dfdf0c0042952010b13509500022016890184f9076fff018ffff0bdde93391f8dfd9ffdce7dfbe7eff775f7cfdf30dfef778ffdce7dfbe7eff775f7cfdf30dfef7784fb36edfb199ff77ab5eeb3f63f9d75e4fb36edfb199ff77ab5eeb3f63f9d75e4f9066dfb018ff770b5ce93301f8d7584e9064d7b0009f77015c413301b0c5184710641fb000de760144c93301b0c7184600041790008674004441030180c508fbef9bee5fffe7a9fefffeccfe4fffe7fbef9bee5fffe7a9fefffeccfe4fffe7980803840a52a12158500480084cb020f26f99265fe786a8f4e756ccfe07eda7fbcc93ee5e7ee7a95efdfcc09c4effe1
  | 6 => 0xfcccc3d72e7eb1355f7874e20d6ef078dc8843d72a5ab1355b5864a2096cf0789c0843952a5ab1355b5024a2096cb078fcdce7d7ae76b9775d7855f30dfef0389c0843952a52b135595004a2096cb038fedee5f7bfe69fffd57c57fbafb6ed3b7733ed3fbd87defeb146dbffefb1cf3ff66f9d37dfe786fcf4e757cfff87edaf760285379d8686fc904453cbaf80cd2bffffffffffffffffffffffffffffffffffdcf7fffe7effff5ffdfdf39dfefff9ffdcf7fffe7effff5ffdfdf39dfefff9fedce5f7be669fff557c55f38db6ed39760085379c0686fc104451c38d80cd29
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfa700bffffef7fffffe31f346fff2bbefa700a00000a67bddbe31f3460482bbefa700a00000a67bddbe31f3460482bbeb0100a000008673cd18009346040031e6a6003ffffe75cdbffe316040fbf28a6000001ffffe51842240000000fb70000000001ffffe51842240000000fb700006a6003ffffe75cdbffe316040fbf28a64a6001ffffe718c32e6316000fbf28a04a600000000200810a631600000828a06a6003ffffe75cdbffe316040fbf28a66a60020000024499dbe31604000828a6000001ffffe51842240000000fb70000200003ffffe55c5af58000040fb70006800002c9ef0a4387e7a20010407f22940405217af73188000008804916934441
  | 1 => 0x6a6003ffffe75cdbffe316040fbf28a66a60020000024499dbe31604000828a6200003ffffe55c5af58000040fb70006800001ffffed1b46240000104ff70210000001ffffe51842240000000fb70000000000000000000000000000000000006a6003ffffe75cdbffe316040fbf28a600000000000000000000000000000000fa700bffffef7fffffe31f346fff2bbefa700a8508ce77ffffe31f34696c2bbeda700800000a23a50a631f3060482bb8fa700bffffef7fffffe31f346fff2bbeb0100bffffed7f7ef58009346ff7031eb0100bffffef7ffff7a209346fff239eb0100bffffed7f7ef58009346ff7031e90100800000823240000093060400318
  | 2 => 0xb59ffffffffdff7ef59ce9fffff7d75fb59ffe000018e73cd19ce9fff040d75f959ffc000018a324001ce9fbf040d7596feff7fffff7dcdbfffff6cf9fbffce74feff400001280810a7ff6cb9008fce16feff6000012c499dbfff6cf9008fce74feff400001280810a7ff6cb9008fce14feff400001280810a7ff6cb9008fce14feff40000108000085df6cb9000dc61058ff40000108000001ce0cb9000d441fa700bffffef7fffffe31f346fff2bbeb0100bffffed7f7ef58009346ff7031e90100800000823240000093060400318b0100bffffed7f7ef58009346ff7031e90100800000823240000093060400318b0100a000008673cd18009346040031e
  | 3 => 0x258ff7fffff5dc5af59ce0cf9fb7d447058ff40000108000001ce0cb9000d441058ff40000108000001ce0cb9000d441058ff40000108000001ce0cb9000d441fffffffffffffffffffffffffffffffffffffe00001ae7bddbfffffff048ffff959ffc000018a324001ce9fbf040d759fffffffffffffffffffffffffffffffffbfade8508ce77fffff77fb6e96cbbbefffffe00001ae7bddbfffffff048fffffffffe00001ae7bddbfffffff048fffffbfade00000a67bddbf77fb6e048bbbefffffe000018e73cd9ddfffff040df7f7ffffe000012e4b9dbffffefb008fdef7ffffc000010a438185dffefb000dd6bdffffc00001aa3a50a7ffffbf048fff9
  | 4 => 0xfffffe00001ae7bddbfffffff048fffffffffe00001ae7bddbfffffff048ffff959ffc000018a324001ce9fbf040d7594feff5fffff798c32e7ff6cb9fbffce14feff400001280810a7ff6cb9008fce1058ff5fffff59842241ce0cb9fb7d441058ff5fffff59842241ce0cb9fb7d441058ff40000108000001ce0cb9000d4416feff7fffff7dcdbfffff6cf9fbffce76feff6000012c499dbfff6cf9008fce74feff400001280810a7ff6cb9008fce14feff40000108000085df6cb9000dc614feff400001280810a7ff6cb9008fce14feff40000108000085df6cb9000dc614feff400001280810a7ff6cb9008fce1058ff40000108000001ce0cb9000d441
  | 5 => 0xfffffe00001ae7bddbfffffff048fffffbfade00000a67bddbf77fb6e048bbbedffffc00001aa3a50a7ffffbf048fff9959ffdfffffdbb66241ce9fbfff7d759959ffc000018a324001ce9fbf040d759b59ffffffffdff7ef59ce9fffff7d75fb59ffe000018e73cd19ce9fff040d75f959ffc000018a324001ce9fbf040d759159ffc000010a020001ce9ebb000d549959ffc000018a324001ce9fbf040d759159ffc000010a020001ce9ebb000d549fffffffffffffffffffffffffffffffffffffe00001ae7bddbfffffff048fffffbfade00000a67bddbf77fb6e048bbbe7ffffe000012e4b9dbffffefb008fdefdffffc00001aa3a50a7ffffbf048fff9
  | 6 => 0xfffffe8508def7fffffffffff96cfffffffffe8508def7fffffffffff96cfffffffffe8508def7fffffffffff96cfffffbfadfffffef7ffffff77fb6efffbbbefbfade8508ce77fffff77fb6e96cbbbe7ffffdfffff5bc7a3c5dffefbfb7dd6bfffffffffffdff7efdddfffffff7df7f7ffffffffff7fcfbffffffefbfbffdef7ffffd3610f5bc78185dffefbf80dd6bfffffe00001ae7bddbfffffff048ffffdffffdffffffbbe72e7ffffbfffffff9dffffc00001aa3a50a7ffffbf048fff95ffffc000010a020085dffebb000dd695ffffc000010a020085dffebb000dd69
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2080000000084240000004210000000210700000010830000000841400000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x408280000018424000000c2100000006107000000308300000018414000000a2120000005108000000288380000014418000000a20a000000410900000020840000001041c000000820c0000004105
  | 2 => 0x808380000038418000001c20a000000c1060000006082800000284240000014210000000a1070000005083000000284140000012212000000910800000048828000002042400000102100000008106
  | 3 => 0x4031040000201881c000100c40a00008052050000402102800001244240000092210000004910700000248830000012441400000902120000048108000002408380000120418000009020a0000012107
  | 4 => 0xc0110480006008818000289040a000140c205000080610280004014814000109240a000084820500004091038000204081c000101c40a000080c207000040610280002024814000101040e0000808205
  | 5 => 0x122410380009120814000481041000024082050000c2610380006124814000309040e00018482050000c0910380006038814000301840a00018092050000c0410280006014814000300840e0001804205
  | 6 => 0x14081038000a038814000501840a000280920500014041028000a018824000500c410000280620700014031030000a018814000500a40a000280420500014011048000a008820000500440c0002802205
  | 7 => 0x1c049028000e020814000700c40c00038052050001c021028000e008818000609040a000300a20600018049028000c020814000600c40c000300220600014461038000a124814000509040a0002812207
  | 8 => 0x240610300012024814000901040a0004805205000240210280011120814000881440a0004406205000202490480010124814000801c40c000400a20500020031028001001481c000709040a000380a206
  | 9 => 0x920410380049020814002480840a00058492070002c241038001604081c000b01040e00058052070002a241038001502881c000a80c40e000504920700028051038001401881c000909240a0004848205
  | 10 => 0xa80110380051028814002881240a0014408205000a20110280050028814002801240a0014008205000a0011028004912082400248904100012448207000922410300049120814002481c40a001240c205
  | 11 => 0x12a031038009501081c004a80440e0025006207001280290380091018814004880840a0024402205001200310280090014814004800440a001540a207000aa011038005404081c002a01440e0015008207
  | 12 => 0x22a01103800d502881c006a80c40e0035402207001a224103000d11208140068814412003440a208001a203104800d101882000688044120034402208001a201103000d1008814006801240a0034005205
  | 13 => 0xd2280498386849120c1c342409260e1a040063070c22a24183860d5028c1c2c2489060a16120493050a8902498285448038c142a2400c60a14344483050a1a20318405012120c14280501860a140180c305
  | 14 => 0x4a80a24182a5051008c15280880c60a94010493052c9280118396414028c1cb06a80460e580540a3072a9200118295410028c14aa0101860a543440a3082a1a20118415091008c14a80881460a1a45448307
  | 15 => 0x6a89005182b5448008c15aa0101460ad5008063056a0902498435011018c15a80480c60a99150023074c82803183a6405120c1d306a80c60e98154023074c02a03183a6004124c1d2a2800460a9504006305
  | 16 => 0x8c02c24183c540c120c162a0109060ad9028123076c81408183b640a018c1db20500460ed9008123076c80408183b6402018c1db02400c60ed80200a3076c00801183b5450020c15aa2409260cd512049305
  | 17 => 0xac82024183d640a130c1eb20501860f590188c307ac80c06183d6402230c1e320101860f1900806307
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 110 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 14 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 110 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 110 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 110 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 110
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
  | 4 => 12
  | 5 => 431
  | 6 => 997
  | 7 => 254
  | 8 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf93cda2fefe7fc16d475507cd34aedcdafaa5b1385e01cd982271e087293dd5867c4a88d25af862a0ae831f001e90f71
  | 5, 0 => 0x15245f8e1509d3da14bf28ca14a9dc0913bcc19e12c15dc7121af56911a5a51911a2662e111d3747101c37240ff1cd100fc5d3b00fb8feca0fa8f7960f6ba50b0f5a1be60f49110e0f4721f00e0202b80d6bcd320d6275340cd556730c9e9cd50c8971860c379ee90b97de460b80e0880b5c81950b5375290b41b8b70b3698520b1382ad0ab94ae50a893b390a892bec0a7ef56709a03597093047db092ff1fd0908f5ef08d6b981083ba51a072dce3206d921df06ada0b2068310c705a1293904a65037049356410470819603fd8006039748ab0374c1c70302d65d02a1645a0269776f0230b04c01d9b72101d5a5d701a99541016adb680112ccae00c4481b
  | 5, 1 => 0x2cde7efc2c0b38ef2bb017d32aca59fb2aa4fb9f29ee879429bdb21d26dfff9a26b5477a267bc60726439fef261c234825a5d8dc24e87e7a24bcc6202497e50f24316b8123a7de66234f2b3e2334049f22fb675f229a77f422929657226efb1021a0db1f217e4cf520907bd6204eac4620168e4c1fa24e651f94e8101eed853b1ec50cd41e2478a41de6f9fb1da2c1bb1d7a75521d5eed8f1d420da51d183ee41ba745ff1b70f89a1b4f75031ad882431aa306b41a68948719fcdcbd19921bc719680eb918f412b718658b3d181b0db518042e4917bb2f61173cb9b516eb6a9816993800163d7c6d162dae6615ea01a815d79eb115b193c015939ace1561a4d6
  | 5, 2 => 0x4888e7db47eae1ca477e26cb477af40e470c4bdf4617139e45e3c13845b8b552458d5dc445879bdf45304780430059f842fceb544250fb9a420438894176413f41240ba9411e704340bc7d174000e3303ff8e5043fe53bb33f67bfab3dad69513cf89d823cc788333ca804273c752ac63b748cc33b6158d13b576e793adfb5d13a9ea6ea3a2313c83a12f3b439d0d8ed3985947e396f66ea396be80e39565ecd37b99076379d2feb377cf8cb3732657c36214c7335f2c8eb35c97b773551a9ae350d207934dff6af34ce948b345675b233bed1ae32f358c031bb601a3180c698315db59030cc5e3d30c5820e2feadb3b2f2604472e6d7b3e2dc3cc222d466206
  | 5, 3 => 0x6bff72946bbfcdea6b5189346aa780c369b4d84d690bb20d68f6d5df689bc4516813567f66b8ddcb66572a866533eddc627e1a6361d2c303617ce83a617af2076111e35560bc8a245f1821365e90d6ed5e4e06485d2d4b1a5d0c34a75cfd1d7d5c8bbac25c6481a95c1bb7c55ba2d7f05a679dce58f69a9b58c800ff589c48a55884478957b80f7857743ea956ba420756b67518565805ea5627ce6055c261d1555d62cd550591d154187ec953a8910d51b937c1519e3fb950301e9b4fd84d9f4fc215474e0db7d54dcbb85d4dbb12004d59560e4d1eac764cb804384c294b514c22182a4bdaa4624acc91f54ab4aedf4a7049ab4a68c9ab48b5b61948a5cc29
  | 5, 4 => 0x8ee7badb8ebe24af8e8a52f48e50e1298d3a23e58c2625c68c153c548bba73618a6246f189ab323987ecf4c78765c9cd869995218651a0fd8450bc0583f8eb0983d2465983292c8c831c5a1c82eb4616828658368213012f81ab3ae280e3c64e80d7f48680cb14717fdba5527f38bb207e8297447e333d847dba4fe67d6c47bb7d2f33607b86ccb679f69623793e55d178dc443a78cd2b8d782a48c377a90f51762428d775b89f3d759bf4d4759b3e1b75944fb27521af9673b44df673af8f97737606b772c02796729a31b7726717d271bfe1597054ad4b70497ca26fd4d6e46f7d05e86f53d54c6e2d9fc16d98f83f6d4ba3356ced660b6cdb249c6c6f6cd2
  | 5, 5 => 0xc31177c5c2f6d841c263f162c20061f3c1d7ee9ac1919281bc611f35bbb5fd8db852f1d6b50b4e7bb5004534b47e267eb381d9fab2f4729fb13338d5afc7c13eaf292c27af0e1a10acf22b67acacae12abce7ff9ab62c82faadea3eea97bd80aa963d4dca93d90cba934affca80a1967a7c29fd0a7b2486ba5d67dafa451b03aa3ae2370a3a88991a3951b53a34d7977a23e114ea2147a4aa0f3b4eca04a7eb3a033f059a02aa1849f0d51119db97ee49cbac1039b626cb39afb77f09a8024ce9939167898e14fa49889a3b3976bc015976ad8bb968b833396858b959642b7049557d53293e1668993b85c4592154d06919b3072911ebc20909ecafb90473e3c
  | 5, 6 => 0xff8a1f9af9861d97f8d901d9f6d12a84f53d365ff3f62809f3b776fcf2b9fdeeeec413deed22f371ecc5e063e96cef08e78c4fcfe7615c7fe5470061e3dad177e39a91f7e32c88a3e27947b2e25383a1e1e7cbd7df0ea980de14cfc6dd438ad6dbe14278d9e1654ed7dc045ed77cff10d6b37275d5690c80d3bb295cd38108f8d2741b06d05fea64cedec623cd4f303ccd3c6ef5cd0a7622cb2787f2caa5aecfc9a7585cc956ddbcc82356cec762ba86c59b4053c37650cdc346bcf5
  | 6, 0 => 0xa325a5e0a2d4ddd0a11b0e40a09a40a09eb103409dfeacd09bdccd609bd6021097b22780965a3930941a120093fe3b508c4b29d08bdd69e088e27220880b36107b89eda07a407580715b1720710091b0705afa606e1bf7806df8fc106b5c6180692cc3b066da5f00633712f05c2e5b805ab9345058fe465057e6b8d0576dc48056f3c24056137be05353e5e0520c7f70514dc93050e5eb004e60a0004b0da3b0499f1ef0462d4780411360503dc8df203c1f00603b4c4da03a0403d0352c60402e92d5f02d4c720028db10b028140a0025be0c90230b04c0215b14e020f77d0020dd4e40180eee401675cc800ef1206007e1eec0076f32d005880d600384072
  | 6, 1 => 0x130e81c812e1a01512a2c9fe1239cace122f7e741210df1811e61ef211e5f15511c874ab11958b27115886ef1156186d1140a461112fc737110a812c1060ddc2105f43381047ecf1103e3506102112421015036d0ffa72b80fc9c8450fb8feca0fa8ef620fa4accf0f8615460f7face00f7c6e260f777f4c0f73c17c0f5851a40f1834e20ed7d2390e9f36a90e0401b90de2e4dc0dce72ca0d4da0e90d4489240d22f88e0cd226d50c89087e0c60272a0c4e11fb0c3a46870c1b28770c1405810bf113410bf0396e0bde11390bca58cb0bc014940ba270d40b73b9690b504e090b27b4640b1e5c940ae4f7400abf0dfd0ab22b970aaed77a0a560ee40a4fd889
  | 6, 2 => 0x1c2759941c2500341c1f2c001c1765711c0fb4e41c07cc911bf470101bf181331beb6c4a1bd883b61b8627881b7183d41b24eacc1b0c39401aee171a1ad032d31aae3e671a8b1d581a6cca791a4d739c1a3ee06a1a2ad37719f6b4c219ed20b91974f1fb196b3a7519530258192fbe8e18915f761889dab5186912ff18557fb6184a1d88184528511840d1c6181a962117ba04cf179e220f178ca3f41747ef93173d961e1735155d170c9fe716ed0f7016c52f6016a80104168c57eb1673e043165fe773163312ce161164ae15c8237715810085152c55d6151a1dca14de6d0414d63394146fba0b146257c113d66b1e13bdfd7813aa43b213942d751371a24d
  | 6, 3 => 0x27db42b227c7f5ed279f064627175e8c2716334b2639f33725dae08a25a959a125626d812536d1dd251faffd251e7d0d25013f4b24e87e7a2490ad7e2466582723e83fdb23e4002023625ab623531fc92334049f22d7a0e922c95e0622c34ba82264a94e222a145e221b0c0221f6eb2a21df7836214b93ca210d230520aee545209b4ff62073daab2070438120691cdd2060a37a205aa1242034cc34200b068d1fe04fd21fe021851fdbeb931fb93f411fb9090f1f903c181f612e861f2a5c971ee177821ed4e0061e9bc34c1e8884db1e2cc11c1e1a2fba1e09a7b41df8b11d1d6753d01d508b571d43eef41cecacf41ca1db361ca167e71c8a91ee1c3a42fc
  | 6, 4 => 0x3341cc6f3321440532f6d14832acd74432828d3e327bce6b32596b61325198d432510655324cf3f3323053a43205e4bd32015a4931897305318135703156fe74314573c93143d5c5312e85643127d9fd311dcebd30e710b830ae830d304bcee53042cb2d2ffc32442ff352832fd37bac2f64f1df2f4da7ab2ecd3e5b2ec06b532e8b00b22e71594f2e6b92512e1ffddf2e0965e12e016b932df0b4552dc3e4922dbd3bfb2d555e912d4c41cd2d10c9912cdeb0ac2cdde00d2cced7b12ca0dbd52c66f4a72c53f5632c304d382b7c8cba2b7765592b6c4aae2b389eb12a5bd5862a1704bd29e43aaa299459a82976bc8a294187fd28bd821a288e00c028003603
  | 6, 5 => 0x3fbbd1853f84ea353ef24c833ec9b5d93e943c2e3e74c32f3e084d953dde1a133d9ce2a63d6e2c573d6029fa3d06448d3c88efb73c7490ce3c46bd563bfd31913bde59633ba87c713ba04c273b74eea63b7452c73b6d92dc3b576e793b388eb53b133f053afda5203afcc8723ad429363a20c8943a1ad8d539df54a639cf7df3396f66ea39594e983902916d38d2737c3848cab438355f58382c1e1237c2b6c637ac6f7f3752c90a373184cf36c49f0836ae604a369333323689a143368575ee365ce25e36312f9f36305869362be7c53623a79035f894c0359cf99e3585e625358321713517535a34f9426a34b01af634a85e03349e05c7343f66e83400e6f3
  | 6, 6 => 0x4aedfda24a8c00084a007e6e49fd11e149eabe174970cc8e494432ff492ddd4548d60bdc48b4218248a92a29489758be4854fc80480ea6f14807ec6247fd92ed47c8cd054746525b472d45c846ea479546b0fd4046922512468e4a144687015a465417d64648454b4634c66d46203c6a45e3c13845d2da7a45c9a95745c70ab445c40d0c45c21ec045b7a609459c1d884590cb5a456d393944e5385d446ab863441626ba440e9ede43d9318343c98ccc438160874314e044428e17244277320a425cc50f424539e5423deff4420b546841ff28fd41c0e2ac418cae344169fae84158bc1341240ba94050c54d4050b600403fa9af3ff4d7f13fd834593fcfbbf3
  | 6, 7 => 0x568e08c6566b6cab5649ce03562f311655d9e04755d589f955a7d9e655659c3d5528f8595513f46f54b72bdf54788811546db15d53fc88fd53f57993533f0f69532edde45329f93752f4c46552acb12a5264149d525d8373523f566b522a80b35202ca4351f9b23f51e2eae151e2937551a907a05143b11051356abd5113558c50fc70ea50d3c3545097bce750301e9b4f4a8af24f4222d84f0039e94e6d83c74e25db444e11a79c4dcbb85d4d9216b94d5378e34d4387ab4d0443c94cef03354cb46cdf4cb2f4ac4c78427a4c7768a74c4f03154c4079e34c1f97ab4c0c87c24bfa58664bcd15084bb3b7914b791dd44b7266994b71628d4b4df22b4aeed4c6
  | 6, 8 => 0x653994e1652c7bf364c87b3564b12108647f185d63edc54f63d3333063cb1704638b5636631274f7630dec1a62fe4fc862ded5e962a60910624a8f4a61d2c30361d226a761bf051761ad5a5b6174691e60b326b5606c85b3604338f960104b9f5f5c03505f56f3c45f3bcd5b5f32001a5ecbf8cd5e4b18c85e3ce8e05e2266d15cdee8a05cb8126d5cae4a125cabef005c527ae25c2ff0365c086b765bedb28d5be893575bb444cb5ba9b3515b5b18b55b3481295b131cb55ae23bcb5ac11e7e5aaca2c35a8973355a3a34c05a2de23b59ffceee58f816ee58e90e9258c5430658a3bdb7581f2fb557d76ba9578813f157436d6c5741dd3b573913f7569bfccf
  | 6, 9 => 0x7634a67375e6061675e12d5a75dcd57775b1eb327553144e7523b3c67491d5707460d5ce73921ccd7342935e733a260d732e8fd472b93c0872ac5bf371f00e4971e1419571ccea36713bdcdb7128e2e57038a1a56f9863016f5f847d6f36f0fe6f0a9db76f0270236eef96c16e8d16996e6b327b6e29fbed6df3a8266ddefcc36dda5ec46db7224b6d91828a6d828dc86d3dbad26c84a0df6c6f6cd26c6afc2e6b87e83f6b4bdbc06adfd5d36ac43ea16ab9c7c869e521cd698cf9bf695725a068bd3f0668bae2d46782ea2e67640a6a6754dca867461a0f67341cf7672ef82f66ac32736667505f664ca8b266415376663088da66118f5465c3bc586585101c
  | 6, 10 => 0x8663bcba86319e87859cb3c085899f5b857e06388565d161852fd602851f675984b477f384b345d98472cb398450bc05843a1d6784319e29841fd91d83f4803583b83fac838747d7835abc048359a0cd833d8da8831218d182ed4aff82cc691e8285a38c827f8e4c823fc9a08154b56e8151f4be8107320080cb147180bf41e68073fba87f69ed2f7f2d80967f136bea7e65494c7e1375b27dfead187df748e37d41a6ae7ce43f1e7c8759b47c7887547c382e607bf6ba727bde9db27baff10b7b6395e07b506fd77aed0da57a9d1ebb7a32427779db387e7967b37978cea3c078cd2b8d785ab0c477c0ae1877a90f51773930c176e5e8d476ccd8397689d415
  | 6, 11 => 0x9889a3b39845a4779804654b9799b0bb97274d2e9722eb9b96f435c09684143896684cbb961f2c4895ff58ae95887804955938669543700495006fd0948a2d3193989ec4938d6135936f1389924e684491f77a4a91be6c4891b409b1915d6ba590eb91b890cde08a90c6f82590a9c5df900b01e590076db48fe0bc6c8fc90d548fc817318f6c6a408f2822fb8ea3d6e38e60d0368e2041d98d9cd6c78d7ef51e8d7035358d09674f8cdb11388cc880528cbd35948c05080f8bead2528be254e98ad2158a8aa7d9638a09c7898a0649c289f7fbc789c5591f8926020a89139c8c889245b988162cbf88036d4d872b697a870e606986cfcaf886b8da3f866493f0
  | 6, 12 => 0xab62c82fab1cdda1aaf71750aa0e7879a93d90cba908725fa8549e0aa7fccd0ea756cea1a750faada6f535a7a6670bf8a65c5b5da63606d4a62579b4a5f7f6b0a5d646e7a5bf7563a5a16df9a592c65ba568b28ba522d89fa4e1025da4d5ba21a44d6ddca41e112ca4123ea1a3a417dea35f04f5a3465369a3343ba1a306baeca2be7261a2286fcba2261213a1dc6bf1a1c6fca8a1c4a38da1b59556a16c3686a13deaa7a11365d4a0ff66baa0ed1cd0a0c7e02ca01dd2159fd2f45e9fae21f39fa875ef9fa254ed9fa14ee39f1eafb49ee9f8bc9d4a5e299cf768439c8067df9b058c7b9a8bb4f89a52c89f99abb96b999ddcd2992db4d99910a1f198aced7a
  | 6, 13 => 0xc2901b2bc245eb66c216282fc1b25c66c18152fbc12fd6dac12461f0c0f653c9c0db908bc0881400c06b2d85bfeb065ebf67b4dfbf677cd8bf5b08d1bee9c7d4be65d010be06c747bdddb6d3bd91aaf4bd3900e2bc5dd394bbf5bbecbba30b7bb985009db83c4765b7e37ecfb7b061ddb744daa7b71c3f82b6fe564fb6c57d07b626eda6b5f60faeb5da927bb5317743b4fa1a36b4dfdf50b38390f1b36c99cbb345a05bb2abc932b1ef0574b1b5b38ab1b15029b15f024bb14b1a57b08bc4eaaf81bd88af7a2840ae99c52dadf71576adee48b7ad9546d3ad94f6f2ad1d574aacd85a90ac808994ac7aa112ac3523bdac22d016ac146f38abf98d2daba8b76e
  | 6, 14 => 0xe1cdcb3ce1ccd6d3e0cc0659e06ef34be04d4382e020d30ae017668ce00fe5cee00f66dcdf86d0acde971f2bde5a7b44ddde831bddd0d953dc7240badc53688cdc155b50dbb410f6db2016c6da4f77a6d9e1654ed975ad84d9437609d8cbd31fd77cff10d61208c7d586210ed522a940d4da759dd42978ffd3cbb645d3c91359d20dd1edd0d157b6d0a61bdcd0504bdacf785167ce512dc7ce3e9c92cdc2df21cd8a7836cd334a29cc464ad0cc261967cbf19be3cbd69ce5cb56f506cb36eb97cab2ec54caaffd9dca01fcb3c917276fc9030fe9c8bc95dac8a2e365c8303d1ac70cf4f3c53bb67fc5263559c4856fe9c38d12cec31f4212c2fa6dc8c29f2387
  | 6, 15 => 0xffe5ed26fee3c10ffd6ba89bfd162022fc6a82bbf8cf2f94f87fd4adf812dd0cf7cee0c7f78ba577f67a1202f59a1d3af48bcaeff461457cf0fb1453effac9d4ee519915ec66020fec19ac9cebfbfaf7eb8409b6e9e77484e94b1b05e8eb3cb1e7edacb3e7a42e5be478ed26e4426f7de412e5d9e3be9f8ae30a93e1e2acd566e2743826e261e47fe201bd5de1e7cbd7e1dbf94c
  | 7, 0 => 0x2be83d992ac37c4c2a888a8429ce8d8629af788e282fd15626cd203e23f7e9242343e7cb22bc7a4a21c36011214b93ca213471ea208b28801f1124c81e8492181dc9851b1d13697a1c8c6d131c5f9d8d1c13079919898e1c19756bba18e4d82f17e3da9316cbddfb167dd8381614cd9615f49f2e158fceae154e5ac014b23fdf140214ae12a2c9fe1255020711dce564117b9b0a1172235911517b4b0fa8ef620f37dd2f0d8a78630d4489240ca19b180c60272a0bf0396e0ba2fd160af1ee9b0aea3354097385df094cab30084d284806fa6a9606a6168f0641460f05ffd22105eddccc05427a1e053fdb7b0514ee4f049d523e0345a23902a510990144182d
  | 7, 1 => 0x5b7628385af420615ac8c95f5a6022245929e4ca58fb8eb358808c995580c955539d73c752521c02522473915014fdb04ff25d8b4fd121974caa10e14c53e1ff4b82ce114b5bf3624ae581bd4970cc8e494c888f47e3055c47971c9c460f770545e89c5645dc8d8143c98ccc43aa6ef042b403ca41596a6a4058deb63ff40e363fb29a483e8c3cb13d3837b33cb8f94d3c62f9e53b576e793b28c1d23aad9414399bc3833967ca5138551ee137bdd50337ba6765374878f83645a9003602a4dc35ad773a33ec86d532dabc3132d8cb4c32320ccf315a125c3111e8b03059e93d30521c542ffa94c52fda8cfa2f41e4922eaeba5f2d532f8b2d1da0a42c267a9e
  | 7, 2 => 0x9b0231099b011ef59adb565a9a099c7098a65ffd9812195e96ac9161963188df9587ce599560f3aa95238d6493e75aab935188d792f789349001bed48ebfa1028eb098a68d09674f8bf6bb2a89bd03a789202c73843d239882a57ae682168d29820e193781c1e27a80538a1c7fa40e6c7f3856a27ec1478a7e7bab967dd631057cf4cfdc7c1ba1ea7b34c34d7946e4da7857196b7855a13877af344e73d4318673774c1c737400997234d19e71f6c4626fe852a86fa6deba6dfce96c6d6cc8776d13ab906c512b576bf371d96b4aab8568f4ceb268cf3d3667cd6ed16750fd1966e558d1637a6c02631ce8a562674b94624070e560e5074d5ee478fb5e6ee5bf
  | 7, 3 => 0xffc986c7fc9b85adfbf2f866fbc9b57dfaedbf6df7ccf55ef72122fde8d5bbe9e4614f41e2acd566df321008df0f4657de5a4849de30f886dc466ec9db9dd0fbd7c2ee4fd7662388d70574bbd4ab1eebd0d157b6cf73437fcef53eedce512dc7c9369d9dc68e8239c5bbd83fc5acfdc7c532dce7c4efad0fbdcaf761bd52b618b9e02942b84d2da0b6929e85b623ab40b56b9880b4d26842b37fd439b2ce1606b1c4b535b0b497b9ae962dd4ae94b5a1ae223ad8adee48b7ad1c22b5ad01e400ac6dc0fdac515e29aa738359a892be35a873e607a835d8cba7a8cba9a79e3fb0a4f920a9a3a686d7a30461a0a23286429db35b619befbffb
  | 8, 0 => 0xe9475e4de2354b11ddfd62dfa7be4e76a2db35a47f3856a26bca2ef067219c703c08d0233bc75c353b576e792c66de4118745f7a14f99a1c058847cc05616d1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x783da60f6883e02d37d83da60f
  | 5, 0 => 0x1294c66d2b3d0090e00364c0fd61199e20f169a0accc530b09ced3d1800a1a3a3c21c4e3c3648a4f0539dd62c330090b0040001c22e131981e0104079fe6f13155e26117388aa2d
  | 5, 1 => 0x50fcd22d070a91e5500b10146677415f0e1318b8c03d2abe4c07d1731cc606133b5ce29640754a0171be81ed80d35144fc01440aeed0189e2ac22719cc0452a8acea6e0d8fcba1d
  | 5, 2 => 0x7a38436e86d0fa090e61099b2c6028b8c01a85a898460530b9ce050680052f3338f40e0016874aafe731184c557609ccee26a899aec20283c562c7298416d863809cc266fb981645
  | 5, 3 => 0x58f4ac0f07c3857176f02994ee1fb7010a526038863f709319a2a77b9204e78b448aa00760b4ce1e708a9de030d289ccea0038a20a605a02140b34b088a02763c0f04527bf456ee
  | 5, 4 => 0x76c49deec2b329c48a01001d8e2053c20ca3053401ec233000ea6d2b11400e2748181eed34a907e2d68c0c09073319d807a0d024c2d806821eadb89801901d5290c0d006c09df856
  | 5, 5 => 0x7b49d809730000ae133201c42d7b0b413000300c7a4361c31d8278043dee1b6c28c105623c34ac1e050383c431703c5a0e800b1dc6a629987a3d16068563f0789dac1a78959de02
  | 5, 6 => 0x3081a0f009a588c265a890f1152c001ef2801a8c24361420148a438059e0984a98026a04b1456603ab821c0a6ec508ad3788180200
  | 6, 0 => 0x4529c5a021eaf8b0af1f020ba03241b0dc34021303cc147180000a002e0341d61030081a3d980144321010144602130041d56878866d571280400011540c0b00038e40530018d204
  | 6, 1 => 0x31800e02b00000da001e9147c4d3586ca40f350f5084f22999546667898dc762b12cb8236287cccb80680594ce000a432732d1794202630a0125f1310c460951278da83252ad22b9
  | 6, 2 => 0x29954a01a14a88fc2602af0c8a80000016002b20cac6000039940000008ac4a0daa800901e8c8568d26800cc00002d80427130a8862d028240c55389958e1202a244e00372943c7f
  | 6, 3 => 0x3fb08080e639ec960810074ccae22869440d559a81a271e8980026511c44c0d64a68945d418a59a7936b290204001f0003f0028852080d1b40477510a41a26000443c6d5380080ac
  | 6, 4 => 0x40a4d50b1282a96c1e0e800060d008ec00b809a4172ac312f4088c5b028105606820000001278da7e6027d10b71490d2258012045a5902b0852660102c141514820cca202034e208
  | 6, 5 => 0x352bd824c1b3143a83002495c04150a4126039240c01d052340e9b332640a1d2192886082332834c8001256a8905258007f630041c8611228ac0a070004c001f8141204300097488
  | 6, 6 => 0x43114526e2e11d0e4b1510c00094e9000804610d49e6022a85123d22b0810ae130083a560caa5441e530f40a000702804cc01008140042020681f130084c43300b05a1e36a9cc06f
  | 6, 7 => 0x1d1f9500d581400051529b53aa96500084164c1a462082a81008052b0a5880050220520813254001e46824101f448f436b82e2104c13370b58c68240b408451e134041d021480864
  | 6, 8 => 0x218203e1b29194123d031505a0d210147a1d072880002570256804240c4000201300bcc70486c0aac5ca9c1c3d05b083aa26109d56132aa4480081a1201404513289800608351c55
  | 6, 9 => 0x2d0008aa218998dc4a1b1541a080416892ae1e8740a1a45b288a2f359908e2b0594d6a450f0e4dca62e014ac0a5bad44c025b28540c45509c0c014086008650408854050ea800a1f
  | 6, 10 => 0x2b1d868060219006aa02801741b0f8753a6d022280ab8048995a1d200b5840e0b8008ac24f0004c58419b06ab700309842d5128838662a0a81a0800028106005029942c04808cc4f
  | 6, 11 => 0x1e8740809152b034091a17892265583922c004838904c53b215ca2149301cab00129063a10808140407aa176c746ac8aa8a020901a3104204c4291fa25126e1cb141a6e000a90c8a
  | 6, 12 => 0x17020cc70041f03aa521a881c194502588ad218a518c220b3c0a360c115845560221540205a2170a003035743f302d400c60fb0056861d08916c43301000055d02010600d1140429
  | 6, 13 => 0x15a88f80d012184204450a46a045281114ba0d8c98a86330801202002cd380004825840d331e4a882130281a7b30308cc7618a207235110a414002218c00200f298342b513094c45
  | 6, 14 => 0x21afc04ad2181404345b0ec0aad4815886a0219140a04678c1982d058ac103c0400142371a03170a12296cd2080006800a52aa30701d150141ca83c808a002260201a0d040140279
  | 6, 15 => 0x4954028f24915aa004090702914321a01400a2330cc2a0d25034d2a26204d20944ba88882b510ac5cc2
  | 7, 0 => 0x16820421a130543415050681408130a8421a1b0d46a1a0f88c301d188002a2b0a040200d0e8a4102b1680004091c8280c26130a044080a8683c310f838140a098205a09118102a0e
  | 7, 1 => 0xd0605a2404068621d1887c1426048a46c2b0a8641c0d000083e1a0f0b40c080f8083c1a0d0c414341501c4c05128ac1436130244c0e1b0786c311b02820240e8d03e150e824100d
  | 7, 2 => 0x50ac1c311186810101b0e86200010c43e310282010230f8d028310f8545a0e18028561f0f0b4343613014140a050986c0a158ac6c31050240a1d068101010148e45623128346215
  | 7, 3 => 0x120a1b0e810391b0540a0a068400a00110ac141d1305418261686862091a0d83005040e84c1f168d41221050983208130140a0a0a84c141e068286c0a0d098722d050141a04
  | 8, 0 => 0x28140a05028201205028140e08028200a09
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_228 roots_228 5 s ws hint
  | 1 => checkCutEntry dom_356 roots_356 4 s ws hint
  | 2 => checkCutEntry dom_426 roots_426 5 s ws hint
  | 3 => checkCutEntry dom_498 roots_498 4 s ws hint
  | 4 => checkCutEntry dom_539 roots_539 5 s ws hint
  | 5 => checkCutEntry dom_565 roots_565 8 s ws hint
  | 6 => checkCutEntry dom_592 roots_592 7 s ws hint
  | 7 => checkCutEntry dom_611 roots_611 9 s ws hint
  | 8 => checkCutEntry dom_615 roots_615 7 s ws hint
  | 9 => checkCutEntry dom_619 roots_619 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_620 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_356 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_426 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_498 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_539 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_565 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_592 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_611 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_615 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_619 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_620 == dom_620) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_620 goalM u ys) : RunD dom_620 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_620 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
private theorem z5_168 : ∀ i, 168 ≤ i → i < 175 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 175 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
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
private theorem z6_264 : ∀ i, 264 ≤ i → i < 273 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 273 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120))) (range_split (range_split z6_144 (range_split z6_168 z6_192)) (range_split z6_216 (range_split z6_240 z6_264))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 94 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 22 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 94 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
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
def RootG (s : Nat) := ((roots_620.map (· &&& dom_620)).sublists.all
  (rootCheck dom_620 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_620 roots_620 goal_620 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_620

theorem low_620 : Lower dom_620 roots_620 goal_620 10 := S_620.noCircuit

def dom_621 : Nat := 0xffffffffffffffff
def goal_621 : Nat := 0xab01ab2bab018101
def roots_621 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_621 : Lower dom_621 roots_621 goal_621 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 9, 25)] (by decide +kernel) (by decide +kernel) low_620

def target (x : Fin 6 → Bool) : Bool := (12322318259503333633 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_621.testBit r.val = true →
    roots_621.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_621.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_621, Avail mask256 roots_621 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_621 hfan 0 roots_621 roots_621 rfl hsup0
  set out := (execN C.gates roots_621).getD C.output 0
  have hout : out &&& dom_621 = goal_621 &&& dom_621 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_621.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_621 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_621 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_621).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_621)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_621).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_621 &&& mask256 = dom_621 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_621 = goal_621 &&& dom_621 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_621, hd63, hout]
  have hncT : ¬ IsConst dom_621 goal_621 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_621 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_621 roots_621 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_621, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_621 roots_621 0 roots_621 from rfl) hwsD
  have hL := low_621 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126852__k11_aux

theorem PEqualNP.Outside.V_meta_126852__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12322318259503333633 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12322318259503333633 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126852__k11_aux.upper, PEqualNP.Outside.V_meta_126852__k11_aux.lower⟩
