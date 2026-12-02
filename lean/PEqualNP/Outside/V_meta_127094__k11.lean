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
namespace PEqualNP.Outside.V_meta_127094__k11_aux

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

def dom_17 : Nat := 0x10001000100010
def goal_17 : Nat := 0x10000000000010
def roots_17 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_17
def pairsG : List (Nat × Nat) := [(36, 52), (20, 52), (20, 4), (36, 4)]
def r1sG : List Nat := [0x24, 0x14, 0x14, 0x24]
def r2sG : List Nat := [0x34, 0x34, 0x4, 0x4]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x141414040404, 0x242424040404]
def goalM : Nat := goal_17 &&& dom_17
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xec189a4b80c636a90a94276e
  | 3, 0 => 0xec189a4b965311ce0a94276e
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
  | 0 => 0x80008000000004000000040000000020000000200000000100010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 53 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_17 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_17 == dom_17) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_17 goalM u ys) : RunD dom_17 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_17 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_17.map (· &&& dom_17)).sublists.all
  (rootCheck dom_17 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_17 roots_17 goal_17 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_17

theorem low_17 : Lower dom_17 roots_17 goal_17 4 := S_17.noCircuit

def dom_18 : Nat := 0x1010101010101010
def goal_18 : Nat := 0x1010000000000010
def roots_18 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_18 : Lower dom_18 roots_18 goal_18 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1000100010001000, 4, 12)] (by decide +kernel) (by decide +kernel) low_17

def dom_25 : Nat := 0x1111111111111111
def goal_25 : Nat := 0x1111010101000111
def roots_25 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_25 : Lower dom_25 roots_25 goal_25 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 8, 12)] (by decide +kernel) (by decide +kernel) low_18

def dom_28 : Nat := 0x11001100110011
def goal_28 : Nat := 0x11000100000011
def roots_28 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_28 : Lower dom_28 roots_28 goal_28 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10001000100010, 32, 36)] (by decide +kernel) (by decide +kernel) low_17

def dom_59 : Nat := 0x11111111
def goal_59 : Nat := 0x1000111
def roots_59 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_59
def pairsG : List (Nat × Nat) := [(16, 24), (28, 24), (20, 4), (12, 4), (12, 8), (16, 0), (16, 4), (12, 24), (20, 24), (16, 8), (20, 0), (12, 0), (28, 4), (28, 8), (20, 8), (28, 0)]
def r1sG : List Nat := [0x10, 0x1c, 0x14, 0xc, 0xc, 0x10, 0x10, 0xc, 0x14, 0x10, 0x14, 0xc, 0x1c, 0x1c, 0x14, 0x1c]
def r2sG : List Nat := [0x18, 0x18, 0x4, 0x4, 0x8, 0x0, 0x4, 0x18, 0x18, 0x8, 0x0, 0x0, 0x4, 0x8, 0x8, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c000000, 0x101010000000, 0x141414000000]
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x63f010e44947a2ab3182b2d41b62bd97155cb7fb11d69a5d
  | 4, 0 => 0x4947a2ab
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
  | 0 => 0x8888880444400022002201010101080008000404040402200220001111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffff767b89afd9eb89a026147650898
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x639301836393104c0000efb39c6cfe7c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 29 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_59.map (· &&& dom_59)).sublists.all
  (rootCheck dom_59 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_59 roots_59 goal_59 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 5 := S_59.noCircuit

def dom_62 : Nat := 0x1111111111111111
def goal_62 : Nat := 0x1111010101000111
def roots_62 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_62
def pairsG : List (Nat × Nat) := [(44, 60), (28, 60), (16, 48), (16, 24), (36, 52), (20, 52), (28, 24), (36, 32), (20, 4), (12, 4), (36, 4), (12, 8), (44, 40), (16, 0), (36, 60), (12, 60), (20, 60), (16, 52), (16, 56), (16, 4), (28, 56), (12, 24), (44, 56), (20, 24), (16, 8), (12, 40), (36, 40), (44, 52), (16, 32), (20, 48), (36, 48), (28, 52), (36, 0), (20, 0), (12, 0), (44, 32), (28, 4), (44, 8), (28, 8), (44, 4), (16, 60), (12, 56), (20, 56), (16, 40), (36, 56), (12, 52), (44, 24), (20, 32), (12, 32), (28, 40), (36, 8), (20, 8), (28, 48), (44, 48), (44, 0), (28, 0), (36, 24), (20, 40), (12, 48), (28, 32)]
def r1sG : List Nat := [0x2c, 0x1c, 0x10, 0x10, 0x24, 0x14, 0x1c, 0x24, 0x14, 0xc, 0x24, 0xc, 0x2c, 0x10, 0x24, 0xc, 0x14, 0x10, 0x10, 0x10, 0x1c, 0xc, 0x2c, 0x14, 0x10, 0xc, 0x24, 0x2c, 0x10, 0x14, 0x24, 0x1c, 0x24, 0x14, 0xc, 0x2c, 0x1c, 0x2c, 0x1c, 0x2c, 0x10, 0xc, 0x14, 0x10, 0x24, 0xc, 0x2c, 0x14, 0xc, 0x1c, 0x24, 0x14, 0x1c, 0x2c, 0x2c, 0x1c, 0x24, 0x14, 0xc, 0x1c]
def r2sG : List Nat := [0x3c, 0x3c, 0x30, 0x18, 0x34, 0x34, 0x18, 0x20, 0x4, 0x4, 0x4, 0x8, 0x28, 0x0, 0x3c, 0x3c, 0x3c, 0x34, 0x38, 0x4, 0x38, 0x18, 0x38, 0x18, 0x8, 0x28, 0x28, 0x34, 0x20, 0x30, 0x30, 0x34, 0x0, 0x0, 0x0, 0x20, 0x4, 0x8, 0x8, 0x4, 0x3c, 0x38, 0x38, 0x28, 0x38, 0x34, 0x18, 0x20, 0x20, 0x28, 0x8, 0x8, 0x30, 0x30, 0x0, 0x0, 0x18, 0x28, 0x30, 0x20]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xc0c0c000000, 0x101010000000, 0x141414000000]
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 1
  | 4 => 42
  | 5 => 110
  | 6 => 18
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9379f5
  | 4, 0 => 0xf73386eaf63fa3abec6184bfe9993570e53a93a1e2ed7cbcd6a5d7e6d0e0a9e1d0327731ca608580c8ba16a2b309cfc6ae1bf3feac35c3dca75d7897a220e4a5a1daf29c9f8e4b8d9d27230299cca1a098655c5c8fc6fbeb8d449cb386235e0a7e3e2adf7719b27f718d08216689bfbd65a119625643eb954e17ac14445909ea42674e883da240a8318557f32fc2b401212964631954ba2e0c77cec909e535b1091d7afa068ab44f
  | 5, 0 => 0x872987d583cf067382a40ba781c3f81a8138d5687f0a511f7b30a602780555f078046ff077e0d29d7650c7e873364fa97062599b6dbf08c76c0d607869a7d4f66802cf676473cc2b63bb13845de2f8745da7fe275cb6331355280a2151e62efb51c62fff4c92dfda49ebfa0749791c39494ca28b4911a83e455e035a4413e0bf41ad95ac3efcaf563c8bd2f03bbb95d437fddc4334dd6c493459750432e6be0a326e9b87321a78e3319c883f2fc2b4012f7d8ad62f343c072e5b6ebd2b0301e42aec7cc629868e4a26750b37250e747021981fba216e24ed2013b7331f60c1bd1d88a7511cd29db118010e0615f474261385a364052681b40510f7b601b67654
  | 5, 1 => 0xf91815e3f5ff46c5f54edfc8f38bd001f25f48eff0902bcbf0348c4fed979e42ebd62e85eba695a2e909a795e8951503e545419ee40f98d5e2a85391d94c5fcbd8fe7d8cd7d86a37d6af71bece5726d3cc8cc5fac9824660c526a0b2c20f81fdc1c375c6c09592a2bc221f49bc1d1a23b7be6184b509d799aab82fb9aa994e3daa4ddc02a9f041f1a82e904aa5624b44a1f69a7b99859e1594e1b4339308156d9272e371909fc9358fc6fbeb8af7f5a48a6aa1578890cd19
  | 6, 0 => 0xf07aa1cdd3febf1ad0aeebb5ce11fda89559ec0890cbf55b8a6aa157872987d5804b5e4a7ddc8d887b30a602729331ec636f00072f7d8ad627253feb19c518d414f03861083c47c8
  | 7, 0 => 0x729331ec
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x31a663
  | 4, 0 => 0x2b95b4900c6b9574031a623900b6b3874025818110038c1c4402b95b4500ba53824033ae5610094e304402ea253900ae694c402b95b3d00adb547402b9590900ae55424
  | 4, 1 => 0xae56ce0140c6b347402b8181d00c65383402b9616100c6b94f4031b181d00c6b547401b387110094e102402b6070900ace3074031b256100adb4874031ace1d00c658ce4
  | 4, 2 => 0x2b9645500b653844031ba79500ae544c402b94e090060c1c44031b8e1d00ae56d7402b9582100ae999b4
  | 5, 0 => 0xae56d8556b7db3875c6b9584d6eae538c5ba589b396ba626ce5c6b9581d72ae56ce5dab95b3940c6b607495b38c1171ae568e5c6eae5396b71b6075c6b6d81d71ae56025
  | 5, 1 => 0x2dae539256d81c45ae794e31406d81c44ae561331656da3845ae575b396b9636ce5ba56ce1174ae56ce5ae560c1d4094e3044ae995b396b95b605502b60c1d31ae794e5
  | 5, 2 => 0xae56ce0d6b95b3895c6ba65616b6d81c65b2b6d81d6b9646d85ae56d84171ae56ce5db1ae5616b95e6ce59e56ce116b94e30b5ae56d8196cae56d8595b613116ba5b3875
  | 5, 3 => 0x2b6d81d00ae56024a656d8116b9606d85ae538c116b94e30a502b94e312b6ce3075aea95b3974ae560c5ae56d85171ae56d55ae588e3170ae56ce5ae56d80940c6b94e4
  | 5, 4 => 0xae56ce1971ae57ce5c6e95b396b9db3875bab9e56d6b6d84c75ae56d85940ae58184adb68e1d6b94e3075bab6ce1d6b95b385502b38c1d00c6b9554ae56d81d4095b3844
  | 5, 5 => 0xae96d81d74ae538c5ae57da396b95b38a5ae994e31409583044ae56d805657db3845c6ba653940c6e94e4d6b95b3971ae56155ae57ce3176ae56d85ae58184d72c6b94e5
  | 5, 6 => 0xc6b94e316fae56d8502b95b552ba6568e5c6b964616b95c6d85d2b9db396ba676ce5ae56ce1d74adb6135ae96d84d40adb3874d2b6d81d6995b3845
  | 6, 0 => 0xd2b95b616ba656d85ae795b396b95b6135ae56d81d40adb6074ae56da396eae56ce502b94e3100ae56d84ae56ce316ba656ce50256d81100ae560c4ae57db3940c6b9584
  | 6, 1 => 0xc6b95b6140ae56ce4
  | 7, 0 => 0xae56d84
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080808880888404040404040404202020202000200011001100110011008800880000000004400000044000002000200020002000100110001001100008888000088880004040000040400000022000000220000000111111110000000080808080000000000440044000000000002222000000000000011
  | 1 => 0x880888088808880c404040444040406202000022020001100111111001111880088008800880440000004400000202020202022202301010101010101080808080808080040404040404000020202020200020010101000101010008080000080800004000404040004040222020202220202101111101011111
  | 2 => 0x88888888808000044444444040404062222222002200231111111000011118888888800000004444440444444406222220022222201111110011001100888808088888080c4440404040404062220000222200011110000110000008888000008080004444000000000002220222022202201110110011101100
  | 3 => 0x44444444444444022222222222202031111111111100008888888888808804444444444044406222222222002201111111111000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2088d02318f212c0000900110e200c00000000000000030c9d03758f65bc1041001440044902088d02318f212c30c9403648145b01041901550e649c56572ad4e60de9156572ad4e60de91104100144004490e9baf56b3bfab6ee9ba656a2b18b622088d02318f212c401220402208a00000000000000000
  | 1 => 0xcf36bfc9b7eba4f8920950911e204e8920950911e204edf772fdce70ded3cf362fc8a709a43892005080100042fffffffffffffffffff6ffeef1dff3ffff6ffeef1dff3bfed4fbecd155f3df772fdce70ded3efbe6feaaf19b63a9a8452a0910162df772fdce70ded32088d02318f212c5657bad5f6efe9d
  | 2 => 0xbfed4fbecd155f316459a95d4e749d36cddab7dcf75bd56572ad4e60de9116450a94c405491efbeffebbffbb6fefbeffebbffbb6fcf362fc8a709a43a9a8d52b19f216e0000900110e200ca9a8d52b19f216e8920050801000420000900110e200c000000000000000ffff6ffeef1dff3efbe6feaaf19b63
  | 3 => 0xfffffffffffffffbfeddfbfddf75ffbfeddfbfddf75ffffff6ffeef1dff3df77bfddf7efedfdf772fdce70ded39f650f9cc5054d3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffdeff77fc3fccfffde6f77f438ccf3fde6877f418cccf1a09ff80a27b4c31a008f80200b44302000e80200340002090880a0730cf1809f70082784acf88ff17083f800000090000807008c1809f100827801cc40f701a82f480000090000807000c00097000827000cc00f701082f000c0009700082700
  | 1 => 0xfffdf6f77f5f8cffffdf6f77f5f8cf530570060f5c04fbcfdfff17fdffcb30e5f6007f5d84b100570000f5c04b0c02197880be7330002190880bc73300021008803c03300021008803c03300021008803c03300021008803c03300021008803c03300001900009c703ffffe6ffff638fcfffdeff77fc3fcc
  | 2 => 0xe33bf08fe57d0b7fffff6ffff7f8ffef3bf9ffe5ff7b7effbfffff5fffb7e33bf08fe57d0b7fffff6ffff7f8ff73e7f60eff7d87f73e7f60eff7d87ffffff6ffff7f8fffffff6ffff7f8ff5307700e8f7c07f5307700e8f7c07f5307700e8f7c07f4303700e857c03730e7f608ff7d87b30e7f608ff7d87b
  | 3 => 0xf3fff68fff7d8fffffff6ffff7f8fff33ff08fef7d0fff3fff68fff7d8fffffff6ffff7f8fff3fff68fff7d8fff33ff08fef7d0ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x12200204083081861020c2021840028800410304206084081080821000000600008000080000
  | 1 => 0x13440648818e101142062840850808a100
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 55 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 23 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 55 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 55 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 55 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 55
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
  | 3 => 1
  | 4 => 77
  | 5 => 149
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb655c7bb
  | 4, 0 => 0xced61b1ace5726d3cdb78c50c8c1b75cc20f81fdc08e2fe3b95d24f3b6debdf4b3ad56a5affc4ae9abf7d9faa9e0edc79e7379dd9c80c6b09adb3f799a94db8699859e15994ad5dd990a71fa98a028778e5ea7088d8abc4f8af7f5a4893c94208890cd19884615a3872987d58644e99080e2550b7c0ad5b87b30a6027890201b729331ec7222d3466e1ee42669a7d4f667562a2e647f30f660a3f4cf5fc665f141ad95ac4179d26b3f8a03a33d416d6b3bbb95d4399a6bd03861147230078dd32eb387d62e5b6ebd278a98a527346c9f27253feb1e39e2f51cd29db119c518d419257e510d6367280cb356f80900976c08ca6401083c47c804358c3401d7a83b
  | 4, 1 => 0xfaf12b43f7e1a673f6db26e4f4d85e67f240a8afe8951503e042087ee00e453ddcebf0dcda7d65bcd64ee52ed3febf1ad164abb0
  | 5, 0 => 0x746a7de7729331ec6fb2496b6e8343956c4bff2269d022d767c4e58566580191636f00075f3b8e395f2f52875f004adf5d9ae0fc56a84b045661e71156441de155656388548a5927517f36db5145408c513f672d4a69f4f64a0916664211f51b36f1e466367aba5a361811cd33ee5eda337627052fb6bdc92e88470a29ebefb1288944de277d453227253feb20a084cc1fcd483a1edfd11c1e6230d61e32b2011d9ec3f11c71005a1c4b01d81b2067e019c518d4180b6b9117d487421699c8c214f038610fd25ac30ef6cc6d0e44772e0c28b798099c5c180890c7e6083c47c80661396f0504ca740470094703c3cd9103bb8e51037515a8020372d90015f852
  | 5, 1 => 0xe042087ee0130ad2de3ec524dd10948eda06ee80d8891084d7bb0af7d3febf1ad371df1bd11dd699d0aeebb5cfb275dfce11fda8ca42cb04c93072b3c29f85ccc2524ec8c09b0805c00297bfbf066e2abe2e6a17bcce55c7bc02566dbb295038b856ba3bb80723a7b69580d8b488e6f8b384ab33b35a9e80b0ce4300b0c97dbcaf03b90dabf7d9faaaf5b479aa3a25e5a50cafcca42f9d69a3c06452a2473551a1d1cd749f4571f49bdb50c8991e2b8497ac88b59559ec08943633ff92a6cc5d922042d390cbf55b8d31b73b8827143f8644e9908582c93a8570ac0c8540f9b4804b5e4a7e6678c07ddc8d887c5b3b6e7be52c53789b6152771d83567543e490
  | 5, 2 => 0xff7938b3fd6dfb61fd46ddf6fcfdb681f8772774f4e6e750f3b9bb93f2378289f1d5b764f19bdbdef07aa1cdf06e748befd9b35eebd4995eeb7fa269e943dc03e80d8f0be77f3358e72decdee6e3490be6bde878
  | 6, 0 => 0xfcfdb681efd9b35ede3ec524789b615269d022d767c4e5854a69f4f64211f51b1edfd11c1b2067e00c28b798099c5c18037515a8020372d9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x7
  | 4, 0 => 0x48e77cdcf010687ba674bd0013d0284a2f9a48909ccf1bde731d009a1a3431a0a1e6b31c4805aad
  | 4, 1 => 0x903d9550866798b3
  | 5, 0 => 0x1844318063318ca14cef04926300000000062a060186668a0a10040130cc001a30000334d800004a
  | 5, 1 => 0x13c093986091870100e3202a680c6364a420108f18c82190477bc621006f10260188833281338c42
  | 5, 2 => 0xf19c061000320862181a210086
  | 6, 0 => 0x200c0300c4000042
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_18 roots_18 5 s ws hint
  | 1 => checkCutEntry dom_25 roots_25 6 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 z4_24)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 110 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 110 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 18 0 = true)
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
def RootG (s : Nat) := ((roots_62.map (· &&& dom_62)).sublists.all
  (rootCheck dom_62 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_62 roots_62 goal_62 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

def dom_63 : Nat := 0x5555555555555555
def goal_63 : Nat := 0x5151010101000155
def roots_63 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_63 : Lower dom_63 roots_63 goal_63 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 8, 10)] (by decide +kernel) (by decide +kernel) low_62

def dom_82 : Nat := 0x40004000400040
def goal_82 : Nat := 0x40000000000040
def roots_82 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_82
def pairsG : List (Nat × Nat) := [(38, 54), (22, 54), (38, 6), (22, 6)]
def r1sG : List Nat := [0x26, 0x16, 0x26, 0x16]
def r2sG : List Nat := [0x36, 0x36, 0x6, 0x6]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x161616060606, 0x262626060606]
def goalM : Nat := goal_82 &&& dom_82
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb3db1ffe4441d91b21ffa8d8
  | 3, 0 => 0xb3db1ffeabd2bb2c4441d91b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe2e4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000800000000100000001000000000200000002000000000400040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_82 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_82 == dom_82) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_82 goalM u ys) : RunD dom_82 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_82 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_82.map (· &&& dom_82)).sublists.all
  (rootCheck dom_82 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_82 roots_82 goal_82 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_82

theorem low_82 : Lower dom_82 roots_82 goal_82 4 := S_82.noCircuit

def dom_83 : Nat := 0x4040404040404040
def goal_83 : Nat := 0x4040000000000040
def roots_83 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_83 : Lower dom_83 roots_83 goal_83 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4000400040004000, 6, 14)] (by decide +kernel) (by decide +kernel) low_82

def dom_90 : Nat := 0x4444444444444444
def goal_90 : Nat := 0x4040000000000044
def roots_90 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_90 : Lower dom_90 roots_90 goal_90 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 50, 54)] (by decide +kernel) (by decide +kernel) low_83

def dom_93 : Nat := 0x44004400440044
def goal_93 : Nat := 0x40000000000044
def roots_93 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_93 : Lower dom_93 roots_93 goal_93 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40004000400040, 50, 54)] (by decide +kernel) (by decide +kernel) low_82

def dom_121 : Nat := 0x5000500050005
def goal_121 : Nat := 0x1000100000005
def roots_121 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_121
def pairsG : List (Nat × Nat) := [(16, 48), (34, 32), (18, 2), (34, 2), (50, 48), (16, 0), (16, 2), (18, 48), (34, 48), (16, 32), (34, 0), (18, 0), (50, 32), (50, 2), (18, 32), (50, 0)]
def r1sG : List Nat := [0x10, 0x22, 0x12, 0x22, 0x32, 0x10, 0x10, 0x12, 0x22, 0x10, 0x22, 0x12, 0x32, 0x32, 0x12, 0x32]
def r2sG : List Nat := [0x30, 0x20, 0x2, 0x2, 0x30, 0x0, 0x2, 0x30, 0x30, 0x20, 0x0, 0x0, 0x20, 0x2, 0x20, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x101010000000, 0x121212000000, 0x222222000000]
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc0eca5b5a7e781e89d91fdab8dee941f639ee085153dac9c
  | 4, 0 => 0x639ee085
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2c07a13d51fd0f587ab3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a000140014000000028000000280004000400040004800080000000040004000400040002800000028000000050005
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb51afaf5fd9eb51a0261050a4ae5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x539353930191204c0000dfb3fe6eac6c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 51 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_121.map (· &&& dom_121)).sublists.all
  (rootCheck dom_121 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_121 roots_121 goal_121 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 5 := S_121.noCircuit

def dom_122 : Nat := 0x505050505050505
def goal_122 : Nat := 0x101010101000105
def roots_122 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 2, 10)] (by decide +kernel) (by decide +kernel) low_121

def dom_152 : Nat := 0x50005000500050
def goal_152 : Nat := 0x50000000000050
def roots_152 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_152
def pairsG : List (Nat × Nat) := [(38, 54), (22, 54), (36, 52), (20, 52), (20, 4), (36, 4), (38, 6), (22, 6), (36, 54), (20, 54), (36, 6), (38, 52), (20, 6), (22, 52), (22, 4), (38, 4)]
def r1sG : List Nat := [0x26, 0x16, 0x24, 0x14, 0x14, 0x24, 0x26, 0x16, 0x24, 0x14, 0x24, 0x26, 0x14, 0x16, 0x16, 0x26]
def r2sG : List Nat := [0x36, 0x36, 0x34, 0x34, 0x4, 0x4, 0x6, 0x6, 0x36, 0x36, 0x6, 0x34, 0x6, 0x34, 0x4, 0x4]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x141414040404, 0x161616040404, 0x242424040404]
def goalM : Nat := goal_152 &&& dom_152
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x780d407e
  | 3, 0 => 0x2e2521822cf8e839
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x20b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00000000140000001400000000280000002800000000500050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8d65729a8d65729a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2b0f2b0fd4f0d4f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xb05a752b
  | 3, 0 => 0xb05a752b11911f8f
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
  | 0 => checkCutEntry dom_17 roots_17 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_152 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_152 == dom_152) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_152 goalM u ys) : RunD dom_152 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_152 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_152.map (· &&& dom_152)).sublists.all
  (rootCheck dom_152 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_152 roots_152 goal_152 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_152

theorem low_152 : Lower dom_152 roots_152 goal_152 4 := S_152.noCircuit

def dom_153 : Nat := 0x5050505050505050
def goal_153 : Nat := 0x5050000000000050
def roots_153 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_153 : Lower dom_153 roots_153 goal_153 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000, 4, 12)] (by decide +kernel) (by decide +kernel) low_152

def dom_161 : Nat := 0x55005500550055
def goal_161 : Nat := 0x51000100000055
def roots_161 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_161 : Lower dom_161 roots_161 goal_161 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 32, 34)] (by decide +kernel) (by decide +kernel) low_28

def dom_174 : Nat := 0x55005500000000
def goal_174 : Nat := 0x51000100000000
def roots_174 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_174
def pairsG : List (Nat × Nat) := [(50, 54), (38, 54), (36, 52), (34, 32), (36, 32), (50, 48), (34, 54), (36, 54), (38, 52), (50, 52), (34, 48), (36, 48), (50, 32), (38, 32), (34, 52), (38, 48)]
def r1sG : List Nat := [0x32, 0x26, 0x24, 0x22, 0x24, 0x32, 0x22, 0x24, 0x26, 0x32, 0x22, 0x24, 0x32, 0x26, 0x22, 0x26]
def r2sG : List Nat := [0x36, 0x36, 0x34, 0x20, 0x20, 0x30, 0x36, 0x36, 0x34, 0x34, 0x30, 0x30, 0x20, 0x20, 0x34, 0x30]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x222222202020, 0x242424202020, 0x262626202020]
def goalM : Nat := goal_174 &&& dom_174
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe590c14fa1f74a59
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000000000140014000000002200220000000011001100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1221a996f76b0894
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe743c700c3ff3c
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_174 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_174 goalM u ys) : RunD dom_174 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_174 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_174.map (· &&& dom_174)).sublists.all
  (rootCheck dom_174 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_174 roots_174 goal_174 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_174

theorem low_174 : Lower dom_174 roots_174 goal_174 4 := S_174.noCircuit

def dom_175 : Nat := 0x55005500550055
def goal_175 : Nat := 0x51000100000055
def roots_175 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_175
def pairsG : List (Nat × Nat) := [(50, 54), (16, 48), (38, 54), (22, 54), (36, 52), (20, 52), (34, 32), (18, 2), (34, 2), (36, 32), (20, 4), (36, 4), (50, 48), (38, 6), (16, 0), (22, 6), (34, 54), (18, 54), (36, 54), (16, 52), (20, 54), (36, 6), (38, 52), (16, 4), (20, 6), (22, 52), (34, 6), (18, 6), (16, 2), (50, 52), (18, 48), (34, 48), (16, 32), (20, 48), (36, 48), (34, 0), (18, 0), (50, 32), (22, 4), (36, 0), (20, 0), (50, 2), (38, 4), (38, 32), (22, 2), (38, 2), (16, 54), (34, 52), (16, 6), (18, 52), (18, 32), (22, 48), (20, 2), (38, 48), (36, 2), (20, 32), (50, 6), (18, 4), (34, 4), (50, 0), (38, 0), (22, 0), (22, 32), (50, 4)]
def r1sG : List Nat := [0x32, 0x10, 0x26, 0x16, 0x24, 0x14, 0x22, 0x12, 0x22, 0x24, 0x14, 0x24, 0x32, 0x26, 0x10, 0x16, 0x22, 0x12, 0x24, 0x10, 0x14, 0x24, 0x26, 0x10, 0x14, 0x16, 0x22, 0x12, 0x10, 0x32, 0x12, 0x22, 0x10, 0x14, 0x24, 0x22, 0x12, 0x32, 0x16, 0x24, 0x14, 0x32, 0x26, 0x26, 0x16, 0x26, 0x10, 0x22, 0x10, 0x12, 0x12, 0x16, 0x14, 0x26, 0x24, 0x14, 0x32, 0x12, 0x22, 0x32, 0x26, 0x16, 0x16, 0x32]
def r2sG : List Nat := [0x36, 0x30, 0x36, 0x36, 0x34, 0x34, 0x20, 0x2, 0x2, 0x20, 0x4, 0x4, 0x30, 0x6, 0x0, 0x6, 0x36, 0x36, 0x36, 0x34, 0x36, 0x6, 0x34, 0x4, 0x6, 0x34, 0x6, 0x6, 0x2, 0x34, 0x30, 0x30, 0x20, 0x30, 0x30, 0x0, 0x0, 0x20, 0x4, 0x0, 0x0, 0x2, 0x4, 0x20, 0x2, 0x2, 0x36, 0x34, 0x6, 0x34, 0x20, 0x30, 0x2, 0x30, 0x2, 0x20, 0x6, 0x4, 0x4, 0x0, 0x0, 0x0, 0x20, 0x4]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x101010000000, 0x121212000000, 0x141414000000]
def goalM : Nat := goal_175 &&& dom_175
def NN : Nat → Nat
  | 4 => 94
  | 5 => 178
  | 6 => 43
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa62504faa1a2fc3ca04f70a89513759092ac63e091aab904916d93478c29c6b58054793c7aef6bd47918cf4476838de97511a445726ed531705062996fa3a5436ca886216b2902176aae40706a13123564ebb1b362fccbd76015bc0359976d4f57c0d0bf57277e5e5559bf0f52653edc50b381f6503e28c54e602dfa4e5e13dd4beb83464984719647235a95417c43f24152fed93cbb02463c8ad62838f8b29331f5d09e31a4143c310d4057304cf0942f55e1502f5119642d5b9b9f2bd60b2629dea14229a323d02714c97a2372506622747a8f1ac8b38a159e1fa412eb83f40f868aad0f4c92b60d134dfc084b254b06ac69c40389e39f02dd26490118f6d8
  | 4, 1 => 0xffa5fbe5ff293f6afd11cbd9f13c7e60ee836655e9c224a9e6a3f9f3e32183e9e27b1958e0dcd7cfdfc0f853dd760eb9d84b7ad3d3ebaadad3241a51d057eddfc97c6b86c953266dc7cfd5edc671148ac58a8178b84d1828b4d06ca1b43c11f1b3e9d98fb2644916adc11472aa4539c6a90d18c3a765b706
  | 5, 0 => 0x541ff2e952da8d12523225fe5224806e5010b54a4e11ff554cf065b94b89641b4b85bb2d4b7ac9834ac9ba08497cb5754950bda948e6997746c01084456cd5ef44bb73c942d8a5e3417c43f240d78c0f3fcfae593e435c033e3882cb3c74e99f3c4f50623af9e93f3a3c159636d1c109365cac9235e32b4f31d1ac2b30ae52382e65e4572c85cf6f2bd60b262a642182275e6eed25fc5eb225a2dfd62470c3d522c9250d2238cce31f658f721e24dd6619ae72a418f39a1e184f491417206e2515212fd213a4a38b0ee9ea8c0d96aff70d134dfc0c9294170bf184be0aac3c4c096d6bb309016617084b254b03b0911a018e450e00e5ddfa00d8386a00b82b4c
  | 5, 1 => 0xb4f87922b2644916b177198bae5c84feadaeba35aaff01c5a8d7294ba7eb4f85a3d5e392a362bf8ca055859b9f5e47599f2095b99f14a1e69ecd75ac9e2911189cd203319ac8fd7999a6152a98bf821898740126979de87c951375909424ede793f1ac529320d20792f8283392efb7a692c88bf690f3728a908c04a88f8fa4078f84cacf8d9df8108d7e81018cea349f8854eabf87e6db428552ab36804afdb77f1ec46e7e9ff7597d22532a7bb9cb277b89bc0b7adcfeb57a29ed5c77a5d45175cffe817511a445734976f56f2450fc693c56cc6801d7b0674fb77c607a7f475e5f96005db1e9825d103cfa5b77823759976d4f56dd9f4d569f078155ce2d36
  | 5, 2 => 0xfec46d46fc75d7d2fbb6e99ff90bd205f890867ef5109081f1f9d298f1dd5365f06cddbdf019bdb0ee836655edcfd6edecbb3905ebebdf04eb68c53deb03085eeaf25d2eea0bca1ce907ae3ce8ea3080e7569524e65fbd94e510648ee4a85e8de2ae18dcdf620a34dd4260e5dc201a7ddb39876bd7346d51d61226e9d29f2371d1c72264d19745bbd17cdd09cf6439f2cf3fef46c83e0131c65dec49c4cbb585c3d4e7cec2585b87bf233301bd9da288bc71693fbc4a67f3b9c1ccb9b8dc60dcb7b51e13b6385b37
  | 6, 0 => 0xf5222b96ecae0dafe7242968e1d84cacd3775aa3d19745bbc7e0b259bebfe8f0bd9da288b6385b37ade303bba56c3aeda3d5e3929f5e47599e5a2b799ac8fd7996f4e428908c04a88e9f8cac86e9c2f884926c83804afdb77bb069867475b03e71488d99610786a85d3dccc2541ff2e94e11ff55497cb575359d7af434dc7bda347141ab30dc39482ece88462cf8518e2a6421822a393e66152dca9c0ee9ea8c0bf184be0b20aa730784a33b
  | 7, 0 => 0x86e9c2f8359d7af4165a03e5
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xc2d796479a5044b563c44d2f7944d2d3ca4b573444b683c44d276c84d272064e2b7914d2d85447942044b583c447962044b64784485a5044
  | 4, 1 => 0xd2d8514d2d45047912044d2d50d4d2d8554d2d58d47952044b616d44d32b674d2d78b48572044d2d8144d256c84d2f50d4d113c84b543c44
  | 4, 2 => 0xb656c44b6b6d64b513c44d287884b6ba1e4d1d5084b553c447972044d215084d2d7514d14408485a5c44d2da4f4b676c44d32b6546d72044
  | 4, 3 => 0x9de2044d1e6944b5d5044b615044b544044d2f50f4a9e2044d143484d2d44d479a5c44d21694450f2044d1b5084d2d99e4d1b5884d2d91b4
  | 4, 4 => 0xb6ba0f4d2d7d44b543444b6154445cf2044e2d91e4d247884b605044e2d6d14d2d78a4d1b4484b5b5044d2d50e4d1c5084d215c84b687844
  | 4, 5 => 0xa8f2044d2d75346d42044b5b4444d143c84d163c84b5b54447982044d2da5e4d2d8de48542044d173484d283c84b614444
  | 5, 0 => 0xd2d7972578d2d5cf502d7971134b6b5cf5034b61512d5d43c45df4b5e5140d2d5104034a9e2134b573c8501e5081100b5b5c44d30b5e5174cde5085d2d7941d77d2d6d45
  | 5, 1 => 0xd2d9de1174797204502d50f1100d2d6d44b6b7971174b5e6515034b5b5934ced50f5b5e5c81174b5750d5034b687900d277884d2da9e116d7941035034b5d5134b617945
  | 5, 2 => 0xd2d7962174b6b6d45034b543534b6a3c850345cf2134b5b5085ced7941178d1e6545d227972178d2d7935b5e5040978d2d7545bad797116d7943c45d1e6542174b6c7975
  | 5, 3 => 0xe34b5e5174c2d7975d337972174b5e5c75d2d5cf1174b6b7945d74b5e5174b5e50d5d1e5081d78d2da8f5df4b5e4574b5e5085d2dade5978d2d6d4502da9e1134b6ba8f5
  | 5, 4 => 0xb615d41140d1b5084d2d79b456d7995045034b5b4534b615045d31b5e5174b5e5005034b615d34ced6545d2eb5e5140b67784401e5c81136d2d7945df479421746d75085
  | 5, 5 => 0xced7971140d2da0f4d2d7943174b6b7915d2d7912174b6a3c45d2d6d41140d1e5084d1e6d42177d2d792502d5cf113479420650347962100d2d91e4df4b543d40d2a3c84
  | 5, 6 => 0xd1e5c81d74b5e5c85e2dade5174ade508502d7981135d1e508502d8541134b6b6d75ded794116d6d75045e34b5e4574cad6d45034b573534b5e5035d2d7941174b5b5c85
  | 5, 7 => 0x2da8f1100b5b5044d33b5e5974bad7975e74b5e5174ced6d45d2d7940577d1e5c85034b543d38d2b7945d2d89e5174b6b7975b617941140d2d58f4e347942174cad7945
  | 5, 8 => 0xb5e5081174b5e4445d1750f2140d2d9db40346d72134b5e5445d2d7942578d2d50f50347912100b5e5044b5e6d41174b6b50f5d2d50f3540b5e5844d2d50f2174ced7945
  | 5, 9 => 0x7975081175d1e5c85d2d9de2140b615c44bad7941140d2d95b4034b513d34b6c7945e34b6a7978b5e5045d1e5081174b6ba9e5b6b7941174b6a7885d2d7941540d1e5c84
  | 5, 10 => 0xd2d50f3174b5d5d45d1e50f2174ced7915e34b677940b5e5444b617971178d1e5c8503450f2134b615d45d2d7913d74b6b9de5d2d5d4417489e5085e2dade5d74ade5c85
  | 5, 11 => 0xd2d50f1140b5e4444
  | 6, 0 => 0x38d2d7945034b6b7945034b5e5085000d2d7944e34b5e5d46034b5e6d45000d2d7964d2dade5d46000d2da8f4000d2d6d44d2d7975086d2d79b5d46000b5e5c44037d2d7945034b5b5d45034ced7975
  | 6, 1 => 0x38d2d7975000d2d50f4034b6b797502d7975045034b5e5c85d33b5e5d46034b5e5045d2d79750f6000d2d7974034b5750f5000d1e5084000d2d6d74000d2d7914d2d79750460347975085037d2d7975
  | 6, 2 => 0xd2d5cf4df4b5e5d46034b5e6545034b5e5c45000d2d9de4000d1e5c84d2d7995d46000d2da9e4000b5e5044034ced7945034b5e50f5
  | 7, 0 => 0xd2d7974034b5e5134b5e5d45
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a000a1400140014000028002800000000500000005000008000800aa00aa040004015401540002a802a802a800055000000550000aa000000000001400000014000002800000028000000055005500000000aa000000000001400140000000002800280000000000055
  | 1 => 0xa000a000a000ab40014001400142800280028000050005000000050a000a00000000140000001540002800000028000044004400550055880088008800891001100000000088008802a802a910011001100112200220022000044004400400040880088000000005000500550055
  | 2 => 0xaa000a00aa000154000001540156a8000002a800055000000500000aa00000000000150015001500152a002a002a000054005400000000a200a200a200a3440144014400028802880088008d1005100000000a2002200a000014001540140015680028002a802ad0005000550050
  | 3 => 0x2a802a802a802855005500550000aa00aa00a000a154015401400002a802a8000002ad5005500000000aa00a000aa00a154014001540002a80280028002855005000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8f07c239fc8b51c38f07c239fc8b51c38d008228a40111418b074231788a5083ef9fd37bff9bd5eb629f51535b9ac4aa76fffddfdfffeffe1460ac8c84652b541460ac8c84652b5410602c8400642a140400800884010140629f51535b9ac4aa629f51535b9ac4aa609811420310842802074011588a40820000000000000000
  | 1 => 0x70f83dc60374ae3c70f83dc60374ae3c70f83dc60374ae3c10602c8400642a1410602c8400642a14629f51535b9ac4aa6098114203108428ffbfff7bffdbf5efff2ebe78ee43b1cd9d20ae28a441314562df51d75bbeceba00d1418711bc4e3200d1418711bc4e3200d0018601340e300040008400240a10ef9fd37bff9bd5eb
  | 2 => 0xef9fd37bff9bd5ebeb9f53737b9ad4abeb9f53737b9ad4abe9981362231094298900022020001001fffebffeef77bffdfffebffeef77bffd9d60aeaca4653b5570f97dc713fcee3e70f97dc713fcee3e10f16d8711fc6e3610602c8400642a1460d811c603348e3874f8bdce8775af7c72ff7dd75bfeeebe72ff7dd75bfeeebe
  | 3 => 0xfffffffffffffffffffffffffffffffffdf8bfeea775bf7dfdf8bfeea775bf7d9d60aeaca4653b559d60aeaca4653b55fbff7ff77bfefebffbff7ff77bfefebff9f83fe62374be3d99602ea420643a15
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x78fc3bbfd00053c240ac0827c000124240ac0827c000124200280006c0001002bf5137d81da0ed80fffd3fffdda0ffc2ffd53ff91da0efc0ffd53ff91da0efc04084082100000240870104400da0ac0078d43bb9100043c0bf5137d81da0ed800000000000000000870104400da0ac003850339810004180bf5137d81da0ed80
  | 1 => 0xbf53f7d83fffedbd8703c4402fffac3d0002c000225f003d8703c4402fffac3d0002c000225f003d0002c000225f003d0002c000225f003dbf5177d81db7ed8d015172001d37a18d000040000017000dffffbfffffe8fff2feae8dffe2c85e7240ae8827e2481272c6ae8c67e2c81e7240ae8827e2481272fffd3fffdda0ffc2
  | 2 => 0x40aec827e25f127fbf7bf7defffffdbf002ac006e25f103f002ac006e25f103f002ac006e25f103f8753f6403fffadbd0002c000225f003d0002c000225f003dffafcdffeffffe7f40aec827e25f127ffeaecdffe2df5e7f40aec827e25f127f40aec827e25f127fffd7fff93fffeffdbf53f7d83fffedbd8703c4402fffac3d
  | 3 => 0xc7afcc67efffbe7f40aec827e25f127fc7afcc67efffbe7f40aec827e25f127fffffffffffffffff40aec827e25f127f872bc446efffbc3f002ac006e25f103f872bc446efffbc3f002ac006e25f103f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc204184043080051040a2001040410820210204202084000002800040000600008000080000
  | 1 => 0x26082491021c2083041050820a10314204284045080081021020220400308206103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 58 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 26 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 58 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 58 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 58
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
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def CN : Nat → Nat
  | 3 => 9
  | 4 => 193
  | 5 => 375
  | 6 => 42
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xed2c78cfb73f0feca8b871a3a30379139530670f7f646f9d2536e0e023ed005a02026092
  | 4, 0 => 0x597cc06d58ab89bd5855f6505741519755caa16f54e516b952e871f5529ed9824da9c3534b1e1f1c4a051abd46c01084442ab11c41a06b703fcfae593b86b7123a8f3ac239abb7a236e3826e359d7af4333805f032ed553f3284e1ac3156602630dc3948304c15232cf8518e2bb0b6cf2b4458702a64218228ee840223ff52ec23c62e6222cb371c209fcb411f6ad36e1f658f721e35e38c1e24dd661c77714a1c4f888f1bced1dc1aecf6ba197046fa184f491416c591841684562d154c34b1142c3600113e17d81073d9920f4170240ee9ea8c0dfe06fa0dcb7a4b0aadd8f80aac3c4c096d6bb308520c500654f5fb05eafaa0053a802003b0911a00bff7c1
  | 4, 1 => 0x9e767ef89d12941d9bf00263987401269635bbf895fe2e8e955b049494b29d809493f66893ceaa4892c88bf69237bb8a914496e890c5d1e6905233e4903b16c68ed833df8d9df8108d3aa7b48c5d46048c4dee338aafd9e88a44fa9788875d6286e9c2f882adb164809d6168804afdb77ec8af4c7eac42307e54ce677e42a65f7d22532a7bb069867b89bc0b7adcfeb577e1df9377a5d4517475b03e744b1c30702cd7476fe9d42e6d61a8896d3975566a18563169dd2bd1699b9118693c56cc6743a3676724f40d66fd0b5266e20ca7666f78196639773b6593e1ea65373fe85f97b7035ea3d25f5e5f96005df270125bf884505b7782375b215c555b0343a9
  | 4, 2 => 0xfe341241fc75d7d2fb9181cafb1c7702f8d401fef5323cdbf5222b96f2f97052f1dd5365f16abecfee399ecfebb68a49e9156753e6acae1be65fbd94e4a85e8de3f8abe4e2ae18dce1d1117cdf5623a1ddcac903dd84f10ed815946fd3775aa3d2054251d1ce5817d19745bbd09b7f17cc2ad8b0ca651748c9afead5c93bac47c83476b3c6df1dbdc65dec49c4f07957c4d907eac31df788c1747883bf233301bebfe8f0bd9da288bcc92cb1bbd6600dbb8a3772b8dc60dcb7e49e16b62928c3b4f87922b48aae94b44913dbb0eeab96b0e6f9feada3076aab37de5caaed2daba8861bfba84bed8fa6a60713a4964838a47798dea3d5e392a171b710a1706e8e
  | 4, 3 => 0xff0d5c76
  | 5, 0 => 0x2e84e2d32e3dcc9f2d6c62812cf8518e2c7132f62b6f6c452afc7a622ac1a3ae2a52cc7b2a2d29342810eed527e44213277c99752766d072272d286a24e73a0d238e63f323136a6822ca42df226c4c32225c693d21ada3152137d9841ed44cec1e9663901c9620a41c77714a19ba5abc165a03e51551be1314b95c75142de4691367d38c12c395a91198c23910fa4ca610c00ac81073d9920dfe06fa0dbdb1430d6569740d61e5720c93ced40c2576970b24ce3b0b20aa730b0e14bd0af9fcf80a3793f60980030308641918083aef320784a33b07304312065f68c705c0b78905bda28e050c8df6048608fa046853a503e5f12b03dbea970388360601846e0f
  | 5, 1 => 0x570cff8d55d250fe55b49ba9555c92065528329b54123ae652c4784752b90a4452650531524008d6520473504fd746654f5eb13d4ea750314e9373ee4e37d1454e12af994d0331a34bbce36a4aa2f3914a99b4c24a051abd49f8dfbd49dcce82484ca1c9477fb0d246600af0442ab11c438acd1342f6d06b42e43ab542a75f6041d8adcb41afc34141a06b70412e8f68406390753f5ac9333ef9f4fb3ed4cc1d3dd9da9f3d4540973cec07d23c340b28397726113961c5b63870716c37f83e5b37d6e95537bc2e7c370571b735d857ad359d7af434fc4866347141ab344af0a332fc3a1232cdf01f32c30075310c486430dc3948307948732fafffff2f17a980
  | 5, 2 => 0x872f735386e9c2f886db5a4e85bd89af859738a784fe091784d9579b84926c838424a8d4840f48798355068b831df42f8258906881c59077814d94528063f1847fd12ad77f8a14a37f51f8ec7c682c117bb06986795d36d979308a1778b3187678620013771eb5b975bd0bd974daabf77475b03e74189f7a73a8b1417287368372842188721e59c970469764702094f06fbcd6ad6d8c16506b77c9c06b6263466a3fe22269dd2bd169a5e33c699b91186921578f686cb6296739d00b6639773b6562896b64b41b9062e79b9062d2a05a624694aa620c52cc610786a85eae2d765e6c89ca5d3dccc25cbd60055c4644fc5bf884505acc4b0758c63b9457ae421e
  | 5, 3 => 0xadf50e62ade303bbad951e53ac066191abe7b237abd9da6aaa84ba18a9cb646da921c20fa8fa8a22a87e1886a84bed8fa8271f51a7af8eafa630a6f9a56c3aeda410c04ba4055248a3af3aa8a334b104a2a9aa49a2126833a142af1fa10907869ff398359fe41a7f9fdfbbf29f7c71e19f5ef79d9f2d00d69e8d51ed9e5a2b799e3cadbd9d5126879bff2b589aa99b949a32e17b99a7d4e39998e9cd98ddaca098cbf8d698ad063b988e3b95988b351997ab301f9513f2ba9494898993f3a7649324f5cf927ad76c91afd87991666dbf902114218e384fd68dc131a38be618bf8bcac2fc8b9acbe68b885d9a8b1113388923315989087680881e090d87799b94
  | 5, 4 => 0xd9755baad8e0e130d69ef33ad6305171d5f2487ed5e0e066d570f0d8d39af209d3775aa3d299dc56d24b215ad1ce5817d120042ed09e40f0d06b0c72cf3ecf81cf0cd7f9cdb47415cd4a1b8ccd06132bcb763560ca9eb1eeca7d8dd5c9ae4817c9494bf4c86e12b8c86afdbdc6128805c564e77ec4c3d174c405760fc3d37e87c36aa1cdc31df788c28b1d9dc1774da5c0709900bf8b7f7bbed85e54bebfe8f0bd93afa7bc68927bbc192170baf22b40bad92e93ba8958ccba6d9f93b9c19da6b94e1fb4b92e67d4b89bff80b886180fb73fbb03b717d114b6aed16fb51320c3b4715a8ab3868f7eb23bee02b1c6c74bafb8d1ceaefe3186aed42c55ae9f2cc5
  | 5, 5 => 0xffeb74c9ff415666ff2f4bbffefb0239fee16657fd52a995fd33fa3bfd26226efc4b49c9fa23714ff956ab8df94d6cbef8fbd6b3f8ac97b9f5a9b828f5222b96f513c2ecf4fb82acf4af0790f48c2b12f35eb037f32719e4f23e850ff1a1cd9ff1306283efe1b7ffefd999f1eeb57eb6ee84f767edadacf7ec812fe0ebf8f893ebf5e398eaf41ce7eae7c324ea29f4a4e9da8399e9d77d1de8f77823e8206d5ce8157db2e7242968e5e0d18de53df456e48c0fa9e43bffaae262e7bce23fba8ee1d84cace181a81bdebc4fc9dd3260c3dc5d5b3cdbeacff6d9b0325e
  | 6, 0 => 0xff2f4bbfe8206d5ce4a27a1ccf0cd7f9c6128805c04c7a35b9d88637b92e67d4b433e394a6cf10f6a10903269f7c71e19f2d00d69a950f2899eaf0c596d425588ac36e1585bd89af7dc08ff57dbd7afa7790ae4962e79b905e7d18e65532392f4e3029dd4de0b8d243a424813f5ac933397726113870716c370571b72eecb2ce2e9d41c32c7132f61a33af02175ed009165a03e51198c2390d2dbbe70b24ce3b0a7aafd803e5f12b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x181e21818863
  | 4, 0 => 0x1c0701bdb846176389f768c69b62a3d58ed1c8151d1c30e1a10de47420f0a4c26d8218438b5a4ee8
  | 4, 1 => 0xcd161e070c08576c8b5850b079eed20c6d59c03bf5a0abc0301503800537b9c35a86044876155c1
  | 4, 2 => 0x7d9e3ab62ea8eed1b4b2b9c63c04c0c0b34c0f07ad1e84040e65646e5468bb5f579423405f7b1858
  | 4, 3 => 0x3
  | 5, 0 => 0x34ca20004b400f6b1ac768c4640a550082d049030d800704773ac730484d122c011655a99d503441
  | 5, 1 => 0xabaa868cc800440281c8b090100e6faa0e30cc53b0c5508821019d50004140440005071b5a800281
  | 5, 2 => 0xb90223a0467344f102a134c0011ec60b44d0c85291c553a9052802200c2208402039ab988ed10812
  | 5, 3 => 0x921b308403a482101c653080740020005c0b01152800629aae101c800813b54210bb962caee104a2
  | 5, 4 => 0x580b60d9c705502301e00000f10c01035a09065238d16b954111ce198408280610d832a890598813
  | 5, 5 => 0x4e421b6610886101e6a11c05000411840240420318d5738400010028054295a1b3908
  | 6, 0 => 0x4000020080000042000022000000042100c22100000040000401
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 5 s ws hint
  | 2 => checkCutEntry dom_121 roots_121 5 s ws hint
  | 3 => checkCutEntry dom_152 roots_152 4 s ws hint
  | 4 => checkCutEntry dom_161 roots_161 6 s ws hint
  | 5 => checkCutEntry dom_174 roots_174 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_175 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_152 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_161 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_174 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_175 goalM u ys) : RunD dom_175 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_175 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 94 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 22 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 94 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_168 : ∀ i, 168 ≤ i → i < 178 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 178 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 43 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 43 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_175.map (· &&& dom_175)).sublists.all
  (rootCheck dom_175 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_175 roots_175 goal_175 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_175

theorem low_175 : Lower dom_175 roots_175 goal_175 8 := S_175.noCircuit

def dom_190 : Nat := 0x5500000055000000
def goal_190 : Nat := 0x5100000001000000
def roots_190 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_190
def pairsG : List (Nat × Nat) := [(28, 60), (30, 62), (58, 62), (28, 24), (26, 24), (58, 56), (28, 62), (26, 62), (28, 56), (58, 60), (26, 56), (30, 60), (58, 24), (30, 24), (26, 60), (30, 56)]
def r1sG : List Nat := [0x1c, 0x1e, 0x3a, 0x1c, 0x1a, 0x3a, 0x1c, 0x1a, 0x1c, 0x3a, 0x1a, 0x1e, 0x3a, 0x1e, 0x1a, 0x1e]
def r2sG : List Nat := [0x3c, 0x3e, 0x3e, 0x18, 0x18, 0x38, 0x3e, 0x3e, 0x38, 0x3c, 0x38, 0x3c, 0x18, 0x18, 0x3c, 0x38]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1a1a1a181818, 0x1c1c1c181818, 0x1e1e1e181818]
def goalM : Nat := goal_190 &&& dom_190
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc19dbd6e672d9ad7
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000000140000001400000022000000220000001100000011000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1224a94bfeb60149
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe74ac700c6ff39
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_190 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_190 goalM u ys) : RunD dom_190 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_190 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_190.map (· &&& dom_190)).sublists.all
  (rootCheck dom_190 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_190 roots_190 goal_190 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_190

theorem low_190 : Lower dom_190 roots_190 goal_190 4 := S_190.noCircuit

def dom_191 : Nat := 0x5500550055005500
def goal_191 : Nat := 0x5100010001000100
def roots_191 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_191 : Lower dom_191 roots_191 goal_191 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500000055000000, 44, 60)] (by decide +kernel) (by decide +kernel) low_190

def dom_205 : Nat := 0x5555000055550000
def goal_205 : Nat := 0x5151000001000000
def roots_205 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_205 : Lower dom_205 roots_205 goal_205 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500000055000000, 16, 24)] (by decide +kernel) (by decide +kernel) low_190

def dom_210 : Nat := 0x5555000055550000
def goal_210 : Nat := 0x5151000001000000
def roots_210 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_210
def pairsG : List (Nat × Nat) := [(50, 54), (28, 60), (16, 48), (30, 62), (16, 24), (22, 54), (58, 62), (20, 52), (28, 24), (26, 24), (58, 56), (50, 48), (18, 54), (20, 60), (16, 52), (22, 62), (20, 54), (16, 56), (28, 62), (50, 62), (26, 62), (58, 54), (28, 56), (20, 24), (22, 52), (58, 60), (26, 56), (18, 24), (50, 56), (50, 52), (18, 48), (30, 54), (20, 48), (28, 52), (30, 60), (58, 24), (58, 48), (30, 24), (20, 62), (16, 60), (18, 62), (16, 54), (20, 56), (26, 54), (50, 60), (18, 56), (28, 54), (26, 60), (18, 52), (22, 60), (22, 48), (30, 52), (50, 24), (58, 52), (26, 48), (28, 48), (30, 56), (22, 24), (16, 62), (18, 60), (26, 52), (22, 56), (30, 48)]
def r1sG : List Nat := [0x32, 0x1c, 0x10, 0x1e, 0x10, 0x16, 0x3a, 0x14, 0x1c, 0x1a, 0x3a, 0x32, 0x12, 0x14, 0x10, 0x16, 0x14, 0x10, 0x1c, 0x32, 0x1a, 0x3a, 0x1c, 0x14, 0x16, 0x3a, 0x1a, 0x12, 0x32, 0x32, 0x12, 0x1e, 0x14, 0x1c, 0x1e, 0x3a, 0x3a, 0x1e, 0x14, 0x10, 0x12, 0x10, 0x14, 0x1a, 0x32, 0x12, 0x1c, 0x1a, 0x12, 0x16, 0x16, 0x1e, 0x32, 0x3a, 0x1a, 0x1c, 0x1e, 0x16, 0x10, 0x12, 0x1a, 0x16, 0x1e]
def r2sG : List Nat := [0x36, 0x3c, 0x30, 0x3e, 0x18, 0x36, 0x3e, 0x34, 0x18, 0x18, 0x38, 0x30, 0x36, 0x3c, 0x34, 0x3e, 0x36, 0x38, 0x3e, 0x3e, 0x3e, 0x36, 0x38, 0x18, 0x34, 0x3c, 0x38, 0x18, 0x38, 0x34, 0x30, 0x36, 0x30, 0x34, 0x3c, 0x18, 0x30, 0x18, 0x3e, 0x3c, 0x3e, 0x36, 0x38, 0x36, 0x3c, 0x38, 0x36, 0x3c, 0x34, 0x3c, 0x30, 0x34, 0x18, 0x34, 0x30, 0x30, 0x38, 0x18, 0x3e, 0x3c, 0x34, 0x38, 0x30]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x1a1a1a181818, 0x1c1c1c181818, 0x1e1e1e181818]
def goalM : Nat := goal_210 &&& dom_210
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc798e6f7
  | 4, 0 => 0xe22452bec3aa9a58b3ba564492b007fb
  | 5, 0 => 0x80435481
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x87514
  | 4, 0 => 0x87424876547540487534
  | 5, 0 => 0x87544
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5555000000000000aa000000aa00000151500001515000028280000282800004444000044440000222200002222000014140000141400000808000008080000000000055550000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x30101832280c41a3d1907d0ce80e95effff5fffff6ffaf1c72233c0e2d0d57b7fb93cff389e6909008d86018ec32c71c6ee61f8e9795420001400001200a7fcfefe7cdd7f3be
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7defffd7f77ffcef5e256bd83dbd4eb470af6f1a8cf7c3ace15ede3519ef87584004b40803d9069f7ff697eff84df2d8f5090e573083c531ea121cae61078a0210002808800310
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 9 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 0 = true)
def wireS (i : Nat) := if i < 9 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 9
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
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def CN : Nat → Nat
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe513e32d4b46e2097776742804354810f500237
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_190 roots_190 4 s ws hint
  | 1 => checkCutEntry dom_205 roots_205 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_210 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_190 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_205 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_210 goalM u ys) : RunD dom_210 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_210 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
def RootG (s : Nat) := ((roots_210.map (· &&& dom_210)).sublists.all
  (rootCheck dom_210 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_210 roots_210 goal_210 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_210

theorem low_210 : Lower dom_210 roots_210 goal_210 6 := S_210.noCircuit

def dom_212 : Nat := 0x55555555
def goal_212 : Nat := 0x1000155
def roots_212 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_212 : Lower dom_212 roots_212 goal_212 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 8, 10)] (by decide +kernel) (by decide +kernel) low_59

def dom_215 : Nat := 0x5555555500000000
def goal_215 : Nat := 0x5151010100000000
def roots_215 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_215
def pairsG : List (Nat × Nat) := [(44, 60), (50, 54), (46, 62), (38, 54), (36, 52), (58, 62), (34, 32), (36, 32), (58, 56), (44, 40), (50, 48), (42, 40), (36, 60), (34, 54), (38, 62), (36, 54), (44, 62), (50, 62), (42, 62), (58, 54), (38, 52), (44, 56), (58, 60), (42, 56), (50, 56), (46, 54), (50, 52), (34, 48), (36, 40), (44, 52), (46, 60), (36, 48), (34, 40), (50, 32), (42, 32), (44, 32), (46, 40), (58, 48), (38, 32), (58, 40), (36, 62), (34, 62), (42, 54), (36, 56), (42, 60), (44, 54), (50, 60), (34, 56), (34, 52), (38, 60), (46, 52), (38, 48), (38, 40), (58, 52), (42, 48), (44, 48), (50, 40), (46, 56), (58, 32), (46, 32), (34, 60), (42, 52), (38, 56), (46, 48)]
def r1sG : List Nat := [0x2c, 0x32, 0x2e, 0x26, 0x24, 0x3a, 0x22, 0x24, 0x3a, 0x2c, 0x32, 0x2a, 0x24, 0x22, 0x26, 0x24, 0x2c, 0x32, 0x2a, 0x3a, 0x26, 0x2c, 0x3a, 0x2a, 0x32, 0x2e, 0x32, 0x22, 0x24, 0x2c, 0x2e, 0x24, 0x22, 0x32, 0x2a, 0x2c, 0x2e, 0x3a, 0x26, 0x3a, 0x24, 0x22, 0x2a, 0x24, 0x2a, 0x2c, 0x32, 0x22, 0x22, 0x26, 0x2e, 0x26, 0x26, 0x3a, 0x2a, 0x2c, 0x32, 0x2e, 0x3a, 0x2e, 0x22, 0x2a, 0x26, 0x2e]
def r2sG : List Nat := [0x3c, 0x36, 0x3e, 0x36, 0x34, 0x3e, 0x20, 0x20, 0x38, 0x28, 0x30, 0x28, 0x3c, 0x36, 0x3e, 0x36, 0x3e, 0x3e, 0x3e, 0x36, 0x34, 0x38, 0x3c, 0x38, 0x38, 0x36, 0x34, 0x30, 0x28, 0x34, 0x3c, 0x30, 0x28, 0x20, 0x20, 0x20, 0x28, 0x30, 0x20, 0x28, 0x3e, 0x3e, 0x36, 0x38, 0x3c, 0x36, 0x3c, 0x38, 0x34, 0x3c, 0x34, 0x30, 0x28, 0x34, 0x30, 0x30, 0x28, 0x38, 0x20, 0x20, 0x3c, 0x34, 0x38, 0x30]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x222222202020, 0x242424202020, 0x262626202020]
def goalM : Nat := goal_215 &&& dom_215
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7bdb2da4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x155540000000000028282828000000001111111100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x52040a2054a0522ca9e2958f231d29d00802908b0219291
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf2efff20effff53f30277700665ff03fffffd8fffdf01fd1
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
  | 3, 0 => 0xd604c87
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_174 roots_174 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_215 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_174 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_215 goalM u ys) : RunD dom_215 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_215 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_215.map (· &&& dom_215)).sublists.all
  (rootCheck dom_215 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_215 roots_215 goal_215 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_215

theorem low_215 : Lower dom_215 roots_215 goal_215 4 := S_215.noCircuit

def dom_216 : Nat := 0x5555555555555555
def goal_216 : Nat := 0x5151010101000155
def roots_216 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_216
def pairsG : List (Nat × Nat) := [(44, 60), (50, 54), (28, 60), (16, 48), (46, 62), (30, 62), (38, 54), (16, 24), (22, 54), (36, 52), (58, 62), (20, 52), (28, 24), (34, 32), (10, 2), (18, 2), (34, 2), (36, 32), (26, 24), (58, 56), (20, 4), (12, 4), (36, 4), (12, 8), (44, 40), (50, 48), (38, 6), (14, 6), (16, 0), (22, 6), (10, 8), (42, 40), (36, 60), (34, 54), (12, 60), (18, 54), (20, 60), (38, 62), (36, 54), (16, 52), (22, 62), (20, 54), (14, 62), (16, 56), (44, 62), (28, 62), (50, 62), (42, 62), (26, 62), (58, 54), (36, 6), (38, 52), (16, 4), (28, 56), (12, 6), (12, 24), (44, 56), (20, 24), (16, 8), (20, 6), (22, 52), (34, 6), (58, 60), (26, 56), (10, 6), (10, 24), (42, 56), (18, 24), (50, 56), (18, 6), (16, 2), (46, 54), (50, 52), (12, 40), (18, 48), (30, 54), (34, 48), (36, 40), (44, 52), (46, 60), (16, 32), (20, 48), (10, 40), (36, 48), (28, 52), (34, 40), (30, 60), (34, 0), (18, 0), (50, 32), (10, 0), (42, 32), (22, 4), (26, 2), (14, 4), (36, 0), (58, 24), (42, 2), (20, 0), (12, 0), (44, 32), (14, 8), (46, 40), (50, 2), (38, 4), (28, 4), (44, 8), (28, 8), (44, 4), (58, 48), (38, 32), (14, 2), (46, 6), (22, 2), (42, 8), (38, 2), (26, 8), (58, 40), (30, 6), (30, 24), (36, 62), (20, 62), (16, 60), (12, 62), (34, 62), (18, 62), (16, 54), (10, 62)]
def r1sG : List Nat := [0x2c, 0x32, 0x1c, 0x10, 0x2e, 0x1e, 0x26, 0x10, 0x16, 0x24, 0x3a, 0x14, 0x1c, 0x22, 0xa, 0x12, 0x22, 0x24, 0x1a, 0x3a, 0x14, 0xc, 0x24, 0xc, 0x2c, 0x32, 0x26, 0xe, 0x10, 0x16, 0xa, 0x2a, 0x24, 0x22, 0xc, 0x12, 0x14, 0x26, 0x24, 0x10, 0x16, 0x14, 0xe, 0x10, 0x2c, 0x1c, 0x32, 0x2a, 0x1a, 0x3a, 0x24, 0x26, 0x10, 0x1c, 0xc, 0xc, 0x2c, 0x14, 0x10, 0x14, 0x16, 0x22, 0x3a, 0x1a, 0xa, 0xa, 0x2a, 0x12, 0x32, 0x12, 0x10, 0x2e, 0x32, 0xc, 0x12, 0x1e, 0x22, 0x24, 0x2c, 0x2e, 0x10, 0x14, 0xa, 0x24, 0x1c, 0x22, 0x1e, 0x22, 0x12, 0x32, 0xa, 0x2a, 0x16, 0x1a, 0xe, 0x24, 0x3a, 0x2a, 0x14, 0xc, 0x2c, 0xe, 0x2e, 0x32, 0x26, 0x1c, 0x2c, 0x1c, 0x2c, 0x3a, 0x26, 0xe, 0x2e, 0x16, 0x2a, 0x26, 0x1a, 0x3a, 0x1e, 0x1e, 0x24, 0x14, 0x10, 0xc, 0x22, 0x12, 0x10, 0xa]
def r2sG : List Nat := [0x3c, 0x36, 0x3c, 0x30, 0x3e, 0x3e, 0x36, 0x18, 0x36, 0x34, 0x3e, 0x34, 0x18, 0x20, 0x2, 0x2, 0x2, 0x20, 0x18, 0x38, 0x4, 0x4, 0x4, 0x8, 0x28, 0x30, 0x6, 0x6, 0x0, 0x6, 0x8, 0x28, 0x3c, 0x36, 0x3c, 0x36, 0x3c, 0x3e, 0x36, 0x34, 0x3e, 0x36, 0x3e, 0x38, 0x3e, 0x3e, 0x3e, 0x3e, 0x3e, 0x36, 0x6, 0x34, 0x4, 0x38, 0x6, 0x18, 0x38, 0x18, 0x8, 0x6, 0x34, 0x6, 0x3c, 0x38, 0x6, 0x18, 0x38, 0x18, 0x38, 0x6, 0x2, 0x36, 0x34, 0x28, 0x30, 0x36, 0x30, 0x28, 0x34, 0x3c, 0x20, 0x30, 0x28, 0x30, 0x34, 0x28, 0x3c, 0x0, 0x0, 0x20, 0x0, 0x20, 0x4, 0x2, 0x4, 0x0, 0x18, 0x2, 0x0, 0x0, 0x20, 0x8, 0x28, 0x2, 0x4, 0x4, 0x8, 0x8, 0x4, 0x30, 0x20, 0x2, 0x6, 0x2, 0x8, 0x2, 0x8, 0x28, 0x6, 0x18, 0x3e, 0x3e, 0x3c, 0x3e, 0x3e, 0x3e, 0x36, 0x3e]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xa0a0a000000, 0xc0c0c000000, 0xe0e0e000000]
def goalM : Nat := goal_216 &&& dom_216
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | 4 => 20
  | 5 => 215
  | 6 => 233
  | 7 => 84
  | 8 => 14
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x26bc5694
  | 3, 0 => 0xc0517e96
  | 4, 0 => 0xfabf451ded033746de0a718bd535c5ded10ac793cb3c7a0ec1fec361bd34f6b1b52d586c97ab77728bcfc0a18bcb45b47e1487ff52019d4b3d6c7b4c3b5a81332495ab281904e5300f37f23a034cda43
  | 5, 0 => 0x4c9023754c8d48224bf3c5e74befac0b49f5e4ef4752349c470dcca543ff632343fa19ee43812f194328b8453fbbdd2d3cd967923c1efb5e3b23d5cf3accf2e93a2673fc3858f3ab3801323b3627a25f35135d3531f9a7632fc6967b2fbd0ab62e6e5bd82b57ddc528e20125232e03f620a7e1cc209ab0181fe831331fd136ee1f8ccef71e709aaf1dc29c121cc77cb11be0eb3f1b267278187648451801e76f17e96f0a1659ca751501725414f0a7d213fa1ffd13e61ef713739627136e2e79134eca51125b162d1144d951104b8ae5102364ad0e71fb090d5db5df0c6f15240b5889d109c7e630059e69d9047dcee80457dbc503f06d6e0231009f0088c537
  | 5, 1 => 0x8eadccb38e21f6e78da8f3238bc67a758b23d19d89c21cda88d8b71d85c71601840c9e818352324d830e98a18120e10180abd626808f14d0808b10df7f6ced617eadd6de7cfa177b78ae243b7818a62976511c67758b80a77529b57c74e3aded74cd662c74b1d38574980b0d7437c08773a55361729daba16f93f1646f6a82fb6dde5fa16b9448ec6abbbc0d67cde70767cc504665278ae0646cd3ed60aae145603e1a9d5fe63e815f1ca5f95de155165d727f9f5d171d635c945ae35b58f14b5a97a6d259b6a861596b39ab5872c70b568997ae55cafecf55447025553ddd7b5497ab2552ac28f452a2bb05524758c950b795355097a87b4e05c0004d2b423f
  | 5, 2 => 0xe3d9d6f5e305361de213345be15cca0fdde8c283dc90220cdc0300b8dc003f03daff45f8d9df3d51d8b6e8e7d87dd860d863711fd6d8c10fd5566553d2b02be0d0e7ac9dcf7676cdcdce3b65ccde276bccc60961cbb5d301cb9c3d7dcb945d3aca951ecbc7e8abafc637b0a4c634ec4cc5a9d392c29e94adc0cbc5ebc082559ebfc4f37bbce45c6cbb7ba949ba91412cb68d878eb646cb17b55e9a79b3f0d7ecb3661539b31c3881b1fee3fcb12fa1cdb1013b2cb0d87ea7af58aa89af242fe9ab08827eaa6805d7a96e880aa844bc26a65fdd33a618940fa4002baba05198d29fa000479e7f44f69be6fdc599c8665f99c676fb95fd157795c81cf394f5daed
  | 5, 3 => 0xfe4ee70cfd9c7bfafd0c0ca9fc3afcbdfb1130d9f83289ddf81b8f98f7d727a1f5727a56f2c19bbef2596c29f035a8c2efe280b0eea6a738ed3b007ceb1a79b2e98f31fbe98c6da3e90154e9e819244be5cf0a92e5bbbe73e45b51a8
  | 6, 0 => 0x4abfb8b04aaf115749ec6df049934b7c4963b7ea468a16b844da618a4240cc8641566469404b92553ef197943e7f5cad3df499fa3dbea2ca3d97c77c3a63af4237c0969b361dcdc635bb09f73573c0d334554e8333126f613033ab472f09df632e981e932e91917f2dfa288c2bac0364289b2c2327579000270189fa2427b357240cdadb23329561232a63f222599ba0208b9a381b5b99cd1b21a7391a7efe611957eebd18b07ba817f4878516a92e181608fb7413eb7c0713c75b770f9dda5a0f8642b40e9b23420e937c870de0b70e0d281b5c0ad1c1be0a527e2b09f4e64209d3bbde07e6043e0770aea40488738c042892f0040d004903bf3ab8014bd358
  | 6, 1 => 0x917acc2e9117a168908d096d902cee9a8fe3f1fb8ec57fab8d69e1d48d1122968cbac6908c638d168a7bdc4f8a7745e988a4f029879e337986c9817e85c73d86854b183981b498ed8142f5cf7f6277307e8f491f76b18b2275c07beb73061c2771df9cef71489c5c70d2161c6f45ce906ee9d6696e3ccfd56d93bade6d43ef476beb4ed06b5e2d7c690c0bbf6877474468212a0e67654f0f654d6ed263456da862f1f5e062c09cc36150d9e96119190461162421605b1fb16042d9615efef69c5ec09a195a8f29a357accfda57548e22563b9a0a55c70e0f54ee24e454935ea253ffa31553a34aa8530cb3b452a97bb7527af63e525980774ef41ebe4cfa0f89
  | 6, 2 => 0xd427ed6bd35546b2d2b37076cf01ead2ce5bb87ccdb73d06cb9613ddca5bb5d2c7b4206fc67464f6c5aacc6ec4f23abbc4e1510ac4b9bd37c4b4f8bdc486baeac39e8acfc2e7786cc1e8f90cbfa1e1f6bec65578bcecc59cbc40f9adbbd88072bb593cdfbab30a89ba88e31cb8054d0bb5d450bfb51f892ab3f747c6b37085e6b3273f64b21d0102b01df985b013591eaf5460fdac804279ab048c25a8a24490a8480370a6c60f6aa6ad5470a6965a2ba651f234a5b4f739a487bf4fa45c9f18a38c9feea31ce39fa2cec2eba2a60e7ca2906c309ff158829cb8e2a39bc695919bb5cb0f9ba183aa9ab1e96e99954445992312f49920396a97ec3aa093d3a2d6
  | 6, 3 => 0xff79bfb4ff405846fd2c3062fd163fa4fbeed8b9fbb5d00bfaef75b0fa6a769ef74144bcf72913cbf7277d0af39e7ad1f25c6bc8eefb58aeee917383ec45beb6ebef87a7ea9ac4f6ea74c342e9ab2abae7da12fce7cdf3cfe69d64ebe69ac24ce65915d7e5262b93e4990a3fe3014bcce130f235df37ea48df262fe6dd8ff7cedb5cce62db4ad8cfdb262d3cd85e4eb4d81737ecd7a5626dd75ccbb8d4445985d4351547
  | 7, 0 => 0xb6cb362eb28590b6ae1cb33da9f7b89ea25f397a9eb9aac29d6e515597a135e5964b65f19560467f91ff33658e9b850a81b7988c7deca0477b62296b7734fd5d72b13d5d725c78906e93170c6d62882869c66f0967f6157265eb532362a5bcad61eb50795f2371f15edc5b295e5d17965d844b105afa38845520dbb95242a5305120d90f4f6fd5cb4e0866dc4b4bde274667053341782dc63eca70483ea55e613db5c4253be4ac673a5fb8e93330c95131c95a622f6767cd2d8b32a72b21c2552a7fdd4329e206dc29186e54284ef2f027476764226651e7205a67821fe836311e20ac6f19b565d918c456a216f211d7158aa2e80c0fe67606279a6d035efa68
  | 7, 1 => 0xff0f2590f7d27408f7973959f501f312efd12efcec12920fe7de3c41e707fc9ee5223ad3e2d01916da1f2d08d9d1d6f1d0b1912dc710b592c62e3ea9c483c607c3b07b47be85b9d8bb1a71c0b9d7929e
  | 8, 0 => 0xf9219bcde96adfeab9f5ec8eb88e7d9fa92b7524a4e5cfaca213004792d509b385d3f3cd7d2307bf69953c534a759e841a38d81402274ca8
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
  | 2, 0 => 0x1da42
  | 3, 0 => 0x141dac3
  | 4, 0 => 0xc6f558a4c70198a4b9013004c6ac98a4b9420274c6ed58a4d33109a4c7760254a139dab4c7420334cf4202b4c7415954c7012864b905300480ac5004c741fab4
  | 4, 1 => 0xa0ac9804a1055804a1014084a0ed5804
  | 5, 0 => 0xa1012880ab72540602971dc3e7052e3a131e305d18ee404ab42621380171d099012ae360805085b94181300b8e039602971dc807052e380ad08a58470b8a10b4182b4401684980c042e3a0c09885
  | 5, 1 => 0xc771e2d14a031d076ad2e30423c52c2604c5085c7316a114b76e42809568404a4842e9c74202b5d17212526b8eeb04a8571c0602842e3b8c508a5b96683860b8ee507ec171d080d55ae3a13109a5
  | 5, 2 => 0xc74202b00b8e840382171dc78c052dc42705005c77202514b7284980ad71d0407042dca1058805b94272d40b8d09c142171d099016ae3b941b305c6c0f8a10b8ee504a4d71dc427452dc80c05005
  | 5, 3 => 0xb90959314b71826420171dca0c0aae3a131bb05c54214056b42039600171d078e56ae3a07ce085018e82b2697282138456e50807002dca0c13a15b90929314b8ee505a4d71dc426852dcb341bb05
  | 5, 4 => 0xb90a03314b728406035684c5a840280c70158a4d37282134b8d9b04229684c608802e3bb0180a58500e0a10b418ab420171d0427442e3a0f16885c74203b56b8ee405a2973dca10182e3a0c15a25
  | 5, 5 => 0xc74109a10b8eea1382971d078c042e3a1012885c6c108a0cb7284a809571dc80d052e360ad00a5847ce0a10b0a02510197442809442e9c7320305b94109d00b7283c5a0171d080e52ae5a1318215
  | 5, 6 => 0xb8c532100b7182214016e50426802e3a101cad5c6b508a10b7283c60016e44427052e360acf8a5c7420300cb8e840562971dca0b4a2e9c73109c5c771bb014b728404a0168424a4c42e3b94109b5
  | 5, 7 => 0xb94273b60b728405a0171d09870bae3bd4109c5c74109c0cb728d060896130462842dd60845005850128a10b8e8405a2172dc608452dc5a845005b9425405ab8e84c76c16e50970182dc870a0255
  | 5, 8 => 0xc74203008b8ee5342696e5980c052e3b8ed80a5c741bb010b8e84c604d684c628402dca088e005c70a02b14b8e84c608971d062ad0adca0b4f80560ad08a00a02840560131dc60990adcb3418135
  | 5, 9 => 0xb96509c14b8ebcc5a8563b0422842e3990180a5c7756a114b7201c242971dc385c52dc850128658501a0a10b6e1404a2171cc608052dca0dd8005b90909e38b7284980a96e5a608452e360950865
  | 5, 10 => 0xc73109c14b724c0602971dc604c52dc60845095b96684038b718a1140171dca0ece2dc608480a5b9420301cb8ee314c8571cc607c52e3b8c110a580c090a10b09bb01421745c809492c060284055
  | 5, 11 => 0xa100e080ab8e84e80ad6d50608442dca10a0335c74264038b8e833608571dda10182a138485085c741db010b7284060256e5080c402dca3418a15d38ee404aa84e0a101571d09880e2dcb54109c5
  | 5, 12 => 0xc74263c5ab7202b242971dc5c8452e3bb4109c5b94109c12b728315a8571dca684e2e3a1318a1598c108a00b8e84c3e7171dca088e2d080709085c740e1710b7283b60016e404a4852dcb3420295
  | 5, 13 => 0x14182120216e5082c002e3b880e0a5b9668404ab8ee50769571d09884ead099018005
  | 6, 0 => 0x1723b0422961304a845086b942130421db1d060b50886a1099304221805085012885bb098211421b1dca13909c60196e506085405ca0b50805017214068296e509b0909c6b9421406019ae50850158a6017283044016e51a0c10806
  | 6, 1 => 0xc7728406ac1805cb2c108a5c7628304221a84242704016014182b4201745c8501ab06bd728424271ae508484e066c7427304221ae5060b50806c1721213829805c84dd80a5c7426304201a84d84c10886c772c504271805084c11885
  | 6, 2 => 0x17213a6029405cb5418215b9421376021ae5099098136018e63042296130422840360172cd080c14063b941db05b9423b04221ae426884e0a6b9628304201b05cb5418216d38ee5080c1b04260845086b9528424a85ae509cc10806
  | 6, 3 => 0xc7728406001b0508484e086b9321406029b1dca0c108b601421376021405cb34109c5c772821386180508ec10885018e84c80c16e4280d580a6d38ee504271ae426095086684d18211421b1dc60845006cd8e84c6085ae5085018046
  | 6, 4 => 0xc772c505a85b15ca10a0306018e84c42716e59a0c109c6017284980c14063bb418215c77284e5a858063b9418135b94213a6029805ca0c10895b9098211405b263b8c108a601728314201405ca0c10905b94244560858063b9418225
  | 6, 5 => 0xb9421336085aedca10a0306018ee40602971d098c109c6d172842604dae5084c108c6cd8ee304229ae5062c10806d38ee304a85ac508484e086c77284076c1ae424270c0a6c7728213801b463b9420306b9321213829805ca50909c5
  | 6, 6 => 0xc7728406029aedca10909c6018ee505e854063b884e0a5bd728426085b463b94109c6c7728346085a84280d580860142630420170dc84c108a60172130262971dca084e1a6b9668305285805c90c108a5c7427305685ae50990a01c6
  | 6, 7 => 0xb96a84d6085aed084c10886018e84072c171dc6084e0a6b9421302621806360845085bf426426085ae5084c098a6c772ad060858063b94201c5b9424304229ae509301ab06cd8ee504271b1dcaf416a16b9668304a85a84260844016
  | 6, 8 => 0x1421302621613042284066b9421406aad8063a1316a15d38e8305685b45ca10a01c6b94264280958063a1018085018ee50628571dca084e0a6d18ee304a85805c60845005b90a0396029805ca12a0305c7426304a85a8424270c086
  | 6, 9 => 0x1a2e4280954063a084e085a10a0301019ae5085018166d1421406021b1dca0c58216c7418211421805c8500e0a5c7728304261ae424270c8a6018ee504275405ca1018005018ee5078b56edc84c12a160172830423d6e4280c05086
  | 6, 10 => 0x1728424a4d71d06084e086018ee50426971dc609508a6018ee5078c1405ca084e005d1726c260858063b9420255c776e304229ae4242705086a109821101d804280c05085b9418211401afdc84c108a6b9421407cc1b1d098c16a16
  | 6, 11 => 0xb9426476085805ca1095935c77283042698063bac108a5010909c14216e506084e006b9423c660858063b8b508a5b9421403821a84242704066d1421213821b1dca1358216b9421403829a84268c10886c74182b4201ae426084c0a6
  | 6, 12 => 0xb9099b04229aedc850180a6018d82b42296e4d84c108a600031d080ad213042705086c772b50608580508500e085b9426426ec1b1dc60b508a6c782e304229805c850128a501a71cc60854063b94202d5a10a0301421ae5484c108a6
  | 6, 13 => 0xb9421404a21ae4260845066c77284e80c1b1d060950886c771a3042298063a0c10865b9421304209ae508501ca56a10909c1421a1304a844066d1098254221afd084c108860172140562971dc9cc108a6c77282d4229a84280c04046
  | 6, 14 => 0x31dca13d8216c74182b4229ae5060950806018e82d4221405ca11109c5c782e504271aedc8484e0a6018ee506ec168426084c086
  | 7, 0 => 0xd1728426084e380a10982110198068a10982110c02e50850180a6b94264260950b80017212138294000b94182100a02e508501cb06017213042284300d1728424271805ca109a3042c031dca0c109c600031d060844280017214060294000c77282138a0345ca10a0306
  | 7, 1 => 0x31dca0b50adca1098213829c05084c108a10c02e5084c10986018ee5060950b00b94212138218000a10a03010a02e508484e0a601a2e4260950b00bf728426085ae5084c108a10e02e426084e0a600021304228428001728428071405ca10909c32c02e5085018086
  | 7, 2 => 0xd182e5084c10b80b90982b42298000b94214056a031dca139821600031d060ad0a80b9426c26085805084c109c10c02e42609508a6018ee5060b50b00c782e5060858000b9421404aa02edc84c108a6c17284d84c10b80b95284260858000a10909c10b728426084e087
  | 7, 3 => 0x172c508484e35cb1421304221c060a10982110c0005cb341821501a71dca0c10b00c17284242718000b94213760b82e5084c108a70002e508ec10a80a1098254221805c84d182114d7284260ad08a7b9421304a844380b94213042198060b90982114c031dcb1418216
  | 7, 4 => 0x31dca1018280cd8ee506085805ca10909c30c02e50990909c60176e5084c10b00018ee3042294068c77283042c02e5084c10816017284c85018300b9421406ac18058a10982110c031dca0c10806017264260845300017284274c14000c74263042a0284260844036
  | 7, 5 => 0x18ee506084535ca1321304271c000b94213026a0005ca1218215
  | 8, 0 => 0xb9421305685ae5084c12a16b9421304271805084c10885017284242716e5084c10886b9421304229805ca10a030501721304229745ca1098216018ee5060856e5099098216b9628426085b05ca1098216
  | 9, 0 => 0x5ca1098215
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00aa00aa00040154000401540008000802a802a80005555050555550000aaaa00aaaaaa0001555400015554000002a802a802a800000005555555500000000aaaaa0a0000000015554000000000002a802a80000000005454545400000000a0a0a0a000000000141555540000000028282828000000000550055
  | 1 => 0x22222222222222221415555400015554282828282aa82aa85050505050505050a0a0a0a0a0a0a001414141414001400282828280000000050500000505000008080808080808080405555404055554080808080aa80aa8101010101110111020202020202020201540154015401540280028002a802a8005005500050055
  | 2 => 0xa0a0a0a0a0a0a00141414141400141428282828280028005050505000550055a0a0a0a00000000141414001414140028282800280028005050000055505500a0a00000a0aa00ab4140000141540002828000028280000505000000055000088888888a8a8a8a911111111115511562222222222222224444444444004400
  | 3 => 0xa8a8a8a8a8a8a8015151515151500002a2a2a2a2a282a285454545454445444a8a8a8a8a800a8015151515111111112a2a2a2a000000005454544454445444a8a88888a8a888895151111150011002a2a00002a2a00005050555550505555a0a0aaaa0000aaab41414141555541428282828282aa82ad050505050505050
  | 4 => 0xaaaa0000aaa000015554000154000002aaa8000282800005555000000000000aaa8aaa8aaa8aa015551555154015402aaa2a802aaa2a805550555055005500aaa0aa00aaa0aa015541540000000002aa800002a8000005505550555005500aa00aaaaaa00aaab5401540154015402a2a2a2a2a2aaa2ad454545454545454
  | 5 => 0xaaaaaaaaa0a000015555555414140002aaaaaaa80002aaad555555500000000aaaaaa00aaaaaa015555540155415402aaaaa802a802a805555505055555050aaaaa0a0aaaaa0015555414155414142aaaa8282a8028005555505050505050aaaa0a0aaaaa0a015554141555540002aaa80002aaa802ad555000055550000
  | 6 => 0x2aaaaaaaaaaaaa805555555555550000aaaaaaaaaaa8aa015555555555415542aaaaaaaaaa82a805555555555005555aaaaaaaaaa00aa015555555551500002aaaaaaaa8282aaad555555550505050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7602008413a315783e104b9a3211a98a5508410080a93040241c08e3144322c866020004110304681e100b9830108988fd1dd57aedadf6efa5dd9cefdde7e2d9ff0fd57eddaff6ef3fdc9ffffdf3ebd9990dd57accacf28721cc9467cde36251770a410491ab34683e1c0bfb3453abc8eed28a2c75570e6b9ef12f9c78b4d9ac6ed28a2c71530e689ef12f9c38b499ac66d20a0431530c689e312b98301499ac88d08a2864540a0380e1240448a45024aad28a2c75560e2b9ae1271c68b4d9240ac28a2c50520a001ae0271428b01924ec1080286505066b84d10c8c58a4c088e41000002505046b841108885004c08866020004110304681e100b9830108988
  | 1 => 0x4f001e1c801b62400ff43ad511f21a8d992df5fbceacf39761ced467cfeb6653f63620873fa7157ffe13cb9af21ded8af43420832fa5157fe413c88ad20de48af43420832fa5157fe413c88ad20de48a903420832ea41117e003c002c20d6402102420830aa011146002c002820924026430208123010578c4134888120c848ab03420832fa4153fe003c00ac20de402dd0dd57accadf2c725dc9ce7dde362d966020004110304681e100b983010898846000004000300400e100a901010088844000000000100400410088010000088770a418493ab35783e1c4bfb3653abca670a4104910b24681e1c0bf934528bc87508418083a93578241c48eb1643a2ca
  | 2 => 0xbcbdf7cd05aea801bec37752df21b7509c9df78c058ea8001ec34650de2127509c9df78c058ea8001ec34650de21275670b5554910be4e81f1c1bf935528bd9010955508008e080010c1061054202510ac39e7c5052ca801be0371429b0193508c19e784050ca8001e0340409a010358ad28a2c74560a039ae1271468b4592466c20a0411530c681e302b98301099ac66c20a0411530c681e302b98301099ac02c20a04105208001a2023102010192466020004110304681e100b9830108988baffebef7ff69fbffaebe73eeebdfd76f6ffe1e77fe79dfffe1bcfbafe1dedfab0ffe1e37fe49dbff00bc52aee0de57290fde1e36ee49997e00bc422ce0d6472
  | 3 => 0xbbfffffffffeffbffbeff77fefffff7733ff7fd7bbfafdbcfb2ff37ba75fbf779bfffffffefefb97fbeff777efff7f77b9fffffbfffcffbff1eff56fefeff77799fdfffbeefcfb97e1eff467cfef7677b1fff5f3ffecfdbff10fd56bef4fe773112d75d38aa8f194610ed063874b2653b8fffffb7ff4dfbff1ebf52eefadf577b2ffebe77ff69dbffa2be73aee1dfd7690fdebe36ef49997e02be422ce0d747622f22a8533520d38da236318221c9d269bcfdf7edcfefa873becb777edf37b75990dd57accacf28721cc9467cde362516fdbdf7cf15beee89ffd3ffd3df69bfd6fcbdf7cd15beee81ffc3ffd3df29bfd0bcbdf7cd05aea801bec37752df21b75
  | 4 => 0x2f22a8532520910da236310221c1d2600f02a8122500910c0236000020c142602e22a85125209105a22631022181d2600202081020001104002400002080402bbfffffffffeffbffbeff77fefffff7799fdfffbeefcfb97e1eff467cfef7677aaf7beff7f56cfbfdbe3f71cebbcdd3789fdff7bec5cea87c1efb465cdee56758af7be7f7c56ca87dbe3b714e9bc5d35002534530800c084410290008108041100f02a0120500800c0232000000c142498f5befb6ef4db97e1e3f406cbad743799fdff7becfcfa87e1efb467cdef767588f5be7b6c54ca87c1e3b404c9ac5435ffffffffffffffffffffffffffffffffbbfffffffffeffbffbeff77fefffff77
  | 5 => 0x13ef7fd79afaf9947b2ef373a75b3f77753d75d3aba9f5fce51fd8eb974fa6db992df5fbceacf39761ced467cfeb6653112d75d38aa8f194610ed063874b2653eef7beff7f57cfffdff3ff9cfbbcddbf8af7beff7e56cb97dbe3f714ebbc5d3788f5befb6e54cb97c1e3f404cbac54376ffbfffdf35beff8dfff7ffd3ffe9fff6ffbfffdf35beff8dfff7ffd3ffe9fff0bfbfffdf25aeb90dbef77752ffe1f7709f9fff9e258eb90c1ef74650fee16770bebfffdd25aeb905bee77752ffa1f77f6f62a873ff71d7ffe33eb9af21dfdae76f62a873bf31d7cfe33eb9ab21dbdae66f22a8533530d78de336b98321c9dae66f22a8533530d78de336b98321c9dae
  | 6 => 0xffffffffffffffffffffffffffffffff77ff7fd7bbfbfdfcff3ffbfbb75fbfffbbfffffffffeffbffbeff77fefffff779bfffffffefefb97fbeff777efff7f779bfffffffefefb97fbeff777efff7f7799fdfffbeefcfb97e1eff467cfef767799fdfffbeefcfb97e1eff467cfef767733ff7fd7bbfafdbcfb2ff37ba75fbf779befffffdefefb977beef777effb7f771befffffdafafb947beef777affb3f77
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4bf39eff8b1461285400003e73e008004bf39eff8b1461285400003e73e008004bf39eff8b1461285400003e73e00800ffdfffffa5226b2ed40000fdf7f080007fdffeffa522612c540000fdf3e000007fdffeffa522612c540000fdf3e000004bd39eff810061285400003c73e00000df9faff580006b2ed400007cf5d08000c113015000002b2ad400002c741080008000010000000a028000000004108000940c210000000a0680000040841080004b938270000061285400002c71c0000041130050000021285400002c70000000df9faff580006b2ed400007cf5d080009e8cafa580004a068000005085d080004b938ef5800061285400003c71c000
  | 1 => 0x4b47f7ddffff71ed7b80895d3fe3a8d007ffffeffaf3675ad740800fffbe00800ffffffffaf367faff40800fffff08800beecffafaf365e87a00800d38ff08800b46c710a2f361e87a00800c38e308800b46c710a2f361e87a00800c38e3088002060500a2f361481200800830a200800802001000a141e83a00800020c1088000a808220000040000000000001c00000ffffffffaf367faff40800fffff08800ffffffffaf367faff40800fffff08800b47f7ddfaf361e87b00800d3fe308800b46c7d8faf361e87a00800d38e3088404bf39eff9b5de1385e02ca3e73eb4a404b938ef59049e1385e02ca3c71cb42004bf39eff8b1461285400003e73e008
  | 2 => 0xff0000000050c980500bf7ff00000f77ff4113005050c9a1785ff7ff2c700f77ff0000000050c980500bf7ff00000f77ff4b938ef5d0c9e1785ff7ff3c71cf77ff0000000050c980500bf7ff00000f77ff0000000050c980500bf7ff00000f77ff0000000050c980500bf7ff00000f77ff940c210050c98a568bf7ff40841ff7ff4b938ef5d0c9e1785ff7ff3c71cf77ff0000000050c980500bf7ff00000f77ff0000000050c980500bf7ff00000f77ff0000000050c980500bf7ff00000f77fb4b9382700008e12857f76a2c71c572fb4b938ef58008e12857f76a3c71c572fb4b8082200008e12847f76a2c01c572fb000000000008800003f76a00000572
  | 3 => 0xff0000000050c980500bf7ff00000f77ff0000000050c980500bf7ff00000f77ff4113005050c9a1785ff7ff2c700f77ff4b80822050c9e1784ff7ff2c01cf77ff0000000050c980500bf7ff00000f77ff4b80822050c9e1784ff7ff2c01cf77ff0000000050c980500bf7ff00000f77ff4b80822050c9e1784ff7ff2c01cf77ff4b80822050c9e1784ff7ff2c01cf77ff0000000050c980500bf7ff00000f77ff0000000050c980500bf7ff00000f77ff7fdffefff5ebe17c5ff7fffdf3ef77ff7fdffefff5ebe17c5ff7fffdf3ef77ffc113015050c9ab7adff7ff2c741ff7ff4b938ef5d0c9e1785ff7ff3c71cf77ff4113005050c9a1785ff7ff2c700f77
  | 4 => 0xff802001005add9ed3abffff020c1fffff802001005add9ed3abffff020c1fffff002000005add94d12bffff02080f7fff002000005add94d12bffff02080f7fffb40c610074eb9ed7abffffc18c1ff7ffb40c610074eb9ed7abffffc18c1ff7ffb40c610074eb9ed7abffffc18c1ff7ffb40c610074eb9ed7abffffc18c1ff7ffb40c610074eb9ed7abffffc18c1ff7ff2000400074eb94d12bffff81080f77ff8000010050c99ed3abffff000c1ff7bfb46c710a6fb61ec7a1fd35c38e34bdbfffdfffffe5a27feff5fd35fdfff4b5bfb40c610064a21ec7a1fd35c18c14b5ff4b938ef5d0c9e1785ff7ff3c71cf77ff4b93827050c9e1785ff7ff2c71cf77
  | 5 => 0xff2060500a7fff94d12bffff830a2f7fffa060510a7fff9ed3abffff830e3fffff7ffffefffffff5fd7ffffffffbef7fff2060500a7fff94d12bffff830a2f7fffb42c61007eff9ed7abffffc38c1fffffb42c61007eff9ed7abffffc38c1fffffb42c61007eff9ed7abffffc38c1fffffc13301505addbffbffffff2e7c1fffff802001005add9ed3abffff020c1fffffc13301505addbffbffffff2e7c1fffff802001005add9ed3abffff020c1fffff413300505addb5f97fffff2e780f7fffb46c710a7fff9ed7abffffc38e3fffffa060510a7fff9ed3abffff830e3fffffcbb38ff5daddfffbffffff3e7ddfffff802001005add9ed3abffff020c1fff
  | 6 => 0xffb46c710a7fff9ed7abffffc38e3fffffa060510a7fff9ed3abffff830e3fffffb46c710a7fff9ed7abffffc38e3ffffff57f715a7fffbfffffffffeffe3fffffb46c710a7fff9ed7abffffc38e3fffffffffffffffffffffffffffffffffffffb46c710a7fff9ed7abffffc38e3fffff2060500a7fff94d12bffff830a2f7fff7ffffefffffff5fd7ffffffffbef7fff6173505a7fffb5f97fffffaf7a2f7f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x288380000014414000000a202000000210300000010810000000840000000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x608000000028420000001420a000000a10400000050818000002840800000142000000009100000000408100000020400000000c210000000610700000030828000001840c000000c2020000005108
  | 2 => 0x248828000012441000000922040000048108000002408280000048404000001c210000000e107000000708280000038410000001c206000000e102000000708080000038400000001a200000000c102
  | 3 => 0x4688180000234400000011820c000008c10500000460800000014440400000a0202000004d10500000268820000013440c000009a204000004d10100000268800000013041400000982020000049107
  | 4 => 0xc0290080005120814000111a400000088c200000042690180002134800000101c400000080d20000004051000000202480000001a220200000d0101000004888080000234420000011a20e000008d105
  | 5 => 0x1a051000000a230814000509a40a000284d20300014261028000a1208140005018400000280820000014031028000a014820000500a40a000244d200000120710000006234814000311840a0001805205
  | 6 => 0x1c489008000e234814000709a40a000384c2050001c249028000e120814000701440a000380a2000001c041000000e018814000700c40200038052080001c029028000e014804000689a400000340e200
  | 7 => 0x242610280012038804000901a4000004806201000240290400012014814000900a402000448c200000222690000011130814000889040a000440e20500022051000001013480c000809a400000400e200
  | 8 => 0x2c6890080016340804000b12240200058512010002c2810080016134804000b09840200058052010002a2810080015130804000a1224020005006201000244890080012134814000909a406000484d200
  | 9 => 0xa246100000510388140028818400001440a205000a20410000050038814002800a402001340e2000009a061010004d030800002681440000134082000009a031028004c014814002600a4020012406205
  | 10 => 0x11a071000008d020800004680a40a002304d20000118051000008c014814002a9a240200154d0201000aa4890080055048804002a81c4020015402201000a86890080054244804002a024402001448c205
  | 11 => 0x12203100800910148040048804400002404d205001202690000090130814004801c40a002400e200001200690000090018814004800a410002400520500120011000008d13480c004689a4000023448205
  | 12 => 0x1a205102800d102880000688104000034402200001a048900800d0018814006800a40a00340022000012a6810080095140804004a898402002501220100122281008009113480c004889a400002440e205
  | 13 => 0xa09a461800504d038c002826818600141340a3000022a2610080115038804008a8144020045406201002282690080114130804008a00c4020035491201001a828900800d4048804006a00c4020034448205
  | 14 => 0xb09a051800584d008c002c0889860a160404d3000b0182698005805130c142c0289060a160140e3050b00a0518285450038c142a2601c60a151300a3050a8900718285448028c142a0909a600142444d300
  | 15 => 0xd1222818086854244c0434281226021a140053010d0980298086454244c04322a02460219058913010c00c4898086006048c04300301c602161448c3000b0a20618005851020c002c26918600161340c300
  | 16 => 0x2c8040918096402038c04b06880a60258244d03012c12202980954d0008c00aa4801a600552300a3002a918011801540e014c14aa0601460055028053052a8100718015408028c0034681226021a244d0301
  | 17 => 0x6a8042698035008134c01328a00c60299350513014c02407180a6012018c05300900a60295340063054a9a0011802544d230c01280881c600940384d3002c82c4898096414244c04b20700a6025900891301
  | 18 => 0xac12201180c640e244c06320501c60319028063018c81402980c604d244c06302612260318130053018c00a48980c544d020c02280489a601140084d3006ca2803180b6055048c05b009122602d50284d300
  | 19 => 0x56491130c06b04880c6035824405301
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 106 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 106 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 106 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 106 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 106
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
  | 4 => 40
  | 5 => 485
  | 6 => 1220
  | 7 => 444
  | 8 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf3434fdaf05f0b62ea39074ce3343d97df37ea48dc0757e3d7af63d0cdae169fbd010f9abb0acd35b1265afbae2d10c4a4ef96039f38b66f9ca33d1b95fd1577847341ce7c73299d78c5bed56da152f267eb862a659c92a464f23bf3623fba015872c70b4f703b6c46e8f36243fa19ee363e0c173445a9f8327046452a6137be2767ed8725422cb421f8fada16e0d71e15e88aa111f291d30ce6c7060b399832
  | 5, 0 => 0x226651e72242eb8021f1bdb82181755a217b983b208b9a38205a6782204fa3f52007e7be1f80ba241eb650b31db97eaf1d4260e11cfbd5111bf967ac1b195d5f1ac1b8c51a32366a195f608818cc3c5f181ae2ed173ed9be16957c1f1615aead158aa2e81515352b148cef091466b936132557f0125fa2981160d9ed10d4f7d2100724040f01c68f0eb4c7e70d6474360d5dd69a0c99170a0c8c393e0c19dc020c0fe6760c096e970bf1b8a00b8a9e190af45d310ad1c1be0acf2def0ac7ecbc0a04ee9409d3bbde08fea9f8081736f4078966e9077ee8780770aea4062d231e06279a6d04c2f1ee0437541e03c1ff1003bf3ab8002c6b9d001f31f6001441ec
  | 5, 1 => 0x45651d2245159fff44ca1918431b7502420c034b42081d5441566469411a1d69408187bf401efe083fc8381c3f928e853f34a3a63eca70483ec3f8693eb03c343d554d6a3d52aacb3cd98e4b3c23bdb63bb4dfbc3b71a4573a965b153a4662f53a2b387639f83629388fb691380820fe37e47060377aeaea36d734a6366a2170361dcdc635dfc97435b297843488709d3485ac4534554e83344ac2c732338dc031eafc0231c95a62305669b130516bfb2f6767cd2f3b12192f09df632d982d302d385c642d1f67872ce947192b77e9d42b77a6662ae35a7a2ad9fd912ad405dc2ac3b1f829c73b3026ef7f3a26c0e81b2456e9e9244db49f242eb14422704773
  | 5, 2 => 0x65ffa8a163a873c563667515633195aa623de89161c986d3614797f2613296fe60e44cf35f822fe95f5c7a9f5edc5b295e8f302e5d9de44c5d8107f65d0943635c3e17f35c16fffd5b58b39258627530583c9b6057accfda57083e7156568acb55c86c9155c70e0f558b0f17554ef7e65520dbb954c491585447cf8a53cb5b2d53241ebe52c717bd528bc0c0527af63e5214491e51e0c07d5120d90f507ff210507d25e44fc1dafd4eef5e0b4ecf27bd4ec88e474d75d5144d50d9b64cfa0f894cab804b4b86c6314b7745a94a65f9f94a44ed944824ebb548211e3048054b4b47ab31a4474778db4746b9a446d750cb462308d8459951f6458aaada4580fdbc
  | 5, 3 => 0x89bd64e1895f03898953440e888d0a9d85de8dd985cabbd58299969b82546784817428858073d5a47fa52c8f7f93a9e67f4aad477f4881177f3fcd517f384fc37e769ca37dd1d49b7c863a017b674bd67acde7a87acb81867abfd51d7928e8dc78f7df877764890f7641147474de46c374c78c0d72c0ea1e720d706271df9cef7162de7f700401176fbddc2c6ec3a3446e93170c6d45e23c6cb2bffb6ca37d236c4b16c66c3b08fc6c32de4a6be901926ba22a0e6a9e3afb69cec4ae69c66f09698c045b6987c48e697a8a2f693d3e7568e22c3168b19d7168692f8467c57dab675963bc670a90946695dca46665e38a66553a8b663afd8466129c016611bf90
  | 5, 4 => 0xafd0b175afb4a14daf099bd0ae2d10c4adc20551ac877f9bac303874ac18a0ceac09a881abf7b415aa7fdf7fa9f7b89ea89722eea7e43f4ea6c78ce1a6ad5470a68324eaa66619f8a651f234a6327146a5eb59e8a5569eb2a54f444ca543b765a3cb0262a2a60e7ca168a4d5a13c8fdea0844db9a01f0cab9e352fb19daedfbe9d6e51559bb61dff9bb5cb0f9ae88cd09a8462d198df3fed976315ba96fcd4b8964b65f196169cb695c2355d95a148a494fb19e594edee9a94bcbbe4948410a5943c6f2e93c35a64930673ec92b8cba9908d096d900fae878ef8a1c58e6a8d9c8e35d1e18e0a407c8dd13ada8da195f98d0c6e518b27532a8b1cff028acda6ee
  | 5, 5 => 0xcfbd0f67cf27fbf6cf01ead2ced88113ce0bdce1cde8225dcdae169fcd0c5399cb8f3c55cb5fb664ca8ce888c9b86999c87cbf2fc8002fe7c3a0d6bcc2df0731c26c9882c21a2bc2c1e8f90cc1cb7309c10de2b8c05c1fcbbf30ff29bef7882ebed42eb9be85b9d8be4e9218bd1df852bc5dc425bc59c06fbbfb1be5bbd88072bbbe22babb372e8ebb1a71c0bafdc9b0ba5fd3f6ba369b62ba0568acb9bc6482b8f8b0fdb88545a7b7b03758b6614430b5f959a4b5ddf14bb5c92273b597799db514f782b4efbc7fb473c8d1b3ed93f6b3db6ad3b33b8c32b3273f64b26dfc59b25fb661b195e2cfb170b017b154279eb1312675b1265afbb0f6880bb0ba6dbf
  | 5, 6 => 0xefcab71def893268ef531be9ef341c5bef184df7eeebde91ee917383ecc0e5f4ec76ee54eb57456feb4ad774eb31f72aeaa56ed7e9030bcee809a3c3e7cdf3cfe7a97030e73ed1cce5f61604e585acc9e45d585fe43be298e3b5fd30e3014bcce2d01916e25c545ce1f6135ae19aae2be0f9cd39dff3dbe7df37ea48ded32aa0decb6830de788e09dd4c9a32dc2911dcd93572a2d8957320d86c78d9d858e9d1d8473dd6d81737ecd78dfe6ed78319c4d75ccbb8d6a43006d6442026d61fb2ded61d103fd583a1aad558bfb0d452f4b5d4232ea7d3a71416d370a388d2c82b3cd2854e5ad2783d06d26674f7d1777823d1431156d0ef85b8d036cfd7cfc5b9d4
  | 5, 7 => 0xff98b13dff18c61cff090a4bfeec8b48fe705cd3fde26910fc9e048afbde6d95fad0b7a0fa9ba954fa7dd292fa315cdcf8ef761ef8d2939ff82fd7b3f7e51c55f7c1dc08f7973959f54f3913f501f312f4d23a84f4cef97af478c27ef35f859cf33c4989f2f80187f2e8e8e5f2cdf824f27f7d4df27a0aebf236cf86f177e262f125bcbcf1169509f0e158bdf00261b2efd12efc
  | 6, 0 => 0xf6555fb0eeed6aa0df8420a0de22c090d448b8c0d232e080ce2ec450c99170a0c8fdf120c84b66c0c4fb0030bde9a8d0bb6278a0b332e2b0b1bcd220b18d8860ad568e90a6374660a35e3eb0a33b1500a05ebab09fb722209e0b102097b933a09175f7e08b1e15c087078aa085149890816c9aa0726d1ec06ef9f1906dfcfae06d556a606bfb5d3066a4fcc065f08f00658cd23065690ab05f5d097059c413805619231055c6c69055a0647053bbfe00536fa63052543070480980c046d7d0d043edab103b44ed40355a7cc0353f3850305b9ae02a1b41c02274ca8021f3eef020326ca01e1f4f501d73f6301b2c1f8019e1c1401930ae50192db440061fba4
  | 6, 1 => 0x1cecfd841ce4d0a11c87589a1bc8bf4b1bb311d71b9c39281b9a163d1b81df211b79593d1a887da11a81a9531a38d8141a06094419b46cfd19afa78019aa5ef619a97bc51968f4261961a2261900e65918c456a218ae70d2183b260e18301aba17c830181723448d17190f9a16f211d716d3b7e7168fbb531635cc12162f240e15e89d2015bc45b315a0492c1599a0421565d4be1517139c14f1483814c49aac1466b936145f2dbc13e3a0871397d12f1357799b133ab7ef12bc75911295a8a6125d824f122eef741223f1f111c0d3cf117a6930116e92f31138ad16112fa737112ecd8a111f5a2c110380ef10faba9710e6ef5910d8c4d510408c350fcf0268
  | 6, 2 => 0x2ba462752b52f50b2b21c2552a453a392a3fb0662a2e850829e206dc29de33df29ad105a291f19c228fa669528b3edc0287cc45e287a5d62284ef2f0283d647f282dc8122759ec60275912642748ed982742a8a0272b3893270a094026be427e26a7d8c8269db5022693cda32679b96f26749b652668dd2926652384263580ca263365e825bae82724fc756824491b5e2438514123e1958623b97cfb23afbb1e2365de662339089a23118a2d22e67b2a22dc4a2222c9c6f122c72bd022b5e0a7229dc06a2267263c2208b2f520bd831420aca090209630c0202ed4a72008cef31f1295661ecaf3ef1e51df251e20ac6f1dda5f8a1d47506a1d3e9a801d041fe7
  | 6, 3 => 0x37868d63372806df3708dad436cdfc3a36bcf4db36b845dd3685401836214af935f6d61e35f3797735d7e38335beacbf35b70089350e6440350734af34be0f6e3458a5e634419b9b341c1959339ecae83375b14b334657f73330c951331c9a49331c857632ef5d1032e83a9232de7a8c32ddc40b32ae4c22327c0401327492a8325f0f6f324983a53245f35831f2a49931ca2eb7319576e730d5410e30cb969d309c0ce3302831563019fed8300ad86e300612f12fdc37c32fc131d72fbbe34c2f0faa8d2e2cea402df2a1ef2dadb6762d8cbcb82d8b32a72d7a7f0b2d0a0c822cddd38b2cab3f482ca640b52be9d1d12bd2e5382bc54f2e2bc532f62ba8cae0
  | 6, 4 => 0x41f53f1741a9607c4197afda41782dc640d54fd8408187bf403f47b04031df37401385473fff155e3f71a1db3f6de0e93f691b6c3f47093e3f3f403e3f2532a43ea55e613e9302e43e253bfe3e074dc53dfba2d23daabd423da95dd23da32a103d8ff2bb3d19483f3d0bee543cee3b223cc0757d3ca314883c98609a3c23bdb63c23b2963c15df1d3c112e883be4ac673be2ac5f3bda1abf3bb4dfbc3b879c113b52e0d93b2fb92e3b0bd35b3ae17f4a3ab2b7333a4662f53a40d9be3a00af6f39e73caa39db0c433981784c39673ad4391f513b38c648dc38c4073938bd5615386e94f33832c1f2382f2578381c1c0338169c0937dfccd937dd65dd37c7b9c3
  | 6, 5 => 0x4d5eab4d4cfcd3e14cee35204c6ef6cf4c6a31524c68f91c4c58b6524c49e4e84c2e4ef44bd639464bb9f4bf4b9c67794b98e6564b86bb114b5a4aac4b4bde274aeaa48c4acb26d94a89f3f64a86a8294a82b9ea4a759e844a30d9ad4a0f04d849f9a45e49f5365949cc1cbc4991c826498932ee48e480c748df852848c90ccb48ad984f4853ddc1482127c748205e9047d19d6e479b9366474778db46af0ead469837e94682b74045f541c145e848934549a1a844de7bc344c520234493ed6d444ae943444abef04415d7cc4415046b440421e743a83b7543934ea7438655fe4348c0ba433c4ed34326a9724322e762431c11f542447140422d5b80421e601c
  | 6, 6 => 0x5b91576f5b34e7345b1817f25afa38845ad4e92e5ac554985abae3285a9ad5115a4b942859a61fcc596705d45956ca025942e219592f2537592464a95910d8c958f064ae58627530583c9b6058132ffe5810a0ca57f1b7ba57c8c281572036c456fbf31456f97eb956d2727a56b37bf056856f6f5669f0b856662828561dc11655ed1f3355eb0ca8559da450559d74af5592dd6854e42fd554ad4c6d53960a0e537a43e453780ce6535a09cb52f0232a52e95e7952a1620852867d89525cfa1151f7c9e351d1eb3551520bc55100f51a50fcc6e850945afd5049f7604ff924524fb189224f1cb44d4e8b92964e883b1f4e54a00f4e2f5b7d4e2117234e0866dc
  | 6, 7 => 0x6a7b206d6a5fce9d6a05fc9869c66f0969bc278869953c536954d97b693fc9ea692cec9a689ebf0b67f6157267e3884f67db1ef367a8739d67a60ca167a26a9a6765095e6725189f66eea1d766d6512366aea64e66681bba662575ba6624993565ffb5f665eb5323658be3c76534e4b76411bd6f641054e863a313ac638755f062e3113462c5624062af185d62aa98e4625fffc2623d396c621c832f61f7d492618859226132b4c7610f1cdb60e1a63960d2a4e76079ae8f6053bbe5600dc99a5f54a4a75f35f0995f3247415f1f783c5edc5b295ea986ca5e5d17965e47d1805e4590975e36eefc5da1dd9c5d9de44c5d9223a15d4b0d465d0943635baced63
  | 6, 8 => 0x77049cf476e6e38d76d1c53b7664350b76408f09763fdec676034a8c75bc92c1759a9bf97548ab1874fff23b74b27b3774a181aa7454483f73c00c8b738fd9aa731d2ed172fb495a72c0ea1e724e84b8723f9b4c72353b6671dfbc7671c3083d71b3533f716d6b9e70e54dda70792c9c704a43346fd725a26fb6c4606fb037a96fa85c836fa6d2936fa5e1dc6f83f2a86f5b2c556e98f9146e93170c6e8280b76e813bdb6e685bb66e5836406e1a2eea6e10a2af6e1032c16ddfb9cc6dd3bacd6dcc7b086dc2b80f6d8e9db86d8421196d58997f6cc861436c80e1b06c57d7786c4178196c019e1d6c018f296be28f5c6bb439126b3a9b466b0630bc6ad15d55
  | 6, 9 => 0x838b61888389f3718367d395830f3d158304813282d3eab482bab26082b5648b82b2053d82a702f68275eeb381739c3180d0849580b330b180ac3c668071c1cd804e963c8003298a8000ff177f5d8e767f1340247ee9505e7e86ff457e6c085b7e043ce77df4f4307deca0477dbb74cf7d4b07027d2307bf7cef2b977ce45b7a7cbe872b7cb8bb097ca6f7c27ca02d3b7c99d72b7c7279ab7c379d937c1c12b87bb05f187ba480947b935c217b8287bf7b3e03167b3de5bb7b1cd1b87b11b8957ad576657ab272337a8452da7a401a3579c09e627946a63b78fc07f078ea5ebf78a89a55785e38927774510f7772ae78776630137760e483773811aa77057315
  | 6, 10 => 0x916824069164109c912c6b7590f8d48d90f187b190e4583790364a40902fbf038f5273618f0e430d8efd60898edb25ef8e74b2178e50fc608e35d1e18e27f0868db74ff48d6745628d4eabb48d208b7c8d1e7d4a8cf2f8e88c3d5b5d8bf9314e8bd99b8f8bad44228b9126ce8b42f2258b1cff028a8757f08a2be46489f6d61889ed78d589ead636896e05c28919edc1890bee088906aff288839da5881de79e8767d63f871fcbf9871d08cc86e4553386de2c2586da592886c0fb0f869b1a2586854fc68614939d85dde95985d4c82285d3f3cd853ddb1784aa65d78471754884669e328462fab684392790842a263e84223fc983d12fe683cf07c483b694b7
  | 6, 11 => 0x9f0368969f00494b9ef53df79eda09169ec3ae279e74530f9e292c509e03fcfb9de8e3679ddd4f129d68d3469d2e04809cf8da909cf4474b9c9a718e9c5c2ab19c0d698f9c04a3b49be7766c9bc097de9ba202ff9b5782b89b5212469ae5cadd9acc1ea69a95a8c599e1ccf999c9c3c39957766199360ea4992b519798e0d1b098a02c6f9874d6959809fc8e9807f8a497869d699726f00696803d61961922da95b655af95971ca3949ba750947240a69442e2f494299773941e1eb293d8fbac939c300b938d2eb9937b0c5f9334386193180708930e45b792fd633392fc86f392f0429c92d509b392ce91d4927e96409235901f920d6d3991ff33659194512c
  | 6, 12 => 0xac0f62c3abeed7c8ab97c7faab1b1122ab12d7dcab0e3e9bab0e125faaef51d1aaa6b8c3aa9008daaa748a23aa1ce589a9f29b7ca9de0c2fa944d574a92b7524a8d473f8a8cdd632a80334eaa7f76650a7e8993da7c215faa7ba7c0da7b3d907a771c3cda76d0509a753951ca6944b58a689f881a6757e7ba5e61c0ba5503d86a5076053a4fa251ea4f40edda4e5cfaca4cb1d88a42805eca3eb26fba3b361a7a399093ea3825cd0a31910a2a304cd06a2d7bd3ea27cb7d2a25f397aa25ec896a2534b17a240d1b5a2130047a0f759a7a0cb2c81a026c563a01296bda00dbf3e9fc609969fa3b9ec9f915f9c9f8a1b479f85ee3c9f7fac269f5996cf9f252b05
  | 6, 13 => 0xbbc139c4bba8e237bb80d1e4bb1a71c0bafad075ba67209fba0cf2f6b9f5ec8eb9d9ae84b9d7929eb9bd9493b96cbbfab8f8b0fdb8a72024b88e7d9fb8716a22b85b1d65b7f65dcdb79779a8b777cbdab71c699eb6dcc99bb699bbd0b5d61797b5d53bdfb5b9fdb1b58fe44ab56a0911b5688252b556b4bcb4c278d4b448b408b413ef76b3e79809b3c72550b3b79946b3ae1aecb38b0e67b37bb681b366c638b31f2b08b30a46aeb23cc9a3b1d5d41db1a87db7b1a3da30b18d3f86b14f6cdcb0a8a75eb05fed70b03944fbb0030e90afca4295afc9e9b8af12c046aedbe6e8ae12029cadfd1a63adc50473ad6b22efad58f0e0ad39bea2ac6f9e86ac5e3149
  | 6, 14 => 0xcdc70e88cd5ae871cce82c15cca2f7dccc4fce17cc2a405fcc257ae2cbdd9cc6cbc8ee08cb9f06dacb8f3c55cb100c80cadafb09ca0de3f7c9e179d8c91c3d78c8faedb7c8ba32cac8926077c85ee1aac7be19b4c77c1925c768130cc6b6995bc68fb06cc67091f9c5cb5960c58637c5c5692bb7c5132b72c4eb33e9c4ea5f3bc499c553c483c607c46fbcb5c4109aacc3fcb47ac3f1b6cec3abbc83c3a3a186c39c675ac3950681c364d6cfc2b435f5c272f521c2549b31c2209f10c1d60c82c1ad6c63c1aac9c4c18eba84c15dc24ac138dc98c10b8632c0bd5966bf9b4d1dbf6d94c8bee7bd95bd3aaf14bcbbf95bbc7a944bbc20bc96bbd01716bbc468fd
  | 6, 15 => 0xdab34401da505fbeda48223fda47410ada086d28da0309a7d9d1d6f1d980993cd96e9ef4d9571308d92abeb4d8ca03eed8770a81d8496754d831f747d80f2390d7fd335cd7d9527dd7ba42a9d745154dd73c3f7ed7093210d631f18dd5f2b8e7d5d39a74d57e359cd5128ae8d4f47ebad4dc2a80d4cc3432d4b5ce0bd4b53c19d4690239d438cfefd41dd493d3d2c530d3c85c95d3a47f1ed39e2ecbd39cf948d390c652d35a8fe7d2e0fc8fd2c84910d2a4a809d276a1c6d1d3bbf2d1a9fd34d187d0d0d15501ced09969b3d087c082cfb54bdbcfa4a865cf982646cf664bdecf589dd9cf25e96bceca6e88ceab473cce8fd06ace8afe70ce0bdce1cdfcd987
  | 6, 16 => 0xe72809ade7033ddae6fd94d2e6efd524e6b6983ce6a584bee6892fabe6722318e633af61e5fb13d6e5d6591ae57c54dce55f649ae5223ad3e4e63bdbe4cf0f16e4905defe423442ae41fbe1ce3cb9e78e35eb41fe353b52be34adad3e330f2ffe3033b30e2f9634de2f3cecde2d0ed6be27f4b82e2132d13e1f5724be1dbffc2e18a77d5e14b5e0be1362b2de0cc730de0905b45e04d72a6e0377956e02c2911e025acc1e0080556dfeac8fddfe98311dfdb1ed4df94e5f2df27986ddf1d07c1de716a96de59e6f8de5617b4de4030c5de3b59eddd2e4048dcd101d8dcceeaaadccd076adc8d8fcedc59b3bfdc3eb324dc2bdc7edb9adc85dae8c590dae1f2f5
  | 6, 17 => 0xf2401118f1e7e87df1da8a92f1991555f196a6fdf1587ac6f1388216f105d412f0ccb45ef093e7ebf08e2d62f06fda20f03f79b7f007f1a9f00261b2ef206f5fee8aa0e8ee32081bee2a2c9bedf4f9d6edea5cf2edbcef73edb02d68eda33940ed616c46ed580738ed2b06c7ed256ef7ecea98f7ecdc9aa5ecdc34baecc75977ec580b94ec57b090ec43c4c5ec3c521eec2745ccec12920feb40f74ceb3c6fd3eb1a78f4eb0c1da1eafde500ea9028b0ea63d143e9744500e96d91b1e96adfeae922dab7e91db4efe8e68b8de8e50645e8e1af56e88eaa10e82ec593e8274322e817d832e80f8cb7e7e5229ce7de3c41e7d44018e797c824e7765d78e7700482
  | 6, 18 => 0xff44ea49ff381ac7ff0fa4e5ff0f2590fea8ad87fe7dae93fe656a01fe1ab73cfdab44d4fd70f006fd4f6edffd3765a9fc624152fbf16340fbbca808fba8d12afba6438afb89789efb3bdb48fad0b7a0fabff539fa852fc8fa60b367f9eb3f7bf9d87793f94a3a3ef935f13ff9219bcdf907dbbef9051766f8d74d7bf8d5b6f3f8986b39f80dbf99f7cdb544f78c969ef6fc0075f6d53877f6a454c3f652dd9ff5e58555f5ad566ef582c2c8f56ebfc7f55e1c51f51dec03f4df5d57f4de92d6f4d5c5ecf4ac8325f4a03fc2f49a0d5bf4881ecef4564466f4494456f3f0eb0af3e46ee7f3cdb29af38a4591f37af6f8f3402232f2c6c15af2b01f30f24a8a18
  | 6, 19 => 0xffba08d6ff8ef9d3ff6faa79ff6dbd92
  | 7, 0 => 0x2d4f1bbe2d0b3c932bcc83902b68965329fd525229de33df28d6cd9d28b7b11127dd5e9b275849e826d2e27b264b221225744f9e214c6644204ce38f1ee62d651dec13431dc3af571bb1da701a9e1ee919a66dcb1943b97d18b6754717b655ee16d39e6616463ad9163958e915e07c8a156fc0611543760315161f9d129cf0fc11f3356d10c692c60fcbd32f0fc70db20f9ab6450f0569e00eff21c10ec7ac510de22c090d603d620d4089fe0c99170a0c9289f50c8f8ce20b281df30b0d3e1c0ae76306083b58230838bf6e0795a7d207715fa306c6225406c15cd7064f7d620629c0a705ae739b059b0b8a03a4ab5b02587f5e0247aafc01e1f4f501d871d8
  | 7, 1 => 0x5719467856f90c6b561dc11654c0ecfc528e11455157cf375089a9ff4df35b904d54d3a94ce1e6e64c907c9d4c7fd29a4bd84eaf4bbb3c214a70dfc04a5d770a497959324968b5bc49656ec4490f2e3148e9f6c24853ddc14822e58747fdffd5463c5ecc456314314515da1744fabd9642953a5341c788de41add2ab41ac8afc4082b7d04031df374014b6a64003d4223fd77cb53f087e6b3e55aa113e3c9fad3c2f2c4e3c04803e3b4a048c3b0dd7453a7cbc8338fce69d389af75a370f05cb36fe683836fe234736f7b8d136c831cd34ab6a4a346e472e345551e23430462c33f5626833170ad7321538483182827d2f0179542eb68aad2e57c6452d70dece
  | 7, 2 => 0x8337133a818518767f5d8e767ee4c9277e7f6fcb7d1800dc7cbc990a7cb5547f7bc706d77b4d420b7b35d1fe7a9c24107a401a3578da62207878e1b3776ab97b76e7eac776a859d575cfcb6c74685c7d731d2ed1728c1fc37284e5f06fa6d2936f0a97d76df76dc76de239ec6dd95f946db4f8616d738d916d4e52e86cd278686a90c1b569ab8c82696f52e968cf341767ee39f267347f4166a04211669c8384655fb6a16529033c6505540265007d2a64c2a18360bfae8a601e48095ef71a845e948cb55e56e1565e2b7e095e1f4b135decdf255dce554d5cb7dc245c4358d95b478ae55a81a7f05a69a25b59f4d09f58264212581a250b58155f8e575e8cf0
  | 7, 3 => 0x9cf12cd89cef1a329c2af7fb9bfd17b49bdc36d99baadcc79b89bde99a74054a9a47addd99ffdb2c99f2e1fe99e1e87c98e9152e98d6bffe97cba56e979de8129774de7896c7b56e95ba35b495b3f9e795aa51e39409aec993787a549374892c9373b4d79349d9a992e7664f91b556ad919a8c269196cede916e546f9141f5f090f8d48d90cb0ee8906a98bf8f166cc68ef976338d943e6f8c8569708c26b56e8c218fa68bea66448be7ff488b32a04a8b03fdee8ac78e468ac2c8c98a2be4648a016f8989b29a0b88911e0388633f518863088287e10ff687271ee1867f2c1386541d108634cdb68630653b85fd3e0485d4c822850e409184dfda7984a4a264
  | 7, 4 => 0xbad97facba4a680db9f5ec8eb90b1695b904bdddb81aee53b7989143b6cffbabb631ee78b5ed04e6b4fb7aabb4ce3527b28a5633b2517993b0f3a845afb786ceafb2c151af9bf0daaf84222caf6a0245af57cabfaf3f809fae3e3fdfadf46327adf05bd0ad62d83fad39bea2ad311586ac1b3a35ab0e3e9baaf9db27aaca5296aa8edb3ca9a85a4aa962e3a7a904a889a8270bc2a782a651a771c3cda6f3f7e4a67e7151a650ab2da6407c03a62ee4aba544bec8a5170262a4e5cfaca403bdbda2c7f440a292d48aa2130047a1958652a16944b8a079903aa074cabda02e17639f91547c9f475e479ef53df79ec082bf9e8d53559d54de909d4afa529d0f3ed8
  | 7, 5 => 0xe0006a45dfef87c1df27986ddef91588dee29ef9deccbe1bdec25b51dde55a01dd789f2ddc5800a5dc1cdc17db726faadb31660adacb947adaa5b390da3f6721da3f45f2d9e520bad86d9421d7c1ea25d72cca32d70f1a9dd6b4cd4bd612b6f2d5f364add54d5e5cd459facdd4204ce7d31dd98fd1f4c782d10a79aecfbca813cfaf19ffcf600c8fcea83d2cce14dabfccad6bd0cc662034cb100c80ca0de3f7c79a7315c795ad98c6b0cfe5c6330426c5ea55e1c5cda1a8c4699104c4193c32c3c15dcbc2a3927fc28d1a22c1a4b069c10b8632c009f809bf363ca3bed1e104bea2891abe623699be012b86bdab1f0abd4a6355bc7c23c6bb1071bdbaff8f39
  | 7, 6 => 0xff35a748fdfd34e7fd89ce1bfd68232ffd4f6edffd34185efc0dce55fbc51578fb779e74fb3ca939fa9491ecf9b78f6ff904be89f8a8b3abf7e3568cf7892ad9f77f7000f70f6671f70aa0f4f6e4c00af67be79df66b0519f65de482f4d5c5ecf4aca09bf490117bf2fbb2b0f2c01547f1e3a5def19c03f3f124f1daeff20fd7ef7eeb65ef119fd7eeafd16beea04230ee9efd09ee8379feee6b2fdeec3ce714ead57825e9f601d5e9c6e66ce84d7c5fe7d99207e7d44018e7a6c976e797c824e73ed1cce718df22e640298ae56eaa07e5228cf2e2d339aae2c25726e18a77d5e171decde12916b5e0c13591e02c2911
  | 8, 0 => 0xfd6d7d12f438b0ceef945754d1229a47c872f5e8b0c2758f9e7b792b9c0899408159b529616ad6cd5f32b75e4a8681083ee011902957f7c720b8053b1a3d9d9112ad22850c99170a01faf53b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8a9c984374b418c91e1b8d9d6dd25c546cf040bb52e81408f5ca372e47cb8ea4b970965c72419643d258d8e437
  | 5, 0 => 0x32a6c6e3607bfd1adf3a25c4a37731c444361b0a5c295733bce23641c10aafb700c92c10112047a471b804120e3111c20100a99c36b51b4c84a6c600da22365f8d828f17c27a0a7a
  | 5, 1 => 0x72040c80504bc158127e1257524081e492ac048247ef77ecbddd1b13071d8062804c32f38e0186edf031781829851f80c7b279ca60e1048dc6c977795c1e05094886c1076388d813
  | 5, 2 => 0x23e420361486c0a0e900d63a91084686d286e0d86cf594945c6802dcb82b163e12e572407018c71320b8d445c0f0412aee0d8d418f8902606603028de4cdc4f4665a350e8d8d210
  | 5, 3 => 0x250d46c7f034384c561b450c85c3d83e2c0973c8a0e0f32041bc0c1b8a52e9d614343b001b0003c9e4cbb04d184b45038e91b4b034c388458265c330fe2468271913c953dc946d16
  | 5, 4 => 0x4f1d17a76252c84a1b740546cc73605502fe3b0d9f4043aae40c0c92432041e160d5e0364349a26053b0002a366282436108b97052251b1906c10938d9bc3d88a06141b1aba9ec36
  | 5, 5 => 0x1b0a65c646c9fc6c364b040b64112c243663918da620c198947a762e21d80810d0b82a9406015962d3d8d86c1b80c3d94241e9a4123284170645c3606d5cf008078e83f740d87b0a
  | 5, 6 => 0x253c482091204a4236128d80c37080209459902144af470bc8525b378b06c067527d2c25660d832103304a0ec91b161240c85810360904908821b81906404140204205c7484036c9
  | 5, 7 => 0x1e0e825c09e1a9046d2a1b1047a7402a06485c440d58c0c1b06c6aca023b85c1540a01024a5645d2cbe
  | 6, 0 => 0x406c1ea12f8883c015225558033d32006082aa8082292396828082a008825d3b1381010180a420981b0d96020238a4107a0206828472c90500632700c742820a0cf42b0e040cc19
  | 6, 1 => 0x1901406361b09482085c8408234141541e664b1a01e1d5280c381b238d806bf042ac06cf04a019c074aa5436680180850253b11d2425081d4aa9d010286433401d95a491291d78b8
  | 6, 2 => 0x20894f2052816da488028104e150595cc4364d949049d339a06c15129a48e2203a7124250826c201b039cc140f27018a04a5c254922f34050369514808aac1128d8527e59820ae4c
  | 6, 3 => 0x5c924000937020ae08341541cb90c8d8269813304e263079d8ca92112741e080181c04635ca60d225141b84ac1240146a570a128044e041406c1064b544e030b0d80400010c0d293
  | 6, 4 => 0x38894ea7c2b80c6c4f1298082691418d304732a7482b9269a8640331a00a0082489c7e4a4800c6adb1fa7c6c030ab28da081b1a4e6032600c149f0498d584a250a00c4964090d236
  | 6, 5 => 0x57ab09463131e8345709ab0e0330f9ad60d11280d584124910f48060998280368088aa0e2323828984c0c8c6091b1c492691b18c6c360d81c324a0a80c92500d9056c02650210009
  | 6, 6 => 0x1399806a81586c20961b01c52040e8a00c075b11c6c0a2985d62290180c105a3489500c30400c20665583c8e0e34260828031a009c714d10464d034104ae662699804680486c787e
  | 6, 7 => 0x4178eac33b90c0e6623a81a6940c880b60307a00f004398403427209f01027001a008c84d998ec6123a4864750d81052550da548e041b15d5c1348955b4803d0789c66029400669
  | 6, 8 => 0x672e09204018204a085e074ae952392432666293806374a81492680784010272d00cd00b3ba4452b95a1a532271e198100303840e2031f8cc5029492cc9c7a01b3d62033e850bc71
  | 6, 9 => 0x1b34e2763300c04004927cf0692a818ae3b0a808b6991217c6c27099dda4145e11482100aa54200807b3d240303094365e0a00c520f3880c008659a6d544c4e020927d1b2a8ae25
  | 6, 10 => 0xa18c94d54a824140e289c458ce3187408032889c10041427c0e0701a6d729624855ae0303018d42b60975541024a6c369d040d44a694b0200a8a11aec049d0a9a4a0032c1286671
  | 6, 11 => 0x1b01112511985524804f9a968360333c2a964b254927a0a00c1c104f88806b3000cc64090981494091995c10080b1289441128280659318952c980b1242a030a0341428140d94a03
  | 6, 12 => 0x32b09a003aa1c0625398740603331504a112500c4e0803018cc9665a6006b634a5082360ca60142a33140069d051d4346a03249a8031412046081403c821902a706608040413e17
  | 6, 13 => 0x369c000cb5780c82110aa843a1b0409c54041b02082361b19cda153b9d82a5b0381036470187c061d2718ce6661f26d004709980ea08040ccaa6840200aa20650187847052a42093
  | 6, 14 => 0x6681c0a36139d806100eab4208b00360cc0601105360a4b2687e9f2b8292ab32b91c0c413b2352094210fcd01f1b0a1245809a68060204824520734310081b640f06622021e832b8
  | 6, 15 => 0x30207e055b89518150306c7e0e01a512a194eab192361b0640869120740403081a490b40626c0c6b272540c4e281240e223b014061601978aa470b1555c0f1486ce26b080fdb29a
  | 6, 16 => 0x41252a57010d80e271b15d3a1b1bb682aac248cc18590aa481e98388d8c6410700ca43663324082738b2400a624814d0730d9c5081012029544734acc0406308c86c9f3891c1022
  | 6, 17 => 0x3a8ac26293a9b806610f8080841671d46c13110101e08080895868560c86604011e006460d8106c3c12a9c8263012ecd0034e9185831250206a2b0d80c9436010d93ed163b590496
  | 6, 18 => 0x5d86c0e6f018d9621b3d0dd46b3040d810960f92936080e80014335b9992c3956200a6130d8109204250200c690bb3d6c6734894505447944664a2c03c1050209c41e1b1fb3c6c28
  | 6, 19 => 0x2aa54d09c
  | 7, 0 => 0x138c8001f0e8083a32178580016041005e210981c2c1f1382006190e8e0101f040640a071f00070040c0f878130189c64011f04c4e180b0e04e0e098c8063b0b0841016018f01018
  | 7, 1 => 0xf8e010380289c7832098606618050c8441d0b0741427038200e220e9003a0a0000032400280c42081d864062b190ac760a028f8141f07020302201884440a0c90076191e04c5e3b
  | 7, 2 => 0x2001406070989c76210185832070185810031c0641422018887c03178f86407098640e2f0f8204e19038ec061d0381c14271f0887c331e0ac56130c8004e050c86066070c0f00e0e
  | 7, 3 => 0x5000660a198ec4408110283a3e070200e0a0c80c4403018843a07038cc322b070841040040287838178ac440a040083a0a0f9000e080c8643e041d888000e198881003038640638
  | 7, 4 => 0x38ac22271386406130e9003e13138f8641d03814063e0504c0e2b1109c0e2f0c00c4e0a0c060441f0e8cc100e018e032080b020541302064460a1f0380822178f00608050ec643c
  | 7, 5 => 0xc81c14030e8585e08158ec3e0a1d80c3a220b0ec3a221104c1418018883203011002c40018100e131385806030980c70270506406220c8740a221384c7819138bc4232098007c07
  | 7, 6 => 0x1904c5607018600a13198843a271980c1421138ac061d110200e070e89c423c200e0780a158bc06001e07c640a1107c4203098201c03198280e0e1088810030281c3e08
  | 8, 0 => 0x28000a00000140a05000000005028140200
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 2 => checkCutEntry dom_90 roots_90 6 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 4 => checkCutEntry dom_153 roots_153 5 s ws hint
  | 5 => checkCutEntry dom_175 roots_175 8 s ws hint
  | 6 => checkCutEntry dom_191 roots_191 5 s ws hint
  | 7 => checkCutEntry dom_210 roots_210 6 s ws hint
  | 8 => checkCutEntry dom_212 roots_212 6 s ws hint
  | 9 => checkCutEntry dom_215 roots_215 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_216 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_175 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_191 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_210 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_215 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_216 goalM u ys) : RunD dom_216 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_216 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 20 0 = true)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 215 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 23 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 215 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192))))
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
private theorem z6_216 : ∀ i, 216 ≤ i → i < 233 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 17 216 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 233 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96))) (range_split (range_split z6_120 z6_144) (range_split z6_168 (range_split z6_192 z6_216))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 84 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 84 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 14 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 0 = true)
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
def RootG (s : Nat) := ((roots_216.map (· &&& dom_216)).sublists.all
  (rootCheck dom_216 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_216 roots_216 goal_216 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_216

theorem low_216 : Lower dom_216 roots_216 goal_216 10 := S_216.noCircuit

def dom_217 : Nat := 0xffffffffffffffff
def goal_217 : Nat := 0xf3f30303a3a003ff
def roots_217 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_217 : Lower dom_217 roots_217 goal_217 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 20, 21)] (by decide +kernel) (by decide +kernel) low_216

def target (x : Fin 6 → Bool) : Bool := (17578397084722136063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_217.testBit r.val = true →
    roots_217.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_217.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_217, Avail mask256 roots_217 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_217 hfan 0 roots_217 roots_217 rfl hsup0
  set out := (execN C.gates roots_217).getD C.output 0
  have hout : out &&& dom_217 = goal_217 &&& dom_217 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_217.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_217 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_217 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_217).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_217)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_217).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_217 &&& mask256 = dom_217 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_217 = goal_217 &&& dom_217 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_217, hd63, hout]
  have hncT : ¬ IsConst dom_217 goal_217 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_217 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_217 roots_217 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_217, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_217 roots_217 0 roots_217 from rfl) hwsD
  have hL := low_217 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127094__k11_aux

theorem PEqualNP.Outside.V_meta_127094__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578397084722136063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578397084722136063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127094__k11_aux.upper, PEqualNP.Outside.V_meta_127094__k11_aux.lower⟩
