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
namespace PEqualNP.Outside.V_meta_126515__k11_aux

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

def dom_26 : Nat := 0x11000000110000
def goal_26 : Nat := 0x1000000100000
def roots_26 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_26
def pairsG : List (Nat × Nat) := [(16, 48), (16, 20), (52, 20), (52, 48)]
def r1sG : List Nat := [0x10, 0x10, 0x34, 0x34]
def r2sG : List Nat := [0x30, 0x14, 0x14, 0x30]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x343434141414, 0x343434303030]
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xef52e125a276e24b95da8a9b
  | 3, 0 => 0xa276e24b95da8a9b80413ae3
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x8238b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88000000000004000000040000020000000200000000000110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_26.map (· &&& dom_26)).sublists.all
  (rootCheck dom_26 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_26 roots_26 goal_26 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

def dom_27 : Nat := 0x11001100110011
def goal_27 : Nat := 0x1000000100000
def roots_27 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11000000110000, 4, 20)] (by decide +kernel) (by decide +kernel) low_26

def dom_95 : Nat := 0x5000000050000
def goal_95 : Nat := 0x1000000040000
def roots_95 : List Nat := [0xcccccccccccccccc, 0xffffffff00000000]
namespace S_95
def pairsG : List (Nat × Nat) := [(16, 48), (16, 18), (50, 18), (50, 48)]
def r1sG : List Nat := [0x10, 0x10, 0x32, 0x32]
def r2sG : List Nat := [0x30, 0x12, 0x12, 0x30]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x323232121212, 0x323232303030]
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x78105d3c58c2386f0c4e1165
  | 3, 0 => 0x7cfc8e1978105d3c0c4e1165
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0x39338882
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa00000000000100000001000008000000080000000000050000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 51 (i % 16)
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
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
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

def dom_96 : Nat := 0x5000500050005
def goal_96 : Nat := 0x1000000040000
def roots_96 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_96 : Lower dom_96 roots_96 goal_96 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000000050000, 2, 18)] (by decide +kernel) (by decide +kernel) low_95

def dom_135 : Nat := 0x55005500550055
def goal_135 : Nat := 0x1000000540000
def roots_135 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_135 : Lower dom_135 roots_135 goal_135 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 16, 18)] (by decide +kernel) (by decide +kernel) low_27

def dom_137 : Nat := 0x55000000550000
def goal_137 : Nat := 0x1000000540000
def roots_137 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_137 : Lower dom_137 roots_137 goal_137 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44000000440000, 16, 18)] (by decide +kernel) (by decide +kernel) low_26

def dom_193 : Nat := 0x22000000220000
def goal_193 : Nat := 0x2000000200000
def roots_193 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_193
def pairsG : List (Nat × Nat) := [(17, 21), (17, 49), (53, 49), (53, 21)]
def r1sG : List Nat := [0x11, 0x11, 0x35, 0x35]
def r2sG : List Nat := [0x15, 0x31, 0x31, 0x15]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x353535151515, 0x353535313131]
def goalM : Nat := goal_193 &&& dom_193
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb6d5c496604fc37313407087
  | 3, 0 => 0xb6d5c496604fc373351d2403
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x82e242
  | 3, 0 => 0x8238b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880000000000020000000200000080000000800000000000220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_193 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_193 == dom_193) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_193 goalM u ys) : RunD dom_193 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_193 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_193.map (· &&& dom_193)).sublists.all
  (rootCheck dom_193 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_193 roots_193 goal_193 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_193

theorem low_193 : Lower dom_193 roots_193 goal_193 4 := S_193.noCircuit

def dom_194 : Nat := 0x22002200220022
def goal_194 : Nat := 0x2000200200000
def roots_194 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_194 : Lower dom_194 roots_194 goal_194 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22000000220000, 5, 21)] (by decide +kernel) (by decide +kernel) low_193

def dom_254 : Nat := 0x88008800880088
def goal_254 : Nat := 0x8000800880000
def roots_254 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_254
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (7, 23), (39, 35), (55, 23), (55, 51), (3, 51), (3, 23), (7, 35), (39, 23), (7, 19), (39, 51), (55, 35), (55, 19), (7, 51), (39, 19)]
def r1sG : List Nat := [0x3, 0x3, 0x7, 0x27, 0x37, 0x37, 0x3, 0x3, 0x7, 0x27, 0x7, 0x27, 0x37, 0x37, 0x7, 0x27]
def r2sG : List Nat := [0x13, 0x23, 0x17, 0x23, 0x17, 0x33, 0x33, 0x17, 0x23, 0x17, 0x13, 0x33, 0x23, 0x13, 0x33, 0x13]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x373737131313, 0x373737171717, 0x272727232323]
def goalM : Nat := goal_254 &&& dom_254
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb98bfc1a10becfb5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88008800000000880000008800008000800080008008000800080008
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xba383030ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x596aeef50294fd6b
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_254 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_254 goalM u ys) : RunD dom_254 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_254 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_254.map (· &&& dom_254)).sublists.all
  (rootCheck dom_254 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_254 roots_254 goal_254 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_254

theorem low_254 : Lower dom_254 roots_254 goal_254 4 := S_254.noCircuit

def dom_305 : Nat := 0xaa00aa00aa00aa
def goal_305 : Nat := 0xa000a00a80000
def roots_305 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_305 : Lower dom_305 roots_305 goal_305 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 17, 19)] (by decide +kernel) (by decide +kernel) low_194

def dom_310 : Nat := 0xaa000000aa0000
def goal_310 : Nat := 0xa000000a80000
def roots_310 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_310 : Lower dom_310 roots_310 goal_310 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88000000880000, 17, 19)] (by decide +kernel) (by decide +kernel) low_193

def dom_368 : Nat := 0x33003300330033
def goal_368 : Nat := 0x3000200300000
def roots_368 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_368 : Lower dom_368 roots_368 goal_368 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200220022, 32, 33)] (by decide +kernel) (by decide +kernel) low_27

def dom_376 : Nat := 0x33000000330000
def goal_376 : Nat := 0x3000000300000
def roots_376 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_376
def pairsG : List (Nat × Nat) := [(16, 48), (16, 20), (17, 21), (17, 49), (52, 20), (53, 49), (53, 21), (52, 48), (16, 49), (16, 21), (17, 20), (52, 49), (17, 48), (52, 21), (53, 20), (53, 48)]
def r1sG : List Nat := [0x10, 0x10, 0x11, 0x11, 0x34, 0x35, 0x35, 0x34, 0x10, 0x10, 0x11, 0x34, 0x11, 0x34, 0x35, 0x35]
def r2sG : List Nat := [0x30, 0x14, 0x15, 0x31, 0x14, 0x31, 0x15, 0x30, 0x31, 0x15, 0x14, 0x31, 0x30, 0x15, 0x14, 0x30]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x343434141414, 0x353535141414, 0x353535151515]
def goalM : Nat := goal_376 &&& dom_376
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa4c68aa0
  | 3, 0 => 0xab92d6ef2a15e176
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
  | 0 => 0xcc00000000000300000003000000c0000000c00000000000330000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe8f0e8f0170f170f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x99a9665699a96656
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xbce72167
  | 3, 0 => 0xbce721677f9f54c9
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
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_376 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_376 == dom_376) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_376 goalM u ys) : RunD dom_376 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_376 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_376.map (· &&& dom_376)).sublists.all
  (rootCheck dom_376 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_376 roots_376 goal_376 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_376

theorem low_376 : Lower dom_376 roots_376 goal_376 4 := S_376.noCircuit

def dom_380 : Nat := 0x33003300330033
def goal_380 : Nat := 0x3000200300000
def roots_380 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_380
def pairsG : List (Nat × Nat) := [(4, 20), (5, 21), (16, 48), (1, 33), (32, 48), (16, 20), (17, 21), (32, 33), (17, 49), (37, 33), (52, 20), (53, 49), (53, 21), (52, 48), (32, 49), (16, 49), (0, 33), (16, 21), (0, 20), (0, 48), (1, 21), (4, 21), (1, 49), (36, 33), (36, 20), (17, 33), (17, 20), (37, 49), (52, 49), (17, 48), (5, 33), (37, 21), (52, 21), (36, 48), (5, 20), (53, 20), (53, 33), (53, 48), (0, 21), (0, 49), (4, 33), (1, 20), (5, 49), (32, 20), (16, 33), (1, 48), (36, 49), (4, 48), (36, 21), (37, 20), (52, 33), (37, 48), (32, 21), (4, 49), (5, 48)]
def r1sG : List Nat := [0x4, 0x5, 0x10, 0x1, 0x20, 0x10, 0x11, 0x20, 0x11, 0x25, 0x34, 0x35, 0x35, 0x34, 0x20, 0x10, 0x0, 0x10, 0x0, 0x0, 0x1, 0x4, 0x1, 0x24, 0x24, 0x11, 0x11, 0x25, 0x34, 0x11, 0x5, 0x25, 0x34, 0x24, 0x5, 0x35, 0x35, 0x35, 0x0, 0x0, 0x4, 0x1, 0x5, 0x20, 0x10, 0x1, 0x24, 0x4, 0x24, 0x25, 0x34, 0x25, 0x20, 0x4, 0x5]
def r2sG : List Nat := [0x14, 0x15, 0x30, 0x21, 0x30, 0x14, 0x15, 0x21, 0x31, 0x21, 0x14, 0x31, 0x15, 0x30, 0x31, 0x31, 0x21, 0x15, 0x14, 0x30, 0x15, 0x15, 0x31, 0x21, 0x14, 0x21, 0x14, 0x31, 0x31, 0x30, 0x21, 0x15, 0x15, 0x30, 0x14, 0x14, 0x21, 0x30, 0x15, 0x31, 0x21, 0x14, 0x31, 0x14, 0x21, 0x30, 0x31, 0x30, 0x15, 0x14, 0x21, 0x30, 0x15, 0x31, 0x30]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x343434141414, 0x353535141414, 0x353535151515]
def goalM : Nat := goal_380 &&& dom_380
def NN : Nat → Nat
  | 3 => 6
  | 4 => 35
  | 5 => 36
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc7c2caa2be5e40c7bbd820757f2a3d65380d59220c89abb3
  | 4, 0 => 0xfc9651a0fbba17ddeff4652bec0e20e8ea3d76dede47eb37ddf4f5e2dce6c736cf1e7bb9c4a6b740c358c907c145e5dcbc046943b3e56f27ae195bdb9b6e611394aa49b887a581f5853b722d701ec6ec67ffccd06459143a5c3a5db15c3a1a1e4af79ee548934aaa479fba343fda9c8d3ccd97f835f3404026dbbbce20459aa91f3c6e991b041e1000a6992b
  | 5, 0 => 0xf5d9f915e7ef68fed6ebbf24cc73faabcb260c72c718bdfcc3d1acaebb63d611bb530b4aa9f456be9e2ea40c9c778d239c09c6a79a3c00609736108a904413f58e3a1d7d80ccee3d7e65260177ec0a576d7208676c2657a563b881084e565e094b506e334290ab573f8abb81368ec87434e74be6327f83aa292199342807bf3126b9d0f822d1617b15c6b35e12fe6053
  | 6, 0 => 0x9f0353f5531db19e4757feec
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 29
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x24e69e5443a34e74514e6401cca13
  | 4, 0 => 0x35220203326a5010688080a4da54066506a03355153336a4ca0ca0a240033321e6706994199b10809c5cd40666e2a0333291013414080052653
  | 4, 1 => 0x666f6a03349950199c1880ccda34066cd4202692810159940809c0a04065cd1201a8101019935080d4dcd40666d22026e681019ab4e80cda0d4
  | 4, 2 => 0x338735019494480cc0a24
  | 5, 0 => 0xcde6d4283306893799c1abaccda9504da9026b338354138340999c1a25ccda902e66d4957338340b9acda55cce0d2a83334153379c1ab99c5a85
  | 5, 1 => 0x66702a66716a54196a049bccda85cce306ae66d5a57338356a0ccdcd4ccdaa4aeb336a14136a00999c1aa5ccda812e66d4017336a0aa0cb5224
  | 5, 2 => 0xccdab42e66d5214199a4a80cd6654
  | 6, 0 => 0xccda84ccda94cce0d4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc800c800c800032003200000000c000c000c000c30003000300000c000c00000000300000003000008800880088008910011001100110c00cc000c00cc30003003300330c000c000c000c300020003000204000400cc00cc000330000003300004400cc00cc0000000330033
  | 1 => 0xcc00cc00cc00033003300300030cc00cc000000033003200330000cc00c000cc00c33003000330000cc008800cc008b3002200000000cc000000cc00033000000300000cc0000000000032003200320032
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1e80777f007e803d00ee6600f8037e29fecd01f018f403b99803e001e807733007c001000e44000f0025131e77280da535d9c311afe4b5f7ff8ddfff87ffc2ff1199ff07fc81d60132fe0fe0032002652816ce17f88ccff83ffefbf1b27f50a6f8ffe333ffe0ffe0b7c4667f816f
  | 1 => 0x3eb0777f05ffe9ff34ff6681fa4cfa41dccc03f480f503bbf82bf64dfaa7fff457ece3d40eefe0afd9271b1eff295fb70e003998003e000820726c057ac81000e44000f0002001c88001e006fe73ffff03f4b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6ebfbbbfefbfd69156416b072e2098526c29b0a31930a4d85361463000000000000004c293614d8518daaae8ed79ede54aaa2e250c2435d9eb64f593d739ffffffffffffff67ad93d64f5ce6cf5b27ac9eb9cb754df4a7c68ee1044410a040a2098526c29b0a31930a4d85361463
  | 1 => 0xffffffffffffffffffffffffffff67ad93d64f5ce7ffffffffffffff7dddf7afdfaefefbbbef5fbf5dffffffffffffffecf5b27ac9eb9cf7dddf7afdfaefefbbbef5fbf5df472511c24748a375fdddff7dfeb
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840000091020001840c00061020001840400061000001440800041010001040000021020000840400021000000000c0000002000000040000000
  | 1 => 0xd0024808304920100124404004810000038408000a10300028408000a101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 3 => 17
  | 4 => 76
  | 5 => 32
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf37fe50be06e4ba3cee9634491d2adda903d74e57cd88ba56fb1d78567e4941a64a8f546643c592961a3eaa7474433d92574f1e41f3e1cca140b826b1315648310b5d528
  | 4, 0 => 0xcc73faabcc341d23cb260c72ca5bf68dc729915fc5118d41c3d1acaec3262f05bbbc1b24b91554ecae3ae8daa5ac8e01a456bc0ba0563dbd9f0353f59885fa549736108a937325b5920bac4b910124df8ba5e24a8b561cc085dd4a4b81033d7c7c19a7dc79560feb78ed76aa77ec0a57744c647171eecf316fb1d7856c2657a56b5c41c065d2767564267a3861a996c55c0ad665585c042a531db19e50a540c050022aa94f861de34b506e3348a5ed254757feec47576c15468de90744b0a5dd40d8a9ba3f8abb813f58217f3ec0a59c3ddc1e4c3a1a485439b97348378ade1436882e21360edae12ff20cfc22d1617b1e6c0bf811b1c69011178f7e02a9e1f8
  | 4, 1 => 0xfd352ff6f679243df1425364f10275dcec4936c5e857b748e5b0f110dfd8e3ebd9665754d6ebbf24d60e45d4d0f2582f
  | 5, 0 => 0xfb507563efae9e0ce28df28bdddb893fd43c7907d0fc41f2c3895e8fc0e29857ac23ff76a7355e98a2dcff129f0353f58c308bbb8ae29d8288fe9a517e52d4eb771d0d636f7e33ba6d4bca2c531db19e52f99f7c5052d94448a5ed254757feec468de90743ca2f9142547b263f58217f2f786106218c66101714a19715d5e500
  | 6, 0 => 0xe28df28ba7355e988ae29d82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xd035a3bd64d2102d0b6cd
  | 4, 0 => 0x284a5421457bce0784d57814378024084b18006b58565184402826e490248403008cb0a40846846b
  | 4, 1 => 0x1ab1a94d0320a
  | 5, 0 => 0x108400000000002108c02000210806100c60
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 1 => checkCutEntry dom_194 roots_194 5 s ws hint
  | 2 => checkCutEntry dom_368 roots_368 6 s ws hint
  | 3 => checkCutEntry dom_376 roots_376 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_380 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_194 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_368 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_376 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_380 goalM u ys) : RunD dom_380 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_380 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 35 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_380.map (· &&& dom_380)).sublists.all
  (rootCheck dom_380 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_380 roots_380 goal_380 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_380

theorem low_380 : Lower dom_380 roots_380 goal_380 7 := S_380.noCircuit

def dom_427 : Nat := 0xc000c000c000c
def goal_427 : Nat := 0x80008000c0000
def roots_427 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_427
def pairsG : List (Nat × Nat) := [(2, 18), (50, 51), (3, 19), (3, 35), (34, 35), (50, 18), (2, 19), (3, 51), (34, 51), (2, 35), (34, 18), (50, 19), (3, 18), (50, 35), (2, 51), (34, 19)]
def r1sG : List Nat := [0x2, 0x32, 0x3, 0x3, 0x22, 0x32, 0x2, 0x3, 0x22, 0x2, 0x22, 0x32, 0x3, 0x32, 0x2, 0x22]
def r2sG : List Nat := [0x12, 0x33, 0x13, 0x23, 0x23, 0x12, 0x13, 0x33, 0x33, 0x23, 0x12, 0x13, 0x12, 0x23, 0x33, 0x13]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x323232121212]
def goalM : Nat := goal_427 &&& dom_427
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc40555c98bea17b0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c00000000c0000000c000080008000800084000400040004
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xad322822108cef73
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x639adde7ebde1421
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_427 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_427 goalM u ys) : RunD dom_427 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_427 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_427.map (· &&& dom_427)).sublists.all
  (rootCheck dom_427 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_427 roots_427 goal_427 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_427

theorem low_427 : Lower dom_427 roots_427 goal_427 4 := S_427.noCircuit

def dom_451 : Nat := 0xcc00cc00cc00cc
def goal_451 : Nat := 0x8000800cc0000
def roots_451 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_451 : Lower dom_451 roots_451 goal_451 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 34, 35)] (by decide +kernel) (by decide +kernel) low_254

def dom_461 : Nat := 0xcc000000cc0000
def goal_461 : Nat := 0x8000000cc0000
def roots_461 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_461
def pairsG : List (Nat × Nat) := [(50, 51), (50, 18), (54, 22), (55, 23), (55, 51), (50, 19), (54, 23), (54, 51), (50, 22), (55, 22), (54, 18), (55, 19), (50, 23), (54, 19), (55, 18)]
def r1sG : List Nat := [0x32, 0x32, 0x36, 0x37, 0x37, 0x32, 0x36, 0x36, 0x32, 0x37, 0x36, 0x37, 0x32, 0x36, 0x37]
def r2sG : List Nat := [0x33, 0x12, 0x16, 0x17, 0x33, 0x13, 0x17, 0x33, 0x16, 0x16, 0x12, 0x13, 0x17, 0x13, 0x12]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x323232121212, 0x363636121212, 0x373737121212]
def goalM : Nat := goal_461 &&& dom_461
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xada99462
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000c0000000c0000088000000880000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ffff76e4a18
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2449a638f9
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_461 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_461 goalM u ys) : RunD dom_461 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_461 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_461.map (· &&& dom_461)).sublists.all
  (rootCheck dom_461 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_461 roots_461 goal_461 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_461

theorem low_461 : Lower dom_461 roots_461 goal_461 4 := S_461.noCircuit

def dom_464 : Nat := 0xcc00cc00cc00cc
def goal_464 : Nat := 0x8000800cc0000
def roots_464 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_464
def pairsG : List (Nat × Nat) := [(2, 18), (50, 51), (6, 22), (3, 19), (3, 35), (7, 23), (34, 35), (50, 18), (54, 22), (39, 35), (55, 23), (55, 51), (2, 19), (3, 51), (3, 23), (34, 51), (6, 23), (2, 22), (2, 35), (7, 35), (34, 18), (50, 19), (7, 22), (38, 35), (3, 18), (38, 22), (54, 23), (39, 23), (6, 18), (50, 35), (54, 51), (7, 19), (39, 51), (50, 22), (55, 22), (55, 35), (54, 18), (55, 19), (2, 23), (2, 51), (50, 23), (34, 19), (6, 35), (6, 19), (7, 51), (38, 23), (3, 22), (38, 51), (34, 22), (54, 35), (39, 22), (39, 19), (38, 18), (54, 19), (7, 18), (55, 18), (34, 23), (6, 51), (38, 19), (39, 18)]
def r1sG : List Nat := [0x2, 0x32, 0x6, 0x3, 0x3, 0x7, 0x22, 0x32, 0x36, 0x27, 0x37, 0x37, 0x2, 0x3, 0x3, 0x22, 0x6, 0x2, 0x2, 0x7, 0x22, 0x32, 0x7, 0x26, 0x3, 0x26, 0x36, 0x27, 0x6, 0x32, 0x36, 0x7, 0x27, 0x32, 0x37, 0x37, 0x36, 0x37, 0x2, 0x2, 0x32, 0x22, 0x6, 0x6, 0x7, 0x26, 0x3, 0x26, 0x22, 0x36, 0x27, 0x27, 0x26, 0x36, 0x7, 0x37, 0x22, 0x6, 0x26, 0x27]
def r2sG : List Nat := [0x12, 0x33, 0x16, 0x13, 0x23, 0x17, 0x23, 0x12, 0x16, 0x23, 0x17, 0x33, 0x13, 0x33, 0x17, 0x33, 0x17, 0x16, 0x23, 0x23, 0x12, 0x13, 0x16, 0x23, 0x12, 0x16, 0x17, 0x17, 0x12, 0x23, 0x33, 0x13, 0x33, 0x16, 0x16, 0x23, 0x12, 0x13, 0x17, 0x33, 0x17, 0x13, 0x23, 0x13, 0x33, 0x17, 0x16, 0x33, 0x16, 0x23, 0x16, 0x13, 0x12, 0x13, 0x12, 0x12, 0x17, 0x33, 0x13, 0x12]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x323232121212, 0x363636121212, 0x373737121212]
def goalM : Nat := goal_464 &&& dom_464
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x87aae44265bace25
  | 5, 0 => 0x32a0c701
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x8d04b194
  | 5, 0 => 0xb1a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00cc00000000cc000000cc0000c000c000c000c0880088008800888800880000000000000000cc00cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xdbfa33f6eb08fc20a2013e64200d82efebc3ddec90f248cc502d89486e3888c002d08000e002405cc0914f703d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2029489608caa52ffdfbf7df73fdaf10561460e43452472abfe9ecadfe7a2029489608caa52dfd6b769f7355ad
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 6 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 6 0 = true)
def wireS (i : Nat) := if i < 6 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 6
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
  | 3 => 1
  | 4 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x17d866a4
  | 4, 0 => 0xd2d02132c17b7a41a63e69884b1eb4683749d5c932a0c7011cb7f8291039053c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0x3c25
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_254 roots_254 4 s ws hint
  | 1 => checkCutEntry dom_427 roots_427 4 s ws hint
  | 2 => checkCutEntry dom_451 roots_451 5 s ws hint
  | 3 => checkCutEntry dom_461 roots_461 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_464 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_254 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_427 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_451 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_461 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_464 goalM u ys) : RunD dom_464 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_464 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) := ((roots_464.map (· &&& dom_464)).sublists.all
  (rootCheck dom_464 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_464 roots_464 goal_464 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_464

theorem low_464 : Lower dom_464 roots_464 goal_464 6 := S_464.noCircuit

def dom_509 : Nat := 0xf000f000f000f
def goal_509 : Nat := 0xb000a000c0000
def roots_509 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_509 : Lower dom_509 roots_509 goal_509 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 32, 33)] (by decide +kernel) (by decide +kernel) low_96

def dom_512 : Nat := 0xf0000000f0000
def goal_512 : Nat := 0xb0000000c0000
def roots_512 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
theorem low_512 : Lower dom_512 roots_512 goal_512 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0000000a0000, 50, 51)] (by decide +kernel) (by decide +kernel) low_95

def dom_518 : Nat := 0xf000f000f000f
def goal_518 : Nat := 0xb000a000c0000
def roots_518 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_518
def pairsG : List (Nat × Nat) := [(17, 19), (2, 18), (16, 48), (1, 33), (32, 48), (50, 51), (3, 19), (3, 35), (32, 33), (34, 35), (17, 49), (16, 18), (50, 18), (50, 48), (0, 18), (2, 19), (3, 51), (32, 49), (16, 49), (1, 19), (32, 35), (34, 51), (17, 51), (0, 33), (0, 48), (16, 19), (1, 35), (2, 35), (1, 49), (3, 33), (17, 18), (34, 18), (50, 19), (34, 33), (17, 33), (3, 18), (34, 48), (17, 48), (50, 35), (50, 49), (0, 19), (1, 51), (2, 51), (16, 51), (32, 51), (0, 35), (0, 49), (1, 18), (34, 19), (2, 33), (2, 48), (16, 33), (1, 48), (3, 49), (17, 35), (32, 18), (34, 49), (50, 33), (0, 51), (16, 35), (2, 49), (32, 19), (3, 48)]
def r1sG : List Nat := [0x11, 0x2, 0x10, 0x1, 0x20, 0x32, 0x3, 0x3, 0x20, 0x22, 0x11, 0x10, 0x32, 0x32, 0x0, 0x2, 0x3, 0x20, 0x10, 0x1, 0x20, 0x22, 0x11, 0x0, 0x0, 0x10, 0x1, 0x2, 0x1, 0x3, 0x11, 0x22, 0x32, 0x22, 0x11, 0x3, 0x22, 0x11, 0x32, 0x32, 0x0, 0x1, 0x2, 0x10, 0x20, 0x0, 0x0, 0x1, 0x22, 0x2, 0x2, 0x10, 0x1, 0x3, 0x11, 0x20, 0x22, 0x32, 0x0, 0x10, 0x2, 0x20, 0x3]
def r2sG : List Nat := [0x13, 0x12, 0x30, 0x21, 0x30, 0x33, 0x13, 0x23, 0x21, 0x23, 0x31, 0x12, 0x12, 0x30, 0x12, 0x13, 0x33, 0x31, 0x31, 0x13, 0x23, 0x33, 0x33, 0x21, 0x30, 0x13, 0x23, 0x23, 0x31, 0x21, 0x12, 0x12, 0x13, 0x21, 0x21, 0x12, 0x30, 0x30, 0x23, 0x31, 0x13, 0x33, 0x33, 0x33, 0x33, 0x23, 0x31, 0x12, 0x13, 0x21, 0x30, 0x21, 0x30, 0x31, 0x23, 0x12, 0x31, 0x21, 0x33, 0x23, 0x31, 0x13, 0x30]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x323232121212, 0x323232303030]
def goalM : Nat := goal_518 &&& dom_518
def NN : Nat → Nat
  | 3 => 5
  | 4 => 29
  | 5 => 31
  | 6 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf744be31d7ed923eb44c06c56e58c4de12de709d
  | 4, 0 => 0xf3b7df34f071c88fe9ec2064de2d4aa2d95c86f2c9632190b6778203b2343da5b18b578db089d3399bde6b217cdf7bc1780eb811674a2c0264562a946385a7d360c483d75ed4fc2b41107ce13ab2f41a35e2306a32dd00552ebeb405276236ac250607ae2378267720337ac518d939ae14005df3
  | 5, 0 => 0xf3b2cd6fe55b1277de3d0a1eda6857b1d0d20239cc3cd03ac5df4773c10e83c3bbcee089b0e0fc879e9958d19e4f78d69cff5a81983bd00a97f1f00f972d23f779a258e27190d9a1617fae2a59d686f15140bb2446a8e15844f67d163bb6269235df5516215644d80f14337d09463f300397bdca02e8b66902c9f56f
  | 6, 0 => 0x7edf20c82e5ade2929c5ac2a23682363
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x796407479640440133c3301a3cb301e7523
  | 4, 0 => 0x1e74f190079b4d0401d58c050079d3cb40006933cc0750201401d388050079d308401e756351e756405501e3c8090079a4ce479d590254075a3c8401e716390079d5914
  | 4, 1 => 0x7533c1401e74e190079d38b40163820500796302401a5933d00756441479d590294074f201401e388090079a4cf401d4ce050079d4cc4
  | 5, 0 => 0x7de590095e7563c8579d696395e756550579d5d6414079d4cf4799590095e7564ce501e58e091f79d4d057dd590054079d3c8479d590055e758590579d58e055e7563885
  | 5, 1 => 0x1f79d408579d653416079d58e501e753391d656401501d5900500756381401e756311e7564cf579d6d6414079d408479d594415e756400501e74e211e75650e5
  | 6, 0 => 0x7de756415e759590501e756410079d58e4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000000005000500050005500050004000450005000000003000f0003000f30003000f000f3000300070007300030003000330000000f0000300000003000010001000f000f10000000f00000000f000f000f0000f0000000f00000000f000f0000000050005
  | 1 => 0xf000f000a000af000f00000000f0000000f0000f0000000c0000f0000000a0000f000000000000e000e000e000ee000e00000000e0000000e0000c000c000c000cc000c00080008c000c00000000c0000000c0000b000a00030000a000a000f000fa000a000a000a
  | 2 => 0xf000f000c000c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfe3df74e2edbecd99c38a69c4195999238110d380323330fbfffe7dffff9fbff3fbfcb1ff7f377de6f7f922fef668facd8fb2457de4d1d109010488488180a2120209109103017e7f7f963fefe6ef8848082442440c05fbfffe7dffff9fbfd6dfdc6af6ef0f6ae3f77963fe6e6679c0e6d000b84c806
  | 1 => 0xc7e325ffe8f66ff28e04434e00c8ccc05240472a1221e12820000c100003020048001ca80806842080003040000c0829bbc37ffe34db75830100d380203220048001ca808068434c9c136ea086cb8a190806dd0109970030100d38020322004000182000060402120209109103016e3f77963fe6e667c070822c744904c9
  | 2 => 0x73a714dba833b3f2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3ed4fd8c79ee0f51025200e30401e05a04a401c60803c0b4014003001002014b6fcc1ec7b2c4f39ceff06ffce3bf57e9df605f78c33e8f533e40b63186251ce36b8373a61df8af44d102c04418905304ac09ce1847c2be0958139c308f8575597429fdd31b79629288118b2400e21040c084e1046c2180808008c0005802
  | 1 => 0xfefeffee7fff4ffb7df9fbd8f7dc9ef3adaefdce9b7fe3bf5b5dfb9d36ffc77ea6abf6226df48eb54d17ac0459c90d1ff5ffe7ff7feff59f6a7ec63cf707a86b43bf13a4dfb8c6b306fd2739e76b8d6209fa0873cc1708c403e400c7102a049033e1384d3b0c77df9fbd8f7dc9ef1ff5ffe7ff7feff5bf6b7fc73eff87e9
  | 2 => 0x7fffffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x7081000304080014206000a10200050800002040c000c206000610200020800000840c0004204000210000000018000000800000020000000
  | 1 => 0x240084000048102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 33 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 1 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 33 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 33 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 33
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 3 => 3
  | 4 => 33
  | 5 => 50
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd6cb429f7f62543d4453e35d
  | 4, 0 => 0xf6cf5156f56e69a6f2b65ae0e48ad369e0c5e078d83f77e0cc3cd03ac9370198c816ca31c5df4773bb6dfca6b6e75c00b4adf15aade0bd7a9e9958d19a4086d6983bd00a870a79f1833d0488698ebe536260026c57191b5350bb928c4213af593cb7aae636bfa2562ebe577d29c5ac2a236823631a6bff8716d5102a1236cd4a0f14337d
  | 5, 0 => 0xf1b9e82eef59fb74e92201a6e49a92e5e0c5e078dda4fc05dc4a32a1cea7143fbf17b53dabc8d743a32e8ad0a20b34f19ed5b8d59c3a66819a4086d696b145b49676fcb77edf20c87ea19f7f7b492970788198017833f4f877ee626866f6d17a636bcb39598abaa157b2db944e89c82c4b5405dd4ae3d7b6459eb59a44864eef4213af593f412cd339540c8a30f39e0c2e5ade292be8d75229c5ac2a27fd5562272162c826366b08236823631fd8e241193a14b418e398641236cd4a11a87d9909277e360154b984
  | 6, 0 => 0xdc4a32a1a20b34f19c3a668157b2db94
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x4631
  | 4, 0 => 0x9219b023ce35812b321c42354a1998b39c4538404
  | 5, 0 => 0x460000000800002800080031800100c631986600000100030180000420
  | 6, 0 => 0x18000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_96 roots_96 5 s ws hint
  | 1 => checkCutEntry dom_427 roots_427 4 s ws hint
  | 2 => checkCutEntry dom_509 roots_509 6 s ws hint
  | 3 => checkCutEntry dom_512 roots_512 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_518 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_96 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_427 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_509 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_512 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_518 goalM u ys) : RunD dom_518 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_518 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_518.map (· &&& dom_518)).sublists.all
  (rootCheck dom_518 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_518 roots_518 goal_518 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_518

theorem low_518 : Lower dom_518 roots_518 goal_518 7 := S_518.noCircuit

def dom_564 : Nat := 0xff000000ff0000
def goal_564 : Nat := 0xb000000fc0000
def roots_564 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_564 : Lower dom_564 roots_564 goal_564 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa0000, 50, 51)] (by decide +kernel) (by decide +kernel) low_137

def dom_568 : Nat := 0xff000000000000
def goal_568 : Nat := 0xb000000000000
def roots_568 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_568
def pairsG : List (Nat × Nat) := [(50, 51), (53, 49), (50, 48), (55, 51), (52, 48), (53, 51), (52, 49), (54, 51), (50, 49), (54, 48), (55, 49), (53, 48), (52, 51), (54, 49), (55, 48)]
def r1sG : List Nat := [0x32, 0x35, 0x32, 0x37, 0x34, 0x35, 0x34, 0x36, 0x32, 0x36, 0x37, 0x35, 0x34, 0x36, 0x37]
def r2sG : List Nat := [0x33, 0x31, 0x30, 0x33, 0x30, 0x33, 0x31, 0x33, 0x31, 0x30, 0x31, 0x30, 0x33, 0x31, 0x30]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x323232303030, 0x343434303030, 0x353535303030]
def goalM : Nat := goal_568 &&& dom_568
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x302e61fc
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000000cc000000000000aa000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fbeb3c6cc2a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x854b5eb
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_568 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_568 goalM u ys) : RunD dom_568 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_568 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_568.map (· &&& dom_568)).sublists.all
  (rootCheck dom_568 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_568 roots_568 goal_568 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_568

theorem low_568 : Lower dom_568 roots_568 goal_568 4 := S_568.noCircuit

def dom_569 : Nat := 0xff000000ff0000
def goal_569 : Nat := 0xb000000fc0000
def roots_569 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_569
def pairsG : List (Nat × Nat) := [(17, 19), (16, 48), (50, 51), (16, 20), (17, 21), (17, 49), (16, 18), (50, 18), (52, 20), (54, 22), (53, 49), (55, 23), (50, 48), (53, 21), (55, 51), (52, 48), (17, 23), (16, 22), (16, 49), (17, 51), (16, 21), (16, 19), (17, 18), (53, 51), (50, 19), (53, 23), (17, 20), (54, 23), (52, 49), (52, 22), (17, 48), (54, 51), (52, 21), (50, 49), (50, 22), (55, 21), (53, 20), (54, 48), (55, 49), (55, 22), (54, 18), (55, 19), (53, 48), (54, 20), (16, 51), (16, 23), (50, 23), (52, 51), (52, 23), (17, 22), (54, 21), (52, 18), (53, 19), (54, 49), (50, 20), (53, 22), (54, 19), (55, 48), (55, 18), (55, 20), (52, 19), (50, 21), (53, 18)]
def r1sG : List Nat := [0x11, 0x10, 0x32, 0x10, 0x11, 0x11, 0x10, 0x32, 0x34, 0x36, 0x35, 0x37, 0x32, 0x35, 0x37, 0x34, 0x11, 0x10, 0x10, 0x11, 0x10, 0x10, 0x11, 0x35, 0x32, 0x35, 0x11, 0x36, 0x34, 0x34, 0x11, 0x36, 0x34, 0x32, 0x32, 0x37, 0x35, 0x36, 0x37, 0x37, 0x36, 0x37, 0x35, 0x36, 0x10, 0x10, 0x32, 0x34, 0x34, 0x11, 0x36, 0x34, 0x35, 0x36, 0x32, 0x35, 0x36, 0x37, 0x37, 0x37, 0x34, 0x32, 0x35]
def r2sG : List Nat := [0x13, 0x30, 0x33, 0x14, 0x15, 0x31, 0x12, 0x12, 0x14, 0x16, 0x31, 0x17, 0x30, 0x15, 0x33, 0x30, 0x17, 0x16, 0x31, 0x33, 0x15, 0x13, 0x12, 0x33, 0x13, 0x17, 0x14, 0x17, 0x31, 0x16, 0x30, 0x33, 0x15, 0x31, 0x16, 0x15, 0x14, 0x30, 0x31, 0x16, 0x12, 0x13, 0x30, 0x14, 0x33, 0x17, 0x17, 0x33, 0x17, 0x16, 0x15, 0x12, 0x13, 0x31, 0x14, 0x16, 0x13, 0x30, 0x12, 0x14, 0x13, 0x15, 0x12]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x323232121212, 0x363636121212, 0x373737121212]
def goalM : Nat := goal_569 &&& dom_569
def NN : Nat → Nat
  | 3 => 2
  | 4 => 39
  | 5 => 58
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb83b77ce2333043d
  | 4, 0 => 0xe238a360e220d401d5da4b78c09a6221b9270f05b7cea41fb7b6d4c0b2e4aa42adfc90fcab704c37a22f9892a1bc17b3a1b66c3797b8b73090cc5ead839870a07fdced977ecb47047c646f4b7a8884e177c59951775a20726dd2c6b16d2342b86c74ee0a61746ec94c1164e74b44189c43dde1eb42e7d6d242b9437731beacc92dc9bbe32709552621de17c520da195b1ae167e016b9a8fc09cdb5bb
  | 5, 0 => 0xf6c4a9a6f389dbefece08937e2798c3de068110cdda5ba55d83811afd4e57f8ad47b22edccf293a2cc8657c7cc493610cbdcfa35c8a77d07c761e089c5585353c3ecf446c1db7915c09a6221b62a5438aa568855a2e4abc9a2e33539a1df36cfa172faf49fcdbb9e969e2340806dcd137d3ec67c78118b496bc23aef68f3a91368876d38611646a6578eece55788c67e57771d8656df68ec5631143e5603cdd24b3094fd419f7f954158705138fc2e8735003ed0323151702ca3fd062c7569ab204e36151c59b37f1785e217174a887816ee71100c07f0640a963f8f049d8e1401930ac300e20b0b
  | 6, 0 => 0xf5c41698cc35b271b6aeb9d6b6055c44ada91a7aaa568855a15353898ca0d1fd8b9b5d0355ea9cfe52afcf47419f7f95413343ba3f8e04642b5ba5c9
  | 7, 0 => 0x2b5ba5c9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x85e14e14cf3
  | 4, 0 => 0x44c18047932c04347180485f61344cc1c048594d146d31c04448180486069344cd0404853444485a4c744c81c04613440479338044491804
  | 4, 1 => 0x8564d144d128048481c64853301444e1804853442485344a479434048584c744ce1c047932404853443485e50d485320145d344045533404
  | 4, 2 => 0x8554cc4793300484c1c644cd1c0469344048554c847932004
  | 5, 0 => 0x85345031616d345050214cc1d2179c4cd50216d31d0085120648e14cd1d6171344d50214cd052179344c5853450215344d1c050214c81d008584d148e14d121404d13804
  | 5, 1 => 0x85134719614d1307585344901616d3447585e4cd01404d1240402179325008574d140215533521450346501e4cd010085130640217932d214d1207502134719004d13404
  | 5, 2 => 0x85e4d035404d13004021793312385344958544d1356175344d501b4d1012285b4d1501334701214d120050214cd1d1e4d1340502169345004d1200402179321228534485
  | 5, 3 => 0x8513460140851246485e4d1214044d18048a144d19544d1340585b4d101614cd1c054d244d01534503405
  | 6, 0 => 0x214d1347502144d19214d140d50214d1310085b4d140214cd1d2385344d585e4d13540853448485344d0140853449401344d010085e4cd48a14d1354085344d4
  | 7, 0 => 0x85344d4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xab000000030000aa000000ff0000aa000000aa0000aa000000000000a8000000a8000088000000ff00008800000088000055000000550000330000003300000f0000000f00000b0000000b00000700000007000005000000ff0000050000000f00000300000003000000000000ff0000
  | 1 => 0xfe000000cc0000fc000000fc0000fc000000f00000fc000000000000fa000000fa0000fa000000f00000fa000000c80000fa000000000000f8000000f80000f8000000000000f3000000f30000f0000000ff0000f0000000f00000cc000000ff0000cc000000cc0000cc000000000000
  | 2 => 0xff000000f00000ff000000cc0000ff000000000000fe000000fc0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9d246db08dfed8f73a48db611bfdb1ee749036c2364b618ce9006d802806c009d200db00500d8003808cb2111fd21ec700016400002400316df927b93693cea1376822edff4af68109c01915fc43fc0011800223f803da0427006457f10ff4084e00c8afe21fe8109c01915fc43fc0011800223f803d80023000447f007b
  | 1 => 0xfffb9fff7701ff09fff73ffeee03fe13ffee7ffddc07fc27ffdcfffbb80ff84bf7f1ff3fd93de637ef63fe6ea03bc02fdec7fcdd4077805fbd8ff9ba80ef00bf7b1ff37501de017ef63fe6ea03bc02fdfdffcff7ff7bddfbfbff9feffef7bbf7b1ff37501de00bd99efbb35fd6bfd7b225f744802d422f644bee89005a84
  | 2 => 0xfffb9fff7701ff09fff73ffeee03fe13ffee7ffddc07fc27ffdcfffbb80ff84
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x44128c5a119a84df7ffef7efffdbff589af925cddeb61a80209042908c4424622be4131772d02bf77fee76bfedaf74888f90045d4a402ceca0db4644293ca54c818f6a8296a755ce25d8b47b3539c9984b3168d66a13c6280562504494e2ffbedf7adee777b75c601c810582430c110023128024a117ddf6b9d2f732bd9
  | 1 => 0xab77e78d77de9dcbf77fee76bfedaf75463fc4ed74db58e000090008088400473eff5bf7f7ede7aa39fe37efa7dbcf08d9f9635dd7a71280209042908c442473aff53b5f76d63a0002400202210011573b67fbf0bdf9d7ddf6b9d2f732bd9518ed13a5c265631f77fee76bfedaf76acdf9c255f5a5628000900080884004
  | 2 => 0x55cff9fffd3ffe7d5eefdf9befbf7b9c1104a3168466a137dfffbdfbfff6ffd
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840000510100144000041050010410002105000841000210100084000000060000014000004000000c0000020000004000000
  | 1 => 0xa014800049105003841400c105002841400a104002840800a1010028400009105002440400810400184140061040018408006101
  | 2 => 0x3805200
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
def CN : Nat → Nat
  | 3 => 8
  | 4 => 152
  | 5 => 194
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xeffa98d8ce4cdd17b550d854ae666b7e879c4c8a755f9ce543b6aa3b416173fc
  | 4, 0 => 0x743d36b872bcea017284be7b6cb706dd6c2e34856ae13cbc6a258a52699913cb68f3a913683eb646664a1e6b66147f6e64c700ee59d90c3258ebf211578eece557771d86569d501954b34ed052afcf474b3094fd44e0d3d443bd41e1424d079c419f7f95413343ba3eda0b95383b92ba35003ed0317b1f3c308e851e2ede92842e07026d2d72d06f2d00345c2ca3fd062c83b29b2c75bddd2b5ba5c9243d401823fde7932305a651210e876e20d09412206458371baaed631a752c051a6b978c151743601465ccc413439c6c0c27d8510aff96fa0a963f8f096179e0049d8e140296351b022a33fc01f0534e01bdf821017c7139016e819200e20b0b0075cf30
  | 4, 1 => 0xdd09e6bad9dc6196d9c49237d3518a9ed1364c23d0d3666ecd7e09aecc35b271c9eecad5c9aaa75fc86d8dc9c8620a81c7c6631ec3ecf446bb24b7fab8bad32ab89a57adb85feebfb7160a8fb6055c44b1828952afa4e3fdada91a7aabaec404ab66c6eeaa568855a605badda5fa4566a5779abca5030507a4bfb195a370cf91a30493b6a2e33539a1df36cf9f0cfe889ec43be199d356c899458dde96e673d0956aea3891e232f89114ba8790a87eac9075a360900698ad8fc1e1118f4e29518d2cf5c58c04b46e8b9b5d038b783de78b51a63c8a8110848a14d4a989879cd2881ae0548421a1e08069641e7bb8364e7ad0e0bb78fd566178e05eb276ede497
  | 4, 2 => 0xf9cbc347f868f98df8512a2ef7db413ef7634172f70b20e6f3381944f2e184abf171d290f15458b0f1220372f0b5c797f001984bebfc4610ea9e313fea7a8ccbea31ca24e826b725e7ee8b9fe5eb80d5e4a5778de2798c3de0112932de452bba
  | 5, 0 => 0x452a99c9452a85d644be49fb422d6031413343ba4059764d3fb970cd3f8e04643eaa6cc83e47cd103d220b773cdaf3f33c66dea83a9cb25735a99c62353b369434cefab9334dbcc73304dab532c4dc7d32a4c7a83258a0a230e154422ee6ac0a2d7adea52cdef4ca2c72b8ef2bfd0a042b5ba5c923a0c83a2203bb1721f75db41ef75cc81e5194b31dabb3561d731fc71d54b3061d506b9c1d1840161c8102b11b15354c1a5e68af1a4aab521a02718518c1e73f16fc0106169b1afe153b6629152d287413e0653811ec5c810eee46ae0edcbcad0cfcc4490b9bb4890b170abd0ad137530a8cba460a64fb780623f4c805c06f04058a2087053a84eb03ef6637
  | 5, 1 => 0xad510663ad1a34bda94b76d1a78fe80ea40fe164a40ac3c5a2fc7b28a2567de1a19ea281a15353899f56b2279df23f549b7be53d9b073e55988a65d8967eec389595fd8a956aea3895676a2f8fc1e1118f2663448d2cf5c58ca0d1fd8c55d5cd8b9b5d0386636ec180aa5f6d7f738a2e7e547ae47ad0e0bb78cb0e4b7447bad2743d36b873884013701f94f56e6c97ba6d0ebbb76a258a5269d40b8f67d8edb76744f33466e22de2647b0a7a640ece9f62f3705a5f9f9a545ee8b16a5c7bdc735b961f4559fa26d45693e29b5681b5e2563ad58855ea9cfe55d1de305565a25554e404d1541ca84a539031c352afcf474e8327224e3730ae4815b29747252e0e
  | 5, 2 => 0xf5c41698f48d5d87f3429d5ef2df1685f272daaaf15c70a8f1082650efe1f0e0efdd0349ef113d56ee13d92bedc40c24ebe65a30eb2aa7c6ea9e313fea0bdf22e5220b43e4c0259ae3c2e13fe20d5062e0945379de02e354dc9b3cb9db2f6f54dade29a6d5b86c44d4344131d3be7204d3afd5e8d3439a0dd3178ad6d1e5a997d1e2dd59d1aab1d3d1796dbccfa7a709cd32133acc35b271ca4dd1f5ca37badfc9e1961ac62fb73dc5ee333cc380b86bbfd16970bf2314c2be88e6f0be374921bd6bfc1cbc002eb7bba1cfcbb9906285b7972d55b72af17ab6aeb9d6b695fb08b6055c44b5931895b51811eeb409f829b3f4fb7bb13420bbade18e96ada91a7a
  | 5, 3 => 0xfe08c747fba882b5
  | 6, 0 => 0xf48d5d87dc9b3cb9bd6bfc1cbba1cfcbb409f829ad5106634e3730ae2ee6ac0a1ef75cc81c8102b1169b1afe
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x917c20a0642
  | 4, 0 => 0xf4540472085cd5126880d269748c48d50975e0c41cd6013c25080c31412071d838f5143c20074472c12572cd11860e
  | 4, 1 => 0x1269508349b5cb04d6184146922dc04b5994136a05012d73405cd09220f04f5cd2c21030102905d73483d965000208b
  | 4, 2 => 0x1d268200b1cd50d60e25a04d09765f35a08e
  | 5, 0 => 0x9a1041001033c400948709734121710d0841183861441020032400400803440464150001836841000c05c13420010cb
  | 5, 1 => 0x40020000840c40c71c10c02023c42401020170460000c40070001c260050260e0c010f4801812c6183401040100506
  | 5, 2 => 0x8049a10000405000400104e04b00418210404404068421700234d2046063820443cd0c3104014184082002000084481
  | 5, 3 => 0xc4
  | 6, 0 => 0x104001001100001
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_137 roots_137 5 s ws hint
  | 1 => checkCutEntry dom_310 roots_310 5 s ws hint
  | 2 => checkCutEntry dom_376 roots_376 4 s ws hint
  | 3 => checkCutEntry dom_461 roots_461 4 s ws hint
  | 4 => checkCutEntry dom_512 roots_512 5 s ws hint
  | 5 => checkCutEntry dom_564 roots_564 6 s ws hint
  | 6 => checkCutEntry dom_568 roots_568 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_569 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_137 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_310 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_376 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_461 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_512 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_564 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_568 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_569 goalM u ys) : RunD dom_569 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_569 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 39 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 39 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 58 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 58 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
def RootG (s : Nat) := ((roots_569.map (· &&& dom_569)).sublists.all
  (rootCheck dom_569 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_569 roots_569 goal_569 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_569

theorem low_569 : Lower dom_569 roots_569 goal_569 8 := S_569.noCircuit

def dom_570 : Nat := 0xff00ff00ff00ff
def goal_570 : Nat := 0xb000a00fc0000
def roots_570 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_570 : Lower dom_570 roots_570 goal_570 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 2, 18)] (by decide +kernel) (by decide +kernel) low_569

def dom_575 : Nat := 0xff00ff00000000
def goal_575 : Nat := 0xb000a00000000
def roots_575 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_575 : Lower dom_575 roots_575 goal_575 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000000000, 32, 48)] (by decide +kernel) (by decide +kernel) low_568

def dom_576 : Nat := 0xff00ff00ff00ff
def goal_576 : Nat := 0xb000a00fc0000
def roots_576 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_576
def pairsG : List (Nat × Nat) := [(4, 20), (17, 19), (5, 21), (2, 18), (16, 48), (1, 33), (32, 48), (50, 51), (6, 22), (3, 19), (16, 20), (3, 35), (17, 21), (32, 33), (7, 23), (34, 35), (17, 49), (16, 18), (50, 18), (37, 33), (52, 20), (54, 22), (39, 35), (53, 49), (55, 23), (50, 48), (53, 21), (55, 51), (52, 48), (0, 18), (2, 19), (3, 51), (32, 49), (17, 23), (16, 22), (16, 49), (1, 19), (32, 35), (3, 23), (34, 51), (17, 51), (0, 33), (16, 21), (0, 20), (5, 23), (4, 22), (6, 23), (0, 48), (1, 21), (16, 19), (4, 21), (1, 35), (2, 22), (2, 35), (1, 49), (3, 33), (36, 33), (17, 18), (7, 35), (34, 18), (36, 20), (53, 51), (50, 19), (7, 22), (34, 33), (38, 35), (17, 33), (3, 18), (7, 21), (53, 23), (17, 20), (38, 22), (37, 49), (54, 23), (52, 49), (39, 23), (52, 22), (34, 48), (37, 35), (6, 18), (17, 48), (5, 33), (50, 35), (6, 20), (54, 51), (37, 21), (52, 21), (7, 19), (39, 51), (50, 49), (50, 22), (36, 48), (5, 20), (55, 21), (53, 20), (53, 33), (54, 48), (55, 49), (55, 22), (55, 35), (54, 18), (55, 19), (53, 48), (39, 33), (54, 20), (1, 23), (2, 23), (0, 19), (1, 51), (4, 23), (2, 51), (16, 51), (0, 21), (32, 51), (0, 35), (0, 22), (0, 49), (16, 23), (50, 23), (6, 21), (52, 51), (1, 18), (37, 51), (4, 33), (34, 19), (2, 20), (5, 35), (52, 23)]
def r1sG : List Nat := [0x4, 0x11, 0x5, 0x2, 0x10, 0x1, 0x20, 0x32, 0x6, 0x3, 0x10, 0x3, 0x11, 0x20, 0x7, 0x22, 0x11, 0x10, 0x32, 0x25, 0x34, 0x36, 0x27, 0x35, 0x37, 0x32, 0x35, 0x37, 0x34, 0x0, 0x2, 0x3, 0x20, 0x11, 0x10, 0x10, 0x1, 0x20, 0x3, 0x22, 0x11, 0x0, 0x10, 0x0, 0x5, 0x4, 0x6, 0x0, 0x1, 0x10, 0x4, 0x1, 0x2, 0x2, 0x1, 0x3, 0x24, 0x11, 0x7, 0x22, 0x24, 0x35, 0x32, 0x7, 0x22, 0x26, 0x11, 0x3, 0x7, 0x35, 0x11, 0x26, 0x25, 0x36, 0x34, 0x27, 0x34, 0x22, 0x25, 0x6, 0x11, 0x5, 0x32, 0x6, 0x36, 0x25, 0x34, 0x7, 0x27, 0x32, 0x32, 0x24, 0x5, 0x37, 0x35, 0x35, 0x36, 0x37, 0x37, 0x37, 0x36, 0x37, 0x35, 0x27, 0x36, 0x1, 0x2, 0x0, 0x1, 0x4, 0x2, 0x10, 0x0, 0x20, 0x0, 0x0, 0x0, 0x10, 0x32, 0x6, 0x34, 0x1, 0x25, 0x4, 0x22, 0x2, 0x5, 0x34]
def r2sG : List Nat := [0x14, 0x13, 0x15, 0x12, 0x30, 0x21, 0x30, 0x33, 0x16, 0x13, 0x14, 0x23, 0x15, 0x21, 0x17, 0x23, 0x31, 0x12, 0x12, 0x21, 0x14, 0x16, 0x23, 0x31, 0x17, 0x30, 0x15, 0x33, 0x30, 0x12, 0x13, 0x33, 0x31, 0x17, 0x16, 0x31, 0x13, 0x23, 0x17, 0x33, 0x33, 0x21, 0x15, 0x14, 0x17, 0x16, 0x17, 0x30, 0x15, 0x13, 0x15, 0x23, 0x16, 0x23, 0x31, 0x21, 0x21, 0x12, 0x23, 0x12, 0x14, 0x33, 0x13, 0x16, 0x21, 0x23, 0x21, 0x12, 0x15, 0x17, 0x14, 0x16, 0x31, 0x17, 0x31, 0x17, 0x16, 0x30, 0x23, 0x12, 0x30, 0x21, 0x23, 0x14, 0x33, 0x15, 0x15, 0x13, 0x33, 0x31, 0x16, 0x30, 0x14, 0x15, 0x14, 0x21, 0x30, 0x31, 0x16, 0x23, 0x12, 0x13, 0x30, 0x21, 0x14, 0x17, 0x17, 0x13, 0x33, 0x17, 0x33, 0x33, 0x15, 0x33, 0x23, 0x16, 0x31, 0x17, 0x17, 0x15, 0x33, 0x12, 0x33, 0x21, 0x13, 0x14, 0x23, 0x17]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x323232121212, 0x363636121212, 0x373737121212]
def goalM : Nat := goal_576 &&& dom_576
def NN : Nat → Nat
  | 3 => 2
  | 4 => 19
  | 5 => 123
  | 6 => 215
  | 7 => 99
  | 8 => 16
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xef449a7ec649dff2
  | 4, 0 => 0xefaf8296eb4a787ee7cdf54fe368eb37b9a8117b9b53b67a8500036978ee22887192dcbe535d9c664ef8924e3a8aa2d8363fcc65288f4cbb265341fc19705c5209003f4406e35d9100de6c01
  | 5, 0 => 0x6ac1b3d76a967fe26a3bd09669c1d8da694574b46802d78b67aa3e85677079be6756461966e1ff0965f8da4c63b80118635f6812630b6fa662e73bcc5e31084b5d008a5e580a52cb5696da9554147d5f54111f0953d8651251571a4a4bdc67c94b4b6d4c4a55c55449633c8f49446461472fbf304678cd2345f80f4245ba471b423f969c4239cc45419c04f6406e8a6f3deef5d23d9dba0c3c38009039587b6638cd0b293846077f3520bff333e0fd6730feae05305345962f8e10092e96d0c52ce1e5c12cb3d7922a4bfa5225b754b41c768b56109d2f991044969310032d000ff09e270d59fe320bfbea4c06926bda046f373c0460f98602d8003c010d617d
  | 5, 1 => 0xffe8912effb5d88ffbcef259fab3b6eaead42453ea14bd8ae928e5e5e8c164dfdf760899de37ee37d83cdab8d3238bfcd1888163cef3acd0cd90bf34cc806828cc2ae057ca074cc6c904da33c7db696ac78f621ebd517815bc54f1dcba977356b208743aaeb700c4ab90faa0ab76c6fba8bcc23ca78c6fb7a72bf088a44a9489a16f5dca9dc815649cb839df9be2ecad95913b67907914a38e61eadf8a18902489d5d8398444162781bdac318032cc0b7f63d3887d993ece7a538d1679dd88a57984ef9f7930f7337560b071751f2ee773ae90eb732611eb70e6e1df70d458746dda67936be3f0146ae0c619
  | 6, 0 => 0x56ea33255527753852ec5b374d1e91cd4ccf67594c24c8df4b7a95a349cdb59c476c3cb346d0b26343657e9c421bb01e41086d173fe1672a3ef5a9fa3e3487233ce310f73bd86b5831c166cb31903baf303359372ea7f94b2e382ca42e06b6102d45653c2c59d6092bb8449a2ad5b82b2a57141b29c4b64e29bbdf9d280eff96278e7fd42508659e230e65af2218bdb71fe6b5b11f6f31641d7d3f7e1bf2fa611a3b64501a0f5fa617ea05341417e01811d0dc8c10f1d9f40f8070a30ed9d3b40ec47a2b0ea3f9a00d61d8980cf719990cb8b5c80bb5523309716a3e0843752107ac7e180696951a04a4de24048e08d5026efb24025a554800c21b1d00345c9e
  | 6, 1 => 0xac178035aa20f1bea9e32997a9009d28a7963a45a6687918a6401797a6377c28a41bde6fa357d679a1ca4529a1aa6abc9e7719789c8514f39ae2d8649a2c430598bfa3c69803533a97cd94b1955dce0792808d3c9242c51590d3ad35907f00698ec814968d7611ee8b8cbd958b84e32f8b5916c389e0373087cc294a86d6b4f68567ef5184bd50d783bb0f4a829a1c39828bde83822b93ff809f6dd27de0bd8c797e65a978de9be778bd42d27731bbe076d06aa573c67523723fd2ae7219951c6de537306d274b446b341ea968ff09506597be39624169245e9369025da0ed965d5546bd5c9d305f5c62d3345c0a86165bf40d8f5ba866b659058cce58cfe9e9
  | 6, 2 => 0xee4172a0ede2326bec37944aea0ed511e9e6352ee861f50ae8395527e7ecbdd7e62dbc88e59b5ebbe4dbb9e0e3ee7eb4e36dfef2e1a470cee090e36de0688405dfd9eb6ade724b62dbe219bbdb802bbadb7670e9db4eb082db239fedda624ef7d85951fcd7bdf843d6a10e1ed68a38cfd4f42e17d23f625cd2034a0fcfae3ac2ce1150fec9a57aa0c94157b6c8e6a86ac8a5cd66c8810dbfc8207191c7a24878c76f495ec550e95cc4a3b220c422f43fc3619e0dc2761438c0845d42c06cb295c064b142bf335214bf1878f1bc21dc22bb0df5f4ba62e58db670ec7cb4da84fcb36bbf57b2aa9c80b1f4ecfdb1764d19b14dad36ad953490ad02d6c3acc1b5c2
  | 6, 3 => 0xfe877c97fda5bf89fd8eb885fc534415fbe1d87efbc0e648fa140641f8086da2f7b7ea76f6b66afaf6932e3bf4901c61f414edb1f2c2750af2680daaf150f6e8f12357a5f1130d67f0a76495f087d684f006ea1befa416e1ef796f78
  | 7, 0 => 0x84d010b881a621fa7e5f419b7e36a1b87cb261947c89c1b17a7e291279ebcb45792c266a783eeb3e74e14ff7742a57f47399131572c2b7ec727d77ed71ec330e6ed249926eb2bb816da454756c6c579d6abf77966a6279476a05bd7868111a2b66643a2463069edd5df5e72a5acf0d6c59a155e657f475df568436f954cbf31b54b51dcc53d161ef53a251f4531f131447bc2be1460f4bda3e9797923c01ed7230d5817d2f7892332dcbb22c284bd6bb269ef6b425cd91e923415b6d2182bb761fd54fb91ca1fe7519b85bdb190dbd61180b7bd416ea88c310ab72390efe92320dced2330c21f22c0ba0f6eb050199f30392d44e01e5f44701384617005678fc
  | 7, 1 => 0xf1f15a20f0ed9ce9f05af2a0f0447a19eeae1299eb523041dfcb022dde1e2226d3461684cafa4c56c94d6c4fc257229ac16b656ac0aa4293be0c4c27bc5f6c20b437223bb2d3e0beafbb20acac3a71beac319b0daa8d91b7aa84bb06a542467ea1394aaca0c687f29dc1d6c89c14f6c19367956491f62c138f1cbef18cef5f288ae39ac5856379f184f7d11f
  | 8, 0 => 0xfc6186b5fab4a6aef7570b67d8f9f269d1cd36f1ba2cd26fa3f876e697e340d8963660d155bbd1f4408207973ed5279027b801ee236d2b7b11927a610322b61c
  | 9, 0 => 0xa5e2e6eb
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
  | 3, 0 => 0x25c9286c94043
  | 4, 0 => 0x9711c86488e8305497260b949725b8a4972992749305d0549311b8549711b86492c94054972541549725eb549725b1149725c8a49725b13497260b746484c844
  | 4, 1 => 0x92e8505496e850649311c854
  | 5, 0 => 0x972623442b2e49d325565c9425caacb92c930a5972591f14b262323615654464842ac99084d15588c8e860ab2591a1e1564c164842ac974c8d05592c919a0ab257212a155fb234182ac980c8d055
  | 5, 1 => 0x972591b14b2591f341565c97ac962cb92f590759724f9a2ab2e4b24e91404988e82a4988cd2055972591118b25eb25c1565c976c842cb7ac9706592c8e990ab2e4b9646964a93a542ac96484b855
  | 5, 2 => 0x972591a26b252192a1565b254904ac9547ca85588c90860ab2623a541564c4648422c97ad15055931213448b2e4c4689965bb64a872c98ec90855972531a2ab25cb2541564b23a282acb92d120a5
  | 5, 3 => 0x9725c3254b262343a1565c988e82ac95c90a8559311a2406b2591b3415653242682ac93a68a8556474d060ab2e4b25441404b9311ca4b926cd155972909a2ab2ce9a2a1965bf64a872cb92f59175
  | 5, 4 => 0x97259131ab25e32541565c988e552cb92c8d11592a8d950ab295212a15551d2a182acb9315913592c90990ab254a12a1564b2544c2acb64a920e597250992aa025c9742924bb64682acb88c92095
  | 5, 5 => 0x6484d060ab25921341164b24c282acb4268a86592c97260ab2e4c484e964c57ec82ac990f592e59725bb234b2e4c7644564b254442aa43454305592c908a0ab2d92a485964c576c82ac98901a055
  | 5, 6 => 0x972592e22a025c988dd24be64a82acb92c9512592fd9190ab262344c1565c97ad152c94c68a855930591d0ab25a24141555212a182acb64a898e592a909508b25bb2541564c468842ac94268a855
  | 5, 7 => 0x12e4c480d164aa44542ac988c92855931deb20ab262323e1565c96ac90acb9311baa597262343ab25eb2341564bf64b82acb92c93a15
  | 6, 0 => 0x930992a4815804b92c9511592d192a4215a5c964a9211692f592a4215a4c464a930569f2e4b24269804b92c908a5972592a4861a5c9649108a697262324215a5c964a8f856012e4c576c964ab5490a85697262bb6491804976c95055
  | 6, 1 => 0x97261325485a74b92f592a693121324815a5c988c9305692c921a0a05a4b256a9085697259241415804b9315fb25972592e4815a5c98aed92a6972591d3415804988d1205597263bd648580494868a8559b2e4aa4255a5c964b96a16
  | 6, 2 => 0x92c95aa4c15a5c98909921692a92150a05a4b25aa92056012e4b764a9664b931192469725db2541580496484d05597256aa4855a4b24884d0569311a2a4815a4b464a93056972592a3615a5c95474a856012e4a1345565c94884d156
  | 6, 3 => 0x97261b25491a5c964bd52469d2e4b2543d804b92f992a59d25fb25415a74b92e992a60125926341564b24c90d0569725a325475a5c97ec950269b2e4bd64a9a5c988d1205693119240a0d80495484a855972521a2a15a4aa4884a856
  | 6, 4 => 0x97255212a15a4c46491005697262436491804b931191f59f2e4b2608da7cb92c97216972603464a9804b92f591a501255262a1565c968c921a6012e4bf64b965c96484d0569725eb24869a4aa4c90a8569725eb25445a7cb92c951e6
  | 6, 5 => 0x125fb23415404b92e991a592fd9243415804b92c919a5012e4ae4255404964a910559726232547d804b92a9115597259263415804b931deb2592c95264215a5c98ef5924692fd92b541580497ac95055012e4c4649964bd64a92056
  | 6, 6 => 0x12592a461564b364a92056972592a482d804980c9505501262323a15404b9311a24593119243a15a5c98ef592a6012e4c4646d66c988c920569725a325485804b92c8d0f597255262a15a5c988c952669d2e4b2547d804964b90855
  | 6, 7 => 0x9726232482da4c464a8e85697262345491a5c968c95266972592a4245a5c988c951b69b2e4c46485a4bf64a8281697263325491a4b15490a8569725eb25415804964a8785592c972a4215a5c97ec909a60125d32541565c95ca90956
  | 6, 8 => 0x12e4b23e6965c988c920369b2e4b24829a5c962a90956972592b54998000972623a4012e4bd64b965c964b908569725fb23415a4bf64a908569f2e4b2547da74b92ed92a69d2592a3a15a74b92c951b69d2e4aa3a55804b92c90975
  | 6, 9 => 0x9725eb25ca9804b92c931a592d192a3a15a5c974c9505692fd92a0a09a4c4649028169725db2544da7cb92c97246012e4c7648567cb92c8e9a6012e4b964a9404b92c8e8a597260325415a5c96490e8a697262323a15a4b262a90856
  | 6, 10 => 0x9f2e4b24669a4b46490d056972592a3a01804b92a931559f2592a3a15a4b256a8e8569f2e4b25471a5c97eed91a69d255242a15a7cb92c951b601262324215404964a8f85593119244215804b92a8f955012e4c474a965c964a87856
  | 6, 11 => 0x931192a4215a5c97ef192a6012592e4815404b92ed91a5012591d341565c976c921a692c921d3415804b92b92155012e4b23669404b9274d1559b259243415a5c94874d15697261325475a5c97ec951369b2e4a43455a4c068c95056
  | 6, 12 => 0x12e4aa365565c9890991d69b255242a15a5c97ac909a69f2e4b26091804988c9305597262bf76c9a4c464992056012e4b2544d674b92a9095697259243401a7c96490d05692fddb25415a5c97ac98aa6972592a484d804964905055
  | 6, 13 => 0x24bb64a920569b2e4b24269804b92f192a5012592a361565c978c95246012551d2a1564aa4874a856
  | 7, 0 => 0x25c964a87a80972592e5485800092fd92a0aa0004b92e992a50125fb254902b00012e4b2548d400097262323aa025c988c921d6012e4b254982b4b92c95264815c04d972623248c0004b92c9721500025c97ec8d2809725fb24869a7cb92c98aa48e0004b92c95225
  | 7, 1 => 0x25c964a8facb92c98aa4815c04988c95240ac025c988c92216012e4bf64a82b4b92fd92a4815c04b92c98aa42c0004988c92055012e4bf64a90b009d2e4b25475a74b92c95243ae025c988c951d697262325490eb8092c98aa4815a6cb931192a48e025c962a92156
  | 7, 2 => 0x13e5c96490d3009725fbb64a98000972592414a025c988c95216972623254910b80012e4b25c91404b93119240ac0004b92c8e9a5012e4b24874d3009b2e4b248698000972592a4ca0274964a92056013e5c964a8eb4f972592a4875c04e97255242ac0004b93119215
  | 7, 3 => 0x12592b54902b4b931192a4815c0009725db254a0004964a8e855012e4bb64a9230092c95243a158000972592a36a0004b92a8e95501364b254902b0097255243a55804d97255242ac027cb92c95236013a5c964a90b0092d192a4815a7cb92c952446f3a5c964a92217
  | 7, 4 => 0x12e4b254742b00012e4b2426965c964a921d0ae025c9649109a600024aa48542a8097262426491a5c968c95240ae027cb92c952169f2e4b254910b8001259243415404d972592a42c0004b9290d155012e4c264a923009725eb25485804b92c952400c027c964a92056
  | 7, 5 => 0x12e4bd64a9234b92c95244215c04b931192440c0004964a93055012592a4c902b0097255242a15804e9725fb254d3a5c97ec9524700024b254842a8097259243415804964a92210ac0004b92a90955012e4aa4884ab0092c95240a05a5c964ad5240ae025c964b55246
  | 7, 6 => 0x12e4bd64a9404b92d192a48c025c964a90856
  | 8, 0 => 0x12e4b2547565c964a921d69b2e4b25491a74b92c9524697262325491804b9311924597259315491804b92fd92a59725fb25491a5c964a92056012e4b2548565c964a92216012592a4815404b92a92155012e4b2486967cb92c95246
  | 9, 0 => 0x4b92c95245
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x500050005000505000000ff000004000400cc00cc040004000c000c03000300ff00ff0300030003000303000000ff000001000100330033010001000300030000ff000000ff00000000ff00ff00000000ff000000000000fc00fc00000000fa00fa00000000aa00aa000000000f000f
  | 1 => 0x55005500ff00ff550055005f005f550055005500555500550050005055005500000000330033003300333300000033000011001100ff00ff1100110033003311000000ff00000f000f000f000f0b000a0003000005000500ff00ff05000500370037050005000f000f05000500070007
  | 2 => 0xee00ee00e000e0ee00ee00cc00ccee00ee00000000ee000000cc0000cc00cc00ff00ffcc00cc00cc00cccc000000cc0000bb00aa00330000ab00ab00030003aa00aa00ff00ffaa00aa00fe00feaa00aa00aa00aaaa00aa00a000a0aa00aa00880088aa00aa00000000a800a800a800a8
  | 3 => 0xfa00fa00fa00fafa00fa00f800f8fa00fa00f000f0fa00fa00c800c8fa00fa00000000f500f500f500f5f500f500f000f0f500f500c400c4f500f500000000f400f400fc00fcf100f100f300f3f000f000ff00fff000f000fa00faf000f000f000f0ee00ee00ee00eeee00ee00ec00ec
  | 4 => 0xff00ff00f000f0ff00ff00cc00ccff00ff00aa00aaff00ff00a800a8ff00ff00000000ff00aa00ff0000ff000000ff0000ff000000000000fe00fe00fc00fcfe00fe00f000f0fe00fe00cc00ccfc00fc00fc00fcfc00fc00a800a8fc00fc00000000fc000000fc0000fa00fa00ff00ff
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x307fcc000604200148328ead6206a4d800608000060500444202050e0207149230c04400068ca019ccb040c0c204cb88304044000604200948b000c0c2048a886abffe00108b805c86ffff7fe0037f7f023f9a0000010044024b8f3f2003347200208000000100440202050e000314124a3fba0010030044024fbf3f20033477023f9a0000010044024b8f3f200334727e9f7e8019aae99b9dfdfaf1e048eb6d6abdfe00108b805c86ffff5ee0035f3f00208000000100440202050e0003141268806400108a801884b47040c0004b0d4a803200108b805c86cd715280015b27420012001083005c86c9115280015a26223dde000001004c02fb8f5ee0031e3a
  | 1 => 0xfbffff111edfb6dfdffffffff237ffffbbffff110e5db6cf5bffeffff237bffbb9ffed110e5cb6835936eead7236a5d999c221110e5cb683590460a11234a1c1914201110e543683590000a11234a0c0cf3fba40d8635564334fbf3f349b347781208040c04114642202050e14931412ebbffe0018cb945c97ffff7ff0137f7fcb3fba0018431444134fbf3f3013347781208000004114440202050e10131412327fde000605204d4afb8fffe207befa00208000000100440202050e000314127afffe00168fa05dceffffffe207ffff7a7ffe00160720454a7fbfbf6207b4ff327fde000605204d4afb8fffe207befa327fde00060520454a7b8fbf6207b4fa
  | 2 => 0x54c001fff7beebb3ec0050800fecc18434c045ffe7bcebbbecb040c0cfeccb88144001ffe7346ba3680000800fec80800040017fe6140220600000000fa400807afdffbf379faadfceffffdeeb67dfbf30c045bf279caa9bccb040c0cb64cb880040013f26140200400000000b240080852080eee1615d642202050e1ddb1412063f9aeee1214964224b8f3f2dcb34726ebdfeeef1abc97ca6ffff5eedcb5f3f6e8076eef1abc97ca6fd7152cdc95b2f460012eef1a3497ca6c911528dc95a26440000eef1a24930a40010000dc84004040000eee1a04938a48000408dc84a00040000eee1204920200000000dc80000440000eef1a24938a48010408dc84a04
  | 3 => 0xcf8033fff9fbdffeb7cd71529df95b27cd8021fff9fadfbab58470409df84b05cd8021fff9fadfb2b50470001df84105858001ffe9f8dfbab58040409df84b00850001ffe9705fa2310000001df80000fdffedfffffeffb3fd36fead7ffee5ddddc221fffffeffb3fd0470a11ffce1c5b5c245ffeffcffb3fd3040a15ffce1c8954201ffef747fa3790000a11ffca0c0fdc065fffffeffbbfdb470c0dffccb8dcfbfbbfff9fbdff6b74fff3f3dfb7577efbdfffff9fbdffeb7ffff5efdfb5f3fcf8033fff9fbdffeb7cd71529df95b27cd8021fff9fadfb2b50470001df8410576c057fff7bfebffeef951d2cfeddbae74c045fff7beebbbecb050c0cfeccb8c
  | 4 => 0xddc221fffffeffb3fd0470a11ffce1c5b5c245ffeffcffbbfdb040e1dffcebc8d74213fffff77fffffc911f39ffdfae6d54201fffff67fbbfd8010e19ffceac4954201ffef747fa3790000a11ffca0c0856081ffe7755f646202050e1fff14928160817fe65516646202050e1fb714928140017fe6541620600000001fb40080fdc065fffffeffbbfdb470c0dffccb8dddc021fffffeffb3fd0470801ffcc185b5c045ffeffcffbbfdb040c0dffccb88fdc065fffffeffbbfdb470c0dffccb8dd54001fffff67fbbfd8010c09ffcca84954001ffef747fa3790000801ffc80808140017fe6541620600000001fb40080efbdfffff9fbdffeb7ffff5efdfb5f3f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x20000510801a0080a00800032060058b2e92f757ce9baf8da17fc567736575f92682e3404809aa8ca1270566126430a12000830008080084a0200106006020abaf92ff7feebbffddbd7fe5f77bf777f081000c38a03250501c0820912892070b2f92f777ee9bff8da57fc5f77b7575f208101417869205010058c001610145500000041080120000000800012000050480400888006400705a802200048a820b2e92f3474e89af8da177c566536570fb2e92f3474e89af8da177c566536570fb2e92f3474e89af8da177c566536570fb0e92f2474e81af0d0177c564530570790e12e2020e00a30400754524500520612000830008080084a0200106006020a
  | 1 => 0xb2e92f757ce9baf8da17fc567736575f320809755c89b0c8da12a8147236075b220801555c09b0c89a10a80432360559200801455c0930c09010a8041230055100000041080120000000800012000050289101c3fa6b255511c58e0916993475209101437a69255010458c0916911455b2e92f757ce9baf8da17fc567736575f208101417869205010058c0016101455b2e92f757ce9baf8da17fc567736575f5f16d8fb8b97e50f6fea83b9facfaafa4d16d0cb8b17650725e883a99ac9a8f0b2e92f757ce9baf8da17fc567736575f228101517869a0581a058c003616145d120008710881a0084a0280107206025a020000510801a0080a00800032060058
  | 2 => 0xcdfff68ea7765fb7a5fd77ef8de9f9a4df7efebe8796dfafeffa73ffe9efebaa4d16d08a8316450725e803a988c9a8a0977afe3607909fa8ea5271dfe9a7438af7efff3c75fcdafafe3f7df6ed76df8fd76efe3c0594daaaee3a71f6e966cb8a976afe3405909aa8ea1271d6e926438a6d97d1cbfb7f655735ed8fa99ed9bcf54d16d0cb8b17650725e883a99ac9a8f0ffffffbef7fedfffffff7fffedffffafffffffbef7fedfffffff7fffedffffafddf7feaaa3f64f3765ef57fbcdc9faa6cdf7f68aa3764f3725ed57eb8dc9f8a4dd76feaa83964f2765ea53fbc9c9eaa24d16d08a8316450725e803a988c9a8a0d5e7fe2821f44a32642f55f2cd40da86
  | 3 => 0xfdffffaef7fe5ff7f5ff7fffcdf9ffa7fdffffaef7fe5ff7f5ff7fffcdf9ffa7edfff78ef77e5ff7b5fd7fef8df9fda5dd7efeae87965fa7e5fa73ffc9e9eba24d16d08a8316450725e803a988c9a8a0a2e927557c69baf89a15fc463736555da0e927457c693af09015fc4617305555826826550c01baa88a10f0463326415800000041080120000000800012000050b2e92f3474e89af8da177c566536570fa0e927457c693af09015fc4617305555b2e92f3474e89af8da177c566536570fb0e92f2474e81af0d0177c5645305707a0e9270474681af090157c4605305505dffffebea7f6dfbfefff77ffedeffbaedffffebea7f6dfbfefff77ffedeffbae
  | 4 => 0xedfff7cfff7f7ff7b5fdffef9ff9fdf5df7efeff8f97ffafeffaf3fffbefebfaddf7feebabf76f3765efd7fbdfc9faf6ddf7feebabf76f3765efd7fbdfc9faf64d16d0cb8b17650725e883a99ac9a8f0ffffffffffffffffffffffffffffffffb7fbff777ff9bff8fa57fddfffb757df0512d0430b112500204081899a8100d0ffffffbef7fedfffffff7fffedffffafedfff78ef77e5ff7b5fd7fef8df9fda5df7efebe8796dfafeffa73ffe9efebaaf7efff3c75fcdafafe3f7df6ed76df8fd5e7fe2821f44a32642f55f2cd40da864506d00801144002242801a088408880b7ebff3475f89af8fa177dd6ed36578fffffffbef7fedfffffff7fffedffffaf
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x208200000008418000000420a000000210400000010818000000840800000042020000002100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x488300000024414000000c20c000000610500000030820000001840c000000c2040000006101000000308000000014418000000a20a0000005104000000288180000014408000000a2020000005100
  | 2 => 0x708280000038410000001c206000000e102000000708080000038400000001a20a000000d104000000688100000034404000001820a000000c104000000608180000030408000001420c000000a105
  | 3 => 0x40310300000244418000012020c000008d105000002888300000140418000009a20a000004d10400000268810000013041000000982040000049106000002488280000048418000002220c0000010106
  | 4 => 0x14011030000a008814000480c40a00018122060000c0810300006038810000301c404000180c2040000c0610100006024818000300440a00018022040000c0110100005038808000109240c0000812206
  | 5 => 0x1a249028000d038814000681840a000340a2050001a031028000c124814000601c40a000300a20500018049028000c018814000600a40a000281220600014081030000a018818000500c40a0002805205
  | 6 => 0x202690200010134808000809240a000400e20500020031010000e1248140007018408000380c2020001c051028000e024814000700c40a00038052050001c029000000e00881400070044080003802202
  | 7 => 0x242610200012124818000909240a000481020600024061028001203081000090184040004809206000240490280012014808000900a400000440e205000220710200011038808000811a40a000404d205
  | 8 => 0x920410300049008814000b09240c00058112060002c0810300016024818000a92040c00054502060002a0910300014244818000a0a240c0005012206000280510300012240818000911a40a0004850206
  | 9 => 0xaa0810300054048818002882040c001440e205000a2061028005103081000288184040014402203000a2011010004d038814002681840a001340a2050009a049028004d008814002492040c0012410206
  | 10 => 0x12a0910300095040818004a80c40c0025402206001280910300091040818004881c40a002440c205001220110280090024818004681c40a002340c2050011a031028008d008814002a92040c0015412206
  | 11 => 0xa11a031828504d038c14282681460a004540a206002282490300114028818008a01240c0045002206001a024902800d0024814006800a40a0034005202001a001102800d000881000680044040025450206
  | 12 => 0xc01403183058d0024c142c4881860a161440c3050b0920718285849030c142c2480460a16030493050b018051828580c018c142c0481c60a16024063050a81c249828540e028c142a0700c60a142340e305
  | 13 => 0xd2280498306814244c18340809260c1a0400a3060d0200318306494144c18324802460c19240063060c8242498306412028c18320900c60c18454493060c1220918306091018c18300509260c1802812306
  | 14 => 0x4a80403182a5012130c10b28a01260c59254103062c9280898316490048c18b24802060c59240023062c8284898316410048c18b20801460c55340093052a922061829540c038c14aa0601460a5503009305
  | 15 => 0x4c80c0918326406040c19320300460c99008493064c8040918326402018c19300889260c95340023054a82026982a540e124c152a0601c60a950300e3024a81803182a540c018c092a0109260a950080e305
  | 16 => 0x8a81824982c504d024c15a84880460ad40240e3056a01203182b5002124c15a80101c60ad40080a3056a00403182a6514008c19322a02460c99058103064c8282898326412124c19320802460c9904006306
  | 17 => 0xac8202418356406040c1ab20102460d58008913068c12a0118346016040c1a300b01260d18028493068c0120918346009018c1a300109260d18008123068c0040518346002018c1a2a0701260b1503802305
  | 18 => 0x2b22482060d5904809306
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 80 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 16 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 80 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 80 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 80 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 80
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
  | 4 => 17
  | 5 => 534
  | 6 => 1644
  | 7 => 503
  | 8 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa22b6daeaf0f21ae86b0aa9d1888163c9b3a191c6106018c568cb1eba62e58db1c2b275ac497b8b7aff82b2784d9bd7495d1baf3cbb4fbf2bc51ddd1bf1c10d0c16dc03
  | 5, 0 => 0x162fb4b1152c5d92150156ca14d4c1b114859de3147e48221417e0181388b3041375aff21324416c12e8129712cddef21201cd7011d8a4091121d7b91110d85410bdf37710ab7239106d8a49100ad1cc0fcce9dc0fb2d6000faed8b80f4d557b0dea3bbb0de99b6a0db6f6fd0d4116be0c5259260c3825810b3085870a5762900a4fc188090f27bf08f4f41a0857ef0808033cda077d2a19075e263d06c191cd06169910060c8c1d05f3c7b205d073d0059ae26c0584f00a054c8362050199f304711eba0446c5e10422ef030392d44e032aa8e802f233e102920837026efb2402479567022d61c2018cc1220112d1d3005678fc00345c9e002460c9000a2d24
  | 5, 1 => 0x31aafa4f315be24631274de830e678bd30a0c9893033593730206dd62f4a2cab2e6dec9d2e06b6102de883702dd5324b2d5dff3d2d54746a2d46355f2cd028b22bdbcbb12bd597632a31c6ad29f2a07429a1c4c5296fc9df292b438f290259c127d29e88276e3af826c9c58a26c515fb264a61ce25aba8232572f2b1252d233f251e20a92516e5072505c95a24b7834e240fc34824068671235e529a22ede5242275798620c163a2208cf6131fef8f781fd54fb91fa26ca71f34af4c1f1a7ba71ed0829f1c58ecc41c1a6ba91bf2fa611ba811c119b85bdb199e97ec196e8aa2194ad43c190dbd61186d1cf41852e94f180dbb4416ea88c31690b7c91649e856
  | 5, 2 => 0x535be450526957a3514044fb50221b844faf73474f735afa4f4656b34eaea72b4ea4bf304dce071e4d1e91cd4ca2455d4c8d2f194b9368984b7a95a34af62e854972bc464847821547af67fd47158b8b46b2891946ab265b466e9c5944f98dee44df5a49447d44bb43e83af9430677d242ded3f742b6341442a80721428ac49a4271236142604fe8422df6b04213c30b41e6fd9641ad38cf4193052a406538923fe1672a3fd28e493fce610b3f50cb1c3e6b5da13dd4c22d3db2dd853d93c2853d365cc33c01ed723b1333e93b05f4a93a8b208939ca50e53905f71b38e73c6c37d2f678356de10b34e06ecf34c4bc0e3493eb3f3401865f33fb310c32689d95
  | 5, 3 => 0x73c6752373c1ac127317d651723fd2ae719f32417184fe9c7174f54c6edb3b786ec107d36da454756d5c52056d03b4086cf58cbc6ce980636c2d878c6bec380f6aab19206a62794769a7a535693e4bfb68ff095068e1699c68d32be6683caf6c68111a2b679919a1678f781e677ee5fc673fae2e66475abc655ccec2654f435c653c8b06640082f8639dcd7361687d5160796da65f6f58625f33e8075f25e94a5f2149225e29e2325df5e72a5da0ed965d5546bd5d466ddc5a3dacd559cd855658f03ca558e08e8458cd8eae58aaefa3589c9147582ed14356b42e1655adc0b455a8ed7454fb893054cbf31b54b51dcc54b11c8d546cf1f7542b52ae53fa49ba
  | 5, 4 => 0x8ecdec448ec814968e6339158df7ced98d63ea258c2e3e308c140a8b8a9f0ea58a77c45b8a2d0a0b8a1862a28a0e1646896765c5881060a78721a71e86d6b4f685cdb9b185b3860c857acc1584bd50d784417e0d834173a3829a1c3982951226828bde8381c15225819e720e80ebbb8e7ff93fb47fe78b327fdf0c0f7f38467a7e5f419b7e36a1b87de3d0bc7dbea12e7da46d897d6535bb7c781e487c50cd647bcd7fce7b18fd157afec9707aea68ca7a9c98e17a7e291279f9d75679ebcb4579e67d3779dcf26479c3550079aa4b307986768a78f8b9eb78de9be7788a1278784d9bd777d579cb7762acc47729f476760113a975a575e775787e8d74798718
  | 5, 5 => 0xaea543b5ae654381adbd9dc7adb696c1ada36a22ad9fed38ad69fd98ad098f4aac319b0dabc7bb77abaff900a9a7b98ba95516c5a807f383a79aaedca7939ee4a747dceaa72d3ebea6abfea5a5f41ddda5e2e6eba542467ea5336d9da4b9666da3e50942a341ca04a2a25d86a0339dd39e59e57e9e2349ed9dd7ca8a9b6627939b09cb2b9ae2d86499c4b799997d3ef19966fb3099630b4c9931df2198bfa3c697504d309744760b9742b34896bef4b896757f83960d12bf955dce07951c24bd93f7b019936795649309032592cf280d92930e7a9242c515921b10c691e26bf69187f1039141cb899122707e9109c0538fee00598facd9a68f1cbef18eff37e6
  | 5, 6 => 0xd3765ba9d29d5c06d23f625cd230897bd1da44bdd0ce7e6fd0562274d00bf874ceb00225ceae02f6cd8f6e4acd0b1dd9cc8ccd87cbd5c9aecb8e57d6cb17e301caa8d65dca8ea2b8c9b29510c9a57aa0c92af7c8c923d893c8eaa68ec8c04766c79da143c78800acc6d26dc1c50a3a1dc4a3b220c491c120c4885a5ac422f0c4c2ac2756c257229ac0f4cbf7c0c6605bc0b5a997c07a3d6bc064b142be0c4c27bdfd7346bd7bb019bc545da7bc2f66f8bb09ccc8b9b2c7aab8ce2543b886afbfb774e039b745d4bbb65011f8b5f8bdc0b5f45640b499fb71b45fe861b36aad9eb2bb93c0b282245cb1ade74db1ab04e8b04307a0b00cb8f1af2cc3e8af23dcc2
  | 5, 7 => 0xf4eb4703f414edb1f1f15a20f150f6e8f150b9b3f136860eefca173eefbdc1bbefafe399ee8ac284ee7c814fee481cb3eddb2775ed79f10bec37944aeb425f2fea0ed511e9936432e9905102e8b64887e7ecbdd7e78debaee6894de0e66f1a3be6653e37e62dbc88e454e215e3df9a78e3677003e2101c12e179c965e11f0408e0f66425e0cf2aebdfcb022ddf28652edee5cef3dd6a6030dd526003dd3deb7fdd2e434ddcf7f54edba25f93db802bbadb7152d9db6a1b1fdb2fc1aadb2b3226db10fe81dac557a8d9ed17c4d9d2e41fd9391009d8ed9da4d8b78a18d798444bd6f873abd6a10e1ed68a38cfd5b25495d577947dd418afe9d40bd394d3b56113
  | 5, 8 => 0xfffbef6effb8ebbfff9ba4eafe8e77fffc534415fbbb983afbb20d67fb901ab8fb50ce77faa89381f9a0422ff99fafe6f870dbe1f8086da2f7f994c1f7b15b87f7239ee8f6e69a03f6e4d30ff668e077f64eacd2f645c820
  | 6, 0 => 0x86ddf550857ef080853abb007ff8e2707ccfd6307c5a52807c55f9307c3c96307924ac2076990ab073894f40719d3fa0713404506f356f306a70c21068ac4450688af3f063c7789063b45a40639c0760566b63f054edcec0537886d0536c5c3052e3160052d2853050199f304fb3e2204f7d11004e71cfe04bbf4cb048e659d044088fc0429b46c03de457103dc2cea03d7f8cc0354b9ec0322b61c031729ee02faf5b502f39b3e02edbe8102e94bd802d38adc028624a5028215af0267e20a024021a3023ef854023080a90211824901f149f501d0fbc601b4f39f01af3993018699b0012a7a2101035ad000feec1f00d1709f00a44c5b005a3ca100141c50
  | 6, 1 => 0x129d7ade128b17b51222951611eb4be711dbd2fd11a9267b11927a6111666b94114edfa1112ba9811110d85410fa0d0a10d7a64f1093e550105457a11048ef5e1028c99f0fd06be30f6cb0860f663cfe0f4d2d030f34a5500efe92320ee294a60ec102340ebf50cf0eae92c10e3447020dced2330dc7bc530dc4b0dd0dbfd07f0d87c5490d4022130ce1d6450ccb26cc0c8e1e120c8ccfdc0c4bebe70c107b9b0ba7247c0b70bf660b52e2f00b001b6b0ab5c2050a89d50e0a79a3b80a6acad70a5f70130a5ad0d40a59f9620a3b91c10a3763c30a14032d09bd7391098cc54909819c360979da6a08f01f9008c9f3a208a2a95808a103420883de4108748adf
  | 6, 2 => 0x1b9f9a8a1b87f9fe1b6ab4221b63bf7e1b53b8ed1b4c1b581b3fc8261b3338d01b31e7b31ae17c581ab892621a8bb1a71a0c435819bd531819653a47194cb75c1934b028191b49bd190dbd6118fbd20918987b0a1869743c1865755f183709d6182830f517ddf1b717cdebd61791e02d175182401744e139173d86c21728e25d171ccee01708e27a16f4f1b316ea88c316b9daf216b331d316a305a31689283815f0ac8f15edbdac15a7410a156d9845153da8bc15262ec615239b91151b5c231517936a15038f21150018be14f4359e14a1966514a064801464d7531437f7bc13cedd8c13cb471613982bee1388b30413665c5212f7772312e20dab12de0bea
  | 6, 3 => 0x28a9b816289a718c28923e76282dfdf628025d7a27f4cbf127ceb06727b801ee27a37fec2735642826fe4cab26f07dea26d509d2269d1cb72691c1fc268b84a62633d7672632d88025be83e12592381325081c3324f68fa224dee4f524bac6aa2462612524281c612411a3da23e5580c236d2b7b235e529a2310a49c22b2576922afdb282287793a224ccb71224ba1df20fb978b20b958d620ad0c6f209568982083d69c20029a9d1ff8538a1fe3d9a31fe3cf011f96f1cb1f32af441ec5ce291ec38f3c1eb7644f1ea95b971e857d451e5e82d01e105b3e1ddbaa261d0a8ea51cf4bd0f1cdcea921cb44aaf1cb04bd21ca195991c719a5f1c59fdd41bbda0e7
  | 6, 4 => 0x30ebe9f930e4494a30db614f30d514aa30b8edaa30b3d6b230a7eb2f30a5c40330a0531f302a215030078c6b2ff94a0e2fa095782f95c6212f923c4c2f89b3aa2ef4fa072eed2e672ed8a2292ebe02972ead1cec2e1176732e0379442e02475f2df89f3d2d9bf17a2d86e4872d58daca2d57a8e52d2b31972d2776ff2d0dfcc72cd028b22cbe81932c80f55a2c5567582c50611e2c40c9022bcad2352bc17ccc2baac8de2b94e2952b5e88fe2b5bf8922b49231e2b3890702b35a62c2b3474472ae7f32a2a7d36b62a732c242a613c952a4887162a1df22e29ff020229fe7b1529f2a07429daddfd29ba338429aa82a929a1abf82995caff293e212228b13cd6
  | 6, 5 => 0x3d0d2ec63d0ad15e3cf962723cc63e913caf5db53c6c10e93c2171963bea60893bd9b31c3b7c5d123b7425473b707c193b604ebf3b57c0323b13407e3aff7c4b3afd95583afc6b2f3a2cd1e83a242b653a1c2aad3a177d6d39f5085a39cf7d0b398b1a153966607738e41104381ca3773818a571379f8a1636a9dfcc36a95e29368ba46636186f2335ce07a035c138e0357f212134df541c349cc1f03475114e342dc5273423a2bd34206d22341f3b3d3409cdcf33d865e533ab820133935ee33385ed6e336e2637336d847a3323789c32c71d2632c387bd32798afa32620738321c7eac31c5221731a733263142d1e9313f26a931010f7f30f2369e30ee27fb
  | 6, 6 => 0x47bc2be147ac06ec478391324768597647583980471d72e44713af8846de753746c319e346abf2bc469ddd254688bcca46753d424648b66046064e6745f17ca845a71a9245a2abe1454afb03453425b4451f6d01450897b244f80d6744708d3444608fe244596e60444753104440e88144375dae43c27db743bfef7543b1f8d343746d06431d830342db24cf42d4d8c942ce16d742c8d91542b33f57428a724c427bfbc6422a66cf41e921ab41d0d00b419bfbf4419304f6417b427f415c441f414438e540fbd31940820797406e0ea3404d29724024898f3fe8a3493fc733853f14a85a3efbf8cc3edb76553ed527903ea522683e1a537e3e1054ca3d5ee863
  | 6, 7 => 0x54b4663254b0ccb254a253b95483b06c53bdbaba53a2797a5396081953083dc552e1831652caadc752b3a50051d790cb51a7f7de517dad62512503d8510aa6c850db4b9650b6276f506f2836505b080a50525975504d0adb502495c9500529ba4fec8de84f7363d24f632d214f3129514f08f1d64ed642e74e74ef124e4961104dfc22b04d85859c4cdae7224cda2d654c6993d84c4a83584c31e22a4c0783024bf6dd5f4bed7e454be44a454bd8a5954bc4073f4bc3ee3f4bbf9fbf4b9682884b3602d64af349ad4ad58fea4ab7b2844aab4d254a938cd34a5a41584a01944149ca97f84957664548fe6d1e48c2877b48bd02b1488490e6486a5d414867aa1a
  | 6, 8 => 0x5d3b13185d10b3f05d0dc3c55cf08ee25c89f51e5c4907235c39c67a5c19007c5c0b77255c0617655bcd7cb65b8e33115b4671635b22da4b5aedaf645ae35aa45ae1812f5ab5f32d5aa854365a85851e5a71a5575a66700e5a5ce53b5a16cdd45a0e3e8e59e0607859dd637b599adaeb599abbaa59852fc05979957f5975fa44595aa6a75956f1e759536b555938144c58dd5fc058ba78b858af2073589022135885583558649411583d7c8357adc6a05750106956a46c955692bc1a5677315d5675be6f564586ea55d25bae55ce76bc55bbd1f455b7b7ce558f964755557d3b554fe537552838bf551996f55510aebd5506f8ca54fa08e454d0587654b51dcc
  | 6, 9 => 0x6a05bd78699eb6d06917108469003b3568dc74d168c2412c6878094267b2938c67aa494b67aa289f6752294967302e5567046a826690e4a766643a246643cde765e2788965a3b1fe6525ea1e64c311d964c170e464a68efe64a2ab3e647b4ba46476d770642fc7de635d927c6345bbf4631afa256307729562f9aef7628f1b65627eee2d62581706621f96b561bc0a15615b8a63614c1bf1612482d9610874d860d4cb9160d2a37f60b7726e6041f66a60023c835fa87ae05fa4ae625f2698d45f2149225ef32aa95eee36fd5ee1ddb35ea031945e583a1d5e4444f25e235c5d5df7ce5b5df5e72a5debfd865dd006335da6b2e95d96482d5d796c975d74691b
  | 6, 10 => 0x72c2b7ec72684e5d7264c1537259347572410493721e3a5471f09e6d71cd77a771be67f071a765697188bc05716879f0715cc9a0712ae8287092f2a76ff9b44b6f8dd8e76f7eb70a6f7c79746f7b9eb06f616b0b6f18f8f06ede49836eb5a9a06eb2bb816e8a1b9e6e81bd776e7e90fd6e77e1796e6ae8286e5dadd46e1f82e46deb416a6de4b9b46ddab4666dcebea96dcb038b6dc3df176db48b046d80e2086ce743656cbd58f96c9cb8ea6c8bd6b86c84d4d26c8104156c7bf11a6c4ca94b6c4a227a6c060c726bbc48866baac7546b42ddfc6b31a3016b2c80576b2551fe6b10fecc6b049b716afd30fa6aeadc896a7909f26a6279476a47fc526a419b8f
  | 6, 11 => 0x7d1252367d0acbc57cfe73177ccda41a7cb261947c89c1b17c74d1967c6955747c5c37947c4c31b37c36f0b57c33dd857c31c6cf7bd85d157bbeb6fa7b8955a27b4e56067ade78307a9c5efd7a870e1a7a7e291279ee888279e67d3779dcf26479acdb2079a69c3d799d72bd799b825c7951efc978b39ca47886a019784d2369783eeb3e783d7976783b20077830125d78015b4077b655c677abb1867763d3de7704a87576f82b0c769a0bdc768f678a764d8c927648358e75f937c87541521875312fac750fb80c74d277167472734574707c59743ab308742a57f4741185137409845b740337b673991315735c6bd27351f4b7733075b772f210f172dbea28
  | 6, 12 => 0x861a382a85f150ed85b147ed85788e3085749d5e8529d4ef84c2d98484567ff784450a71841dca858409242b84059bac83e69d4c83c8a28e83c59acc83a670f483713a92835e8a2d835168c0831070d08309e03f82fca70582b15e4582aa5c5f82a68ba2828649528271aade826cac61822968a88226519682092a6e8202ddc98202c44c81ef71de818d6c90811fdb76811d18de81117c418102e53980ed3c3280defe7c80cd6d39809c91f880853a45807eb3f87ffa33fe7fdfd89c7fcd1dba7fb17ead7f7038d77f5605327f08607e7eefb9157ed5f5267ead96b07e5f419b7e5bb52f7e48ab247df2fb3d7de3d0bc7dc689e77d76d1867d664aa27d151eea
  | 6, 13 => 0x9131775791226676910cf2a890fc4d1890cc08699070db0e906f0317902cb26d9025f7a98ff1e56d8fde160a8f9150918f5f5a698f3bbd518ec9467b8e9c372d8e9581248e6f7b908e36e8ae8e35b6c98e1b83248d6e7fa78d324eec8d27fdf38d1b348f8cea35cc8ce236838cc29b898c88d6c28c6ea31d8c3c2fb68b7ef7d78b6b07108b3ee31e8ae39ac58a95be248a77c45b8a5160ba8a26cf4989d803288998e4a4892b3b7b891107d688fd2e2288e1aca088e0a7028884de5f8882478d8879ef42887443788857de90885191eb8843c1e187ed0e1687e2fe99878a2821876f7bb5870ca37086c04bfb86b315c0865c76df864ae7b1862a7324861f3bd8
  | 6, 14 => 0x9941bca39935f85d9919fc3c98ca0cb6985e433b98150bf797ec6c1497e340d897c97ce997b0ceef97921440976e02e697617d00974563039742a06b97286cc69712c3bf96e0f4a1969801f1967dce4c967bcd37965b16aa965315f2964cc94d963660d196026e0f95c878c09595c064957b8cbf94fbcc7894de16d0949263329474cd53945a99ae9433f36e9417093e93fb6a3193b0ee0093a195a1938cea5d936664a693597e91933be3869339a499932e741e931fe0aa92f2ad7392aa5f0492a92d1f92a7c532928fbc50928e222b9281bf219278e870925ae5bb9230f6c492029aa091fde4a291c540df91c310eb9186e1b9917d56e6917d255f91534628
  | 6, 15 => 0xa21616d8a1d2ad0ba1c733cba1bb7a99a1b8ea04a1b14fa6a194e9fda1394aaca102bb4ea0fdf99ba08dc83ea0848b67a04c43f6a046b7b4a039815ea028835aa022b60aa022ac0f9ffd8ab59ff26b249fcd520c9f6099a69f58c82f9f2d86499f16b0fa9f1010669ef2cc619ed421f39ec9b2479eb2e70b9e854c1c9e7de89b9e7d661d9e1cfa8f9e119aae9deebaac9dc1d6c89dafafae9d9a16619d7984c59d5f94499d4719a69d4560a49d0853d39ccfa1559cb0a2f59c9527379c5db5599bb2b4429b70914b9b2825a99b0a377f9ae95b609ae000759aa3798b9a40ccc19a3a80bb9a2f50189a120f6099db81ea99ad6575998ea47b9984b19e9948b9a1
  | 6, 16 => 0xac3a71beac1b7ddbac159f73ac13686dac0c14ffabee60bfab9bb8c1ab2ae025ab24eb64ab07f9e6aae96690aab57694aa4991a1aa472b08aa1f17b4a99db2dea986dd8fa971f7dca963756da8effd52a8cd4cbfa8c598eda8ae79b8a8865c76a868cd6fa8660624a8099db7a7f781b5a7cd16efa7c0affca7b2b2cda7663cd6a72d3ebea6d49d13a6bd2373a6a4d13fa68fe1ada6294248a60fe012a5e543d7a5e2e6eba5d61b4ba5bbe7a6a5a1cebaa5805eb7a53c1f06a5336d9da4f3edf6a4dab26da453998aa3f876e6a3a39ea2a38f403ca37f42eaa367dc5aa34eb786a341ca04a33da2d4a32547b1a2a6b983a27fe542a258f19fa23aa845a2316b6e
  | 6, 17 => 0xb77cecb4b7661765b72842dbb6f53a3bb679b557b655d6a8b6111f4fb5f2d999b5eac269b5dee8d2b5a802afb585751db56831bab5429f7db511d02cb4ce5c24b4726edeb437223bb3df41f7b364f025b2dd6c68b2d62a82b2c7a6edb2b9644db288f1b5b2662781b24b95cbb22c6b5cb226f0cdb20bc24cb203cb79b1a80326b16f77cfb0f7c90ab07f8b55b066544eb056eb72b02f6405b014c865afec4bc8afe69176afdcc968af45d2e0af299302af291b30af251c53aed2d02cae5fc60dae4b52d3ae459268ae2366cfadffad69adc8896eadb8f506adb498a7ad9b40c6ad7cb2fbad564cd9ad3c9b8aad2a3861acf9502bace8a31eacd132e9ac7656af
  | 6, 18 => 0xc233ca6fc1975268c16b656ac132d318c11bfdc9c0e11911c0bc88e9c0ab890ec0aa4293c0a6e0c3c0932a6ac07d985fc07cb876c0611b23bf6ed6e8bf51e56abf34390abef810dabeb7d13bbeb0c486beaf04d0be7595d4be52f8b0bdfd7346bdf68c99bdbdf39fbdafc548bd7bb019bd5cc3abbcd3d21fbc78e1afbc6da44bbc67f6b4bc50933fbc2b5e53bc07a87dbbf145b0bbd69dc3bbc75647bbbea782bb35b65bbac4576aba93a546ba2ff5aaba2cd26fb9d1cff0b99b6116b98d63e7b98c3202b9853ea7b971fe5db964eed5b930a3b2b9249df1b8c7905eb8c4fae0b8b60586b8b51ca7b89d3a79b87b9461b8785d2ab860bf69b83604d2b78b6658
  | 6, 19 => 0xcbd81b37cb99b488cb7efe93cb5fefc1cb5aa1b3cb31c7a8cb2cac21cae423a6cac213c4ca5cc727c9eed33cc9cccfdec9be4d95c9a42ffbc97375c8c93059f7c91e2eaac8e457c9c8c0d4c9c8951486c87eebe7c83aa998c7fd7dadc7f89a99c7cf10dac73777c2c6fe0feac6ef81cac6c373ccc67ea0e2c662efd5c63a4ff2c635aae5c5ebb755c5da4cfac5c355d4c5c26957c59b3892c580bc25c55bd59ec5595988c55364fbc5467071c5405c58c52c3cccc5195248c4d60b58c4bba27fc487233ac4808260c4621a44c439f298c4050c30c3d1ff8fc3be3caec3a4deb1c3292b51c3126547c2d2d611c29ca9f3c272380dc26a4363c257229ac24460d3
  | 6, 20 => 0xd63537c8d59dd7c8d592d5bdd542e758d52c1209d4df1313d4dd58c8d4cbf294d4915bf0d477fa28d444f47dd3f447e4d35479cbd352c865d3461684d3373da3d331015ed32b7522d2bf8158d2b5907fd2a75d87d2995a10d297d6f4d26aea14d2576990d25637abd23c0406d230230dd2252eb7d220f27ed1ecb60cd1db291ed1cd36f1d1ad889fd18f0089d186c94dd1487ed5d1439eaad12c9684d11b23bdd11262dfd1031aafd0a957a4d0928255d08f23ffd07549d7d0566a08d0554e0ed04a0a15d01e7c13cff24884cfd36617cfd13db3cfaac634ce90fc45ce179da3cdfb451dcdf50f7ccd1372e0cd0127e4ccd98c28ccaaaaedcc286e7ccc262de7
  | 6, 21 => 0xddd85e73ddb2cc51dd617b6edd5bd81fdd528a2edd2f22abdccb1691dc7cbc7fdc766fdadc0cecf6dbd5174fdbc358c1dba643b2db9f10ccdb6b439edb65f815db65e3e5db38a8c2dafba538dac4321fda800e3bda7f9669da6f8831da1729a7da0b3472d9dd29f7d9d34bb3d98f109ad9888009d9252b6cd90f703fd8f9f269d8ea0dc3d8d8709ad8b86ad3d88fcaf0d8491318d83f1e57d838a783d81beb13d80515c4d803c9bdd7d9d4add7c21683d7a391bfd79d4208d79d2005d7655f3dd734ea4cd72b9a76d71166d1d6f873abd6f4df29d6f233fad6d5d4a0d6d4288ed6c95944d6b03d32d6a57379d6a24003d69654f9d69426dad68bc77cd66bc8f1
  | 6, 22 => 0xe8044bfce7d28a32e7900208e775ce63e751421fe728a23ce6ee73aae6e5090fe6cd3756e6a6a3aee652ab42e5d52382e5ba5d1be58d111fe5812b16e4bbc9a4e480dc81e479f0aae449043ce428437be412ec06e4104251e40d7d14e3d44b0fe3be3b3be399d459e3884a6de2edf6d6e2ec55e1e2ddcbc9e2c729f6e271411ae2706208e24bb574e244d406e23d7b71e1fda2c4e1f6f765e1c33790e145df22e127dd76e1103b34e0e79b51e0afe1cde0a9d32ae076afc8e0079b7fdff1de73dfcfc096dfcb022ddfc8ea17dfb917d1df67f1c6df48a68bdf4437dadf0fade0dee2576bde6cdb67de6bade0de66f858de421236de2b20fdde1e2226dde09228
  | 6, 23 => 0xf1092400f106cf25f104f168f0ed9ce9f0e9b9acf0d580e4f0afd4c1f0a9f2e2f0950fbef07fa42ef05af2a0f0558296f04cfc7cf0447a19f032c8d7f02c95e1f00d4445efe94cedefd6fd99efbc39a3efb90d7aefb49827ef8b011feefb59eaeef9c3f8eed24983eebc5e68ee94fa1cee428bf4edc0be9ceda75e71ed78c418ed49fcceed29b201ed1a66b6ece619cfece08e9decdb408fecd1b5bcec9ee339ec7f7795ec5d05b9ec5c8e22ec4a394bec459850ec425a7dec3d0011ec22cc6cebe70b89eb8c2726eb6e3707eb48e756eb2e9905eb146560eaf17a21eac62198ea9d81b5ea750777e9f69c2de9dc6888e975e829e816cfbae8123d99e8047b64
  | 6, 24 => 0xf89ef29ef89d50f2f894b6a2f892efc0f88edcd3f88ba743f8300761f80ebf75f7ee39fdf7afd49cf7815b18f77ee9b5f75bdc30f7570b67f6faf631f6e827cff6bc4eb8f6a4ca62f69c3755f66b1bc9f65b8d9bf6244c5bf6188efdf602f495f5ff72f7f5ecb87df5eaf40ef5de9f5ef5aefc29f58d91c1f580a1dbf5783d95f56e2e18f55513d9f53400e4f531418cf503ebe6f4fb4fa2f4f3f52bf4c72bf4f4776c54f4354947f4241cc5f4161f96f4151af0f411dc36f3d05ae4f397ec04f35c14a9f3599964f34a13e4f3499c12f3341342f332c6c3f310cc46f25160e2f231540cf1f15a20f1d975e8f1b49c84f19d33ddf19a68dff167fb2af12d6722
  | 6, 25 => 0xffce7561ffaddd4bff9dbde6ff9b6fb6ff8d2259fed635d8fec77617fead95f5fdefd549fdce210afda150d8fd5ac19dfd3bc33dfd31d626fcd1ef96fc7a1082fc739021fc6186b5fc5995e8fc454104fbfb933cfbfaab0ffbe9862bfbcf5286fba6b2a3fb901ab8fb839eeefb15bb1dfaf51d4ffac7a86dfab4a6aefaa6640efaa30345fa76578afa75f176fa4dcb08fa3ca624fa22727ff9f9d29cf99fafe6f98c9d46f980cc89f8f6233ef8d9c378
  | 7, 0 => 0x1bda94ab1bd8c2d11b71fea31b3fc8261b3338d01afb6b131af51e6e19d0e52b198658c9185a3515183709d617a9b9cb176dd385176ca1a01760dd5a16ad550e1617511115704800156d8568155351c3153da8bc14a6b2341485fba7146a710a13c367f913c0a56113a671bc110cd5c310aca41e1085cab81065ccb2105f56e31028c99f0fa80a5c0effc4170e7be9980e50dca60cea776a0cc71c2a0ba228d008c0a32108a2a95808922b2d0728131f0713c31a06a9707f066ea6de059a60b204e4426f04c1c6d7044a20d503de45710354b9ec02faf5b502f294c3029d40ce026fef6e023080a90211824900dc434200d5415c00d1709f00c30f6700513693
  | 7, 1 => 0x3bdaaa453baaec023afeb71c3abf37753aa3c6ac3a2dca3e39f23b4437b848e437b716ff379ce35a36efdfdd36a95e293660e9cf3639c19a355327d834b409c8347e308a341dbe96336d847a3368b7d333531ba1331263253270de8f3262073831e2157731c0a47331010f7f302eb0762f542f782f28a1762f0d06222e91394b2e81d06f2d73b74a2c2660292b2435282afc17e62aa13bac2a6e16e52a0579872932dee32911a7e127486ede26f831bc26c954fa2693b26c25dd97ca251c74f324cfb63c246f6b23246780ac235e529a231ed2f321ce839f216887d120fda0a31fe4139a1e286fb21dfa6d7e1d3ac5341cddcc081cd880781ca84b1a1c317767
  | 7, 2 => 0x5d65a0475c49ea615c4907235b852baf5a37d1f35a08050059d128af5996289b5990c8e25970e6a658aaf33858aa7b66588af1ec582448a857e3e8db573a553c56baafed566a035455bbd1f4551d2ee9551d18f7550dcfe654e58f1d54cd25005496da985496adee532044f953083dc55246f9235245951b52442b2e51b0349f4f577b814f3d47dc4e90445f4dd5ab314c28cb2a4b26645649a9e3904973cb5a4943982c47cf14f847bdbdb2479e5ac5463ad9dc462234f14560d26644a985df446534ef439cd63642c499aa42b854e842761fdd41ebf2ed416dcc4a40c6c3393f5ab9a13e3416ee3d7cca673d22f5d73ceab78b3c701abe3c111c863c031f57
  | 7, 3 => 0x7a25900c79d197a0791a63dc78d1490b7878b0057824b79977cdffa477779b60765aec5e75a9ceb27594339674c71c52744f3158744373fa7409845b73a322927342a81b73259031731eda2872a25151725ca4547171fa21704adfe86fbbb0286f8996196f719c506f149ea96edab9be6eca933f6ebff4bb6e01e2966de3f2776ddf7d246dc599e96d263ee76d05db7a6c5436476c3712706c329d1d6c14b6a06beba3996b454bb36a06ef5d691c5f1e68c866b2676f7f17671b86ab663d229665e65ebd65d3afb56553873964ad2e2f63bdeb6463a6a73262457c0660769a7160490beb602887c16021dc625fd736de5f12804e5e74fc5b5df3cf145d7bdf54
  | 7, 4 => 0x996aad2399324fa5992e50c8990c61559661eed3965315f295f8d0d395d4b45e95686bbf9553c75a94777ece944bf0cc941ee1eb93bb1ec893a6e75391225c2090aa027290494c0c8fd40b788f3bbd518f028b4c8dfb50e08c5f2bff8bf2a1508bef95da8b0cbb428a68fb878a42b5d38a3b60988988fbb5895fdb3b8936babe88d2dd728885b5d1886248c087e8588e87ac813386d8d5ca86b568b9869f6fdc8672ae148544b8f78399aa598322b60d826b6df982112b268202ddc98175d606811e803b80acfaac8092c707804ac929801eba6980055dc77fb17ead7f3410367e049ea67df95a5e7dc654b37cd87af27c1aba467b2b9aeb7aa7035f7a847ae5
  | 7, 5 => 0xbe4f6e8cbdf21882bde63789bdae4142bd073831bca28e85bc45387bbac38cb1ba154586b944f33eb8d9af2eb86ccb8db843944fb842626ab52035ecb4d44326b2fba125b19cac3db1990b34b14e5d99b1452999b12f08fdb0f20223b014fb2caff00714afec2b2daf45221cadf37a74add0b0a7ad08d041ace8e794ac2e5e41ac2d2c5cab525bfcab3c078dab07f9e6aaabda57aa817e3aaa804c55a974081ba912d827a82ef62ba7c72814a72ff670a6dc21d3a6bd2373a5e2e6eba52812d9a3bd1d10a3330130a2103d09a1a05f13a1862129a13b8999a1388df3a1296037a0dd3c669dbf802e9ae7da409adf2fac9adb30cf9a0bd27b998ea47b997e9dea
  | 7, 6 => 0xe2a34922e23af241e1a3ef14e0ba0062dfe6ef12df866f60df4f67d6df48f99fdf0d205bdeffb08ede3a0f0bdd52d087dd1e0fa6dbfaeb30db712f9fd90bc9ecd891550bd887ca38d7c5a0a7d70f8264d70844bdd6daea31d632c631d3e29ccbd3806238d37d4eead33b93bad32be2dfd071de20cfe2c6eccf4fe8d5ce7d3e72ce77efd8cda308cecbb06a99cb6151a6ca21c25cca038a92c978fa51c8be71d0c874e255c6d401cbc635aae5c5933e73c53e9485c5109df3c5095a34c4a0223fc3e65e6cc3d1ff8fc3cd90dec391b47ec2f34238c24c3ed9c2251f88c222b1f1c220b0d7c1ead472c0f8fbd4bf95a6f1bf6f1de2bf4c1bcdbeadd278be98f3a0
  | 7, 7 => 0xff3c613eff2f633bff286155fea998f5fea4568cfe51a01efd51f139fb295814fab4a6aefa943a71fa86fca3fa7716b0fa5cabccf8e75a6af8ca36a9f8c743faf64c3086f56c9b62f5231009f4397aebf3a1be04f3763002f2afbcc5f23c6a10f208b3b4f08f8a09eff69d78ef87ae9def660529edb8bde4eda75e71ed450fd2ed43ddeded2c5104ece08e9decb5009bebfc2520ebfa7e6aebea078febabc705eb83014deb33ae96eb082094eadbf83ceac79de7ea8085d1e9a5e9c5e96a037fe9576554e91abde0e7d6134fe7aa854de618545ae55b1352e350cf1b
  | 8, 0 => 0xf150752eede69525d9b010acbf98b147bef1a836ba2e0454a5e2e6eb9661eed382092a6e6e21827567d0cec244608fe22932dee32659db282352f7d61249c6e80ed4e76f0893e084003c1023
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x63083b964f44c3c9f873789acf42e349d4e698
  | 5, 0 => 0x60338469a121a6052060390e711711bc442e60904e66139bd88ec285841c2b45942821105a11188e74d319e2011731db4f13d041349f5a3882646879291ced223bdc50f42c5c90bf
  | 5, 1 => 0x4d43a16734d46e1201399a0d4b20d9120f210842198ed3fb0c126839935e21272040207a671a13047861a5227a13024f50d45268c2c54d32532ed789e05e74242b0c2f008219a869
  | 5, 2 => 0x3305e201763bc5906109b92071f118bdaab27b33596c12d0a8309a87ac9e6104d0a810726685d64f865111922e349a5c82b0bb192e66269f804b231804181178870dc0204c313425
  | 5, 3 => 0x80849c2d739b0c907a672352e4a75b2ceae81127dc4b46eafdc29a1f920c30b04005c20882c360e6f652c934e37ebc50f006b1cd68f16125c544a4c89054b22401d208b4c8a8d310
  | 5, 4 => 0x7b4545873151e99af07f8a83209171a532e62432930fa8c021a4767280826f74d121c8095c9023869860a884f14b9be1d0c39ae0224f7c832126e1618dd8f6081e9c4174d1aa10ef
  | 5, 5 => 0x16801650f868adea69258b4d2730c34186f53ec798c6e031505cf3133f9342b642c53469153ed309a1539088d373bcdd417169a6401716931986960c08f2cf7b129846308068a423
  | 5, 6 => 0x12311b87a1791e1602783c44065603bc861737bdd7ed5889cd82517b34490d883268950a3a9f010cc39389b6531246402e10d92132c73ca5cdebe30b8df00239b8d7a2439ba4c29b
  | 5, 7 => 0x66b5d5cdf34bd4e6f161b29ea0d34261cc7a8b0248ee472b80f4c8664484cf182a6894b4301110ed133a6890b1089a420d639a69b24879b0934e015ac934ce821a63a2262bc4266f
  | 5, 8 => 0x1c22b5f04a282e30b797a2e72469f11359008209724a69c622
  | 6, 0 => 0x1200150740505c440c020905c2d338903c563daa04801090405c1a2b2c53e2e33090122416065040116a7c7c00500ac5c9b408e05ca54e09d1e520802858b430030100c460044404
  | 6, 1 => 0x1c89006740099c3a73160005c2432a48185645124365d120408256088b80067438b0b21b08108563701144042a540cc18a8150086c365b9a4e8001701c5c0c1616006a756888ca2c
  | 6, 2 => 0xd938442d2c8913c46520ac18a8381dce09b0000158b12b10cb0541713456001200c5a2a2b96032862d0acf6024b898eca143090ac11069d000013800cc4240081ce801011980e17
  | 6, 3 => 0x1711c92240a158e632000b0b06208064446f1720d502e2ca38aaa900165502e10a44586744090482354268da010d81c00233a01c08191b26d6e1000a6c48220dad0c05926808dc01
  | 6, 4 => 0x11804f400289c80e1338890467138810fa2c381b032593e878cc2e12a6c00a7062d458a10181c5c2e4d8880257062a0002a2c9d0e22416088b08e0e0048a59018911c622b194222e
  | 6, 5 => 0x2c81c343c122ccca962716024672c848b409019ec3874398b448583b968ee6d11a5024ab018441401110445603119c0ee0c110040213171990a2c3329c8a84538b8d8451594c4845
  | 6, 6 => 0x3c05c006236848c46700041689a301411c22340b8487a1200018031d238cc1b2202c922238138be243413836a73a10d52103a00c48471697c602f5b189445917014ca304d96566a8
  | 6, 7 => 0x4a80d500f011dc5c8b11800b412051c856510619d3633179a844053a0900024000a8e601339994e18042a0e820150884866380ac181b0e0b806712699044070d8489a223a0e1265a
  | 6, 8 => 0x3a0800e2f23a1c488e008b820740189044a84d0008624388b8c22711a556a01321441624448205c251500c18442c824088900ac8184d0026c0000191a85c6528001466a04ad80e8b
  | 6, 9 => 0x3f2d8b47b079b4009b001342067059a87e4d1b808cc2e172d8aea70e000aa92391c16c2a549c4222e17890580a3406c587209160361205180480b15aa02e1b0da1c9a654701c0e0a
  | 6, 10 => 0x57a64aaa23a1111c0130000029b352a0224d252c05424540b448615c8acb419171ed5256060b8b4242c9ed5049399c0cc4826824d89b0388800813b85c560d2ca3964002ba7c08b4
  | 6, 11 => 0x4701058105c9000266228ac0217170254e66059b85e045c088080c098891c7159064500127974aa0c0c1dce82e3a0b8ac10060d8e8991606450330c80d0c665304d3a8e120900a2e
  | 6, 12 => 0x4d0405622538a85c002c801482e2500824224da38e20819890d266159dd362f061087a9f3d9f40e450d8b89a080b888021a1516004011f86c9a221b2dd36b90c1c8240138138b40c
  | 6, 13 => 0x5b0280e242b031329b1600c047317a3d6696131689c0c472883261088b8e25a06238ee57091d15c6816250b4094d8a0be6a11800e87b2d09090223084046a3350b80a7d5411ce866
  | 6, 14 => 0x170a85a49162d8c41f0283002b6371885c66152dc18a7179a922030fad4442e330900207121c56611050ac9cb31281424363a2dd66b6121441ab6311585a201a8ac047402030580c
  | 6, 15 => 0x1050b4013a00044bb050096c243b0b4b40d009ec560a2b1a83024000b8a022019a82002348301024552944603061a8ee42121204c9706004143301008205b371093624172352e22
  | 6, 16 => 0x2017126332709014b7119300e1e12088b61000064e82233988b8203500ce4714d870ca9511010a42d54800b400030311c1b111f45c6a001602c2b11888a21211190ec585b1296c24
  | 6, 17 => 0x2d1ec560c52028b459519a03602370b402224721150010c1a4022b3926848b600090c458130696c5e3101c8817330904a45051680e245995c44b52d1380424228a12a242f2485e65
  | 6, 18 => 0xc960985a3d8016e013e1d16c1e2b03c462c0019c10a838804ec2432968d001010b858015e0906c55398005c1e038a938991a090406717024d4474084002a508015382c538b48497
  | 6, 19 => 0xe1745e181400c181b229d002b6029885c5d0200448221600cfa09140a8329b038b04861402ccfa5d080949a9a270905c5633094009b5402846040192d520a000cc180033114f870
  | 6, 20 => 0x2889058223c8005456121149c944d9c8a82e0080422010ca3800a82c090b46a3d864362e1a26d481e34ad85c813511448172d0d8207d398ac0201338ac5e24268213600060b48a1b
  | 6, 21 => 0x1880322407acc026f11164020b3309094742c81d4e45328b038b63ea383008470acce3b051c56c621225950223c86c06581501002a45483144000d8b036384d8940e593eadd502c
  | 6, 22 => 0x3626c5c6a5b18932b35a1609c56062a08a6a0490c4a561101018450c8456a2e5d138660a120b8482417908ee724d2d8c4285496cc4030ba1cd41b540887023161c8200c1c02d0e2b
  | 6, 23 => 0x4a81000af311bcce00178b0f805172b95258058285822160a8022c4d934e62e0199516a94c8485c5927810184e3c810362016a8c48b608864329b0d9f4b2b63101c485a28ad85c19
  | 6, 24 => 0x1aa6c145a061c45c51599601465270c4060104804bc070c164ca5803808102e2726d342a0380018280804c562f2c920e8741206c661b1608cac22289e4485c062b8b0242b1c41417
  | 6, 25 => 0x32a9408670d2d12660352c4500c219c49a3639038ca2a0616448b631000a224588941c2b090885859122d8c4003d1d02474
  | 7, 0 => 0x1e0f0662c090900004090485c2f1e010001206834081e00014660d068103c290680c5215008081a01010547229110086e33110541833010303c2e0000c061e1281036240f0044a12
  | 7, 1 => 0x110e40833010880820020cc782e0901c02121989406011c8cc4a001700c480d120000829068e06629028700e280e8540420128cc3825018087204198042a38008045833198f0483c
  | 7, 2 => 0x6808022f128a43c1b128083802128784a20068e46402010340625038084a00178040429020cc7801000100a021603472041703472020600c520c010e45e2f140cc04200000c0a2f
  | 7, 3 => 0x128347801128344e02020706629128700800008bc022502004042e1e0bc1a201781404020001c040102008003c0e0105e25068941a040a8f01a2e14834000414814240206848663c
  | 7, 4 => 0x10284a01108100227018002801178cc001e1780040040e0644002128045e25000bc02000389008040189008021b80c6e1e010bc061e00810782f0a0a4140105070400a198284e1c
  | 7, 5 => 0x68945e150a8344a031c8a4062f0a80c7004038a43c020200c3c2f020783c040080c4a1e020084a2c020780825010b04a07020640c2f02094083712808042f100b8720a128080625
  | 7, 6 => 0x381c3c0002014040400088082205070142c020302a020003058330e0a0662f178080205198003c3700078701500054580d068f0400a06888080d05010442f020644427018885e05
  | 7, 7 => 0x10481e000482a14010383c27008103c000281c02041601008390f0e43c2c1985436001c80c720c00850002f0c8cc180019878022f1e0043c28008cc401e
  | 8, 0 => 0x140805028140a06020100405010080405028140a05
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_135 roots_135 6 s ws hint
  | 1 => checkCutEntry dom_305 roots_305 6 s ws hint
  | 2 => checkCutEntry dom_380 roots_380 7 s ws hint
  | 3 => checkCutEntry dom_464 roots_464 6 s ws hint
  | 4 => checkCutEntry dom_518 roots_518 7 s ws hint
  | 5 => checkCutEntry dom_569 roots_569 8 s ws hint
  | 6 => checkCutEntry dom_570 roots_570 9 s ws hint
  | 7 => checkCutEntry dom_575 roots_575 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_576 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_135 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_305 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_380 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_464 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_518 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_569 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_570 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_575 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_576 goalM u ys) : RunD dom_576 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_576 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 123 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 123 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 99 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 99 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 (range_split z7_72 z7_96)))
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
def RootG (s : Nat) := ((roots_576.map (· &&& dom_576)).sublists.all
  (rootCheck dom_576 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_576 roots_576 goal_576 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_576

theorem low_576 : Lower dom_576 roots_576 goal_576 10 := S_576.noCircuit

def dom_577 : Nat := 0xffffffffffffffff
def goal_577 : Nat := 0xb0b0a0a0bfc0a00
def roots_577 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_577 : Lower dom_577 roots_577 goal_577 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_576

def target (x : Fin 6 → Bool) : Bool := (795740797428042240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.not, [9]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_577.testBit r.val = true →
    roots_577.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_577.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_577, Avail mask256 roots_577 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_577 hfan 0 roots_577 roots_577 rfl hsup0
  set out := (execN C.gates roots_577).getD C.output 0
  have hout : out &&& dom_577 = goal_577 &&& dom_577 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_577.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_577 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_577 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_577).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_577)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_577).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_577 &&& mask256 = dom_577 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_577 = goal_577 &&& dom_577 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_577, hd63, hout]
  have hncT : ¬ IsConst dom_577 goal_577 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_577 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_577 roots_577 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_577, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_577 roots_577 0 roots_577 from rfl) hwsD
  have hL := low_577 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126515__k11_aux

theorem PEqualNP.Outside.V_meta_126515__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (795740797428042240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (795740797428042240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126515__k11_aux.upper, PEqualNP.Outside.V_meta_126515__k11_aux.lower⟩
