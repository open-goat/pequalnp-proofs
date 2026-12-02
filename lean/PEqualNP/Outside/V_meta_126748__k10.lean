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
namespace PEqualNP.Outside.V_meta_126748__k10_aux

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

def dom_54 : Nat := 0x1111000011110000
def goal_54 : Nat := 0x11000001010000
def roots_54 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_54
def pairsG : List (Nat × Nat) := [(20, 52), (28, 24), (56, 48), (56, 24), (60, 52), (20, 16), (20, 24), (56, 52), (20, 48), (28, 52), (60, 24), (56, 16), (28, 16), (60, 48), (28, 48), (60, 16)]
def r1sG : List Nat := [0x14, 0x1c, 0x38, 0x38, 0x3c, 0x14, 0x14, 0x38, 0x14, 0x1c, 0x3c, 0x38, 0x1c, 0x3c, 0x1c, 0x3c]
def r2sG : List Nat := [0x34, 0x18, 0x30, 0x18, 0x34, 0x10, 0x18, 0x34, 0x30, 0x34, 0x18, 0x10, 0x10, 0x30, 0x30, 0x10]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x141414101010, 0x1c1c1c101010, 0x383838101010]
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd9a84b47bfb716389ea746275263dbc150407ecd17442225
  | 4, 0 => 0xbfb71638
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3547ab3d19d60fea7993
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000808000044440000000000022000000220000011000000000000008080000080800000404000004040000022000000220000000000011110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffac9cfe9eac9cf773088c01615363
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x63956395044a00000291fd6efbb59c6a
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
def RootG (s : Nat) := ((roots_54.map (· &&& dom_54)).sublists.all
  (rootCheck dom_54 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_54 roots_54 goal_54 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 5 := S_54.noCircuit

def dom_55 : Nat := 0x1111111111111111
def goal_55 : Nat := 0x11010101010101
def roots_55 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111000011110000, 36, 52)] (by decide +kernel) (by decide +kernel) low_54

def dom_59 : Nat := 0x1111111100000000
def goal_59 : Nat := 0x11010100000000
def roots_59 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_59
def pairsG : List (Nat × Nat) := [(36, 52), (56, 40), (56, 48), (36, 32), (44, 40), (60, 52), (56, 52), (36, 40), (44, 52), (36, 48), (44, 32), (60, 40), (56, 32), (60, 48), (44, 48), (60, 32)]
def r1sG : List Nat := [0x24, 0x38, 0x38, 0x24, 0x2c, 0x3c, 0x38, 0x24, 0x2c, 0x24, 0x2c, 0x3c, 0x38, 0x3c, 0x2c, 0x3c]
def r2sG : List Nat := [0x34, 0x28, 0x30, 0x20, 0x28, 0x34, 0x34, 0x28, 0x34, 0x30, 0x20, 0x28, 0x20, 0x30, 0x30, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x242424202020, 0x2c2c2c202020, 0x383838202020]
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcaa087409b772c7292f8ecff4fed45e741f6f83a28dad7d3
  | 4, 0 => 0x41f6f83a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2b07aa3cc9e8cf567f53
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88888080000000044440000000000022002200000000011000000000000008080808000000000404040400000000022002200000000000111100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb866fd76b866efb9104602894799
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x63656365089200000161fe9ef76d9c9a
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

def dom_366 : Nat := 0x3300000033000000
def goal_366 : Nat := 0x2000000003000000
def roots_366 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_366
def pairsG : List (Nat × Nat) := [(29, 61), (57, 61), (60, 61), (29, 25), (28, 24), (57, 25), (56, 24), (56, 61), (28, 61), (56, 25), (28, 25), (60, 24), (57, 24), (29, 24), (60, 25)]
def r1sG : List Nat := [0x1d, 0x39, 0x3c, 0x1d, 0x1c, 0x39, 0x38, 0x38, 0x1c, 0x38, 0x1c, 0x3c, 0x39, 0x1d, 0x3c]
def r2sG : List Nat := [0x3d, 0x3d, 0x3d, 0x19, 0x18, 0x19, 0x18, 0x3d, 0x3d, 0x19, 0x19, 0x18, 0x18, 0x18, 0x19]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x1c1c1c181818, 0x1d1d1d181818, 0x383838181818]
def goalM : Nat := goal_366 &&& dom_366
def NN : Nat → Nat
  | 3 => 7
  | 4 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb0cc544b89031d19721426de43224ab6354fbc49143fec38065de021
  | 4, 0 => 0x721426de3b46d20f354fbc491e60c60e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8633864386536503862386136203
  | 4, 0 => 0x8653876540862386524
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3300000000000000c8000000c800000300000003000000088000000880000020000000200000004c0000004c0000011000000110000004400000000000000000000033000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5ae6fa7fb475815a009bfed3f525622519
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1878f5e061e3d78187fcf0e1400007e78
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_366 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_366 == dom_366) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_366 goalM u ys) : RunD dom_366 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_366 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_366.map (· &&& dom_366)).sublists.all
  (rootCheck dom_366 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_366 roots_366 goal_366 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_366

theorem low_366 : Lower dom_366 roots_366 goal_366 5 := S_366.noCircuit

def dom_367 : Nat := 0x3300330033003300
def goal_367 : Nat := 0x2000230003000300
def roots_367 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_367 : Lower dom_367 roots_367 goal_367 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300000033000000, 40, 56)] (by decide +kernel) (by decide +kernel) low_366

def dom_371 : Nat := 0x3300330000000000
def goal_371 : Nat := 0x2000230000000000
def roots_371 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_371
def pairsG : List (Nat × Nat) := [(44, 45), (57, 61), (60, 61), (56, 40), (44, 40), (57, 41), (56, 61), (44, 61), (60, 45), (44, 41), (57, 45), (56, 41), (57, 40), (60, 40), (56, 45), (60, 41)]
def r1sG : List Nat := [0x2c, 0x39, 0x3c, 0x38, 0x2c, 0x39, 0x38, 0x2c, 0x3c, 0x2c, 0x39, 0x38, 0x39, 0x3c, 0x38, 0x3c]
def r2sG : List Nat := [0x2d, 0x3d, 0x3d, 0x28, 0x28, 0x29, 0x3d, 0x3d, 0x2d, 0x29, 0x2d, 0x29, 0x28, 0x28, 0x2d, 0x29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c282828, 0x383838282828, 0x393939282828]
def goalM : Nat := goal_371 &&& dom_371
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe580895fcd26f3cd
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000030003000000000008800880000000001100110000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfd6ea3951422ebdd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc645c7cfe73018
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_371 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_371 goalM u ys) : RunD dom_371 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_371 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_371.map (· &&& dom_371)).sublists.all
  (rootCheck dom_371 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_371 roots_371 goal_371 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_371

theorem low_371 : Lower dom_371 roots_371 goal_371 4 := S_371.noCircuit

def dom_379 : Nat := 0x3333000033330000
def goal_379 : Nat := 0x2033000003030000
def roots_379 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_379 : Lower dom_379 roots_379 goal_379 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222000022220000, 60, 61)] (by decide +kernel) (by decide +kernel) low_54

def dom_384 : Nat := 0x3333000033330000
def goal_384 : Nat := 0x2033000003030000
def roots_384 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_384
def pairsG : List (Nat × Nat) := [(29, 61), (21, 53), (57, 61), (60, 61), (20, 52), (57, 49), (29, 25), (28, 24), (21, 17), (57, 25), (56, 48), (56, 24), (60, 52), (20, 16), (21, 61), (56, 61), (20, 53), (28, 61), (21, 25), (21, 52), (56, 49), (57, 53), (20, 24), (29, 53), (56, 25), (56, 52), (21, 49), (60, 53), (20, 17), (20, 48), (28, 52), (28, 25), (21, 16), (60, 24), (57, 17), (29, 17), (57, 48), (56, 16), (57, 24), (29, 24), (28, 16), (60, 48), (20, 61), (56, 53), (20, 49), (28, 53), (20, 25), (56, 17), (29, 52), (21, 48), (29, 49), (57, 52), (28, 17), (60, 49), (21, 24), (28, 48), (60, 25), (29, 16), (57, 16), (60, 16), (28, 49), (29, 48), (60, 17)]
def r1sG : List Nat := [0x1d, 0x15, 0x39, 0x3c, 0x14, 0x39, 0x1d, 0x1c, 0x15, 0x39, 0x38, 0x38, 0x3c, 0x14, 0x15, 0x38, 0x14, 0x1c, 0x15, 0x15, 0x38, 0x39, 0x14, 0x1d, 0x38, 0x38, 0x15, 0x3c, 0x14, 0x14, 0x1c, 0x1c, 0x15, 0x3c, 0x39, 0x1d, 0x39, 0x38, 0x39, 0x1d, 0x1c, 0x3c, 0x14, 0x38, 0x14, 0x1c, 0x14, 0x38, 0x1d, 0x15, 0x1d, 0x39, 0x1c, 0x3c, 0x15, 0x1c, 0x3c, 0x1d, 0x39, 0x3c, 0x1c, 0x1d, 0x3c]
def r2sG : List Nat := [0x3d, 0x35, 0x3d, 0x3d, 0x34, 0x31, 0x19, 0x18, 0x11, 0x19, 0x30, 0x18, 0x34, 0x10, 0x3d, 0x3d, 0x35, 0x3d, 0x19, 0x34, 0x31, 0x35, 0x18, 0x35, 0x19, 0x34, 0x31, 0x35, 0x11, 0x30, 0x34, 0x19, 0x10, 0x18, 0x11, 0x11, 0x30, 0x10, 0x18, 0x18, 0x10, 0x30, 0x3d, 0x35, 0x31, 0x35, 0x19, 0x11, 0x34, 0x30, 0x31, 0x34, 0x11, 0x31, 0x18, 0x30, 0x19, 0x10, 0x10, 0x10, 0x31, 0x30, 0x11]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x141414101010, 0x151515101010, 0x1c1c1c101010]
def goalM : Nat := goal_384 &&& dom_384
def NN : Nat → Nat
  | 3 => 3
  | 4 => 38
  | 5 => 28
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb834d5f9761382d746db6a76
  | 4, 0 => 0xf827048af7a325f6e8e2cd9ce2e7ed19dc7ba108c83b3294c564405ab67fa945b625618cb123d1e6a1f2bb829ffdb9339f3422be9b5365689a0cb6ef977d345c92a004a78cdd591a881cc210827a0c7480a49cfa7eede9227c4f36f46f4869bb65a2bfff54d411583f37ada73e59beb23a8d59dc38cb6196366aa79e2bcd0182262a4be618653209171bd50411e9dd720f35d0710ca64dde
  | 5, 0 => 0xfc94e921f6f23385d8975de4ccbbe204b7f7610ab77005d4b5a48156b3afd4b8af0580edad4388a797bdcb96962c27f993ad31c08d0ddba67f9050766c1b4d076102dff95954c0c84dc07766490013bd39dc676b259bf8f71ebb6ab717e4c224166a8ce20ce6e5180b55417b08d64b42
  | 6, 0 => 0x7fcd688c2a1ca8670aa44f0a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1e70d370e00de70e3
  | 4, 0 => 0x79c505465750f471440047141c0479c244479b50f470f100478c101479c51047142804654300479c44446544cf4799507479a50f47943c24
  | 4, 1 => 0x70c100479c54a479c50b479c1c446544cc4799509479428146543c0479a50c4794302479c508479c511479c2844799304479c50647995084
  | 4, 2 => 0x75430047993c4479950a4714240450c04047941c14
  | 5, 0 => 0x79c513315e7143c0579c512314079950f479c5d43d5c6143c057de7143d5e71650f501c50c010079c507479c654315e71430057996143d5e7143c4501e70f111e7144cf5
  | 5, 1 => 0x1e714290079950c47de714315e6143c1579c50f0d6079c50f579c60f114079c509401c50f0100794301479c50c114079c3044
  | 6, 0 => 0x79c50f479c6143d4079c50c4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000888800020200000303000004c4c00000c0c00011110000111100004444000040400001111000000000000440000004400000110000000000000040400000404000010100000000000004000000040000000303000003030000040400000404000003300003333000000cc000000cc0000000000033330000
  | 1 => 0xcccc0000c0c00003333000000000000cc000000cccc0003300000033000000cc000000c8000003300000030000000cc00000000000003232000032320000c8c8000000000003200000032000000c4c40000c0c00003030000030300000c0c00000000000030000000300000008c8c00008c8c0002222000033330000
  | 2 => 0x3333000032320000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4c9e01ba095886cecb5dd627d33d874e694453b05984f1659b0ff22fb53bc98b361fe45f6a77931248228882c427022cd8559165894e4449208a220b109c08b360ee05f08661312480080820004022cd81181640108440408887403308e240001104006211800cb5dd627d33d874c0212a009a26b08932d77589f4cf61d3
  | 1 => 0xffffffffffffffff34a229d82cc278b3fffffffffffffffffbdabfecbb29eedff7b57fd97653ddbfef6affb2eca7bb6694453b05984f167fff77dffcef73ff9a5004ac10402459fef48f7b22884bb7dfbffd5ffeffeedfbf7778bfccf71db9240040410002011eed48e2b22084325327c47e83de67b3b6df75ddf4ef63f7
  | 2 => 0x7fffffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa269f8193b6f86de0000b000228f003ffffe9fffbae1ff82ecb03f362483c9041160420c4102820822c0841882050400200061002004400000000000000000001200008410202000240001082040400000000000000007ff6d3ffb5542fe05d8407e640805901ffffeffffff4ffcbf5fdd9ebf5c9a994f50c1ef91442bc0
  | 1 => 0x615e7c20dd77a87ec2bcf841baef50fe7a862f7c8a375e6814044c28146cacd02008801020d849a00001000000b0034000020000016006d13dfc0cdfbfd37f205a78009d77a07e04011002041b093504597083555ea0f80092c004aabd01f001258009557a03e00001000000b0037ffb7fffdefbf7f7df74fdef9df7ebef
  | 2 => 0x71bffe1cffbfd77f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc1020a1020a1010a100091000810206102061010610004102021020210102100000020000100000
  | 1 => 0x8c102481000e102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 4 => 39
  | 5 => 41
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xffbfbc09f9e6046cf6f23385f0743f4de96b998ee3b16358d5b97e09c8eeec29b5cd04cbb5b23bcdb4794af7af0580edadf47b18a8d60b9aa0c72f729a987839962c27f97fcd688c7bfc183c74f3727d6f790a136d5419836d501e0c6c1b4d075ca7b5695912802656d62436564f0e5551a4ba8a4040f1b2400123e63e1805ab39dc676b226ca2291fac57ae1d4e32ab18a3b1ef0b55417b0aa44f0a
  | 5, 0 => 0xffd602a3ff5696b1fcd2f710f9e6046cf4b969f8f0743f4de96b998edbee6872d7d031aad50cbfd9b6f0ee3ab4f38ee5b4794af79ac37f2893e4843993bad969929f57ee87a9dd8e830e820e7fcd688c7f5c94896ad620bc68de725161d5cc925ec88ad25912805d4cf94b2c4a35d95b2ce37dfb2a1ca867299c6e812939789228dd1279226ca2291ec3f2c81d4e32ab1101ff880b799b570aa44f0a0a9368d007633588
  | 6, 0 => 0x830e820e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4115199122c0f8207138c431b06d94484234030b1cc03125
  | 5, 0 => 0x401000042000000400200400000000420000000840000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 1 => checkCutEntry dom_366 roots_366 5 s ws hint
  | 2 => checkCutEntry dom_379 roots_379 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_384 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_366 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_379 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_384 goalM u ys) : RunD dom_384 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_384 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 38 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_384.map (· &&& dom_384)).sublists.all
  (rootCheck dom_384 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_384 roots_384 goal_384 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_384

theorem low_384 : Lower dom_384 roots_384 goal_384 7 := S_384.noCircuit

def dom_385 : Nat := 0x3333333333333333
def goal_385 : Nat := 0x2033232303030303
def roots_385 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_385 : Lower dom_385 roots_385 goal_385 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000, 36, 52)] (by decide +kernel) (by decide +kernel) low_384

def dom_388 : Nat := 0x3333333300000000
def goal_388 : Nat := 0x2033232300000000
def roots_388 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_388 : Lower dom_388 roots_388 goal_388 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 36, 37)] (by decide +kernel) (by decide +kernel) low_59

def dom_389 : Nat := 0x3333333300000000
def goal_389 : Nat := 0x2033232300000000
def roots_389 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_389
def pairsG : List (Nat × Nat) := [(44, 45), (36, 37), (57, 61), (36, 52), (60, 61), (57, 49), (56, 40), (56, 48), (36, 32), (44, 40), (57, 41), (60, 52), (36, 45), (56, 61), (36, 53), (44, 61), (36, 33), (56, 49), (57, 53), (60, 45), (56, 52), (44, 37), (44, 41), (60, 53), (36, 40), (44, 52), (57, 45), (56, 41), (36, 48), (57, 40), (57, 48), (44, 32), (60, 40), (57, 33), (56, 32), (60, 48), (36, 61), (56, 53), (36, 41), (44, 53), (36, 49), (56, 45), (44, 33), (60, 41), (57, 52), (60, 37), (56, 33), (60, 49), (57, 37), (44, 48), (60, 32), (57, 32), (44, 49), (56, 37), (60, 33)]
def r1sG : List Nat := [0x2c, 0x24, 0x39, 0x24, 0x3c, 0x39, 0x38, 0x38, 0x24, 0x2c, 0x39, 0x3c, 0x24, 0x38, 0x24, 0x2c, 0x24, 0x38, 0x39, 0x3c, 0x38, 0x2c, 0x2c, 0x3c, 0x24, 0x2c, 0x39, 0x38, 0x24, 0x39, 0x39, 0x2c, 0x3c, 0x39, 0x38, 0x3c, 0x24, 0x38, 0x24, 0x2c, 0x24, 0x38, 0x2c, 0x3c, 0x39, 0x3c, 0x38, 0x3c, 0x39, 0x2c, 0x3c, 0x39, 0x2c, 0x38, 0x3c]
def r2sG : List Nat := [0x2d, 0x25, 0x3d, 0x34, 0x3d, 0x31, 0x28, 0x30, 0x20, 0x28, 0x29, 0x34, 0x2d, 0x3d, 0x35, 0x3d, 0x21, 0x31, 0x35, 0x2d, 0x34, 0x25, 0x29, 0x35, 0x28, 0x34, 0x2d, 0x29, 0x30, 0x28, 0x30, 0x20, 0x28, 0x21, 0x20, 0x30, 0x3d, 0x35, 0x29, 0x35, 0x31, 0x2d, 0x21, 0x29, 0x34, 0x25, 0x21, 0x31, 0x25, 0x30, 0x20, 0x20, 0x31, 0x25, 0x21]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x242424202020, 0x2c2c2c202020, 0x383838202020]
def goalM : Nat := goal_389 &&& dom_389
def NN : Nat → Nat
  | 3 => 1
  | 4 => 36
  | 5 => 34
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6c9ec192
  | 4, 0 => 0xf8b57495ec065128ea881ff8e00e82dcde9051acd4869b9ccb1d6866c88ecd50c3c3bcfab72b1a36b0236405a42b95b99df812829bdf76d09943e979920044368fe7a8848d7cce5d8d101c5c85d376a77733af847377d4886780063c63f29ee0590efe6d560738a34cb3718a4b35405a4a0f6a573ebde4a53893ea9f32c6165927471d6616868f220a8ec0d6084ff8bc
  | 5, 0 => 0xf92b0dbcf33e3018f33c4673daa29e0ed9246cdeceaacfc2cd2c9e92c958191abd604aceb26009e08eb9e2cd82c214817e6c18ce7c188d127020bec66eb777a3694e2dcb5c8f147f5466521151b2e97e50974633486e83c545bb1b32407bd27b31dc0b58311d19942fbb44372e97a52723c375eb2184add11dee45cb075bcd5e05dd9c2e0522dc08
  | 6, 0 => 0x6d0865b4404f366434576818
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x49a63
  | 4, 0 => 0xcc9c64ca8a24ca4a24cd5654cb9214d55ca4cb8c24cd4c54d55c94ccdca4cd5864ccdc94945aa4939404939204941ca4
  | 4, 1 => 0xaa4a04b39404cd5cb4b39204ab8c04cd9c94939aa4939a94cc9454cb9434cd5c84cc9254cb9234bd5c94cd1ca4cd5a64
  | 4, 2 => 0xcd5c74728404aa8a04724404
  | 5, 0 => 0xcd64e5282ae501379ab92b9ac9c95055c90266b16a97328b94bccd5ca5cd5ca02e6af7297357240b9ac1ca5cd5c912e62e5097358a8aa0cc9ca4
  | 5, 1 => 0xcd62c52832e509019aa8a80cb9224066a92a66ae6a97357352a0cd5c64cd5ca2ae6ae4956b17280b9ab98a5cd5cc4af7357257357288bbcd5ca5
  | 5, 2 => 0x19939299c55c95
  | 6, 0 => 0x66b1729419ab9480cd5c94
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc800c80000000003030303000000000c0c00000000000030003000000000008c8c8c8c00000002222222200000000444444440000000111110100000000044404440000000010101010000000000c0c0c0c0000000010101010000000000cccccc0000000003300330000000000cc000000000000000333300000000
  | 1 => 0xcccccc0000000003333323200000000ccccc0c000000003333300000000000cccc000000000003330333000000000ccc0000000000003300333300000000cc00cc0000000003300320000000000cc00c00000000003300000000000000c8c8c8c800000003232000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbf7917cdd91c6b5ab7664fa76c6e254048044040856ac8982e88a1152a44cd82c49c824400990101093b77fecdfdfdedf6effd9bfbfbdbeddffb37f7f7b75ab7664fa76c6d4a913360b1272204224081220c0240ba126c3a6160005404405442800000000000001205d09361d30b
  | 1 => 0x3fff57f77f577afffffffffffffffffffffffffffffffabfbbfabbd76fd17b64f167a7fffffffffffffdbf45ed93c59e9fffffffffffffffff57f77f577afffeafeefeaef5fffd5fddfd5debb7e8bdb278b3d2fdeedfbf6ef9fcdb80b648c0c34
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x14a01891682a84cac01af3e07c00858014a740e0002100408b015ffdffffbdfefefc7bfc833bfd0dc70806f98805e4021008521008880020024620149000400008402022f66a7fca183f00e000df10003c0ffffdffffebfd7ffd6bb4add26a8948d4294b24546d6e47ad691743
  | 1 => 0x94dfcbfef7f7ef3fffa5efffcbf676770ad7df17e4a4ee15a7be2f4948dc294b745e213af12ffcfe5f0021600529d039b5b95eb5a6dd5c0052896a45b2a800a500c48b4150004200811602a000040000280538fff9077ffe1f9091b00296e83c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8c102481000e1020a1020a100091000610206100041020210202100000020000100000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 30 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 30 0 = true)
def wireS (i : Nat) := if i < 30 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 30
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
  | 4 => 24
  | 5 => 31
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd64387cf92b0dbcf7f871a6f3c6cd0fdaa29e0ed9246cdeceaacfc2cd2c9e92c322e882b89a72b390cda8208e1a34b98c9c03896506ccb95a71353b51b2e97e4fa68c4145bb1b32404f366434576818266d78d51054669c052a80290522dc08
  | 5, 0 => 0xff35fe64f7f871a6f635ced1f4efd8f8f3c6cd0fed654bd3e6499bf3d5ef4d68c8587623be3f5e8eb19de98a91c557cb7f92a2817aaf45ef76c901876dd4d8936d0865b46110976854d15c405134bcc244334f01404f36643457681829e6141729891bb122047d5c21b2cea2207ffc5f1698ed9108ddf80403d62b47
  | 6, 0 => 0x91c557cb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xcc05a7631c36318b09243c9d
  | 5, 0 => 0x1010000000000100000002010000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 5 s ws hint
  | 1 => checkCutEntry dom_371 roots_371 4 s ws hint
  | 2 => checkCutEntry dom_388 roots_388 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_389 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_371 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_388 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_389 goalM u ys) : RunD dom_389 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_389 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 36 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 36 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_389.map (· &&& dom_389)).sublists.all
  (rootCheck dom_389 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_389 roots_389 goal_389 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_389

theorem low_389 : Lower dom_389 roots_389 goal_389 7 := S_389.noCircuit

def dom_390 : Nat := 0x3333333333333333
def goal_390 : Nat := 0x2033232303030303
def roots_390 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_390
def pairsG : List (Nat × Nat) := [(29, 61), (21, 53), (44, 45), (36, 37), (57, 61), (13, 45), (5, 37), (36, 52), (60, 61), (20, 52), (57, 49), (29, 25), (56, 40), (28, 24), (21, 17), (57, 25), (56, 48), (4, 0), (36, 32), (56, 24), (13, 9), (5, 1), (12, 8), (44, 40), (57, 41), (60, 52), (20, 16), (13, 61), (21, 61), (4, 37), (5, 53), (36, 45), (56, 61), (12, 45), (36, 53), (5, 45), (20, 53), (44, 61), (4, 52), (28, 61), (13, 25), (36, 33), (21, 25), (21, 52), (56, 49), (57, 53), (12, 24), (20, 24), (60, 45), (4, 1), (29, 53), (5, 17), (56, 25), (4, 32), (56, 52), (21, 49), (44, 37), (12, 9), (44, 41), (29, 45), (60, 53), (5, 9), (12, 40), (20, 17), (13, 37), (13, 41), (4, 8), (36, 40), (21, 37), (44, 52), (5, 33), (20, 48), (57, 45), (56, 41), (4, 16), (36, 48), (28, 52), (28, 25), (56, 8), (57, 40), (21, 16), (60, 24), (57, 17), (29, 17), (57, 48), (56, 16), (13, 8), (36, 0), (20, 0), (12, 0), (44, 32), (29, 9), (5, 0), (44, 8), (13, 1), (28, 8), (60, 40), (21, 1), (57, 33), (57, 24), (29, 24), (57, 9), (56, 32), (28, 16), (60, 48), (5, 61), (4, 45), (4, 53), (36, 61), (12, 61), (20, 61), (56, 53), (5, 25), (5, 52), (4, 24), (4, 33), (12, 37), (20, 37), (12, 41), (13, 53), (28, 45), (5, 49), (4, 9), (36, 41), (20, 49), (21, 45), (4, 40), (44, 53)]
def r1sG : List Nat := [0x1d, 0x15, 0x2c, 0x24, 0x39, 0xd, 0x5, 0x24, 0x3c, 0x14, 0x39, 0x1d, 0x38, 0x1c, 0x15, 0x39, 0x38, 0x4, 0x24, 0x38, 0xd, 0x5, 0xc, 0x2c, 0x39, 0x3c, 0x14, 0xd, 0x15, 0x4, 0x5, 0x24, 0x38, 0xc, 0x24, 0x5, 0x14, 0x2c, 0x4, 0x1c, 0xd, 0x24, 0x15, 0x15, 0x38, 0x39, 0xc, 0x14, 0x3c, 0x4, 0x1d, 0x5, 0x38, 0x4, 0x38, 0x15, 0x2c, 0xc, 0x2c, 0x1d, 0x3c, 0x5, 0xc, 0x14, 0xd, 0xd, 0x4, 0x24, 0x15, 0x2c, 0x5, 0x14, 0x39, 0x38, 0x4, 0x24, 0x1c, 0x1c, 0x38, 0x39, 0x15, 0x3c, 0x39, 0x1d, 0x39, 0x38, 0xd, 0x24, 0x14, 0xc, 0x2c, 0x1d, 0x5, 0x2c, 0xd, 0x1c, 0x3c, 0x15, 0x39, 0x39, 0x1d, 0x39, 0x38, 0x1c, 0x3c, 0x5, 0x4, 0x4, 0x24, 0xc, 0x14, 0x38, 0x5, 0x5, 0x4, 0x4, 0xc, 0x14, 0xc, 0xd, 0x1c, 0x5, 0x4, 0x24, 0x14, 0x15, 0x4, 0x2c]
def r2sG : List Nat := [0x3d, 0x35, 0x2d, 0x25, 0x3d, 0x2d, 0x25, 0x34, 0x3d, 0x34, 0x31, 0x19, 0x28, 0x18, 0x11, 0x19, 0x30, 0x0, 0x20, 0x18, 0x9, 0x1, 0x8, 0x28, 0x29, 0x34, 0x10, 0x3d, 0x3d, 0x25, 0x35, 0x2d, 0x3d, 0x2d, 0x35, 0x2d, 0x35, 0x3d, 0x34, 0x3d, 0x19, 0x21, 0x19, 0x34, 0x31, 0x35, 0x18, 0x18, 0x2d, 0x1, 0x35, 0x11, 0x19, 0x20, 0x34, 0x31, 0x25, 0x9, 0x29, 0x2d, 0x35, 0x9, 0x28, 0x11, 0x25, 0x29, 0x8, 0x28, 0x25, 0x34, 0x21, 0x30, 0x2d, 0x29, 0x10, 0x30, 0x34, 0x19, 0x8, 0x28, 0x10, 0x18, 0x11, 0x11, 0x30, 0x10, 0x8, 0x0, 0x0, 0x0, 0x20, 0x9, 0x0, 0x8, 0x1, 0x8, 0x28, 0x1, 0x21, 0x18, 0x18, 0x9, 0x20, 0x10, 0x30, 0x3d, 0x2d, 0x35, 0x3d, 0x3d, 0x3d, 0x35, 0x19, 0x34, 0x18, 0x21, 0x25, 0x25, 0x29, 0x35, 0x2d, 0x31, 0x9, 0x29, 0x31, 0x2d, 0x28, 0x35]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x40404000000, 0x50505000000, 0xc0c0c000000]
def goalM : Nat := goal_390 &&& dom_390
def NN : Nat → Nat
  | 3 => 1
  | 4 => 11
  | 5 => 296
  | 6 => 467
  | 7 => 82
  | 8 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbeaf6d52
  | 4, 0 => 0xf9aeabc6f70189bbe3c05ffbafb3de0c81b95b067cd62872771de0da4aead1703970ca7a2ddab57d030ee87b
  | 5, 0 => 0x40cc3f69406d8eb13ea70efa3e5872673b19ccf13af696a53a6f60af3913724e38eaf42437f9780237ed9f7634b94dbf347a184e3340ba9531900dc9312b59bd30fb29d63086c7352e20c8a12d9c9a462d75a4bc2d3f85612d2aaa252ba5da9e2b1948f22a5af4ca2913c92927ce806e271e1efc27125370256156c92525d7bc23313061230e1a932281668f21edcfa121e2c53d21500a741fb8032c1e5ee3151d507fee1bd64a061b4166131b10ba1a1ae95c0f1491d64f146e940d141c64e90daa24700d6d617c0d3f0ee80d2bba7f0d1e11110cbfbd7a0b6b2db80b1db9cf0a1779010986ab8d0980eaff077025bd052f984c052acd3b030838aa01c08ed4
  | 5, 1 => 0x748e1d937375ca2f72f29d6b72bdcbc072707aae710d2dc66dab51186d4ca0606cc800da6c6950226c154f97693055f168e178e468af5c2867e2d8b36776dfeb6751844666c0b6d2667542f9660feab865432ad26507abc564c5cd1463f53973627a0e7461aebb055eccdef85e97a4f05e4c31175de01b1b5cdc1b105c9cbb325ad3186b5a47050c5971662d5893029c588c982e5801060c566752f955f273a754a5b67f53df000952e9e292519daf69513a6cad4fedc5c74fd7b1ca4de9da174ddfba294db5765e4d4f35854d08f47b4b78ffdd49102e3647c86dbe46e51d8044da7ca943c38d4942cc78ce41a262dd413c84304107a1f240fe5c2540f05d50
  | 5, 2 => 0xa3d70d7ca371dd51a2ce5f93a241218da2169f0ba12c93d2a11b4eb5a0ced19ba06ffce89fa602e19f4f666f9e7978f99e2e151e9c83d9689c7e8f3b9bf1df139b5863cd9ac9240b9a2a784a95f6bc01949a331493fdeafe93bc8a77912a48b78ef7f9f88eb22e368ea04b258e8f06088db6dbe18d95147a8d7fae5e8d7154e58d19ba348ceac8848b818f048b5ad3e68a851572896a89b388a9cb1088a08543880fb7cf86c6f18986a009b88670947f8653a42c85fb9517849badf08193a80480a156f67ece574a7b76a6497b6c99917b12f6c67b0012b17a24b5807993e80c797bbc8b7943db0478f5465778753f9b77fd181e77e4722777cf737f7540b83b
  | 5, 3 => 0xda0128d4d8b1abc6d8541266d7805313d71e71f6d6fa073ed6f574d7d6b3e034d6559ad7d5c4cd63d48a9eabd47c071dd45e7338d3e1cdd5d3581d76d3510061d1c828d8ce4232d6cd22e8b2cb0c7feec9cd33e9c99f16f6c8c09bb7c6e74c7bc6526888c64f0d4fc604eca8c5867244c3f2e5f6c09a51e7bf629b49be3cc871be178ae0bba89b18bb7edd1bba7d166eba1e65b6b993f55bb85ff7dcb809496cb77a82b8b55aa840b3abe2ceb252d123b16b52fdb09ee01eb067f8ccb012ccbfb0094814afdb5982ae864f52ae392233aca9d4e3ac4b242babb07fc4ab40e4cea9aac7bca9a8d786a8f2946ea88304aea7f71eb3a7267bc1a6ca4dafa3e36942
  | 5, 4 => 0xfdc7e253fb0878b2fa5eea77fa0039bff97cf2c5f7eb1d75f705f9b7f5c0ec08f3528c5ef2f9828bf1eb42b7f11955cdf0fbea08ef9e43beee3ef498edf7c596ed00b11becae6a47ec63c74beb22b8d7ea44626eea38eefce9d5c950e9771898e7e9d39fe6f0aa18e67e184fe580e12ce5779b5fe4e6cdebe49b5a12e40278ebe334a35be2ebe42de16ffea0e10301e9e0c86d4ddcb24ed6dc72b73cdb5f920a
  | 6, 0 => 0x22d0d71322a8142a227d91a821d4889f2135c438201a42bd1f8b2de01f13c5cd1e847d6d1e82f8591e4849551e45c72f1e3784801ce581d81c880e9b1b7476cd1a153265198f768e1929336c18d360d11756a91c15bd2e7c14ff2be114babc1f13880932132ac7811250060c121598db1183070811477961107b06820feef3230fb77fe60f962cb10f377bf90f1920d30e96e5240e6fd4c20e1548970defae890b6453460b01b59f0aa129480a3cfc000a105bd409c5cbdb099fbfb70986ee200984fdea08c7958e06d32b8306a33364055b65f404fcb53c033b416402d427d7021d47f101fa9aa101b391080106f93800ec6a2800c539f2003c272b001f70fa
  | 6, 1 => 0x466bdf45465be7e845f389fb45c2882c435ae611431d156d429af5ec41633f4e403d6c764004f0533fc98de63fb6bc293df616de3cd044063c796ab83c2de2003ae87930397b26bd38f9eecb38d45f0e37f628433749e05336882d61360dfe4d34b52b0734abe53a3479c87e342bf2e9341b17c633df9698327bf476322c839b321370c430939fb72eed41ef2ebd731e2eaa78e82e6913092e4bc8302db5b2dd2db123c92d75a4bc2d299f7e2ce82b992cb60edd2c575e252c19f4872ba701172b5891d92ae8a6522ab5803b2a948fab2a43fb592a0fca232a087c4c2984e25026da3a0826496c94259e5044256c3388250d82d0244e82d62371f3be23134306
  | 6, 2 => 0x6806a3a867783f6466e771f0669bfe1766887665650bbeb065024caf64ec883263a820d7637a49806352d6ca62327c1061c1332d617f5fc2610858a460cb5c8a606cabd25f3e9b105ec2022a5eba83c45e540abd5e2e70655e1036465da408b75cd9a9d95c9955605c7358c35c4bfab85a681b715a54b66b5a3e713b5a1176455971662d58add89e5765effb5690511c55eb38ad5558c17b54d2733454a056785485867d5441a5c053c8ccdd537ed69b51eb990b505cc533505ba46d4f34ea804e60c0d64e225c234c53d56f4bc7c2104b9fbafb4abdd9484a4d612c4a1515604a0d0cb349ff8d3249a79fe448eb6978488e9346488497fe47dbd2c446ba3b7f
  | 6, 3 => 0x8847bc2986d39451861b729a836f2b478260face824349a4822ede1281d02d5a81b0b7d1804909da7fbb11107eaae0547e3b09797ded2fcd7dca42bc7da426277d1812c87cfb6a6f7b92040f7b6f6b4f7acb015e7a9a86937a6869d77a3eedff7a24d8ea7a09b91f78dbc2d47843c5ea77d7040a75545927755330637549ea967517cdda74f66e2e74b91d2274a3baee7491100d7319f9d272f2ac727268d585725235547236b8c971ec8f6771d8081171aaa56a714bf4b270db53be7085eca7701a11fe700427426f766de26e12fa816e0a7dd26ccab9e86c6d42cd6c53edee6c4506736bd66d556b77bc9d6b2c38376a9754446a90340568d7de03687ebc54
  | 6, 4 => 0xadcbeecbad919cc2ad889d90ad31b7aeacade7ceac092051abe385f9abb50ed8aaf0cd61a9bd887ba8ec549aa835730ba7c348b1a72d9753a7267bc1a5cacb8ca565a962a54631d5a53a4606a4d17b18a44567b9a39fb3ada332fe04a31159aea2a89f329fac15269ea3d6339e96c3d29d6060569d115e1f9cea00149c81ae189b8e4fdf9b8642a29b4ae5739a4b871399ffe627997cd7a499533a3697b4a2c6975ed02b9692841595a92a5e93e781a493e32f7a9245326b91b73e7e9150de9a91078021900e76628f80e27f8f1eb5168ec0617f8eb695988e355f3f8e1ab50c8e11170d8d8503ae8d7ea37a8b818f048b53390f89acbae7898d24f9898a6a5f
  | 6, 5 => 0xd0e9542acf0dcee5ce81bb86cda2cbbdccbb6ac7cb741dd8ca0323ecc9725678c8e5c185c8db8967c8b0246cc7f40393c79a64b2c753064fc6c951cac66846a6c667421ec4cf76b7c3b06437c2ff002ac2cce36ec26e32b6c1a34ff5c17980f9c1713339c1128281c059166cbf5fbafebf4917c6bf010a46bdb93cd6bdb61824bda272a6bcebedfcbaeb9829bad50313b97a64ebb973e88ab8cb1d71b8be70f9b8b248c7b85a3281b82815c5b7c9650db7331d80b5f0bc3cb4f935cab390b1ceb3786c48b3409a61b3375494b2fbcddbb2b76243b1776c94b107ec5eb10763d0b104a936b0edb9d2b02bdf96b023895eaf7648c1af2a4383aeea3562ae2a9f83
  | 6, 6 => 0xf8ca5d59f8b04844f84b64c4f7d8f2dff68ec198f6880dbcf6184b94f5fbfa5df53953dff4e5e058f385af17f361200df326fe5ff3219928f2ec4f5bf1df30efeedaafb9eec8a4dfee8e549aee69f427ed131e6decd79f60ec7c4234eb26c63be9b34957e8108ebde7084fcae676dd55e622531ce54caa32e51cb17de513e5bfe5112b25e3af5f0ae3a5989ce27ce94ae047c2c7e042369ae02f146adf88e8a0df78829adf56cbe4def81b2cdeb323b4ddca0a6add03adcfdcdf7a17dc638221dc47a911db720a32db3c6d19db3a1942dafec81dd8f38acbd8f1ab6bd73f7ff3d6ce4596d6bfe655d67f2ea3d51f2920d476a807d2e84465d2c73222d1eee3f6
  | 6, 7 => 0xff9f671aff89502eff61c073ff18b6cdfeb9becafd8f1064fcf95f06fc5fffccfc3f9204fbe44e57fba38222fa8ba81df9fadaa9f9aacda1f96922cdf95c38f4f8fec5b7f8dd2161f8dc3238
  | 7, 0 => 0xcdc86615cc003137caed0908c1ca31ebbe5d097bb6ac893fb67a6c83b61bbbcbaf7648c1ae1a988cac092051aaad701ca4d17b18a4b57573a16452a89ad404d699574d2195ea24b1938a298191ef9728909789298aa3ee9d812c2c8f7e60a3d17b69c6d277fc9e62775dd8ee76e6845d6ed843656877815a6711cf2a643375bc63a4a6ba61c1332d5ee01e1c5e540abd5b4d5b5458b947c5587fd2a853ef87fb50825f8b4d74c1dd4149bbcb3ddc935b3acbc1763537f89933054d3b30ead9673004e6ab2f9824cb2673c9ce26460bbe21232dd11b53de3b195f74301351829f121598db101b59110f85a7b30ea8706b0d0dde120b8b0e64081de5f400abb66f
  | 7, 1 => 0xfc3f9204f74a8e9bf71871dff6b9c127f3ab496ff34c98b7f26747dff204cb47e702f0b4e5537acfe3c1d732e335c3d3e1e6525fe054aec2e02f146adb720a32d177937fd1358e85
  | 8, 0 => 0xe3c1d732e054aec2a323d1d6653667d8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x81391b3
  | 4, 0 => 0x7f5d483b4867f6938481381b0c4815e381b48982391b47f48380647f48300e46948380246048300247f69381b45952483b4
  | 5, 0 => 0x895a5348305898048230b589805a482b5897f5f4b305895a533c1b5895e301b0158980483f0c589785e483c58980482f0958048300900589805a371b58075483c2757f4847300c5897250483c5895a483c2155f482301005
  | 5, 1 => 0x805f48473558969483801580765e47305897f483010589805f3e1b589806a483f589805f4b3057f5f50483b5897f6148305804847300d5805e484737589805f2b1b5897f301b0c5897f5c483058055483c0d589835948305
  | 5, 2 => 0x89805e371b589725a48305898048370958948300f0958980301b0c580755f48295895a53483b589805e482a589805a4835589705f483058948300b01589835a4830589805c48305895f4835345897f59482358980231b0c5
  | 5, 3 => 0x89301b0c01580301b0c005898048240c589725f301b589715e48305898048380757f5f483b145897f5a4823589805f351b58948300c0258980594823589805e482b58980483010589805f4b2f58980301b0d57f5f4847235
  | 5, 4 => 0x89635f482357f5f53483b5898048370b580755f48235898048230f57f6a6948385897f4838055897f5f231b5895948302c57f5f55483857f755f483055f483701005897f48300f5898048220c589802f1b0c589745a46305
  | 5, 5 => 0x805e5548305805e553c1b589805f231b5895f483c1e5895a48302c589725e48305895a5448305897f684838589804835325805e48301c5895948302d580735a483058959484630589867f5f3758048300d0b589805f48285
  | 5, 6 => 0x8980482f0f58048300f0058948302d0f5895a3c2d1b5897f59483758980371b0c5894846300f5895f48230258986805f375805e47301b580754842305805a4823005895a482d235805e483c155807a5a483c5895a4846235
  | 5, 7 => 0x8980301b09589785f483c589805f4824589825e381b58972483c2757f5f48473758948380501580483805005895f231b015805f231b005895a482f2c589805f4423580755f482f5755f483001589805f483357f695f48385
  | 5, 8 => 0x867f5f473056a48380100580684838005895953483c5895f48300457f5957483b5895a482f2d55a48302d00589684846385895a4823215897f5a48375895a48462f5806948473855a48463000589805948375805e4847225
  | 5, 9 => 0x89867f6a38580755f4837589804837315898048370f5897f5f482b589803f1b0c5895f4822015895f2f1b0155f301b01005897f5f371b5898048350c5895e482301589845f48305807548302757f5f52483b5895a4830215
  | 5, 10 => 0x89805f361b5877f5f483b5807550483c57f594847305897f48230c589805f482a58980301b0b5807c50483c58953483c0f57f5a57483b5897f5f4b3c57f5955483c5898069381b5897f4830085805f4830035896c5a482d5
  | 5, 11 => 0x895f483702589715f48305897f5f482e57f5a55483c55a53483c00589805f4b3c5805955483c5895a5348385807f69483858986806a38589806a3f1b5805a483700589655f482f57f5f573b1b5895a484637575705f48305
  | 5, 12 => 0x805f482b005007f6948384895a48301d57f6a4847385895f371b015805f371b005897f59301b5898048230d57f5f48301c57f5a4847305897f5d483c58059484730589805f483a5898048230c58982381b0c589805f483e5
  | 5, 13 => 0x89805a4828589805f4829589805d483c58948230c0158048230c0055f57483b0258961483002589725f482357f5f47301b589805f482e57f5f483c155895952483c57f6d5f483057f5f5548305895f482b0157f5f553c1b5
  | 5, 14 => 0x8980301b0f5895f48350155f55483c0257f5f48472258972484230589805a231b5895948300258948300d015895e48370158959483c2c5895a52483c580755a48305897f6a381b58980381b0c5897f5a301b5898059301b5
  | 5, 15 => 0x895a483c2c5895948453058980381b055806d5f482f5895f48301e5898048300e5897950483c5805f55482f589482f0c01548300c010055f484730025897f48370c58959483c2d589725f482f580755f301b5725f4830005
  | 5, 16 => 0x89483c2d0f5897f5b48305898068381b589805a4822589805a2f1b5805a301b005895a302d1b5897f4830095897f6748385895a46301b580735f48305896a4838025898048300a589804838065895a4830025805e4847235
  | 5, 17 => 0x89805f221b5895f4843305895a483c16589805e231b5897248302755e55483c01589804823095805e554838580755e48305807a5f483c5895a4845305898048370d5895f301b0257f57483b0c5896a381b015806a381b005
  | 5, 18 => 0x7f55483c0c55a483c2d0058948370c0158048370c00589805b4830589725f483755e48473001589806748385
  | 6, 0 => 0x89805a484730600897f5f48375897f5f48302365f57483c01006895f574838016805f57483800689805f5a4823689805e48300d689805a55483c689805f483021689806a684838689805f483d306898048302f0c6897f5a483c30689805a483025689805e483c2d6
  | 6, 1 => 0x89806948385895f483c14016805f483c14006807f5f57483b6897f5f3c301b689855f484230689806a484738689805f483814689805f48300f689805a483c23600895f482f015895a5753483c6005f48300100589805f48231b68980625f301b689805f48301c6
  | 6, 2 => 0x898058483c0c689806a48423868980483c270c689805f3c231b689805f47301b600898048300b589805a484230680755f483c30689805f483c1568980483c300f6898057483c0b689805f48301b689805f483c25689806d5f4830689805f554830689805f553c1b6
  | 6, 3 => 0x89805f42301b6807f5f55483c6805f53483c00689805f484430689805f53483868980685f4838689805f484130689805f5a482f6007f5f57483b5805f5a483000689806f5a4830689807f5948306895f5a48302d689805f4846376895f5a484630689805f4d483c6
  | 6, 4 => 0x89807b5f483c689805f484722689805f5e4823689805748300c6897f5957483c6807f5f48473068980573c1b0c689805f494830689805a483c2f6805a483c3000689805f482f1b6895f48301b016805f48301b006895a48463c306896a5f4838016806a5f4838006
  | 6, 5 => 0x7f5f55483c589805f483c17689805f48301d6897f775f4830600895f483701589805f4e483c600805f483700589805f483018600897f5948305008980301b0c589805f3c1b18689805f482f236895f483023016805f48302300689806f5f301b6895f483c30026
  | 6, 6 => 0x897f5f483c276007f5f48473058980775f4823689805f573f1b689805f484238689805f48301f689807f6a483867f5f5748473c689805f483c22689805f3c2f1b6895f3c301b0168980483c2d0c6805f3c301b006897f5f52483c689805e483c23689805f48301a6
  | 6, 7 => 0x89805f52483c6895f5e483001600897f6a4838589806f5e4830689805f4c4830689805f5a4837600898048380c500897f5a48305008980594830589805f514830689807f5f301b60089805f483f5897f5a57483c689805957483c689805e484230689805a4830276
  | 6, 8 => 0x89805f58483c6895e483c30016897f5f5748306897f5f573c1b60089805a482358980774842306897f5f4830026898057483b0c689877f5f483c689805f30271b689805f48371b6807c5f57483c6895f48302f01689806c5f48306897f5f483c2c6895f5a53483c6
  | 6, 9 => 0x89805f231b589805f4840306805e5755483c689805f5748236897f5f483c2d60080755f483058980775f482f689775f4830016897f5f48300c680775f483000600898048300f589805f4f483c680755f57483c689805a50483c6898057483c0f600897f5f301b5
  | 6, 10 => 0x805f483c270068980483c1b0c689805f48230c689805f504830689805f573c1b689805f503c1b689806e5e48306898055483c0c689805f48300268987805f483c689805f483c2b6897f483c300c689805f483c2c60089804838055897f5f484530689806a4846386
  | 6, 11 => 0x89805a59483060089805a482f500805a483000500895a48302d58980483c230c689804847300c689805f302d1b600895a484630589805e4830276805a57483c00689805f46301b689805a57483860089805f301b5895a5748463c689805f4830266895f483c27016
  | 6, 12 => 0x8980745f4830689805f57381b689805f483c11689805f57443c689805f483f1b689805f484530689805a483c14689805f482320600895f483002500896a483801500806a483800589805f48300d689805f5e483768980765e48306895f57483c0260089806848385
  | 6, 13 => 0x895f301b01589806b5f4830600805f301b00589805f483020689805f482f2660089805e482358980483c300d689805f57482f689805f483c166895f5748300168980774830276805f574830006895f573c1b016805f573c1b00689805f483019689804842300c6
  | 6, 14 => 0x89805f3f3c1b689805e484630689805a48300f6805f483c2d00689805f483014689805f482f0c6895f48300c01689805f3c1b14689805e483c266805f48300c0068980775f4837689807e50483c689805e50483c689805f483f2360089805f482250089805f2f1b5
  | 6, 15 => 0x897f5f483c23689806a48381b689807750483c689805f483c2168980483c2f0c689805a48301b689483c300c01680483c300c00689805a483c25689806a5a4838689725f483c30689805e48302d689805f50483b689805f4a4830689807d5e483c689805f483f306
  | 6, 16 => 0x89805f484723689805f483025689805e594830600895a53483c500895e483001589795f57483c689805f483c13689806a5f381b689805f534830689805f533c1b689807f48300c60089805a48375895e57483c01689805e574838689805a483023689805f5a301b6
  | 6, 17 => 0x897f6f5f4830689807b5a483c6805f5e484730689805f483b14689805f4d48306897f57483c0c60089805f371b589804830270c689805f30231b689806a484438689837f5f4830689805e483c146805f5e55483c6897f5f4842306895f57483b01689805a3c301b6
  | 6, 18 => 0x89805a48302f6895f55483c01689805f48381b689805f484230689805f423c1b689805f554838689805e5a48306805e48473c3068980755f48306895f5a483c2d689805f48370c689805a4e483c689805f483c1260089805f482b500897f48300c589805f4842236
  | 6, 19 => 0x805f483c2300689805f53483b689805f4d482f67f5f5755483c6895f484730016898057483c0c6898050483c0c689805f301b18689805f482322689805e48301b689806a69483868983805f4830689806a5e4838689805e53483c600898048230c589806f5f48236
  | 6, 20 => 0x89887f5f4830689805f483022689805f302f1b60089805e48375898048302d0c68980775a4830689804846300c689805e483023689805f5e301b68980725f4830689805f301b1a6898057483c0d600898048300c589805f483c1860089803c1b0c5895f483c23016
  | 6, 21 => 0x89805a483c27689725f57483c60089805f4835589805f57483f689807f5f48236897f5f483027689805e3c301b689805f483c1f689806c5a4830689805f48422f6895f484230016805f48423000689805e48413068980483c3009689805f484438600898048300d5
  | 6, 22 => 0x897f5f48302c689805f4c483c689805f4827236008980482f0c5008948300c015008048300c00589806f5f482f689805f51483c6896f5f4830016806f5f48300060089725f483058957483c0c0168980775f301b68057483c0c00689805748380c60089805f3f1b5
  | 6, 23 => 0x89805f484737689805a574830689805a573c1b6897f5f50483c68980483d300c689805f3c271b6895f483c2f0165f483c300100600897f5f4823589805a484030689867f5f483068980483c140c68980665f482f68980695f4838689805f482f22689806e5f48306
  | 6, 24 => 0x805e55483c50089805f482358986805f48306898053483c0c689805f48302b689805f48302c68980775e4830689805a48300c689805f544830689805f483f1460089806a381b58980483c300b6897f5f48302d68980765f48306897f5f48463060089805a301b5
  | 6, 25 => 0x89805f301b0c600805e484730589805f564830689805f483c2668980745a48306805e5748473c689805f50483c689805f482f276897f5f5748386895f483027016805f48302700689805f482d236898048301b0c689805f484623689805f57301b689805f4842376
  | 6, 26 => 0x89805f301b19600895f482301589805a57483b600805f4823005897f59483c30689803c301b0c689805f482f2c689805e4f483c6897f5f483c14600895a483c2d500898048370c589805f3c2d1b689807d5f483c6897f5f594830689805e483c27689804830230c6
  | 6, 27 => 0x89805f301b14689805e4830266805f48463000689805f5948306008980483009589805e574830689805f483c20689805e573c1b689804948300c60089805f381b5895f50483c016898077483c276805f50483c006898057483c09689806f50483c689805f5048386
  | 6, 28 => 0x89805f483f3c689805e48300c6897f6a5f48386897f5f53483c689805f573b1b689805f483c1468980645f4823689805f3f301b689805f482f2d6805f48302d00689805f48232160089805e301b589807f5f48376897f5f5a483067f5f48473c30689805f48462f6
  | 6, 29 => 0x898059483c306897f5f48301b689805f4a483c6
  | 7, 0 => 0x89807e5f57483c789805f5e57483c789805f483c300c70089805f48423c60089805f3c301b6000089805f483750089805f48302360089805a483c3060089805f48301b60089806a5f483860089805f53483c689805f57483c1b789805f5755483c70089805f5a4830689805f5a57483c78980775f483c307
  | 7, 1 => 0x89805f57483c0c7000089805f301b50089805f57483060089805f573c1b689805f5750483c789805f48473c307000089806a48385000089805a483050089805a57483c60089805f483c276008980775f483068980775f57483c70089805e483c3060089805f48302f60089805f5e4830600008980483c0c5
  | 7, 2 => 0x89805f484730689805f5748473c70089805f483c1b60089805f55483c600897f5f483c30689805f5753483c789807f5f483c3070089805f57483b6000089805e483050089805e57483c689805f57483c147000089805f48385008980483c300c60089805f483c2d60089805f48300c689805f48423c307
  | 7, 3 => 0x897f5f57483c60089805f483027689805f5a483c3070089807f5f4830689807f5f57483c70089805f483c2f600895f483c3001600805f483c300060000898048300c50089806f5f4830600898057483c0c689806f5f57483c70089805f484230689805f48463c30789805f5748423c70089805f483c236
  | 7, 4 => 0x895f48300150000805f483000500895f57483c01600805f57483c00689805f5e483c3070089805f57483860089805f48302d60089805f4846306000089805f48305000089805f3c1b589805f5748463c70089805f57483c60089805f50483c6000089805f4823589805f483c301b70000897f5f48305
  | 7, 5 => 0x89805f483c146000089805f482f5
  | 8, 0 => 0x89805f4830589805f57483c689805f483c3060089805f483c5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccccc00cccccc03333330000000000cc00cccccccccc03300330033003300cc00cc0000000003300003333000000cc000000cc0000033000000000000004ccccc004ccccc013001333333333004c004c004c004c003333300033333000c000ccccccccc0003333333333330000cccc0000cccc000000033333333
  | 1 => 0xccc0ccc0ccc0ccc3330000033300000c0ccccc0c0ccccc3030303333333330c0c0c0c0c0c0c0c3030303000000000c0c00000c0c000030003000300030004cc04cc04cc04cc10133330101333304040404cccccccc10101010101010104040404000000001010000010100000400040004000400033333333333333
  | 2 => 0x44444444000000011111010101010104444000044440001111000000000000444044404440444111011101010101044404440000000011101010111010104400440044004401100110000000000440000004400000101110111011101140404040404040410101010000000004040000040400001000100010001000
  | 3 => 0x8c8c8c8c8c8c8c8e32223222322232288cc88cc88cc88ce222222222222222888888880000000212121212121212180cc80cc80cc80ce0202020202020204c4c4c4c4c4c4c4d3131313030303034c4c4c4c000000013130000000000004c404c404c404c413001300000000004c0000004c000001111111111111111
  | 4 => 0xc800c80000000003200000032000000c4c4c4c4c0c0c0c3131303031313030c4c4c0c0c0c0c0c3130313031303130c0ccc0ccc0ccc0cf030303030303030c0c0c0c000000003030000030300000c0c0000000000003020302030203020c000ccccc000cccf000300030003000c000c00000000003000000030000000
  | 5 => 0xcc00cc00cc00cc03300330000000000cc00c800c800c803300300030003000cc00880088008803300000033000000cc00000000000003233323332333233c8c8c8c8c8c8c8cb232323222222222c8c8c8c800000003232222232322222c8c80000c8c80003232000000000000c888c888c888c88b200320032003200
  | 6 => 0xcc88cc88cc88cc8b322332222222222cc88cc8800000003322222233222222cc880000cc880003320332033203320cc80cc8000000003320000033200000cc80000000000003311331133003300cc440000cc000003310331033103310cc400000cc400003303330333033303cc00cccccccccccf300333300000000
  | 7 => 0xcccc000000000003332333233323332ccc8ccc8c8c8c8cb332333200000000ccc8c8c8ccc8c8cb332323200000000ccc80000ccc80003332000032320000ccc0ccc0ccc0ccc3330333030303030ccc0ccc000000003330303033303030ccc0c0c000000003330000033300000ccc00000c0c00003330000000000000
  | 8 => 0xcccccccc00000003333330033003300ccccc8c8c8c8c8cb333303030303030ccccc000ccccc003333300030003000cccc88888888888b333202033332020cccc808000000003333000033330000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfeff7e0277c10cffe7aacf7efcf642ee8800100024800828050002248084008c7fff7e92dbc93cdfeaaecfdefc766aeb7e2f5e0211810cdca0aa8e5cf42642ca08001000008008080000020480040088312040928909309088848c9014006a03302040020101009080808c101400420200000000000000000000000000000000deff7e0077c00cefe72ac37eecf602ec7fff7e92dbc93cdfeaaecfdefc766aeb5c2c5c0001800c8c80228254a4060288cedf3e0076c00c6f672a436ee8f600ec77ff6e92db4934d7eaaecdda7c726a63ffff7e92ffc93cffefaecffefcf66aefcedf3e0076c00c6f672a436ee8f600ec77ff6e92db4934d7eaaecdda7c726a63
  | 1 => 0x7e2fde6e11b5cfdca0fabe5df52fd6da3020c06e0135c39080d0bc111509d612cedfbe6c76f4cf6f677a736fe9ff94fc77ffeefedb7df7d7eafefddb7d7bfe730000806c0034c30000503001010994100000806c0034c30000503001010994100000806c0034c30000503001010994100000806c0034c30000503001010994107e2fde4211a14edca0fa9e5df42f52cacedfbe4076e04e6f677a536fe8ff10ec77ffeed2db6976d7eafedddb7c7b7a6300008040002042000050100100091000000080400020420000501001000910000000804000204200005010010009100000008040002042000050100100091000ffff7e92ffc93cffefaecffefcf66aef
  | 2 => 0x8800914124a24a2815511225828d118cdd7cfdc1a7a27eacd773d2f7a6cf338c1120c1c181227280905190910609330000008141002242001051100102091100dd7cfdc1a7a27eacd773d2f7a6cf338cdd7cfdc1a7a27eacd773d2f7a6cf338c8800914124a24a2815511225828d118cdd7cfdc1a7a27eacd773d2f7a6cf338c8150a1c1a6227220575150a302c9310480008141242242201551102102891104010081c1802272001051108102093100dd7c7d81a7823cacd723c2f6a6c6238cdd7c7d81a7823cacd723c2f6a6c6238c8800110124820828150102248284018c1120418181023080900180900600230081502181a6023020570140a202c02104
  | 3 => 0x2283827e587dc35328dc3d095939dc732283827e587dc35328dc3d095939dc737eaf5e3e59dd8ddfa8aeaf5cfd36cefb2283023e585d8153288c2d085930cc730000002c001481000000200001008410228382525869425328dc1d09583958637eaf5e1259c90cdfa8ae8f5cfc364aeb2283021258490053288c0d0858304863dd7cfdeda7b6ffacd773f2f7a7cfb79c8800916d24b6cb2815513225838d959c8800916d24b6cb2815513225838d959c0000816d0036c3001051300103099510dd7cfdeda7b6ffacd773f2f7a7cfb79c8000816d2436c3201551302103899514010081ed8036f300105130810309b510dd7cfdc1a7a27eacd773d2f7a6cf338c
  | 4 => 0x8000012d241681201501202003808514010001bd881eb100180520800300ad11ffffffd3ffeb7effffffdffffeff7befffffffd3ffeb7effffffdffffeff7befffffffd3ffeb7effffffdffffeff7befffffffd3ffeb7effffffdffffeff7befffff7f93ffcb3cffffafcffefef66befffff7f93ffcb3cffffafcffefef66bef8800110124820828150102248284018c31204193890b309098858c9016006b0300000101000200001001000002000100a3d32393fe4b30737f8d4daa5af06967cfdf3f91feca3c6f7f2f43eeeaf629ed81d02191ee4a30235f0541a20ad029258000010124020020150100200280010401000191880a30001805008002002901
  | 5 => 0x81d0a1fdee7ef3235f5571a30bd9bd358000816d2436c320155130210389951481d0a1fdee7ef3235f5571a30bd9bd3581d0a1fdee7ef3235f5571a30bd9bd350080817d487ec303185531010b199d31010081fd883ef300185530810309bd110000816d0036c3001051300103099510ffff7fbfffdfbdffffafeffefff6efffffff7fbfffdfbdffffafeffefff6efffaa83133f7cdf897b3d8d2f2cdbb4cdff8800112d24968928150122248384859c33a343bfd95fb1d3b88dad985f30ef73312041bf891fb1909885ac901700ef130000012d001681001001200003008510a3d323bffe5fb1737f8d6daa5bf0ed7781d021bdee5eb1235f0561a20bd0ad35
  | 6 => 0xa3d3a3fffe7ff3737fdd7dab5bf9fd77a283837f7c7fc3733ddd3d295bb9dd778000816d2436c3201551302103899514238383ffd87ff35338dd3d895b39fd73210081ff883ff31018d53c811309fd13a3d3a3fffe7ff3737fdd7dab5bf9fd778000816d2436c3201551302103899514210081ff883ff31018d53c811309fd130000816d0036c300105130010309951089d0b1fdeefefb2b5f5573a78bddbdbd010081fd883ef300185530810309bd11ddfcfdfdeffeffafdf77f3f7afdfbfbd1120c1fd893ef3809855b0910709bf1181d0a1fdee7ef3235f5571a30bd9bd35ffffffffffffffffffffffffffffffff8800916d24b6cb2815513225838d959c
  | 7 => 0x816d0036c3001051300103099510ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8800916d24b6cb2815513225838d959cffffffffffffffffffffffffffffffff8800916d24b6cb2815513225838d959c3120c1ff893ff39098d5bc911709ff133120c1ff893ff39098d5bc911709ff13ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8800916d24b6cb2815513225838d959cffffffffffffffffffffffffffffffff8800916d24b6cb2815513225838d959c3120c1ff893ff39098d5bc911709ff133120c1ff893ff39098d5bc911709ff130000816d0036c3001051300103099510
  | 8 => 0x8800916d24b6cb2815513225838d959c81d0a1fdee7ef3235f5571a30bd9bd35ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb1f0e1ffef7ff3b3dfd5fdb31fd9ff3781d0a1fdee7ef3235f5571a30bd9bd352283837f587fc35338dd3d095b39dd7333a3c3ffd97ff3d3b8ddbd995f39ff730000816d0036c30010513001030995103120c1ff893ff39098d5bc911709ff13
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffa8de7fffddfffffef3a5ee7f756eefbfa8d4504109bfb5de53a5ee38516ee96bf89feffff7cf5b3feff54667feeca92ba89c657bd1cf191ee3a54662746ca92ba8944041018f111e43a54620506ca92878998003f3ca090dcfd544609ee8292828980003d1ca090cc38544601468292828900001018a010c43854420106827f7a05e7fffddfffefeb1a4aa7f756ec160f01feffff7ce4a2fadf40067fee80120a01c657bd1ce080ea1a40062746807f7805e7fffdcfdfefab120aa5f7546c160d01feffff6cc4a2bad700047fec006d7d04ffffefe75fef3bc70aa5fef86c6d780467ffc0c35f6f23020aa1f6106c040500bafbef6404a21ac500047ae800
  | 1 => 0xdeff89fffffffefff7feff5467fffeca92878998003f3ca090dcfd544609ee827f7d05ffffffefdfefbbd70aa5fffc6c5e4d01ffffffeecee6bad70005fffc005e4d01ffffffeecee6bad70005fffc005a48014504108aca44a012000185140012050198003f2c808098d5000409ec004c450039a842e20e6610c50001d8b800d2be89dff7ffdcfdd1eefa5466ef76ca6d7c05fffff3cfdf6f23c20aa5ff306c440501fbffffec8ce23ac50004fff800400401d9b7f3cc8c4020c00004cf3000400001410410888840200000008510000004019800330c800000c0000409200040040019a042c00c4000c00000c83000ffff8dffffffffffffffff5ee7fffeee
  | 2 => 0x40020141041098a8406008400285128000020100001018a000400840020102800006019800331ca00040c8400609228000020100001018a0004008400201028040060019a042d02c4040c84002c83280400200010000902840400840028012804002000100009028404008400280128000060018000210200040c8400208228040040019a042c00c4000c00000c830004000000100008008400000000080100000040018000200000000c00000082000000201c017b11ca0006008400607028000020000000010200040084002000280000200000000102000400840020002800002000000001020004008400200028000000000000000000000000000000000
  | 3 => 0xfffdffffffffefdfffbff7bffdfffd7ffffdfe3fe84ee35fff9ff7bff9f8fd7fbffbffe65fbd3ff3bfff3fffff37cfffbff9fe26480c2353bf9f37bff930cd7fbbf8fe04000003531d8532bff900057fe1b4ffd9b7f3cd9d5925e0bffccf317fb3baffc657bd1df199ef3afffe2747ffa1b0fe0000000111190520bff800017f5e4f01fffffffeeee6fadf4007fffe805e4f01fffffffeeee6fadf4007fffe805a4a014504109aea44e01a400385168012020100001018a000c01840020106804c470039a842f22e6650cd4003d8ba80484000010000820a440000000180100000050018000220000010c5000008a800400601d9b7f3dcac4060c84006cf3280
  | 4 => 0x29407600000003020c0100ab990001350001720000002000001005a118008911e1b2ff41041099b9596528fffa8513ffa1b6ff9800331db11945e8fffe0923ffa1b2ff00001019b1194528fffa0103ffe1b6fe19a042d13d5945e8fffac833ffb3baffc657bd1df199ef3afffe2747ffa1b2fe0000001131194528fffa0003ffa1b2fe0000001131194528fffa0003ff8082fa0000001020104428f55a0003938082fa0000001020104428f55a000393a1b0fe0000000111190520bff800017f6d787667ffc0c35f6f2302abb9f6117d2100760000000100080100ab980001352100760000000100080100ab980001350000720000000000000000a118000111
  | 5 => 0x6d457639a842e30e6e11c5ab99d8b935694076010000830a4c0100ab998011352d417620080023022e1105ab991089352100760000000100080100ab980001352d417620080023022e1105ab9910893500057218000220000010c5a11808a9110000720000000000000000a118000111bffbffe65fbd3ff3bfff3fffff37cfffbffbfe26480c3373bfdf3ffffb30cfffbffbfe26480c3373bfdf3ffffb30cfffbbfafe04000013731dc53afffb0007ffbffbfe26480c3373bfdf3ffffb30cfff9283fa00000c302090dc3df55a00cf939282fa000000102010c438f55a000793bff9fe26480c2353bf9f37bff930cd7f2d417620080023022e1105ab99108935
  | 6 => 0xfffdfe3fe84ee35fff9ff7bff9f8fd7ffff9fe27480ca35bff9f37bff9b0dd7ffbf8fe050000835b5d8532bff980157fbffdfe3e480e2353bf9ff7bff938ed7f9285fa18000e2000909cf5b55808ed13edf5fe39a842e31f7f15e5bff9d8b97fe9f0fe010000831b5d0520bff980117f8085fa18000220001014e5b55808a9138080fa0000000000100420b5580001136d477779ac52fbae6e71cdeb9bddbbb500077318001238a00050cde11a09ab916d477639a842f32e6e51cdeb9bd8bbb500077218000230200050cde11a08ab917f4d77ffffffefceeebbd7ab9dfffd356d7d76ffffefe75fef3bc7abbdfef97d697876450400835b4d2102abb984117d
  | 7 => 0x9282fb00001018a010c438f55a010793fffffe3fe84ef37fffdffffffbf8fffffffbfe27480cb37bffdf3ffffbb0dffffbfafe050000937b5dc53afffb8017ffbffffe3e480e3373bfdffffffb38efffbbfafe04000013731dc53afffb0007ff9287fa18000e302090dcfdf55a08ef939283fa00000c302090dc3df55a00cf93edf7fe39a842f33f7f55edfffbd8bbffe9f2fe010000933b5d4528fffb8013ffe9f2fe010000933b5d4528fffb8013ffa1b7fe18000231311955edfffa08abffa1b2fe0000001131194528fffa0003ff8087fa18000230201054edf55a08ab938082fa0000001020104428f55a0003938082fa0000001020104428f55a000393
  | 8 => 0xfbfaff4504109bfb5de53afffb8517ffffc7ff39a852fbae7ed5fdffdbd9bfb7bffbff26481c3bf3bfdf3ffffb31cfffb3b2ff00001019b119c538fffa0107ffb387ff98003f3da098ddfdffde09efb7b382ff00001019a018c538ffda0107b7bffbff26481c3bf3bfdf3ffffb31cfffb3b7ff98003f3db199ddfdfffe09efffb3b2ff00001019b119c538fffa0107ff9287fb98003f3ca090dcfdf55e09ef93
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x28818000001440800000082080000004103000000208100000010404000000420800000021030000001081000000084040000004200000000000400000000018000000000800000000020000000000
  | 1 => 0x6081800000304080000018202000000a1040000005081800000284080000014202000000a10000000048818000002040c000000c2080000006103000000308100000018404000000c2000000005104
  | 2 => 0x2608180000130400000009220600000481040000024081800001204080000090200000001210300000088818000004040c000001c208000000e103000000708100000038404000001c200000000d103
  | 3 => 0xc051018000601080c000300440800018022030000c0110100004018810000200c404000088c20000000680818000024040c0000118208000008c10300000460810000023040400001182000000050103
  | 4 => 0x14081018000a03880c000500c408000280620200014021020000a01080c0005008404000280220400014011018000a00880800031a040600018902030000c461018000604880c0003020406000180e203
  | 5 => 0x24021010001200880c0008918400000440e202000220310200011018808000811840600038902030001c081018000e01080c000700440800038022030001c011010000d23080c00060144040003006202
  | 6 => 0x118011010005400880c00281184000014002204000a0011010001634080c000b120406000588c2030002c021018001501880c0009118406000488c20000024071018001202880c00090084080004804203
  | 7 => 0x12a021018009434080c0048808408002440420200120281018009001080c0048004406002400220200118261018008c1308000046090400002300c20100118031000008c01080c00460044080023002203
  | 8 => 0x228461018011412480c008a01440600450042030022801101800d501080c006a092406003500a203001a202102000d023080c00680a04060034010203001a005101800d001080c00680044060034002202
  | 9 => 0x8c1aa02181c6004340c0d30680206061a34010303
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 138 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 138 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 138 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 138 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 138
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
  | 4 => 27
  | 5 => 445
  | 6 => 733
  | 7 => 94
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xffe1cbc7efaec8b7ec54be0be0dc2638df5c627dd8a2a286d5b834d9d3869367b67677749e61528c9a0c9271839a7bb87f9d4bb27dc2f8156f1aa81256ddcd2e5448b360487605253e75ae713a4bff3c38771b792abd402c284080922165927e170b24a71393e74c0cf5ac5c
  | 5, 0 => 0x23bbdd1523815ec92303157422af69db210d330a1e847d6d1e5e90ba1d99133d1d5907d21bbf7f831b53de3b1ae94b551abf3b441a2b48a81914a26b17b0c6ce1698f79416529dd815bd2e7c15bba64515311b1d14fbba491435a1ab13984eae1336ef9e12dfa89d1225534311defc6011095e1610cac6541043c7331034f2250fe5167b0fc713eb0fbb749a0f86565a0f27a5a20e8e73fd0e61368f0da551a50cfb20030cf1da360cec16320c610cc20c5ea9870c0feae40bf2d3070aec2de609e55c45098932a208d1044b08c7958e08b46d51083c7b0507e9fb1307ddca4d04e1c78203f026fd03ecf61303c794b20330e5cf02b17282010d4aaa00a7eafb
  | 5, 1 => 0x5363749c5335566b530d56d652aea61e529387c951a7b8655181514a5061941f4fe5b72e4f8aef1b4f34ea804eaeb81c4e61a3284dc5a1424d6030dc4cf62a714cd41d7d4b9fbafb4b71aadd4abc31b74a2b64434795ea2e46a4696c4569510b451063dc444174144423817e43e2c35c429af5ec420dbbef41cda7124139db3240a90dbe4084b233403d6c763fb6bc293dcf35c53d2f4e913c9271df3b35c29d396f392d38771b793845052b37337a4e370cbf3035be991a3505427434b94f8d30ead967300ead3f2fdcc89b2ee3ad4e2eaa78e82e4bc8302de3c8ed2dc355642db123c92d4623742d2a737c2945e5e5290bbedf28caf1b428b5187125e1203e
  | 5, 2 => 0x755330637549ea967517cdda74b91d2273fe863f73700db07351bea17319f9d27032c2506f82fea66e78025c6cd1d2c06cbbb0a86c5d6c766c51871a6a9a506969965b9568c5cfae6815fc6c671f678a669bfe1765d8acee65c4ea066575122e653667d86523efb06513912164fad8df64b9ab5a645a3bb06370bbd962c8312762c6e7b662bda1e9622cd47561c1332d60e8e84560989d9a608db12560746da460581ad15f52fc7c5ef655a85d1680255c61649f5a2f67fb59a7e89b594cfd8f5913efa358eb73f0587fd2a857824c1c57573d15568619df55f190995592dfe1555e07c45558c17b54ebf6b7545b294353ef87fb53c623df53a221ed53940723
  | 5, 3 => 0x93fad9e993d7ab4d9399e3e992fb1644927deebc925e399291c7b7f090cc0811900459788e735c928e10ccde8e108ee98dabd6c28c8dcff88c0d87fb8ba490888b84ec7a8b818f048a3d1f0a89de6e5289b36ec389779d4088f189aa884b1a588841d48b877a9982875c73a5861c83cc8611e3c785c6f93085a3aa0c8567fc9284f237e583c5ff7783575470826e65218253040c821c7ba18141b8e27fda2b907fcdbddc7fc9bcb57f8335fe7f4b18bd7f3cf0687dab303e7c63186f7c243dcb7bd557017b69c6d27aec88817addb3737aceda117a7029597a539e207a41313f7a3e0c9d798ac8737974d27c7803523e77965160777aa15876e6845d757710bf
  | 5, 4 => 0xb8a80af4b893bbbab6b9f392b532d649b50dfc91b50b2ceeb44a0874b424d9c4b3f3b038b3a51514b394ff80b2fbcddbb2cd8ad6b2b1d796b29ec3b9b0d7e8c1b072b77dafe46cf2afe1ea09af7648c1af25b46faeea3562ae532cb0ae4db32eae08858fad081210ac4461baaba9dc8aab29cf77ab2432c9ab12e4f7a9c226bea8e1dba7a85f4f7ca8522b89a6e58fe0a6a75005a5fd677ca592af80a46c8f98a3e613eca3663683a28ecbcfa24918e8a1b84b74a1046921a09d158ba06f852ea0258ee9a0215d27a00948c5a00680db9ed829b19d115e1f9cea00149cba7ecc9c5decb59a41c1c09a2825a099533a369897ea1c985341dd9731bf2294cb372c
  | 5, 5 => 0xdb15dc20da49749fd9f4ef04d9acdcecd91c0f78d903d381d8f6dcc2d8522798d7dbe39fd75eabc9d6cd5221d67f2ea3d5f6ea1fd53d5d83d5118939d31d1226d316515dd2fdd494d1fc1418d1eee3f6d15a47d4d1358e85d10cb2d1d0ae0219d0a97b26d01f65d3cef6ce76ceed0379cde3821ecdcd228eccbb0b7bcc51109ccb5f8cd7c97106d8c8e5c185c855b79fc7e42d3cc7196937c6889bc3c5f3b7d0c5ce48cac5857e15c55b257dc401439cc2ff002ac2d7cff4c2cce36ec29d6226c26e32b6c240d00fc23eb16ec21e2c52c1e21f57c1b1fd1cc12042a6c059166cbf2ff296bea993f3be58b10bbdd45883bdb61824bcaf2a6bbc27b4f5baefb763
  | 5, 6 => 0xfec21049fe24e1d0fe2127d5fdb62c8cfd2b3739fcf8b4e5fca2c87ffc8729d2fc2fbbadfb757681faff5919f9c0ab42f96922cdf8581dfbf74a8e9bf71871dff6b9c127f68ec198f68c5e80f62dadc8f62824a4f621f908f602ae39f5e77baef4e5e058f4028019f3166e6cf2bc5fc9f012a1e2eec8a4dfeea43c41ee9c1a6cee69f427edb99719ed0371b6ea60e3d9e9a37300e85c0296e8108ebde8007d53e74d3d94e7143526e7084fcae6dcda20e66118d8e5457ea3e508207ce455f42de3c1d732e335c3d3e299419fe25997abe1846a55e084de07e0607319df083317dd9f1e79dc91b593dbddab7adb720a32db60ec56
  | 6, 0 => 0x170d897e16de645816a25f60167cc2c316100c601608937115cfa29314c9eb14148ece6b1468faea145aaf3b144a567b140a4a3213b9c3111351829f11f03cd411ec1f361179c0a1111676801109ddd610e8f32d109d7f541082ca66101b59110ffa7feb0fbe106d0fac7ac70f85a7b30f4114950ef334200eefe14a0e8e73fd0e2f53140d14f4620cfe2d5a0ce438740cc22b800b8b0e640b0a0d470afefb050a4278900984c6ef095d17aa08f8b39008b7a6f207fdf76107cb4da50768a097068376690535e2e604c36f200454e5f204341b57041070f303fc830603fa344103b7da4a03425ce7023da26701fcf0900183da030112603d00e12dae00006513
  | 6, 1 => 0x33054d3b32e5fbbc32d34a5632b10830327c7d04327939dc31f7e2b431d83a7c31b9c5af31a0703c31961e90317d563131430c2d313edb5e31005a5930ff3cc130ead967306b09302ffb8c372ff844772f8f29322f7836382f4471d62f3fda462ea37e382c7bfa4c2b32192129ddfa7a29dca44d299786c8283f78c927e07bc527c81db4274c75c826a81d4c26460bbe25fdf8bb25bbc8ca2514508a25019f24246dcaf123e1b7922329fa6322dc426022abafec21232dd12100ebab2096ae6e2079048e1f3f1c4e1ee1a9111ea66d3f1e5e90ba1e48fa021df1f33f1de0fb051d61377d1cfd437f1b53de3b1acbddc71a81b71a195f74301944d73e18e103f8
  | 6, 2 => 0x482fe28e482b45f947ceeccf468e04a44637ada746311eac45fd373045ab9a484530fa39444e756c44460e5c4441741444099ede43ee50a643e2c35c43b9fafd438ca306437d8b7f433ec29143008fa742da25c94149bbcb40bda86c40aa37f840a3b3863fb139033f559bb83ee689ae3eafce703df4d4423de7e0a73d8a4b373d0091c03bf6415c3bd7cf943bb9d1de3b3cd6063acbc1763a8836ae39b32eb4399ca66b393df5b3390efd9138dff9e5389daa1c38481177381cf2e237bbfe1837337a4e3732628f3692d14135e84fcb3599c8e635863def3539d81c3537f89934edaf9d34d6177a347a28ff340c7ccd33c651de33ab64fa33720f1b335b89fe
  | 6, 3 => 0x58eee86358b534da587fd2a8586b88935842d63c5834445f57dac60e57cec5c5579ca909579256475760398b574216ff573df8515730a17d571e44ee57155a6f5703494d56acf56156848cfb5639192255c338d155812b9854eedf1654b87e4e5489a33d548661925430a3cd5406f6bc53ef87fb53dc3d365363749c534194a0531d45d152f294d052aa1f2b5204fa0351b16e5151072e9d50f17b3950825f8b506b030a4feec8464fd6fd164fa482f14f425c8b4e5478df4e2ffb6d4dc3ab6b4dab238b4d99e4c54d74c1dd4d6030dc4d5571b04cdf981a4c8e8f614c7bddfb4bd0c8e04b29f2c94b1a0b6d4a9ddf6a49f3086c49edb4b0499fc189494d8c10
  | 6, 4 => 0x6fda18806fb4c19f6f23f42b6ed843656e1eba016dfc06836d5f81be6cd951316c6881536bd45b246ac8544a6965590669393e0e68f34ca868dd7e2568c5b77068afc54b68ad2aaf6877815a674622a86711cf2a66e24de266c80b756685bbcb65c6391965ac714065941c5d657055b5653667d865356ba5651a29426513c231645e64cd645a3bb063d8fa386384b82762bc2c99629c360c620abc3061eb5cf261229c2e60e9710e6091ceba6084115f5f3174415f24de625eee99cc5ee01e1c5eb2aa325e808d765d9715585d628ea25d1680255c6b10bb5bd261ac5b9ff6d75b21a1765adb7f7d59dc38a659c06510598e48545972218b595dcf5f59414839
  | 6, 5 => 0x81d37a8a81c683ad8141b8e281357f028102e7c180fde0d480c911c1809b115080885fea7fbf1c007fb3587c7f634e7b7f606b487f5504e57ebc55d67ebbd0217e8bd46d7e881a727e60a3d17e4ba3f47e3681337dffc10e7dc9b4b07dbfabec7cee1c6f7cc1f5777c8fd8bb7bf065337bce1c077b9ba5e77b69c6d27b664bb67b1eaa0f7addb3737ad1c2707a7cad1d7a3913617a279ddf79deb99079cf0a1b79b7110d7961ee3678c03057788d0285787827fa782e51cd7803523e77fc9e6276e6845d76ade4857520639074e8e1f874d7e0ad747577fd744bcd4e7332181f7298d9a37196cd267140110670e5847a70b76d15704f405f703d27fd70235e05
  | 6, 6 => 0x9ad404d69aaf9c3899574d21990d267498cb39c298ba4fdd985341dd9852f4fe97bc4a4a974433399731bf22971257e39673bc87967225259598f8d89508321d94c9e0f5938a298193871545935612ea93555a6e92e927fd92e61e95925d83d391ef9728916f109191588dc69132a11390d7eca190b5a53b90978929906471f08fe465688f8079988ef27e3b8e61b0c78e58c91a8df3770c8cff9f0a8c7e9ded8ba063bc8b14505d8af957958af488578ad1a8508a864e9c8a3d1f0a89de6e5287cc0abb878422ea86cb047486aa738c85a8abfd85862027857113ac854bad308543fdeb834ede7a831b47fa82bbf9d2829be04d827b89de8255be5482415543
  | 6, 7 => 0xb6b9f392b6ac893fb6a8623cb67a6c83b6655e70b6624043b6476d72b61bbbcbb607b741b5bdd1e9b4e69fc1b488b2efb479dde1b473bf25b447dafcb4374fa7b411ad49b3c54776b3ba53cfb3a11441b36f8b01b36186d4b32e5655b3059859b2e0a614b2c8d7c5b15d77aeaf4a9febaf46c779ae2a4801ad8e852dad53df27ad060cedace0048aac84215bac4f3716ac07d508abc3a638ab58fe01ab26e145a9550c6ba875c240a841f93fa6e0c42ea6821376a5e25b97a545776fa50e243ea4e7811da4204092a38f731ea323d1d6a25a5714a247a5aea20b3f14a1fb3c43a0ffbe86a0b59b25a09d158b9f8c5b059eafbb8f9dc2aba69cfb53bc9ce9ef5a
  | 6, 8 => 0xce5428c0cdff43afcdc86615cd58b4e5ccdfe839ccd2e0f7ccc6d1cccc59baffcc3269eecc003137cb6cbea2cb232454cac21cb6ca9256e0c9a57ac7c9a47334c9294ec4c9008e79c8bf124ec85ca5c4c83d3a6ec82a8908c7de89b6c7cbd850c7a5af52c74dfedfc742d0f7c6ca9b3bc696bc46c629fa66c6242583c604b4f5c5ca3b38c56afaadc50b5cd1c45200cdc43709a2c3bc6993c344b8bcc323a93ec2be4c71c2b6fd13c2a4578bc26b3279c247c3b8c2456a57c208fad9c1ca31ebc18bff01c13e1e8cc05b1a54bfe7ee3fbf6964e8bf2f22e0bdedfb5ebb91b651bb57a392baf5a91db938f644b8c79a54b84a9e7cb83e9e0eb792781cb70e598c
  | 6, 9 => 0xe2d1e269e2a423ade299419fe1f8a205e153a081e0c0500ae054aec2e0510ecedff9a956df5d4845df2c192fdec49936de4e9ff4dde67811dddf9d47dda09adcdc96321cdbedfdfcdbcfcaa0dbb18e7edb4da194db3492a6dab5d8dfda2b6631da226944d9f0f26dd966eed7d95c5ad2d91139afd8d7b685d8b288f7d8a53223d867a800d834c70fd8218607d7e93eb9d7e07924d7ada9c8d740a434d72e4c09d6b15031d61c95b5d5a9b448d56418a1d552e954d520cc98d4c21be0d4881d89d46e68f6d3b21256d39e1992d3798aa9d295f12cd1e843e7d1358e85d0a97b26d03cddabcff00117cf929df7cf5f250acf0e756bcef6ce76ced4c182ce626c70
  | 6, 10 => 0xf74b9fb1f74a8e9bf71871dff6b9c127f696896cf69574f2f68c5e80f66e977af64c7153f64b54d9f62dadc8f5a13c38f4a75d90f4a6a8c5f3d3f9d6f3ab496ff3898b1ff34c98b7f300e757f2d73ca8f2c99a06f25a1520f256cf10f24fe464f23a5ff6f204cb47f1fa7d4df04d10f8ef934aa7eecf00b7eeaecd5fee96fe63ee861790ee22ba00ec65f564eb80b6eceb64c08beb3fd966eb014306eaf3f0adea84bc13ea67dd4ee9e57150e953c3a4e8865fd0e7ad1545e75126cae7389a09e72101e6e7146636e7143526e702f0b4e68852d7e6847fb2e6804f56e5537acfe4f948cde4c76770e4be45eee430bd3fe42d787ae3c1d732e37f4cd6e335c3d3
  | 6, 11 => 0xffe2a73fffc0ee5cfe7ca816fe4a8b5afe046961fdf10938fdebdaa2fd64f5d9fd5f8b50fced2c86fcde5778fcc1f08dfc8b3068fc2fbbadfb534a36fb35ccaefad3c5bbfaa4ff3afa9d1d9ffa9942b8fa598b61fa367c55fa0c502bf9f1bb10f9ea6636f92f2fbdf8ae28d7f8aa157cf857a422
  | 7, 0 => 0xb42d447bb166c5ebaa55eb51a70f0fe9a67660daa664eb58a5e25b97a323d1d697d0469894631e288cff9f0a8b622bdb7f6599de788d0285782e51cd76fc678f7435e8ff70235e056d7c93306c68815369393e0e6921a5eb6888f6dc66c80b75653667d85c2c0a3658bee1c65732413c52aa1f2b523d81b04ed059404b29f2c947bcca594637ada744460e5c44099ede438ca306433ec29142ca8537412fc6e5409c766e401f7a963dc29e75390efd913848117736487f0134dae90732b108302f8f2932289b38b22100a2811e4218c01b8e04da1acbddc71944d73e119f7c540a8bed6d0599a84b03a80900036b998203425ce702ee9daa0112603d0091c189
  | 7, 1 => 0xfdf10938fcde5778f7aa0c1bf499f33dec65f564eb41a4efeaf3f0adeaadceb4e8865fd0e7ad1545e7146636e43fecd5e3a73dc6dda09adcd8c16ed4d56418a1d3b21256cc9e836fc7ac3e4dc5ba9f02c57e2f84c50133acc2be4c71c2a4578bbd5303dcb9bca21db79a6cebb4e69fc1b4d3ee5bb479dde1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x917d075a5d6f6d64386f93385d5b5192767590737d7576506d1e61
  | 5, 0 => 0x96f5c7d0610835561616705185f46065705483d4d0901017c6100020929185821050718217a536c6c3d293d115b3d04463115610239713a05075529487d6c09
  | 5, 1 => 0x43715a5b61217502077d3d7c0704074d136b0080536b05616b4e3b624a05897171116f666d3d04075a312e074604693a1b4b066b5f615a0671055b4831494825
  | 5, 2 => 0x6c3d3b3d7d59076c09713161072911023906064607714601037b39077c8248846c3d3d3c803b6c0553386b8a6f07483d7c7d7f077c1c494b5b0671717071216f
  | 5, 3 => 0x842e003d0404617c5f5b315b153a0631635f56604909046c3d313d296c7d6c055f01394b2904415c5561050a5509643b7c7905448071106f53710588290b0c04
  | 5, 4 => 0x520a8c3b2e09092e185b216107070729485a48477e3f1e467d7304185b31550a4b612907310978555a847d5555480061070600315f0648314d061105317d8d31
  | 5, 5 => 0x396b29805331022e0e5b8e0548684811066c313b02815a5b45104f07610109093b056c09114848610561006c48864618484c217c4d8f09060905316b66051885
  | 5, 6 => 0x1107535f7d716f07005f35293d6c8b545e46404202804c2e3e097409316b55116c6a31313165070d3572113d773b6f070814073a780b717d5b7d6c6e1c
  | 6, 0 => 0x3348070035103d0006180400212c070a4880072e530702001148040e461a070d1e01061107070613090009050171330000291a00062e46091326311100000902
  | 6, 1 => 0x91205001a15070031151509090007091b00106b17097c09090d150e091009110700072b2907012909150e0e09050000095f075f1c071106070500301c002700
  | 6, 2 => 0x9090009094809150000001a09041c05071537136c0612001531060600076c0429001a6c6b09002e2a2c200009071113070006293b010209481a11070e090601
  | 6, 3 => 0xb0500060e6c070018095507210709800009530700070b090718040607001301051d37060502000e090002096f0901090b0900070900012e80091a150e003100
  | 6, 4 => 0x5f0021110700090200100400090509000115070706002f12003b18100321103b000d0e48077d0078096c0909090007000955022e0b7c7c132935310955090200
  | 6, 5 => 0xb04151a0d15310111180e10216f6f0e07531031041361070709553b076109045f150b090b000606870001240b281a100c017d00091115060e1c290909130002
  | 6, 6 => 0x90906152e001c09151c072a006f0007140d04000909231011101c001a09022a6c09091c0934010612001004100b0d0d05092901071a10094623612e010409
  | 6, 7 => 0xd091107711c3b090a0001003629057106070715094631110646296b000612007c090009100909551a0778131504610710090908323100072c3100000b100100
  | 6, 8 => 0x10060900110701000b80005346093d070900191822211c806b000a0d070600025f2c3d0007062d0e262907053d073b13017d02052c00717d257d7c2e0d13
  | 6, 9 => 0x900070431100f02046b0e6b0d31091f292e0a09096f00052a7c710d18092107310004071007050d0b070934090709070a16000100310915056f0771041c0207
  | 6, 10 => 0x60907096f0713070400156b00012e0e0a10113d0e0410130400010002070700311300000707020000052e091b07003d13070b0713071c071c13090709080014
  | 6, 11 => 0x46001825072113020036093b001a8000538006070a5309100710070b
  | 7, 0 => 0xe000007070004000910020002020407000200000902020203000009040000091009000907021000100e000207000e0001091000000404000909000904070000
  | 7, 1 => 0x7040700000e00040107070e0e0200020004040004020104070207010004
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 1 => checkCutEntry dom_367 roots_367 6 s ws hint
  | 2 => checkCutEntry dom_384 roots_384 7 s ws hint
  | 3 => checkCutEntry dom_385 roots_385 8 s ws hint
  | 4 => checkCutEntry dom_389 roots_389 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_390 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_367 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_384 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_385 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_389 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_390 goalM u ys) : RunD dom_390 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_390 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 296 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120))) (range_split (range_split z5_144 (range_split z5_168 z5_192)) (range_split (range_split z5_216 z5_240) (range_split z5_264 z5_288))))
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
private theorem z6_456 : ∀ i, 456 ≤ i → i < 467 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 456 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 467 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96))) (range_split (range_split z6_120 z6_144) (range_split z6_168 (range_split z6_192 z6_216)))) (range_split (range_split (range_split z6_240 z6_264) (range_split z6_288 (range_split z6_312 z6_336))) (range_split (range_split z6_360 z6_384) (range_split z6_408 (range_split z6_432 z6_456)))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 82 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 82 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 4 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 0 = true)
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
def RootG (s : Nat) := ((roots_390.map (· &&& dom_390)).sublists.all
  (rootCheck dom_390 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_390 roots_390 goal_390 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_390

theorem low_390 : Lower dom_390 roots_390 goal_390 9 := S_390.noCircuit

def dom_391 : Nat := 0xffffffffffffffff
def goal_391 : Nat := 0xa8ffabab03030303
def roots_391 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_391 : Lower dom_391 roots_391 goal_391 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_390

def target (x : Fin 6 → Bool) : Bool := (12177640668411396867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [14, 13]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_391.testBit r.val = true →
    roots_391.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_391.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_391, Avail mask256 roots_391 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_391 hfan 0 roots_391 roots_391 rfl hsup0
  set out := (execN C.gates roots_391).getD C.output 0
  have hout : out &&& dom_391 = goal_391 &&& dom_391 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_391.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_391 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_391 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_391).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_391)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_391).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_391 &&& mask256 = dom_391 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_391 = goal_391 &&& dom_391 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_391, hd63, hout]
  have hncT : ¬ IsConst dom_391 goal_391 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_391 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_391 roots_391 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_391, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_391 roots_391 0 roots_391 from rfl) hwsD
  have hL := low_391 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126748__k10_aux

theorem PEqualNP.Outside.V_meta_126748__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12177640668411396867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12177640668411396867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126748__k10_aux.upper, PEqualNP.Outside.V_meta_126748__k10_aux.lower⟩
