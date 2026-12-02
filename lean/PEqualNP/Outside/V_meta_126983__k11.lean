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
namespace PEqualNP.Outside.V_meta_126983__k11_aux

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

def dom_24 : Nat := 0x1010101010101010
def goal_24 : Nat := 0x10100010
def roots_24 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_24
def pairsG : List (Nat × Nat) := [(12, 28), (52, 20), (60, 28), (12, 4), (36, 4), (12, 20), (36, 20), (44, 28), (52, 28), (60, 20), (52, 4), (44, 4), (36, 28), (44, 20), (60, 4)]
def r1sG : List Nat := [0xc, 0x34, 0x3c, 0xc, 0x24, 0xc, 0x24, 0x2c, 0x34, 0x3c, 0x34, 0x2c, 0x24, 0x2c, 0x3c]
def r2sG : List Nat := [0x1c, 0x14, 0x1c, 0x4, 0x4, 0x14, 0x14, 0x1c, 0x1c, 0x14, 0x4, 0x4, 0x1c, 0x14, 0x4]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xc0c0c040404, 0x242424040404, 0x2c2c2c040404]
def goalM : Nat := goal_24 &&& dom_24
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7e996a5a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4040404000000002020000020200001000100010001000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ff5a3836aad
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x19f39185
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_24 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_24 goalM u ys) : RunD dom_24 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_24 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_24.map (· &&& dom_24)).sublists.all
  (rootCheck dom_24 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_24 roots_24 goal_24 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_24

theorem low_24 : Lower dom_24 roots_24 goal_24 4 := S_24.noCircuit

def dom_34 : Nat := 0x11000000110000
def goal_34 : Nat := 0x1000000100000
def roots_34 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_34
def pairsG : List (Nat × Nat) := [(16, 48), (16, 20), (52, 20), (52, 48)]
def r1sG : List Nat := [0x10, 0x10, 0x34, 0x34]
def r2sG : List Nat := [0x30, 0x14, 0x14, 0x30]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x343434141414, 0x343434303030]
def goalM : Nat := goal_34 &&& dom_34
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_34 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_34 == dom_34) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_34 goalM u ys) : RunD dom_34 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_34 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_34.map (· &&& dom_34)).sublists.all
  (rootCheck dom_34 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_34 roots_34 goal_34 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_34

theorem low_34 : Lower dom_34 roots_34 goal_34 4 := S_34.noCircuit

def dom_35 : Nat := 0x11001100110011
def goal_35 : Nat := 0x1000000100010
def roots_35 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_35 : Lower dom_35 roots_35 goal_35 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11000000110000, 32, 48)] (by decide +kernel) (by decide +kernel) low_34

def dom_38 : Nat := 0x1111111111111111
def goal_38 : Nat := 0x101000011100010
def roots_38 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_38 : Lower dom_38 roots_38 goal_38 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110011001100, 4, 12)] (by decide +kernel) (by decide +kernel) low_35

def dom_52 : Nat := 0x1111000011110000
def goal_52 : Nat := 0x101000011100000
def roots_52 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_52 : Lower dom_52 roots_52 goal_52 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100000011000000, 16, 24)] (by decide +kernel) (by decide +kernel) low_34

def dom_58 : Nat := 0x11111111
def goal_58 : Nat := 0x11100010
def roots_58 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_58
def pairsG : List (Nat × Nat) := [(12, 28), (16, 20), (8, 24), (16, 24), (0, 4), (12, 4), (0, 24), (0, 20), (8, 28), (16, 28), (12, 20), (16, 4), (8, 4), (12, 24), (0, 28), (8, 20)]
def r1sG : List Nat := [0xc, 0x10, 0x8, 0x10, 0x0, 0xc, 0x0, 0x0, 0x8, 0x10, 0xc, 0x10, 0x8, 0xc, 0x0, 0x8]
def r2sG : List Nat := [0x1c, 0x14, 0x18, 0x18, 0x4, 0x4, 0x18, 0x14, 0x1c, 0x1c, 0x14, 0x4, 0x4, 0x18, 0x1c, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c040404]
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x63f010e44947a2ab
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880004400440202020201010101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa0ab5252421dbde
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7cf634ddfb3204c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 29 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_58.map (· &&& dom_58)).sublists.all
  (rootCheck dom_58 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_58 roots_58 goal_58 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 4 := S_58.noCircuit

def dom_61 : Nat := 0x1111111111111111
def goal_61 : Nat := 0x101000011100010
def roots_61 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_61
def pairsG : List (Nat × Nat) := [(16, 48), (12, 28), (32, 48), (16, 20), (8, 24), (40, 56), (16, 24), (0, 4), (52, 20), (60, 56), (60, 28), (12, 4), (36, 4), (52, 48), (0, 24), (0, 20), (8, 56), (16, 56), (32, 56), (0, 48), (8, 28), (16, 28), (12, 20), (32, 4), (16, 4), (8, 4), (36, 20), (12, 24), (44, 56), (52, 56), (40, 48), (44, 28), (52, 28), (40, 24), (36, 48), (60, 24), (60, 20), (52, 4), (44, 4), (60, 48), (0, 28), (0, 56), (12, 56), (36, 56), (8, 48), (36, 28), (8, 20), (32, 20), (32, 24), (40, 28), (44, 24), (52, 24), (44, 20), (40, 4), (44, 48), (60, 4), (32, 28), (36, 24), (40, 20), (12, 48)]
def r1sG : List Nat := [0x10, 0xc, 0x20, 0x10, 0x8, 0x28, 0x10, 0x0, 0x34, 0x3c, 0x3c, 0xc, 0x24, 0x34, 0x0, 0x0, 0x8, 0x10, 0x20, 0x0, 0x8, 0x10, 0xc, 0x20, 0x10, 0x8, 0x24, 0xc, 0x2c, 0x34, 0x28, 0x2c, 0x34, 0x28, 0x24, 0x3c, 0x3c, 0x34, 0x2c, 0x3c, 0x0, 0x0, 0xc, 0x24, 0x8, 0x24, 0x8, 0x20, 0x20, 0x28, 0x2c, 0x34, 0x2c, 0x28, 0x2c, 0x3c, 0x20, 0x24, 0x28, 0xc]
def r2sG : List Nat := [0x30, 0x1c, 0x30, 0x14, 0x18, 0x38, 0x18, 0x4, 0x14, 0x38, 0x1c, 0x4, 0x4, 0x30, 0x18, 0x14, 0x38, 0x38, 0x38, 0x30, 0x1c, 0x1c, 0x14, 0x4, 0x4, 0x4, 0x14, 0x18, 0x38, 0x38, 0x30, 0x1c, 0x1c, 0x18, 0x30, 0x18, 0x14, 0x4, 0x4, 0x30, 0x1c, 0x38, 0x38, 0x38, 0x30, 0x1c, 0x14, 0x14, 0x18, 0x1c, 0x18, 0x18, 0x14, 0x4, 0x30, 0x4, 0x1c, 0x18, 0x14, 0x30]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0x242424040404, 0x2c2c2c040404]
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 9
  | 4 => 233
  | 5 => 438
  | 6 => 98
  | 7 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfc22af35fa933d9df8cb2e3fbdc20322989767805d8e3c634c5a1a6f0503c6f904d454dc
  | 4, 0 => 0x4785dc7446ca5924463bdd5b452e89df4468c2c6445909ea42168cd14179d26b3f255dcc3ea49f833da240a838e948873861147233c4b40f32d038de325b68b4319e045f318557f3312e2a4331185b822fc2b4012ec625222e05e1732dbbd43a2ce0a10b2bb4d76929900a66278a98a523d33936237aa9b621f9bd11212964631e39e2f51e044f5d1dd3260e1d5cba2c195b47ee191e1f95184a4b2215ae2551149115a913ceee621393c601134853c61267a372125518e910f17deb10aba8830fd8d4490f87812c0e6554a90e0727900d63672808f6810a08c905c5086b530c06bef2f506b5653806ad18760630fa75051bca9a04608a1f03467fca01d7a83b
  | 4, 1 => 0x9198c5d991731b018fc6fbeb8afb97948a6a875088f625d38890cd19843edc5383cf067380e2550b806c5b09802145107e3e2adf7e0bfd357d53c55b798f0ead78eb73467719b27f76deb53c76de325c75ddff4c753a4ab87402b521731cf84a7144617770833afd70345fee6f72b4be6d26d1356b6a457f6ab0ee1869a7d4f6683f64a46818a5a4679c87a366d81f606555e4306524d57e647f30f663843076634335696330504f62f00c7b62128da760a3f4cf5f8d01fc5e1b693e5c7a936657c4ae675643eb9555300c4854e1f7ee5464730b5089bc9b4e3811d34e17ac144db101ad4d5ef1e74b61eaf74aca36ae493f1b40482d12f047ed6de747e43d7d
  | 4, 2 => 0xce945657ce925e63cdb78c50ccdc5921cc1c7b46cb7513ddc8c1b75cc843ac8ec7724721c6c1715ec6010456c3d256efc376fc28c20f81fdbfbdd735bf86f66cbc98c22fbc05dd54bae0a6bfbace15e8b96e73ebb7efbac0b6aab147b66eecd6b4af44bdb49839cab37c3beab22838d3b1dcc698afa39f01af833942af401b55af1c8edbae33f581acf9c77baccd7825ac35c3dca963efbca8f169a2a8378c4da7a76a89a74f1da6a6fe1fe3a3b03d6ca0102cb19eaf22ab9dc0a5999d2723029c562e529c094f359b873eae9adc4e949adb3f799a94db8699cca1a0992e7f94991d0f4698655c5c95c64c9a953df9919449f840936e60bf92f0e52192d9c19f
  | 4, 3 => 0xfdc1bb80fc46cca7fc1ac594fc063524faf12b43fa851b00f9d0e98af6db26e4f63fa3abf4d9ededf4454ecdf3c47f1af1a6e1c0ef988324ef1e2f6deeb029e1ec09c8f8ebf364b9eb0a149fe9b1a2d1e8b79212e7b076bee5aa6981e53a93a1e36c7103e35fa2abe2ed7cbce24de239e1f6c629e130aa2ee01d2763dd580d45dc36b37ad84a426ad77dbb59d6a5d7e6d4888578d19fed1cd164abb0d0327731cfacce54
  | 5, 0 => 0x21981fba21555df020bf0d81204c3c811fcd483a1f60c1bd1f2dadb71efd5bda1e6230d61e39e2f51e32b2011d6de39b1d4e13bc1cd29db11c94dd661c71005a1ad8309f1a539d381972b0d51929eeb219257e511896a5d7184a4b2218479ef118010e061726cd4c16c75e0e15f474261598b21a14f0386114b0ea2f140f8e9c1385a36412350aea1206d5e311940c6a10af0379109e479b106f463b0fd25ac30fc11fd60ef6cc6d0d6367280ba5b313092bfd72083c47c8072ef68206fd574706cdd8720697423906783cfa05d74e8b0597cab10559bcca0510f7b6050c26cb03ba797203b14908036227a90355294e0218a34801b676540088a527001d36be
  | 5, 1 => 0x47fcd51047e43d7d47c0a1b04739147b46d75b49455e035a4301042642c4103b41ad95ac417e9800406640463fb900f03e7c21bc3cd9bdb63c8bd2f03c3966943bbb95d43a80237c39eb13ac393c955b3926982538eb407b38c816a03801563f37fddc4337f01bd5373d4b9f35bad3bc357ca40934dd6c4934c62dd53459750433db79bc33051b6732f886bf32e6be0a326e9b87311e030d31185b8231075643308ec841302297822fcfc0ac2fc2b4012f9946b82f938d4c2ed21f842e5b6ebd2d4e11132bdc6e442b0301e42aec7cc62a6781d12a3a46af29868e4a27253feb270a027726750b3725985fa825977abc250e7470240b12fa23bddbf622011fd0
  | 5, 2 => 0x667c84e465db9675656050ff6473cc2b640497d86395ee686388f00d632203826181858060e4c5e160a3f4cf606790235ff79cae5f6bf3e85f4f38695f004adf5ed9888f5e931b195e77cf5d5dc30aea5d0a7df65cb633135bdd383c5ab6921b5a7c2e3659751991580f9048576ad3f356ea4e6256a84b045661e71156441de155280a2153d77ff353cad61d53c8b018539e4a6b534144925307690c526b49485241c97751fbb8f951ef115251e62efb517f36db50b20a7c5089bc9b4f9484334ec31b4f4de7e8204db039834d83c1974d65d1644d40268c4c92dfda4b616deb4aaf693149ebfa0749a19d40498a274b49791c3949366b51492dc10f48e24ed4
  | 5, 3 => 0x8d31b73b8c5809f48af366d48a6161e288cf3e728890cd198834e6c487e098658644e99086275999854f5ece84aa875c83cf067382c0eb1e8234e68f81c3f81a817f44618138d568800013297fcdbe047f0a511f7eb19a357e6678c07e3e2adf7ddc8d887dc280b27d81da7b7d60c7807be52c537b30a6027b0bf75e7976f8bf795db571780555f07792f05e774b32aa76f1babf769b2173752d160474377ba073e7db00739e90db726d96ed723bf8617209d4c97062599b6fb0045c6e8343956dbf08c76c8a4bb36c4bff226c0d607869be600a69a7d4f6689a83b0686197096816b9326802cf6767cceeed67562a2e670357df67019f3166b5f88066920ee2
  | 5, 4 => 0xb3dbc7ddb3d3e101b3ad56a5b384ab33b35a9e80b331bd2db21a1636b18fc480b1001161b0ce4300b092c77fb0287f3caf03b90dae1baedfadca0b6badb4816dad73ed4babf7d9faab9cf385ab658eafab0d2a6eaaf5b479aae32ff0aa994e3daa7d356caa4ddc02a9362e76a7c07044a76cdb3aa6e6059ca6c99088a50cafcca42f9d69a37d8249a334cae5a2473551a1d1cd74a0683c849f4571f49f1d17f99eaf36939e6267ec9d2723029cfdb5b99c1fd1a49bebb0aa9b4b633799859e1599696971995a5ee49940dd459933b58295ee9a7b94e1b433943633ff9308156d92d0d32392a6cc5d9272e3719232146a91a2a28d90c28f008ff3d4388fc6fbeb
  | 5, 5 => 0xd6af71bed5d1be71d5315deed41116dbd3febf1ad2ede7d6d2c4c000d17b30dcd1030e59cfeed0c3cfacce54cf9bf9edced61b1ace5726d3cdb78c50cd78eda6cc9d7990cc9a5445cbd640ebcbc127a9cb29ed38c9824660c93072b3c8c1b75cc81b011cc7c38ebfc705ba8dc59417bec56498e9c526a0b2c4385e97c3d74530c3a2e742c20f81fdc1b54c3fc0bac597c09592a2c06bd80dc02c928cbf538053bf138b55be2e6a17be21c041bdf5348fbdf36af5bcce55c7bc221f49bbf12cfebb295038bae0a6bfb8435707b813d832b7be6184b7afab0fb6ee964cb6debdf4b693974fb652268bb61106b3b5f5e655b5343d46b509d799b4d8ae4ab40b46b2
  | 5, 6 => 0xff7938b3fefc02f5fe5f545afd46ddf6faf12b43fa89b8b2fa742693fa71ab0ef99d3030f91815e3f8380deaf7ad1efbf62c77c1f5ff46c5f5a1c12df2d51b0df25f48eff2378289f19bdbdef07e43bdf0279af7ef1e2f6dee9d4469ec8bd0b3ebe6d07ceb2752aceaaa1fcce9d2ecfee943dc03e8951503e8145f24e7c90e51e7b076bee6ee5668e6ac86e2e65b2058e616148ae53a93a1e40f98d5e32f8548e0130ad2dfd205eede4d73c2ddc6c89cdd650f6add49f8b5dce83996da06ee80d94c5fcbd8fe7d8cd7d86a37d7cd5067d7bc5516d75c8972
  | 6, 0 => 0xa25840639f4571f49b9229539a7e3fd4991e2b84990c9d059559ec0890cbf55b8890cd1988675fd08808e6468783cbf9872987d586e2dd8a84aa875c81a79242804b5e4a7fa450bb7e6678c07ddc8d887c8bf50e7be778477b30a602789b6152729331ec6fd8523d69d022d769a7d4f667c4e58567b815e1651b27d464e0a2d6636f00076190cf715f01d670526b494851e62efb5145408c4a8dd55f4a69f4f64211f51b394ee606361811cd321a78e32f7d8ad627d51f8727253feb21add9172173cb831e6230d61e32b2011c71005a1b4c851319c518d4180b6b9114f038611273ac8e110209bf0fa48b7e0c28b798099c5c18097d450e083c47c803b14908
  | 6, 1 => 0xff7938b3fece0fb1fcfdb681f8a6c941f2378289f07aa1cdebd62e85ea9f2b0fe8951503e7b792b8de3ec524dd10948edb4bd8b2da06ee80d91b1f47d3febf1ad2f3d8d7cb3bb005caf78906c93072b3c8ceb981c7ebdca0c54eee93c09b0805be2e6a17b80723a7b5e8fb48b384ab33b37a2a86b0ce4300ac024b9cabd58224aabd2a6aa37d8249
  | 7, 0 => 0xd3febf1a729331ec69d022d7099c5c18037515a8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 44
  | 5 => 44
  | 6 => 52
  | 7 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x7a3533354453037a4e2237a4e3537a252237a3525374543137b5430372250d3
  | 4, 0 => 0x6c5733124006c49250d4006c3b2517400543b33094007a5750254003b2522094006c574d254007a574e274006c332a0f4006c3b33284006c553b334006c5833004007a5425094006c251f0d4007a6d250d400573330004
  | 4, 1 => 0x7a5725094007b6c5425400544a3b334006c5725194006c3b3525400656057334006c574b254007a575133400796c57254007a6330254006c54452540074543b25400573b2504400573925094006c6b57254006c57250a4
  | 4, 2 => 0x6c5725134007d6c5733400795733304006c3f3b2540057251b094007a544e304007a574a254006c250d054006c4b250d400573b34064006c543331400575033004006c6956334007a6c250c4007a50250d400746757254
  | 4, 3 => 0x7a745433400675730254007a6c5633400706057334006c634b25400251b0d09400716957254007a6657254006c5747334007a57330740074572500400543b302540057330900400573b26094007a250d094006c6a57254
  | 4, 4 => 0x6c56331b400706c250d4007a6c250f4007a5725104006c3b25224007a6c54254006c675433400574933094006c5733164007a5c57254007a7357334007a5733034007a74572e400574a33004007a6e57334007a574e304
  | 4, 5 => 0x574425094006c553b254006c5825004006c44330d4007a6c3f33400563b33094007a7157254006c542a25400573025004007a7457204006c62332e4006c54251b4007a7457334006c6157334006c3b330f4007a4e300d4
  | 4, 6 => 0x572609054007a5751254006c3f331b4006c4537204006b6057254007a74330d4007a634e304006c443e334006c572512400573319094006c685733400543b25094007a54333046c574e271b5006c5433004007a6c57254
  | 4, 7 => 0x7a5745304007a572d254006c251b0d4006c543125400573b210940057502500400573b25094003f3b33094006c573300400330d09054007a5730114005433302a4007a6c250d400573b250b400675725094006c4e3b354
  | 4, 8 => 0x7a6c55334007b7a5730400573b2508400573825094007a33300d4007a5b5725400572509004006c5a251b400544e3b304006c330d004007a6c6325400573b251e400572b25094006c3e3b334007d6c57254007a5450334
  | 4, 9 => 0x6c5725164006c6856334006c3b33174007a7357254007a5725034006c6257254007a7454254007a5727254007a6c56254006c63251b40067574e304007a5433094007a5725074007e7a57304006c544b334003b250d094
  | 4, 10 => 0x7b6c543340057504b254006c543b254007a5046334006f6c57334006c3b353340054332a094007a503725400633b25094006c4e3b224007a544a334006c54453340074543b334006c675425400574925094006c57330a4
  | 4, 11 => 0x7a6057254007a54302540057250905400574b25094006c5425004006c4b330d4006c6757254006c44250d400756c54334007a6c3f254006257333040057331b0b400574e30004007a745725400746757334006c3b250f4
  | 4, 12 => 0x7a745731400331b0d09400250d0905400603b37254007a4a330d4006057251b4006c67250d400745733004006c3f251b400543b33304007a74250d4006c443e254006c6857254007a330d094006c5733134006c3f3b334
  | 4, 13 => 0x6c3e3b254007a5450254007a6c330f4007a574e2d4007a5733064007a6c54334007a6d57254007a6c58254007a5c57334006c574825400705725004006c5f54334007a5730254003f3b25094006c572500400713b250d4
  | 4, 14 => 0x7a6c55254007a30250d4006c3b330e40057251d094006c5749254007a7457304006c250d004007a745724400705725094
  | 5, 0 => 0x6c3b2e250d56c573b330357a573b25095573b3a250957f6c3b332056c5754332a57a6c3b330d5746c573b2e56e6c573b3356c574e3b3056c573b3225557332509055006c54332a47a6c57330056c574b3b255006c633b254
  | 5, 1 => 0x7a746c572557a6c64572556c574e331556c3b25230d56c573b251056c453f3b335573b2509075746c573b2356c573b331456c5750331b5007a57502546c57251b1556c5c573b255007a6c57334736c573b335574e3b2e095
  | 5, 2 => 0x6c5733250057a6c5746335573b2a250956c57492e255006c5725054573b2725095006c574b2546c4e3b300d5573b251b0957a5733302a56c574e3b2957a6c57372556c6957331156c57453b2556c57332a0057a6c4e330d5
  | 5, 3 => 0x7457503b2556c57533b3356c3b25200d5716c573b2556c57331b0957b6c573b2556c572509055746c573b205574e3b33095007a57250946c3b33250d559573b250957a573330255007a6c330d4573b2509035746c573b335
  | 5, 4 => 0x6c5746332a56c5746331b57a6c5d572556c573b333156c5749332a5756c573b2556c453b250d500573b330946c4e332a0d57a6c57332e56c4e331b0d56c643b37255746c57251b57f6c503b2556c6457251b57a6c5731255
  | 5, 5 => 0x7e6c6957335776c573b2e54e3b330d0956c57513b25574573b2509564573b25095006c3f3b254746c3b330d56c5749332557a574e3b3056c634e3b3050057251b0946c574a331b56c633b332a57a645733305006c331b0d4
  | 5, 6 => 0x3b330d0946c57443b3356c574e3331557463b330957a6c57302550060573b2547a6c543b2557a6c57331156c57332e1b56c574e3b2f5573b25090156c633b332557a6c5725245573b37250957a6c574b3356c573f3b255
  | 5, 7 => 0x6c574e4b305007a574e3046c574b332a557503b3025575573b33305573b332e0957a5750332556c5733231b500706c572547a776c572557a6c57332056c57433b2556c69574e2557a5750332a56c5d57251b56c573b30115
  | 5, 8 => 0x6c5733250556c574b332557a57332a0957c6c573b3356c57453b3056c573b2d2556c57403b2556c57331b1956c5730251b55d573b250956c57413b3356c57331b1156c57251b1a56c57523b3357a6c57453357a74573b335
  | 5, 9 => 0x6c573b332957a5733250957a6c57542556c3b37332057b7a6c57335573c3b25095776c57251b56c574e3b2e5006c57443346c573d3b2556c5733201b57a6c573b2556c6957251c56c544e3b335007a6c542546c67573b335
  | 5, 10 => 0x7a6c57502556c67574e3357a756c57335006c57392546c6449332e56c57543b3356c573b250756c5745331b57e6c573b305006c543b334573b3025095766c573b255573b33110956c3b33300d56c5b573b2557e7a6c57335
  | 5, 11 => 0x7a6c3b250d56c3b3a250d55733251b0956c573b251556c573b272556c574e3b325574e33090557a6c57250056c3b36250d57a6c574e255007a745733477573b25095573b33090656c64574b335573b3320095776c3b330d5
  | 5, 12 => 0x786c573b2557557503b335005733090546c573b330056c3b33290d5007a6c57254736c573b25560573b332a557453b330956c573b250357e6c57331b5006c67573347f6c3b252056c4e3b2e0d56c3f3b332556c3d3b250d5
  | 5, 13 => 0x6c574e492e56c3b251b0d56c574537335706c57332556c69574e3056c50463b3357e573b330956c573b330257a6c57251c56c573b332c56c574e251b56c503b372556c453f3b2556c5750251b57a6c57250957a573b33305
  | 5, 14 => 0x7a6c57250d56c57251b0957a6c54332a5574e3b250956c57251b185006057331b46c4e3b330d5007a6c250d4746c573b25557503b250957a574e3330575573b330956c57423b255006c57251b46c574e330056c3b2a250d5
  | 5, 15 => 0x6c3b330d0956c573b312556c573b2e1156c60573b255706c645733500573b250946c3b332c0d57a6c572e255007a57333047a6c54332556c574e332f56c57463b335006c57330046c57533b2557a6c574e3156c57493b335
  | 5, 16 => 0x6c572e251b57a6c574e3056c463b330d56c573d332a56c634e3b3356c3b37250d57a57503b3356c57251b0d5573b251c0957a6c5725235746c3b250d56c574c3b33569574e330956c574e49335573b3425095006c251b0d4
  | 5, 17 => 0x6c5725231b56c573b302557a57504e3356c573b251a57a6c5725205573b250d0957a6c57332556c574b3b3356c573c3b2556c5e573b335003b250d0946c4a3b330d56c57453b2e56c57443b255766c643b335006c5749334
  | 5, 18 => 0x6c574e3b2d5007a57503346c5749463356c573b330656c57413b2556c57251b1156c574e301b57a6c57452556d6c573b2557a74573b2557e6c573b2e56c5c573b33557504e3b3056c57453b235573b2e250957a573b33095
  | 5, 19 => 0x7a6c33250d56c57563b335006c57442546c57453b3356c5725201b5807a6c572557a746c57335573b25230956c67573b2556c5733251b5006c563b3346c3b33230d5573b33090756c574e4b3356c3d332a0d57a6c332a0d5
  | 5, 20 => 0x573b3309035006c543b254574e3b300956c3b30250d56c5749332e57e7a6c572556c3b33110d5006c574b3346c573b29255746c573b3056c57453b205573b25090556c3b37252057b7a6c572557a574a3b3357a574e33095
  | 5, 21 => 0x746c57331b5007a74572546c4e3b360d5573b25200957a6c5733315776c3b250d57457503b3356c3b33200d56d6c3b250d5573b33250956c57543b2557b6c573b3356c675750255007a57330946c5745251b5006c5733194
  | 5, 22 => 0x3b332a0d095007a574a3346c5739333057a6c64332e56c3b29250d557453b250956c57503b255006c67572546c453b330d57f7a6c57255574e332a095574e331b0956c33251b0d57a6c69572556c574e3b2757a574e4a335
  | 5, 23 => 0x6c6957251b5573b33090157e6c3b330d57a6c5733245006c573b2546c573f3b3353b33250d0956c57513b33574573b330957a573b30255006c3f3b3346c633b302550071573b2540057331b094005725090546c573b25005
  | 5, 24 => 0x69573b250956c57493b2557a776c573356c4e3b250d56c57433b3356c503b250d5756c3b330d56c64332e1b56c69463b3356c573b250957f6c57251b56c5745372556c573b25185756c574e3356c573b2f2557a6c543b335
  | 5, 25 => 0x6c3b250d0956c574e3b3156c694e463356c57403b335643b332e0956c574a3b2556c5733301b5006c3b250d47a6c574e2e56c574b30255007a57302547a6c573a2557f573b250957a6c544e3356c57463b255006c5725004
  | 5, 26 => 0x6c643b332956c573b330756c574e2e1b57a6c57251b56c6757332a57a7457332556c4f3b330d5766c573b3357a57503b2556c3b251c0d57a6c57543356c573b2e255776c57331b56c543b33255574e3b34095007a6c54334
  | 5, 27 => 0x7a6c574e33577573b330956c6757332556c66573b255006c57492547a6c572a255
  | 6, 0 => 0x6c573b33250d600574e3b33095006c3b33250d500746c573b3356c573b332a0d600006c57331b4006c3b332a0d5006c57453b255006c574e332a5006c574e331b56c573b3325096006c573b25205006c573b332556c573b332a09600007a6c57334006c574e3b305
  | 6, 1 => 0x6c573b251b57f6c573b332a66c57504e3b336006c574e3b2e5007a6c573b255006c573b3a2556c57453b3325600776c573b335006c573b333056c574e3b33306006c643b332e5007f6c573b255006c69573b2556c573b332e2560000573b330946c573b332e2a6
  | 6, 2 => 0x6c573b372556c574e4a3b336006c4e3b330d500746c573b255006c64573b2556c574e463b33600006c57251b4006c573b3309500006c573b3346c574e3b33096006c574e3b33500007a6c57254006c57503b3357f6c573b332566c69573b33256006c573b2a255
  | 6, 3 => 0x6c573b33115007a6c5733255006c573b332356c573b332a256007a6c57332a56c573b33251b6006c5d573b255006c573b332e50000573b25094006c574a3b3356c574e3b332e67a6c573b3325600006c3b330d46c573b3a33256006c57463b3356c574e3b330d6
  | 6, 4 => 0x6c5d573b33256006c57503b25500756c573b3357f6c574e3b3366c69574e3b336007e6c573b33500573b332509500573b332a0956c573b3733256006c57453b335746c573b33256006c5733251b56c64573b332a600776c573b255006c573b33205006c573b30255
  | 6, 5 => 0x6c573b252356c57503b332a6006c573b2e255007a6c573b335006c573b250d56c64573b3330600006c3b250d47a6c574e3b336006c573b251c5006c69574e335776c573b332a6006c573b250956c573b333025600006c573b2546c573b33302a6006c574e3b255
  | 6, 6 => 0x7a6c574e3356c57503b33256
  | 7, 0 => 0x6c573b254006c573b3346c574e3b3356c573b332556c573b332a5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800888888000444400044444000222200002222000111100001100000008088888888800000440044004400000002222222200000001111101000000000888800000000000444044400000000220022000000000101110110000000080808080000000004440444000000002020202000000000110011
  | 1 => 0x800880008008800400040044444444200020022002200100010001000100008800880088008804400440000000002200200022002001100000011000000808888008088880400040004400440200020002000200011111000111110008008800080088004000400440044002000200020002000111111111111
  | 2 => 0x8080800080808004040000040400002020000000000001000111110001111800080008800880400040004000400020222220202222210110100101101008080808888888884040404440444042020202020202021010101010001000808080800000000404000044440000202000002020202101000001010000
  | 3 => 0x8808000088080004404000044000002200222222002223100110011111111880088008800880440044000000000220020002200200110000001100110088000000880000040404444404044460202222000022230101010111111118080808080808084040404040400002020202020002001010101000000000
  | 4 => 0x888088888880888c44044404440444222022202220220111011101110000088808880880088044404440000000022202200222022011101100110011008880808088008004440000044400002202220222022203101110111001100880888080808080c404440400000002202220022022201101010111010101
  | 5 => 0x8888800088008004444400040004002222020222220203111010101010101888808080000000444400404444004222200002222222311100001111001188880000888800044440000444000022220000220200011110000110000008888000080800004444000040000002222000002020001111000000000000
  | 6 => 0x8888888800880084444444400040006222222200002223111111100000000888888808800880444444044400440222222002222220111111001110110088888800880088044444400000000022222022002200231111010111110108888808088880004444404044004002222202000220021111101000000000
  | 7 => 0x8888888888880004444444444404442222222222202201111111111100000888888888808880c44444444400440222222222200200111111111100000088888888808080844444444404000022222222200020011111111010101018888888808080004444444404004402222222202000201111111100110011
  | 8 => 0x1111111111111100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf77ff46dfffd8fff77ff46dfffd8fff77ff46deddd8b6f77fc46ded51836d23d7024bffc8ff301ab0405aed0cd80057000b7bc8db80004000962084b00000000122004980054000a51081280054000a5108128000700096ac8cb8000400084008020005300033bc0d90005300033bc0d90000300012ac0c9
  | 1 => 0xc765442da510832c2257024b7bc8fbc2254024a510832422500242110030309ab2525aef1cd309a82524843104208282525223149008002121222149f7fff67feddf9b62082b25252af1c9208282524003100f77ff46dfffd8ff301ab0405aed0cd101830001aec0cd101830001aec0cdf77ff46dfffd8ff
  | 2 => 0x8dc04f9b8402f0208800b92000270008800b920002700ff7ffdededddeb68d454d89a510e128d404d898400e02f77ff46dfffd8ffa542c449d62184bd23d7024bffc8ffd23d7024bffc8ff523d30243bfc0fd523d002429500345238002408400240000000012200490005300033bc0d9000000001220049
  | 3 => 0x80009801220649080009800000600ff7ffdededddeb6cf657dadb7bcefbcf654dada510e324f600dad00006208d404d898400e0288054980a510e12080009800000600ffffffffeddffb6ffffffffeddffb6adc7ffdbf7bffdbadc2cfdbc403f022dc28fdb4003700adc2cfdbc403f022dc28fdb4003700
  | 4 => 0xffffffffeddffb6efe7cfffe513f32efe7cfffe513f326fe28fff4003720efe7cfffe513f326fe28fff4003720cfe54fbfa512f32cfe54fbfa512f32adc2cfdbc403f0208800b920002700df7d7dadbffceffdf7d4dadad50e365f7d3dad3bfc6fd5f780dad0840624cf654dadb730e7b5a3d39a43bfc6fd
  | 5 => 0x8dc04f9b8402f028dc04f9b8402f025abd3bb63bfe7fd5abd3bb63bfe7fd5ab80bb6084272428828bd2522374988857b92b7befdb08803b9212ae7c908800b92122274908800b92000270008800b92122274908800b92000270008800b92000270008800b92000270008800b92122274908800b920002700
  | 6 => 0x7ffa8fff5a6376d7ffabfff5aef7edffffffffeddffb67ffa8fff4843724efe7cfffe513f32dffd4fbfad52f36cfe54fbfb732f7bcfe54fbfa512f32cfe54fbfa512f324fe00fbf00027203ddabfdb5aef7cdadc2cfdbd623f4b2dc28fdb5223749adc2cfdbc403f022dc28fdb52237492dc28fdb4003700
  | 7 => 0x7ffa8fff5a6376dffffcfffed53f36ffffcfffed53f367ffa8fff4843724fffffffffffffffffffcfffed53f36fffacfffcc43f267ffa8fff4843724fffacfffcc43f267ffa8fff4843724fffacfffcc43f267fffbfff7bff7fd7ffa8fff5a6376dffffcfffed53f367fff8fff69537347ffabfff5aef7ed
  | 8 => 0xffffcfffff73f7f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4b0c07007c099880a00060038018800a00060038018800000000000000007bfe17b8ff0ddda4b0c07007c099887bfe17b8ff0ddda7bfe17b8ff0ddda71fe11b8c70c55a7bfe17b8ff0ddda30f210b883044525b2e17187f09d8a5b2e17187f09d8a6bdc07a0fc0d9d820d000a080040504b0c07007c09988
  | 1 => 0x20d0e0a380742707bfef7bbff7dffa30f2f0bb837467220d0e0a38074270cf0d0f447c8b98d840108440082005cf0d0f447c8b98dc50d0944448a10d4b0c07007c099884b0c07007c099884b0c07007c099888e010e4438838858e010e443883885cf0d0f447c8b98d8401084400820057bfe17b8ff0ddda
  | 2 => 0x512e1118470850a512e1118470850a0000000000000001a2216183b01c8230f210b88304452102210180300402aed1eee7b8f7af5aed1eee7b8f7af5fffffffffffffffb4f3f8ff83f6677a4d1e8e780f6275a4d1e8e780f62758401e84700f2225f5fff9ffc7fe77fa4d1e8e780f6275a4d1e8e780f6275
  | 3 => 0xb4f3f8ff83f6677b4f3f8ff83f66773af2f6bbbb75ef27bfef7bbff7dffa30f2f0bb83746720000e003007022030f2f0bb837467230f2f0bb837467230f2f0bb83746725b2e17187f09d8a0a00060038018807bfe17b8ff0ddda5b2e17187f09d8a512e1118470850a102210180300402000000000000000
  | 4 => 0x7bfef7bbff7dffa7bfef7bbff7dffa71fef1bbc77c77a71fef1bbc77c77a30f2f0bb83746720000e003007022071fef1bbc77c77a30f2f0bb837467230f2f0bb837467271fef1bbc77c77ab4f3f8ff83f6677b4f3f8ff83f6677a4d1e8e780f62758401e84700f2225b4f3f8ff83f6677b4f3f8ff83f6677
  | 5 => 0xb4f3f8ff83f66779423f85f03f2627f5fff9ffc7fe77fa4d1e8e780f62758401e84700f2225ffffffffffffffffffffffffffffffffffffffffffffff5fff9ffc7fe77ff5fff9ffc7fe77fb4f3f8ff83f6677b4f3f8ff83f6677d52ff95f47fa72f9423f85f03f2627a4d1e8e780f62758401e84700f2225
  | 6 => 0xcf0def477cfbbad8401e84700f22258e01ee4738f3aa58401e84700f2225b4f3f8ff83f6677b4f3f8ff83f6677f5fff9ffc7fe77ff5fff9ffc7fe77fb4f3f8ff83f66778401e84700f2225cf0def477cfbbadffffffffffffffff5fff9ffc7fe77fb4f3f8ff83f6677cf0def477cfbbad8401e84700f2225
  | 7 => 0xf5fff9ffc7fe77fffffffffffffffff5fff9ffc7fe77ff5fff9ffc7fe77fb4f3f8ff83f6677b4f3f8ff83f6677b4f3f8ff83f6677b4f3f8ff83f6677df2fff5f7ffbfafd52ff95f47fa72f9423f85f03f2627a4d1e8e780f6275a4d1e8e780f6275a4d1e8e780f6275a4d1e8e780f6275cf0def477cfbbad
  | 8 => 0xf5fff9ffc7fe77f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840c000a1020002840400061030001840800061010001440c00051010000840c00021020000840400000040000000c0000002000000040000000
  | 1 => 0x2300520100134408004910300120404000e102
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 129 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 1 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 129 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 129 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 129 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 129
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
  | 4 => 139
  | 5 => 368
  | 6 => 46
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6d6a8dec6c4bff226b70cbf367562a2e65b9213e6509b81f613211085f2f93955d2247fc5a9a502659751991593651365660b31c55035fa85241c9774ffdfaf54d8196644adbe80d4774272546cbff1f45e390784596cccb41ad95ac418e14853bbb95d43b649d9238eb407b38ace82837c2f26633aac37a30078dd32e9b69472e88b0922e5b6ebd2d57775c2c6606ac2bb436ab292ec2b2287e0f9c2875f56027893a5c2758752b27253feb1cd29db11be8382d1bcb3f5519c518d419257e5113592e6011fe54ad1039a8f5101212730cb356f80c1503ac0891e636083c47c806d3d77603f3bcd40313a3c80218a34801d5aa6d00a7007900a5c421001d36be
  | 4, 1 => 0xeaa8214ee8951503e55ecbf6e42b3f9de042087edf0c5a56dcebf0dcd9ef0690d77fb34dd3febf1ad08782e7d04a6b3fced61b1ace5726d3cc9a5445cc50470cc724ae6cc4596547c20f1c88c08e2fe3bf4648dbbe5c21b9bcce55c7bc7f5751b7b9f123b6debdf4b537d220b3ad56a5b2f69ac4b2636134b092c77fae1bf3feabf7d9faaad011d9a7a7ede4a75d7897a48c536fa2f4fcf1a1daf29c9f8fa2649eb1a9909dadb23d9a18755699859e1594d4167d9347f01e8e5ea7088dd193da8a9e3bca899e87718993e993893c9420884615a3872987d58644e9907cdbf2957bec80177b8063ae7b30a60276080202729331ec725960d3717d9fa16e1ee426
  | 4, 2 => 0xfcbe9911fc6752f9fc577dbcfa5e9157f4f525eef4d85e67f3766ac0f2ccb535f25e8081f1fc98acefca3436
  | 5, 0 => 0x23cde99623bc4f3d22069533213fb07220a084cc2013b7331edfd11c1e1075ac1dacc3601d9ec3f11d88a7511d2cef0f1c89854b1c56f3841c4b01d81b2067e01aa89ecf1a799f2519c518d419c24769199acb1b180b6b9117d48742178e15a91699c8c21698e2c2127c4dd21273ac8e125a1b4211246b4f110209bf10feba9e10d06b330f8e53450ec8f1f10ec801730e44772e0cc25c3f0c7973e50c28b7980c1289be099c5c18098a3901078f46c10770486e0661396f065040de052bf180052681b40504ca7404e4f17304700947043d2f2b03c3cd9103bb8e51037515a8035e504003083efd02e6fd6e02990aaa020372d90163d8560042fdba0015f852
  | 5, 1 => 0x51c62fff5145408c513f672d502437524cf650764ceb2f974afbca1a4a69f4f64a09166649ead64848eac086489bd4df4884b4c3484ed639473edf8446b0cecc460164ef4450b3c84413e0bf4211f51b408286ed3fb162233efcaf563ea3a9cd3e728be33e6800ff3e32d2ed3dcb4f5f3da977b63d43a9653d1f9ac73cf96dcf3b958cf83b622fb43aa6087a39d8d39c375f80cc36f1e466367aba5a361811cd33ee5eda321a78e3319c883f316545f5313b3f2f30db2f842f7d8ad62e88470a2df853282c22f2022a7586212a0f228b29f6a3ce29ebefb129de23ec28eee801288944de277d453227693b8e272061852576c1ad250bf46424051ede23eecf47
  | 5, 2 => 0x83aea36a82ab3da082a40ba782196cf8804b5e4a7df3b1977db68f067d2849347cd337f67c8bf50e7c5b3b6e7c1568d27c142bfd7b40c0de7b06584979f6390b79a67794789b615278046ff077e0d29d77925d93777f62c97650c7e875613c5d746a7de773df39bc729331ec726a47cc71fa9e907000a0696fb2496b6f3bdb976f2a413e6e306cbf6ccf77456c5c7e5769d022d7693e91bc68dbd59c68d73dd667c4e585667057a26658019164e0a2d6647e62f263bb1384636f0007622fafa360bcafb66057e8985f3b8e395f390a8f5f2f52875de2f8745da7fe275d9ae0fc5d317d405c87ddc7597abdc85652747e55656388552548c1548a592751da01b9
  | 5, 3 => 0xaf43764baef6e20ead1ef656abd58224ab308d8cab0de6b7aaed7539aabd2a6aaab82fb9aa3a25e5a9f041f1a91e8745a8829cf8a81eabd3a6fe767ca5624b44a4f5ac41a46bc15da2d1a1fda2584063a1f2c312a11cef519ff84b289fd38e2d9eb1a9909de70cfb9d8a71079c1141579b9229539b04932e9aeba27b991e2b8497ac88b597839efb96a1558c967790ce9559ec089558c849936cdb3591698ddf91224af790e4dbd490cbf55b909fc9358d3961788cdcfeac8ccb4fca8a6aa1578a11eaab89f4d20c88675fd08827143f872987d586e24edb86778192865d8123865c250e85c25fb08582c93a8570ac0c8540f9b484f9148283d2318083b847ea
  | 5, 4 => 0xdd10948edcac4e0cdc19b0bcdc0b9c0cdb61c639db2045c2d9aabf7ed9162124d8891084d7bb0af7d77ef969d7669555d6e8a4b1d5d60b15d5865738d371df1bd11dd699d0aeebb5d0a768c5cfbb2bc6cfb275dfcf2639ebce11fda8ccb2ebd8cc06b480cb3bb005cb1bb109ca42cb04c99774b6c87296bec7555121c5b4d457c5abbaffc56790fac5146995c46794d8c29f85ccc2834219c2524ec8c2283ce4c1c375c6c09b0805c0044400bfdc5d9dbf4e85a2bf3d5279bf34f79ebf066e2abe325ababdd6a7f1bdc22089bc1d1a23bc02566db973f4eab856ba3bb80723a7b7b9f123b72b18a9b69580d8b488e6f8b2befb38b255d358b16f3abbb0c97dbc
  | 5, 5 => 0xfe9a9d98fdd0010bfdc3c559fd9c8721fd6dfb61fd2de2defcfdb681fc158941fb0b5fa5faf7fd5cf8a51d86f8772774f7eaf913f7e31dfcf6a4031af50469d1f49f198cf3f9d65af3b9bb93f38bd001f373a32df2f8f0d8f1d5b764f1a6ea77f07aa1cdf013a9adefd9b35eebd62e85ebd4995eeb7fa269e89d8938e8806cd9e80d8f0be77f3358e72decdee6e3490be6bde878e5cd874de51a3098e44b1b27e384fa26e19621d8e178766fe042087edf7e571bdf16f9bfde3ec524dd1b52dd
  | 6, 0 => 0xfdc3c559fab20693f94063c4f3ddeb66f2f72aeaefd9b35ee77f3358e716a449e1731f22d0aeebb5ce11fda8c7835ad3c5146995b7d7f8f0b229920cafc1b4d8aaa6fc909995314e92e556958ea5a9158a6aa157815c858980bb971a7cd337f6786117146f3bdb9762fc07aa5ef3e16459b09d3d41c6549641a6e5e139592b4f33ee5eda329b537f288944de1fc635c91edfd11c1b2067e0161cc20713dc6222125d58cb03bb8e51037515a8020372d900d94d03001dbf53
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb49209c11492203c401384a4614a57a4e34208042a2325083006122116508081081532243194427
  | 4, 1 => 0x29c81080ac199802b48a29652a1481091a0390099302962a49190e96b027911216b883904a511ca5
  | 4, 2 => 0xe2168d44494e5
  | 5, 0 => 0x690002c824384ec1902309027028af50c2150c218a8a0204e028003194e518c2a000613850409403
  | 5, 1 => 0x914a400000010a119467284e4385e00812061064000e5000e319d8d204e4390e3014051940008420
  | 5, 2 => 0x1e028ca109c6d00000690ec18067180454842101100080e019e45648a308cad28c610108501da7
  | 5, 3 => 0x2040048d80384e1080830b4001942018c2d00d81080033902a394670850301c85194a4084257814d
  | 5, 4 => 0x48141031452902761c0d28cac7842420120901204842718180380233a82590c837c54d091a10b472
  | 5, 5 => 0x4252340a0064549c890806718c890842720c0f084a129004000e100caf
  | 6, 0 => 0x210840108403184200042008461084211842000c60180230800308401
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_24 roots_24 4 s ws hint
  | 1 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 2 => checkCutEntry dom_38 roots_38 6 s ws hint
  | 3 => checkCutEntry dom_52 roots_52 5 s ws hint
  | 4 => checkCutEntry dom_58 roots_58 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_120 : ∀ i, 120 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 168 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_168 : ∀ i, 168 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 216 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_216 : ∀ i, 216 ≤ i → i < 233 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 216 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 233 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96))) (range_split (range_split z4_120 z4_144) (range_split z4_168 (range_split z4_192 z4_216))))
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
private theorem z5_360 : ∀ i, 360 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_408 : ∀ i, 408 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 438 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 438 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 (range_split z5_288 z5_312))) (range_split (range_split z5_336 z5_360) (range_split z5_384 (range_split z5_408 z5_432)))))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 98 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 98 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96)))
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
def RootG (s : Nat) := ((roots_61.map (· &&& dom_61)).sublists.all
  (rootCheck dom_61 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_61 roots_61 goal_61 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x4545000055500050
def roots_62 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_62 : Lower dom_62 roots_62 goal_62 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 52, 54)] (by decide +kernel) (by decide +kernel) low_61

def dom_87 : Nat := 0x44004400440044
def goal_87 : Nat := 0x44000000400040
def roots_87 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_87
def pairsG : List (Nat × Nat) := [(18, 50), (34, 50), (2, 6), (38, 54), (18, 22), (38, 6), (34, 54), (2, 50), (18, 54), (2, 22), (34, 6), (18, 6), (38, 22), (38, 50), (2, 54), (34, 22)]
def r1sG : List Nat := [0x12, 0x22, 0x2, 0x26, 0x12, 0x26, 0x22, 0x2, 0x12, 0x2, 0x22, 0x12, 0x26, 0x26, 0x2, 0x22]
def r2sG : List Nat := [0x32, 0x32, 0x6, 0x36, 0x16, 0x6, 0x36, 0x32, 0x36, 0x16, 0x6, 0x6, 0x16, 0x32, 0x36, 0x16]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x262626060606]
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc8a405933408bea6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800880000000110000001100002000200020002004000400040004
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb46a09113028cfd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61cbf3dbdf7c2083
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_87.map (· &&& dom_87)).sublists.all
  (rootCheck dom_87 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_87 roots_87 goal_87 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 4 := S_87.noCircuit

def dom_88 : Nat := 0x4444444444444444
def goal_88 : Nat := 0x4444000044400040
def roots_88 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_88 : Lower dom_88 roots_88 goal_88 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 6, 14)] (by decide +kernel) (by decide +kernel) low_87

def dom_106 : Nat := 0x5050505050505050
def goal_106 : Nat := 0x4040000050500050
def roots_106 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_106 : Lower dom_106 roots_106 goal_106 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 52, 54)] (by decide +kernel) (by decide +kernel) low_24

def dom_127 : Nat := 0x5050505050505050
def goal_127 : Nat := 0x4040000050500050
def roots_127 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_127
def pairsG : List (Nat × Nat) := [(14, 30), (12, 28), (52, 54), (46, 62), (60, 62), (38, 54), (52, 20), (60, 28), (12, 4), (36, 4), (38, 6), (14, 6), (38, 62), (36, 54), (14, 62), (52, 62), (44, 62), (12, 30), (12, 20), (36, 6), (12, 6), (36, 20), (46, 30), (60, 54), (14, 22), (44, 28), (52, 28), (38, 22), (14, 28), (46, 54), (52, 22), (60, 30), (60, 20), (14, 4), (38, 4), (52, 4), (44, 4), (46, 6), (36, 62), (12, 62), (38, 30), (44, 54), (36, 28), (12, 22), (14, 54), (36, 22), (52, 30), (44, 30), (44, 6), (52, 6), (44, 20), (46, 22), (60, 22), (46, 28), (14, 20), (38, 20), (46, 4), (60, 4), (12, 54), (36, 30), (38, 28), (44, 22), (60, 6), (46, 20)]
def r1sG : List Nat := [0xe, 0xc, 0x34, 0x2e, 0x3c, 0x26, 0x34, 0x3c, 0xc, 0x24, 0x26, 0xe, 0x26, 0x24, 0xe, 0x34, 0x2c, 0xc, 0xc, 0x24, 0xc, 0x24, 0x2e, 0x3c, 0xe, 0x2c, 0x34, 0x26, 0xe, 0x2e, 0x34, 0x3c, 0x3c, 0xe, 0x26, 0x34, 0x2c, 0x2e, 0x24, 0xc, 0x26, 0x2c, 0x24, 0xc, 0xe, 0x24, 0x34, 0x2c, 0x2c, 0x34, 0x2c, 0x2e, 0x3c, 0x2e, 0xe, 0x26, 0x2e, 0x3c, 0xc, 0x24, 0x26, 0x2c, 0x3c, 0x2e]
def r2sG : List Nat := [0x1e, 0x1c, 0x36, 0x3e, 0x3e, 0x36, 0x14, 0x1c, 0x4, 0x4, 0x6, 0x6, 0x3e, 0x36, 0x3e, 0x3e, 0x3e, 0x1e, 0x14, 0x6, 0x6, 0x14, 0x1e, 0x36, 0x16, 0x1c, 0x1c, 0x16, 0x1c, 0x36, 0x16, 0x1e, 0x14, 0x4, 0x4, 0x4, 0x4, 0x6, 0x3e, 0x3e, 0x1e, 0x36, 0x1c, 0x16, 0x36, 0x16, 0x1e, 0x1e, 0x6, 0x6, 0x14, 0x16, 0x16, 0x1c, 0x14, 0x14, 0x4, 0x4, 0x36, 0x1e, 0x1c, 0x16, 0x6, 0x14]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0xe0e0e040404, 0x242424040404]
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 2
  | 4 => 13
  | 5 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa4a6a03504e6dec5
  | 4, 0 => 0xf74dfec7f0264e89eda71c8deb503031de6f4286d27173f09eed1c4d6a5f46a851808a67506f19d819cc865809050aca00edca17
  | 5, 0 => 0xec2d39dbe4753e35d4ec69e8050bf61c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xea43a6204
  | 4, 0 => 0xeda54da624da734d7514eda64d7614da744dca54dca64d8764a7504da524a7604
  | 5, 0 => 0xda764dba765da97650da754
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141414141400140028282828000000005050500050505000a0a08080a0a0808141400001414000028202820282028205040000050400000a000a000a000a00101010101010101008080808080808081010101000000000202000002020000001400140014001400002828000028280000000050505050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffffffffffffffbbfe77deee9b6fce77fdabbf7d7c9dfd3fa512ffdc0dcfd42124009c48080d4f7fd9bb7bbd75dbb4210000180800090e77d9ab3b3d7499b91e8112639405c296e17eed9c6bfa3d66a17e659c6a9a2d442124009c48080d41882654c4c28b664bdedbff63b7f7f2b0440188211164903
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1c20d7c0b6c3f0bf040012c02081f03cbcfcffc1ffe7f0fffcffffe1fffffcffbcfcffc1ffe7f0ff7c3bffe0ffdbfcbf3c38ffc0ffc3f0bf1820c5c09643d09b6c1bfbe0e9dbfc3d93e4041f162403c2000000000000000090e40401162400c2e7df3a3f69bc2f644303003e00180f00fbffed3fdf7e0fc3
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 4 => 8
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xec2d39dbe9a8248fbc5e3568bc4bf937b473f6e694328e807f5165da050bf61c
  | 5, 0 => 0xf1da418121cad6d9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_24 roots_24 4 s ws hint
  | 1 => checkCutEntry dom_106 roots_106 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
def RootG (s : Nat) := ((roots_127.map (· &&& dom_127)).sublists.all
  (rootCheck dom_127 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_127 roots_127 goal_127 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 6 := S_127.noCircuit

def dom_129 : Nat := 0x55005500550055
def goal_129 : Nat := 0x45000000500050
def roots_129 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_129 : Lower dom_129 roots_129 goal_129 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 52, 54)] (by decide +kernel) (by decide +kernel) low_35

def dom_133 : Nat := 0x55000000550000
def goal_133 : Nat := 0x45000000500000
def roots_133 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_133 : Lower dom_133 roots_133 goal_133 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44000000440000, 52, 54)] (by decide +kernel) (by decide +kernel) low_34

def dom_138 : Nat := 0x55005500550055
def goal_138 : Nat := 0x45000000500050
def roots_138 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_138
def pairsG : List (Nat × Nat) := [(18, 50), (34, 50), (16, 48), (52, 54), (32, 48), (2, 6), (16, 20), (38, 54), (18, 22), (0, 4), (52, 20), (36, 4), (38, 6), (52, 48), (16, 22), (34, 54), (2, 50), (18, 54), (0, 6), (36, 54), (0, 20), (0, 48), (32, 50), (16, 50), (2, 22), (32, 4), (36, 6), (16, 4), (36, 20), (34, 6), (18, 20), (52, 50), (18, 6), (38, 22), (18, 48), (52, 22), (34, 48), (38, 50), (2, 4), (36, 48), (38, 4), (52, 4), (0, 50), (2, 54), (0, 22), (32, 54), (16, 54), (2, 20), (36, 50), (2, 48), (32, 20), (16, 6), (32, 6), (36, 22), (34, 22), (52, 6), (38, 48), (18, 4), (38, 20), (34, 4), (0, 54), (32, 22), (34, 20)]
def r1sG : List Nat := [0x12, 0x22, 0x10, 0x34, 0x20, 0x2, 0x10, 0x26, 0x12, 0x0, 0x34, 0x24, 0x26, 0x34, 0x10, 0x22, 0x2, 0x12, 0x0, 0x24, 0x0, 0x0, 0x20, 0x10, 0x2, 0x20, 0x24, 0x10, 0x24, 0x22, 0x12, 0x34, 0x12, 0x26, 0x12, 0x34, 0x22, 0x26, 0x2, 0x24, 0x26, 0x34, 0x0, 0x2, 0x0, 0x20, 0x10, 0x2, 0x24, 0x2, 0x20, 0x10, 0x20, 0x24, 0x22, 0x34, 0x26, 0x12, 0x26, 0x22, 0x0, 0x20, 0x22]
def r2sG : List Nat := [0x32, 0x32, 0x30, 0x36, 0x30, 0x6, 0x14, 0x36, 0x16, 0x4, 0x14, 0x4, 0x6, 0x30, 0x16, 0x36, 0x32, 0x36, 0x6, 0x36, 0x14, 0x30, 0x32, 0x32, 0x16, 0x4, 0x6, 0x4, 0x14, 0x6, 0x14, 0x32, 0x6, 0x16, 0x30, 0x16, 0x30, 0x32, 0x4, 0x30, 0x4, 0x4, 0x32, 0x36, 0x16, 0x36, 0x36, 0x14, 0x32, 0x30, 0x14, 0x6, 0x6, 0x16, 0x16, 0x6, 0x30, 0x4, 0x14, 0x4, 0x36, 0x16, 0x14]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x242424040404, 0x262626040404, 0x343434040404]
def goalM : Nat := goal_138 &&& dom_138
def NN : Nat → Nat
  | 3 => 6
  | 4 => 52
  | 5 => 40
  | 6 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xedcb2de1e25a0efcd6622f2a62d4306f2a2e4be5114d0565
  | 4, 0 => 0xfd9c749dfc75d7d2faa33010f949b1c7f86d3962f318b035ee836655eda51647eb3805f5e7f6bbede67fc5ece488df3ae2ae18dcdea6d8a2da118ec2d33a5f42d30fae96cee3268acc699987c4df19acc3b87ce1c049cfccbf233301bea26eacb0c5ac2eabcb8449a4daafb69874012694f89ae28a34d0c485e513bb828c15a5814fc9db7d22532a7cff9d577c7682e6677c9a7a6605a47965a381ff5e2cb72f4bef78144b0f87024464f83932070cb82bd60b261bdeacd0183f4dc2163052760ce06f2b084b254b02e930b90211f432
  | 5, 0 => 0xff2f4bbff5222b96eebf3e84ea29f4a4e7242968e1d84cacddb7ee35d62c8f9bc4a458d2bd9da288b8ea92dfade303bbaa06e524a3d5e392908c04a88f640bff8cedab7c85bd89af84e04797804afdb77fa96d32759c4d097475b03e6bc35b826695d7cf62526e1f5d3dccc25c88b7a656a6b10e5211672e4e11ff5536a24718347141ab277c99751fd868cc0ee9ea8c0db4da7f0bf184be0637ab2200221863
  | 6, 0 => 0x9f7c71e186e9c2f8359d7af40763e46b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1f5c836d7406401e5ce36d7346401f48536d74034
  | 4, 0 => 0x1f717411f757406501f75415006d7400401f5d009007dd5ce401f6d01500757280401d3050100797300401f74a15007dc5cc401b5cc01005cc04040207dd1d006d75904
  | 4, 1 => 0x1f6d72d007cd141401f5cb05007571c0401b5d631007db3c5401f747150075744047dd5d00d407dd5d3401f6d71d006d758d401f5c70500750140401f5cf11006d95d04
  | 4, 2 => 0x1f75315007db305401f3050500797340401f3c511007dc5cd47dd5cd194074f140401f74b15006d7340401734101007db5c9401d5ce01007dc5cf401f5cd09007db3454
  | 4, 3 => 0x1d34501007572c0401f5cc09007db5ca4
  | 5, 0 => 0x7dd5cf155f757340581f75741407dd3c5401f6d735007d734147dd6d731407dd5c747dd5d6315d69740057dd6d7354075740047dd69015607dd5cc57dd5d6355f7595d05
  | 5, 1 => 0x81f7573d4075730047dd5d5355f757305501f75729007dd30547dd5cc014075734047dd617415f757590501f6d731007d730147dd5cd15407dd345401f7572d207dd6905
  | 5, 2 => 0x7dd5d015407dd40547db697415f69740157dd5d5315f757400581f75735407db5d04
  | 6, 0 => 0x7dd69741407dd5d0401f75731007dd5cd4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88000000880001000100015401560002000200020110011001100112200220000000044000000440000880000000000010005500100055200020002000201400140154015428002800280028500000005000002000200aa00aa000154015401540002a8000002a80000000550055
  | 1 => 0xaa00aa0000000154000001540156a8000002a800055000000500000aa00000000000150015001500152a002a0000000054000000540000a000a000a000a1400140000000028000000280000450045004500458a000a008a000b1400000114000220022002a802ac4004400440044
  | 2 => 0x55005500500050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x400000a800402025c2b759d26dd4f9428000910000084030bd76889efc6e5c416a45112c90583002210822220191300400104400012047df7bffab77dbeba0142051128105811e97bf155afdf0ddfd2f7e2ab5fbe1bb8208400548824145643df88a97ee86ebfdfff7ddffff6fdfebbdef91bbecd59120adc4549b74365
  | 1 => 0xdbea47756c9179344a2b793726dd9db41442106e44132a6808002088000240801000411000048113f8e2fffd42ef6ae6f081dd5a045e450280020dc00225090b4207552810791016840eaa5020f2200400104400012047f5efd776bf7d3f7f4bdf8aad7ef86ee0821001522090516fa56ebbb4dbe9f3cf428977610391a3
  | 2 => 0x6df523bab648bc9a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x60c2f85503978317fbf3ed2dfc7b7fa187c3c05928768d44f0683d45a302e540204012800404029141a025140c09150081004a0010100a4e9c83417e141e609c090680b4201c81bffe5fffffd5fddc081825a4070900b810304b480e12017dffd27befe68fee9bbf24d2dfc517d8054c01a097020d106efc934b7f145f60
  | 1 => 0x2206d96901d7413fffffffffffffffffab3fe5f68fdf2eff567fcbed1fbe5df2206d96901d7413ffbf7fdafff7f7fac800b6104065c045f465fc2ad1dbc5cbfdf9f696fe3dbfd04001a000002a0223a327c05288d62e431fb7cbfa5eff1bf62c6f97d03d7c33ec58df2fa07af867ff7effb5ffefeff5b0f97c2ba5cfd1ab
  | 2 => 0x7fffffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa1030a1020a10008102061030610206100041030410202103021020210000003000020000100000
  | 1 => 0x8c102481000e1020c102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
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
  | 3 => 1
  | 4 => 66
  | 5 => 56
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xbbf5e347
  | 4, 0 => 0xf5222b96f4b467e7f1dd5365ee504f08e52acd40e4ad6fc2dd1bf650da35a24fd62c8f9bd19745bbc7ceb628c6dda563c354375ac24bc085c0670578bd9da288b8dc60dcb0f34f88ae06f732a84bed8fa7363a69a634de7ca45e9b5fa3d5e392a352bf889fc9517f9f14a1e693de853c8f640bff8f115b378a7c115786e9c2f884e0479783f7929f80da8fe4801f05eb7650769c759c4d096d2af4d469dd2bd165a4eeb361e4f3e95e3d6c0a5c88b7a659976d4f56a6b10e551bcebc4e94a39c48672d0c3fcfae593fce8e943dd9da9f37a680ac359d7af430dc39482e9f6e161966efbc13f1e02b118e8d281073d9920fa9d21b0ee9ea8c096cea230763e46b
  | 4, 1 => 0xfe9b710bf76b1961
  | 5, 0 => 0xfd26226ef6a5fc1cf04bd391ee504f08e8206d5cd19745bbcf0cd7f9c9ae4817c6128805c14ed348c0670578b92e67d4b6aed16fb6527920b6385b37a5b9778da56c3aeda10538f8a0c851c69fd6fd7c9f7c71e19f5e47599f2d00d69ac8fd7987fec4ae86e9c2f86eeb2f4b62e79b905ac53c4758a53cc5551bcebc541ff2e94e3029dd497cb575496ee831462a67a03fce8e94397726113870716c359d7af430dc39482c7132f625e65c60219dafdc1ff693541b431eec165a03e512a227461198c2390b24ce3b088a1a790784a33b0763e46b06e2fdf1053c3d2f03e5f12b
  | 6, 0 => 0xe8206d5c9f2d00d6165a03e5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0x519ac181a19b9a42000d68c81582444a4866c92290492691e0448247c8046ac003160442e4194507
  | 4, 1 => 0x21
  | 5, 0 => 0x1800000c0100000080c31800300c034086000006018000006000100020000000300000
  | 6, 0 => 0x60
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 1 => checkCutEntry dom_87 roots_87 4 s ws hint
  | 2 => checkCutEntry dom_129 roots_129 6 s ws hint
  | 3 => checkCutEntry dom_133 roots_133 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_138 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_129 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_133 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_138 goalM u ys) : RunD dom_138 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_138 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 52 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 52 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 40 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 40 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_138.map (· &&& dom_138)).sublists.all
  (rootCheck dom_138 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_138 roots_138 goal_138 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_138

theorem low_138 : Lower dom_138 roots_138 goal_138 7 := S_138.noCircuit

def dom_152 : Nat := 0x5555000055550000
def goal_152 : Nat := 0x4545000055500000
def roots_152 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_152 : Lower dom_152 roots_152 goal_152 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000, 52, 54)] (by decide +kernel) (by decide +kernel) low_52

def dom_159 : Nat := 0x55555555
def goal_159 : Nat := 0x55500050
def roots_159 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_159
def pairsG : List (Nat × Nat) := [(14, 30), (12, 28), (2, 6), (16, 20), (8, 24), (16, 24), (18, 22), (0, 4), (18, 26), (10, 26), (12, 4), (14, 6), (16, 22), (8, 26), (16, 26), (0, 6), (0, 24), (0, 20), (18, 30), (10, 30), (8, 28), (16, 28), (2, 22), (12, 30), (2, 26), (12, 20), (16, 4), (8, 4), (12, 6), (12, 24), (14, 22), (18, 20), (10, 6), (10, 24), (18, 24), (14, 26), (18, 6), (14, 28), (2, 4), (14, 4), (0, 28), (8, 30), (16, 30), (2, 30), (0, 26), (0, 22), (10, 28), (18, 28), (2, 20), (2, 24), (8, 20), (12, 22), (16, 6), (8, 6), (12, 26), (10, 22), (14, 20), (18, 4), (10, 4), (14, 24), (0, 30), (2, 28), (8, 22), (10, 20)]
def r1sG : List Nat := [0xe, 0xc, 0x2, 0x10, 0x8, 0x10, 0x12, 0x0, 0x12, 0xa, 0xc, 0xe, 0x10, 0x8, 0x10, 0x0, 0x0, 0x0, 0x12, 0xa, 0x8, 0x10, 0x2, 0xc, 0x2, 0xc, 0x10, 0x8, 0xc, 0xc, 0xe, 0x12, 0xa, 0xa, 0x12, 0xe, 0x12, 0xe, 0x2, 0xe, 0x0, 0x8, 0x10, 0x2, 0x0, 0x0, 0xa, 0x12, 0x2, 0x2, 0x8, 0xc, 0x10, 0x8, 0xc, 0xa, 0xe, 0x12, 0xa, 0xe, 0x0, 0x2, 0x8, 0xa]
def r2sG : List Nat := [0x1e, 0x1c, 0x6, 0x14, 0x18, 0x18, 0x16, 0x4, 0x1a, 0x1a, 0x4, 0x6, 0x16, 0x1a, 0x1a, 0x6, 0x18, 0x14, 0x1e, 0x1e, 0x1c, 0x1c, 0x16, 0x1e, 0x1a, 0x14, 0x4, 0x4, 0x6, 0x18, 0x16, 0x14, 0x6, 0x18, 0x18, 0x1a, 0x6, 0x1c, 0x4, 0x4, 0x1c, 0x1e, 0x1e, 0x1e, 0x1a, 0x16, 0x1c, 0x1c, 0x14, 0x18, 0x14, 0x16, 0x6, 0x6, 0x1a, 0x16, 0x14, 0x4, 0x4, 0x18, 0x1e, 0x1c, 0x16, 0x14]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0xe0e0e040404, 0xe0e0e060606]
def goalM : Nat := goal_159 &&& dom_159
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8e368af3
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x155540002a802a8005050505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x210841484245168cdec42ab7a982e13f6b7ff578d7ff3fc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf9cfff2ee3ff737b3842df2e21bd63330842100e21016330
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
  | 3, 0 => 0xc246e00b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_159 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_159 goalM u ys) : RunD dom_159 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_159 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_159.map (· &&& dom_159)).sublists.all
  (rootCheck dom_159 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_159 roots_159 goal_159 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_159

theorem low_159 : Lower dom_159 roots_159 goal_159 4 := S_159.noCircuit

def dom_162 : Nat := 0xffffffffffffffff
def goal_162 : Nat := 0xcdcd8888fff0aaf0
def roots_162 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_162 : Lower dom_162 roots_162 goal_162 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_62

def dom_229 : Nat := 0xa0a00000a0a
def goal_229 : Nat := 0x80800000a00
def roots_229 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_229
def pairsG : List (Nat × Nat) := [(1, 9), (3, 11), (33, 35), (41, 43), (3, 35), (41, 9), (1, 11), (33, 43), (3, 43), (1, 35), (41, 35), (3, 9), (41, 11), (33, 9), (1, 43), (33, 11)]
def r1sG : List Nat := [0x1, 0x3, 0x21, 0x29, 0x3, 0x29, 0x1, 0x21, 0x3, 0x1, 0x29, 0x3, 0x29, 0x21, 0x1, 0x21]
def r2sG : List Nat := [0x9, 0xb, 0x23, 0x2b, 0x23, 0x9, 0xb, 0x2b, 0x2b, 0x23, 0x23, 0x9, 0xb, 0x9, 0x2b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x292929090909]
def goalM : Nat := goal_229 &&& dom_229
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc7707a8746f86fb7
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000000a0000000a008080000080820200000202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb4ac14280912f6ed
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x479cf9ebd7de2821
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_229 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_229 goalM u ys) : RunD dom_229 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_229 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_229.map (· &&& dom_229)).sublists.all
  (rootCheck dom_229 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_229 roots_229 goal_229 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_229

theorem low_229 : Lower dom_229 roots_229 goal_229 4 := S_229.noCircuit

def dom_257 : Nat := 0xaa000000aa
def goal_257 : Nat := 0x88000000a0
def roots_257 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_257
def pairsG : List (Nat × Nat) := [(1, 5), (33, 35), (3, 35), (3, 7), (37, 39), (37, 5), (33, 39), (1, 7), (1, 35), (3, 39), (3, 5), (37, 35), (33, 5), (37, 7), (1, 39), (33, 7)]
def r1sG : List Nat := [0x1, 0x21, 0x3, 0x3, 0x25, 0x25, 0x21, 0x1, 0x1, 0x3, 0x3, 0x25, 0x21, 0x25, 0x1, 0x21]
def r2sG : List Nat := [0x5, 0x23, 0x23, 0x7, 0x27, 0x5, 0x27, 0x7, 0x23, 0x27, 0x5, 0x23, 0x5, 0x7, 0x27, 0x7]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x252525050505]
def goalM : Nat := goal_257 &&& dom_257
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
  | 0 => 0xb8722830060cf9f3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4b56f6f9ebde1421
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_257 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_257 goalM u ys) : RunD dom_257 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_257 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_257.map (· &&& dom_257)).sublists.all
  (rootCheck dom_257 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_257 roots_257 goal_257 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_257

theorem low_257 : Lower dom_257 roots_257 goal_257 4 := S_257.noCircuit

def dom_261 : Nat := 0xaa00aa00aa00aa
def goal_261 : Nat := 0x88008800a000a0
def roots_261 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_261
def pairsG : List (Nat × Nat) := [(1, 5), (19, 51), (33, 35), (19, 23), (53, 55), (3, 35), (17, 21), (49, 51), (3, 7), (37, 39), (37, 5), (53, 21), (3, 51), (17, 23), (3, 23), (37, 55), (33, 39), (17, 51), (19, 55), (1, 7), (33, 51), (1, 21), (49, 55), (1, 35), (3, 39), (17, 5), (49, 35), (53, 51), (3, 5), (49, 21), (53, 23), (19, 35), (37, 35), (19, 7), (53, 39), (37, 21), (19, 21), (33, 5), (37, 7), (53, 5), (1, 23), (17, 55), (1, 51), (3, 55), (1, 39), (33, 55), (37, 51), (49, 39), (33, 21), (37, 23), (33, 7), (17, 7), (17, 35), (19, 39), (3, 21), (49, 23), (19, 5), (53, 35), (53, 7), (49, 5), (1, 55), (17, 39), (33, 23), (49, 7)]
def r1sG : List Nat := [0x1, 0x13, 0x21, 0x13, 0x35, 0x3, 0x11, 0x31, 0x3, 0x25, 0x25, 0x35, 0x3, 0x11, 0x3, 0x25, 0x21, 0x11, 0x13, 0x1, 0x21, 0x1, 0x31, 0x1, 0x3, 0x11, 0x31, 0x35, 0x3, 0x31, 0x35, 0x13, 0x25, 0x13, 0x35, 0x25, 0x13, 0x21, 0x25, 0x35, 0x1, 0x11, 0x1, 0x3, 0x1, 0x21, 0x25, 0x31, 0x21, 0x25, 0x21, 0x11, 0x11, 0x13, 0x3, 0x31, 0x13, 0x35, 0x35, 0x31, 0x1, 0x11, 0x21, 0x31]
def r2sG : List Nat := [0x5, 0x33, 0x23, 0x17, 0x37, 0x23, 0x15, 0x33, 0x7, 0x27, 0x5, 0x15, 0x33, 0x17, 0x17, 0x37, 0x27, 0x33, 0x37, 0x7, 0x33, 0x15, 0x37, 0x23, 0x27, 0x5, 0x23, 0x33, 0x5, 0x15, 0x17, 0x23, 0x23, 0x7, 0x27, 0x15, 0x15, 0x5, 0x7, 0x5, 0x17, 0x37, 0x33, 0x37, 0x27, 0x37, 0x33, 0x27, 0x15, 0x17, 0x7, 0x7, 0x23, 0x27, 0x15, 0x17, 0x5, 0x23, 0x7, 0x5, 0x37, 0x27, 0x17, 0x7]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x252525050505, 0x353535050505, 0x353535151515]
def goalM : Nat := goal_261 &&& dom_261
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x24808d75
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa00000000a000a000a000a022002200220022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xce87e0ed6c518e94060240cd48008e10fe9ff7ed6efbaed5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3230fe058dd792b6fdefbbfe736def59094100b832200c41
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
  | 3, 0 => 0xa9348a69
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_257 roots_257 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_261 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_257 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_261 goalM u ys) : RunD dom_261 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_261 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_261.map (· &&& dom_261)).sublists.all
  (rootCheck dom_261 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_261 roots_261 goal_261 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_261

theorem low_261 : Lower dom_261 roots_261 goal_261 4 := S_261.noCircuit

def dom_270 : Nat := 0xaaaa0000aaaa
def goal_270 : Nat := 0x88880000aaa0
def roots_270 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_270 : Lower dom_270 roots_270 goal_270 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0, 1, 5)] (by decide +kernel) (by decide +kernel) low_229

def dom_278 : Nat := 0x3333333333333333
def goal_278 : Nat := 0x101000033302230
def roots_278 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_278 : Lower dom_278 roots_278 goal_278 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 8, 9)] (by decide +kernel) (by decide +kernel) low_61

def dom_301 : Nat := 0x300030003000300
def goal_301 : Nat := 0x100000003000200
def roots_301 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_301
def pairsG : List (Nat × Nat) := [(8, 24), (40, 56), (8, 9), (57, 25), (57, 56), (41, 9), (8, 25), (8, 56), (41, 25), (40, 24), (41, 56), (40, 9), (57, 24), (57, 9), (40, 25), (41, 24)]
def r1sG : List Nat := [0x8, 0x28, 0x8, 0x39, 0x39, 0x29, 0x8, 0x8, 0x29, 0x28, 0x29, 0x28, 0x39, 0x39, 0x28, 0x29]
def r2sG : List Nat := [0x18, 0x38, 0x9, 0x19, 0x38, 0x9, 0x19, 0x38, 0x19, 0x18, 0x38, 0x9, 0x18, 0x9, 0x19, 0x18]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x292929090909, 0x393939090909, 0x393939181818]
def goalM : Nat := goal_301 &&& dom_301
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5b36814050f67b36
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c00000000030000000300000080008000800080100010001000100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3a3018b5384ac7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x492d7db696c9693
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_301 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_301 goalM u ys) : RunD dom_301 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_301 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_301.map (· &&& dom_301)).sublists.all
  (rootCheck dom_301 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_301 roots_301 goal_301 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_301

theorem low_301 : Lower dom_301 roots_301 goal_301 4 := S_301.noCircuit

def dom_302 : Nat := 0x303030303030303
def goal_302 : Nat := 0x101000003000200
def roots_302 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_302 : Lower dom_302 roots_302 goal_302 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300, 1, 9)] (by decide +kernel) (by decide +kernel) low_301

def dom_310 : Nat := 0x303000003030000
def goal_310 : Nat := 0x101000003000000
def roots_310 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_310
def pairsG : List (Nat × Nat) := [(16, 48), (17, 25), (16, 24), (49, 48), (57, 25), (57, 56), (16, 25), (16, 56), (17, 24), (49, 25), (49, 56), (17, 48), (57, 48), (57, 24), (17, 56), (49, 24)]
def r1sG : List Nat := [0x10, 0x11, 0x10, 0x31, 0x39, 0x39, 0x10, 0x10, 0x11, 0x31, 0x31, 0x11, 0x39, 0x39, 0x11, 0x31]
def r2sG : List Nat := [0x30, 0x19, 0x18, 0x30, 0x19, 0x38, 0x19, 0x38, 0x18, 0x19, 0x38, 0x30, 0x30, 0x18, 0x38, 0x18]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x393939181818, 0x393939191919, 0x313131303030]
def goalM : Nat := goal_310 &&& dom_310
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6327208010f18c3
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000000030000000300000080800000808000101000001010000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb6383030ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5ca9e7f60252fdad
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_310 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_310 goalM u ys) : RunD dom_310 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_310 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_310.map (· &&& dom_310)).sublists.all
  (rootCheck dom_310 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_310 roots_310 goal_310 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_310

theorem low_310 : Lower dom_310 roots_310 goal_310 4 := S_310.noCircuit

def dom_315 : Nat := 0x303030303030303
def goal_315 : Nat := 0x101000003000200
def roots_315 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_315
def pairsG : List (Nat × Nat) := [(1, 9), (16, 48), (32, 48), (17, 25), (8, 24), (40, 56), (16, 24), (8, 9), (49, 48), (57, 25), (57, 56), (41, 9), (0, 9), (0, 24), (16, 25), (8, 25), (8, 56), (16, 56), (1, 25), (32, 56), (0, 48), (17, 9), (33, 48), (17, 24), (41, 25), (40, 48), (49, 25), (40, 24), (41, 56), (49, 56), (17, 48), (40, 9), (33, 9), (57, 48), (57, 24), (57, 9), (0, 56), (0, 25), (1, 24), (8, 48), (40, 25), (33, 25), (17, 56), (33, 56), (1, 48), (32, 24), (32, 9), (16, 9), (41, 48), (41, 24), (49, 24), (49, 9), (1, 56), (32, 25), (33, 24)]
def r1sG : List Nat := [0x1, 0x10, 0x20, 0x11, 0x8, 0x28, 0x10, 0x8, 0x31, 0x39, 0x39, 0x29, 0x0, 0x0, 0x10, 0x8, 0x8, 0x10, 0x1, 0x20, 0x0, 0x11, 0x21, 0x11, 0x29, 0x28, 0x31, 0x28, 0x29, 0x31, 0x11, 0x28, 0x21, 0x39, 0x39, 0x39, 0x0, 0x0, 0x1, 0x8, 0x28, 0x21, 0x11, 0x21, 0x1, 0x20, 0x20, 0x10, 0x29, 0x29, 0x31, 0x31, 0x1, 0x20, 0x21]
def r2sG : List Nat := [0x9, 0x30, 0x30, 0x19, 0x18, 0x38, 0x18, 0x9, 0x30, 0x19, 0x38, 0x9, 0x9, 0x18, 0x19, 0x19, 0x38, 0x38, 0x19, 0x38, 0x30, 0x9, 0x30, 0x18, 0x19, 0x30, 0x19, 0x18, 0x38, 0x38, 0x30, 0x9, 0x9, 0x30, 0x18, 0x9, 0x38, 0x19, 0x18, 0x30, 0x19, 0x19, 0x38, 0x38, 0x30, 0x18, 0x9, 0x9, 0x30, 0x18, 0x18, 0x9, 0x38, 0x19, 0x18]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x292929090909, 0x393939090909, 0x393939181818]
def goalM : Nat := goal_315 &&& dom_315
def NN : Nat → Nat
  | 4 => 9
  | 5 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfda35008f64b704fbc812eccad6b859cabf3c2966ee98a776791aabe51ef252d442b1806
  | 5, 0 => 0xe2441e89bc812ecc5fbb00714b3af45d
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x87604a7634a8744ba844a741487404a7434a8424a9744
  | 5, 0 => 0xa876450a8744a876550a8764
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0c0c000c0303030300000000c0c08080c0c080b03000003030000c000c000c000c020202020202020280008000800080101010101010101404000004040000030003000300030000c0c00000c0c00000003030303
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xded71f7e931f69bdac3efd203c92fcf27baf327a58c840e64a2474a06031d36031d617c793dd7903c24180070880070020e1b08a1bf0f601000000048085f3f9c593f9c53f9bdf8cdaedc5a9094f040b7f0db
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffffffffffffe447249c96c149bffffffffffffff73ff67fdfe77efddefb7b5ffdf2a30ca614936a2546194c2926d44d73cd67adb2576ae79acf5b64aec0442090940041846004c0100c40eee36d8da4fad9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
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
def CN : Nat → Nat
  | 4 => 6
  | 5 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe0a8eabed2e4dd97aa4205774b3af45d3c254b2d3aad8827
  | 5, 0 => 0xb8640c6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x292
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_301 roots_301 4 s ws hint
  | 1 => checkCutEntry dom_302 roots_302 5 s ws hint
  | 2 => checkCutEntry dom_310 roots_310 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_315 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_301 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_302 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_310 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_315 goalM u ys) : RunD dom_315 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_315 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
def RootG (s : Nat) := ((roots_315.map (· &&& dom_315)).sublists.all
  (rootCheck dom_315 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_315 roots_315 goal_315 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_315

theorem low_315 : Lower dom_315 roots_315 goal_315 6 := S_315.noCircuit

def dom_331 : Nat := 0x303000003030
def goal_331 : Nat := 0x2030
def roots_331 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_331
def pairsG : List (Nat × Nat) := [(12, 13), (37, 5), (12, 4), (45, 13), (36, 4), (36, 5), (12, 5), (37, 13), (44, 13), (45, 5), (37, 4), (44, 4), (36, 13), (44, 5), (45, 4)]
def r1sG : List Nat := [0xc, 0x25, 0xc, 0x2d, 0x24, 0x24, 0xc, 0x25, 0x2c, 0x2d, 0x25, 0x2c, 0x24, 0x2c, 0x2d]
def r2sG : List Nat := [0xd, 0x5, 0x4, 0xd, 0x4, 0x5, 0x5, 0xd, 0xd, 0x5, 0x4, 0x4, 0xd, 0x5, 0x4]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xc0c0c040404, 0x242424040404, 0x252525040404]
def goalM : Nat := goal_331 &&& dom_331
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x538cee82
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x303000000000c0000000c00202000002020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1feeb5a6c68a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8c4b3eb
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_331 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_331 goalM u ys) : RunD dom_331 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_331 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_331.map (· &&& dom_331)).sublists.all
  (rootCheck dom_331 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_331 roots_331 goal_331 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_331

theorem low_331 : Lower dom_331 roots_331 goal_331 4 := S_331.noCircuit

def dom_336 : Nat := 0x33003300330033
def goal_336 : Nat := 0x1000000300030
def roots_336 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_336 : Lower dom_336 roots_336 goal_336 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200220022, 48, 49)] (by decide +kernel) (by decide +kernel) low_35

def dom_347 : Nat := 0x3300330033003300
def goal_347 : Nat := 0x100000033002200
def roots_347 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_347 : Lower dom_347 roots_347 goal_347 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000, 56, 60)] (by decide +kernel) (by decide +kernel) low_301

def dom_359 : Nat := 0x333300003333
def goal_359 : Nat := 0x2230
def roots_359 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_359 : Lower dom_359 roots_359 goal_359 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030, 0, 4)] (by decide +kernel) (by decide +kernel) low_331

def dom_362 : Nat := 0x3333
def goal_362 : Nat := 0x2230
def roots_362 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_362
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (12, 13), (0, 4), (8, 9), (12, 4), (0, 9), (0, 5), (8, 13), (1, 13), (8, 4), (12, 5), (12, 9), (1, 4), (0, 13), (8, 5)]
def r1sG : List Nat := [0x1, 0x1, 0xc, 0x0, 0x8, 0xc, 0x0, 0x0, 0x8, 0x1, 0x8, 0xc, 0xc, 0x1, 0x0, 0x8]
def r2sG : List Nat := [0x5, 0x9, 0xd, 0x4, 0x9, 0x4, 0x9, 0x5, 0xd, 0xd, 0x4, 0x5, 0x9, 0x4, 0xd, 0x5]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c040404]
def goalM : Nat := goal_362 &&& dom_362
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f69373d64
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc030308889111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9d3418242203ddfc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5356efaddbd72428
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 14 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_362 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_362 goalM u ys) : RunD dom_362 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_362 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_362.map (· &&& dom_362)).sublists.all
  (rootCheck dom_362 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_362 roots_362 goal_362 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_362

theorem low_362 : Lower dom_362 roots_362 goal_362 4 := S_362.noCircuit

def dom_363 : Nat := 0x333300003333
def goal_363 : Nat := 0x2230
def roots_363 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_363
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (12, 13), (0, 4), (8, 9), (37, 5), (12, 4), (45, 13), (36, 4), (41, 9), (0, 9), (0, 5), (8, 13), (1, 13), (32, 4), (41, 13), (8, 4), (36, 5), (12, 5), (12, 9), (37, 13), (44, 13), (40, 9), (33, 5), (1, 4), (33, 9), (45, 5), (45, 9), (37, 4), (44, 4), (0, 13), (33, 13), (40, 13), (36, 13), (32, 9), (8, 5), (32, 5), (33, 4), (40, 4), (44, 5), (44, 9), (37, 9), (41, 5), (45, 4), (32, 13), (36, 9), (40, 5), (41, 4)]
def r1sG : List Nat := [0x1, 0x1, 0xc, 0x0, 0x8, 0x25, 0xc, 0x2d, 0x24, 0x29, 0x0, 0x0, 0x8, 0x1, 0x20, 0x29, 0x8, 0x24, 0xc, 0xc, 0x25, 0x2c, 0x28, 0x21, 0x1, 0x21, 0x2d, 0x2d, 0x25, 0x2c, 0x0, 0x21, 0x28, 0x24, 0x20, 0x8, 0x20, 0x21, 0x28, 0x2c, 0x2c, 0x25, 0x29, 0x2d, 0x20, 0x24, 0x28, 0x29]
def r2sG : List Nat := [0x5, 0x9, 0xd, 0x4, 0x9, 0x5, 0x4, 0xd, 0x4, 0x9, 0x9, 0x5, 0xd, 0xd, 0x4, 0xd, 0x4, 0x5, 0x5, 0x9, 0xd, 0xd, 0x9, 0x5, 0x4, 0x9, 0x5, 0x9, 0x4, 0x4, 0xd, 0xd, 0xd, 0xd, 0x9, 0x5, 0x5, 0x4, 0x4, 0x5, 0x9, 0x9, 0x5, 0x4, 0xd, 0x9, 0x5, 0x4]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0x242424040404, 0x252525040404]
def goalM : Nat := goal_363 &&& dom_363
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb012f50ba69388dd80b37b3d
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xd624d614d184
  | 5, 0 => 0xd634
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x333300000000cc000000cc030300000303088880000888a2000000220044440000444403300000033
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfff7bef2c3a0cdc92c6d92d42b823c3e01e48e209f90a2a38c000c00828071df606f5d5c3236d3926d2b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3307ca78b696dcfbf5b7f9ed779fcefebeb73307ca78b696886031014148ccf835874969
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 7 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 0 = true)
def wireS (i : Nat) := if i < 7 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 7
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
  | 4 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb04a81399660f0cb90d2d7508ccd95957fefc1c26d6501a21780e5a3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x9a0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_331 roots_331 4 s ws hint
  | 1 => checkCutEntry dom_359 roots_359 5 s ws hint
  | 2 => checkCutEntry dom_362 roots_362 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_363 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_331 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_359 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_362 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_363 goalM u ys) : RunD dom_363 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_363 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
def RootG (s : Nat) := ((roots_363.map (· &&& dom_363)).sublists.all
  (rootCheck dom_363 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_363 roots_363 goal_363 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_363

theorem low_363 : Lower dom_363 roots_363 goal_363 6 := S_363.noCircuit

def dom_374 : Nat := 0xcccccccccccccccc
def goal_374 : Nat := 0xcccc8888ccc088c0
def roots_374 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_374 : Lower dom_374 roots_374 goal_374 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 10, 11)] (by decide +kernel) (by decide +kernel) low_88

def dom_409 : Nat := 0xcc00cc00cc00cc
def goal_409 : Nat := 0xcc008800c000c0
def roots_409 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_409 : Lower dom_409 roots_409 goal_409 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 34, 35)] (by decide +kernel) (by decide +kernel) low_87

def dom_412 : Nat := 0xcc000000cc
def goal_412 : Nat := 0x88000000c0
def roots_412 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_412
def pairsG : List (Nat × Nat) := [(38, 39), (2, 6), (3, 35), (3, 7), (34, 35), (38, 6), (2, 7), (34, 39), (3, 39), (2, 35), (3, 6), (38, 7), (34, 6), (38, 35), (2, 39), (34, 7)]
def r1sG : List Nat := [0x26, 0x2, 0x3, 0x3, 0x22, 0x26, 0x2, 0x22, 0x3, 0x2, 0x3, 0x26, 0x22, 0x26, 0x2, 0x22]
def r2sG : List Nat := [0x27, 0x6, 0x23, 0x7, 0x23, 0x6, 0x7, 0x27, 0x27, 0x23, 0x6, 0x7, 0x6, 0x23, 0x27, 0x7]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x262626060606]
def goalM : Nat := goal_412 &&& dom_412
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb27a08dcb1abef80
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00000000c0000000c088000000884400000044
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb8b12821050cfaf3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6395ddebebdd1422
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_412 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_412 goalM u ys) : RunD dom_412 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_412 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_412.map (· &&& dom_412)).sublists.all
  (rootCheck dom_412 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_412 roots_412 goal_412 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_412

theorem low_412 : Lower dom_412 roots_412 goal_412 4 := S_412.noCircuit

def dom_420 : Nat := 0xcccc0000cccc
def goal_420 : Nat := 0x8888000088c0
def roots_420 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_420 : Lower dom_420 roots_420 goal_420 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc00, 3, 11)] (by decide +kernel) (by decide +kernel) low_412

def dom_433 : Nat := 0xf0f0f0f0f0f0f0f
def goal_433 : Nat := 0xd0d08080f000a00
def roots_433 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_433 : Lower dom_433 roots_433 goal_433 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 33, 35)] (by decide +kernel) (by decide +kernel) low_315

def dom_447 : Nat := 0xf000f00000000
def goal_447 : Nat := 0xd000800000000
def roots_447 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_447
def pairsG : List (Nat × Nat) := [(33, 35), (34, 50), (32, 48), (49, 51), (34, 35), (49, 48), (32, 35), (34, 51), (33, 51), (32, 50), (49, 35), (33, 48), (34, 48), (49, 50), (32, 51), (33, 50)]
def r1sG : List Nat := [0x21, 0x22, 0x20, 0x31, 0x22, 0x31, 0x20, 0x22, 0x21, 0x20, 0x31, 0x21, 0x22, 0x31, 0x20, 0x21]
def r2sG : List Nat := [0x23, 0x32, 0x30, 0x33, 0x23, 0x30, 0x23, 0x33, 0x33, 0x32, 0x23, 0x30, 0x30, 0x32, 0x33, 0x32]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x313131303030]
def goalM : Nat := goal_447 &&& dom_447
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd89e6c11b1d06f24
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000000000c000c00000000a000a000000005000500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x24281092ad2952d6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfbaee7db45d9ba26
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_447 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_447 goalM u ys) : RunD dom_447 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_447 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_447.map (· &&& dom_447)).sublists.all
  (rootCheck dom_447 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_447 roots_447 goal_447 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_447

theorem low_447 : Lower dom_447 roots_447 goal_447 4 := S_447.noCircuit

def dom_448 : Nat := 0xf000f000f000f
def goal_448 : Nat := 0xd000800000000
def roots_448 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_448 : Lower dom_448 roots_448 goal_448 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_447

def dom_464 : Nat := 0xf0f00000f0f
def goal_464 : Nat := 0x80800000a00
def roots_464 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_464 : Lower dom_464 roots_464 goal_464 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 8, 9)] (by decide +kernel) (by decide +kernel) low_229

def dom_476 : Nat := 0xf0f0f0f00000000
def goal_476 : Nat := 0xd0d080800000000
def roots_476 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_476
def pairsG : List (Nat × Nat) := [(33, 35), (34, 50), (32, 48), (41, 43), (42, 43), (40, 56), (49, 51), (57, 59), (34, 35), (42, 58), (49, 48), (57, 56), (32, 35), (40, 58), (42, 59), (34, 51), (40, 43), (33, 43), (34, 43), (32, 56), (33, 51), (32, 50), (49, 59), (41, 59), (34, 58), (57, 58), (49, 35), (42, 50), (41, 35), (33, 48), (40, 48), (42, 56), (57, 43), (41, 56), (49, 56), (34, 48), (57, 51), (49, 50), (42, 35), (57, 48), (32, 58), (34, 59), (32, 43), (32, 51), (33, 59), (40, 59), (49, 58), (40, 35), (41, 58), (42, 51), (34, 56), (49, 43), (33, 56), (41, 51), (33, 50), (40, 50), (57, 35), (41, 48), (42, 48), (57, 50), (32, 59), (33, 58), (40, 51), (41, 50)]
def r1sG : List Nat := [0x21, 0x22, 0x20, 0x29, 0x2a, 0x28, 0x31, 0x39, 0x22, 0x2a, 0x31, 0x39, 0x20, 0x28, 0x2a, 0x22, 0x28, 0x21, 0x22, 0x20, 0x21, 0x20, 0x31, 0x29, 0x22, 0x39, 0x31, 0x2a, 0x29, 0x21, 0x28, 0x2a, 0x39, 0x29, 0x31, 0x22, 0x39, 0x31, 0x2a, 0x39, 0x20, 0x22, 0x20, 0x20, 0x21, 0x28, 0x31, 0x28, 0x29, 0x2a, 0x22, 0x31, 0x21, 0x29, 0x21, 0x28, 0x39, 0x29, 0x2a, 0x39, 0x20, 0x21, 0x28, 0x29]
def r2sG : List Nat := [0x23, 0x32, 0x30, 0x2b, 0x2b, 0x38, 0x33, 0x3b, 0x23, 0x3a, 0x30, 0x38, 0x23, 0x3a, 0x3b, 0x33, 0x2b, 0x2b, 0x2b, 0x38, 0x33, 0x32, 0x3b, 0x3b, 0x3a, 0x3a, 0x23, 0x32, 0x23, 0x30, 0x30, 0x38, 0x2b, 0x38, 0x38, 0x30, 0x33, 0x32, 0x23, 0x30, 0x3a, 0x3b, 0x2b, 0x33, 0x3b, 0x3b, 0x3a, 0x23, 0x3a, 0x33, 0x38, 0x2b, 0x38, 0x33, 0x32, 0x32, 0x23, 0x30, 0x30, 0x32, 0x3b, 0x3a, 0x33, 0x32]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x313131303030, 0x393939303030, 0x393939383838]
def goalM : Nat := goal_476 &&& dom_476
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x42d7a807
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f000000000000c0c0c0c00000000505050500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x90840b506400cc0040602488904c3125486af48c92df336
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfef77bbeebf8eee6f9ebff711ff7f3dbaed541aeeb282e26
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
  | 3, 0 => 0x391f658a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_447 roots_447 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_476 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_447 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_476 goalM u ys) : RunD dom_476 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_476 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_476.map (· &&& dom_476)).sublists.all
  (rootCheck dom_476 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_476 roots_476 goal_476 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_476

theorem low_476 : Lower dom_476 roots_476 goal_476 4 := S_476.noCircuit

def dom_478 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_478 : Nat := 0xc0c08080f0f0a0f0
def roots_478 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_478 : Lower dom_478 roots_478 goal_478 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 12, 13)] (by decide +kernel) (by decide +kernel) low_127

def dom_501 : Nat := 0xf0f00000f0f0
def goal_501 : Nat := 0x80800000a0f0
def roots_501 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_501 : Lower dom_501 roots_501 goal_501 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c0, 37, 39)] (by decide +kernel) (by decide +kernel) low_331

def dom_505 : Nat := 0xf0f00000f0f0
def goal_505 : Nat := 0x80800000a0f0
def roots_505 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_505
def pairsG : List (Nat × Nat) := [(45, 47), (38, 39), (12, 13), (37, 39), (14, 15), (46, 47), (37, 5), (12, 4), (45, 13), (36, 4), (38, 6), (14, 6), (37, 47), (12, 15), (44, 47), (14, 47), (38, 47), (36, 39), (36, 6), (38, 7), (12, 6), (45, 15), (14, 7), (46, 39), (36, 5), (14, 13), (12, 5), (37, 13), (44, 13), (46, 15), (45, 39), (37, 7), (14, 4), (45, 5), (38, 4), (37, 4), (44, 4), (46, 6), (12, 47), (36, 47), (44, 15), (14, 39), (37, 15), (36, 13), (38, 15), (36, 7), (12, 7), (44, 39), (44, 6), (46, 7), (37, 6), (44, 5), (46, 13), (38, 5), (14, 5), (45, 7), (46, 4), (45, 4), (36, 15), (12, 39), (38, 13), (44, 7), (45, 6), (46, 5)]
def r1sG : List Nat := [0x2d, 0x26, 0xc, 0x25, 0xe, 0x2e, 0x25, 0xc, 0x2d, 0x24, 0x26, 0xe, 0x25, 0xc, 0x2c, 0xe, 0x26, 0x24, 0x24, 0x26, 0xc, 0x2d, 0xe, 0x2e, 0x24, 0xe, 0xc, 0x25, 0x2c, 0x2e, 0x2d, 0x25, 0xe, 0x2d, 0x26, 0x25, 0x2c, 0x2e, 0xc, 0x24, 0x2c, 0xe, 0x25, 0x24, 0x26, 0x24, 0xc, 0x2c, 0x2c, 0x2e, 0x25, 0x2c, 0x2e, 0x26, 0xe, 0x2d, 0x2e, 0x2d, 0x24, 0xc, 0x26, 0x2c, 0x2d, 0x2e]
def r2sG : List Nat := [0x2f, 0x27, 0xd, 0x27, 0xf, 0x2f, 0x5, 0x4, 0xd, 0x4, 0x6, 0x6, 0x2f, 0xf, 0x2f, 0x2f, 0x2f, 0x27, 0x6, 0x7, 0x6, 0xf, 0x7, 0x27, 0x5, 0xd, 0x5, 0xd, 0xd, 0xf, 0x27, 0x7, 0x4, 0x5, 0x4, 0x4, 0x4, 0x6, 0x2f, 0x2f, 0xf, 0x27, 0xf, 0xd, 0xf, 0x7, 0x7, 0x27, 0x6, 0x7, 0x6, 0x5, 0xd, 0x5, 0x5, 0x7, 0x4, 0x4, 0xf, 0x27, 0xd, 0x7, 0x6, 0x5]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0xe0e0e040404, 0x242424040404]
def goalM : Nat := goal_505 &&& dom_505
def NN : Nat → Nat
  | 3 => 3
  | 4 => 13
  | 5 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xebb49be7ad01f80f2f2a352c
  | 4, 0 => 0xfd5946c3e9996266da1c11f4cef598c1c8b61d0bb3b572eea578e83c90783e1f8f53febf40b114262f188a331e5032141d73df57
  | 5, 0 => 0x2f188a330bdb5564
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x861040d8530c843
  | 4, 0 => 0xa8504cb864a8604ca754ca954ec854ca964ec864c8534c8514ca854ca524c8614
  | 5, 0 => 0xca854ca864
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f00000f000f0f000005000f0f000000000f0a00000f0a0f0000000f000d0d00000d0d0c0c00000c0c0c0c000000000a0a00000a0a050500000505050500000500050000000500030300000303000f0000000f000000000f0f0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffffffffffffffffffffffffffffff7bfbdbef9af576bebdfc77bfef0f9fdebdbc37376f0e9b5bd7bfbf537dfeeb69172122522c98c3291321024208904224284040ac8201149bd7bfbf537dfeeb6bd7bfbf537dfeeb6a95bc37136d0e8b46e8deddadd3673cd14243c8c890f164a084042410650a894
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1c109fc07aa3f13f080082c04083d02b080082c04083d02bbcfaffc2ffebf17f14101dc03a21f1356f87f7fde0fffebb6c87f7e0e0fffc3b080082c04083d02bbcfaffc2ffebf17f4305003d00140e80000000000000000000000000000000009378081f1f0003c4ebefe23fc5de0ecaf7ff7d3fbf7c2fd4
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2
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
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb12fd45abb863f2759b890f0bdb5564
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_331 roots_331 4 s ws hint
  | 1 => checkCutEntry dom_501 roots_501 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_505 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_331 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_501 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_505 goalM u ys) : RunD dom_505 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_505 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
def RootG (s : Nat) := ((roots_505.map (· &&& dom_505)).sublists.all
  (rootCheck dom_505 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_505 roots_505 goal_505 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_505

theorem low_505 : Lower dom_505 roots_505 goal_505 6 := S_505.noCircuit

def dom_513 : Nat := 0xff00ff00ff00ff
def goal_513 : Nat := 0xcd008800f000f0
def roots_513 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_513 : Lower dom_513 roots_513 goal_513 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 34, 35)] (by decide +kernel) (by decide +kernel) low_138

def dom_516 : Nat := 0xff000000ff
def goal_516 : Nat := 0x88000000f0
def roots_516 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_516 : Lower dom_516 roots_516 goal_516 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 34, 35)] (by decide +kernel) (by decide +kernel) low_257

def dom_519 : Nat := 0xff000000ff0000
def goal_519 : Nat := 0xcd000000f00000
def roots_519 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_519 : Lower dom_519 roots_519 goal_519 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa0000, 48, 49)] (by decide +kernel) (by decide +kernel) low_133

def dom_524 : Nat := 0xff00ff00000000
def goal_524 : Nat := 0xcd008800000000
def roots_524 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_524 : Lower dom_524 roots_524 goal_524 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000000000, 48, 52)] (by decide +kernel) (by decide +kernel) low_447

def dom_525 : Nat := 0xff00ff00ff00ff
def goal_525 : Nat := 0xcd008800f000f0
def roots_525 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_525
def pairsG : List (Nat × Nat) := [(1, 5), (18, 50), (19, 51), (33, 35), (38, 39), (34, 50), (16, 48), (52, 54), (32, 48), (19, 23), (53, 55), (2, 6), (16, 20), (3, 35), (38, 54), (17, 21), (49, 51), (18, 22), (3, 7), (37, 39), (34, 35), (0, 4), (52, 20), (49, 48), (37, 5), (36, 4), (53, 21), (38, 6), (52, 48), (3, 51), (17, 23), (16, 22), (34, 54), (2, 50), (0, 5), (18, 54), (32, 35), (18, 23), (3, 23), (37, 55), (34, 51), (33, 39), (17, 51), (0, 6), (36, 54), (16, 21), (19, 55), (52, 55), (0, 20), (18, 51), (1, 7), (33, 51), (38, 55), (0, 48), (2, 7), (34, 39), (1, 21), (32, 50), (49, 55), (16, 50), (1, 35), (2, 22), (3, 39), (36, 39), (2, 35), (32, 4), (36, 6), (3, 6), (17, 5), (16, 4), (38, 7), (49, 35), (36, 20), (53, 51), (3, 5), (36, 5), (49, 21), (34, 6), (33, 48), (38, 35), (18, 20), (53, 54), (52, 50), (19, 50), (53, 23), (18, 6), (17, 20), (38, 22), (19, 35), (18, 48), (52, 22), (19, 22), (34, 48), (37, 35), (38, 50), (17, 48), (19, 7), (53, 39), (49, 50), (37, 21), (2, 4), (19, 21), (52, 21), (33, 5), (36, 48), (37, 7), (1, 4), (53, 20), (53, 5), (38, 4), (37, 4), (52, 4), (53, 48), (1, 23), (18, 55), (2, 23), (34, 55), (0, 50), (17, 55), (2, 54), (1, 51), (32, 39), (3, 55), (36, 55), (2, 51), (0, 7), (2, 39), (16, 51)]
def r1sG : List Nat := [0x1, 0x12, 0x13, 0x21, 0x26, 0x22, 0x10, 0x34, 0x20, 0x13, 0x35, 0x2, 0x10, 0x3, 0x26, 0x11, 0x31, 0x12, 0x3, 0x25, 0x22, 0x0, 0x34, 0x31, 0x25, 0x24, 0x35, 0x26, 0x34, 0x3, 0x11, 0x10, 0x22, 0x2, 0x0, 0x12, 0x20, 0x12, 0x3, 0x25, 0x22, 0x21, 0x11, 0x0, 0x24, 0x10, 0x13, 0x34, 0x0, 0x12, 0x1, 0x21, 0x26, 0x0, 0x2, 0x22, 0x1, 0x20, 0x31, 0x10, 0x1, 0x2, 0x3, 0x24, 0x2, 0x20, 0x24, 0x3, 0x11, 0x10, 0x26, 0x31, 0x24, 0x35, 0x3, 0x24, 0x31, 0x22, 0x21, 0x26, 0x12, 0x35, 0x34, 0x13, 0x35, 0x12, 0x11, 0x26, 0x13, 0x12, 0x34, 0x13, 0x22, 0x25, 0x26, 0x11, 0x13, 0x35, 0x31, 0x25, 0x2, 0x13, 0x34, 0x21, 0x24, 0x25, 0x1, 0x35, 0x35, 0x26, 0x25, 0x34, 0x35, 0x1, 0x12, 0x2, 0x22, 0x0, 0x11, 0x2, 0x1, 0x20, 0x3, 0x24, 0x2, 0x0, 0x2, 0x10]
def r2sG : List Nat := [0x5, 0x32, 0x33, 0x23, 0x27, 0x32, 0x30, 0x36, 0x30, 0x17, 0x37, 0x6, 0x14, 0x23, 0x36, 0x15, 0x33, 0x16, 0x7, 0x27, 0x23, 0x4, 0x14, 0x30, 0x5, 0x4, 0x15, 0x6, 0x30, 0x33, 0x17, 0x16, 0x36, 0x32, 0x5, 0x36, 0x23, 0x17, 0x17, 0x37, 0x33, 0x27, 0x33, 0x6, 0x36, 0x15, 0x37, 0x37, 0x14, 0x33, 0x7, 0x33, 0x37, 0x30, 0x7, 0x27, 0x15, 0x32, 0x37, 0x32, 0x23, 0x16, 0x27, 0x27, 0x23, 0x4, 0x6, 0x6, 0x5, 0x4, 0x7, 0x23, 0x14, 0x33, 0x5, 0x5, 0x15, 0x6, 0x30, 0x23, 0x14, 0x36, 0x32, 0x32, 0x17, 0x6, 0x14, 0x16, 0x23, 0x30, 0x16, 0x16, 0x30, 0x23, 0x32, 0x30, 0x7, 0x27, 0x32, 0x15, 0x4, 0x15, 0x15, 0x5, 0x30, 0x7, 0x4, 0x14, 0x5, 0x4, 0x4, 0x4, 0x30, 0x17, 0x37, 0x17, 0x37, 0x32, 0x37, 0x36, 0x33, 0x27, 0x37, 0x37, 0x33, 0x7, 0x27, 0x33]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x242424040404, 0x252525040404, 0x262626040404]
def goalM : Nat := goal_525 &&& dom_525
def NN : Nat → Nat
  | 3 => 3
  | 4 => 22
  | 5 => 311
  | 6 => 389
  | 7 => 63
  | 8 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe30d259d5188c2d82ca768b3
  | 4, 0 => 0xf71b255dec9cb9c3ca76e1f7b4ebc37db135c27fb0a0ed0aad80e247acfef0d4a4f6659b96a6bbd693e60e968c0565d38afd728d7ffd7bc7701b705066efe2de57bc668d200b70471d61b4531c6d686b09e5e8ba01c668a0
  | 5, 0 => 0x347d699b3386d1493316a87a31c1d25d2f29e0272d1d678d2c1f8af32c05574e2b8298462ad922d62a7631b32a683484293fa67a287b3fbd27ba80db26afbbde261d5e11260cc00f25d0f96424b8109924377d08236a226022ba37ec22b2576921b58f9b21a7926c218622f1212331ce2115349f1feca6951ef62ba61d5cbbf919ba108b1787531716b80ff5164b5efe156f3a1811db54d811bc7f8d117eed55112b189c10f1d9f410d7a64f106710a60fab71d70f84e59b0f4880b40f3a83850c8ccfdc0c12ad160b820adf0aefad120a3fa9d805f2756105378066050676ec04e4af6a04c1153103f4a33302a5fcda017f07c00121a44f00eca9f30036ed34
  | 5, 1 => 0x65c20fa163b80118639dcd736338c049630b6fa65e59cb405d5546bd5d3b13185bbaf2f45b9659b05af45a4e59403a4d5938aad158027a4e5755e8dc574b833d56b58cfe569dd157567b696e56570db355712f37531156ea51bdcdc4516b06d1511f208c510661be502d1ae94e092d784cef835c4c79ad074c74a2434c62dd5f4c40b0e34be244764bc810d14b7a95a349be570549b939bc49896d28492e1614490ae78c48a8bb04488a1cac481806ec47e759ea46b04945439c837741caee5d41a81fd341389090411e5ceb40de7eb93e5e38103d5d49603d5152093d2606133c93a8463c52c2a23a9efbed3a8f2cfa39ca50e537e72b6e37e3a5eb363d55d2
  | 5, 2 => 0x9cd6ae8d9c4be53f9b7eb25d9a549f6998b8994d9893590f98391beb977a65ab951197a793f927a0911d9bb7909d45e28f52d36c8e6245b58de7c8198d4ca9b48d2d24568a0beb308879ee4f85592ad0847b17dd843fdd798330888a829e2abd8283f71880efc0a0805a6e357ee5b2177ecb7e727e3920a57be7972e79dd88a579cf39d679c355007930f733785ce1d3782f1e88779cc0bb77177d5e7657eadc75787e8d750afedd74bbb84572c4b3c1713175f27002d56b6f53e4f06dbc2fd26c05b2476bd97e7f6bb7fef86bb2e14b6b48f78b6ae5b28968e4d5c368caa21e684d39a16802d78b67badbd467a0a82f677079be67564619672d7f5465df4c07
  | 5, 3 => 0xd28541d0d19d70c7d12535d9d078a467cf9ebe47cd4e9e2fcbaf6bc1ca9694d5c9f74628c9a57aa0c8cfeb4bc43c1d06c425823bc236af65bff5d35abf63758dbf4941e8bf1d58c9bee2b1b7bad28256b8bbe3bbb7a33f93b6ee53ceb64a3471b607249cb4710d48b2fc361ab2a816aab25309eeaf7de104ae972c02ad9fed38ad97db13ac4b4cb6aa6e0a29a98ff6b4a95516c5a94d04a0a93ae320a8f7d13ca8c17d8fa87a5ab3a80e8f05a5681fb6a50904e9a487cd42a476a71ca45c7377a38aaa9ea3723141a3381f13a2f84cd1a27b8b23a15d6d55a0cf549ca086dbcfa03cf6cfa02cc3e49fb9b89b9fae3d9b9f275ace9e9f75dc9e3655449d2dae73
  | 5, 4 => 0xffb8ebbfff69df8aff3a2648fe8c5f8cfb7508e4fb6e154cfb53e1a7fa418919f9ae7b1ff8cda64cf6e73d55f680b0d2f66cdf72f563a4acf5497107f3ac4e3df22208fff101b562f0ca4977f0bb84f6ef11f8d9ee76078eee4f39efee3cc1e3ec7f7304eb668d3eeab9f0c6ea9fbd21ea544c11e9936432e9109786e9029a57e89b0f64e583e873e5275327e45db20de188be0ae156a6c1e0c304d9e04757e5e017d921dff9ce9edd6a15bedb802bbadb65f815dabe7d43daa790bad878c641d854765ed7879070d6506c22d5e8473ad53c142fd4ddae7fd288f6cb
  | 6, 0 => 0x2f3cab122f2feb042d45653c2d2b31972ce3c5992c3f0cd82bcad2352bc2c0102af955942a57141b29ff020229c4b64e29aa82a928025d7a28015f4c26f831bc26f07dea26ec628c25dd97ca256e08412552ce7c2490af9522b2b23f219d163e2092b5ff1d3f33481cca5ad91cb44aaf1b87f9fe1b6ab4221adfead419a9975a18fbd2091869743c184f4097183709d617ea053417bf27551464d75313d1ffbe134ed13e12e6967e1296e2941234dcf411a981511093e5500f2d56380bc129eb0b52e2f008e66ee307fbc4b007c3c96307ac7e18052d28530513e62d03de457102f39b3e021182490186b8fb018699b0015b6d8700c90fba00aedc1500a44c5b
  | 6, 1 => 0x5890221357f54b3b56a46c95568436f9566a035456120ec855f7db235527753854cce08a54b421bc54132c3753a251f45371d8475308937c52b83929521479b751a7f7de51935b2f50db4b96502a09b24f9bb6454f577b814f3d47dc4da025124d0c50454cda9b494b2fdd6f4b21e0404a938cd3495d8c2748c179d247706675476c3cb346d709cd4648b660452cb30144375dae4287af7d41d930fd410b48c94057a7ab4024898f3e1054ca3d483dc63c6c10e93c031f573bd9b31c3b6b9f683aff54d83ac4af533ac49657396af5ab37b848e4379323e636fdcfa836e6c8b834fc58b3346e054633e33bf83317b63332798afa31903baf31271b1730e4494a
  | 6, 2 => 0x869592f68619a5b384d010b88466cea583bc8f3b838c9c918362656381d39b2881c6e487811fdb7681117c4180acfaac8092c7077ef5a43d7de3d0bc7d88c4b57d76d1867cb744897cac72297c5c37947951efc977d9601c766993497497c46f744373fa73bdd31273b8aaac72c2b7ec7259347571e7073171d775c471be67f070b27d536ef52e746ed249926eb5a9a06e4780446d2fac366d23634f6bb390b96bae139b6ba5174e6b698c146b453c316afd30fa6aebf4b46a612b666a509f8869428e0567046a8266d58177665eb0ee65abf602638e938160769a715f650ead5ee1ddb35ea031945df5e72a5da6b2e95c0b77255aa7762f5a5ce53b5979957f
  | 6, 3 => 0xa75d78c5a672ce92a6687918a5d61b4ba5bbe7a6a542467ea52812d9a505cd04a4943c8aa41bde6fa3fbde61a398ed3ea38af00fa357d679a33da2d4a2626205a22cc949a1a96c5ca0dd3c669fd277699f9703819f58c82f9f40199c9f3e948a9ef2cc619e1cfa8f9cf495869c4d8c759b2825a997f73cbf97ec6c1497e4f588979214409789e89397456303959c931f9433f36e93fb6a3193a195a1938cea5d9367956492fa8c9092f2ad7392dccc169281bf21917d255f91593117912266769070db0e8f7124f98f1cbef18f028b4c8ec9467b8e91f5a38e36e8ae8e1cb5098d6568828d324eec8d27fdf38d181b478cef5f288a68fb87892a728786dbc49a
  | 6, 4 => 0xd50f6f03d477fa28d3461684d32be2dfd2f56bfcd18ec015cef0eda7ceef6877ce57ffe6cd04f872cce83313cc341275cb1e7674cac213c4ca8dc25cca49a270c9fb2a5fc9a42ffbc94157b6c6c9f784c6123ee7c5fd56d4c5ebb755c5595988c550e95cc53f25e3c5179e92c3ae4c00c3a4deb1c2d2d611c16b656ac0e09c1cc0337e03bfd304d0bf0963b6bc306c4dbc1842cabbb63d2aba2312fbb75a200eb72842dbb6f53a3bb655d6a8b3dc500eb2dd6c68b2c338c3b14dad36af291b30ae954663ada11da5ad953490ad08e919ad02d6c3ace8a31eacaad65eaa7818eaaa4a6ff0aa303c4baa20f1bea8c598eda8931981a85fffeba845cc46a793e4bc
  | 6, 5 => 0xfe8e9126fddc188ffdce210afd3bc33dfd218f98fc534415fbc0e648fba6b2a3faf51d4ffa62bf82fa488bddfa127c2bf8086da2f7ee39fdf75bdc30f7218548f4b734dcf2deec5df2d66409f1b21c06f14a9113f0ed9ce9efa5ab27ee2dba68edb8bde4ed2df496ebd27d1aeb5a9133ea9d81b5ea309744e9e6352ee9d907e1e6e5090fe652ab42e62dbc88e5f86468e5efc4c3e59b5ebbe5812b16e479f0aae3a3bce3e36dfef2e2ec55e1e0e79b51e0b4aa5ae0a23494e07e9a5bdfcb022dde2b20fddde09228dd2f22abdd24897adc9cc4dedc829139dbe219bbdbc358c1db7670e9db4eb082db239fedd9e5d7f1d9c13eadd7bdf843d72b9a76d71166d1
  | 6, 6 => 0xffec8cf6ff8f2db9ff793b59fead95f5fea8c4cb
  | 7, 0 => 0xfffe8025ff3c613efd51f139ece08e9dd8f9f269d887ca38d1cd36f1cb373542c94cc53dc8be71d0c6d401cbbe4f6e8cbd073831ba2e0454b843944fafbb20acadd0b0a7ac3a71be9adf2fac9661eed394777ece833ecb2a82092a6e811e803b801eba697fb17ead7e36a1b87cd87af27a7e291279ebcb4579d197a068c866b268111a2b65e65ebd5f12804e59a155e655bbd1f453d161ef47cf14f8355327d82f7892332cc02b602ad5bb5b284bd6bb27b801ee25cd91e9236d2b7b2352f7d621ce839f21b5d50c2182bb76216887d1161751111570480011927a611107b11310aca41e105f56e30fa80a5c0893e08406a9707f0322b61c01384617
  | 8, 0 => 0xfc6186b5a5e2e6eba3f876e6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x926b43124009f6b213926b4d0e4
  | 4, 0 => 0x9f956b43125009f956b204009f954d0d4009f926b1f40092816b4d4009f95824b40092756b274009f92804d40092756b434009f9582474009f824d0640095824d05400a79f951f4009f95804d4009f9582274009f92824d4
  | 4, 1 => 0x9f956b4d0e5009f6b1f064009f93824d400956b1f054009f7647174009f951f194
  | 5, 0 => 0x9f3e2719095009f8b6b503d5009f846b33275009f843d27195009f896b483d5009f926b4d1c500896b4d3d055009f956e6b4d5009f896b4d3a5009f8b6b483a500a79f8b744d5009f8b6b4f3d5009f896b4d335009f8b6b3d265009f894d3d19500846b68483e5
  | 5, 1 => 0x956b6148055009f956b4d155009f8b6b4e3d5009f95766b295009f956148195009f8b4d3d105008c6b4d3d055009f926b61465009f95826b4d5008b3e2719055006b3e27090550095614d19055009f6b332e275009f846b4b3d5009f8e6b3d27500846b3d27055
  | 5, 2 => 0x9f84483d19500966b4d3f055006b4d332e055009f95766b23500956b4d1c055009f95766b1f500926b68614d5004d3e1909055009f8e6b4d33500846b4d33055009f4d332e195009f8e4d3d19500844d3d19055009f954d1c195009f8b824b3e5009f844d33195
  | 5, 3 => 0x9f8b6b4d135008b7b6b4d33500009f956b1f4009f8b6b3c275009f8b544d3d5009f6b614d075008b483e19055006b483e09055009f8b6b32275009f6b48332e5009f8e6b483d500846b483d055009f956b481c5009f766b27065009f483e19095009f846b48335
  | 5, 4 => 0x8b6b4d32055008b513d19055006b513d09055008b6b4c3d05500a79f9576435009f8b4d32195009f926b61475009f8b6b4c335009f8b4c3d195009f6b4d34095008e6b3e27055009f95756b435008b6b5e4d3f5009f8b4d3e0d5009f6b3e270c5009f6b6127065
  | 5, 5 => 0x9f846b3d285009f8b3d24195009f6b3d24095008b6b3f27055009f4d3e190c5008d6b4d3d055009f957647195009f6b4d3d0b5009f936b5e4d5009f874d3e195009f8b6f4d335009f614d19065008b6b4d3c055009f8b6b48325009f8b4d3c195008b6b5133055
  | 5, 6 => 0x846b68483d5009f957666275009f84824d3e5009f8b6b48315009f95756b275009f6b483e0c5009f92836b4d5009f6b6148065009f846b4d385009f876b4d385008b6b3d24055006b4d3e0c055009f8b6b483c5008e4d3e19055009f8b6b33245006b614d06055
  | 5, 7 => 0x9f6b3d27085009f8b3327195009f6b3327095009f856b4d3d5009f3d2719095009f95816b4d5008b4d3f19055006b4d3f09055008b7d483d05500956b6147055009f8b4d3519500a79f9576275009f946b614d5009f8b7d48335009f7d483d095009f956147195
  | 5, 8 => 0x8b6b4b3d055009f534d3d195009f95834d195009f8b6b4b3a5009f8b6b4d305008e6b513d055009f8b513e195009f6b513e095009f8b6b4b335008b6b3327055009f8b4b3d195009f6b4b3d095008b3d2719055006b3d2709055009f846b513d5009f6b4d3d0a5
  | 5, 9 => 0x9f906b3d275006b4d3309055004d3d1909055009f847d4d3d5009f6b4d33085009f4d3d19085009f956b5b4d5009f8b4d2c195009f4d3319095009f95836b485009f956b4d1d5009f6b493d095009f896b4b3d50095836b4d055009f8b736b4d500966b614d055
  | 5, 10 => 0x9f958b824d59f8b6b4d3e0e6009f956b5e275009f8b746b275008b6b4f3d05500847b6b4d3e5008b6b4833055008b483d19055006b483d09055009f6b483d085009f926b5e4d5009f8b4833195009f6b4833095009f483d19095006b4d3d08055008b4d3319055
  | 5, 11 => 0x9f8b823e275009f9582614d5008b746b4d055009f955e4d195009f8b483d105009f896b3e275008e654d3d055009f8b6b38275009f954d19155009f866b4d3d5008e6b3d27055009f846b4d305009f926b5c4d5009f6b3d270c5008b6b503d055009f876b3d275
  | 5, 12 => 0x8e6b4d3305500876b4d3d055009f846b4d3a5008e4d3d19055009f84794d3d5009f6b564d335009f6b4d330c5009f8b746b485009f4d3d190c5009f95766b465009f876b4d335009f8b6b574d5009f874d3d19500956b5e4d05500009f95824d4009f846b3e245
  | 5, 13 => 0x956b5c4d055008e6b483d055009f894d3e195009f6b483d0c5009f8b4d38195009f955c4d195009f6b4d38095009f936b61275008b6b3d28055009f876b483d5009f95825e4d5009f8b6b4d365009f8b6b33285006b4d3d0c055009f8b3d28195009f6b3d28095
  | 5, 14 => 0x9f6b513d09500936b614d055009f8b6b4d345009f93614d19500846b3e27055009f92766b43500a28b6b4d33500a79f9576475009f8b54483d5009f843e27195008b824d3e055009f8b6b48385008b6b51483d5008b6b6848335009f824d3e095008b6b4d38055
  | 5, 15 => 0x9f92766b275009f957643195009f8b7d4d335009f7d4d3d095009f84483e195009f8b4a3d19500956b624d05500844d3e19055009f706b4d335009f8b6b3f275009f8b6b4d395009f8b746b415009f936b61485009f956b5f4d5009f8b6b51335009f8b513d195
  | 5, 16 => 0x9f926b61275009f8a6b4d3d5009f8b6b3d255009f8b6b4d355009f8b4d3f195009f6b4d3f09500847b6b4d3d5009f926b5b4d500a79f95834d500956b6151055009f95766b425009f6b5e4d0650095766b43055009f95766b245008b7d4d3d055009f8b6b4d2f5
  | 5, 17 => 0x9f884d3e195009f957627195009f846b4d3c5008b513e19055006b513e09055009f8b6b4d3b5009f8b6b3a275009f8e6b513d500846b513d0550084816b4d3e5009f956b5e475009f846b4d325009f846b4c3d5009f95766b2a5006b4d3d0c085009f854d3d195
  | 5, 18 => 0x9f956127195008b6b3e24055009f8b6b4d2c5009f956b27115009f8b716b4d500926b614d055009f8b3e24195009f6b3e24095009f846b3d245009f92614d195008b654d3d0550095766b27055009f95746b275009f896b3d275009c8b6b483d5009f6b534d3d5
  | 5, 19 => 0x8b6b4d3a055009f8b6b4d375009f847d483d500956b6127055009f926b61485009f8b4d3a195009f6b4d3a095
  | 6, 0 => 0x9f8b6b4d3d0369f8b6b68483e69f8b836b483e6a78b6b684d3d69f8b6b4d3e1d69f8b6b4d332b6008b6b483d0558b6b684d3e0568b836b4d3e0569f8b6b3e271969f956b614d1968b6b4d3d27056009f8b6b48335009f8b483d195009f6b483d0959f8b6b584d336
  | 6, 1 => 0x9f8b6b4d483369f8b4d483d1969f6b4d483d0968b6b4d3e190569f8b6b3d270569f8b746b614d68e8b6b4d3d0569f6b4d3e190969f8b7f6b4d3e6a19f8b6b4d3d6a79f8b7e4d3d69f846b4d3d1969f8b6b4d3d0c69f8b876b4d3d69f9d846b4d3e69f958b6b5e4d6
  | 6, 2 => 0x9f8b6b4d3d046009f8b6b3d2859f8b846b3e276008e6b4d3d0559f95846b614d69f846b594d3e6009f6b4d3d0c5009f876b4d3d59f8b6b554d3d69f8b6b483e196009f956b5e4d58b6b4d483d0569f8f8b4d3d1969f8b6b5e3e2769f956b615e4d6009f8b746b4d5
  | 6, 3 => 0x9f8b82614d3e69f957e766b4d69f8b5e4d3e1969f6b5e4d3e096009f896b4d3e59f938b6b614d6009f8b6b4d385009f956b5c4d59f896b614d3e69f8b6b4d33056a99f8b6b3d2769f8b4d3d190569f6b4d3d090569f8b4d3e191569f8b6b4d3d1b69f8b4d3e19166
  | 6, 4 => 0x9f8b825e4d3e69f998b6b483d69f9e846b4d3d69f8b6b4d3d1869f8b844d3e1969f6b524d3d0969f846b4d3d0c6009f846b3e2759f846b613e2769f8b6b5a3e2769f956b615a4d69f8b6b483d0569f8b6b3d272268b6b5e4d3e056009f8b824d3e59f8b6b4d3f336
  | 6, 5 => 0x9f8b6c6b4d3d69f84614d3e1969f8b5a4d3e196a99f8b6b483d69f8b6b683d276a09f6b4d3d096009f8b6b513d59f8b846b483e69f9d8b6b4d3d6a98b6b4d3d0569f918b6b4d336009f936b614d5a99f8b6b4d3368b846b4d3e056a99f8b4d3d1969f9a846b4d3d6
  | 6, 6 => 0x9f8b6b3d272469f93846b614d69f8b6b694d3d69f846b61483e69f8b6b5a483e69f8b7e4d3e1969f7e6b4d3e0969f847e6b4d3d600846b4d3e0559f8b7d6b483d69f8e6b614d3e6846b614d3e0568b6b5a4d3e056a79f8b644d3d6009f844d3e195a79f8b6b4b3d6
  | 6, 7 => 0x9f8b6b3d271969f8b6b4d3d1e69f8b6b684d336a49f8b4d3e196a49f6b4d3e0969f8b684d3d1969f6b684d3d0969f8b6b5f4d3e6a49f846b4d3d6a49f876b4d3d6009f95766b4358b7e6b4d3e0569f8e6b4d3d056009f8b7d4d3d59f978b6b4d3d6009f846b483e5
  | 6, 8 => 0x9f6d6b4d3d096a89f8b6b4d3d6a29f8b6b4d3d69f8b6b6a4d3d69f9d846b4d3d69f928b6b614d69f8b4d3e191869f8b6b68483d6a49f8b6b4d3868b6b624d3e056009f8b6b4d3f59f8b776b4d3d69f8b6b614d3f69f846b4d3e1c68b6b684d3d0569f8b6b514d3d6
  | 6, 9 => 0x9f886b4d3e5009f95766b275a79f8b6b3e2768b6b4d3d19056a79f956b614d6008b6b513e0559f846b4d453d69f95766b4d4369f958b6b612769f956b66614d6a79f8b834d3e68b6b61513e0569f8b6b4d331969f8b6b593e2769f956b61594d69f6b4d3d19096
  | 6, 10 => 0x9f8b4d3d19166009f956b612759f6b594d3e0969f8b846b3d2769f8b6b4d332d6009f8b6b3e2459f98846b4d3e6009f926b614d59f8b6b643e2769f8b6b483d1969f956b64614d68b6c6b4d3e0569f8b896b4d3d69f9e6b4d453d69f8b786b4d3d68b6b4d3d05026
  | 6, 11 => 0x9f95766b4d2769f8b6b59483e68b6b514d3e0569f846b644d3d69f95766b4d4069f8b7c6b4d3d6009f896b4d3d5958b6b614d0569f9a8b6b3d2769f9e8b6b3d2768b6b594d3e056a79f8b4d3e196a79f6b4d3e096a79f846b4d3d6009f8b6b4d3a59f958b614d196
  | 6, 12 => 0xa19f8b4d3d1969f8b6b64483e6009f8b3e27195009f6b3e270959f8b846b4d336009f95614d1959f8b844d3d1969f846b4d3d096009f846b3d2759f8b613e271968b6b4d3d050369f6b613e270969f8b7b6b4d3e68b6b644d3e0569f9e6b644d3d69f958b6b61486
  | 6, 13 => 0x9f8b726b4d3369f8b846b483d69e8b6b4d3d0569f9c8b6b4d3d69f9a8b6b4d3369f8b7e6b3d2769f9a8b4d3d1969f9e8b6b4d336008b6b3e270559f9e8b4d3d1969f8b6b4d332e600956b614d0558b846b4d3d0568b6b613e270569f958b6b4d1c69f8b7e6b403d6
  | 6, 14 => 0x9f846b4d403d69f6b614d3e086009f4d3e19095009f846b4d3359f9b846b4d3e6a59f8b4d3e196009f844d3d195a59f6b4d3e0969f614d3e190969f8b554d3d1969f9a8b6b483d69f9e8b6b483d6a49f8b6b3d2769f8b6e6b4d3e69a8b6b4d3d056009f956b61485
  | 6, 15 => 0x9f846b684d3e69f84836b4d3e69f8b7e6b4d3369f8b7e4d3d1969f7e6b4d3d096008b4d3e19055006b4d3e090559f846b4d3d2769f8b6b604d3e69f8b826b4d3e6009f6b4d332e5009f8e6b4d3d500846b4d3d0558b614d3e190566b614d3e09056009f956b4d1c5
  | 6, 16 => 0x8b6b483e0559f8b6b634d3d6a49f8b6b4d3369f846b4d443d6a49f8b4d3d196a49f6b4d3d0968b6b61483e0569f8b6b4d3e156009f8b483e195009f6b483e0958b7e6b4d3d0568b6b4d3d05046009f846b483d59f8b61483e1969f6b61483e0969f988b6b4d3d6
  | 6, 17 => 0x9f846b4d483d6009f8b6b4d325009f8b6b4c3d59f8b6b483e1c6a79f8b7e4d3e69f846b4d3e1969f8b6b524d3d6a69f8b6b4d3d68b6b4d3e1c0569f8b4d3d19186a49f8b6b483d69f8b7a6b4d3d69f8b4d3e1c1969f6b4d3e1c096a48b6b4d3d0569f8b7e6b483d6
  | 6, 18 => 0x9f8b6b4d3d1a68b6b4d453d0568b6c6b4d3d0569f8b6b4d3d226009f8b6b4d3c59f8b7d6b4d3d69f8b6b4d453369f8b4d453d196a79f8b6b3d2769f6b4d453d096a09f8b6b4d3d6008b6b513d0559f8b6b3d271e6a79f8b684d3d69f8b6b3e270569f956b614d056
  | 6, 19 => 0x9f846b5e4d3e69f8b6b3d270969f8b4d3e190569f6b4d3e090569f846b634d3d69f846b4d3d0569f95926b614d6008e6b4d3e055009f8b6b3d2458e6b614d3e0569f98846b4d3d6009f6b4d3e0c5009f876b4d3e59f8b6b643d276009f6b614d0659f6b614d3e0c6
  | 6, 20 => 0x9f8b6b4d3d0168b6b614d3f0569f8b6b644d3369f958b836b4d69f8b644d3d1969f6b644d3d0969f8b6b4d3d0069f8b6b4d3d0f6a78b6b4d3d0568b6b514d3d056a79f8b6b4d3a6009f8b7d483d5009f956b61475a79f8b6b4d336a79f8b4d3d196a79f6b4d3d096
  | 6, 21 => 0x9f8b6b4d330969f8b4d3d19096009f8b6b332759f8b6b4d3d2469f8b6b64483d6009f8b3d27195009f6b3d270959f8b4d3d19146a99f846b4d3d69f8b7b6b4d3d69f8b6b4d3e1868b6b644d3d0569f8b6b5d4d3e6a79f896b4d3d6a79f8b6b483d6008b6b4d3f055
  | 6, 22 => 0x9f8b6b674d3d6a79f8b644d3e69f9e6b5a4d3e69f8b6b513d0569f8b816b4d3e69f8b6c6b4d3e69f8b6b483d096009f95836b4d59f8b6b683e2769f956b68614d69f8b6d6b4d3d6009f8b6b513e58b6b4d3d09056009f8b6b4b3d5008b6b3d270559f9d8b6b4d3e6
  | 6, 23 => 0x9f836b4d3e0969f846b684d3d69f8b6b4d332769f8b4d3d271969f6b4d3d27096008b6b4d33055008b4d3d19055006b4d3d090559f8b6b4d403369f8b4d403d1969f6b4d403d096009f6b4d3d085009f8b4d33195009f6b4d33095009f4d3d190959f847e6b4d3e6
  | 6, 24 => 0x9f8b6b4d3d166a39f8b6b4d3d69f6b684d3e0968b6b4d403d0569f8b834d3e196
  | 7, 0 => 0x9f6b4d3e09500a59f8b6b4d3e600009f846b4d3d5009f8b614d3e196009f6b614d3e096009f9a8b6b4d3d6009f9e8b6b4d3d600009f8b6b3e27500009f956b614d5009f8b846b4d3d69f8b6b614d3e097009f8b6b613e276009f8b6b644d3e69f8b6b64614d3e700a79f8b6b4d3e6a79f8b6b614d3e7
  | 7, 1 => 0x9f8b6b4d3d09600009f8b6b3d275a99f8b6b614d3e7009f8b6b644d3d600a79f8b6b4d3d6009f8b6b4d3e0569f8b6b614d3e057009f8b6b4d453d6009f8b6b4d3e1c600a49f8b6b4d3d600009f8b6b483e5009f8b6b61483e6009f8b7e6b4d3d600008b6b4d3e055008b6b614d3e05600009f8b4d3e195
  | 7, 2 => 0x9f8b6b5e4d3e69f8b6b615e4d3e7009f8b6b4d3d056009f8b6b4d483d6009f8b6b4d3e1969f8b6b614d3e19700009f8b6b483d5009f8b6b684d3e6009f8b836b4d3e69f8b6b68614d3e7009f8b6b4d3d27600008b6b4d3d055009f8b6b4d403d600009f8b6b4d33500009f8b4d3d19500009f6b4d3d095
  | 7, 3 => 0x9f958b6b614d6009f8b6b594d3e69f8b6b61594d3e7009f8b6b4d3d19600a49f8b6b4d3e6009f8b6b684d3d6009f8b7e6b4d3e600009f846b4d3e5009f846b614d3e6009f8b6b5a4d3e69f8b6b615a4d3e700a99f8b6b4d3d69f9e8b6b614d3e7009f8b846b4d3e69f8b846b614d3e7
  | 8, 0 => 0x9f8b6b4d3d5009f8b6b4d3e59f8b6b614d3e6
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x300030003000301000100ff00ff010001000f000f0000ff00ff00ff0000ff003300ff0000ff000f00ff0000ff000000ff0000ff0000000000005500ff00ff0000550000005500000000ff00ff00000000ff000000000000f000f000000000cc00cc00000000330033000000000f000f
  | 1 => 0x320032003200323000300030003011001100ff00ff110011001100110f00ff000f00ff0f000f00ff00ff0f000f000f000f0f000f000000000f000a000f000a0f0000000f00000e000e000e000e0c000c000c000c0500550005005505000500ff00ff05000500050005030003000f000f
  | 2 => 0x5500440000000055000000000000500050000000004500450045004544004400000000370037003700373300770033007733003300ff00ff3300330033003333003300330000330033003000303300330000000033002200330022330000003300003200770032007732007200320072
  | 3 => 0xaa00aa00ff00ffaa00aa00aa00aa5500550055005555005500550000550055005400545500550050005055005500500000550055004400445500550044000055005500400040550055000500055500550000005555005500000000550044005500445500440055000055004400440044
  | 4 => 0xcc00cc00fc00fccc00cc00cf00cfcc00cc00cc00cccc00cc00cc0000cc00cc00c000c0cc00cc000c000ccc00cc000000cccc00cc00000000cc008800cc0088cc008800000000cc000000cc0000cc000000000000c800c800c800c8c800c800000000c8008800c80088c000c000c000c0
  | 5 => 0xee00ee00e000e0ee00ee00000000ee00e000ee00e0ee00aa00ee00aaee00aa00000000ee000000ee0000e000e000e000e0dd00dd00cc00ccdd005500cc0000dd000000cc0000cf00cf00cf00cfcf00cf000f000fcf000000cf0000cc00ff00cc00ffcc00cc00ff00ffcc00cc00ff00cc
  | 6 => 0xf400f400f000f0f100f100f100f1f000ff00f000fff000f000ff00fff000f000f000f0f000f000f00000f000f000c000c0f000f000000000f000c000f000c0f000a000f000a0f0000000f000f0f0000000f00000f0000000000000ee00ee00ff00ffee00ee00ee00eeee00ee00ee0000
  | 7 => 0xfe00f000fe00f0fc00fc00fc00fcfc00fc00f000f0fc00fc00cc00ccfc00fc00000000fc00f000fc00f0fc00f000f000f0fc00cc00fc00ccfc000000fc0000fa00fa00fa00fafa00fa00000000fa00aa00fa00aafa00aa00000000f500f500f000f0f5005500f00000f5000000f00000
  | 8 => 0xff000f00ff000fff000000ff00ffff000000ff00f0ff000000ff00ccff000000ff0000ff000000fc0000ff000000f00000ff000000ee0000ff000000cc0000ff000000c00000ff0000000f0000ff000000000000fe00fe00fe00fefe00fe00f000f0fe00fe00000000fe00fa00f000f0
  | 9 => 0xff00ff00000000ff00f000ff00f0ff00f000f000f0ff00f000000000ff00ee00ee00eeff00cc00ff00ccff00cc00ff0000ff00cc00cc00ccff00cc00000000ff00aa00ff00ffff00aa00ff00aaff00aa00f000a0ff00aa00aa00aaff00aa00000000ff005500ff0000ff003000ff0030
  | 10 => 0xff00ff00ff0000ff00ff00fc00fcff00ff00f000f0ff00ff00f00000ff00ff00ee00eeff00ff00cc00ccff00ff00cc0000ff00ff00c000c0ff00ff000f000fff00ff000000ff
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa3620484804050b21f2d2e14c0a19149f7ee04318b69043b7b676c7ee026bb47f7ee04318b69043b7b676c7ee026bb47fffe67b9fbe9ed7ffbff7fffeb3efb7ffffa6798f0c0ed7ffbfd3fd7eb3cf979fffe67b9fbe9ed7ffbff7fffeb3efb7f7fba67987080ed4ff3fd1bd72b3c69390a1063887080e946829813910b184138fffe2531dbe9ad7ffbf77d7fea36fb777ab821105080a947a2f119170a304930f5ee04318b69043979676c6ee026ba47804400218b69003008026428c002924600000000000000000000000000000000548c00310b2904096042406a20062a06a16204008040003019252c04c0209041f5ee04318b69043979676c6ee026ba47
  | 1 => 0x943dfcea4565b94950c968057c984890801db4a24160b048000908017480480ffee85718f6d0d3ffb67fc7ef266bbc7aa208140040409268a21b814926011c0fffe67bdfbe9fdffffff7fffebbffb7ff7fe04b59b6974bb7fef6f7fe0b7bb6ff7fe04b59b6974bb7fef6f7fe0b7bb6f02100084100070820688031100910128854604a58b6954b85d0e6668e087b24f804400258b6910b00c026428c083924655de04b59b69749975ce476b6097aa2f549c00311b29240960c2416b20162a26fabc211052a1a967aaf3393f8a325972f7fe04319b69243b7be76d7fe036bb67f2bc0010122120232ae3293f80321962f7ee04b58b6954bb7f6f6e7ee0a7bb4f
  | 2 => 0x10a0405484a04000908101185040b0000080400404000000008000104000800800a14044848944801090001a404090f2bc201052a1a0632af3293f88325972001020005080a0400090010108104030fbffdfdeb6777bb7bfefbfbfd7fb9debfbfbffdef4d6fbf7bffdbf97dff9ddf9ffefdfffaf7f5fbfff6ffefef7efbfcfab63dfcea4565bb69f2dbe94d7e995c98a41dbcea4565bb68e08b690d7c995c80a01dbce24165b868608929017c905880a01dbce24165b868608929017c905888143decea45652b01d0ca680d5c994c980419846845612b00c00a400d4c194c07bfbffdef4d6fbd7b7fd9f975ff9cdb90943ffcee4d6dbd4951c96805fc9c499
  | 3 => 0xf5ef5ebfab7b56b97d6f6eeee5afbe4f05435eafa95a5698550c46c0658da60dfabca15056a5a967aaf3b93f9a7259f28a14a14056a5a9668a92b1399a5251f25a9ca15056a5a947a2d2913b1a5249b20a10a1405484a946829091111a5041b00a10a1405484a946829091111a5041b05a9ca15056a5a947a2d2913b1a5249b20a14a14056a5a946829291391a5241b20a10a1405484a946829091111a5041b0fabca15056a5a967aaf3b93f9a7259f27ab8a1505484a947a2f199171a7049b00a10a1405484a946829091111a5041b0d09ca05056a5a06128d2a12b985258f28014a04056a5a0600892a129985250f2509ca05056a5a04120d2812b185248b2
  | 4 => 0x549c20315ba9a44960d2416b28166a36f5fe2431dbe9a47979f76d6fe836fa77549c20315ba9a44960d2416b28166a36001420215ba9a0400092412908124236001020005080a0400090010108104030549c20315ba9a44960d2416b28166a36549820105080a44960d0014328146830001020005080a0400090010108104030040400210b290408400240682006220600000000000000000000000000000000000400210b29000000024028000202060000000000000000000000000000000004002021498884484010404028046214000020004080804000100000080040100400002109080408400040402004220400002000408080400010000008004010
  | 5 => 0x117a8e7092f2c0049803810d99443800117a8e7092f2c0049803810d99443800457a2febfb92d0041244a84d8bc61605475eafab7b5698550e46e8658fa60f00015a8e201252800408028005890408004518278b7b1290040244284483860600017a0a60928240001000800d0844105e9ca1715fadad4fe2d2d17b3a566bb60a14a1615fada9468292d1391a5243b6000480610f2d00000002c02810420286f7fe24b5dbe9f4fb7fff6f7fe8b7fb7ff7fe24b5dbe9f4fb7fff6f7fe8b7fb7f804400258b6910b00c026428c08392467fbe67b97ba9ed4ff3ff5bff2b3e6b3ff5fe2431dbe9a47979f76d6fe836fa77d4dc2031dbe9a47968d2656be816fa76
  | 6 => 0x811fb4a7496ab44809091811f5844b0aa21fb4a64968b668a31b8949f6855d07fbbffda7496ef4ff3fd9bd73f7c6db9fdefff7befff8f7df977fceeff6efed70801fb4a64968b44801090801f4844900801fb4a64968b44801090801f4844900801fb4a64968b44801090801f4844900801fb4a64968b44801090801f4844900001b84244968240001080001c4044900001da4a241602000000808015480480000198420416020000008000144004800001984204160200000080001440048000019842041602000000800014400480f5ff7ebffbfbf6f97dff6fefedbffe7f55df7ebffbfbf6d975de47eb6d9fee3f00557aaffbfbf2d0049a47a94d9bc63e
  | 7 => 0x845fb6fefff9bd48412d4a85fcbc6965c9dfb7b7fbfaf4de0d2d1eb3f5e6eb60811fb4a7496ab44809091811f5844b05c9dfb7b7fbfaf4de0d2d1eb3f5e6eb60811fb4a7496ab44809091811f5844b00805fb6b6fbf8b448012d0a81f4a46960801fb4a64968b44801090801f484490549db8735fbfa64960d2c16b3c566eb6000598630f3f02000002c028144206860d43ffefeddedfdcd51cd6c07fcde69d0801fbce6496dbc4841892801fc944980543deefad5e5698550cc6c075cda68d0001dace241652800408828015c904880a11fb4a7496ab46829091911f5845b00a11b9425496ab46829091111e5045b000019842041602000000800014400480
  | 8 => 0xf7ff9cf79f7f76bb7fefef7ff4f7bfeff5ef9c778f7f16b97d67ec6ef4e7bec7804598678f7f12b00c02e428d4c396c6d4cd98778f7f16b96c42e46af4c7bec6804598678f7f12b00c02e428d4c396c6000598670f3f12800402c02814c3068600019846041612800400800014c10480004598678f7f12900402c42854c38686000598670f3f12800402c02814c3068600019846041612800400800014c10480804598678f7f12b00c02e428d4c396c600019846041612800400800014c104805ddfffffffffffddf5ded7eb7fdfeebf0811fbce7496fbc4849893811fd944b80811fbce7496fbc4849893811fd944b80801fbce6496dbc4841892801fc94498
  | 9 => 0xa11fbce7496fbc6869893911fd945b88845fb6fefff9bf48c12f4a8dfcbd6d60801fb4e64969bc4841090801fc944900801fb4e64969bc4841090801fc9449055dffefffffff6d975dec7eb7ddfeebfd4ddb877dfffb6f96cd2e56bfcd7fef68055b867dfffb2f00c92e529dcd3d6f6549db8775fbfb6c964d2c16b3cd76eb60011b8465496b2c0049081011cd144b0f5efdeffaf7f56b97d6feeeef5efbecf8547deefaf7f56b85d0ee6e8f5cfb6cf0001dace241652800408828015c904880543deefad5e5698550cc6c075cda68d0001dace241652800408828015c904888a55b967dfffbbf68e92f539ded3d7f68845db6faf7f1bb48c02f4a8d7cb96c6
  | 10 => 0x8a55fbeffffffbf68e9af7b9dfdbd7fe5e9dfbff7fbfffcfe6dad3fb3fdf6fbe0a11fbce7496fbc6869893911fd945b80a11fbce7496fbc6869893911fd945b85fdfffffffffffdff7ded7fb7fdfefbf5e9dfbff7fbfffcfe6dad3fb3fdf6fbe0a15fbef7fbffbc6869ad3b91fdb47be0a11fbce7496fbc6869893911fd945b8ffffffffffffffffffffffffffffffff7fbbffde7496ffcff7fd9bd73ffd6db9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x10100920040000020000010800140200bfff99ef17d7e21652864dfe69b4100010100920040000020000010800140620afefb2df1bdfff1c52a74cf7eba196200fefb2161bdffd1c52a140f7cb8196200f6932120acffd0c40a140b3c28196200f6932120acffd0c40a140b3c28194200000221008081d080021000182018200afef90cf13d7e21452864cf669a010000e4100020202e000008000a200800200afef90cf13d7e21452864cf669a01000a08680cd1110021012060c4429200200afef90cf13d7e21452864cf669a01200a02010cb0204c20440860c8060a000000fcf800411d32010120040760900100000000000000000000000000000000
  | 1 => 0xfcf800411d3201012004076090010000fcf800411d320101200407609001200bfff99ef17d7e21652864dfe69b410001ed10924141220021000012e01140f321f797f32ceeffdaee0f163bbd297fb12bfffdfffdffff3b6f2d76fff7bb6f91210104f30cc2811a2a05123091216e91210104f30cc2811a2a05123091216e91210104f30cc2811a2a05123091216e91210104d20c42000a2a05023081016691200004610c82811a0a05122011202e91200004610c82811a0a05122011202e0021e514d22c602e0a2008021aa00962202bfffddefd7d7e2b652866dfe69b6300210104d20c40000a2000021080016200010100920040000020000010800140
  | 2 => 0xa10104d20e40000a20100b108041e200a10104d20e40000a20100b108041e20080000000020000000010090000408000a10104deae600c2a20180b988249e200a00004400e00000a00100b000040a20021fdfcd24d5d320b21200617e091630001fdf892617d3e012128041fe09941200bfff99ef17d7e21652864dfe69b410001fdf892415d320121200417e0914100010968924151000121200014c091400001fdf892415d320121200417e0914100010100920040000020000010800140000119e892415d100121200415c0914100010968924151000121200014c091400000fcf800613d3e010128040f6098010000fcf800613d3e010128040f609801
  | 3 => 0xff5efefb2df1bffff5dfeff4ef7fbe1dff5e12eb21109ed1d5dee7f4651da61d00a1ed14deef612e2a21180b9ae259e200a10904decf41002a21100b90c251e200a1ed14deef612e2a21180b9ae259e200a1ed14deef612e2a21180b9ae259e200a10904decf41002a21100b90c251e200a10104deae600c2a20180b988249e200a10104de8e40002a20100b908241e200a10104deae600c2a20180b988249e200a10104d20e40000a20100b108041e200a1e514d22e602e0a20180b1aa049e200a10104d20e40000a20100b108041e200a10904deef610c2a21180b98c259e200a10904decf41002a21100b90c251e200a10104deae600c2a20180b988249e2
  | 4 => 0xfffefeff6dffbfffffdfffffef7ffebffffe02076dbea2cdfededffbe81f6ebefffe02076dbea2cdfededffbe81f6ebedffe00066d9e8281fe9ad7fbe01b66befffe02076dbea2cdfededffbe81f6ebedff40006610e8281de9ad79b201964befff40207612ea2cddededf9b281d6cbedff40006610e8281de9ad79b201964befffe02076d9e82c1feded7fbe01f66bedff40006610e8281de9ad79b201964be9dfe00044c9e02002e1ad5ebe00346a69df40004400e02000e1ad58b200144a6ffde02032db2a2cdf4dedff9e81f6e9cdfd4000221028281d49ad7992019649cffde02032d9282c1f4ded7f9e01f669c6ede02030cb2204ce4d4dae9c80e4e90
  | 5 => 0xfffe12ef6dbebeddffdeffffed1feebfdff40006610e8281de9ad79b201964befffe12ef4cbe3e5cefdeffefed0fceb7fffe12ef6d9e9ed1ffdef7ffe51fe6bfdff40006610e8281de9ad79b201964be9dfe006c4c9e12002f1af5ebe403c6a66ede12eb0cb23c5ce5d4faedcd0ece91ffff0307ffbee2cdfefedffbf89f6ffe9dff0104de9e42002e3ad5ebf08347e69dff0104de9e42002e3ad5ebf08347e6ffff0307ffbee2cdfefedffbf89f6ffedff50106f30ec281debad79b309965fe9dff0104de9e42002e3ad5ebf08347e6fffef6976dbeaefffededfffeb3f6ebffffefeff6dffbfffffdfffffef7ffebffffe0a6f6dffb3cdffdffffbec5ffebe
  | 6 => 0x6efefeff4cff3d7eefd5faefcf6edeb36edffffb9ef37d7ee5f5faeddfeedfd16edefefb2df3bdfff5d5fafdcf7efe996edefefb0cf33d7ee5d5faedcf6ede916edefefb0cf33d7ee5d5faedcf6ede914ede086a0cd31100e591f2e9c44ad6906ede02030cb2204ce4d4dae9c80e4e904ed4000200020000c490d289000844906ede0a6b0cf3314ce5d5fae9cc4ede906ede1aeb0cd31d50e5d5f2edc54ed6912cdefef90cf33d7e2555f8edcf66de810cde08680cd311002511f0e9c442d6800cd40000000200000410d08900004480fffefeff6dffbfffffdfffffef7ffebffffe12ef6dbebeddffdeffffed1feebfdffe006e6d9e9281ff9af7fbe41be6be
  | 7 => 0xfffefeff4cff3f7eefdfffefef6fdeb7fffefeff6dffbfffffdfffffef7ffebffffefeff6dffbfffffdfffffef7ffebffffe02076dbea2cdfededffbe81f6ebedff40006610e8281de9ad79b201964befffefeff4cff3f7eefdfffefef6fdeb7fffefeff4cff3f7eefdfffefef6fdeb7fffe0a6f6dffb3cdffdffffbec5ffebe9dfe086c4cdf13002f1bf5ebe443d6a6ffdefefb2df3bffff5dffffdef7ffe9ddfd4000221028281d49ad7992019649cffde1aeb2dd39fd1f5dff7fde55ff69ddfd4000221028281d49ad7992019649c6effffffdeff7d7eeff5faefdfeedff30cff096cdedf51002f31f0ebd4c2d7e20cff096cdedf51002f31f0ebd4c2d7e2
  | 8 => 0x9dff096cffdfd3813f3bf5fbf4d3f7eebdfffffddeff7f7e2f7ffdefffe7dfe7bdfffffddeff7f7e2f7ffdefffe7dfe7bdff0b6ddeff734c2f7ffdebfcc7dfe69dff096cdedf53002f3bf5ebf4c3d7e69dff096cdedf53002f3bf5ebf4c3d7e69dff096cdedf53002f3bf5ebf4c3d7e69dff016cde9e52002f3af5ebf483c7e69dff0104de9e42002e3ad5ebf08347e69dff0104de9e42002e3ad5ebf08347e69df50104d20e42000e3ad58b308145e69df50104d20e42000e3ad58b308145e6fffefeff6dffbfffffdfffffef7ffebffffefeff6dffbfffffdfffffef7ffebfdff40006610e8281de9ad79b201964befffefeff6dffbfffffdfffffef7ffebf
  | 9 => 0xdff50106f30ec281debad79b309965feffffffffdeff7f7eefffffefffefdff7ffffffffdeff7f7eefffffefffefdff7dff50106d20e4200cebad78b308945f6ffff13efffbefeddfffefffffd9fefffffff0b6ffffff3cdfffffffbfcdffffedfff096effdfd381ffbbf7fbf4dbf7feffff0307ffbee2cdfefedffbf89f6ffedff50106f30ec281debad79b309965feffffffffffffffffffffffffffffffffffff1befffdfdfd1fffff7fff5dff7ffffff1befffdfdfd1fffff7fff5dff7ffffff13eff31eded1dffef7ff759de7ffdff50106f30ec281debad79b309965fe9dff096cdedf53002f3bf5ebf4c3d7e69dfffdfcdedf5f322f3bf5eff7e3d7e7
  | 10 => 0xdfff096effdfd381ffbbf7fbf4dbf7feffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfff096effdfd381ffbbf7fbf4dbf7feffff13efffbefeddfffefffffd9fefffffff0307ffbee2cdfefedffbf89f6ffedfff0106ff9ec281febad7fbf09b67feffff0307ffbee2cdfefedffbf89f6ffedff50106f30ec281debad79b309965fefff5f797f32eeeffdefedf9f3bbd6dff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa204000144000002080000021070000420a000084080001080000000080000000e000000180000002800000040000000600000008000000080000000
  | 1 => 0x1420e0002841400050810000a1000001220e0002440c0004881000091000001020a000204000003083800061050000c20400018400000288380005105
  | 2 => 0x98200001244140024881000491000009020a001204000009082800101050001c20e0003841400070810000e1000001a2000003041400060810000c100
  | 3 => 0x100c40a003444140068082800911050012020a0023441400468800008c10500118204002304000028882800501050009a20a0013440000260838004c105
  | 4 => 0x50184000a01881414031000280220505004400063408140c46100018122050302040a060388140c0610001802200011a040a0214081404091028080e205
  | 5 => 0x811a400101348001c46100038502050702040a0e0308001c0510003806200070044000d0248141a02902828d0205050a040a0a04881414081028280e205
  | 6 => 0x2881840451030800a001100058d02050b0a040a160408142a09102850d12050a12240a122308002428102848102050901c40a12030800220710004406200
  | 7 => 0x680a040ad0048815a008102b400a200680044009514081522071002404d2004801a4009000880918261002300c2004600440055048814a86890295091205
  | 8 => 0x22807102c50062058a00440ad5048815a848902b5051205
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
  | 4 => 14
  | 5 => 386
  | 6 => 627
  | 7 => 62
  | 8 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb8d88b8c0bd0404b3187e889e3655449c27f5eb883636b163b084f561078c75560e8464519120033b2c8227343e351b3316a87a251399b9
  | 5, 0 => 0x2b1c837a2a7120d629bbdf9d29a1abf827b801ee26ec628c256e08412568f7642542ac75244df3e7242293fe240d7513236d2b7b2352f7d622f0795f22b2b23f220c246321dd965121b5d50c219d163e211e20f11e8d0af71c49c4011c1419a91c01e3171b3726d61a6e471b19f7a089170924b816ea88c316cbcc35166400e815b1f3ee15acca16146712bf13f8c96b127880c811a376b711927a61113c3c0a112208651107b11310aedf8a10a4a0a40f60ac3d0f436fd70e6b0e980e1fa6600e11f57b0d993d800bb523380b519dff0968d71d07140f91053c532a051f50840513e62d0481467003459afe01274b3800d7491200c90fba00aedc150090d823
  | 5, 1 => 0x53adc9d75322d1475308937c5242ddc5521479b751fbbae94fc4599f4f7ff5cc4edd02414df807524dddd3ad4dc57f1a4d1a4d744d0c50454cf391774b84eddc4ab70cfc49da50be48c179d247c6bcfe473daa5f44e9909c44e5f4b544cf5cf743c1899343824fd2437be68b4361b2e642b72f8f428c7fd34239cc45423580ed41d930fd41ba7c2140d7a40b408207973fe1672a3fc733853efde5b13ed1d8d73e3b728a3deaaa7a3d4315bb3cf1eb273c7974a13c0dfa263bbbcf1a3b928cea3b7c5d123b16cd2438b190ea38ae9fec37b904d336e6c8b836ce09ea34dd79a933619ad7327a26ae31271b172e06b6102d437c282ce3c5992cc02b602c0ff960
  | 5, 2 => 0x897b2ed487a5bae187739c79870268b685f9b1df850bf1808367382783626563834a3581833ecb2a829a1c3981e945518147d4e57e36a1b87de0bd8c7dc689e77dc19f587d936f537a7e29127a218e4d7a096c2379ebcb4579d197a07985051477d9601c77b0d33774d444237497c46f73d18df072efed367188a1d86f3e52766df9bfd06d40c58e6d2fac366b7aa84d6b1bef9f688ac3ec68111a2b66d3332166a846a265d655ee65bd97205f8884d25df5e72a5d677d445d0d532a5be8734e5bd46a245bbc7b8259dd4dde5882392a57dd534e56c2177656bceb595682c7d3567f5b5b567cb6dc55ccacec54b51dcc549989de54147d5f53fa49ba53f13779
  | 5, 3 => 0xacbc8079ac319b0daa71a692aa4a6ff0aa303c4ba99dccb0a935613aa8bb867ea8931981a892e892a8273699a7b45707a7b3cbb1a6b67c7ba5e2e6eba5697d20a542467ea52812d9a437a50ca3fbde61a3a79f4ea398ed3ea393dc61a38af00fa3698094a31f0d27a252df5aa22ebcefa11ea6ada0dd3c66a04d27939f40199c9ed436b49ea79df69de934ac9c89753d9ba2247d9ad99aef9a9c0af19a2cc8149a0ded7c99444c6297e4f588977253869733dbea9719a8459474cd53945a99ae93b332de93b1f77a9367956493474ff69283fa8d918ecf7a8f43f5938f1cbef18f028b4c8d6568828cfa64328cf9859a8ad806f78a4af6148a3c9e6d89e03aa1
  | 5, 4 => 0xd892065cd68a38cfd5fbcef4d5d982b9d4a533ced3e994bad355a951d297d6f4d24c7284d23f625cd2252eb7d185e964d06dc2c2ceef6877cea2eeb8ce57ffe6cdb79d33cc341275cbc63bc3cb373542cb1e7674caa49204c94a65bdc8e457c9c7e41eb9c782e645c7311d1dc72efaeec56a23d6c48a5c6fc46b7ff0c4631239c4211ddac3ae4c00c257229ac22c5324c0bfe6f4c064b142bfd64767bf5ae8c7bf0963b6beb826f2beaa3c4bbe0c4c27bdf21882bb7fea6ebb101254b8c9e0eab8045f8cb72f46e3b6e74802b6b294acb666a072b511d02cb420c09db3c10a0eb3a7cb7bb2a00485b271dd16b0956fc7aeb8e09cae954663adeed9f9add820aa
  | 5, 5 => 0xfec9ef8afc89f3b2fc534415fbec8455fbde8726fbc0e648fba6b2a3fb901ab8fb1296a8fa7f1917fa127c2bf99fafe6f78fc1c8f75bdc30f5dbb834f5c21119f554a2d6f4c50839f47c4daaf2af764af2879856f033ff8aefb386d5ef1217f6ee8c024fee835a50ee2dba68ecb39a63ebe92917ebe714cfeb5a9133eb45f052ea785823ea309744e9e6352ee97b30dee722dca5e5b4b441e59b5ebbe58f5a5ce5812b16e56c99b1e548d159e5305a6be51626c6e4d32b9fe3609a7ee33bba42e2fe2a44e27f7039e227cddee13a974fe0d438c5e0b25cbfe059c98edfcb022ddf4eced9df48df62dc6210c9dc053b18db926241db03f866d9e5d7f1d8a57519
  | 5, 6 => 0xffb99579fed6c1a2
  | 6, 0 => 0x1ca84b1a1bda94ab1bbda0e71b58d5fa1b3fc8261b1d7ad21ae3feaa1ac361be1ab98f22191b49bd183a90251815f6ca180b7bd417fcb75316ea88c316a4c385153da8bc1517936a150018be14f4359e14d60b1614a6b23414a4c49313c0a56113a671bc133ae37c12c3ee3b12bc9db9127f0dbb1249c6e811927a61115f303e10aca41e1085cab810710c501040c1360ffabc5e0f4f573f0ed4e76f0e91df370dedca6b0dced2330a5e13fe09b37adf0893e0840728131f068ec3220639c076060e4eb9052c7e4104e9a550048e08d503f2196303b5bf6703aeef770322b61c02faf5b50286bf6702725dfd01e5f44701d0fbc601c448f900989ed8005678fc
  | 6, 1 => 0x394d68fa38f40db538dcc86a37f33d3e379e153f36a95e29369865213657f3fc35d155d235ce07a0342935c63420cbf633dc3e92336d847a32f8521732abd2bd326207383142d1e93135faf831010f7f30ee27fb30a7eb2f2f7892332de82edb2d0dfcc72cc02b602c7c9cd62bc2f5352b5bf8922ad5bb5b2abd7b6f2aa13bac2a16725e29d8500b2932dee328770473284bd6bb2818ce0e27db3e1027b801ee2659db2825df3c0425cd91e925905e7a24e7f7a024e6eb9424c47b0f2485f8792394621d236d2b7b2352f7d622afdb282209fda421ce839f21b5d50c21a9f2182182bb76216887d12149f2242008f5051fcb65071f3d119a1d13a5461cab59be
  | 6, 2 => 0x511544f2510302ff50ff06d15050663d4ebb82534e872d3a4e181c254d1a4d744cda2d654cbff9c04c7082e84c6993d84c1bd8fa4bf6dd5f4bae297f4b09fbcc4a5a415849e47ad249a9e3904973cb5a48cda31c47f4e78747ac06ec479e5ac54791d34747839132477f15a4476859764722d1f64713af88462e82bb45ceecab459eca2344a985df44849bb644608fe2445c4c8f441ebc91431d830343034f5e42c8d91542aea570424c02d7416dcc4a40c6c339408207973efbf8cc3ed527903e9797923e8cc70e3d85cdc43d7cca673d2f91173d22f5d73cf201193c7becc63c111c863bbf7f773b9b5dbf3aff7c4b3aa3c6ac3a2a596d39f23b4439b45b92
  | 6, 3 => 0x67aa494b67a615db679744d76783373666efac1a66a053e766795c2866643a24663d22966626aa2665d655ee642975e763fb541b63ec0e2263ebe5e9635d927c63069edd628f1b65610874d860db80446078db06605957b45fd736de5fa94c655f12804e5ef32aa95ee0d3b95e4444f25e2a114d5d9831195d79b3d65c753f565c4907235b68451a5acf0d6c5aa854365a8e20915a70b92d5a12fd7859ec675959a155e65996289b58d0eeea58aa7b6658718a6457adc6a05750106957227ddb5713639e5692bc1a568a494f562d2d4a55bbd1f455bb0108559afae6551d18f754cd250054b51dcc549246d75426b3f15246f92351d0eb2d5139d39b512503d8
  | 6, 4 => 0x7d0acbc57cfc66f87cf4d4877cc6a5ce7c9b17cc7c89c1b17c76cc327c5a90f37c4c31b37b10204b7b0a64827a847ae57a42b52a79ebcb4579eafc4579d197a079a69c3d795ca8d8792c266a78e6e9d8784d2369783eeb3e7824b79978015b4077e7279b76c1ada4768e420775eef01775a9ceb2751a185874e14ff774c71c5274c3d99a74a70f7c742b5d22742a57f473f63aaa73a3229273991315737c8a957325903172908bda728e1042721e3a546fbbb0286f6a38ad6eeb6bb96edab9be6e8510426e5ee4876e01e2966d263ee76c6c579d6c5436476beba3996b70d9b56b56a6106b2551fe6af9db5a6a9ebb6469b4de3968c866b268111a2b67d0cec2
  | 6, 5 => 0x92e058eb92a9ed61928fbc5091c78775917ea550912fec0f90aa02728ffb421a8fd40b788ecf85a18e71dd088dfb50e08db0d2218d7e17158d4beb538d30ddc58d251d198cf34dc78ce5159c8cbf682a8c5f2bff8bf2a1508bd1c7a28acf5dd88a2394ca89fffa91885ecbf98843c1e1880026be87e8588e87b49ac287b0b51287ac813387195498871085f686755a6a861e25148603f16f85ff4909856379f18544b8f784f7d11f83f8eb6e83deb7c983673827833ecb2a82112b2682092a6e8202ddc98191eb23817cc82281545b25811e803b8118f01380f74b8d809c91f880816caa7fcd1dba7fb17ead7e36a1b87e344fdc7df95a5e7dc654b37d6e9110
  | 6, 6 => 0xaed2d02caeadde77adffad69ade83529acd132e9ac3a71beac319b0dabbfa781ab525bfcab07f9e6aa84bb06aa472b08a9bc9208a98d1f9da986dd8fa96ded2ca8abc814a8865c76a86c28d1a82ef62ba6bd2373a6a2efcea5e2e6eba496bbefa3f876e6a3e41fb8a3c9ec13a3a39ea2a393dc61a3330130a2103d09a15bd46ba102bb4ea0b581fea077f200a028835a9ff26b249f5d15779dfdb56e9dc1d6c89bcc267e9b337c3c99db81ea997e9dea996aad2399270b5d990c6155988a573898228586970843d396abab5c9661eed3963815819620e20e95b22be4950efcd09457a90b941ee1eb93b1f77a938761fc9375d0cc933840ce9333cb7b931a5c14
  | 6, 7 => 0xcb373542ca724c08ca570f74ca141635c94cc53dc8b80dbfc75f4c0cc71b7749c635aae5c5f1a1fbc5b26c05c574dc07c56a0b83c50e46c3c5095a34c4808260c257229ac224e873c1ead472c1d0a0cdc11e2c1ac0aa4293c06cb295c06065eabfd1522abf98b147bef1a836bed2ec41beb385e3be98f3a0be75f5e5be0d494dbe0c4c27bdf21882bde63789bc77d59ebc6da44bbc67f6b4bc5f6c20bc45387bbc21dc22bc07a87dbb8aaf28bb6cb77fbb2ae187ba2e0454ba154586b984916eb831edecb8133f6db4d44326b4ce5c24b437223bb3e76adeb37ea86eb2c2b2e4b2b6e83bb1d95c5bb14e5d99b1452999b110cd9bb0ba74b7afda9846af855a0a
  | 6, 8 => 0xeb540362eb4f8e0feae78ccaea92e2dcea62951ae9a5e9c5e970212ee9094b3de8880e68e869ec45e6969534e5f15ee0e55b1352e4ecff9ee4460f89e445f68de33bf0cfe271411ae25e28a0e14dfda2e114841ce07f2fdedf4f67d6de81344ede1e2226dccb1691dc991669dbfaeb30d98f109ad988cf2cd9252b6cd908778ad8f9f269d887ca38d82ae9fbd79d4208d79d2005d70844bdd6bbeb17d6a9c838d68a38cfd66bc8f1d63baff3d5a7f562d512b682d3f85e69d3806238d353fbc0d32b7522d2f598ead2b5907fd2a0fb75d220f27ed206bed9d1cd36f1d182bf82d071de20d06dc2c2cff24884cfe2b0faceac596dce8352bdcc286e7ccb4d51e9
  | 6, 9 => 0xff936efeff59d8fdff3ea369ff1c5b1cfea998f5fe4e40c0fe3581f2fdeeec1dfda2ed5afcf3387dfc6186b5fb76d8edfb354d6cfb295814fa5cabccf7815b18f65bfb7ff558e162f4bcc199f4a4372cf37d6d1af231540cf1863c73f161a32ff150752ef0f1c6abf0b9b2b7f05af2a0f05239bdeff69d78efe94cedefb90d7aefb49827efab30acef7610b3eeae1337ee12c027ede69525ed6b8494ece08e9decce13b1ec9e1a07ec80da61ec434a63ec090fb3ebabc705eb98503deb919360eb72fefdeb6e3707eb69c1b4
  | 7, 0 => 0xfe51a01efc6186b5fab4a6aefa7716b0f8ca36a9f7570b67f56c9b62f150752eef660529ede69525ecb5009bebfc2520eb082094e0ba0062dfe6ef12de3a0f0bdd1e0fa6d70f8264d69c6f61cfe2c6eccf4fe8d5ca21c25cc5933e73c53e9485bf98b147bef1a836bdae4142a5e2e6eba3f876e6963660d1944bf0cc7f3410366e2182756de3f2776ddf7d246c3712706b454bb367d0cec26021dc625e74fc5b5496adee44608fe242761fdd408207973ed527903e9797923ceab78b3368b7d32afc17e62932dee32911a7e127486ede2659db28246f6b231fe4139a1249c6e8114541110f5ad10c0ed4e76f0cea776a066ea6de003c1023
  | 8, 0 => 0xfab4a6ae6e218275
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6f1a166e601a791a091a0d1a6d6e
  | 5, 0 => 0x1a31444b29627927081103191e260766111a43771f007661610c015a36671a0c364508757b1114131d55085806151a0c090121770a0c25085a1956621d454f01
  | 5, 1 => 0x3016e257f370a0202131d1b827e080f1a1a54240245014f1b0c121c1a02572561270a285859060a06130c000c0c01194d240111004a3779071a6e576e813402
  | 5, 2 => 0x36e0108612a7a78084209110a41121c790a8321364c400484243736000224777904727701713f66087d7713695a360125011a090c0161191a68086a0a585901
  | 5, 3 => 0x74474f535c017337747b4f5d01060559526301362079855d4959016e4d5039494d01616e66780161185f2019041b121c3770481108734b4e4673364b2707090c
  | 5, 4 => 0x612458012408090011121c736b82017b666c6e3d801f01240c787703011b5e74576164090109445d5f0a0c515b0249156e7801791a086e081b190a0708651901
  | 5, 5 => 0x577a24795d5859006e447c00084d00370a2516060825000019200e74131172362d5e5724013744074b0011121c08497b1a0a071a37000c695a00030120456e7c
  | 5, 6 => 0xa19
  | 6, 0 => 0x2f060e032520390011000c0a242a0037000c000e360718121c36071c1c2614163603021c0700220a2008122338060a20360c0724020a003c030e36090a120a00
  | 6, 1 => 0x2a000c0207082003090a361632230d0700090212090823060334363624201115110114080e2020292b362436081111001c1e26201623361c121c1c3636162036
  | 6, 2 => 0x30a200706370707121c20092024370e200c0702090812041c0007240824063109021634231a121c121c092727280728000a36020e1f1a1f070c360902360407
  | 6, 3 => 0x20030a020c090009363620113616092409080a2002062a2403121c0d2019240c08121c0a030932090a02242f24040d123720290d0c093600001208360624
  | 6, 4 => 0x42c09040d240604240809090312361c2016240623121c121c0a08030220121c201203322a002304250d0a0924070213320202020e0809121c0c070d371c093e
  | 6, 5 => 0xc160c021924241c1f120a131c032023071a121c1202090208081b240c120a0003202024040702080308121c0220243b002002200e000c233203092420151211
  | 6, 6 => 0x807062a272409040225090903200006081f0725131d050c10131d08072a120309091a0c0a030c3200080d00023132392000151e201120001927020c36363624
  | 6, 7 => 0x3d002a0336112012250020200a001f0a2400131d2424240220333a3616070203121c27002304121c121c360a063d061103020403240c0a2f04310904020c0d19
  | 6, 8 => 0x1c1c36363627030c0a0707091f070207060a1d0a0706020124030802090c2400352f0c040e000a0a24240c030004150620113207121c2e04060209000a020a11
  | 6, 9 => 0x40009070008031603080b032f0204090200203603120a193008322418240a24242c363106172f1203030e1a07120c1c091212
  | 7, 0 => 0x2020000000000000000030003000000000707030500000003000000000007000000020200000000030702030202020307000000000000
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 31 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_138 roots_138 7 s ws hint
  | 1 => checkCutEntry dom_261 roots_261 4 s ws hint
  | 2 => checkCutEntry dom_336 roots_336 6 s ws hint
  | 3 => checkCutEntry dom_409 roots_409 5 s ws hint
  | 4 => checkCutEntry dom_448 roots_448 5 s ws hint
  | 5 => checkCutEntry dom_513 roots_513 8 s ws hint
  | 6 => checkCutEntry dom_516 roots_516 5 s ws hint
  | 7 => checkCutEntry dom_519 roots_519 6 s ws hint
  | 8 => checkCutEntry dom_524 roots_524 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_525 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_138 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_261 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_336 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_409 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_448 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_513 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_516 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_519 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_524 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_525 goalM u ys) : RunD dom_525 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_525 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 22 0 = true)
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 311 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 23 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 311 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120))) (range_split (range_split z5_144 (range_split z5_168 z5_192)) (range_split (range_split z5_216 z5_240) (range_split z5_264 z5_288))))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 389 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 389 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 z6_168))) (range_split (range_split (range_split z6_192 z6_216) (range_split z6_240 z6_264)) (range_split (range_split z6_288 z6_312) (range_split z6_336 (range_split z6_360 z6_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 63 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 63 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 3 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 0 = true)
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
def RootG (s : Nat) := ((roots_525.map (· &&& dom_525)).sublists.all
  (rootCheck dom_525 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_525 roots_525 goal_525 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_525

theorem low_525 : Lower dom_525 roots_525 goal_525 9 := S_525.noCircuit

def dom_528 : Nat := 0xff00ff00ff00ff00
def goal_528 : Nat := 0xcd008800ff00aa00
def roots_528 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_528 : Lower dom_528 roots_528 goal_528 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00, 41, 43)] (by decide +kernel) (by decide +kernel) low_347

def dom_543 : Nat := 0xffff0000ffff
def goal_543 : Nat := 0x88880000aaf0
def roots_543 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_543 : Lower dom_543 roots_543 goal_543 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 33, 35)] (by decide +kernel) (by decide +kernel) low_363

def dom_546 : Nat := 0xffff
def goal_546 : Nat := 0xaaf0
def roots_546 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_546
def pairsG : List (Nat × Nat) := [(1, 5), (1, 9), (3, 11), (10, 11), (2, 6), (12, 13), (3, 7), (0, 4), (14, 15), (8, 9), (12, 4), (14, 6), (0, 9), (3, 15), (0, 5), (8, 13), (12, 15), (2, 11), (0, 6), (10, 15), (1, 11), (8, 11), (1, 7), (2, 7), (1, 13), (3, 6), (8, 4), (12, 6), (10, 9), (14, 7), (3, 5), (14, 13), (3, 9), (10, 6), (12, 5), (12, 9), (14, 11), (2, 4), (1, 4), (14, 4), (1, 15), (2, 15), (0, 11), (0, 7), (8, 15), (0, 13), (12, 11), (2, 5), (2, 9), (1, 6), (8, 6), (3, 13), (10, 7), (10, 13), (8, 5), (12, 7), (14, 5), (14, 9), (3, 4), (10, 4), (0, 15), (8, 7), (2, 13), (10, 5)]
def r1sG : List Nat := [0x1, 0x1, 0x3, 0xa, 0x2, 0xc, 0x3, 0x0, 0xe, 0x8, 0xc, 0xe, 0x0, 0x3, 0x0, 0x8, 0xc, 0x2, 0x0, 0xa, 0x1, 0x8, 0x1, 0x2, 0x1, 0x3, 0x8, 0xc, 0xa, 0xe, 0x3, 0xe, 0x3, 0xa, 0xc, 0xc, 0xe, 0x2, 0x1, 0xe, 0x1, 0x2, 0x0, 0x0, 0x8, 0x0, 0xc, 0x2, 0x2, 0x1, 0x8, 0x3, 0xa, 0xa, 0x8, 0xc, 0xe, 0xe, 0x3, 0xa, 0x0, 0x8, 0x2, 0xa]
def r2sG : List Nat := [0x5, 0x9, 0xb, 0xb, 0x6, 0xd, 0x7, 0x4, 0xf, 0x9, 0x4, 0x6, 0x9, 0xf, 0x5, 0xd, 0xf, 0xb, 0x6, 0xf, 0xb, 0xb, 0x7, 0x7, 0xd, 0x6, 0x4, 0x6, 0x9, 0x7, 0x5, 0xd, 0x9, 0x6, 0x5, 0x9, 0xb, 0x4, 0x4, 0x4, 0xf, 0xf, 0xb, 0x7, 0xf, 0xd, 0xb, 0x5, 0x9, 0x6, 0x6, 0xd, 0x7, 0xd, 0x5, 0x7, 0x5, 0x9, 0x4, 0x4, 0xf, 0x7, 0xd, 0x5]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0xe0e0e040404, 0xe0e0e060606]
def goalM : Nat := goal_546 &&& dom_546
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9d0c6ca3
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00f0f05555
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xabf4509ebc298f280380409ca8010d20fbf5febebcafdfb8
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x52297719913bb32efdfebbe6efcdedf10c0600e20e040c90
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
  | 3, 0 => 0x1f047f2d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_362 roots_362 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_546 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_362 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_546 goalM u ys) : RunD dom_546 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_546 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_546.map (· &&& dom_546)).sublists.all
  (rootCheck dom_546 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_546 roots_546 goal_546 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_546

theorem low_546 : Lower dom_546 roots_546 goal_546 4 := S_546.noCircuit

def dom_548 : Nat := 0xffff0000ffff
def goal_548 : Nat := 0x88880000aaf0
def roots_548 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_548
def pairsG : List (Nat × Nat) := [(1, 5), (45, 47), (1, 9), (3, 11), (33, 35), (38, 39), (10, 11), (41, 43), (2, 6), (42, 43), (12, 13), (3, 35), (3, 7), (37, 39), (34, 35), (0, 4), (14, 15), (46, 47), (8, 9), (37, 5), (12, 4), (45, 13), (36, 4), (38, 6), (14, 6), (41, 9), (0, 9), (3, 15), (37, 47), (0, 5), (8, 13), (12, 15), (44, 47), (32, 35), (40, 43), (2, 11), (33, 39), (0, 6), (10, 15), (42, 47), (1, 11), (33, 43), (41, 47), (8, 11), (34, 43), (1, 7), (10, 43), (2, 7), (34, 39), (14, 47), (3, 43), (1, 35), (38, 47), (3, 39), (36, 39), (2, 35), (1, 13), (46, 43), (32, 4), (36, 6), (3, 6), (41, 13), (38, 7), (8, 4), (12, 6), (45, 15), (10, 9), (41, 35), (14, 7), (46, 39), (3, 5), (36, 5), (34, 6), (38, 35), (14, 13), (3, 9), (10, 6), (42, 11), (12, 5), (12, 9), (41, 11), (37, 13), (37, 35), (44, 13), (14, 11), (46, 15), (40, 9), (2, 4), (45, 39), (42, 35), (45, 43), (33, 5), (37, 7), (1, 4), (33, 9), (14, 4), (45, 5), (45, 9), (38, 4), (37, 4), (44, 4), (46, 6), (12, 47), (3, 47), (36, 47), (10, 47), (1, 15), (32, 39), (2, 15), (34, 47), (8, 43), (0, 11), (32, 43), (33, 47), (1, 43), (0, 7), (2, 39), (2, 43), (8, 15), (40, 47), (1, 39), (0, 35), (0, 13), (44, 15), (12, 11), (38, 43), (40, 35), (33, 13)]
def r1sG : List Nat := [0x1, 0x2d, 0x1, 0x3, 0x21, 0x26, 0xa, 0x29, 0x2, 0x2a, 0xc, 0x3, 0x3, 0x25, 0x22, 0x0, 0xe, 0x2e, 0x8, 0x25, 0xc, 0x2d, 0x24, 0x26, 0xe, 0x29, 0x0, 0x3, 0x25, 0x0, 0x8, 0xc, 0x2c, 0x20, 0x28, 0x2, 0x21, 0x0, 0xa, 0x2a, 0x1, 0x21, 0x29, 0x8, 0x22, 0x1, 0xa, 0x2, 0x22, 0xe, 0x3, 0x1, 0x26, 0x3, 0x24, 0x2, 0x1, 0x2e, 0x20, 0x24, 0x3, 0x29, 0x26, 0x8, 0xc, 0x2d, 0xa, 0x29, 0xe, 0x2e, 0x3, 0x24, 0x22, 0x26, 0xe, 0x3, 0xa, 0x2a, 0xc, 0xc, 0x29, 0x25, 0x25, 0x2c, 0xe, 0x2e, 0x28, 0x2, 0x2d, 0x2a, 0x2d, 0x21, 0x25, 0x1, 0x21, 0xe, 0x2d, 0x2d, 0x26, 0x25, 0x2c, 0x2e, 0xc, 0x3, 0x24, 0xa, 0x1, 0x20, 0x2, 0x22, 0x8, 0x0, 0x20, 0x21, 0x1, 0x0, 0x2, 0x2, 0x8, 0x28, 0x1, 0x0, 0x0, 0x2c, 0xc, 0x26, 0x28, 0x21]
def r2sG : List Nat := [0x5, 0x2f, 0x9, 0xb, 0x23, 0x27, 0xb, 0x2b, 0x6, 0x2b, 0xd, 0x23, 0x7, 0x27, 0x23, 0x4, 0xf, 0x2f, 0x9, 0x5, 0x4, 0xd, 0x4, 0x6, 0x6, 0x9, 0x9, 0xf, 0x2f, 0x5, 0xd, 0xf, 0x2f, 0x23, 0x2b, 0xb, 0x27, 0x6, 0xf, 0x2f, 0xb, 0x2b, 0x2f, 0xb, 0x2b, 0x7, 0x2b, 0x7, 0x27, 0x2f, 0x2b, 0x23, 0x2f, 0x27, 0x27, 0x23, 0xd, 0x2b, 0x4, 0x6, 0x6, 0xd, 0x7, 0x4, 0x6, 0xf, 0x9, 0x23, 0x7, 0x27, 0x5, 0x5, 0x6, 0x23, 0xd, 0x9, 0x6, 0xb, 0x5, 0x9, 0xb, 0xd, 0x23, 0xd, 0xb, 0xf, 0x9, 0x4, 0x27, 0x23, 0x2b, 0x5, 0x7, 0x4, 0x9, 0x4, 0x5, 0x9, 0x4, 0x4, 0x4, 0x6, 0x2f, 0x2f, 0x2f, 0x2f, 0xf, 0x27, 0xf, 0x2f, 0x2b, 0xb, 0x2b, 0x2f, 0x2b, 0x7, 0x27, 0x2b, 0xf, 0x2f, 0x27, 0x23, 0xd, 0xf, 0xb, 0x2b, 0x23, 0xd]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0xe0e0e040404, 0x242424040404]
def goalM : Nat := goal_548 &&& dom_548
def NN : Nat → Nat
  | 3 => 6
  | 4 => 36
  | 5 => 294
  | 6 => 200
  | 7 => 21
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf537fc2fcc4c9865ae46637e594e0d93319cf0a70a085e79
  | 4, 0 => 0xf3309588ecb3f726e9f08cd3e8958586de775663ccccd7e6cb9c035ac83b7289c303d07fc1d58a83b8fff17facccf1fbac64fd44ac34c6bfa6871b6795f0add994ffce4e7f49a47a7596fab470043e7d69ba42655c3fbd6e5719bd244cd0215346d5377b3eb96fff39363bed2eda07642a1d337e26514b9a1b100b331ae1b27416fe602013e2a3361224987a0ba06f18
  | 5, 0 => 0x384516d237f55c2d372a9f95371896cc35117fd6348c4dd433bd61773197e35e314e8a373089ca7b2f6376102f025e822de3ace42b83aed42a4617db2a0b91be28e6f5a327e4a12025ef70e425cff82f24e59174248c33de23a34c51220ca454202d94b11ef97c851ee5d9171e7410c91dd3624f1d9e6b271cb011e31b5743071ab6ad971a9bf5a31a79a95f18ef80a218285c8815aa106a1458c9041445b0d61260b451121a8d471145cbae0f8615460f1b44190ecec6dc0e446f1e0db6e4850d7490d90c16e1300a280e4c0a0561d808f748f50868dc5c07b5a2cd074c738506e5c48806c80276057a98070534535601c9760301939587008bdde1004d14e0
  | 5, 1 => 0x7810b93176f40e23769a8fad744e890971ba71f46f8cb4286ec486e16e9685446df8a2256db9bfe36a1435266988e4ec672af3926676a01d666ea14b66030f4a654df718645f1248640f930e62a9565a609eaac1601f379e5fd798585e3921ba5e21a0ff5c21eebb5b9782435a44756859cef36959519fb6577347bc56ff05305617b88b54c9ea5b5365f53b534b352b5157d6ae510f251d50db0a0c4fbd83324b13b3664a8058cc4a161eac495917984780d7f046d0e47846a388774666209f465417d646273e5d45bb828f451271ae444293694387525b419f890240f20b9f3f98720c3f3c34dc3c7d11883c1260953ba04c273b2e096d38fcfccd386a9f1a
  | 5, 2 => 0xab8431b4ab603923ab0ed0c2aa93658da88e7b21a835d8cba79d4384a6f5d084a6d883c8a5cbc891a4326631a42af012a3ae2370a20232509c1eb17c9ba7fcf79b003b5f9adaaf8d9a7863349a4e23d098b2dfa7989ec6b298628cbf978ab97d977e2cf196fe2d2b93ed247492f6779692bb5e3d923e919b92235da6920ffa61907949298e8beb508a3bd7e08842abe787dd27ad87b1b92487b04e3487979d16878ac5ec874b190a86032f868303109182af8aca823f9d0e81b3df968142f9f080fbf99b80db3d7a7fa3b4267f8f1dcc7e4eda807e06215f7d3903fc7d295bfe7cf540ed7c9190fc7c7444407c1ba1ea7aea64757ac1ef1f79ce26a9786d8b92
  | 5, 3 => 0xe6d06897e4845faae43552a9e0419c46dcfc7bdedca3b014dc63c2eeda5e4c5bd98186fad9073cc8d548dea0d41e4d48d3c7a172d39c32e9d2f2baa9d2cfb92dd2c77134d2b8348ccf6cc942ce4803d2cd4d905fcd45b705cc6671d8cb35067cc913d5c3c8be01aac7c36c0fc6646150c60c3c7fc50001bcc40dafefc3943823c2c6cc47c2850972c1c22a57c1626cb3c0813acdc040662cbfbec524befec004be7e50c4be58c87cbe3d9487be2ee1bfbe217e63be10698bbe0a35fbbda4b1c1bd1f9dc5bd056bd2bca2d123b9f26e7cb9d11321b959e440b77b69aab644dd3db569fa58b2cb17efb1ef0574b0e244fdaffa0cd3af1d4772aeb1e248ad675019
  | 5, 4 => 0xffe1d853ff9b3472fe3d76a9fe2be0fafe007271fd65da4dfafe9329fad06f92fac9e0cefaaed906fa8087a7f9d914a7f83b28d6f7d26ecef6f30a2ff6e18f43f6de9ce3f3f1bb56f3d7f39ff378154bf34a4856f259d9e8f158c5bdf06dac45f027e6d0f01569d7ef20f2d8eec4a9caee6411e6ece948faec5a9d0de9bee8a2e8bd0804e7f5e719e7e4f07be7d2e7b2e7836e14e732cbab
  | 6, 0 => 0x543b9add5365f53b4ff9332d4b50a0ad4a9c291149b4a8a74970cc8e4617139e460f770545dc8d81449ae7594289cdf2408997123c699caa3be104923b28c1d2374878f83645a90035a962673499f5813029c4c72fb6dcaf2d6c228f2d16c7712b1c89cd2ac1145c2a9fc29f29ce8d8627ff330126e19bf923f7e92422bc7a4a2222272121de4b08209ca4e02037d4601f8672b61f7033c91e8492181d9a71c61d26e0d21bb76bd81bb2d4161bab377d19fcdcbd14f99a1c14f61bf814bc681a12c405f212a2c9fe115886ef1095e27e0f49110e0e7023560e2d9bc90d8a78630c13fdad09e86dfb09c790d608ba44bd06a6168f0641460f058fe465053fdb7b
  | 6, 1 => 0xafefa4c1afeef332ae3515a6ac6dc0fdac6219c1ac515e29ab4660b2a8640d78a835d8cba7a8cba9a590bfd8a568b28ba3ae2370a3a686d7a38149f7a1d541279db90ea69cf27da699d71d2298fa57c195b1f229959f226c955b4653926b8b709001bed48bed52b385850d4680db3d7a809264e580538a1c802d94657fa40e6c7f3856a27dd631057cb1d1a97c986e8c7c7db6987c1ba1ea7ad9fbc27a2ae7427a0a1d7d794e7baa76230558759fbe6d73774c1c71f6c4627167d63b6f10f21c6eef96c16d13ab906cee0d7a6ce020e06ad909ea675f6d726651548f6580f8fb643bcb1263ab36f8604660c6600da1ef5dacfec15a7d691d591e5e5e5580c955
  | 6, 2 => 0xf4d8388bf445dad8f4205290f4051e9bf3fd437bf1532c50f0960363ef989d35eb9f369fe9bee8a2e9b74c09e9475e4de8457dafe4e4d186e36264dde185751bdf321008df139509deaec489de560535ddfd62dfdbed0874da8bdfaeda4f4c87da47afeeda270f2ed9f27a26d975ad84d7c2ee4fd3ae3228cfd813ffcfc0bdb8cf73437fcf0cd2a7cd6708c2caa52767ca851d4cc94947aec8e4772ec70e3ce8c6644f4ec640d33dc576b900c35d1ae4c00361f4bfbf85dbbf5f40dcbe06c66fbde13e27bdc60a32bb9986d2b9c6c625b8fe2555b83c4765b79f8e82b6f4b333b6abab50b56b9880b5005bf3b37fd439b317d927b2f0e612b2bccb01b0b497b9
  | 6, 3 => 0xff6a4dfeff34a24cfb6b3818fa8c0fccf9289e59f8a5d5fbf8583ac2f69f542d
  | 7, 0 => 0xe2354b11ddfd62dfdb303c9fd0d157b6cec1e1d5c8331584a7be4e768151f4be7f7c32bb7bde9db26bca2ef067219c70517a5e2a3c6da0a33c08d0233b576e792c66de4114f99a1c1016d69b058fe465058847cc
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 46
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x4e84505400c4d803488868440134d8e301358983013601b3
  | 4, 0 => 0x101a9b0a9353a2141540424e8452354888505501361a7448026c66269004d444072009ac4d014010989b1a8026c05089004d4e88220084d4d8e40109b27428027424e8500519a8882006a911044
  | 4, 1 => 0x1098a544801a9a0405004280d4da00626c6854629d08d0aa021363a69003536382a00a309393401358a8288018a2200121b54e882ab54e886055809110d0ab093a21a11404d508872009ac4a104
  | 4, 2 => 0x109ab1308026b14241004d8088820062a11004
  | 5, 0 => 0x109aa21e39403562a0a0550109fb144694042628880d501313a21a15404384d53a25013664a4e89404262c13a150132135443d404270c5112501358a7445940314e88283501360274415404274c93a2501098a74421404684d589a5
  | 5, 1 => 0x9d10d14155ab1488868560109aa224294044849d10e500d58a21e1540426a9d08e501361314e794042749d10e501322424e89404d72c53a2501361313a6940274438685501321354e85404d84c55a2501365274439404c84e93a25
  | 5, 2 => 0x1161354469403f629d11f501098a7440140354e50282501098a7423540426ac5522501118a74415404280ed1125013e1314e89403a629d10550109ab14e5d404280d5214584d53a21415804d629cf94501098a21e35403144682835
  | 5, 3 => 0x10a022343540366a9d10550109aa8443940354e5070550132127283540427ec511250101aa2341540426ac4a10501098a7280d404c6a9ca05501098a74419404d629cf9d501361404e51404d84c509950136131284966b14e886856
  | 5, 4 => 0xc53941a154042488870d500c51120a0d404d94c539450109ab1283d404c9309a9a500d52221c15404d990932250132124443540427cc53a250109b27443540426288d00501093941c35404d84c52215010a0355651404d85012225
  | 5, 5 => 0x1466c24e5140496ac4d05501358a7447d404584d5112501092221a29404d4e88705500c52221a15404484c539450109d314e51404d989d10550126135343940404e8828350136126443940424e5068a50115aa7447d404262a110d5
  | 5, 6 => 0x1358a744814038629d10550109b354e514042808890d501466c2488940424e886825010a0353451404d84c510f50101aa224154051a1093a2500d53a20a09404484c5222500c53a23e01404984c4d0d50136131444540426ac52215
  | 5, 7 => 0xd53a2141540426c9d11d501366424e51404280d539e500d511a0a09404d6ac51105010a035568940426cd522250109ab1505140426a90a0e5010a0274401404d6288f9a50132135485140426288900501361314e8561404e886856
  | 5, 8 => 0x1321223435404274c53a250101da74415404d84cd3a1501361314c51404d84d93a2501098a2340d404d849ca0e501098a42835404d84c509a50131aa2341540314e886855013a6c24e8940354e8828450136140446940356290a055
  | 5, 9 => 0x109c314e51403562682815010a035284940426aaca0e501358a7281540426a9ca02501361244439404274c51a25010911a1c35404884d589a50101aa8441540354468705501098ae4e8540426ac53a1501321355651404a629d1005
  | 5, 10 => 0x109c314889404d930989a501093a21a31404d629d09f50109ab152514027443828350109ab14269404d809d11f501098ab2835404274c511a501358a23e49403562aca055010911a1a2940314468685500fd8a74415404c4e882835
  | 5, 11 => 0x10a0354441404c848890d5010e1274435404d85013a15013213534514042629ca0d501098a2240d404d84c509250131aa2241540009ac511040136140444940426a9ca0a500d58a7281540519b0911a500d51120a09404484c511a5
  | 5, 12 => 0x1091121a29404c84d539e500c51121a15404c84d4e9a500d589a281540424e88700501321355689404280ed222501161274435404c849d100501091121c3540456a9d10550109b35446940426a68a0e50109aa44429403544487055
  | 5, 13 => 0x109ab14249404d990911a501365314e85404274c511250109a9d343940404e88685501466a7447d404d95013a250136131485140426268a0d50109fb14e51404280d510f501361274429404d8cc539450109aab4439404d629d1055
  | 5, 14 => 0x1466c24e8566354e88685600c53940a0d4035629cf055010a0ba4e89404262ad10d501466c2444940356274d05501361223439403562ad10550109d314e85404280d53a1501121314449404280e93a2500c53a20a0140426a9cf0e5
  | 5, 15 => 0x1353a23e3940315088685500d58942415404d989d11f501161354e5140426a9d10450109c31446940426cd511250109a942439404d84c5594500d54221c15404d649d11f501358a2341540426a88d025013213528494042629cf0d5
  | 5, 16 => 0xd53a23e0940426ac4d01501098a7280140426a88d0a501358ac4e8940426ac5514501361314e4d404d99091125010a0272835404d84c5394501098942435404d629911f5010a035508940406a9ca0550116135488940519b293a25
  | 5, 17 => 0x1361314c8540498501a9a50109aa2203940426291100501093a21c0d404d849d08e501361404c8940426a9d10c501362c24e894042809110d501098a7441d404c849d103501363314e89404d848890e501366424e8540406a911055
  | 5, 18 => 0x136131345140424e885095009d10d0a09404d628890550109aa22409404d84c53955
  | 6, 0 => 0x22c26a9d128084d53a21c1580426ac511424c026c262bd3a2600021354448728093098a74435804c84d56a744c021376ac53a2601321354e882b0092d58a74415804276c53a21ac0004c84d51125012a135629ca30084f5ab14e51800084d58a728a01db5629d1056
  | 6, 1 => 0x21404e886a8084c53a21a15804d95098a744c026c27ac53a2600026c2629d12806ac56a74415800084c51121aa000406a9d10550135ab14e88fb0084d58a23849800084d589a28a0213562b911a60001ab144482a8084d58a7447d804280d53a228c021355a9d10e6
  | 6, 2 => 0x11e135629d130084d5a27443980009b098a234a026426a9d10d60002135629cf2809909ab44e89804d8501aa744c000426ac4e9a50109ab1447cd30084d58a74425800084d58ab44a026c26ac511260109ab14e885b0084d58a74481804262b53a21ac021356288e926
  | 6, 3 => 0x21406a91128001358a7447d404d93098a744c026c276c53a260109d35629d1300010a0354e5140426ac53940ac000426ac4a1250109ab15c8893006ac53a21a15804d94d58a744c0213562bd11a60126135629113009109ab14e89804276d58a444c021354e8870d6
  | 6, 4 => 0xd58a744502b0084d5a314e5180426ac57a224c000354e88705500026424e886a800109ab14441400098d53a20aa026c262b53a260109aa74450730001361404e89403562bd3a23ec0004d84c5112501321354e88a30084e98a7447d804280d53a23ec021356288f926
  | 6, 5 => 0x109ab14e882b0084c53a23835804d84d53a21cc000424e8868a50109ab148886b0000c53a21a1540009b298a744a024c26ac539f6000213562887a806ac53a23815804d9909aa744c021354e88e8e601098a744506b0084d58a728358000849d10e1aa026426a9d11d6
  | 6, 6 => 0x1426c2629d130001321354889400084d9aa744a000426a9ca0e50109ab24e88fb00010a035446940426ac511a0ac0004c84d539450109c35629d13009b098a74435800089098a744a0004274c53a25012a1406a9d13006ac53a23a15804280f5aa744c023426ac53946
  | 6, 7 => 0x109ab14888e300930a0354e8980006ac52220aa02135629ce94600026cc849d12809309ab14449804280edaa744c021354e88f8e600021314e506a8084edab1444980426ac522228c02135629ce1460001ab14e502a806ac57274415800084d52221ca026426a9d11f6
  | 6, 8 => 0x109ab144686b0084fdab14e89804b84d58a744c021314e8868a60109ab46288d30084d58ab4e518042629d11f1ac02135629111d600024c26ac4d2808d09ab14e89804d84c53a228c026c26ac5394600d58a7447c2b0001361274439400084c52221aa0213562b13a26
  | 6, 9 => 0x109eb54e88730084c57a744358042629d10d12c021314e8868b600d58af4e882b00992a1354e89804c84f5aa744c02135629d116601361314e88eb000109c314e89404280d56a744c021406a9d105600021406a88928084d58a22415804d84c53a238c026c26ac52226
  | 6, 10 => 0x109ab14e7ca30095098a7443580427ac53a21ac0004c84d511a500021314e886a8084f1ab14e89804a6ac53a20ac000426ac521450109ab15c9113007ad58a74415800084d53a214a00035629d10550109bb5629ca30084e5ab14e89804a84d53a21cc0213562b93946
  | 6, 11 => 0x213562aca28001361314889400084c511a1aa000427ec53a25013213b6a9d130084d58a2386980426ac539f3ac000356288d05584d58a744342b8001361314e51404d84c572744c026c26ac53a260109ab144486b000109aa2343940426ad18a224c0004280ed3a25
  | 6, 12 => 0x1361356288d3009309aa7443980426ac53a23cc0213b6a9d10e601361314e88fb0099261354e8980426ac511d34c0213562bd3946
  | 7, 0 => 0x1321354e896135629d10d684d58ad4e89804280d53a250109ab1444964c26ac53a2684edab14e8980426ac511a59509ab14e89a13d6ac53a260109ab14e89613562bd3a2684d58a7447d80426ac522250109ab14e51613562b93a26
  | 7, 1 => 0x2135629d11d601098a744356135629d11c684d58a7445180426a9d10e5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2222000022220f0f00000f0f00ff000000ff00ff000000f000ff0000000000f0000000f000aa000000aa005f0000005f0055000000ff000f000000ff00000000ffff00000000fff000000000ff0000000000f0f000000000aaaa0000000000ff
  | 1 => 0xaaaa00000000aa880000aa88aa000000aa00a0a00000a0a088880000aaaa88880000888888880000880077770000555555770000557755550000ffff5555000055ff555500005555555500005500333300003333333300003300333300000000
  | 2 => 0xf0f000000000f0000000f000eeee0000eeeeeeee00000000dddd0000dddddddd00005555dddd00000000cccc0000ffffcccc0000cccccccc0000cc00cccc000000ffcccc00000000cc880000cc00aaaa0000aaaaaaaa0000aa00aaaa00008888
  | 3 => 0xfff00000ff00ffee0000ff00ffcc0000ffccffcc00000000ffaa0000ffaaffaa0000ff00ffaa00000000ffa00000ffa0ff550000ff55ff0f0000ff0fff000000ff00ff0000000000fafa0000faf0fafa0000f0f0f0f00000f0f0f0f00000f000
  | 4 => 0xffff0000ffa0ffff0000ff0fffff0000ff00ffff0000f0f0ffff0000f000ffff0000ccccffff0000aaaaffff0000aa00ffff0000a0a0ffff00005555ffff00000f0fffff000000ffffff000000f0ffff00000000fffa0000fff0fff00000fff0
  | 5 => 0xffff0000fff0ffff0000ffaa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8106040b7d07000a2108271012282097c7fffe806ac1394cb5adfffe6e04dbdda73fbd8c78860bc05dfdb33a3cc8f93da003290c580603804c51121210c86030a003290c580603804c51121210c860302000010c100602804850000010c820208106048878060840112c23101808381da73fbd8468800bc05dfdb33a2cc0d93d273dbd8420800bc05dfdb12a2cc0d92d873fbc806880094015adb33a2c00d91d177cd6c0a090dc5591aee968ed159d4d104042408010d41580024840c1150440104042408010d41580024840c1150440100000408010c41100020000811104000104048020000840112c21000800180d073c94802080084011aca1282c00990d
  | 1 => 0x8002000b5d07000a2000061012282092000000830501084a302404000a20188a000000030501000a20000400022000820000000b1506000200000000102820020104048020000840112c21000800180d0000008000000840102400000800180800000000000000000000000000000000fefbfb7fdffff7bfeed3defff7ffe7f2ffffff7cfafef7b5cfdbfbfff5dfe7757ffdfff4a2f8fff5dffff9efedd7df6d7ffdfff4a2f8fff5dffff9efedd7df6d7ef9fb7482f8f7b5ced3d8efe5d7c76078c16b748278f7b5ce5358c7c1d74660dfcfcd5b7d4fc08bad482f37f67ca497d8c3495b5d4fc08bac400e17d27c2492c883091b5d4f008a2c40061712682092
  | 2 => 0x2800013f152e02a24a50000110ea2022180000738538c4330202000181330402a13636afffb73f7e73bff7d81bab7bffa002202f5f27232a6211169012aa62b27ef9fbf482f8fff5def7d8efedd7df687ef9fb7482f8f7b5ced3d8efe5d7c76068812934026823a04e51108700c24220377cf6e4a2b0ff75d3bff9e8ed97df6d203032a482b03f7452b7d0c809835b682000222482303734421350c001834260273cb4a422a02b6053bdb1a82c82db2d200020240220232042111080008242200000022082303434020240c0010302408106048b7d07084a312c27101a28389f8002000b5d07000a20000610122820928002008b5d07084a302406101a28389a
  | 3 => 0x78c0437f977ff6bfea524cc5d3ff26e2f8c2627fdf7ff73fe2135ed5d3bf66f278f072f787f9ff7ff2b7dccdcbb75fea688020370769232a6211148502a242a2d9c646fbff7ffc7fb32e6fd5db3f3edfd8c2427bdf7ff43fa2024ed5d33f26d2c882003b5f6f202a22000695122a229258c0427b977ff43fa2024cc5d33f26c27ef9fb7787f9f7bfeed3dcefe7f7c7e2dffffef3eff9fd7fb7afffffef37dfdf58c042738779f43fa2024cc5c33706c2488000330769202a2200048502220282b802017fdd3fc6bb6a52061193fb24b2b802017fdd3fc6bb6a52061193fb24b23800017f953ec6b34a52000191fb24223800017f953ec6b34a52000191fb2422
  | 4 => 0xf8c36b7fdf7ff7bfee535ed7d3ff66f2fffffffffffffffffffffffffffffffff8c36b7fdf7ff7bfee535ed7d3ff66f2f883297fdf7fe7bb6e53169793fb66b2f883297fdf7fe7bb6e53169793fb66b2e8b33bbfdfff3ffe7ef7d6df1beb7bfae9872dbf7f6f2bea7f7d37971aea7abfe883293f5f6f23aa6e51169712ea62b2e883293f5f6f23aa6e51169712ea62b2fefbfb7fdffff7bfeed3defff7ffe7f2efffffbf7fef3beefffdffff7eeefbffefbfbdbf7fef2bea7ffdb7bf3eeafbbfe883293f5f6f23aa6e51169712ea62b2e883293f5f6f23aa6e51169712ea62b2f8c2437fdf7ff6bfea524ed5d3ff26f278c0437f977ff6bfea524cc5d3ff26e2
  | 5 => 0xf8c36b7fdf7ff7bfee535ed7d3ff66f2f9c76fffff7fffffff7f7fd7dbff7eff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x84000003484accc421000000662c04057225c0024655aa0c028c5b0e06044adc4318083dbb8453f9dce9a03221d8f9314318083dbb8453f9dce9a03221d8f931431008000304022800e90012000068300118083db98051f1dc61a03021d8b121431808011b0442f840e9a012200878314200003ca28413099c88002201d0c9100008003db88051d1dc00a02021d891014208003dba8453d9dc88a02221d8d9119c48943ff8fbfdd7fd00a968effd954d9c48943ff8fbfdd7fd00a968effd954d9c409402407bac0621000948ce25044c8c48143db8aa55d3fd00a060e9f995019c489403587becd66100a948ee2d144d0008003db88051d1dc00a02021d89101
  | 1 => 0x63b76bc00704022802ff569710026ab2ffffffc2577fae3e63ffffdfde277efebce7f7c2447bac0623165fcdde2706ce8dda3fc1192a44f26173a4d1f82b3423ffffffc35f7feefe63ffffdffe2f7eff7bffffc01735223a42ffffdf98037afa7bf7ffc00735222a02ff5fdf98036afa0000003ca08011019c00002001d081000000003da88051c19c00002021d881019c48943ff8fbfdd7fd00a968effd954d0008003db88051d1dc00a02021d891010000003ca08011019c00002001d08100000000000000000000000000000000008400001fe8caccc4a5000000667c840584000002404a8c04210000004624040400000000000000000000000000000000
  | 2 => 0x1922bc00100002000730491100220228cc237c0002a0402211204c1d8230402ffffffe35f7fffff7bffffffffaf7fff63b76bc00704022802ff569710026ab27bfffffcb7b5333bdeffffff99d3fbfa63b76bfca78413299eff56b711d2ebb263b76bc00704022802ff569710026ab2ffffffffffffffffffffffffffffffff7bffffe01735333b5affffff99837bfa7bf7ffc00735222a02ff5fdf98036afa63bf6bfdbf8453f9defff6b731dafbb363b76bc00704022802ff569710026ab27bf7ffc00735222a02ff5fdf98036afaffffffc35f7feefe63ffffdffe2f7efffff7ffc2477fae2e23ff5fdfde276efe7bffffc01735223a42ffffdf98037afa
  | 3 => 0xbdf7ffc2457bac2623775fddde2726eefff7ffc2477fae2e23ff5fdfde276efeffffffe2577fbf3f7bffffffdfa77ffe63b76bc00704022802ff569710026ab2ffffffc35f7feefe63ffffdffe2f7efffff7ffc2477fae2e23ff5fdfde276efe63b76bc00704022802ff569710026ab2bdffffc35d7becf66377ffddfe2f36efbce7f7fee4fbbd07bf165feddff787cefee7f7c2467fae0e239e5fcfde274edebce7f7c2447bac0623165fcdde2706ce20a763c0040000000216568510020282ffffffffffffffffffffffffffffffffefff7ffdbfae57fbfffff6f7f9fbffb38dda3ffdb9aa55f3fd73a4f1f9fbb5238dd23fc0012a0422217304d1d8232422
  | 4 => 0xffffffc35f7feefe63ffffdffe2f7efffff7ffc2477fae2e23ff5fdfde276efefff7ffc2477fae2e23ff5fdfde276efeefff7ffdbfae57fbfffff6f7f9fbffb3eff77fc0072e062a23ff56d7d8236eb27bffffe01735333b5affffff99837bfaffffffc35f7feefe63ffffdffe2f7efffff7ffc2477fae2e23ff5fdfde276efeefff7fc11f2e46fa63fff6d7f82b7eb363b76bfca78413299eff56b711d2ebb273b7ebc24755aa2c02ff5f9f16066afe63bf6bfdbf8453f9defff6b731dafbb363bf6bfdbf8453f9defff6b731dafbb363b76bc00704022802ff569710026ab2ffffffffffffffffffffffffffffffffbdfffffffdfbfdf7ff77fffdffffb7ef
  | 5 => 0xffffffffffffffffffffffffffffffffffffffc35f7feefe63ffffdffe2f7eff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x18410006101001041800410500104100021060008410002101000001c0000060000014000004000000c0000020000004000000
  | 1 => 0x14041804d10101304100491010124400012106003841800e104003840400d101002841800a10400284040091040020404006106
  | 2 => 0x380a2040344418091106023441808d104023440808d101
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 82 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 18 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 82 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 82 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 82 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 82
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
  | 4 => 18
  | 5 => 268
  | 6 => 258
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc5e39a37
  | 4, 0 => 0xe87471d3e22c8758d9f11a51a5cbc891a39f9d5499ddde5e87773f188498e6546f082e636cd2236158695abe539a946f3d5e4f3338aac13732a76f9c25957e2301f0e7870115fd8c
  | 5, 0 => 0x364b765b35a9626733ede31433e414fb32a77a273216ba35319f5b8630f2fda1309bd3443056ea65302510012f16b9902e65c8422da559ed2d86b52d2c77e3812b76fb012a9fc29f293bc4a92930494c28255d5d26f3c54f24f2227d24e7b042242018f32337de0c22f696e022a17cfb2194cbda1f8672b61ebc342d1e8492181dc64fe01d9a71c61a02205019fcff9f19fcdcbd18f86fa418202be417206782167e2dfd158286621533b4ea152e3950140c249913aecb9c118dabdf1016d69b0f69eda00bcb413d0afb942c0a65977f0a350da909c3688d09b980c205b9a97b058fe465057dac7d04e92ce903cfc18f03966a28029bd3ac0233360c006c7c02
  | 5, 1 => 0x747a731c742d5f5c73d457bc7344437f728d54bd71e8b44e7167d63b71623f37713b8bb370b0f4006ec688d96e7599bb6e01e3476d9e930b6ce020e06c1ec5236b29f5e46ad909ea6acb8a7f6a3bd29b6985b771677316f66716144b6651548f63ab36f86351d3b3600da1ef5ffe4bdc5f8d41a65eb5baec5cc307625b71833f5adf1fe25a894f895a2e059159ab46995923567858be20f4584cc1dd57be753e56e60df1559aa59c54a4ff37531c7a485309da0c517a5e2a4c921bc44b8e71af4a5632c849b4a8a7464cb4784617139e45ce7d6d4213ce1541de6b4440c31e403f2177e93d63db5e3b576e793b10bcb139974ba338e54dd9386bca563829e2dd
  | 5, 2 => 0xb4166494b396f60cb2f0e612b2bccb01ae3515a6add45cb2ac6219c1abbdeb07ab3ad88daafb61eca9b706a4a88f50f4a839c7cca7b03e62a65a69f9a3c02c39a03ecac3a03335b19ec898c99cb7029f9a1fd64399d71d2298fa57c196bb60389620fa1795c5d5f092a2e0f6926b8b70926419e39207921b9184aa6a90fceb738f0f9df18db253fc8bdf429f88f9319988aaf42387c9c15e876f91f786e9855486483c7285850d4683bec33483afb6e38368e066833344db814a4d79812181e380e0c5a680c5768d7f9836f87f7c32bb7ee12b0b7dbc0fe57d3d64517c986e8c7c6fa6847c0b62b07bde9db27ad9fbc27a0a1d7d79f4da2d78b5aef678ac52a5
  | 5, 3 => 0xf336fe24f0f7cd45f08daa5eef989d35eefb0bf2eec18872ec1c4a16ec05f503e8376d9be79494bbe660360ae5f17f6ce56ab578e49b803fe43a963ce36912a6e1c098bee0e3001de0c2ec00dee15d4bddfd62dfddede4cadda931acdc3d4009db49a4f1da4f4c87da03026dd9f3bb78d9f27a26d9ea9a32d975ad84d8dc27e2d7b58aaed62f346ed51358c8d2f565fdd232b637cfe76057cfbcbbd7cfa0681dcec1e1d5ceba124fce7a69bbcd01beffcc6699acc9a9d188c99a81a5c8c486bdc8331584c74e600bc672f2aec4f1f03dc496cc6abec67428bdd32e13bd794338bca814b6bc0fc686bb612afbb9425d05b92e2fc2b8205f5bb81b3eaab70f6b27
  | 5, 4 => 0xfe31248dfdadc72bfc96f5bffbd7d172faf72316fa3e6618f7a864ccf62a35c9f4d8388bf445dad8f43b147df4205290
  | 6, 0 => 0x3f8af2a13f84ea353f42ac8c3c6da0a33c08d0233b576e793afda5203adc66a739974ba33752c90a37397a4e3602a4dc35ad773a33ec86d533214405315a125c30e710b830db26712f3d66202ece6e812de94cec2d532f8b2c66de412a8e380129035a3d26cd203e265a0f5323941d5b2213291f21c36011204879842002da7e1f5500e11eb3ccb41db20a241bd883b61b845cce1a02205019e066be179fa9b71720d1bf14de6d0414abc546131e4a2e12388476112d08c510c838451016d69b0ffda3820cda648a0bf0396e0b6ff5ef0acd1ce409bd6021097b2278094bde3806619de20628cfec058847cc05616d1d05552d3f0514ee4f0352024a01264663
  | 6, 1 => 0x7b0c15be7a0fba2a79d23b7c78e662fc7855a13877c0b9cb779a9dc67620d9db752a9aed7337818971ba3d06708ba28370854d276f6801936f4cd47b6e9aaffb6dfce96c6cf5da636ccdcd166bfccff86bca2ef06b4aab856a6fe817699866c6680be3aa67219c7066e558d16619a163626ee82d6199633c60e5074d60b6234c60568c805f507eba5929e4ca59033146578aea2556115ce055d9e0475551b95153f7bec453e31fd3532edde452909054522bbfd4517a5e2a50ae33c74f45f8dd4f36a8fa4de7b5f84dccdb544cc7101d4c7768a74b8a6aaa49ad0c0e497655b0472615bb46595a2345e89c5645812a0a443e8d7142c4c11242be05b740c31e40
  | 6, 2 => 0xba2ed696ba05fa9ab98a0a69b942854cb784616ab751b9acb6522288ae962dd4ae73dcb9ae5961f2ae223ad8ab6c1705a892be35a848e060a82e3c32a8076183a7be4e76a7b03e62a2db35a4a1ba140f9fa9b1759dfb7ec59db35b619d0893a99bafae679b553c2b98f2bb28983672419774e46f96ac916195c5d5f0958f6af294d83cf59263eed79169f276915af28d8f977ff88ebfa1028eb098a68e8afcb88e7b60388e7890e98db76d598d9cd6c78bf6bb2a8b160d918aafbc5e8a2872cb89bd03a786e3004084db3f77836770ce81ed1ea1819f81f98151f4be7f7c32bb7df55b907d448c217cf4cfdc7c8fff5c7c65767e7c3a39737bde9db27b34c34d
  | 6, 3 => 0xfb1f86a4fae0e8cefa629f43fa30de8bf93e1e1ff90d7141f7665bf7f71d06d6f43b1f08f3adac55f1ebed43f1baec78f07ad64bee03d179ec8120f5ec224d2aec19ac9cebe312b8eba23452eb7fc965eaf55d81e9b9023ee7827e65e6fff9e6e6f44767e5148e63e4669130e35cd0e7e34654cee2a538cde2354b11e1e8a0f2e1ccd6d3e0c2ec00e0afa190df16e2f0de5a4849dcbcbfbbdb303c9fda976febda20d53fd8bda17ad6b34f7ad628af5ad37ae575d2cd7a05d2ad1fe8d0d157b6d08351f3cf99e309cec1e1d5cde1c7e9cc1e5397cb56f506c8a5e75ac8331584c6174aa0c1d923f7c019abdcbfd1519dbf416c0cbd1a7810bcaa8a54bc0fc686
  | 6, 4 => 0xfe6d716efd31b98d
  | 7, 0 => 0xec19ac9cd37ae575cb56f506bcaa8a5498367241578aea253f42ac8c14de6d040bf0396e05616d1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x21
  | 4, 0 => 0x9a16e06e109b1e11e16e11c7307
  | 5, 0 => 0x1606d78a00421c72c30a23043c000e1e089c15d6de3257138181075c32141dd4427090df805252008481287448445301
  | 5, 1 => 0x10e0c24c951131100039e61c0140413de15888e80801478230f61239b8442c779208d6075094486011c42c51870484e2
  | 5, 2 => 0x8218935c789b14880110478288c5842042435c18891cb5206c589114489c24511c4dd3c789b0a35dc4c57524200605c9
  | 5, 3 => 0x25c4d73dd5173d84d24e02546170586525d31c80070dc6815ce04e2c131e5471ce7856c79057a02e02c35048200d81c5
  | 5, 4 => 0x8a03c85826e00201d3
  | 6, 0 => 0x410410460d40440c01011001021410441021011402c80011121412c409c0c100110104115e101108201001104700107
  | 6, 1 => 0x961010421d308010404704451d10100110410038324300179405c0410451c30010411050010043c01041053c5001144
  | 6, 2 => 0x1020044c521410b04300e15414415e0012137041040400490447410531430411030410d410915c002044040041883041
  | 6, 3 => 0x2440531200821041414421050451033871050037840c515304174800410174f14904b380009104781004381004044104
  | 6, 4 => 0xf
  | 7, 0 => 0x41104101041104
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_270 roots_270 5 s ws hint
  | 1 => checkCutEntry dom_363 roots_363 6 s ws hint
  | 2 => checkCutEntry dom_420 roots_420 5 s ws hint
  | 3 => checkCutEntry dom_464 roots_464 5 s ws hint
  | 4 => checkCutEntry dom_505 roots_505 6 s ws hint
  | 5 => checkCutEntry dom_516 roots_516 5 s ws hint
  | 6 => checkCutEntry dom_543 roots_543 7 s ws hint
  | 7 => checkCutEntry dom_546 roots_546 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_548 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_270 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_363 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_420 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_464 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_505 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_516 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_543 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_546 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_548 goalM u ys) : RunD dom_548 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_548 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 36 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 36 → Z 4 i = true := (range_split z4_0 z4_24)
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 294 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 294 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120))) (range_split (range_split z5_144 (range_split z5_168 z5_192)) (range_split (range_split z5_216 z5_240) (range_split z5_264 z5_288))))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 200 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 21 0 = true)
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
def RootG (s : Nat) := ((roots_548.map (· &&& dom_548)).sublists.all
  (rootCheck dom_548 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_548 roots_548 goal_548 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_548

theorem low_548 : Lower dom_548 roots_548 goal_548 8 := S_548.noCircuit

def dom_550 : Nat := 0xffff0000ffff0000
def goal_550 : Nat := 0xcdcd0000fff00000
def roots_550 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_550 : Lower dom_550 roots_550 goal_550 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000, 48, 49)] (by decide +kernel) (by decide +kernel) low_152

def dom_555 : Nat := 0xffffffff
def goal_555 : Nat := 0xfff0aaf0
def roots_555 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_555 : Lower dom_555 roots_555 goal_555 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_159

def dom_558 : Nat := 0xffffffff00000000
def goal_558 : Nat := 0xcdcd888800000000
def roots_558 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_558 : Lower dom_558 roots_558 goal_558 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000, 48, 52)] (by decide +kernel) (by decide +kernel) low_476

def dom_559 : Nat := 0xffffffffffffffff
def goal_559 : Nat := 0xcdcd8888fff0aaf0
def roots_559 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_559
def pairsG : List (Nat × Nat) := [(1, 5), (45, 47), (18, 50), (19, 51), (14, 30), (1, 9), (3, 11), (33, 35), (38, 39), (34, 50), (16, 48), (10, 11), (12, 28), (52, 54), (19, 27), (32, 48), (19, 23), (53, 55), (46, 62), (41, 43), (61, 63), (2, 6), (16, 20), (42, 43), (60, 62), (12, 13), (3, 35), (38, 54), (17, 25), (8, 24), (40, 56), (17, 21), (16, 24), (49, 51), (57, 59), (18, 22), (3, 7), (37, 39), (34, 35), (0, 4), (18, 26), (14, 15), (46, 47), (8, 9), (10, 26), (42, 58), (61, 29), (52, 20), (60, 56), (49, 48), (37, 5), (57, 25), (60, 28), (12, 4), (45, 13), (57, 56), (36, 4), (53, 21), (38, 6), (14, 6), (41, 9), (52, 48), (0, 9), (12, 29), (3, 51), (3, 15), (17, 27), (37, 47), (17, 23), (16, 22), (34, 54), (2, 50), (0, 5), (8, 13), (12, 15), (44, 47), (18, 54), (32, 35), (18, 27), (18, 23), (8, 26), (40, 58), (10, 27), (42, 59), (16, 26), (3, 23), (60, 63), (37, 55), (34, 51), (40, 43), (2, 11), (33, 39), (17, 51), (38, 62), (14, 31), (0, 6), (0, 24), (36, 54), (16, 21), (3, 27), (10, 15), (16, 25), (42, 47), (8, 25), (1, 11), (33, 43), (53, 63), (19, 59), (19, 55), (52, 55), (0, 20), (45, 63), (18, 51), (17, 29), (14, 62), (8, 56), (18, 30), (41, 47), (52, 62), (16, 56), (8, 11), (34, 43), (1, 25), (1, 7), (46, 63), (10, 30), (32, 56), (44, 62)]
def r1sG : List Nat := [0x1, 0x2d, 0x12, 0x13, 0xe, 0x1, 0x3, 0x21, 0x26, 0x22, 0x10, 0xa, 0xc, 0x34, 0x13, 0x20, 0x13, 0x35, 0x2e, 0x29, 0x3d, 0x2, 0x10, 0x2a, 0x3c, 0xc, 0x3, 0x26, 0x11, 0x8, 0x28, 0x11, 0x10, 0x31, 0x39, 0x12, 0x3, 0x25, 0x22, 0x0, 0x12, 0xe, 0x2e, 0x8, 0xa, 0x2a, 0x3d, 0x34, 0x3c, 0x31, 0x25, 0x39, 0x3c, 0xc, 0x2d, 0x39, 0x24, 0x35, 0x26, 0xe, 0x29, 0x34, 0x0, 0xc, 0x3, 0x3, 0x11, 0x25, 0x11, 0x10, 0x22, 0x2, 0x0, 0x8, 0xc, 0x2c, 0x12, 0x20, 0x12, 0x12, 0x8, 0x28, 0xa, 0x2a, 0x10, 0x3, 0x3c, 0x25, 0x22, 0x28, 0x2, 0x21, 0x11, 0x26, 0xe, 0x0, 0x0, 0x24, 0x10, 0x3, 0xa, 0x10, 0x2a, 0x8, 0x1, 0x21, 0x35, 0x13, 0x13, 0x34, 0x0, 0x2d, 0x12, 0x11, 0xe, 0x8, 0x12, 0x29, 0x34, 0x10, 0x8, 0x22, 0x1, 0x1, 0x2e, 0xa, 0x20, 0x2c]
def r2sG : List Nat := [0x5, 0x2f, 0x32, 0x33, 0x1e, 0x9, 0xb, 0x23, 0x27, 0x32, 0x30, 0xb, 0x1c, 0x36, 0x1b, 0x30, 0x17, 0x37, 0x3e, 0x2b, 0x3f, 0x6, 0x14, 0x2b, 0x3e, 0xd, 0x23, 0x36, 0x19, 0x18, 0x38, 0x15, 0x18, 0x33, 0x3b, 0x16, 0x7, 0x27, 0x23, 0x4, 0x1a, 0xf, 0x2f, 0x9, 0x1a, 0x3a, 0x1d, 0x14, 0x38, 0x30, 0x5, 0x19, 0x1c, 0x4, 0xd, 0x38, 0x4, 0x15, 0x6, 0x6, 0x9, 0x30, 0x9, 0x1d, 0x33, 0xf, 0x1b, 0x2f, 0x17, 0x16, 0x36, 0x32, 0x5, 0xd, 0xf, 0x2f, 0x36, 0x23, 0x1b, 0x17, 0x1a, 0x3a, 0x1b, 0x3b, 0x1a, 0x17, 0x3f, 0x37, 0x33, 0x2b, 0xb, 0x27, 0x33, 0x3e, 0x1f, 0x6, 0x18, 0x36, 0x15, 0x1b, 0xf, 0x19, 0x2f, 0x19, 0xb, 0x2b, 0x3f, 0x3b, 0x37, 0x37, 0x14, 0x3f, 0x33, 0x1d, 0x3e, 0x38, 0x1e, 0x2f, 0x3e, 0x38, 0xb, 0x2b, 0x19, 0x7, 0x3f, 0x1e, 0x38, 0x3e]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0xe0e0e040404, 0x242424040404]
def goalM : Nat := goal_559 &&& dom_559
def NN : Nat → Nat
  | 5 => 18
  | 6 => 88
  | 7 => 96
  | 8 => 50
  | 9 => 10
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff745e87ff107a9df3446bd2ed9840f6ece8b0d7eb3124e895cba9318d8b40637d6bca5e698bd6236927f239608f1c203192743921725fae1a8a03891919ae2c0f308f280d20174a
  | 6, 0 => 0xa034c9159cf053d59acf55cd98b3d94c9686fc69965353bd9612999994ca26b1946642c78f449b128df87d718c95ff338c0271fa890720f3809946f27edb9a9e7d75c1557c355ed57b380ad5792f6fc2787fdfa374297a2b73e401f972132f5964285bde63ae79cd5a8f716c552475c5517f89384fe497b94dc98a5c4d88d03844c489904028f19e3e5892513c481a73392519f2360c590b35ab1a5b31250b852edfab1c2e9c61b02e387dc62bedc5d12b5a38982a24e02d29212bb525a2702721be58b8219757391d5b7cee1ca35f781a59281115d619f111abb01b119023151125723c0f7bdc100f17f8260d446dc30596b9f9042c6c890080e963006a05c9
  | 6, 1 => 0xf814b68af7d3716df35a6e55f2274691f177b672ed90b8d5ed2607fced2150faea68fdc7e1974fb9d4d1b38dd3ca03dbd34dc94ec90659b4c8845cafc7a08214c4f3ac5ac2925cdbbcb3438cba8666a9b8c990f1ab1b6daca5d326baa4b77c30
  | 7, 0 => 0xab49c28aaa19eb2ca9b60742a9851227a6e5eb3fa4d1a43aa4c25faea46dc050a3be3031a1f2eaa69f67cab99aec822398e4747096ae3f2d9413c88791327d4190a0c47b88b0367f8453f5e7825b8c1e7fa5a9827be78f45768b955471e9a12d7185bd436fabc8ea6e49775d6b33d05d6a3e19af5fa494c65e5c21de58d6963f5424883750bf5a624fdc2ed34e1f591b4899cd7c40b8263e407135d63c40a4bb3ba52a86371be021358a913f347babe7319ed4c2316e3c872b6861c3234e459b222ed71a1cb8bbfe1b11846518963f0b164cdf4915b4f3c51461fdec1348089f12e7b1741283cd8a124e282d0bf1fbec0835910106de02a20484aa6f0010041b
  | 7, 1 => 0xffd17f63f82e5cddf32da28df2cbede1f2091ed0f1970112ef489e5feef3d63deec09033eb295266ea7a3defe7f1941ae37a1297e2de9862d4767f3fd4129b55d3df7f59d367c88fc9c45eccc8d10e7ac3f229dac38e45f0c24af241bff6f749bbd22795b5fbe2fdb4bef9b9b437329ab1200722afc14a1baedd696eaceb1a5b
  | 8, 0 => 0xf4fa5cf0f071128beac36ef1dbe0235ad60dee68cfa211b3cc3ce3dec9d17411c33bcbb0c18ac36bb9653685b1838f47a89dd0c99d717a869cf9c3bc9c33cacc99661cd88f95124e8dcbb1a98d84250783b31a7d831991367d475c44752759ff6a75398c636f1d965e26d6a458bcfd235123e0194f5d08d54b51ab274937a4af4541e84844aae86244333198438a0115409f8ab43f6fb3563f0bcf6c387f886f34bd92e32c9d909e2b3ed39726c74c0625029ba3248902c71ae554351a51558f17b15448122bc8a9
  | 9, 0 => 0xfe971ab2f8c4e5c0ee12c54de5f2c308d43a869fc02871debc1d1430b03b1c5f46d957713d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 52
  | 9 => 46
  | 10 => 40
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0xd902ca1d677d02c05de87902d767da3c75d9f6901976a1a38a5df3b6255767da3875da77da3976a246905a1f6983d677da6105ceb7d54576b1f6905da868f2976b5a40a5
  | 5, 1 => 0xd9a40a1d769da40a5
  | 6, 0 => 0xdf37d54066da87da40a6db5a1d54e6ce981f5506d9f54f1c46db3b9f5516d9f40d1c46db3a1a40a6da85102846cd540a1c06ce75502806a257d94046ce85512806df3a225506db354f2876a1f5502046
  | 6, 1 => 0xdb45502876d9f6954076da854f2846dad5502846ce86d54006db34d02876da840d2846db37d64076ce881f5516d9540a1c46da755028465502891c4695340a1c4695f5d01c46cec7d54006da87da6106
  | 6, 2 => 0xce77de54f6db37d54476cee7d54406ce77d53806df3a1e54e695538a1c46da84d02846d9f6901c46da869540a6ce96d54006db5a235506db3a1640a6da87154046d9f4d01c46d65750347695a40a1c46
  | 6, 3 => 0xdb3a1544a6db5b5d550699f5501c46d9f54e1c46cdf5901c06db5a1d40d6da869028460367da40750369df6905db57554076db3a5540a6d5d5502476d657534076ca87d54046da87de6906db354e2876
  | 6, 4 => 0xdf37954076cdf5511c06d657553876a257d03046db35102876ce569028765502871026da87da4906d9f5501846cdf5502076da854e2846ce85902806036a1a40a5db35502866cdf5501806db1a1f6906
  | 6, 5 => 0xdf3b5e5506db340d2876ce95502806ce77d03406df3a1e40d6db37da4076d9f5101c4695034a1c46
  | 7, 0 => 0xe33a267d541f6cdf5501c47ce895c55011f5a257da404703399f5501da895f6924047ce895f69005f6ce85502807db37d540a1df6ce77d540a7da87dd55011f8d6895d550795f55028711c0a256902846033ca87d54180d657554076
  | 7, 1 => 0x2899f55011b6a1f5502847033a1f5900180036a1f6905036d6875541b6ce85502847036cdf55019b3a257d74047ce57da40711e585f5501c47036ce87d545b9db3a1540a7ce87d540a01e57d54071017036a1f6901180db3a5f5506
  | 7, 2 => 0xce87de55001c0ce97d54006a2585540405c0ce895a40a6da885f55011c0ce87d54086a257d54040df6cdf7954077db39df79541e895f6902847cf1a257da41f7db37d54077e33a257da41f3a25690284703395f6901db5ce57554077
  | 7, 3 => 0xe2895540a11c0db35502876036ce755029afa257d54047036ce87da4180cdf5501c06ce895f55015c0ce77d54006037ce879541b3a207d540070255502871180ce87d54406a257da40405f5a257554047d73a257da41f3a257da4907
  | 7, 4 => 0xdb1a1f55011f6aa87d5404795f75540711c0ce855028060367d54071180da77d5404602895c55011b3cafa1f5507db5cdf5501df8db3a1540a7cf1a1f55001f6cefa1f5507d657d540711f6a1f7954047aa895540a11f3a267d54047
  | 7, 5 => 0xce896155005f395540a1c47ce87dd55001f1a257da4047ce895f5500df6cf0a1f5507db37d540701f3a687d54007e2895f69011f3a257da40a7036ce87d64180da8550284602895f5d0118095f6901c46db37dd5501df6ce77dd5507
  | 8, 0 => 0x2aa257d54047ce895f5501018038a257d54047000db37d54076000db39df5506e35ce895f550800095f5501c46035ce57d54077036ce87de5507038ce895540a7033be895f5507037db3a1f5507000ce55502876ce895f5502848000ce895f6906035ce895d5507
  | 8, 1 => 0x36ce87dd550703395f5501c4703395f550287702895f7554047000da87d54046036d73a1f5507035a257d54047000db3a1540a6000ce87d54006000a255502846e33a257dd5508036cf1a1f5507038db3a1f5507ce89617d5404803395f7554077031a257d54047
  | 8, 2 => 0x2895f5501017ce895f7554048036ce87d54047000ce899f5506036ce87d540a7039db3a1f5507d73a257d5404802895f5502847000d6895d5506033a255502847036ce87d54007cf1a257d54048ceaa257d54048000a257da4046e33a257d54048e33a257d540a8
  | 8, 3 => 0x33a257da40470289617d54047
  | 9, 0 => 0xce895f75541c0db3a1f550602895f55011b5ce895f5507033a2555029b3c6895f5507e33a257d541c0ce57d54076ce895f55011f3a257d540a7
  | 10, 0 => 0xce895f5506
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaaaaaaaa00aa0055555555555555553333333333333333333333330303030333333333000000000f0f0f0f0f0f0f0f00ff00ff00ff00ff000f000f00ff00ff0000ffff0000ffff0000ffff0000ff0000000f0fffffffff00000000ffffffff00000000fffff0f000000000ff00ff0000000000f0f0f0f00000000000ff00ff
  | 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f000000000f0f00000f0f0f0f0f0f00000f0f000f0ccccccccffffffffccccccccfffffcfcccccccccff00ff00ccccccccfcfcfcfcccccccccccffccffcccccccccccccccccccccccccc00cc00cccccccc00000000c0c0c0c0f0f0f0f0aaaaaaaaaaffaaffaaaaaaaaaaaaaaaa
  | 2 => 0xfffff0f000000000ffffaaaaffffaaffffffaaaaffffaaaaffffaaaaffaaaaaaffffaaaaff00aa00ffff0000ffffffffffff0000ffff00ffffff0000ffff0000ffff0000ff000000fff0fff0ff00ff00ff00ff00ff00ff00fcfcfcfcfff0fff0fcfcfcfcccccccccfafafafafaaafaaaf0f0f0f0fffffffff0f0f0f0f0fff0ff
  | 3 => 0xffffffffffffff00ffffffffffff0000fffffffffff0fff0ffffffffff00ff00fffffffff0f0f0f0ffffffffccccccccffffffff00000000fffffff0ff00ff00fffff0f0fffff0f0fffff0f0ff00f000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2086000880000812ce4026001a0082f3dd60f7e75fffe0ed31bfc96be4bf14cdeae7a79ad32f3cf3ffc8a7f35ab4a3cdeae7a79ad32b3c73dfc8a7f15aa4a3c060a6020ac2280833dfc026411aa0826fbb5bfd9f3ff3f7508a39dff4e9ceed4ed37f2fbdb0f1ff670681fb9c63e7ed4e935b2d9d30f1f7400201db9461c6edff2cc3dbefaf2fcbdd643ef06eac9bf3f32c82d26b8f2e489d643e606a8c9b926fbf5bfddf3ff7f7d8203bd9f6e9defd2d9f59bdd435d7b7c8201b99b6615c7d009718245010d434882003099241541c210c00904005060088201a0022001810000400004000040088200200020010100c93592d9430d1b7400001999461446d
  | 1 => 0x9044a40260c00c08af75c6200b1631129044a40260c00c08af75c6200b1631129040a40220c008082755c420091621020044240040400400aa31c2000312301000402400004000002211c000011220003f9f59fdf53dd7f7cc203fd9bee55f7d3297187c753cd4f78c2037599ee55f5c330c00d0610d06408c203e402a841b1032151858652cd4c38c2037580ea55b5c3e97597df53cd1f74c0037d99ce54f7d32151858652cd0c30c0037580ca54b5c32040050610c00400c00364008840b101200004021080040040024400884030010040000600004008c2006000a0411100cb3df2d9cb0d1bf52ce41bf947b44ef0c229f0818a0001f12ce4036941b40eb
  | 2 => 0x9040a40220c0080827dfc426091621020cf3ff2d9cf0d1bf72dfc1bf957b64ef0cf3bf2c18f0d03f32dfc13f955b64ef0c62bf0818e0001f32dfc036951b60eb0060a60008c0000832dfc026011a20822ddf7dbdd475d7b7eabbdb9fb7737c7d0cd37d2d9470d1b7629bc19f9573646d00d33c241050d034229bc10f9153640c0040240000400000229bc00601122000b16ca4d262cf0e08bffdfe246b9e3912b12c80d0424f0e0098f97e04639c1812b34ca4d261cd0e48af75fe602b963b12b255bc5a65ecd8cb2f55f7780db76b5e9c66bf0a78e00c1fbfffc6369f1f71fbbddffdbff4f5dfbfef75dfb9bf777d7f9cd7fd2ff4f0ddbfef75c7b99f77757f
  | 3 => 0xf3ffbef67bdffe7cbfffff6ffbdfff9ed2f3be663bdaf87c37dfe56fd9dfe78ef36ca6d26bcf2e48bffffe666b9ebb92f36ca6d26bcf2e48bffffe666b9ebb92d264a6426bca2c48bfffe6664b9eb392f275be5a6feef8cb3fdff77e4dbfebded260a6422bca284837dfe466499ea382b16ca4d262cf0e08bffffe266b9e391290d7bc2670d0dc3cafffc72f9b57751e9044a40260c00c08afffc6260b163112
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1723bff85fcc6e0fd0484e66169a49eae0dc4003a01310e02db3b1896964b614448a40a500000300f3ffc881f2409421448800a100000000708b0801700084204088000000000000208300004000840047890ba9171f6085708b39477488ceec0801700699a0b1f12f2680fa8c63a78d080140049120a1b12f2680da8461868d0b2003508e002f0a5d640ef006a809e3032003500e002e0a50400e60068809e22f1243bdc635e736df7cdbd9b6e958f12d1241bdc435c736df7cdb99b26158712c1240bdc035c7368f7cd399b2615011251201b944154606d0585b013200587028124014c02087328f74c2988261101108004004802081300f24809880610001
  | 1 => 0xb876f456e8e09f7a8f74c6b88b773113b076b45268c01e4a805046200b1631129064b44228c018480000042009162102b856f416e0e097728f74c2988b773011b856f406e0e091708f34c09889773011bf77ffffffffffffdf7cffffbfff7bffbf77ffffffffffff8f7cf7ffbfff7bdfb777bffb7fdf7ecfd0587f673f9e7bfebb77ff5effffffff8f74f7fe8fff7bdfbb75ff5efffffdff0f24b7fe8dff6bdfbb75bf5afffffcff0c00377e0dbf6bdeb375bf5a7fdf7ccf000037660d9e6bde9265be423bca38c9000024660d9e238eb876f456e8e09f7a8f74c6b88b7731131f23fffcdfecef3fdf6ccefe96fb49eb1f23bffc5fecef1fd24c4e76969b49eb
  | 2 => 0xd0edbc4239ca18c9208324264916a70effffffffffffffffffffffffffffffffffffffff7ffffffff2dfff7fffdfffffffffbfff7fffffdff2df7f77ff9ffffff7ffbffb7fdf7ecff0db7f677f9efffefddffdbff5ffd7f7fffffb9ffb77fe7dfcdffcaff1ffd1f5afbff19ff977f61df4dffcaf71ffd0f5a29bf10ff957f61cf4dfbcab71df50c5a09b71077916f61cf7febffb6edf5e4ed0d97f257b9e7972f7fe8ff9665f4e0ed0d97f05739c5872bf77ffffffffffffdf7cffffbfff7bffbb75bf5afffffcff0c00377e0dbf6bdebf77bffe7fecff5fd25c4e769f9f79fbbd76f5ffecf5df7edf7cdfb9bb777973b876f456e8e09f7a8f74c6b88b773113
  | 3 => 0xf7ffffff7ffffefff2dbff6fffdffffef6fffeef7bfff8fda29bf56ffddff79efffffffffffffffffffffffffffffffff7ffbffb7fdf7ecff0db7f677f9efffefafffe56fbeabffbaff7e6fecfffb79ffbfdbf5afffffcff2c83377e4dbfefded2edbe423bca38c9208324664d9ea78ef7ffbffb7fdf5ecff0db7f277b9eff7efcfffcfff9ffdfffaffff7bffb77f71ff4ffbcfb79df5ecfa0db77277b16f71e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x508200000028404000000c204000000610000000000058000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x908480000048420000002420c000001210500000090820000004840800000242020000012100000000708300000038414000001c208000000e1020000007080000000284240000014210000000a106
  | 2 => 0x488818000024440800001222020000091100000004808400000240418000011a20c000005410100000288810000014440000000a020c0000050102000002808000000134408000009a2000000016101
  | 3 => 0xc0710100000454404000022820200000d510100000688848000034442000001a220c00000d1102000006888000000340418000012a2020000094101000004888400000244418000012220a0000091104
  | 4 => 0x1c281010000e140800000700c40000028d520100014689040000a34481800050a84020002850206000140b1008000a048820000502440c000281220100014071030000634480800031224040001812202
  | 5 => 0x242a1008001214480000090a040c0004850202000242810000012134808000909a400000480e206000240710100012038800000900c40000038912020001c489000000e24081800070a24000003850206
  | 6 => 0x306a90080016450804000b1aa40200058d12080002c4a10080016244808000b12240000058542010002c0910080015048818000a82440000048d520100024689000001224480800091224000004890206
  | 7 => 0xaa0910000054244808002a1224000015012202000a8091000005124480800289224000014450202000a22810000051048808002881c40400134912020009a489000001a354804000d12a4020006894201
  | 8 => 0x122481040009124081800488a04040024450200001220910400091048818004881c40c00244062000011a0910300059058804002c1aa4020015491202000aa4890000055048820002a82440c0015412202
  | 9 => 0x1a028103000d0048818004ca2a4020026514201001326a90080099058804004c02c40200254d12080012a4a10080095140808004a8a040000254162010012a0910300094048820004a02440c0025012202
  | 10 => 0x1aa48900000d5240820006a8a84020035412206001aa09101000d5048800006a1224040035091200001a809101000d124482000689224040034491200001a209104000d104881800688244040034406200
  | 11 => 0xc824031800015924080400ac81c4020056006201002326a90080119250804008c82c40200460d5201002300b10080114234818008a09a404004504d200001b24a100800d8058804006a9284020035491202
  | 12 => 0x2c1aa09181160d5048c003c8c1aa6021e354543010e8346a98086895140c08344a8a06001a2440e3020d1220718006891018c08344880c60019150123000c82c4898106416244c003209122600190480e300
  | 13 => 0x4c8a00918026450038c09322801c60098354123064c0240718126012018c08ba4c02c6025d068d53012e82c6a98097416048c04ba0b01460259250123062c8246898416412340c18b20901c60c590480a306
  | 14 => 0xac09a489805600e244c0ab0071226011d068d53016e02c09180b7016028c05b20b122604d9058913006c1220918136091048c01b04880c604d8244063004e2320b180a6514134c09328a09a6009914012302
  | 15 => 0xce0246a980e7006354c0738011aa6035d03812301ae81c05180d7006354c06b8030246035c0180a301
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 5 => 25
  | 6 => 351
  | 7 => 1102
  | 8 => 505
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc0f3257fa2c1795f9c833abf918a38ceacd40fee7d20421c99ee614b8c990f1ac999e3ca59f7bd494ca26b1889a33fc883650125368d3ad4e1f591b4c495f4a45d5add8451c6f9036ccd7912257860f21d64398211d05501e2b81d512cd6d5112698967
  | 6, 0 => 0x2fb09e102e6972a72d0021542b6861c32b3eaee92b37358029541abe28f036d428e637a92840a6b527390ca526def00224e931df249dde45235ad4e3234e459b22e1088d21f8c3e21f6ef8a71f386f0e1f380cb11f2be76c1e1356c61d2794d31d22c90c1c91bdd51ae554351a1e8ec119f5442717b15448172f574316fa074a16d7b42116a1789a168a94bb15db5a77153de22c1532e54814a2a45e12eb5e801147cc31100478820ee187360d32ad030c96a48d0c47dc230c16afe00bfb2a58098f0dc308f5bfd708b97f3207d9fd2407926952073f44a906de02a206db60bf063f71bb049b687d04742fda036db486029b3eb602458db6002a1135001d0579
  | 6, 1 => 0x59e1720658db30c858bcfd23577aa630571d3b9054c37c595317e18b523e30b052385c79522c2f2950a93eb7507da659500c89df4fdc2ed34f2be3f74ed0ed594e3d60204e244a6d4d5384fe4c8223bd4b2f78054b2508174ad002bf4acb941b4a23a4084841b15547bde1614460a5a64401e62b41ef666640e13c2640dc5bed407135d63fc50db43f7c429e3f6fb3563f185eb43f0bcf6c3ed0c4483e725f563e68ce953dc87bbd3ce6c8863c2d8a3e3c086d8439e4fa5d37d098f037b241c7363f843635e675d235a8752135972087358a913f34bd92e333f20826331dd15032fd5b1e32c00e70327e4e3f30c4121930c1279b30602e2f304b9b6e2ffa9498
  | 6, 2 => 0x825b8c1e81d98f1981cf5ffa80f7171f7fbee81c7f9d7fd67e797f947e77b6b47dc317327d475c447bd17aeb7ba79ab17aae64017a658eae7a05332c79e3762279b543d2799353ac78c61fee76483a10762b996975926239759176027495ecd974887548741a7000740bf41f72aea98e71cdab9e71af4b6f7107cbdc706bf7c070000daf6f64937a6f2ee2456efcb4736ef0fea76e6dab2869a513f869904ec969821e2e6954bcb968b8982867863c0466e50db36621c7056406658a637bacde63705136636f1d9660e632c6602cf47e5ef79c135ef4ae3e5ebe6f615e5c21de5e26d6a45dda24d95d7640ef5d71e5f15b37765d5b3488fb5afaa1155a77839d
  | 6, 3 => 0xb7a047d4b4c87f1ab38149ffb249cf42b163ff4eb02cebc4afdbf148afc907daaf40b37aadfbbe60ad0b52e7ab781e14a96ba863a8cacab7a87b0e90a7d0bc1fa7a85751a6e5eb3fa6b86a63a647c9ada4865752a43fc566a432b52ca275df74a23f4d28a1de0e78a1dd53c5a0ac1e829f7be50c9f00cbb39d92bdec9c33cacc9b6f36d29aec82239ab5f88a9a5dd0fb9990e042984ff56298413bbd970ca1b396d8340d9623187f9515cd05940b7e099363fdba92ace0bf9297409e90ca52a79077184e8ee0b7288e2abc178d8f1b4a8ca1da528c14dfd689e99ac988c1f73f88b0367f88142e098778b3d4857091e78561d4e084b7539f834417808290d6d6
  | 6, 4 => 0xee3754aced2cd4ebecc22412ebe9813ceb678437eb1dd6eeeb0e8ebbeae21cf6ea7a3defea194483ea0519dde8a60864e691c71be4af6b02e3262504e2de9862e2c7fc6fe281c87be1336bcfe016f616db9fb214db2b7602db1bd43ada7237bad957ae55d94659e1d9106e72d80b22b7d6b21277d6aea5add669bcc0d55efb82d45ea557d42c5604d2e9e564d03e159ed0352fa3cfa211b3ce05825ccc63a3b5cc229fbbcc2141bbcb081656caa4326cca81cd5ac9a11586c5dcbe05c5a12d84c575e1fec5505cc2c1d71bc1c17cff1ec0b000c2bf3bed61becec00dbdf8e3ffbd6fc834bbea2175bae3eb25ba0d07c3b9653685b8a34b8ab8747eaab83bc209
  | 6, 5 => 0xfe4c88e9fe0e6052fdf84424fdf83111fde61263fd870524fd5a2292fd571895fd4ce976fd21c89cfcfa99aefc0a8cf7fb3c7198fb38a271fb0dc66ffab4525bfaae0fedfaa9e285fa13ec86f8c4e5c0f852928cf80ff50df7d981aaf76f8d83f28b2a7bf26fa829f204ec9cf0a0ca5ff03cf966ef078096ee3817a4
  | 7, 0 => 0xf0f54fe0f0bff150e61175a0e5684bd0dffae9a0ded8fec0dbbbcde0d0c54ec0cf85eba0ce4df140c8bf6790c2fb1140b8161930b70e1e80b6ee8fc0b1543f80b0b71380b0b05120ae82a630ab1600e0ab126a70a6e571a0a1c88f409baeccb097f42550961bc49095537f9093db6800939ca23090ca4c60895d519088ec9d50883b66b08485be907c6446507b641fb07983db6074e33b2073325e0071ebcc606f34a7f06d1977a06d133fa06b7bd3b066f337305da15a005ab6a770560aa720533fba604fa6d9d04d064d10405c08203dc30aa02d3c23002463e47021bff8a015f4010012d94cb0122554d0119c7de00bcc88900a599b000489aef00008309
  | 7, 1 => 0x19f66a1f19d6e25419be1f8819a5d4da198da481197692e6196c97d4195e4838195b093719570811191c880718f4e10a18c0fcbb186b8f5c186b5e8c181b6ec817b15448178afa521783d36c172f574316fc749216ddbd621682538b15e149c415c5698315613a26155737d014b703441484e41f143162c81410a8211407586c14025c6513fda56313e000e713cd7ede139e787b1357233a1347f58c1345c7c51335d6de12767dc31231c29f1194d57e11932b7910a1b9c3107e292e107c41a7105d8aea10391595101cf31010185dbd0ff9a7000fe61c190fd8b3870fd1f8630fb89c5c0fac8e100fa5885c0f9f8c4e0f8285440f66eb650f4449ac0f27162b
  | 7, 2 => 0x2a4d834f2a35c9982a335b0a2a260c4a29d1e5ae293c0fd52920d6ee28b9c5e428874da72876500d282ec36b28108f7127b3aca827a28a29263a34c825ecd701259918d0254920962543845224e01f0f24bc32c9248902c724216c99241eb847241068ab24097eca23f8980c23c774a923ac84c12353dcf522e4e37422a3e2152267088321677a51213473fe210940e420936a37205964222038724820135a991fc8cd881f76f96f1ef21b201ec8cee61ea89fbe1e89f0251e55f5b71e27fa6a1e16eee61e0b09831e0943ad1d5b97f41c54d8141c0377111adb9ef91acf13831ac4e12f1a6b2f991a6abccf1a190bd81a0fa1861a0a201f1a06d8e51a0397ba
  | 7, 3 => 0x398636d13921e01d38d197fd38880484387cf5323830cd083824209a3801c6a537ffa65537e1825b37ceb1fe3620a030361f349f350939373502d30834b3dda734903ea83465f32b3457b942341c5d5033b8069c3389510b336938d93326806b32e8861632e0e3de32c2afe432b97fb3327cfff4327079fb3254aa9c31f3ad76313a96b53123b95530f18c7d30c2219f307c5741302c87ea302a0ae32ffb41092f6e533c2f3364f52ee6a86c2e65c3952e28a2bd2e1f778a2dd5e4112dba570b2d9703e72d7eac952d7c8d392d20474d2d20343a2d0e158c2c74ec9f2c229cd72be503562b6d142c2b3290202b18b8892ad101ba2a8f35402a6474c12a5af2ea
  | 7, 4 => 0x492a2f2d49223820489e7dbe489636af480fd2eb47cd22e34730886946d9577146ade2ed45eb319d45a4de7d45a249ec459ded53458c1b084566e4914557a4644515936d44c798e4437f917b43486f2d433ecd3342f9159c42c78bf9426dd93442581b1b41e0677f40fbfef940e06b1a40d2c0a340cde63e403673d0401e39ef3f73c4e33f65fe1a3f36e8fe3f1be5e23f19f54a3f18139e3ed3818e3ece7dc33eb53c103e6a270f3e3a9aca3e2a98cc3e24e9a83e1a70753e098a5f3e066e433dac6b2d3d75fd263d5db2783d1bf2473d084ce73ca5cde93c90f9c23c7bdb083c0e328d3bfbc27a3bed95723b6fdf4c3adc2b563a8927f03a6372fa3a4c4989
  | 7, 5 => 0x5ab8a9c85a1effc558a6bc715874c9ef584265bd582f51bd5813abce57db40a857b0df8c573f27d257378c3856e04e1e56cdf0e3569f4fe1566c768055c3e1f0556da6c7555e5e3654b6e70b5478803b5472b1b953dc75bd536d4d26535d66b752bc8da352a9d6ab5244b62c52444baf52368d0152090bb652083abf51da055351d54e5151ae9cdc5198072c50f73d0950f4e59f50c2086850500dc64f29c5d04f028d144ee5520b4e53ea954e2ff7f04e10be834dbce0e94d7d314a4ca9aba14c2e2dab4c0ca2c24c0485f24c00beeb4bfa84144b58bf4f4b0f0b5f4aac3dc34a810e024a5567234a4801a34a1e47444a04c69849e909714950e349494691ea
  | 7, 6 => 0x6a5c4cc26a167a2969f143b269bc1caa69b2963f69930a4569904ec969821e2e693e0e7b692befcd68ff83c268ddca6368d5957768a39178689eda76683fad8e6833007267f8c41b67796d5c66f87fdc66f8385566e7824266824f026653a3d96640f86d6624dedd656aca3b655c4e5a6506e651650131ff64a8dd9c647c12756392cf0562d6318562b7c7fd62adb27b628d611b6245d47962284e6d62005c4761e8119961a6516860d357356061a65e5fe54eea5faa2c4f5f79b28e5f670a5b5f6459b65f3f94835f2aa0ae5ee0e9d25ea7c8325e0f872a5dda24d95d068fe35c876ec45c8048ac5c4617e25b996a2d5b947f925b32862f5b3254e55b1b4a61
  | 7, 7 => 0x789e7b0c7890e6f7785ddb12783d8b9377dfd53c77496a0976ef8cf676c0ec2276bbf7e376b5dcd0769d4e1476883f0f765fad72765d08387603aaa77571a8db7529db2574abd54f748589497480d24774730a6574391d8f743129e873ff5c9c72bc21e4725cc5e472428908722f623071fe46de71ebea7c71da6b0e71196b4970f57a3e70edda1170b88ccc70a843f57089f627704a65907049c43b6ff5e9676f02ea3a6eb17b956eab821e6ea95dc96e47cf636ded31a56dd1c0936dc77a586d8851f86d72199c6d69e8706d4fc38e6d1832df6c3d6c836c0ecbaf6c07daa16bee9c076bcc8d236bad69396b9ca6a46b373abd6ad5748f6acfec736a75398c
  | 7, 8 => 0x87c5705387a82a1f875ab4c6874a584a869037a486453eb985a4cbd18592c1908574e55285646c2b8544060d848ff2d1845d48c0842ef3e78421ed8983e79ad983b31a7d8383b6ef8363c3f6831991368315c73282b0af5c82771924823546b781d98f1981a5d1ce8180580881573a698128f3f380d4802180d3e7548092bff0805199b48023c94e7fa56e0e7f9559f07f8349fe7f7ae9a97f68cafb7f348d087f2619507f1dbf9e7eb814087e1ad5ed7dc7732a7d5f803b7cf70da37c9e0aef7c907f077c85f1297c63806a7bde17317bab75987b1dd25f7af000fe7a5716df7a451b037a05332c79f805e879c53e60795921fc78f859d878df892078ba1d81
  | 7, 9 => 0x92dc81ee92ace0bf9279fe0e927790c692646ea3923619c091fc78bd91ecb7d991e1923691b813ea91b41eab919894d3916055219144f6149063d3a49056ec44902705c5900e35ef9003d8178ff3586c8fdfe3ad8fc321db8facd3798fa4fd5f8f5d8a638f333a9d8ed8dd848ecc8e8d8ec7b0ec8e5910f58e4b49138e3d634f8e26e5f78e15e4698dcbb1a98dc015218d9ebf6c8d8425078d2939978ccad26d8cc555ad8ca2fbb88c03c8b18bd8ba188bd6858c8bad0fef8b793b1c8b69ff958b55b5f88afd03ee8addff2e8a3c37ca8a22a43e89eaf3ab89dcda8889d839c38991e559896a347b8952d79488cd9d7788b5cdd9888486d18869664f885bca2d
  | 7, 10 => 0xa0c6aa12a0855b69a03eb38f9fc155999fa831809eb1c3c19eab00239e9323839e92180a9e5b38219e1e36889e05ebda9dd97e959d3bb55d9d1c0c8f9d168f169cee05e09ce503cd9c663f1e9c33cacc9c0945a09c029e899bf716879ba147599b4657049b0132a19ac056629a9204209a5328f8997eaf00995097ba9937be1a9914e039990ffb6b990b316899016ebb98fd698698f5fe4c9889b7f19849c5b89781008d9747c874964c72dd9607d66b95e90b6d95decefc95d908dc95d6b18d95a3f28195780f709572cda3950f3526950b2dfd94f6110d94ed445194d4c4b1949a118394603ffe93d56e6b93a98caf9391cb82934ff48a92fb6e8992ddd806
  | 7, 11 => 0xad2a5befad1dd3c2ad13837cacf3c570acebc603acd6670dacb82031ac40f81cac36232cabf9e0bdabe05ce5ab53ab32ab1e96f3ab0171e0aacf9ddaaa9d1b2caa98e9bcaa82d705aa6f4d85a9744f92a95d2096a930a090a90b794ba8a72a10a89dd0c9a88bf54ea87daad0a85ec4d6a8434626a82ed5cca7f0bf8ea7ee2317a7e70519a7a02653a76b4f4da6d7c214a6b4befca6b0199ca697cd48a67b3a66a6768364a5c4070ca5b35314a596fabaa5948afea54714f0a5048c1aa463c125a4374f60a3b38f2ea3b07871a3427329a333f748a31a0fd1a2e4d968a29ebe27a251d24ba24ca910a241a4fda1b8a95ea18ed7a9a1605fa0a14a8c27a0fe9350
  | 7, 12 => 0xbf1f539ebecbbfe5beab9042be1a8f32bc885194bc821cd9bc1d1430bbf07120bb6e43abba5eb004ba32c58cba0740abb9d61bcdb985498cb9238bb6b8d24840b8997bc3b88ffe7db82ebfcdb7c5a3efb7a8f6efb7314176b6ff8fcbb6ef2da1b6a0b6fdb6358400b5e1844eb5b77e2ab5a62fd9b4989510b48dd4dbb46b6fb3b45fa2a1b442c708b4267005b3f91853b3691ef0b3686ebfb34d471eb2b9b9e5b299699db27d87b3b27d5cfdb23ccd8fb1b4e3bcb1a7c4f6b18896bbb1838f47b16793c4b165918ab128a3d7b0f50982b0dcbed4b0b39c0bb07b70a6b0701990b03b1c5fafec201eafd5efccaf552038aede2913aec582ffaec114e0ae7c8ff5
  | 7, 13 => 0xd0259f77cfd421abcfb93b24cf0d3626cedefb63ced7dda7cea9523cce43ae61cdfeaeb3cd2585ccccffafb3cca69450cc91f893cc3ce3decb8e5836cb7d8f0bcb76685acb622135cb00e285cafe3d4bcac9aed0cabe2c2bca546425c9d17411c9bc0c62c97de058c95db0b5c8ba62e1c78a2c3ec7780d90c75e4d5ec72a8082c6da919fc68c94dbc5e971fbc5c58b1fc5a16398c5825014c57fd30dc5505cc2c532c1fdc49fc19cc45b15b3c3e5b604c3bf3ad1c313423bc2e0e040c29ce6f9c27483e6c22ee1b1c1bf43c7c18d7171c18ac36bc1438dfbc0e46e0dc0b000c2c0a7fd53c0947713c02871dec0178e5dbfc70d9dbfb0bb14bf851e63bf33a12b
  | 7, 14 => 0xe08c0277e02abc3bdfd191d5de53bb01de49630fddde2f58dddd946cdd23dae4dc335610dbff3966dbf4b8b4dbc4d098db8537eadb4f76b4db3dab48daf3b57ddab95c9ddaa0213dda894ae3da803c01da6b5b97da1a51bad9e0ee8ed9b66dd0d95bb36bd957ae55d8f5ced4d84578c6d7f2cde0d770178fd7441906d73f0427d6e7a459d6c72cb0d6c6c233d6baf7edd698d3ddd62888cdd60dee68d5a576d8d57fac65d5740219d51f7162d5068498d43a869fd3ae5a7bd3850398d32730a4d2d79b92d2cbc550d24b7a5fd1d1aeebd1c7e360d1a4f94bd19de29dd18f4277d16ca0bed1345627d130e37ad0eb3043d0d31777d0b92cb0d09d5641d031f380
  | 7, 15 => 0xee12c54dedebcf4cedc45974edc3c90ced5fa32aecf958ccec7303baec4cabf8eb7e1f2aeb584f55eb222eefeac36ef1eaafa4b9eaa75561eaa5f6f1ea290b9aea26e745ea194483ea07a739e9cae13be9c558dfe9ae33dfe983a883e94503d4e92b5420e8cd4d0ae8ca6a3be8b32ee1e8904fcbe881f5cbe85a7ff3e77177a8e6ed781be6e489dbe6b4c439e6aac4f1e67ed2fee65553bee626c786e5ff52e7e5fc498be5f2c308e5a5d5f0e56ecd2ee5637c48e542f83be539a626e5325c74e529538ce4af6b02e4a63fcce4966ad9e46f7636e432afe0e3fc2912e3b089eee36ea3a8e32d7cebe32a3eb6e2a94d28e22458ace2223802e1b65364e199c4cc
  | 7, 16 => 0xfcaa14ddfc8bca0cfc52099dfc10496cfb88fb78fb3e6e67fb3af9c0fb2332fefb1fc498fa48d886fa2fd5f9f9c44b15f9ac51a9f9a9d083f97e2408f94ab239f92e4bd3f8d17508f8c4e5c0f875e97ff848f742f821a1bdf6fb34a4f6df3c68f68e4a3df667a76bf657570af644b462f63bfaf0f60b2de0f5e05daef59d2898f5987a05f582bca8f5758f64f570c200f4fa5cf0f4c930adf41c0488f3f82decf3654f54f33a2cc7f334163ef30ca066f3055233f2f28de3f2543717f25261f5f20da6d0f1077431f0b66f51f0a4ef4bf09b91cef08a5125f071128bf04f03a7efa703a7ef7db586ef618b75ef488b4ceee4ba75eee4a762eed288b4ee352a56
  | 7, 17 => 0xffff0634ffb86463ff86098aff41cc8aff3d1588ff04cf00fe971ab2fe7e7e7afe554becfe24198cfe19bbfafe0e6052fd571895fcf45722
  | 8, 0 => 0x19959b0d194eea6e1917953718ed5c0818b98c20186b8f5c1867ad14180f157b18097fbf180356601780280517416487172f574316c885cc167ebc1d147ef837147be17a14755aa7147387c8140ddc32133606d9131d3b5412d88d1712b53745126ac74e11c9fc5911b6e00f10dfc44d109989db108cbea210739a890f1c517e0ecd7e060e9187990de1f81f0db3a33c0d359d660d31a8270cd4669f0cd29d6b0cc27f900c5bdf350c11c00d0bedd9ed0b8bbf6b0b5d6d290a9f6c030a4a180909d69a7109c8d28f0907828d07f0d02407852a5a07540f0806d33f7406940e5505a02dba0402104d03e572760342f9cf02c7e1c601737d880122554d00f26ece
  | 8, 1 => 0x3a9cdd1a3a4a87f93a4949613a2919be392a12193889bf7237a8b67b36aa157736209e1535e8537e35db239333dbc03533ac494933833edf31b30d7c315f0dca313507a630797d6f3069bd2d30161e8c2ee5f83b2dbb214e2b7a0cc62b5379482b384c952ad2a9b42a5066c52a430c7b29e93d17293de18528a5bcb428910cf8268e2ccc2563fe19250036df24f1d90e24923197236bac932238b79e2232fccd21f8c3e221f40ce021d460ea21a9023c2085ba6f1feb40ca1f2e01ed1ebffca51eb180c41eaec2be1dbf2e791da0f8bb1d43fbd41d291e511d22f2e51d0c61251cc1ea541c3bd1d81c1a73291c02e4e51b9b06e31ad3e37a1a6beff41a28899f
  | 8, 2 => 0x59428c4e567ab1f456713ef9563a363755fdc57d55b00d5b555e780a552f3dc75514da2a5370575c52eda10b52652dd5509cfade4fed6a864fc5f4ae4f4e6d214f2be3f74def43ed4d1b6c194cfebf194cae6cf64c50a0f34c1adfbd4be20cd84bba97004b8b4c2a4b43cfa04b36c4a04b0d465449c137dd497c382f490e14d748be36e948a30f48480f820f479295b946f3f1d646d95771467e6c01465f78f845d1eda1452bb7f644ea4890436b49e542ed440f42a809fe42694ba641e4c453414c634940fd5c89409e34a43ff1a89f3fd89f2f3eca17bc3d41059b3d3ccd433d0bb5b13d084ce73cc117773c8ae61d3c2d8a3e3c05e1c63bcc4b8e3b9517d9
  | 8, 3 => 0x7e2a903d7dd7bdf57dc3c7c37db0481d7c3a52057b9abeb87b7c8fb07af98ef17ac297f57a98c0657a05332c79fc07f679373824779b444e76b73a4775b7bbb0759045d8745985b373be14ec73a4843a739f2b39735a86ea7278be2071e530e771801e44700149d46ff5e9676fef2b266f653f376f36b6b86e3ca8b56d42739e6d16df326cd46e566bf5ec266bee9c076be3cd786afb3f026a314b0769904ec969415288690b818467af13ba6716b4736640f86d64a8dd9c6430b85d63ff7f4763d8096f63716914630363cc61fc5c7a61d2dd3a60c081b7604bbc7e602cf47e6013f4555fecffb25eec2d245c5597f65c0fa18f5b919bb95a9a3362595bb8d4
  | 8, 4 => 0x9b237b579b0132a19a80d3c49a02cdee97b3be839790a9e0977c745d97181da99629213695cb9afe95b97c50958aec4595546bd094ea215094dbd1b49492ddb294213f909406f9df93a06ffc936f842492e1305c92ace0bf923c767591ffdd07917f8e97915ed3409150519690dec3a290c13cd3909436918ed4acb68ea1b5b78e5c135a8e349d828e3118c78dbf9f568d29a2818c27a7848b9a7c8c8b3625d88b1d15ca8ae474e18ac1d3288a89889189941c668889de6888626890881c49d6877f470c86ac8c4884fccbd184d2c17584d0ab2d84b7539f84135e9584013fe7824f20f6824ebd76816c4ed88128f3f380b185228077f719804dee4d7fbb0c1d
  | 8, 5 => 0xba11faf3b96ac126b940c30cb93140c9b8db3bf4b806c79fb7f96484b7794bf6b5e0fc76b535655eb399a266b35f0bd7b1f1f8aeb19e29acb0316723afe37ca7af99e6ccaf8e44b8af359018ae9fb3e9ae6ff2a8ae5dd3faad7136f2acd99b96acab5189aba7945fab858806ab75d046a99d0106a9536d8da8fc3611a8aceb64a89dbdb6a88b9f08a6ea9da8a64e8b36a5c5513da5b35314a5938a8ba54f6f2aa4c92733a451de4ea404d723a3d3d878a3ac4ce7a38e18eda32013a5a184c90da0c6aa12a0bdc985a08ce91fa0643912a05927dda039bc459e626cf09df24a1a9deb9d439de491ff9dd97e959cee05e09c4dfd449c26fc249b87d20b9b2fddca
  | 8, 6 => 0xda5e734ed9f67adfd99ad6ebd992242bd963f390d7fdd228d7c3a15ed749a837d69e5019d676da41d6363344d5be2d13d58f793dd42445edd3f99519d3bfef39d35f5289d358ca24d304bc80d2cbc550d2b37aa2d271ba71d20f18d0d0ab1f49d09be3c2cff609b7cedaf033ce63f497ce276027cd869532cd578ecfcd52d7cdcccd458fcca5cfb7ca965058ca93785dca5896e9c9ad816cc98e47ffc972257ac90dcec6c8fabac6c8bac5fac87c4895c7fd48dcc7abb727c629c73fc5825014c4c41b66c3753fb4c3101f35c2d474bfc1522335c11b76cfc0edcc81c088584ac026c9e4bfb0bb14be769f18be2c3e52bd880469bb553d6fbb32f41dbab4727a
  | 8, 7 => 0xfffdfc59ff652815fee14d72fdf4a2a0fcd4c3e5fc4e4806fabb6945fab21684faa3a2ccfa359d84f8037aa5f7af6be0f7a272fef779aaaaf75ba0adf6b22f67f6b00b97f6a010b9f5b49804f542c7dcf4ed8e48f42e45c1f3f2f90df3c7c4c5f36e4cfcf2084b3af1dd36eef0ef3257f0715766edacebaceda087bded6973f8ece124ddeccf062fec361648eb1c83beeacf38b1e9f6ba3be95ac8b5e7baf5ffe78c552be72b167be6c3db03e6918e0be62388c3e337d007e286305de2760958e2182b15e183f5d5df0b1436de53bb01de355179dd659b15db27b5cbdae1e332dabcacbb
  | 9, 0 => 0xf9554771f92dd199f61649e1f582bca8eab44034c708d5a6c68acfd0c43bc065c0a94172bde6d522ba47a138b749d50ab40748eeb158ad0fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e44efaef6448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xd3d1d20b0bd3dad041dbd154a9d3d72fdada480adbdbd0509f
  | 6, 0 => 0xbe457d745a3589edf0b69c325c2e9ecc1856662c50bd0c5c16944c1e686b2a307cec6036aede9aee7cfd0acd4816cd18192c1caa758d59e30079631150ac1e4
  | 6, 1 => 0x7ce14731bfc68fe206f1c90ad1d86fdccf1b45e9ae300bae82e607e543f2c231f7e7c8640bb8c2e80be3575f3b58c4540bc0e5c3cb6790c00ac181c8070b4bd0
  | 6, 2 => 0xd5eac115c1c154e40a6d07c1ed07680be8c7c193f088d16ad3c1d00b0b0be90ad4d13181812fee01bddd4b0adc15dec66c4c4049d990c3d672eb9ee881bf82d3
  | 6, 3 => 0xc0458181c0f4f636e90bc1d05dc1dfac3bd74b66c10ac2c1dee0170b1c0bc58662cbf20ad0e641ceed072facd0b2c181e20bee4007a75303ecd4d1626cadc3a3
  | 6, 4 => 0x780be70adcacddd1d8cc07c30f400ad6318e07e0bf90ee90ebe1e8d1bf57e97c81f3e5c9c3b3c8ee259e17360bca10820790f5c357c21be93160166697c190c4
  | 6, 5 => 0x3bcd81c1d3ef66eac14bd3d0c1c7d31b40d3d13c16e8c7e5c846c6c1411031
  | 7, 0 => 0x325cab3f696c77623a623081bc05536c1da82c6c537877575681559c620d5510461e4d3046785878965645653055461d18a11e1c8e541e2a518e707a563a067d
  | 7, 1 => 0x418a8d8c935759561d3d58aa69b71f1286b011b21b8e1e551e630504ae537788543f91a8a95588934b3a08117c69783a4b43573a4b2c1b7a56a53f603a604056
  | 7, 2 => 0x95a37869a3334381608d578b2a5e04811d1c0675559b787353829562a83a1a881d573a148895afa46104772b17832caf813088960b1e4d5427a9532a0a58a84e
  | 7, 3 => 0x6a6941547c88a94103612e403a8005566a184d40556a24556954a66aa9b0791e0a652ebe1f051c3188078115044057402e55071d61a361a33a1e451b55b46112
  | 7, 4 => 0x7882051f881577207a8e083a554d4078417f176a2c586904652bb54d41813a3191535e1a7b2c0b416588318002824513654055450e3b31873a76431d31784004
  | 7, 5 => 0x5677624d6141115b616a4f4165b02ab01b2e315a7e147546136262813f614e62406a6a04510b88331a3b0b564584408e4065041d8284821a9681811d1c796561
  | 7, 6 => 0x305362a2a82e01bd778f1115a9543fa965aa8e453041778f99105343a81ab3b0841f76438c568162611d4d78781b81965696741a034b5878411d1b429606771c
  | 7, 7 => 0x1e744304439130540c7c65ac62a969a18181a5420c051a77b56584553f1e0d3065536206a811a8b283048181654d0a873b117aac071b57659a042b4d65050794
  | 7, 8 => 0x56166a1e2c551b2e56772c6c060a695344a8556b11585765457d811d4465118111a5517d0595ae584643557b1169933aae5880181aa0837533680b45b47e833a
  | 7, 9 => 0x18b204535a583aab14581a3a81761a3053401a1c5ba8056991317c5e78a118577788b1303f67541ea941ac08577d778f1ea91e951e07044b3b8843696c1d3f96
  | 7, 10 => 0x7145ac8da48e55af0a7a78776e071374b7142e863f1e7a952c67418c077900087e15a5592c58aa4e0816553a30936a533a6aa85c9363883a17771e568a454f1a
  | 7, 11 => 0x843b555415780a7360096a15079661953a3f8155888f0b5472821492a91b7b61883a433f3a45436240736417334a96958173a36145041d693a1e57a4590b2b88
  | 7, 12 => 0xa25e1c887f0a3e040b3a6531881c896910757688557e8d36584557456562690d3895880681554a42167869402c78b647301e41b5b40b84af1915401c69618e1d
  | 7, 13 => 0xab0b1a548381a91a61a20541a14c794d405462a93a4d1bbb6579319665826a4565827e813a9d1c817f825718a8967a823165618e47580d57111d2d1eb6b97b84
  | 7, 14 => 0x561b31ba3f1e2a066189af3b8d7457188e450b1e2e5440a904172e31615ba5561b62814d05416da005311c300e611a077768656a52a861523f4f87045cac5a31
  | 7, 15 => 0x206a6a1b3a4d652e1104429952456981816a7451652e1a291bac1a1e3a404016774d6581621a4d2ca5352c2e0745393a8e404356458c81651d2e0a1d988c8330
  | 7, 16 => 0x113f6581a0556a316595a4b4810b6283816a3c303f578a6513766a3f1aae4d9593283041861e1e8e3a1d4141b0950a16952e781805659a1b4d63415307a83607
  | 7, 17 => 0x56774d62406934580875413a1069
  | 8, 0 => 0x391d391818080d09230c08221d3719211e041718380818080d0c32212624370c102922171702372a273300260d23292638000c29181408390806391308180413
  | 8, 1 => 0x391a26052a1d11260d241d27271a1014100d322e0c32180d1d05092c0c231d0c221a2b0c232c1a042e0d180c322a3a2c100d142927052921221a051018210d0c
  | 8, 2 => 0x230c000208240d041d2c2304052222232c062c1829242238381d10021d022c2a1839381a0d202e2a041a2332321018052205261a1418382c270e1705141d1a08
  | 8, 3 => 0x1a1a081a13051304211d1a1732103727270d26211404322718211d08241a291e081837050837390104080c270404080d0d110c2e0210180d131006372a2a2908
  | 8, 4 => 0x211e10100c183837042633223221131a0d32042e33062108380c1d3705180c1d2424370c392114132a2a0d24272e2e371026130c102e0c1113101d1100380824
  | 8, 5 => 0x180422230c2629270d38222c260d13000d380c04232b09082a052b100d140c182c3a080c183a243a211d2a1d14332618053726231a0c021a18061e1e381d2218
  | 8, 6 => 0x2242123270604211a1a1333372e242c1d23381a181d04232b2211292e2c2e0d0d0d23263913101a180d10181a0d02052c1a1a18270c261d1809170d37270426
  | 8, 7 => 0x9260c14061d2917110c17240c220018391e1e101d322a1e38242e38390c0c080c112e1021111804141a370821230810371a2709272c04131a
  | 9, 0 => 0x20206020206060002000002060606020008000006010202000200020000000000080608
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 1 => checkCutEntry dom_162 roots_162 10 s ws hint
  | 2 => checkCutEntry dom_278 roots_278 9 s ws hint
  | 3 => checkCutEntry dom_374 roots_374 6 s ws hint
  | 4 => checkCutEntry dom_433 roots_433 7 s ws hint
  | 5 => checkCutEntry dom_478 roots_478 7 s ws hint
  | 6 => checkCutEntry dom_525 roots_525 9 s ws hint
  | 7 => checkCutEntry dom_528 roots_528 6 s ws hint
  | 8 => checkCutEntry dom_548 roots_548 8 s ws hint
  | 9 => checkCutEntry dom_550 roots_550 7 s ws hint
  | 10 => checkCutEntry dom_555 roots_555 5 s ws hint
  | 11 => checkCutEntry dom_558 roots_558 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_559 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_162 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_278 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_374 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_433 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_478 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_525 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_528 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_548 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_550 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_555 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_558 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_559 goalM u ys) : RunD dom_559 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_559 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 0 = true)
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 88 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 88 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 96 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 50 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 48 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 50 → Z 8 i = true := (range_split z8_0 (range_split z8_24 z8_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 10 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_559.map (· &&& dom_559)).sublists.all
  (rootCheck dom_559 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_559 roots_559 goal_559 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_559

theorem low_559 : Lower dom_559 roots_559 goal_559 11 := S_559.noCircuit

def target (x : Fin 6 → Bool) : Bool := (14829659269991803632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_559.testBit r.val = true →
    roots_559.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_559.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_559, Avail mask256 roots_559 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_559 hfan 0 roots_559 roots_559 rfl hsup0
  set out := (execN C.gates roots_559).getD C.output 0
  have hout : out &&& dom_559 = goal_559 &&& dom_559 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_559.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_559 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_559 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_559).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_559)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_559).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_559 &&& mask256 = dom_559 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_559 = goal_559 &&& dom_559 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_559, hd63, hout]
  have hncT : ¬ IsConst dom_559 goal_559 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_559 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_559 roots_559 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_559, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_559 roots_559 0 roots_559 from rfl) hwsD
  have hL := low_559 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126983__k11_aux

theorem PEqualNP.Outside.V_meta_126983__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829659269991803632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829659269991803632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126983__k11_aux.upper, PEqualNP.Outside.V_meta_126983__k11_aux.lower⟩
