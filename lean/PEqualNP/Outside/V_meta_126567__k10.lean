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
namespace PEqualNP.Outside.V_meta_126567__k10_aux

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

def dom_52 : Nat := 0x404000004040
def goal_52 : Nat := 0x400000000040
def roots_52 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_52
def pairsG : List (Nat × Nat) := [(14, 46), (38, 46), (38, 6), (14, 6)]
def r1sG : List Nat := [0xe, 0x26, 0x26, 0xe]
def r2sG : List Nat := [0x2e, 0x2e, 0x6, 0x6]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xe0e0e060606, 0x262626060606]
def goalM : Nat := goal_52 &&& dom_52
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4270c7c1387709d22ac19d5a
  | 3, 0 => 0x387709d2306ea5002ac19d5a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe2e4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000000100000001000002000000020000000004040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_52 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_52 == dom_52) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_52 goalM u ys) : RunD dom_52 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_52 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_52.map (· &&& dom_52)).sublists.all
  (rootCheck dom_52 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_52 roots_52 goal_52 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_52

theorem low_52 : Lower dom_52 roots_52 goal_52 4 := S_52.noCircuit

def dom_56 : Nat := 0x4040000040400000
def goal_56 : Nat := 0x4000000000400000
def roots_56 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_56
def pairsG : List (Nat × Nat) := [(54, 62), (30, 62), (30, 22), (54, 22)]
def r1sG : List Nat := [0x36, 0x1e, 0x1e, 0x36]
def r2sG : List Nat := [0x3e, 0x3e, 0x16, 0x16]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1e1e1e161616, 0x363636161616]
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe5059dc873706c355936a0c4
  | 3, 0 => 0xe5059dc85936a0c43e3c3e8c
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe220b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000000000000100000001000000000200000002000000000000040400000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_56 == dom_56) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_56.map (· &&& dom_56)).sublists.all
  (rootCheck dom_56 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_56 roots_56 goal_56 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 4 := S_56.noCircuit

def dom_58 : Nat := 0x4040404040404040
def goal_58 : Nat := 0x4000400000400040
def roots_58 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_58
def pairsG : List (Nat × Nat) := [(54, 62), (30, 62), (14, 46), (38, 46), (30, 22), (54, 22), (38, 6), (14, 6), (38, 62), (14, 62), (14, 22), (38, 22), (30, 46), (54, 46), (54, 6), (30, 6)]
def r1sG : List Nat := [0x36, 0x1e, 0xe, 0x26, 0x1e, 0x36, 0x26, 0xe, 0x26, 0xe, 0xe, 0x26, 0x1e, 0x36, 0x36, 0x1e]
def r2sG : List Nat := [0x3e, 0x3e, 0x2e, 0x2e, 0x16, 0x16, 0x6, 0x6, 0x3e, 0x3e, 0x16, 0x16, 0x2e, 0x2e, 0x6, 0x6]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e060606, 0x1e1e1e060606, 0x262626060606]
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb5cb5acd
  | 3, 0 => 0x1119b7200a24c4cb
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
  | 0 => 0x808080800000000100010001000100000200020002000200000000040404040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969969669699696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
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
  | 2, 0 => 0xb5901462
  | 3, 0 => 0xcfc9dfd3b5901462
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
  | 0 => checkCutEntry dom_52 roots_52 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_59 : Nat := 0x4444444444444444
def goal_59 : Nat := 0x4000400000440044
def roots_59 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_59 : Lower dom_59 roots_59 goal_59 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 42, 46)] (by decide +kernel) (by decide +kernel) low_58

def dom_68 : Nat := 0x444400004444
def goal_68 : Nat := 0x400000000044
def roots_68 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_68 : Lower dom_68 roots_68 goal_68 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404000004040, 42, 46)] (by decide +kernel) (by decide +kernel) low_52

def dom_73 : Nat := 0x4444000044440000
def goal_73 : Nat := 0x4000000000440000
def roots_73 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_73 : Lower dom_73 roots_73 goal_73 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040000040400000, 58, 62)] (by decide +kernel) (by decide +kernel) low_56

def dom_113 : Nat := 0x5050505
def goal_113 : Nat := 0x1050005
def roots_113 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_113
def pairsG : List (Nat × Nat) := [(8, 24), (26, 18), (10, 2), (26, 24), (8, 0), (10, 18), (8, 16), (10, 24), (8, 2), (10, 0), (26, 2), (26, 16), (8, 18), (10, 16), (26, 0)]
def r1sG : List Nat := [0x8, 0x1a, 0xa, 0x1a, 0x8, 0xa, 0x8, 0xa, 0x8, 0xa, 0x1a, 0x1a, 0x8, 0xa, 0x1a]
def r2sG : List Nat := [0x18, 0x12, 0x2, 0x18, 0x0, 0x12, 0x10, 0x18, 0x2, 0x0, 0x2, 0x10, 0x12, 0x10, 0x0]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x80808000000, 0xa0a0a000000, 0x1a1a1a000000]
def goalM : Nat := goal_113 &&& dom_113
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x78668e32
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141400028002804040404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1302bfffeeae
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe3ac0449526
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 27 (i % 16)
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

def dom_114 : Nat := 0x505050505050505
def goal_114 : Nat := 0x101000101050005
def roots_114 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505050500000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_113

def dom_117 : Nat := 0x505050500000000
def goal_117 : Nat := 0x101000100000000
def roots_117 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_117
def pairsG : List (Nat × Nat) := [(40, 56), (34, 32), (58, 56), (50, 48), (40, 32), (40, 48), (42, 56), (50, 56), (34, 48), (50, 32), (42, 32), (58, 48), (34, 56), (42, 48), (58, 32)]
def r1sG : List Nat := [0x28, 0x22, 0x3a, 0x32, 0x28, 0x28, 0x2a, 0x32, 0x22, 0x32, 0x2a, 0x3a, 0x22, 0x2a, 0x3a]
def r2sG : List Nat := [0x38, 0x20, 0x38, 0x30, 0x20, 0x30, 0x38, 0x38, 0x30, 0x20, 0x20, 0x30, 0x38, 0x30, 0x20]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x222222202020, 0x282828202020, 0x2a2a2a202020]
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x406823ea
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141400000000000280028000000000404040400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x12a3363affce
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7b48628000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

def dom_118 : Nat := 0x505050505050505
def goal_118 : Nat := 0x101000101050005
def roots_118 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_118
def pairsG : List (Nat × Nat) := [(8, 24), (40, 56), (50, 18), (26, 18), (34, 32), (10, 2), (34, 2), (26, 24), (58, 56), (50, 48), (8, 0), (40, 32), (8, 56), (34, 18), (10, 18), (26, 56), (8, 16), (40, 48), (10, 24), (42, 56), (50, 56), (40, 24), (8, 2), (34, 48), (8, 32), (58, 18), (34, 0), (50, 32), (10, 0), (42, 32), (26, 2), (58, 24), (42, 2), (50, 2), (50, 16), (26, 16), (58, 48), (40, 0), (8, 48), (10, 56), (34, 56), (8, 18), (42, 18), (10, 32), (40, 16), (42, 24), (50, 24), (34, 16), (26, 48), (10, 16), (42, 48), (40, 2), (50, 0), (42, 0), (26, 0), (58, 32), (58, 2), (58, 16), (34, 24), (10, 48), (40, 18), (26, 32), (42, 16), (58, 0)]
def r1sG : List Nat := [0x8, 0x28, 0x32, 0x1a, 0x22, 0xa, 0x22, 0x1a, 0x3a, 0x32, 0x8, 0x28, 0x8, 0x22, 0xa, 0x1a, 0x8, 0x28, 0xa, 0x2a, 0x32, 0x28, 0x8, 0x22, 0x8, 0x3a, 0x22, 0x32, 0xa, 0x2a, 0x1a, 0x3a, 0x2a, 0x32, 0x32, 0x1a, 0x3a, 0x28, 0x8, 0xa, 0x22, 0x8, 0x2a, 0xa, 0x28, 0x2a, 0x32, 0x22, 0x1a, 0xa, 0x2a, 0x28, 0x32, 0x2a, 0x1a, 0x3a, 0x3a, 0x3a, 0x22, 0xa, 0x28, 0x1a, 0x2a, 0x3a]
def r2sG : List Nat := [0x18, 0x38, 0x12, 0x12, 0x20, 0x2, 0x2, 0x18, 0x38, 0x30, 0x0, 0x20, 0x38, 0x12, 0x12, 0x38, 0x10, 0x30, 0x18, 0x38, 0x38, 0x18, 0x2, 0x30, 0x20, 0x12, 0x0, 0x20, 0x0, 0x20, 0x2, 0x18, 0x2, 0x2, 0x10, 0x10, 0x30, 0x0, 0x30, 0x38, 0x38, 0x12, 0x12, 0x20, 0x10, 0x18, 0x18, 0x10, 0x30, 0x10, 0x30, 0x2, 0x0, 0x0, 0x0, 0x20, 0x2, 0x10, 0x18, 0x30, 0x12, 0x20, 0x10, 0x0]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x80808000000, 0xa0a0a000000, 0x1a1a1a000000]
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1b3a39f7
  | 4, 0 => 0xd5284cb3d2613793d0d856a9c2883e408a9a258e87ff5445817685a66cbdcae54b2a0fba20264dad1d5f388d0d863f3a
  | 5, 0 => 0xd2fd553f87ff5445
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x84204
  | 4, 0 => 0xa7644a842487404a7414a9754a8744a7434c8744b8744a7654a8524a7514
  | 5, 0 => 0xa8754a8744
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x505050505000500a0a0a0a0202020341414140000000282820202828202505000005050000a000a000a000a014000000140000020202020202020210101010101010120200000202000001400140014001400028280000282800000005050505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffffffffffffffd7bcf777affb3f57d7bcf537aeba2b56eff7ed9ffe9ce3fca3d1401eca10838cfbef3ef9f36fddaba3c10018c2008188eff7ed9ffe9ce3fc1008126001631c0300000000000000000410c1060c9022545c2ebfe135ef7c7328430ac85145d4a9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2c8569d0a9be9b93eef7f9fcbdbf9f93288509d0299a9b125f0ff7dfc2fff3ef5e07f7dc82bff38f04006180803c918304006180803c9183110806034240606ceef7f9fcbdbf9f934e07f1dc80bf9383fbff9e7f7fc36e7ca1f808237d400c70d77af62fd66564ed
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553fb7bbcbdf35a86cd81bd657a3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x60
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 4 s ws hint
  | 1 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
def RootG (s : Nat) := ((roots_118.map (· &&& dom_118)).sublists.all
  (rootCheck dom_118 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_118 roots_118 goal_118 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

def dom_142 : Nat := 0x5000500050005000
def goal_142 : Nat := 0x5000400010000000
def roots_142 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_142
def pairsG : List (Nat × Nat) := [(44, 60), (12, 28), (44, 46), (30, 62), (14, 46), (30, 28), (12, 60), (12, 46), (14, 62), (44, 62), (44, 28), (14, 28), (30, 46), (30, 60), (12, 62), (14, 60)]
def r1sG : List Nat := [0x2c, 0xc, 0x2c, 0x1e, 0xe, 0x1e, 0xc, 0xc, 0xe, 0x2c, 0x2c, 0xe, 0x1e, 0x1e, 0xc, 0xe]
def r2sG : List Nat := [0x3c, 0x1c, 0x2e, 0x3e, 0x2e, 0x1c, 0x3c, 0x2e, 0x3e, 0x3e, 0x1c, 0x1c, 0x2e, 0x3c, 0x3e, 0x3c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1e1e1e1c1c1c]
def goalM : Nat := goal_142 &&& dom_142
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xae82a9d839b785ee
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a0000000000140000001400000020002000200020001000100010001000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6053028b93846c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3ddef6b539cac63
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_142 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_142 goalM u ys) : RunD dom_142 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_142 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_142.map (· &&& dom_142)).sublists.all
  (rootCheck dom_142 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_142 roots_142 goal_142 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_142

theorem low_142 : Lower dom_142 roots_142 goal_142 4 := S_142.noCircuit

def dom_145 : Nat := 0x505000005050
def goal_145 : Nat := 0x401000000050
def roots_145 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_145 : Lower dom_145 roots_145 goal_145 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404000004040, 36, 38)] (by decide +kernel) (by decide +kernel) low_52

def dom_149 : Nat := 0x505000000000
def goal_149 : Nat := 0x401000000000
def roots_149 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_149
def pairsG : List (Nat × Nat) := [(44, 46), (38, 46), (44, 36), (38, 36)]
def r1sG : List Nat := [0x2c, 0x26, 0x2c, 0x26]
def r2sG : List Nat := [0x2e, 0x2e, 0x24, 0x24]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x262626242424, 0x2c2c2c242424]
def goalM : Nat := goal_149 &&& dom_149
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xccb18daa8f940c5b75ab8dfc
  | 3, 0 => 0xc25e0e878f940c5b75ab8dfc
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0x393348e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000000101000000000080800000000005000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_149 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_149 == dom_149) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_149 goalM u ys) : RunD dom_149 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_149 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_149.map (· &&& dom_149)).sublists.all
  (rootCheck dom_149 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_149 roots_149 goal_149 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_149

theorem low_149 : Lower dom_149 roots_149 goal_149 4 := S_149.noCircuit

def dom_150 : Nat := 0x5050505050505050
def goal_150 : Nat := 0x5010401010500050
def roots_150 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_150 : Lower dom_150 roots_150 goal_150 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000, 12, 28)] (by decide +kernel) (by decide +kernel) low_145

def dom_162 : Nat := 0x5050505000000000
def goal_162 : Nat := 0x5010401000000000
def roots_162 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_162 : Lower dom_162 roots_162 goal_162 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000000000000, 44, 60)] (by decide +kernel) (by decide +kernel) low_149

def dom_175 : Nat := 0x5500550055005500
def goal_175 : Nat := 0x5100400011000000
def roots_175 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_175 : Lower dom_175 roots_175 goal_175 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000, 42, 46)] (by decide +kernel) (by decide +kernel) low_142

def dom_189 : Nat := 0x5500550000000000
def goal_189 : Nat := 0x5100400000000000
def roots_189 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_189
def pairsG : List (Nat × Nat) := [(44, 60), (42, 46), (44, 46), (40, 56), (58, 62), (58, 56), (40, 60), (44, 62), (42, 62), (40, 46), (44, 56), (58, 46), (58, 60), (42, 56), (40, 62), (42, 60)]
def r1sG : List Nat := [0x2c, 0x2a, 0x2c, 0x28, 0x3a, 0x3a, 0x28, 0x2c, 0x2a, 0x28, 0x2c, 0x3a, 0x3a, 0x2a, 0x28, 0x2a]
def r2sG : List Nat := [0x3c, 0x2e, 0x2e, 0x38, 0x3e, 0x38, 0x3c, 0x3e, 0x3e, 0x2e, 0x38, 0x2e, 0x3c, 0x38, 0x3e, 0x3c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a383838]
def goalM : Nat := goal_189 &&& dom_189
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf7251c734e4c4181
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000000140014000000000022002200000000001100110000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x18300485b93246cd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf5f9dbd74b96b469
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_189 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_189 goalM u ys) : RunD dom_189 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_189 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_189.map (· &&& dom_189)).sublists.all
  (rootCheck dom_189 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_189 roots_189 goal_189 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_189

theorem low_189 : Lower dom_189 roots_189 goal_189 4 := S_189.noCircuit

def dom_192 : Nat := 0x555500005555
def goal_192 : Nat := 0x401100000055
def roots_192 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_192 : Lower dom_192 roots_192 goal_192 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 32, 34)] (by decide +kernel) (by decide +kernel) low_68

def dom_197 : Nat := 0x555500000000
def goal_197 : Nat := 0x401100000000
def roots_197 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_197 : Lower dom_197 roots_197 goal_197 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505000000000, 42, 46)] (by decide +kernel) (by decide +kernel) low_149

def dom_199 : Nat := 0x5555000055550000
def goal_199 : Nat := 0x5111000011550000
def roots_199 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_199 : Lower dom_199 roots_199 goal_199 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000, 24, 26)] (by decide +kernel) (by decide +kernel) low_73

def dom_207 : Nat := 0x55555555
def goal_207 : Nat := 0x11550055
def roots_207 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_207
def pairsG : List (Nat × Nat) := [(12, 28), (8, 24), (26, 18), (10, 2), (30, 22), (26, 24), (12, 4), (30, 28), (14, 6), (8, 0), (8, 28), (12, 20), (26, 28), (8, 4), (12, 6), (12, 24), (10, 18), (14, 22), (10, 6), (8, 16), (10, 24), (8, 2), (14, 28), (26, 22), (10, 0), (26, 2), (14, 4), (12, 0), (30, 18), (26, 16), (14, 2), (30, 20), (30, 6), (30, 24), (10, 28), (8, 20), (12, 22), (8, 6), (10, 22), (8, 18), (12, 2), (26, 20), (26, 6), (10, 16), (14, 18), (14, 20), (10, 4), (12, 16), (14, 24), (26, 0), (30, 16), (30, 4), (14, 0), (30, 2), (8, 22), (10, 20), (12, 18), (14, 16), (26, 4), (30, 0)]
def r1sG : List Nat := [0xc, 0x8, 0x1a, 0xa, 0x1e, 0x1a, 0xc, 0x1e, 0xe, 0x8, 0x8, 0xc, 0x1a, 0x8, 0xc, 0xc, 0xa, 0xe, 0xa, 0x8, 0xa, 0x8, 0xe, 0x1a, 0xa, 0x1a, 0xe, 0xc, 0x1e, 0x1a, 0xe, 0x1e, 0x1e, 0x1e, 0xa, 0x8, 0xc, 0x8, 0xa, 0x8, 0xc, 0x1a, 0x1a, 0xa, 0xe, 0xe, 0xa, 0xc, 0xe, 0x1a, 0x1e, 0x1e, 0xe, 0x1e, 0x8, 0xa, 0xc, 0xe, 0x1a, 0x1e]
def r2sG : List Nat := [0x1c, 0x18, 0x12, 0x2, 0x16, 0x18, 0x4, 0x1c, 0x6, 0x0, 0x1c, 0x14, 0x1c, 0x4, 0x6, 0x18, 0x12, 0x16, 0x6, 0x10, 0x18, 0x2, 0x1c, 0x16, 0x0, 0x2, 0x4, 0x0, 0x12, 0x10, 0x2, 0x14, 0x6, 0x18, 0x1c, 0x14, 0x16, 0x6, 0x16, 0x12, 0x2, 0x14, 0x6, 0x10, 0x12, 0x14, 0x4, 0x10, 0x18, 0x0, 0x10, 0x4, 0x0, 0x2, 0x16, 0x14, 0x12, 0x10, 0x4, 0x0]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x80808000000, 0xa0a0a000000, 0xc0c0c000000]
def goalM : Nat := goal_207 &&& dom_207
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def SW : Nat → Nat
  | _ => 0
def SB : Nat → Nat → Nat
  | _, _ => 0
def WB : Nat → Nat
  | _ => 0
def W1 : Nat → Nat
  | _ => 0
def W2 : Nat → Nat
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked : ∀ i, 0 ≤ i → i < 0 → wireOK i = true := by omega
def wireS (i : Nat) := if i < 0 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 0 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 0
  · have hok := wireChecked i (Nat.zero_le _) hi
    simp only [wireOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [wireD, wireS, hi, if_true, hok.1, hok.2]
  · simp [wireD, wireS, hi, projBit_zero]
def codes (s j : Nat) := fld (SB s (j / 16)) (SW s) (j % 16)
def SS (s j : Nat) := stateWires wireS 1 (codes s j &&& 15) (codes s j >>> 4)
def SD (s j : Nat) := stateWires wireD 1 (codes s j &&& 15) (codes s j >>> 4)
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWires_map _ _ _ wire_eq _ _ _
def htAt (s i : Nat) := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) := bsr (htAt s) h 1 0 (NN s)
def CN : Nat → Nat
  | 3 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe0313792
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_207 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_207 goalM u ys) : RunD dom_207 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_207 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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

def dom_211 : Nat := 0x5555555500000000
def goal_211 : Nat := 0x5111401100000000
def roots_211 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_211 : Lower dom_211 roots_211 goal_211 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505000000000, 42, 46)] (by decide +kernel) (by decide +kernel) low_162

def dom_212 : Nat := 0x5555555500000000
def goal_212 : Nat := 0x5111401100000000
def roots_212 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_212
def pairsG : List (Nat × Nat) := [(44, 60), (42, 46), (54, 62), (44, 46), (40, 56), (38, 46), (58, 62), (54, 52), (34, 32), (44, 36), (58, 56), (38, 36), (50, 48), (40, 32), (34, 46), (38, 62), (40, 60), (44, 62), (50, 62), (42, 62), (40, 46), (38, 52), (34, 36), (44, 56), (58, 46), (58, 60), (40, 48), (42, 56), (50, 56), (50, 52), (34, 48), (54, 46), (44, 52), (54, 60), (40, 36), (50, 32), (42, 32), (54, 48), (44, 32), (54, 36), (58, 48), (38, 32), (40, 62), (34, 62), (50, 46), (42, 60), (40, 52), (50, 60), (34, 56), (34, 52), (38, 60), (50, 36), (42, 36), (38, 48), (58, 52), (42, 48), (44, 48), (54, 56), (58, 32), (54, 32), (34, 60), (42, 52), (38, 56), (58, 36)]
def r1sG : List Nat := [0x2c, 0x2a, 0x36, 0x2c, 0x28, 0x26, 0x3a, 0x36, 0x22, 0x2c, 0x3a, 0x26, 0x32, 0x28, 0x22, 0x26, 0x28, 0x2c, 0x32, 0x2a, 0x28, 0x26, 0x22, 0x2c, 0x3a, 0x3a, 0x28, 0x2a, 0x32, 0x32, 0x22, 0x36, 0x2c, 0x36, 0x28, 0x32, 0x2a, 0x36, 0x2c, 0x36, 0x3a, 0x26, 0x28, 0x22, 0x32, 0x2a, 0x28, 0x32, 0x22, 0x22, 0x26, 0x32, 0x2a, 0x26, 0x3a, 0x2a, 0x2c, 0x36, 0x3a, 0x36, 0x22, 0x2a, 0x26, 0x3a]
def r2sG : List Nat := [0x3c, 0x2e, 0x3e, 0x2e, 0x38, 0x2e, 0x3e, 0x34, 0x20, 0x24, 0x38, 0x24, 0x30, 0x20, 0x2e, 0x3e, 0x3c, 0x3e, 0x3e, 0x3e, 0x2e, 0x34, 0x24, 0x38, 0x2e, 0x3c, 0x30, 0x38, 0x38, 0x34, 0x30, 0x2e, 0x34, 0x3c, 0x24, 0x20, 0x20, 0x30, 0x20, 0x24, 0x30, 0x20, 0x3e, 0x3e, 0x2e, 0x3c, 0x34, 0x3c, 0x38, 0x34, 0x3c, 0x24, 0x24, 0x30, 0x34, 0x30, 0x30, 0x38, 0x20, 0x20, 0x3c, 0x34, 0x38, 0x24]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x222222202020, 0x262626202020, 0x282828202020]
def goalM : Nat := goal_212 &&& dom_212
def NN : Nat → Nat
  | 3 => 5
  | 4 => 19
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdfe4442f927adeae7d1ab6013648c8ad2c576f5f
  | 4, 0 => 0xf32fac5fd75b37d8cdf64942c96b3538a9e6ad8da3a936a0a26c65bd8921317179c060ac7916a26675024340617df5dd5354a3ce51fcdd4c4ec98fc43d198b7523f1ac3d131553a4088fd50c
  | 5, 0 => 0xf5ece138eb17399ee4d9c2b1e04eaea7c1a253ea8ffa1bd572f55c1f68e056bb5f78df040a9bc149
  | 6, 0 => 0x217f3ab8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3dc63798271798ea619bcc53
  | 4, 0 => 0xbb5224ac0c24aa4e249c0c54acde649c9a94bcda64055e639b5204acce64bcd494ab4c24b4da94acd664bcd8949c0c14
  | 4, 1 => 0x9c6064acd464bcd274
  | 5, 0 => 0x2b36a50a0ace064056693a02ad4892b49b4ca0acda64acda93282b35252b36988a0bcda94
  | 6, 0 => 0xacda94
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa200a2000000000144000000000000028282828000000005050404000000000a020a020000000014001400000000002222222200000000440044000000000080808080000000004444444400000000888800000000000101010100000000008aa08aa0000000001540154000000000002aaa800000000000111100000000
  | 1 => 0xaaaa8888000000015555100000000002aaa8000000000005511551100000000aa00aa00000000015401100000000002a800000000000005151515100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x10044450493221900000000000000004b2402e380a28aad4a2402a2802088a401000041008202090100004100820209feffbbbafb6cdde6a4d021100b0804424a2402a2802088a4010044450493221900000000000000000100004100820209feffbbbafb6cdde65a2f9aaaf064d9a471b76e554cfbeb3b0100444504932219
  | 1 => 0xfeffbbbafb6cdde6aed8b1babb0c14c68e4891aab30414c4a5d065550f9b265ba5d065550f9b265ba4d021100b08044284400100030004404b2446e784b3aabd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5205bc029b9fc47f5205ac021a8f8455b05efc87a37fcaef3046fc03a33fc0efb05efc87a37fcaef1004bc02831fc06f00001c00811ec06e00001c00811ec06e00001c00811ec06effffe3ff7ee13f9173e7e1237ea11491b05ee08722610a81adfa43fd64603b80adfa43fd64603b808c1812dc81506b2a8c1802dc00402b00
  | 1 => 0x73e7fd23ffbfd4ff73e7fd23ffbfd4ff73e7ed237eaf94d5ffffffffffffffff5205bc029b9fc47f5205bc029b9fc47f5205ac021a8f8455ffffffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x902062840c488086101082060840c1080800040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 3 => 1
  | 4 => 28
  | 5 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x6876223
  | 4, 0 => 0xfdc74a15f3c0d26becf23572eb17399ee02aeedfd8d466d7cdb8dde8bca7e5ccb4d2ece0ad72b743a272fa0998128e969706020a8a7c6c2e8658f2297c9c58817825e767741ea2af719d4b0870f8c97c5af2db6f474f47f4357f6ae527d1549527afcaaa217f3ab81c4d3b0702525e1f
  | 5, 0 => 0xfc7debd2f46d9cd8d79fbe61d1624774b9567378ae926736ace8c10da5def83b9f1208127cd45da072b478fb677434f363c3d4385568db7e496a452a487848c33ef7d6262997ad79217f3ab8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0xa07523658696b5b1805b06252407
  | 5, 0 => 0x1251112113333113334
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 4 s ws hint
  | 1 => checkCutEntry dom_162 roots_162 5 s ws hint
  | 2 => checkCutEntry dom_189 roots_189 4 s ws hint
  | 3 => checkCutEntry dom_197 roots_197 5 s ws hint
  | 4 => checkCutEntry dom_211 roots_211 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_212 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_162 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_189 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_211 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_212 goalM u ys) : RunD dom_212 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_212 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_212.map (· &&& dom_212)).sublists.all
  (rootCheck dom_212 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_212 roots_212 goal_212 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_212

theorem low_212 : Lower dom_212 roots_212 goal_212 7 := S_212.noCircuit

def dom_213 : Nat := 0x5555555555555555
def goal_213 : Nat := 0x5111401111550055
def roots_213 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_213 : Lower dom_213 roots_213 goal_213 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555555500000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_212

def dom_214 : Nat := 0x5555555555555555
def goal_214 : Nat := 0x5111401111550055
def roots_214 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_214
def pairsG : List (Nat × Nat) := [(44, 60), (42, 46), (54, 62), (12, 28), (44, 46), (30, 62), (14, 46), (8, 24), (40, 56), (38, 46), (58, 62), (50, 18), (54, 52), (26, 18), (34, 32), (10, 2), (30, 22), (44, 36), (34, 2), (54, 22), (26, 24), (58, 56), (12, 4), (30, 28), (38, 36), (50, 48), (38, 6), (14, 6), (8, 0), (40, 32), (10, 46), (34, 46), (12, 60), (12, 46), (38, 62), (14, 62), (8, 56), (40, 60), (44, 62), (50, 62), (8, 28), (42, 62), (40, 46), (26, 62), (12, 20), (38, 52), (26, 28), (34, 36), (8, 4), (34, 18), (12, 6), (12, 24), (44, 56), (10, 18), (58, 46), (34, 6), (14, 22), (58, 60), (26, 56), (10, 6), (8, 16), (40, 48), (44, 28), (10, 24), (42, 56), (12, 36), (50, 56), (38, 22), (40, 24), (8, 2), (14, 28), (50, 52), (30, 46), (34, 48), (54, 46), (26, 22), (44, 52), (54, 60), (8, 32), (40, 36), (50, 22), (30, 60), (58, 18), (34, 0), (50, 32), (10, 0), (42, 32), (54, 48), (26, 2), (14, 4), (58, 24), (42, 2), (12, 0), (44, 32), (50, 2), (38, 4), (54, 18), (54, 36), (50, 16), (30, 18), (44, 4), (26, 16), (58, 48), (38, 32), (14, 2), (30, 20), (40, 0), (54, 6), (38, 2), (30, 6), (30, 24), (54, 20), (40, 62), (8, 60), (12, 62), (8, 46), (34, 62), (10, 62), (10, 28), (12, 56), (26, 46), (50, 46), (8, 48), (42, 60), (40, 52), (10, 56), (50, 60), (34, 56)]
def r1sG : List Nat := [0x2c, 0x2a, 0x36, 0xc, 0x2c, 0x1e, 0xe, 0x8, 0x28, 0x26, 0x3a, 0x32, 0x36, 0x1a, 0x22, 0xa, 0x1e, 0x2c, 0x22, 0x36, 0x1a, 0x3a, 0xc, 0x1e, 0x26, 0x32, 0x26, 0xe, 0x8, 0x28, 0xa, 0x22, 0xc, 0xc, 0x26, 0xe, 0x8, 0x28, 0x2c, 0x32, 0x8, 0x2a, 0x28, 0x1a, 0xc, 0x26, 0x1a, 0x22, 0x8, 0x22, 0xc, 0xc, 0x2c, 0xa, 0x3a, 0x22, 0xe, 0x3a, 0x1a, 0xa, 0x8, 0x28, 0x2c, 0xa, 0x2a, 0xc, 0x32, 0x26, 0x28, 0x8, 0xe, 0x32, 0x1e, 0x22, 0x36, 0x1a, 0x2c, 0x36, 0x8, 0x28, 0x32, 0x1e, 0x3a, 0x22, 0x32, 0xa, 0x2a, 0x36, 0x1a, 0xe, 0x3a, 0x2a, 0xc, 0x2c, 0x32, 0x26, 0x36, 0x36, 0x32, 0x1e, 0x2c, 0x1a, 0x3a, 0x26, 0xe, 0x1e, 0x28, 0x36, 0x26, 0x1e, 0x1e, 0x36, 0x28, 0x8, 0xc, 0x8, 0x22, 0xa, 0xa, 0xc, 0x1a, 0x32, 0x8, 0x2a, 0x28, 0xa, 0x32, 0x22]
def r2sG : List Nat := [0x3c, 0x2e, 0x3e, 0x1c, 0x2e, 0x3e, 0x2e, 0x18, 0x38, 0x2e, 0x3e, 0x12, 0x34, 0x12, 0x20, 0x2, 0x16, 0x24, 0x2, 0x16, 0x18, 0x38, 0x4, 0x1c, 0x24, 0x30, 0x6, 0x6, 0x0, 0x20, 0x2e, 0x2e, 0x3c, 0x2e, 0x3e, 0x3e, 0x38, 0x3c, 0x3e, 0x3e, 0x1c, 0x3e, 0x2e, 0x3e, 0x14, 0x34, 0x1c, 0x24, 0x4, 0x12, 0x6, 0x18, 0x38, 0x12, 0x2e, 0x6, 0x16, 0x3c, 0x38, 0x6, 0x10, 0x30, 0x1c, 0x18, 0x38, 0x24, 0x38, 0x16, 0x18, 0x2, 0x1c, 0x34, 0x2e, 0x30, 0x2e, 0x16, 0x34, 0x3c, 0x20, 0x24, 0x16, 0x3c, 0x12, 0x0, 0x20, 0x0, 0x20, 0x30, 0x2, 0x4, 0x18, 0x2, 0x0, 0x20, 0x2, 0x4, 0x12, 0x24, 0x10, 0x12, 0x4, 0x10, 0x30, 0x20, 0x2, 0x14, 0x0, 0x6, 0x2, 0x6, 0x18, 0x14, 0x3e, 0x3c, 0x3e, 0x2e, 0x3e, 0x3e, 0x1c, 0x38, 0x2e, 0x2e, 0x30, 0x3c, 0x34, 0x38, 0x3c, 0x38]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x80808000000, 0xa0a0a000000, 0xc0c0c000000]
def goalM : Nat := goal_214 &&& dom_214
def NN : Nat → Nat
  | 3 => 6
  | 4 => 45
  | 5 => 418
  | 6 => 355
  | 7 => 49
  | 8 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd2349000bfc38bf9bddcfce39b32fe32471f38e91b13e003
  | 4, 0 => 0xf30a4d1ff17979e7ea8ca69ce945d5fae3d4f360dba14f73d6ede810cc9198becb95c0c5c88c8adcbe92f59abae80455b3061206a4f922bc97d6d00b97549c358ff9a6ac8c490ef4869d94e9833d6b4273da62c7700af9376861f6db67f4f60865dbbfa35d0fc5ac576373d9570d063f52d5842251590cd24fbf93634f6b3f2549687fb84784599c4586337e39dfd31529b9322c291fecf621dc08cd187ff70a1316c09b03aaa8df01a0557a00a867bb00312011
  | 5, 0 => 0x2043180d202d8c52202bbe311ffe7afd1fb545cb1fa15c361ee0f5c51ed0b8921e753de91e25bfbd1d736e211cd5f5211bad937c1b90775c1b2e64c81b185d0d1b101a7b1abdcfb91aa470861a88da921a1c342c19fc3c7d190a402417af3a85157e529014f0694d145b9530141638df13c4274912e0072a128737aa126921aa11d97ec4112c320b0f518d500e5a442b0e02b7160df687b10cffe9ff0bd8c8d10bc9c7660b08856d0ab2e9250a1a5d74098a93a008e8b726083c9dc20801ec28078d392106bce44f0683ae8b062b1fdf0628e3800578c0b004eecfa204a19157041b7bca02f17423021a6a15014781880118e9ce00fd53da00e507040053076f
  | 5, 1 => 0x483da96c477a9bd24757582d46bede0f43e607db41c45aa6417803924116b8fc40bd40e83fc4fc733f84cf7f3f17734f3ef339603e29c9e03dfb466a3ddf18773b2b93533ae45be13ad57f4a3a8df1973a41eedc398a01b537de023b3766f62f3715ce0034fbd60134cf83fd34b9eb803437fcba341b2b3f33b4276a33995248332a043f32e3cd0831b1c5823123aed0300ad86e2fb46ad42f8ec6ac2eafd2cf2e943cdb2e14654a2e01f4652dd945062dd835f22c19c4702bc88ad82ae4ba782a0071672989b4d928bce3942803edb427574f7a26bc80d926a8e815255adc7524e6281523aabf412338293422ca5fb022754fea21ea402521005b16205d6dde
  | 5, 2 => 0x6e751d1e6da76ace6c7b5d406be95dab6b3e6da16af43a176a9250e96a5dd7c56a5488926a0e7cbc69be00e369631d7367b3003f678a0dcf672f9cf3665c1b24641d049862e0fd05626672b062145570619fed1d616a5ca160d09697607e4791603e1a9d5fd41b415fcd746b5f576d705f12a3455ee314fe5ed3c51b5dcc07855db6c7145c624b445b426dcd59cc7dbe59ba33e8590aa0ba5893d109534161a952fda1df5229f42951e65c0a51e4f42b51b2e6e95199ef6d5118c8b351082afd50c901da5034d6f74ef935ed4ebdc4bd4ebb3f834e9181104d5efa584d14ddf64ccd2fc34c761db54bc212224b30128d4ac6008149f5aa1548b25dcc489165b0
  | 5, 3 => 0x97f1e9149765f8ed975328d394c685f4945339d093a23e5b938f68ea937916da9338d1639249c5019234634b8e60b5ec8e495c108d30bce78cee56718b6d2cb48b4b9c078a774c018a68fb798a1c68918935faec88e41d7a88d8518888c20e65886c4b5d886ba0cb86c10f04857d863384d64fb684bab9c2847fc0cf8448cace839bf06f8399601782b7a75e82af7b0882157dd78175c95580d570a180bb23ab8086bf8980719cf37f49cfea7eb398897d5cb36e7b1b98c67ac71a447a93d04e79fadf9378e2f42878b6502477ffbba6750786d374b8444274a14c6a744c3ca473d142ce7399eeb273965e8f73609c2071c1761b700af9376f3bf5b76ee01a13
  | 5, 4 => 0xbc826fc8bb6c16fabb0f34d4b8f55094b8ab3432b8146905b80c73f1b7eca5b6b7383273b6ce765bb59839b1b4dc7beeb4acc1d1b448b408b2edae69b19852d9b163277db096f7ecb00821deaffa2120afc83654aedde941ad73e9e8ad10d73facf9c325ac4767bfac44a1d3ac18e449abf897a0aa35d3afa9b0d039a9919ca6a9801819a89caf8fa82dd10da7083b4aa6d2cb6ea5336bdfa50dc45da4a988dca498c7e0a47e3339a3bbe0e5a2c3edefa296b442a26c60daa24589eba16993c3a133ef719fd8e9d29f6ce3a79f553c9e9ea3e77d9dac29879d2a0b299bf6e2e59bf5d3d19b1516d79a46c5b19a1effe3996f9b4299161621983c0576980b45a1
  | 5, 5 => 0xe2fb2ad4e2d5e221e0db980ee05f9eb0e01a6ad0df7f483cdf6b4895de88ecc1de289716ddea2c80dde7590bdd06f99ddc02b589db63f548da887bcbda08efa9da02afefd9b08df0d74804add61bb45cd58062c0d5704cd1d4cbaa1ad48667c2d439813dd150430ad134ad16d0eb15a9cf3f290ecf33a028ce054ae2cd304124cd00b2ddccd8ee7bcbfa928acbe9a564ca93c8a4ca85ae86ca6a1b57c9e6ee45c9c0645cc9496189c9392dc1c839be8cc802fc0cc7272393c70dc3a2c5694d14c562d3fac4538a16c45382c5c2a36ce2c272f2adc231a0c8c1ed3a8fc1d1a49bc11b3fbec0c62ff8c09234f0c0769efcbd31d5d3bcd8dd62bcc71c99bcaf1eef
  | 5, 6 => 0xff89cceffdab6749fb4e5ac6fad72c3ef9eb2568f912cc4cf850f506f7eeb990f6f5ef67f4e7f155f4a7c461f4434d94f3871127f34cbec2f30adc2bf2e255b7f2439576f1afd68cf08ed6bcf035d439eda0f90ded496bf8ed24cfeeed1c4ca6ec469ee1eaed02dbea4a3309e8f309aae85aec33e6d3ee03e490a469e3c8be2be33dbbede314d358
  | 6, 0 => 0x293ef67928fa8eab28d10585274a71772742a8a0263b5669263206e4255adc75253f468124aafe7e234c314a226651e7220fe44d21526b6a214c2bb0212c6888210b4c4820e09dd12034be7f1f7c0f2b1dca61691cae11f01cad9bfc1c910da41c5beae01c0e46851bc334c41b185d0d18165a3017b655ee16849a86161ffd681525d92914d0c96314c5a33c13a743f51210bf4411f9f661113c6f3e113a7a9f10e18bce10bc82da109f9c350fb36fc10f8731a20f316e9a0efa62fd0cffe9ff0c72259a0b9b72f30b96ad760b1bf9010885ab5b074be2c606d489cd04a19157049ccbda043edab1040af7e7027bf79601dd375501ad06c90052012a002d1a21
  | 6, 1 => 0x581566475810a0ca580ec50a56787e115671b26353c5d61a53134327530a0b2f52c8ac2f529124c9512f3e9450908cc05084eb3b4f2cc5764dd1bfd74db1f9424d5902b44d53f2ec4cba42734c27f7374bceca934a0709704996ab2448b25dcc48732c374757582d44406da4439e009f4374422c41add2ab4199e8ef4121374d3fdb46ce3fd015193fc6dd213fba73d13f70576f3ed1972e3ec309c13e4ef0c73e414f1f3e3f6b283db7c3573d4a58c23b90409f3b0dd74539b2d1a6398f139f377c977732da5bb732af39c53172ecc83056bfe33005780d2ef0b2372d2095b22cc2cad32c9aa7ce2be2d4772bd5441f2bc7a97c2b70787e2a8737ae2a2c0b24
  | 6, 2 => 0x8b9191ae8b82cdfc8b718f9a8acbafcf88f1c89287de0d0b87d9478e861b12ef854eb8a4843d9b4783996017830753fb8161ac2a81587432800e7cbe7f38021c7f0e61d27ef7826c7d7aa0067c77e20a7c0367417b1d87de7ad17b657ac71a4478ea5ebf77fda0d0778f59207731c92f75f4d9907551b770751320d7750af48173d799c9735440ee72bf2f3672b78a8b72060af67169db4b714d9ca8710f120270a982ef6fb82ce76f5b014e6e124dd26d738d916d5f40206c8815b16c59f2c26c56590c6a4ff6426957ba63692c7755684400ce650554026277e08961f9b5fe613b938c5ef8b6465bbe96ec5a643cc0597cd536584e9079582b078f5821cf97
  | 6, 3 => 0xb574f60cb448b408b2edae69b2340b2dafce7564af611934ae736fc5ac1fffb2abab4b52ab53c1f0aa6fe27ea9f8bc51a9cf9bc8a7e3fb6da7083b4aa459e054a30812ada2fedab5a2f27165a2559a99a16993c3a164ce46a0ccd7a49fd86c919fcf63619f429f839e745dc29d0a80149cd8592c9a894a8699b69df9999c7464998e165d992e44e798b6ebee98a8847598a4d58d985cd873977089ca970626be951f676894c7da53945e59b793c50d3c938f68ea93787a54937203e19370d5a9934e72ab93220cba931d473d9234634b91c85d2091b340189169cf2990cb0ee88fdf97088f7009498f69c98f8f362cbe8e8491698e525c5e8d6e134d8c83f8ac
  | 6, 4 => 0xe7033ddae65ead90e64ada2ae6211bb7e5acf6ffe5a8383be53b2ea3e3858f93e1bd9cb0e0c012abdfeac8fddf77c61fdf3b64d5dac8b54cdaa5b390da4f45f6d8172687d7aaabc7d66365fad62c6ff9d5b990b8d58062c0d556a44dd49b4c89d2bb1829d1a194b6d0957e68d087c082d023b140cf2cbae3cf0b4647ce118e6fccd326d8cb7175c0cac69953c9ccff32c8c3a215c7dbdc39c74b6eb9c666839dc5132b72c3c15dcbc3b825d3c3abbc83c3468f22c2806fa9c19aa287c03eede3bf317ddfbc0e6d45bbef5db6bb94a73abb868e0dbab367a6ba5e7585b9bfc0bcb7e8663eb7d2b2b4b6cffbabb6af038fb6ae9b28b68d609fb62d1fdbb5c35501
  | 6, 5 => 0xfff4aff3ff975a82feb9a006fe3c54e3fdfd34e7fd962119fd11164bfca22f48fbb6d299fb3a1c84f9185dc8f8869958f7cdb544f714157df6fd0ad0f672afa5f3746347f362600af34d38eef340807df2ae80e8f1b6fdf6f04b7581eefa24a3ed15204bec469ee1eadc9f0bea210520e9fc872ce98244dfe91b410ae8ef1944e896ccffe7436acee718df22
  | 7, 0 => 0xfdf6ec6cf6fd0ad0f68850edf4d7710ff438b0cef34d38eef115197feff19a92e5bdd983dc5800a5d4191629cb871708c872f5e8c7611001b29a675cac1fffb2ac1b3a35a92b7524a7d06f85a48f84a6a1bc92ad9e7b792b93c50d3c8d99ad0a8b03fdee86b9d33085d3f3cd857d86337fc98cc67b4d420b7a398684651aa8af6304fc68616ad6cd4bd84eaf4a8681084a7d49104a70dfc03b0dd74539b2d1a633f562681f7c0f2b1b5608241a3d9d91188d805d17b655ee133c174a033d054701e2ab1b
  | 8, 0 => 0x9e7b792b0c99170a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x54272237b632736f292634929263543a2234629273
  | 4, 0 => 0x9b493b0b4847b3b314907b4b2647b49262249449260b4a37029264947b49264a37b62264905427264a37b642647b643a264903b170b4903b350b4907b5b3a4a34d2926490533a384
  | 4, 1 => 0x9026170b4a37b623b4907b26174a37b643b49071260b47b643b3a4462926004a329261949049260b47b31272247b6e3a2247b2722194904b260b4493b0b0344926220b4907b5d3a4
  | 4, 2 => 0x7b6e272249072260b4a37b2c22449260b034907b722647b49260344627220b4a34029264903b330b47549260b47b40272247b7549264a34529264
  | 5, 0 => 0x7b463b27035a39044260b5a4907b5326590403b3a0b5a3997b6d3b5907b4626215a39048260b5a37546260b5a3907b56265a37b7532265a37b5a5526590463d3a0b5a345260b035a37b4526025a49040260b5a390261c0b5
  | 5, 1 => 0xa47b60463b5a3947b6d265a3753b190b57b463a26035a37b2f26035a3756d3b0b5a37b4026035907b46261e5907b533b3a5a3903b340b5a3907b52265a37b40260e5a3904c260b5a37b783b195a3907b5d3b5a39047260b5
  | 5, 2 => 0xa4907b26155a37b6d26015a340260b035a37b4026025a37b753f265a39346260b57b3b3a190357b6d3b3a035907b4027265a4906d3b0b57b77463b3a5a37b7526155a47b2619035a37b756c265a3947b26195a47b6d26035
  | 5, 3 => 0xa37b5326035a3907f41265a39426190b5a37b6045265a39026180b5a39146260b5a3905e260b5a3946d260b5a37b4629265a37b6d3b0e5a3907b65265903b3a320b5907b260f0057b3b3a31035907b453a205a3907b5a265
  | 5, 4 => 0xa39b3b190b5907b6d3b275a3905a260b5a37d7b26195a4907b4d2657b402622005a37d7b6d265a346260b035857b463b035a37b3226035a37b783e3b5a390533b0b5a346260e0b5947b4626005897b4626005a37b754d265
  | 5, 5 => 0xa37b26221a5a346260b025907b3a26195a3a19040265a33b190b035a32622190b59446260b005a36d3b0b035a37b6d3b0257b74463a225a3754d260b5904627260b5a37b756a265a34629260b5a3907f26195907b3b27195
  | 5, 6 => 0x907f46260057b60463a265a37b3f26035a3907b26115904d3b3a0b5a37b6040265a37b6d3b1f57d7b4626005a37b534e265a4904d260b5a37b2615035907b403a205907b3a31265907b403a385907b3a38305a37b6c26035
  | 5, 7 => 0x90857b3b195a3905338265a3906d260b5a4907b42265a34628260b59a7b463b275a3907b2c265a37b4d26035907b2f26005a37b75422657b7526190054626220b005a47b6d602657b756d26005906d3a260b5a3907b2b265
  | 5, 8 => 0xa3897b45265a37b6032265a39083533b5a3907b49265a34d260b035a37b6a260359040260b00590463a200b5a37b605326590463a380b5a47b7540265a37b75261c5907b3a38325907b6e27265a39026190b59a7b463a265
  | 5, 9 => 0xa37b6b5f265a39049260b5a39a7b6d3b5a390261a0b5a37b463b0d5a47d7b463b5a4907b442659a7b3b3a195907b5326005a4907b261c59a7b6d3b3a5a36046260b5a3947b45265a37b7544265a3906a3b0b57b75403b3a5
  | 5, 10 => 0xa47546260b590463c3b0b500907b49264a3904626075a37b78403b5906d3b0b005907b45260a5a37b42260357b261903005a3997b3b305a47b756d3b5a39445260b5a38346260257b6d2603005a3906b260b5a3907b26145
  | 5, 11 => 0x9045260b0a5a37b75533b5a47b4026035a37b261c035a3947b40265a3907f45265a37b7526185a3907b59265a3897b40265a3907b5c265a37b755e26575463b3a0b57b753b3a325907b2615005a37d7b45265907b3a260f5
  | 5, 12 => 0xa378463b0b5a39440260b57b754627265a4907b6d325a3907b2d265a3907b68265a4907b533b5a47b46260e5907b4d26005a37b755a265907b463b215a3907b502657b403b3a035009049260b4907b6726005a34526220b5
  | 5, 13 => 0x907b403b275a39446260b5a39b403b0b5a38946260b57d7b463a265904d260b005904946260b5a37d7b40265a47b6d3b0359086463b375a3947b6d3b5a3753b320b5a390260f0b5a37b6a60265a37b5540265a4907b5a265
  | 5, 14 => 0xa37b2618035a37b5e26035907b403a265463b3a0b035a3907b5a3b5a3907b2e2657b756d3a265a3403b0b0357b3b3a32035a34026220b5a37b5f45265a37b5546265a446260b035a47b4626025a3907f402659086403b3a5
  | 5, 15 => 0x7b75463a205a37d7b322657b75463a385a37d7b6d3b5a37b5a26035847b463b3a5a37b7526195a3907b26135907b422600590867b3b315a37b756d265a37b533b035a3943b190b57b462726235a3946d3b0b57b6d6026005
  | 5, 16 => 0xa37526190b5a3756d260b5a33b320b035a3947b4d265907b261c005907b533a265997b463a38590463b270b5a37b756a3b5a3907b58265907b3b32275a3907b5d2657b462726035a37d46260b57b754026005a3997b6d265
  | 5, 17 => 0xa3907b26165a37b3f26225a49026190b5a3907b53265a4906d260b5a37b534e3b5907b4426005a37b75261a5907b4626245907b463b055a47b604626590463a260b5a37b2622155a3902f260b5a39073260b5a39040260b5
  | 5, 18 => 0xa37b26190e57546260b005a37b6d260e5903b3a310b5a3948346265a37b4d26225903b3a190b5a47b6d603b5a3944d260b57b756d3b0057b463a27225906d3b3a0b59a7b403b3a5904d49260b5a37b756b2657b6d3a26035
  | 5, 19 => 0xa34d26220b5907b6d27265a37b6d261257b4026030057b463a20035a39032260b57b463a38035a3887b45265907b49260b5a39b4d3b0b5a390533b385a4907b423b5a39053260b5a37b2619035a37b6d26035a394462a265
  | 5, 20 => 0xa37b261a0359a463b3a0b5a3987b6d2659a7b3b3a325a3907b69265a3907b57265a326190b035a37b2619025907b533b0057b46260e005a36d260b035a37b6d26025907b5e26005a34d3b0b035907b2726195a37b6a3b035
  | 5, 21 => 0x7b6d3b03005a3907b261b5907b6a3a265a3907b3b1459086463a385907b4627205a37b6b26035907b4638275a37b6d4e265007b4627224a39026150b5a37b75260f5a3906c260b5a3907b4a265907b5a26005a3907b5a205
  | 5, 22 => 0x907b463a2a5a37b26221c500a346292647b6d603a265a3904d260b5a4947b46265a3904a260b5a4897b46265a37d7b4226546260b030057b462602005a39067260b5a3903f260b5a4907b260f57b262219005a383463b025
  | 5, 23 => 0xa3906a260b5a3907b683b5a3908353265a37545260b5a37b4426225a39246260b5a3907b66265907b3a312050090493b0b4907b3a38315907b423a265a3907b4f265907b3a20195907b3a38195a3907b51265907b6d3a385
  | 5, 24 => 0xa37b45260e57b6046260057b75463a265a37b752f265a39a7b6d265a36d60260b5a37b7540265a47d7b46265a3907b3b365a37b260f03594463b3a0b57b75463b275a3907b261059a7b6d3a265907b6d3a395a49446260b5
  | 5, 25 => 0x7b463b272357b753b3a315a37540260b5a37b26221857b753b3a195a3903b360b57b756d3b3a5a39042260b59026190b005a4907b2f265a3904629265906d260b005a47b75261959a7b463a2059a7b463a385a47b756d265
  | 5, 26 => 0xa37b7553265a3943b320b5
  | 6, 0 => 0xa3837d7b4626600a49046260b5a49f907b46266a37b7a7546266a3907b754026600a4907b6d3b5a3837b463b03600a37546260b5a39f7b7546266a37b464526036a4907b4640266a390463b200b6a390463b380b600a37b753b19500a37b756d3b5a3907b3b38326
  | 6, 1 => 0xa3907b533b500a37b46260e5a390837b40266a39c907b4026600a3907b2618597907b463a26600a3907b5e265a3907b61462660090463b3a0b5a396907b46266a397907b40266a3907b452603600a390403b0b500907b3b3a325a2907b462600600a37b4026035
  | 6, 2 => 0xa37b6d3b035a3907546260b600907b4627265a390837b46266a37b464026036a3907b6d3a266a3907b4d260b6a3907b756d3b600a39b7b3b195a39d907b46266a3907b3b260f600a3907b5a265a4907b6d463b600a37b4626035a3907b6d4326690837b463a266
  | 6, 3 => 0xa3907b4026036a3979046260b6a390837b6d3b6a397907b32266907b464326006a3907b6d4526600a3903b320b500a346260b03500a37b4626025a397907b6d3b6a3907b262019600a37b3b1903500a37b2622195a3907b6d38266a3907b462a266a3907b5a40266
  | 6, 4 => 0xa37d7b463b266a37b462622196907b462620006007b46262200500907b6d3a265a390817b46266a390462a260b6a3908346260b6a390827b46266a37b7546261d6a3907b5a46266a37b7a4626036a3907b463a206a390837b32266a3907b6d39266a390837b3b196
  | 6, 5 => 0xa3907e7b46266a3907b403b266a3907b6d4026600907b402600500907b463a20500907b463a385a3a2907b45266a3907b2622196a390807b463b6a37b756d3b266a3907b6b45266a3907b6d3b036a39046260b04600a3907b2619500a3907b6d26590837b463b006
  | 6, 6 => 0xa37b75463b206a37b46261d036a37b75463b38600a3907b261a5a37b7546260b6a3a27b4626226a38e7b754626600a39026190b5a37b75462625600a3906d260b500a37b604626500a3904d3b0b500a3907b6a3b5a3877b463b036a39046260b036907b6d463a266
  | 6, 7 => 0x9046260b0059f907b4626006907b463b3a0b600a47b7546265a3907b6d3226600907b6d3b005a3907b533b266a3907b6d53266a4907b46260b6a3997b463b38600a3907b6b265a4908e7b46266907b464026006a3907b7a26196a3907b7a6d266907b462622006
  | 6, 8 => 0xa37b78463b5a38e7b4626036a390837b453b6a37b462625036a390837b42266a390877b3b196a3907b4526206a3907b6b4626600a37b4526225a37b6d3b26036007b75463b3a500a37b75403b5a3904626190b6a3a2907b40266a390463b260b6a3906d46260b6
  | 6, 9 => 0xa3977b7546266a3907b794626600a375463b0b5a4907b7546266a37b464526226a3907b46260a6907b463b3a27600a37b753b325a3a29046260b600a3907b260f5a3908b7b46266a37b463b20036a37b463b38036a3907b3b320b6a37b46260b036a3a2907b6d3b6
  | 6, 10 => 0xa39046260b0a6a490837b46266a3907b4526226007b463b3a035a3907b402620600a37b403b035a497907b4626600a37b4026225a3908f7b26196a3837b7546266a3908f7b6d26600a47b462603500a3947b46265a39046260b09600a39b7b403b500a3897b46265
  | 6, 11 => 0xa37b464026226a37b6d603b26600a37d7b46265a3907b6d3b3a6a3904643260b600a39045260b5a39f907b45266a3907b4638266a395907b4626690837b463b3a600a39446260b5a3a1907b46266a3907b6a3b266a3907b6d6a266907b46261d006a3907b4626066
  | 6, 12 => 0xa3907b423b26600a34626220b5a39f7b462622600a37b756d26500a37b3b32035907b6d3b26006a3907b3b20196a3907b3b38196a3907b26190b6a3907b6d3b386a3907b463b2a600a3907f46265a3907b6d260b600907b463b27500a39b463b0b5a3907b2625196
  | 6, 13 => 0xa390837b3b32600a4907b6d265a3837b4626036a3904645260b6a3907b6d3b396a37e7b7546266a38a7b7546266a3907b402622600907b463a26500a3907b2f265a3904626200b600a3907b4026500a37b752619500a3463b0b035a3907b46260c6a4907b4626036
  | 6, 14 => 0xa37b75463b266a37b756d46266007b75462600500907b3b3a31500a39040260b5a39f907b40266907b463b20006a3949046260b600907b3b3a195907b46260b00600907b6d3b3a5908e7b4626006a3a290834626600a4907b26195a3907b7646266a37b7a4626226
  | 6, 15 => 0xa3906d3b0b500a37b261903500a37b6d26035a3904640260b6a3907b7526196a3904626220b6a3907b756d26600a39046260b50090857b463b5a4907b462619600a3907b32265a4907b6d46266a3908d7b45266a3907b7a4026600a3907b53265a37b754626196
  | 6, 16 => 0x907b754626006a390837b26196a3907b7a6d3b600a3907b26155a3a27b7546266a390837b6d26600a3907b6c265a39f9046260b6a397907b26196a3907b534626600a3903b190b5009a7b463b3a5a390463d3b0b6a397907b6d266a39046260b086a39e907b45266
  | 6, 17 => 0xa3908e7b4526690837b4626006a3947b46260b6a390837b46206a3907c7b4626600a3907b4d26597907b4626006a3908c7b46266a37b462619036a37b463b26036a37b6d4626036007b46260300500a3907b67265a4a2907b4626600a3907b3f265a3907a46260b6
  | 6, 18 => 0xa38e7b4626226907b463b3a376a3907f7b4626690867b463b3a6a3907b7a3f26600a3904d260b500a3907b6a265a39b7b463b0b600a37b7545265a3908f7b40266a3907b453b206a3907b2619036a390807b46266a3907b6d26036a3907b45260b6a3908d7b46266
  | 6, 19 => 0x907b2619005a3908e7b40266a3904d46260b6a3907b6a46266a3908f7b6d3b600907b6d26005a3907b4026256a37b754645266a39046261d0b6a3a0907b46266907b46260300600a37b6d60265a37b754626206a4907b4643266a37b463b0b036a37b4626220b6
  | 6, 20 => 0xa4907b4026500a3907b261c500a394463b0b5a37b60463b266a3907b7545266a490837b463b600a37b7540265907b463b3a386a3907b403b206a3908f46260b6a3907b403b386a3907b3b38306a497907b463b6a3907b40260b600a3907b42265a3907b3b26196
  | 6, 21 => 0xa3a2907b6d266a3907b3b190b6a3904626250b6a37b754640266a3907b6d3b0b6a3907b6d60266a390837b4526600a3907b4426500907b403b3a5907b462619006a397907b4526600a37b7546265907b6d462600600a37b4526035a3906d3b260b6a3907b46260b6
  | 6, 22 => 0xa37b462620036a3a2907b26196a3908e46260b6
  | 7, 0 => 0xa3907b463b0b600a3907b462619600a3907b463b26600a3907b6d462660000907b46260050000a3907b261950000a3907b6d26500a3907b462603600a390837b4626600a397907b462660000a390463b0b50000a3907b3b3250000a37b462603500a3907b75462660000907b463b3a50000a3907b403b5
  | 7, 1 => 0xa3907b3b1950000a3907b6d3b500a3907b464026600a3907b46262260000a3907b462650000a3907b4026500a390837b463b600a3907b464526600a3907b46262060000a37b463b0350000a37b46262250000a39b7b463b500a3907b46432660000a3907b452650000a37b75463b500a3a2907b46266
  | 7, 2 => 0xa37b7546265a3907b6d463b26700a3907b463b20600a3907b463b38600a3907b46260b600a3908e7b4626600a3907b462625600a3907b6d3b26600a3908f7b4626600a3907b46261d6a390837b463b26700a390877b463b6a397907b463b26700a3907b7a462660000a39046260b500a39f907b46266
  | 7, 3 => 0xa4907b46265
  | 8, 0 => 0xa3907b46265a3907b463b5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080808080808015555540155555402a88aa802a88aa805500555555555500aa00aa00aa00aa015401540000000002a8000002a80000050005000500050008800aa008800aa01100110011001100088008aaaaaaaa80110011001100110000aaaa0000aaaa000154000001540000028a8800028a88000000055555555
  | 1 => 0x2200000022000000404040415555555480808080808080805550555055505550aaa0aaa00000000141414155555555428282828282828285050505000000000a000a00aaaaaaaa140014015401540028002800280028004550455045504550888088808880888101155541011555420202022aaaaaaa8404040444444444
  | 2 => 0x2a2a2a2a2a2a2a2a5454545444444444a8a8a8a8000000015111511151115112a002a002a002a0045544554455445548aa802a88aa802a915500001155000022222222aaaaaaaa4444444444444444888888880000000111100005555555522220000aaaa0000444400004444000088008802aaaaaaa9100110011001100
  | 3 => 0xa000a00000000001400100014001000222aa22aa22aa22ac4554455000000008888888888888889111111100000000222200002222000044004400440044008800880000000001015501550155015602aa02a800000004044404440444044808880880000000101010101010101020202020000000004000400040004000
  | 4 => 0xa200a000a200a001440000014400000282aa82aa82aa82ad055505550505050a0aaa0aa20222023415541540154015682aa82a800000005055505050555050a0a2a0a2a0a2a0a341414141414141428282828000000005050500050505000a0a00000a0a0000140414041404140428082800280828005000500050005000
  | 5 => 0xa2a200002222000145414541454145428a828a8088008805150515000000000a280a280220022014445444544454446888a888a80028005111511111111111a222a2220000000144454001444540028888000288880005100510055005500a200a200a200a20144014401400140028802880088008805100510000000000
  | 6 => 0xa2aaa0aa0000000145454545555555568a8a8a8a8a8a8a8d151515150505050a2a2a2a22222222345454544000000028a8a888a8a8a888d151510051515100a2a2a0a0a2a2a0a145454140444400028a8a828000000005151404051510000a2a280802222000145450001454500028a88888a8a88888d151000051510000
  | 7 => 0xaa22aa00aa22aa015444444554444446a8880002a8880005510551055105510aa00aa00aa00aa015401540000000002a8028002a8028005500440055004400aa008800aa0000015400440154004402a8000002a8000005454545450505050a2aaa2aaa2aaa2ab45554554444444468aaa8aa800000005155505551555055
  | 8 => 0xaaaa0000000000015541554155415542aa82aa82a802a805550555000000000aaa0aa00aaa0aa015541414155414142aa800002aa800005550000055000000aa88aa88aa88aa895511551154015402aa22aa2000000005544444455000000aa22aa22aa22aa235445544554015402a88aa8888888888d511551100000000
  | 9 => 0xaaaaa0a0aaaaa0a15555414155540002aaaa828000000005555500055555000aaaa8888aaaa88895555111155540002aaaa2002aaaa2005555404055554040aaaa2222aaaa22235554444444444446aaa8888800000005555005555550055aaaa00aaaaaa00015554014155540142aaa8008aaaa8008d555000055550000
  | 10 => 0x5555555511111111aaaaaaaa000000015555540155555402aaaaa802a802a805555550000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xeb7000644d7d0a858ee2ca80c234ec02feff9d97faf9f6fff9bfb7ffff4edbdfd69f9c97f099f6be709fb5f7b74e5b9de7fefbafd3bb6fee9daff99fdfddfaecc2109887c099268c0082a084870c5a04c2109887c099268c0082a084870c5a044200880740912484000000800208180400009883808024080000200405081204c2109887c099268c0082a084870c5a04c2109887c099268c0082a084870c5a0425ee6328132249629d2d591b58d1a0e800000000000000000000000000000000bcff1590ba68d27bf9bfb77ffd46c3db3cef05103a60d073f93d177b784281db148f1590b200d07a711d357f3d4203d925ee6328132249629d2d591b58d1a0e8
  | 1 => 0x25ee633833225962dd3d595b58d3a0f90084001030001002401c104300420019ff7b9ce7cdfdeebdbee3efb4f73cff86da119cc7ccdda69d22c2a6a4a72c5f06ffff676c5f7fcbf7bfefdfbbfaf5edeaff7b04644d7dcab5bee3cfb0f234ed82da1104444c5d829522c286a0a2244d023def67681f66c973bf6d5f3b78f1a5ea3def67681f66c973bf6d5f3b78f1a5ea3d6b04600d64c831be614f307030a582eb7098e7cdfd2e8d8ee2ea84c73cfe06eb7098e7cdfd2e8d8ee2ea84c73cfe06ffff15f4ff7ddaffffffffffff76efdbeffe636c5f7f4be79fefdb9bdaf5eceaeb70636c4f7f0bc58fe2ca88cab5ec62
  | 2 => 0xffff04747d7ddab7feffdff3f276ed9bde9f04547c5dd2b772df97f3b2664d9bda1104546c5d929562d286e0a2264d133def04703d64d833fe7d5f737072a59b3def04703d64d833fe7d5f737072a59bd69f9c97f099f6be709fb5f7b74e5b9dc2109887c099268c0082a084870c5a044200880740912484000000800208180435ef67383322d972fd3d5d7b78d3a1f9148f04103000d032701d1573304201991001041020009010601004602002011125ee6328132249629d2d591b58d1a0e8010062280102090004004800009120200000000000000000000000000000000035ef67383322d972fd3d5d7b78d3a1f9148f04103000d032701d157330420199
  | 3 => 0x1020001000401000400002001100006308020201400100000808810060eb70fbefcfff2fcd8fe2ea8ccfbdfe66ca1098c7ccdd268d02c2a284872c5e06eb70fbefcfff2fcd8fe2ea8ccfbdfe66ca1098c7ccdd268d02c2a284872c5e064300ea6f45972d840640488002b93c24296063680f6609418f604a0848b1a462080000400c4400010240020000200402c210fb8fc29b27cc0182a08c8f8d5a64c2109887c099268c0082a084870c5a04c210fb8fc29b27cc0182a08c8f8d5a64c2109887c099268c0082a084870c5a040000fb8b828225480100200c0d8912640000988380802408000020040508120400006308020201400100000808810060
  | 4 => 0x84631832021142411c104b08c3007900006208000201000000000000810020c294fb9ff29b37ce419eb0cf8fcf5a7dc294fb9ff29b37ce419eb0cf8fcf5a7dc2949897f099368e409eb0c7874e5a1dc2109897e099368c4092a0c4870e5a15c2109897e099368c4092a0c4870e5a154284fb9ff29335ce411c30cf0fcb1a7d0084fb9bb282354a411c304f0dcb127d0084fb9bb282354a411c304f0dcb127d00009893a080340840102044050a12150084eb1b32823542411c104b08cb107d0000ea0b0082250000000000008910240084631832021142411c104b08c300790084631832021142411c104b08c300790084631832021142411c104b08c30079
  | 5 => 0x8803008024000000000000081004148fff9bb282f57a711d357f3dcb13fd148f9c93b080f43a701d3577354a139d10019c93a080b41860102464250a1315148f9c93b080f43a701d3577354a139d148f67183202d172711d157b38c301f91085671832029152611c146b28c30179148f04103000d032701d157330420199100104102000901060100460200201110084631832021142411c104b08c300790000620800020100000000000081002035ef67383322d972fd3d5d7b78d3a1f9148f67183202d172711d157b38c301f91085671832029152611c146b28c30179148f04103000d032701d15733042019910010410200090106010046020020111
  | 6 => 0xc2109897e099368c4092a0c4870e5a1535efffbbb3a2fd7afd3d7d7f7ddbb3fd148fff9bb282f57a711d357f3dcb13fd1085ff9bb282b55a611c346f2dcb137d148f9c93b080f43a701d3577354a139d10019c93a080b41860102464250a1315148fef1b3282f572711d157b38cb11fd148fef1b3282f572711d157b38cb11fd0084fb9bb282354a411c304f0dcb127d00009893a080340840102044050a121500009893a080340840102044050a12150000fa8b808225080000200405891224000098838080240800002004050812040000eb0b028225400100000808891064148fee1b3082f532701d157330cb11bd0000ea0b008225000000000000891024
  | 7 => 0x3def67783f66d973ff7d5f7b78f3a5fb158f66783506d932765d5d7330f325b901006268050609000640480000b124203def67783f66d973ff7d5f7b78f3a5fb3def67783f66d973ff7d5f7b78f3a5fb180104502c44901162500660202205130184637837061942475c584b08f32479296063680f6609418f604a0848b1a462090062680d46090106404a0000b12422158f66783506d932765d5d7330f325b901006268050609000640480000b12420ca94fbdffedf37cf43deb2cf8fef5e7fd69fff9ff29bf7fe719fb5ffbfcf5bfdd69f9c97f099f6be709fb5f7b74e5b9dd2119c97e099b69c6092a4e4a70e5b15c294fb9ff29b37ce419eb0cf8fcf5a7d
  | 8 => 0x42008847449524840240008002281c043deffffbbfe6fd7bff7d7f7f7dfbb7ff3deffffbbfe6fd7bff7d7f7f7dfbb7ff18019cd3acc4b41962502664252a17173defef7b3fe6fd73ff7d5f7b78fbb5ff0184fbfbb7863d4a475c784f0dfb367d0100ea6b05862d000640480000b934240100ea6b05862d000640480000b93424ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffda119cd7ecddb69d62d2a6e4a72e5f17cb10faefcddf2f8d06c2ea8487bd7e263def67783f66d973ff7d5f7b78f3a5fb3def67783f66d973ff7d5f7b78f3a5fb1c8f04503c44d033725d17733062059b180104502c4490116250066020220513
  | 9 => 0x4384fbfff7973dce475c78cf0ffb3e7d4300faffe5973d8c465068c407bb3e35420098d7e495348c425020c4072a1e154384eb7f77973dc6475c58cb0afb3c7deb70fbefcfff2fcd8fe2ea8ccfbdfe66cb10faefcddf2f8d06c2ea8487bd7e266b60eb6f4ff72dc58f604a884ab9bc664300fbefc7972dcc0740688c0fb93e64578fee7f7597fdb6765d5df332fb3dbd568f8c577495f4b6725d15f3326a1d9d52018c576495b494625004e0222a1d15c310faefc59f2f8c06c2e88487bd7e24c310faefc59f2f8c06c2e88487bd7e244300faefc5972d8c0640688407b93e244300ea6f45972d840640488002b93c244300ea6f45972d840640488002b93c24
  | 10 => 0xde9f9cd7fcddf6bf72dfb7f7b76e5f9fda119cd7ecddb69d62d2a6e4a72e5f177fefef7f7ff7fdf7ff7d5ffb7afbbdff7fefef7f7ff7fdf7ff7d5ffb7afbbdff5a018c576cd5b495625006e0222a1d17
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x110949040020002200000004a8001708bffffbfddfaa39e7b402ff4ffa521400bffffbfddaaa39a7b0003f4ff8001440fffffffddafaf9aff1003fdff8881400bffffbfddaaa39a7b0003f4ff800140000c220d0d2822000a000230250001400826d00851a8831223000020938001000aa128201988a0985b0000d4b100000003d9bfb7dc82a09a780003d4fe800000039094905082809a600000c0da8001440fffffffddafaf9aff1003fdff888140086f6b2f8d2823001b0003342500003083d92fb78c52208c58402fd46c252030800000000050000400402c000025203082c92b278c50208c58402fd4242520040ff3ddf2d0878d9af51001cdda888
  | 1 => 0xe8c2400004022055c618413100b001895842ff3fdf2fb8fadbaff1211ddfb889584282128202b0c24201f12101c21009b480fffffffddabfbdbfb0103f7ff980b48000c220d0d2872410a01023225100a4c0fffdfffd4a7dfdbf51103efde988a48055ed7dfc4235b43a00103234e980a48000c020d042052410001022204100a0c0ff3ddf2d087dddbf51101cfda988a0c0400004000055c418411000b00188a08040000400001584180010003001801400bffffbfddaaa39a7b0003f4ff800000039094905082809a600000c0da80003083d9bfb7cc52208e78402fd46ea520040ff3ddf2d0878d9af51001cdda888000039094905082809a600000c0da800
  | 2 => 0xfcc2d7fffffef2f7f63bf13133f6f989fcc2c6f6b6faf2d7f619f13133f25189fc8200c220d2f2872610a03123225101fcc2c6f6b6faf2d7f619f13133f25189e8c2400004022055c618413100b00189fcc2fffffffffaffffbff1313ffff989fcc2fffffffffaffffbff1313ffff989fcc2c26d04873addf73a713102b93989fcc2fffffffffaffffbff1313ffff989fcc2c6f6b6faf2d7f619f13133f25189fc8200c220d2f2872610a03123225101fcc2ff7ddfaf3afdffbf71311efdb989fcc2c26d04873addf73a713102b93989fcc2c264048232d5f618713102b01189e8c2ff3ddf2f287ddfbf51311cfda989e8c2400004022055c618413100b00189
  | 3 => 0x4b3f00000002250002400eefc00006774b7f00000002254042404fefc080067f173dbffffbfddfaa39e7beceff4ffe76173d00c220d0d7822040aecee3025676033d390949050d2809e60ececc0dae76033d00000000050000400ecec0000676003500090005080801220acc00092c24033d00000000050000400ecec0000676033d00000000050000400ecec0000676173dbffffbfddfaa39e7beceff4ffe76173d00c220d0d7822040aecee3025676033d390949050d2809e60ececc0dae76033d00000000050000400ecec0000676033d280000010d0809c40ececc090676033d00000000050000400ecec0000676033d00000000050000400ecec0000676
  | 4 => 0xebff400004022555c6584fffc0b007ffe8f7400004022055c6184bfd00b005ad5f7fbffffbffffea7be7ffefffcffe7f5f7faad2a2d3ffca6bc5ffefefcb567f5f7f86f6b2faf7c27241ffeff3c2567f5f3fbffffbffffaa3be7beefff4ffe775f3f00c220d2f7822240aeefe30256775f7faa7f8287bfca7be7ffefcfcb3e7f5f7faef6b2fbffca7bc5ffefffcb567f5b7faa128203bdca4bc5ffefcdcb167f5b3f00020002b5820240aeefc10216775b7f820000033dc843407fefc089167f58778200000338c843007bed0089142d5b7f82128202b5c24241ffefc1c2167f5b7f8200000235c042407fefc080167f4b7f00000002254042404fefc080067f
  | 5 => 0xfcf7c264048232d5f6187bfd02b015adfbffea128603bddfcfddffffcdfb17fffbff40020402b5d7c658efffc1b217fffbbf00020002b5870650aeffc1221777ebff400004022555c6584fffc0b007ffffffc6f6b6faf7d7f659fffff3f257ffffff00c220d2f7c76650efffe3a2577fffffc6f6b6faf7d7f659fffff3f257ffffbf00c220d2f7872650aeffe3225777ffffc264048237d5f6587fffc2b017fffcf7c264048232d5f6187bfd02b015adebff400004022555c6584fffc0b007ffebff400004022555c6584fffc0b007ffebff00000002254546504fffc0a0077febff400004022555c6584fffc0b007ffebbf00000002250506500effc0200777
  | 6 => 0xffbf00c220d2f7872650aeffe3225777ffffffffffffffffffffffffffffffffffffeef6b6fbffdfffddfffffffb57ffffffaad2a2d3ffcf6fd5ffffefeb577fffffc6f6b6faf7d7f659fffff3f257ffffbf00c220d2f7872650aeffe3225777ffffc6f6b6fbffdff759fffff3fb57ffffffc26404833fddf7587fffc2b917ffffffea768683bfdfffddffffcffb17ffffffc2660482b7d7f658ffffc3b217ffffbf00420082b7872650aeffc3221777ffffc26404833fddf7587fffc2b917ffffffc264048237d5f6587fffc2b017ffffffc26404833fddf7587fffc2b917fffcf7c6f6b6fbfadff719fbfd33fb55adfcf7c26404833addf7187bfd02b915ad
  | 7 => 0xffffc264048237d5f6587fffc2b017fffcf7c6f6b6faf2d7f619fbfd33f255adfcf7c264048232d5f6187bfd02b015adfbffc2128602b5d7c659ffffc1f217ffebff400004022555c6584fffc0b007ffebbf00000002250506500effc0200777ebff400004022555c6584fffc0b007ffebff400004022555c6584fffc0b007ffebff400004022555c6584fffc0b007ffe8f7400004022055c6184bfd00b005ade8f7400004022055c6184bfd00b005ad5b7faa128203bdca4bc5ffefcdcb167fffffffffffffffffffffffffffffffffffffc6f6b6faf7d7f659fffff3f257ffffbf00c220d2f7872650aeffe3225777ffffffffffffffffffffffffffffffff
  | 8 => 0xfcb700400082328526102afd02201525fbffea128603bddfcfddffffcdfb17fffbff40020402b5d7c658efffc1b217fffbbf00020002b5870650aeffc1221777fbffc20004033dddc7587fffc0b917fffbffea128603bddfcfddffffcdfb17fff8f7c200040338ddc7187bfd00b915adf8f74000040230d5c6186bfd00b015adebff79094d072d7dcffe4fffccbdafffebff400004022555c6584fffc0b007ffebbf00000002250506500effc0200777ebff400004022555c6584fffc0b007ffffffc6f6b6faf7d7f659fffff3f257ffffff40c224d2f7d7e658efffe3b257ffffffc6f6b6faf7d7f659fffff3f257ffffbf00c220d2f7872650aeffe3225777
  | 9 => 0xffffea7f8687bfdfffffffffcffb3fffffffc26f0487bfdff77affffc3bb3fffffbf00420082b7872650aeffc3221777ffffc26d04873fddf77a7fffc2b93ffffffffb6d4d873ffdfffe7fffcebdbfffffffc26d04873fddf77a7fffc2b93fffffffc26d04873fddf77a7fffc2b93fffffffea6d04873fddfffe7fffceb93ffffcf7c6ffb6fffadff73bfbfd33fb7dadfcf7c6f6b6faf2d7f619fbfd33f255adfcb700c220d2f2872610aafd23225525fcf7fffffffffaffffbffbfd3ffffdadfcf7c2ef24d7fadff73afbfd23bb7dadfcf7ea7f8687badfffbffbfd0ffb3dadfcf7c6ffb6fffadff73bfbfd33fb7dadfcf7c26d04873addf73a7bfd02b93dad
  | 10 => 0xffffc6f6b6faf7d7f659fffff3f257ffffbf00c220d2f7872650aeffe3225777ffffc26d04873fddf77a7fffc2b93fffffff4040048237d5e6586fffc2b017ffffbf00400082378526502effc2201777
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x10840000000841c000000420a000000210400000010810000000840400000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x488080000020420000001020e000000810500000030840000001841c000000c20a0000006104000000308100000018404000000c200000000410800000020838000001041400000082080000004100
  | 2 => 0x68840000003441c000001820a000000c1040000006081000000304040000018200000000a1080000005083800000284140000014208000000a102000000508080000024420000001220e0000009102
  | 3 => 0x26081800001244200000090210000004810700000240828000012041000000902040000048101000000908400000040420000001c210000000e107000000708200000038408000001c202000000e100
  | 4 => 0xc461040000603081000030044100001802207000080110380002120820000100841000000d01080000048084000002344200000118210000008c1070000028084000001344200000098210000004c104
  | 5 => 0x1a031038000d008820000680440e000304820400018041028000c0108100005118410000285020800014241040000a030810000500c410000280620700014021040000a01081c00050044100002802207
  | 6 => 0x20021040001000882000070a041000038482080001c241038000e028820000701440e00038062080001c031038000e010820000700840e00038022080001c011038000d12081c0006820410000340a207
  | 7 => 0x2c0810400016034820000b008410000548c208000280910400014018820000911841000048482080002407104000120308100009014410000480620800024021040001200882000080104100004006207
  | 8 => 0xaa0510400055008820002a11a4100015010208000a2061008005102881c002880440e001408c208000a006102000500088200026018408001200a207000900110380016230820000b0a04100005848208
  | 9 => 0x1a801104000d102881c006800440e002500e208001280690400094018820004a008410002400d20700118241040008c12081c004601440e002300620700118021040008c01081c00460044100023002207
  | 10 => 0x1181540a3086c0040818425051008c1c008a8044100045048208002280310400114010820006a8144100035049208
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
private theorem wireChecked_160 : ∀ i, 160 ≤ i → i < 165 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 160 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 165 → wireOK i = true := (range_split (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64)) (range_split wireChecked_96 (range_split wireChecked_128 wireChecked_160)))
def wireS (i : Nat) := if i < 165 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 165 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 165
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
  | 4 => 52
  | 5 => 653
  | 6 => 686
  | 7 => 34
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6062258f4e416a7eef80593ee147780ead0bc16e9710f9fe73f9020e70fe974de289716dd4c9fc4dc892431dac6688cd96b62edd74804add084108fcf1dbe57c9496189c2fd9d79c135a483ba04151cb5a1f77bb16a2072aaea72609ff32fc2934010e091fe0c1e90b9d9a88f5ed40986fbfc158658257283d1ee3a8276e89b7f3cd2a57e682b48750f3594727f5d287254e73764a71c336480ba04626672b04bd890f94b2d4f0746c0cc914565a28c3e340a723d03efc836c377ee337d9e830f70be2e09e5c2d301cc0215001be4e1
  | 5, 0 => 0x184bbfa117b655ee1758cceb172f04a815d6008215b9482615861055157d21601525d92914d0c96312ffd91d12ed6dda12ca97e01210bf4411abeee711a5dc5211a4d37e119d529b1169b7f9113c6f3e11100f441089feb9106327ca10424cfc0f8731a20f316e9a0f2836a20f202dcd0e3116ec0daa56720d30fa210c99170a0c57b5f60b9b72f30a47193a09eb55bf09014b0c08a6e86508710981083179fb0783e91f074be2c60736cb8706f582f80659a355058396cc048bae9704333e01042cdcf70404609303fa03af037e9c9a033d054702e5783202bea143021a6a1501e2ab1b01ad06c90182d21a017ba746017ac10701566f42013faa990052012a
  | 5, 1 => 0x3056bfe32fef427a2fb840662f72d8bf2f687b5d2eeebe052e890be12e5965352e09dc2e2d6af1b02cfdf0dd2c9d68552c7f02652c78f4922c5cb3472b4f73b22a764f342a6d853929d9254929b24519298cdef628ce59bf28a56bc8287c1364272024762712ee73263206e42628ceec253f468124ec891f23d29ff222c20263226651e7222da05b220fe44d2193544721873cf6214303ae211615c8210b4c482108876c20b4deae205633562034be7f1fd7dc591f80c55c1f50756e1edbc10e1ed2a7e01ec84fb41eb495cb1d0478971bc820c71b1761041ade00e41a3d9d911a38b10619d9e8c6190da00418e1198a188d805d18844865186eb3571853718e
  | 5, 2 => 0x489fd9ef489c105548871a09481466654620f348460942b144d3e70844c5eda944406da44439523b439e009f4374422c424c9f654211c34a40d8b6083fd26d863fba73d13fb019833f7531833f70576f3f6de0e93ed1972e3e3c1b333e340a723dbdc3b53d940e7d3d8dad733d5cc6ed3d513e073d4ff7833c816be53c6315b53c2d92683b70f74f3b0dd7453adf72b03ac7e3223a18306939b2d1a639a9b8e5396379e2393907da38e19b7b38314b9c37de023b3756cba036ab5cee36a63a3636575c6b3641815435f97a1835989bb6354b34973510939d34d2178e34b6edfa33d373a033cf44e832368b6a320b92fc31fb0c6331c95a6231642d0130ba8b60
  | 5, 3 => 0x66d13a126653dc1a65bb0c0265a420bc654eacc8651aa8af64b7f5fd62ff206962fa474962c5624061961a2b6195794261920126615e1e5c615de03e614413c860cc1ec7603b1f165deebf315dc8ac705c6ccde15c42ae815b6709d75b39ea855a73e08a5a7316ec5a643cc059fd38eb58d8adf75815664757700d04576440175710a78956fda6de56ba39ef56787e1156654913563e02bf55c798e155aae9f9556108ad5520dbb953faccc553dd65a853c5d61a52efd68852e69cbe52a31f8c51f6471f518c4292517611705152188a512f3e945122698c510640824e7d3c8f4d9563fe4d0de8544c04f6ea4a9270674a70dfc04a15e6f549157dd648c4111a
  | 5, 4 => 0x7c2174707c2054f57bc9e75b7b1d87de7ac71a447ab684097a7c58827a6793867a39868479b910d27992557f796caeff7896118c7864b719784ac25f7837fb537808f39e7739be657731c92f77022bd076e5f458766d7b03766569f0763839c6761bf74175f4d99075d1e975750af48174eba03d74c44af574bbd6dd74ac1d027431cb5673c997d372bf2f3672533a8b7221fe72718c3285710f12027105da0a70b7e27f70a669f77062330f703903af6fb82ce76f3687ad6ea9acbf6e70a54e6e1f98ee6de9f1be6d90091c6c8eec1f6c87a11e6c56590c6bc445eb6bb70f146b81cdd769e7350869afb2fe692c20a6690b839b683717d46808c3476735fba7
  | 5, 5 => 0x94a103649453c22193c5263a93c50d3c93787a54935e0967935ce46093220cba91f03dd191c85d2091bf25289171ef869092edc9902d822c8fb0f2268f5d702d8f362cbe8ee2d0958ed27c8d8e525c5e8e4fd1ad8e0a48528e047f228dd2e3aa8d28b0c58cfe93a48b9ad4e88b718f9a8a8d24a18a68fe1c8a00d29d89cb315b89a164cb895c691d88db6d9888a6787188564ee58839d20b87de0d0b86c2ae78867457208609b886860715e785d3f3cd857d86338484d7f78412018a82ee67428261e4568233d6be81df1bc5818b578e814c0ae280e69ac080a4d589803051ef802e5d237fc98cc67f86773e7f5a0d1d7eb07ebe7da1c7247c4eb4cb7c2c432d
  | 5, 6 => 0xace34762ac1fffb2abb1ac5caba36a78ab466fbfab0301abaa6fe27eaa4b3047aa489c2aaa34e5a5a92b7524a929efd4a8f31d29a8ab8f76a8994e5ea85e301fa7d06f85a7bdd22fa7b862a3a6aac423a584940ea4cfcffba4c3d815a4a71fb9a45f1f33a3883e73a368d276a34c1a1aa304c2b8a2f27165a2efb56da2ed21dca2e8b622a2559a99a160828da113d0bba1016ae7a0f4df63a032836b9f908aa79f69c9dc9f514db39ed8293f9e7b792b9e745dc29dac648b9ce2bad59ca6a9c09c914d289c7703149c277a0d9c1f92449a894a869a13dc1c99d21fb999627ca0992e44e7987600a997f3098397d74068968fef5696218b93951f676894c7da53
  | 5, 7 => 0xc8766884c8515175c80fcf4bc7dbdc39c6f64bd6c6a127b5c66d559dc6330426c61234d9c5c2b4fac4d7d7cec4961bf0c482e6f2c479aefac41f9962c3abbc83c19aa287c0b706cdbf93af4fbf4cdc73bf34a072be5b56b3be0625d9bc58b155bc2de12fbb94a73abb7c9837bb0e996bba9635aaba87cde9ba5e7585ba459516b95632e3b94fd1d9b94db06cb81347f4b7ed22b1b79fb4a5b7331bb5b6cffbabb6a4b7e8b69f1979b67050d6b60a2f3cb582fe81b574f60cb3699f17b25e0b83b2314d82b2020ceab1b2ae18b1a6a1a8b0d2b803b0aab1d5b06a3d44b01b760eafb4dcd5af8de24eaf3456dbae44ed1dae3e4d01add811b0ada26d5ead61660b
  | 5, 8 => 0xe412776fe3347aabe3289260e31f38bfe2e8a2a3e24f6935e1da73cce17e39ffe1745b7ce102feaee0d2cbbedf77c61fdefc1a2bde757f0eddd5cac6dcd2de9edc2e985ddc272da8dab665acdaac89fedaa7afeadaa6733bda891e2fda7e7276da60ad6ada428d85da06fb8ad9e1e3cad9b4f9c5d991c51cd97d62f9d96b62edd964ed25d9648757d8afeec8d8035569d7db9ec2d6b64929d6a84fcad660172fd556a44dd54d3ad2d4851b88d479b903d3fc9483d3c1be9bd3b6bb60d396e22dd31bba89d2bb1829d2276d79d1e51914cf7dea25cf59316bce9be570ce5bb87cce4577d6cd750b4fccaa4543cb1b69fbca7fe923ca0cba27c9c0645cc9196906
  | 5, 9 => 0xfb61e900fb464ea4f9d79e54f98f4f5df98f2d79f98aca93f989666ff96939e6f9185dc8f8d50c9bf894e9e0f83e7c46f81f9583f81d5dccf80fbfbcf77a06fcf7689510f6fd0ad0f6e72810f5fbaaeaf5aa6f67f4e04c57f43b8765f4277b8ef3a2fb01f39b2412f3746347f35ed2dff340807df2ae80e8f29d7ffbf1b6fdf6f0331bb6f006e0c2ef936734ef69a8c1ef54a564ef0a9841eeb19fffee2510a2ece7f7b7ecd4b2a0eb7a514deb1d88d2ea85536aea80a9a2ea35da57e8e4b823e862527ae7e3133be7665de4e759804ce7436acee73fdd39e73f9020e726d19fe71ef8c4e7033ddae7009207e5a8383be5886e03e54f670ee498c18ce43062ad
  | 5, 10 => 0xff86556dff7d14c4fe38bb2dfdf6ec6cfd8ef810fd7b0e0cfd5e55b0fd53ca9dfd24a529fcec79c0fcd3ed26fc27e631fbe60d19
  | 6, 0 => 0x16c765e616c23c9a16c101f216a637331601994c15ce39f31546d1e91539161d1499ba7413677a971355d8d1133c174a12ad228512863f2612777e3312461eb01215da9d11d3e78111abeee7112e215911100f4410dcc651105a04cf0fda308c0fd3fb870fcbd32f0f9f7bc20f968ca50f0569e00df60a700def5e8e0d603d620d448b8c0d397a5d0c99170a0bd496ec0b5e997d0b1203990b0f7ecd0af5f70b09e2d5320961e665095110c20944073408b10ea8083179fb0814c19f078fb2c106c62254067e1c33058e27a904a64810044efdf1040787cf0378f85202e578320258152c024652ac01e2ab1b017ba746013805ee00cbda6200ca22c6005183e9
  | 6, 1 => 0x2bb691f42b8310e12b28e93b29fd525229b2451929a6e4b829804a332930b17328f4912f28ef7fdc28d6cd9d27dd5e9b27965c0826448e61262eed1925e21e98255616f824a6f0f82453ce19244abdba23f2eb4b23e195862386b28e22dd9ca422db36ae2206e6a821f898c321f12bab20f8cee720f4878d20b8053b20b4deae2051a90c1ffbe6041fa458ef1f9f9ad51f6dba861ec46d371eb82cc01e62e5091e5dafe41e3a88031e20ac6f1e03f1c71dec13431dca3ed51d2a58f21ca9f0671bc1fa9d1bb9fccc1b5608241b00e5411af76f701a3d9d911a38d81419b565d918ee2d62188d805d1884486518663a09185a603a1816456817dfa02517b72a43
  | 6, 2 => 0x4121e2c040d8b608401d28273fbf32953f2ed2b23f1c20c33f087e6b3eeef8253eb210d13ea55e613d28e4263cf3eb283cf2050b3c5737783bd373e63ba36ba43b70f74f3aec76c238e4373238b07bfa389af75a38289a4e37ee6bc1373ff1bb372f608136fc7e4e36f9648336c831cd35f97a1835e61fde35cc4be13584a3573583ffcd34d9924a3430462c33f562683394896a3330c95132c74bce320b92fc31ca256331c95a6231888e10317f56183173b69d310fd5dd30d7a01830a2e4e0309c0ce32fb840662f8dc5592f5d5ce72f4107442f14afd72eaacdd32e890be12e5c8bc22debba182deafb612d8b32a72d26624a2cac6e8e2c11c5de2bbef35b
  | 6, 3 => 0x5bf046185b879a1f5aa8de4d5a7c86e05a55580959178ffd58ee4f3f586bdc58581a250b57b003c9572ec527570b4f6456b46ade567aea5b566a07d755dec5fa55d6a59b5592dd68558e0723556108ad5538379e5520dbb95485f4a05472438a546878095455c9be53dce14351a32d7250790f2650495e374f6d0dd34d9563fe4d54d3a94c89cfa04c8498174bf9ce0a4bd84eaf4bb9f4bf4b8fe0c14ac8185b4a8681084a7d49104a759e844a70dfc049b849b348e9f6c248ad984f4815e8f948066372475292b04708af1f46c3f18245394cc4446cb8544391d65542d60a6642cfd01e42a4d7b04236b408422d7c104224afd7417e52fb41782dc6412a6f45
  | 6, 4 => 0x763839c67557c264752b6af7749bba1274685c7d730b78d6726c9bd0725c78907194facf7132935570ab74437096d61c7075b30b6fc7bc226f506ea46dfa3c5a6dbbe0386db4f8616d6779ef6cd73de56cadf69b6c5211896c21c9426c148a4b6bf9cc2c6be90c3c6bd76a766b2eb42a6af18b056a6c73d469d4707868f17cbe68e5567068cf34176807e6cb67ad30e9679867226786fb8567852a306769268a674719b666e02a4266a04211662b8017651aa8af63aa4e6363891b3c6304fc6862c4cd10624f4f13620f56246192012661917c20616ad6cd60cc1ec7608a9f4d607f7a1e5f32b75e5e934d325e8fcdf15e5d17965e0f38715cf26ea15c42ae81
  | 6, 5 => 0x8e5874b58da777998d99ad0a8d4e1e7c8c76f40d8c4c71fa8c26b56e8be7ff488bbdf6198b32a04a8b28f30d8b03fdee8acb39db8ac78e468a016f8989df987c89d79aab899167828973a603895342da89177112884d673a884046a38730977f86e09c9386b9d33085dd984185d3f3cd858596f4857d863384e503c584dfda79830aa64882ee674282e3411b81d9896c81c4e1d48176b9758159b5298082a451804d91ff802e5d237fc98cc67f5a0d1d7c4ebb707b62296b7b4d420b7b35d1fe7b0bbbd17aaf39cc7a8fc3797a3986847a2fde8079c09e62797a2a45793996e078fa3c7578228bab7811912077fda36677049cf476ceac8776a3493a766d7b03
  | 6, 6 => 0xa4310341a403bdbda3b649a2a349aa00a32e317ca2a8f4e7a292d48aa2130047a1bc92ada1ae3550a067ae8ba02e17639fe7c3429f9cf3f79e8d53559e7b792b9d7afac69d324db69ca6a9c09c886d839c0957f79be701279b3e33919b2669559a428a999a2f63bd9a1b218f9a13dc1c99ffdb2c99f2e1fe9953c1c499063d9c98b6ee84988dc7ea98029d5f97a0fc319761a335975c945895b86a169549d1979490e4e7943ae17f9428b4cd9409aec993e87af793dd575c93ad2cc4935ce46092ac877d92ac84e792786079927746409233e60a91ff336591522d51914a00fb9098614b90248487900ec98a8f4fdf338f49c3728efe3bb08ed27c8d8e867de0
  | 6, 7 => 0xbab92fbebaa76d7fba6b48c4b9f5ec8eb9ec6872b9ad7ea0b972ba21b8e5b63ab89ae6efb88e7d9fb8817721b81aee53b8160dfeb7b44903b652e896b56914afb5454a16b4bffec5b3201203b29a675cb28a5633b27bb531b25ab3acb210874cb1501ca7b0f837f5b0da38ffb099dacbb0588846b0030e90affbebbeafd72382afb786ceaf7502f0ae23274aae07699aadd811b0ace34762accfaeb0ac1b3a35abb1ac5cab97c7faab261b9eab118907ab0fa2eaaaa6b8c3aa489c2aaa3cc25baa01f449a9ad1fc7a98e952ea92b7524a90a14a1a8889954a7fd0293a7d06f85a7b09c14a729340aa71b783ea6c29ad1a697cf7aa60c09a0a59251bda48f84a6
  | 6, 8 => 0xd35a8fe7d2ee1009d26519f1d2632d1ad2170171d1ff8a48d15793a4d1504b81d1229a47d1034ca0d0c273b1d02cf403cff6be27ce399999cdc70e88ccbfe68bcc5f1ea4cbafa7ebcb28ecefc9e514d6c962aa3ac92e3ef1c92253dcc911c2a2c872f5e8c8708d19c7c68884c7aeae02c7a494d5c79a7315c687a8a4c66c2e58c6330426c60c4bd2c48f5042c482e6f2c35a0dadc2a3927fc1fa7f22c18ac965c127a90ec08d2ff4c0272702c0125ca2bf6d94c8bf6d3df6bf16e425be66fc16bdc126debdbc89f9bdb6f6c4bdadbeccbda1e105bd657302bd4a6355bcb6dee2bcb43c9abbdfb473bbc468fdbb3a59e8bb1b2331bb131394bad6f350bad1e1fd
  | 6, 9 => 0xec54b6c0eb7b5f4ceaf9f21eeac37739ea7f712fea4e3e79e96adfeae8fd0243e8ccd7abe8572463e7de3c41e7c1281be70fa72ae707fc9ee6354671e61b3eafe5bdd983e4f8f974e4ddeb65e48dcfade4707366e455d7a5e412776fe3fe4f6be36f554fe12916b5e106bd8ae0a9b7a8e00ece27df97d28adf87792adf3735cadec720cedddc302bddd5cac6dd6e0c83dd2e4048dd17039adc61c7c0dc5800a5dc3fd92bdb8517cedb4b17dddb3abdd6dacc58e3da363fe2da06aa1bda0547a8d9b4f9c5d8a653a3d86d9421d7457652d710ee77d70f1a9dd6ff9e6bd6f3a79ad6619eadd6177c6fd5cacec8d4675f3bd4191629d411068cd3cfd4f5d3ced3b0
  | 6, 10 => 0xff8f8d65fdf6ec6cfdd6f5e2fd676151fd38dddbfbc5db42fb88c0a7fafa2682fa3e2452f9fa44e7f9d09c13f98f2d79f97ac943f94690ecf9219bcdf8c28c63f882a432f80de238f7f2c500f7af0561f744894cf70f6671f6e2df4bf67be79df60776e8f5fbaaeaf58cb084f5584717f4d7710ff4881ecef438b0cef4116b4ff3a334d3f39b2412f31d601ff2b71123f1e2ab49f115197ff0423d89f03f79b7eff19a92ef761211ed559ffbed2bffb1ecdc9aa5ec8b406e
  | 7, 0 => 0xfd6d7d12f9219bcdef945754ea4e3e79e96adfeae8572463d1229a47b9f5ec8eb89ae6efb88e7d9fb0c2758fa4e5cfaca21300479c0899409409aec98973a6038159b52980241e067d2307bf5f32b75e4a759e8442a4d7b04236b4083ee0119036c831cd32c4db0d2957f7c720b8053b1a38d81412ad22850f0569e00c99170a02274ca801faf53b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6562c76155c2c15a8875c4e0015a85b9d858b763f2c000c87004e0010874e00765b2915765d300b56a61025a713155c0989565a
  | 5, 0 => 0x986400292650290b020c0907094c5e25000b890b7916170b576f2b160a069d080d50294b891a0c7e198930109611269203a64c2c367d02103d4f30990e312539
  | 5, 1 => 0x19a40a0d2c0c150b062b2b0c3c50322900909a0a0a1589236b53170d65100068300990050a832462002b0e0c181500508995920c03502810899d18140a2a17
  | 5, 2 => 0xa332998183027000b2b8f896300882e83507b006971892c654b0084705c0c10150c4d0930068e026018012939171f09390c8f09000a894c501c900e50770210
  | 5, 3 => 0x489904c2045892c00549d2d6d3c900e803b2c232c7c3817102c973830502a09241909904b30065601745a0a8963000a29100e01890a209502832a63720a1505
  | 5, 4 => 0x23096c1023002d86272c832640003a1390632c1261070c2c0d290b269d0b1f892c590da64c9339000c4c2c0b692d16074c83890d9b0b10101590600b00038d
  | 5, 5 => 0xb0c0b4a6a0a9c153a662400251844100c11007f101000548917300c90632d702c00243b1096500b630e0e359f1c158200390e0989071900a32f0d029003010c
  | 5, 6 => 0x51a24c630c49250c0b1b206b700e0b8e0b1515330e194c040d008907908924628c000026032c9d63123a0f2b9e20040b1502034c0d2a15890063009d186e0a
  | 5, 7 => 0x155f260b308329750000094473320a63839d078900834c295b0b84000c1589815203380615002555290b2c0b11170d0200000e38168934103b0e240a0978942a
  | 5, 8 => 0xa10aa0210989630650000b0b500e7a2c0c0b2d89000d1530901023020e2e2b000a2a94093950000b8940002b1f1a152c7690520b009d2367109e30098a0c0083
  | 5, 9 => 0x83892c0004322a670a0924002a4c2d002c91055800169d2c009f635f830a15a12c128a892a0500000b1617100a2c003a002c30500a032c0c874c038976344e0a
  | 5, 10 => 0xa50c3b8304890a0d100b
  | 6, 0 => 0xa0b013c049d072e0a040c3d0e38010e04000e442b00040e27270e0e261327630e080002250e030a112a440a050e012700390083030a0100003d0100000005
  | 6, 1 => 0xc041d34029d0a04020404170a0e0e000d0a0e162e0c07270b0b0e000e034700162a010b000a0e0e0d01340e189d0e50000b0d000c28421a0e140204892e0a0b
  | 6, 2 => 0xa44893c070e040b0c1827000c050e000000030a1900830007160e0e020a3c0b2b0c010c0023010e0c3400000b0c0a0e4c3c0d0a8989000027000d1a1f13832e
  | 6, 3 => 0xe2e444400440007270c050a030013022b0c07010a1a0c2c170a83440e500e021a0b17890a0e890c0f0b480e0a230b442c0b000200500e0e900e010a0a0d1a00
  | 6, 4 => 0x2e2e00210d3c341c0b0a0a000e000a00190d170a2e0e070b0c0438050e020b0034000c0090000005011a014500630d2e0c0e340a28010e0c3e0e0e340e0a00
  | 6, 5 => 0xe0b03110c0b1a230001000e03270400020c0583130e63054c001f358900000104040338010e450b0a1a2f0204340a349d0c030e0a0b0a440d0c1f2c0e013a00
  | 6, 6 => 0x21010c0c010d23350c50001d04001a0f0189041f000e0390003c0e0018340a002c042105393a00000d0e000e2e0e0c052d000e0c0d243b0c0c02000c9025000d
  | 6, 7 => 0xd02051b03890e0402370e240e390d0e00502a0e270c0d200001132a0e630a0a25000a113c00040b134c0e00440b00890e26041b000a12020c9d0e2e133c0a0a
  | 6, 8 => 0x4c2d0a200b890e9d46040b071d0d0e000b0e0b010a03000e22132d0a0b160c3b270e02130c043c0e02000e200b0100270d0300000d001a130a630e0a00000b00
  | 6, 9 => 0xd00900e0e0e419d0443010b0b1a000300003c010c04050525341d0c2a83274c268902000b12000e0d050c000d0c380d0e0b240e0c010400030304000a0b0e0c
  | 6, 10 => 0xe0e44270513030c000d040000430a4c0a50043c160e0e9d270001000c1e2c89042b3a020b0b630e0203270b90
  | 7, 0 => 0x407070e010705010207070704050e0504000702070e01020e00010702010e080707
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 5 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_150 roots_150 6 s ws hint
  | 3 => checkCutEntry dom_175 roots_175 5 s ws hint
  | 4 => checkCutEntry dom_192 roots_192 6 s ws hint
  | 5 => checkCutEntry dom_199 roots_199 6 s ws hint
  | 6 => checkCutEntry dom_207 roots_207 4 s ws hint
  | 7 => checkCutEntry dom_212 roots_212 7 s ws hint
  | 8 => checkCutEntry dom_213 roots_213 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_214 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_150 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_175 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_192 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_199 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_207 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_213 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_214 goalM u ys) : RunD dom_214 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_214 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 45 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := (range_split z4_0 z4_24)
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
private theorem z5_408 : ∀ i, 408 ≤ i → i < 418 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 408 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 418 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 z5_288)) (range_split (range_split z5_312 z5_336) (range_split z5_360 (range_split z5_384 z5_408)))))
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 355 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 355 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144))) (range_split (range_split (range_split z6_168 z6_192) (range_split z6_216 z6_240)) (range_split (range_split z6_264 z6_288) (range_split z6_312 z6_336))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 49 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 49 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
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
def RootG (s : Nat) := ((roots_214.map (· &&& dom_214)).sublists.all
  (rootCheck dom_214 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_214 roots_214 goal_214 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_214

theorem low_214 : Lower dom_214 roots_214 goal_214 9 := S_214.noCircuit

def dom_215 : Nat := 0xffffffffffffffff
def goal_215 : Nat := 0xf3b3c09133770055
def roots_215 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_215 : Lower dom_215 roots_215 goal_215 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_214

def target (x : Fin 6 → Bool) : Bool := (17560591101913923669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_215.testBit r.val = true →
    roots_215.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_215.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_215, Avail mask256 roots_215 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_215 hfan 0 roots_215 roots_215 rfl hsup0
  set out := (execN C.gates roots_215).getD C.output 0
  have hout : out &&& dom_215 = goal_215 &&& dom_215 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_215.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_215 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_215 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_215).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_215)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_215).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_215 &&& mask256 = dom_215 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_215 = goal_215 &&& dom_215 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_215, hd63, hout]
  have hncT : ¬ IsConst dom_215 goal_215 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_215 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_215 roots_215 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_215, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_215 roots_215 0 roots_215 from rfl) hwsD
  have hL := low_215 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126567__k10_aux

theorem PEqualNP.Outside.V_meta_126567__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17560591101913923669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17560591101913923669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126567__k10_aux.upper, PEqualNP.Outside.V_meta_126567__k10_aux.lower⟩
