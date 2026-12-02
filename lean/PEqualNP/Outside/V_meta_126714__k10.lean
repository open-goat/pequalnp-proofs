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
namespace PEqualNP.Outside.V_meta_126714__k10_aux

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

def dom_159 : Nat := 0x2200220022002200
def goal_159 : Nat := 0x220020002000
def roots_159 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_159
def pairsG : List (Nat × Nat) := [(9, 41), (25, 29), (9, 13), (61, 29), (61, 45), (57, 41), (9, 45), (9, 29), (25, 41), (57, 29), (25, 13), (57, 45), (61, 41), (61, 13), (25, 45), (57, 13)]
def r1sG : List Nat := [0x9, 0x19, 0x9, 0x3d, 0x3d, 0x39, 0x9, 0x9, 0x19, 0x39, 0x19, 0x39, 0x3d, 0x3d, 0x19, 0x39]
def r2sG : List Nat := [0x29, 0x1d, 0xd, 0x1d, 0x2d, 0x29, 0x2d, 0x1d, 0x29, 0x1d, 0xd, 0x2d, 0x29, 0xd, 0x2d, 0xd]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3d3d3d0d0d0d, 0x3d3d3d1d1d1d, 0x393939292929]
def goalM : Nat := goal_159 &&& dom_159
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x93312cdd3a7ba49c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88008800000000022000000220000008000800080008000200020002000200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xba38ff3a3018cfe7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5971028aeede1121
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_159 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_159 goalM u ys) : RunD dom_159 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_159 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_160 : Nat := 0x2222222222222222
def goal_160 : Nat := 0x20222020202020
def roots_160 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_160 : Lower dom_160 roots_160 goal_160 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220022002200, 33, 41)] (by decide +kernel) (by decide +kernel) low_159

def dom_307 : Nat := 0x303030300000000
def goal_307 : Nat := 0x1030100000000
def roots_307 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_307
def pairsG : List (Nat × Nat) := [(33, 41), (56, 40), (49, 48), (56, 48), (57, 41), (33, 32), (33, 40), (33, 48), (49, 41), (56, 41), (57, 40), (57, 48), (49, 32), (56, 32), (49, 40), (57, 32)]
def r1sG : List Nat := [0x21, 0x38, 0x31, 0x38, 0x39, 0x21, 0x21, 0x21, 0x31, 0x38, 0x39, 0x39, 0x31, 0x38, 0x31, 0x39]
def r2sG : List Nat := [0x29, 0x28, 0x30, 0x30, 0x29, 0x20, 0x28, 0x30, 0x29, 0x29, 0x28, 0x30, 0x20, 0x20, 0x28, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x212121202020, 0x313131202020, 0x383838202020]
def goalM : Nat := goal_307 &&& dom_307
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xedbbb65de360adf0c0f2f9d76a107a914d51ab632470b0f8
  | 4, 0 => 0xe360adf0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2b07eb3b19fa8fb27f53
  | 4, 0 => 0x1eb3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000000000302030200000000c000c0000000003000000000000008080808000000010101010000000000c000c0000000000030300000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff1effffae1aae1addf5220a51e500e1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x88c4753475300000311fceeb8acf773
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_307 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_307 goalM u ys) : RunD dom_307 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_307 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_307.map (· &&& dom_307)).sublists.all
  (rootCheck dom_307 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_307 roots_307 goal_307 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_307

theorem low_307 : Lower dom_307 roots_307 goal_307 5 := S_307.noCircuit

def dom_308 : Nat := 0x303030303030303
def goal_308 : Nat := 0x1030100000000
def roots_308 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_308 : Lower dom_308 roots_308 goal_308 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303030300000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_307

def dom_321 : Nat := 0x3000300030003000
def goal_321 : Nat := 0x300020002000
def roots_321 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_321
def pairsG : List (Nat × Nat) := [(28, 29), (12, 13), (12, 44), (61, 29), (61, 45), (60, 44), (12, 29), (12, 45), (60, 29), (60, 45), (28, 13), (28, 44), (61, 13), (61, 44), (28, 45), (60, 13)]
def r1sG : List Nat := [0x1c, 0xc, 0xc, 0x3d, 0x3d, 0x3c, 0xc, 0xc, 0x3c, 0x3c, 0x1c, 0x1c, 0x3d, 0x3d, 0x1c, 0x3c]
def r2sG : List Nat := [0x1d, 0xd, 0x2c, 0x1d, 0x2d, 0x2c, 0x1d, 0x2d, 0x1d, 0x2d, 0xd, 0x2c, 0xd, 0x2c, 0x2d, 0xd]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3d3d3d0d0d0d, 0x3d3d3d1d1d1d, 0x3c3c3c2c2c2c]
def goalM : Nat := goal_321 &&& dom_321
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6c7fdbed41973bd6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000000000030000000300000008000800080008001000100010001000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb338ff393018cfe7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6ab40149d7db2824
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_321 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_321 goalM u ys) : RunD dom_321 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_321 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_321.map (· &&& dom_321)).sublists.all
  (rootCheck dom_321 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_321 roots_321 goal_321 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_321

theorem low_321 : Lower dom_321 roots_321 goal_321 4 := S_321.noCircuit

def dom_322 : Nat := 0x3030303030303030
def goal_322 : Nat := 0x30303020202020
def roots_322 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_322 : Lower dom_322 roots_322 goal_322 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000, 52, 60)] (by decide +kernel) (by decide +kernel) low_321

def dom_327 : Nat := 0x3030000030300000
def goal_327 : Nat := 0x30000020200000
def roots_327 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_327
def pairsG : List (Nat × Nat) := [(28, 29), (20, 21), (20, 52), (61, 29), (61, 53), (60, 52), (20, 29), (20, 53), (60, 29), (60, 53), (28, 21), (28, 52), (61, 21), (61, 52), (28, 53), (60, 21)]
def r1sG : List Nat := [0x1c, 0x14, 0x14, 0x3d, 0x3d, 0x3c, 0x14, 0x14, 0x3c, 0x3c, 0x1c, 0x1c, 0x3d, 0x3d, 0x1c, 0x3c]
def r2sG : List Nat := [0x1d, 0x15, 0x34, 0x1d, 0x35, 0x34, 0x1d, 0x35, 0x1d, 0x35, 0x15, 0x34, 0x15, 0x34, 0x35, 0x15]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3d3d3d151515, 0x3d3d3d1d1d1d, 0x3c3c3c343434]
def goalM : Nat := goal_327 &&& dom_327
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdffd48281c2da791
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000000000030000000300000008080000080800001010000010100000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb338ff393018cfe7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6ab40149d7db2824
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_327 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_327 goalM u ys) : RunD dom_327 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_327 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_327.map (· &&& dom_327)).sublists.all
  (rootCheck dom_327 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_327 roots_327 goal_327 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_327

theorem low_327 : Lower dom_327 roots_327 goal_327 4 := S_327.noCircuit

def dom_337 : Nat := 0x3300000033
def goal_337 : Nat := 0x3100000020
def roots_337 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_337
def pairsG : List (Nat × Nat) := [(1, 5), (0, 32), (4, 5), (4, 36), (33, 37), (33, 32), (0, 36), (0, 5), (1, 37), (4, 37), (1, 32), (4, 32), (33, 5), (33, 36), (0, 37), (1, 36)]
def r1sG : List Nat := [0x1, 0x0, 0x4, 0x4, 0x21, 0x21, 0x0, 0x0, 0x1, 0x4, 0x1, 0x4, 0x21, 0x21, 0x0, 0x1]
def r2sG : List Nat := [0x5, 0x20, 0x5, 0x24, 0x25, 0x20, 0x24, 0x5, 0x25, 0x25, 0x20, 0x20, 0x5, 0x24, 0x25, 0x24]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x212121202020]
def goalM : Nat := goal_337 &&& dom_337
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
  | 0 => 0x30300a0cb5314ace
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xef7af3dd5395ac6a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_337 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_337 goalM u ys) : RunD dom_337 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_337 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_337.map (· &&& dom_337)).sublists.all
  (rootCheck dom_337 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_337 roots_337 goal_337 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_337

theorem low_337 : Lower dom_337 roots_337 goal_337 4 := S_337.noCircuit

def dom_343 : Nat := 0x33000000330000
def goal_343 : Nat := 0x31000000200000
def roots_343 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_343
def pairsG : List (Nat × Nat) := [(49, 53), (16, 48), (17, 21), (20, 21), (20, 52), (49, 48), (16, 21), (16, 52), (20, 53), (17, 53), (49, 21), (49, 52), (17, 48), (20, 48), (16, 53), (17, 52)]
def r1sG : List Nat := [0x31, 0x10, 0x11, 0x14, 0x14, 0x31, 0x10, 0x10, 0x14, 0x11, 0x31, 0x31, 0x11, 0x14, 0x10, 0x11]
def r2sG : List Nat := [0x35, 0x30, 0x15, 0x15, 0x34, 0x30, 0x15, 0x34, 0x35, 0x35, 0x15, 0x34, 0x30, 0x30, 0x35, 0x34]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x313131303030]
def goalM : Nat := goal_343 &&& dom_343
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc0c0cc847f9f54c9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc0000000000030000000300000880000008800011000000110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc2121189e2561da
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfbb3cfdd474db8b2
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_343 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_343 goalM u ys) : RunD dom_343 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_343 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_343.map (· &&& dom_343)).sublists.all
  (rootCheck dom_343 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_343 roots_343 goal_343 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_343

theorem low_343 : Lower dom_343 roots_343 goal_343 4 := S_343.noCircuit

def dom_347 : Nat := 0x33003300330033
def goal_347 : Nat := 0x31003100200020
def roots_347 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_347
def pairsG : List (Nat × Nat) := [(1, 5), (0, 32), (49, 53), (16, 48), (4, 5), (4, 36), (17, 21), (20, 21), (33, 37), (20, 52), (49, 48), (33, 32), (0, 36), (0, 5), (1, 37), (33, 53), (4, 37), (16, 21), (16, 52), (20, 53), (0, 48), (1, 21), (17, 53), (4, 21), (4, 52), (17, 5), (1, 32), (49, 21), (33, 48), (4, 32), (20, 36), (20, 5), (49, 52), (17, 48), (16, 32), (49, 37), (20, 48), (33, 5), (33, 36), (49, 32), (0, 37), (16, 53), (0, 52), (0, 21), (4, 53), (1, 53), (1, 36), (17, 37), (20, 37), (33, 21), (33, 52), (17, 52), (1, 48), (4, 48), (16, 5), (16, 36), (17, 32), (20, 32), (49, 36), (49, 5), (0, 53), (1, 52), (16, 37), (17, 36)]
def r1sG : List Nat := [0x1, 0x0, 0x31, 0x10, 0x4, 0x4, 0x11, 0x14, 0x21, 0x14, 0x31, 0x21, 0x0, 0x0, 0x1, 0x21, 0x4, 0x10, 0x10, 0x14, 0x0, 0x1, 0x11, 0x4, 0x4, 0x11, 0x1, 0x31, 0x21, 0x4, 0x14, 0x14, 0x31, 0x11, 0x10, 0x31, 0x14, 0x21, 0x21, 0x31, 0x0, 0x10, 0x0, 0x0, 0x4, 0x1, 0x1, 0x11, 0x14, 0x21, 0x21, 0x11, 0x1, 0x4, 0x10, 0x10, 0x11, 0x14, 0x31, 0x31, 0x0, 0x1, 0x10, 0x11]
def r2sG : List Nat := [0x5, 0x20, 0x35, 0x30, 0x5, 0x24, 0x15, 0x15, 0x25, 0x34, 0x30, 0x20, 0x24, 0x5, 0x25, 0x35, 0x25, 0x15, 0x34, 0x35, 0x30, 0x15, 0x35, 0x15, 0x34, 0x5, 0x20, 0x15, 0x30, 0x20, 0x24, 0x5, 0x34, 0x30, 0x20, 0x25, 0x30, 0x5, 0x24, 0x20, 0x25, 0x35, 0x34, 0x15, 0x35, 0x35, 0x24, 0x25, 0x25, 0x15, 0x34, 0x34, 0x30, 0x30, 0x5, 0x24, 0x20, 0x20, 0x24, 0x5, 0x35, 0x34, 0x25, 0x24]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x212121202020, 0x313131202020, 0x313131303030]
def goalM : Nat := goal_347 &&& dom_347
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd49ae326
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x33003300000000c000c000c000c11001100110011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc0600e918008d0402211010e18902b052e11f14e19f32ba
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf7bdf7df755ddf2efccfff69cbeff3f5a7bc44d775141e2a
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
  | 3, 0 => 0x88b540cf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_337 roots_337 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_347 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_337 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_347 goalM u ys) : RunD dom_347 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_347 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_347.map (· &&& dom_347)).sublists.all
  (rootCheck dom_347 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_347 roots_347 goal_347 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_347

theorem low_347 : Lower dom_347 roots_347 goal_347 4 := S_347.noCircuit

def dom_350 : Nat := 0x3300330033003300
def goal_350 : Nat := 0x330020002000
def roots_350 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_350 : Lower dom_350 roots_350 goal_350 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220022002200, 12, 13)] (by decide +kernel) (by decide +kernel) low_159

def dom_362 : Nat := 0x333300003333
def goal_362 : Nat := 0x333100002020
def roots_362 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_362 : Lower dom_362 roots_362 goal_362 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x330000003300, 33, 41)] (by decide +kernel) (by decide +kernel) low_337

def dom_370 : Nat := 0x3333000033330000
def goal_370 : Nat := 0x31000020200000
def roots_370 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_370 : Lower dom_370 roots_370 goal_370 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 17, 21)] (by decide +kernel) (by decide +kernel) low_327

def dom_375 : Nat := 0x3333000000000000
def goal_375 : Nat := 0x31000000000000
def roots_375 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_375
def pairsG : List (Nat × Nat) := [(49, 53), (49, 48), (56, 48), (61, 53), (60, 52), (57, 53), (56, 52), (49, 52), (60, 53), (57, 48), (60, 48), (61, 52), (56, 53), (57, 52), (61, 48)]
def r1sG : List Nat := [0x31, 0x31, 0x38, 0x3d, 0x3c, 0x39, 0x38, 0x31, 0x3c, 0x39, 0x3c, 0x3d, 0x38, 0x39, 0x3d]
def r2sG : List Nat := [0x35, 0x30, 0x30, 0x35, 0x34, 0x35, 0x34, 0x34, 0x35, 0x30, 0x30, 0x34, 0x35, 0x34, 0x30]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x313131303030, 0x383838303030, 0x393939303030]
def goalM : Nat := goal_375 &&& dom_375
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4a3613d2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3300000000000000c0c0000000000002222000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fdf268c6aab
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1cfc9129
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_375 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_375 goalM u ys) : RunD dom_375 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_375 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_375.map (· &&& dom_375)).sublists.all
  (rootCheck dom_375 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_375 roots_375 goal_375 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_375

theorem low_375 : Lower dom_375 roots_375 goal_375 4 := S_375.noCircuit

def dom_376 : Nat := 0x3333000033330000
def goal_376 : Nat := 0x31000020200000
def roots_376 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_376
def pairsG : List (Nat × Nat) := [(28, 29), (49, 53), (16, 48), (25, 29), (17, 21), (20, 21), (20, 52), (61, 29), (49, 48), (56, 48), (61, 53), (60, 52), (20, 29), (16, 21), (16, 52), (17, 29), (24, 29), (20, 53), (17, 53), (57, 53), (60, 29), (49, 21), (24, 48), (56, 52), (49, 52), (60, 53), (57, 29), (25, 21), (17, 48), (28, 21), (20, 48), (28, 52), (57, 48), (61, 21), (60, 48), (61, 52), (16, 53), (16, 29), (56, 53), (24, 21), (24, 52), (49, 29), (17, 52), (28, 53), (56, 29), (25, 53), (57, 21), (57, 52), (25, 48), (28, 48), (60, 21), (61, 48), (24, 53), (56, 21), (25, 52)]
def r1sG : List Nat := [0x1c, 0x31, 0x10, 0x19, 0x11, 0x14, 0x14, 0x3d, 0x31, 0x38, 0x3d, 0x3c, 0x14, 0x10, 0x10, 0x11, 0x18, 0x14, 0x11, 0x39, 0x3c, 0x31, 0x18, 0x38, 0x31, 0x3c, 0x39, 0x19, 0x11, 0x1c, 0x14, 0x1c, 0x39, 0x3d, 0x3c, 0x3d, 0x10, 0x10, 0x38, 0x18, 0x18, 0x31, 0x11, 0x1c, 0x38, 0x19, 0x39, 0x39, 0x19, 0x1c, 0x3c, 0x3d, 0x18, 0x38, 0x19]
def r2sG : List Nat := [0x1d, 0x35, 0x30, 0x1d, 0x15, 0x15, 0x34, 0x1d, 0x30, 0x30, 0x35, 0x34, 0x1d, 0x15, 0x34, 0x1d, 0x1d, 0x35, 0x35, 0x35, 0x1d, 0x15, 0x30, 0x34, 0x34, 0x35, 0x1d, 0x15, 0x30, 0x15, 0x30, 0x34, 0x30, 0x15, 0x30, 0x34, 0x35, 0x1d, 0x35, 0x15, 0x34, 0x1d, 0x34, 0x35, 0x1d, 0x35, 0x15, 0x34, 0x30, 0x30, 0x15, 0x30, 0x35, 0x15, 0x34]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x3d3d3d151515, 0x3d3d3d1d1d1d, 0x313131303030]
def goalM : Nat := goal_376 &&& dom_376
def NN : Nat → Nat
  | 4 => 53
  | 5 => 32
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf827048af7a325f6f6f23385eb1b0f73dc7ba108cbff3db8ca470e92c8eeec29c564405ac48f0f2eb95754f2b625618cadf47b18ad4388a7ac2b3cf3a70d7f96a5a5396d9a0cb6ef977d345c962c27f994f00b609426c2128f7c41568f27b708860a930b827a0c74795d89e4790e8ced75a4f13e710b5389604428f5591d5e7056dfed5656d6243655378d3c51a4ba8a4c920d70456b42eb416892383c194aa63a8d59dc39dc676b38ff598e38cb61963834075127a7d4f5262a4be6253c07c01efda89013f5b9700e1b8c650aa44f0a02e36292
  | 5, 0 => 0xffd602a3f6f23385d8975de4d7d031aad50cbfd9b6f0ee3aaf0580edad4388a797bdcb96962c27f993ad31c087a9dd8e830e820e7fcd688c7f9050766c1b4d0761d5cc92604428f539dc676b2ce37dfb299c6e812939789228dd127927a7d4f5226ca2291ebb6ab717e4c2241101ff880b799b570b55417b0aa44f0a08d64b42
  | 6, 0 => 0x7fcd688c0aa44f0a
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x96069247dd48a495d284474e1404752280495d592494a142475548a495d60a469228049e5758495d2ca495a60a4692288495d48a494e3024
  | 4, 1 => 0x95d38b474e300495348a495d50a495a285499d48a496274c495d652495d40e495d38c496075247582804952281475854a448e080495a38c4
  | 4, 2 => 0x9523814958282495e48a474a140495d5ca496374a495d489494e142495228249584ca495b48a496368a495c48a4952283495d285495d34c4
  | 4, 3 => 0x792280495a385495a48a495d30a448a0804
  | 5, 0 => 0x95d48e314095d38c401d48a012575238d5961752296575848a595d48a194095d60a402548e092575a48a595d48a016589d48e59e5752294095d3854025752292575244e5
  | 5, 1 => 0x95d48a214095a48a4a25752296591d48a595d48a0965752287501d48e0100952282495d48a154095d285495d491296995d48a595d48e294095d48e495d48f294095a48e4
  | 6, 0 => 0x95d48e495d48a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000c000000222200002222000088880000000000020200000202000004c4c00004c4c0001111000011110000444400004040000111100000000000044000000440000010100000101000000c0c00000c0c000020200000202000000cc0000cccc000003300000033000000cc000000000000000000033330000
  | 1 => 0xcc44000000000003300000033330000cc000000cc000003300000030000000cc00000044000003300000000000000c8c8000088880003131000031310000c4c40000c0c00003131000011110000c4c4000000000003130000031300000c4000000c4000003030000030300000c0c0000000000003020000030200000
  | 2 => 0xcccc0000cc000003333000030300000cccc000044440003333000011000000cccc000000000003330000033300000ccc00000c0c00003322000033220000cc440000cc440003311000011110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1c101d4420190327982c74b2166846105829402c108000a00000480efffebfffff6fed867d38b4de99530c2271490d30a4104402900a006c338945a21402182013884861878fbf88ef6f18f41e6011d2c811aa65f61f2cfe2fe0018c1449bc5d80010000900081532db0f847f07d
  | 1 => 0x59a09e0d301d01fff7fffb7ffbf7ffce7d76c8744aed84fa6980e817db39f4db21d02b3413c1a603a026f3078f9e46cd3e19fee2d37ee55c309dc5243dc2f867fb8b4dfb9560827014807403e19cee2d31ee17c339d45a21d0238203b8848738460007010806400e080ea2100c81
  | 2 => 0x3ffde7d7fc87c5aeda4fe7ba1fe37db7ffcff6ffcefb6f3e9fe43e0d6692783dc07c17ff9cfeedb1ee95db09fcd343dc3ffff3efff63e6fffcfff76dbf76bed9ffe6db7ee5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x244008232112d1ebc8b8fed2ec8142801070201347af22e3fb4bb970a1ba38096892e143747012d125c286e8e025a24b850dd1c04b44000000000000010214220601210058002a820018200000000000000ffffffffffffffffb77fefb9bddadd6aee9e727a32452a22c31b0b9
  | 1 => 0x970a1ba3809688914a88b0c6c2e4009100208c844801220041190890000000000000000000000000003a7ffd57dffe7dffffffffffffffffffffffffffff6eb5774f393d1add6aee9e727a374fffaafbffcfb00244008232113d3ffeabefff3ee856ac41c72621347af22e3fb4bb
  | 2 => 0x2ddfbeebefefe7ffffffffffffffb75abba79c9e8d6eb5774f393d1add6aee9e727a374fffaafbffcfbe9fff55f7ff9f6d1ebc8b8fed2ee5cb96eae8ede6cb850dd1c04b44
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb1426428af0580ed9cd0ee779c60d1ae9b5365688da21e4b7fcd688c6d501e0c6c1b4d07226ca2291ace52ef0ca64dde0b55417b066f1f79
  | 5, 0 => 0xfcd2f710f4b969f893e484398d0ddba67f5c948968de72514dc077664cf94b2c4a35d95b2a1ca8670ce6e518
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x31fb550
  | 5, 0 => 0x35f410
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_327 roots_327 4 s ws hint
  | 1 => checkCutEntry dom_343 roots_343 4 s ws hint
  | 2 => checkCutEntry dom_370 roots_370 5 s ws hint
  | 3 => checkCutEntry dom_375 roots_375 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_376 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_327 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_343 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_370 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_375 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_376 goalM u ys) : RunD dom_376 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_376 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 53 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 53 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_376.map (· &&& dom_376)).sublists.all
  (rootCheck dom_376 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_376 roots_376 goal_376 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_376

theorem low_376 : Lower dom_376 roots_376 goal_376 7 := S_376.noCircuit

def dom_377 : Nat := 0x3333333333333333
def goal_377 : Nat := 0x31333120202020
def roots_377 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_377 : Lower dom_377 roots_377 goal_377 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000, 40, 56)] (by decide +kernel) (by decide +kernel) low_376

def dom_382 : Nat := 0x3333333300000000
def goal_382 : Nat := 0x31333100000000
def roots_382 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_382 : Lower dom_382 roots_382 goal_382 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303000000000, 33, 37)] (by decide +kernel) (by decide +kernel) low_307

def dom_383 : Nat := 0x3333333333333333
def goal_383 : Nat := 0x31333120202020
def roots_383 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_383
def pairsG : List (Nat × Nat) := [(1, 5), (8, 40), (28, 29), (0, 32), (49, 53), (9, 41), (16, 48), (4, 5), (25, 29), (4, 36), (12, 13), (17, 21), (12, 44), (20, 21), (33, 37), (33, 41), (9, 13), (20, 52), (61, 29), (56, 40), (49, 48), (61, 45), (56, 48), (60, 44), (61, 53), (57, 41), (60, 52), (33, 32), (12, 29), (0, 36), (9, 45), (20, 29), (0, 5), (8, 13), (1, 37), (33, 53), (8, 44), (1, 41), (4, 37), (16, 21), (9, 29), (16, 52), (12, 45), (17, 29), (4, 13), (24, 29), (20, 53), (0, 48), (4, 44), (1, 21), (17, 53), (4, 21), (8, 41), (0, 40), (4, 52), (1, 13), (33, 45), (24, 40), (56, 44), (9, 5), (17, 5), (33, 40), (25, 41), (57, 53), (60, 29), (1, 32), (60, 45), (49, 21), (33, 48), (24, 48), (4, 32), (56, 52), (20, 36), (12, 5), (12, 36), (20, 5), (49, 52), (28, 13), (60, 53), (57, 29), (12, 40), (28, 44), (25, 21), (17, 48), (28, 21), (49, 41), (16, 32), (49, 37), (8, 32), (20, 48), (25, 13), (33, 5), (57, 45), (56, 41), (28, 52), (33, 36), (9, 40), (57, 40), (60, 36), (61, 41), (57, 48), (61, 37), (61, 13), (60, 40), (61, 44), (61, 21), (49, 32), (56, 32), (60, 48), (61, 52), (4, 29), (1, 45), (0, 41), (0, 37), (16, 53), (1, 29), (4, 45), (16, 29), (8, 29), (0, 52), (0, 21), (4, 53), (0, 44), (1, 53), (0, 13), (8, 45), (25, 45), (56, 53)]
def r1sG : List Nat := [0x1, 0x8, 0x1c, 0x0, 0x31, 0x9, 0x10, 0x4, 0x19, 0x4, 0xc, 0x11, 0xc, 0x14, 0x21, 0x21, 0x9, 0x14, 0x3d, 0x38, 0x31, 0x3d, 0x38, 0x3c, 0x3d, 0x39, 0x3c, 0x21, 0xc, 0x0, 0x9, 0x14, 0x0, 0x8, 0x1, 0x21, 0x8, 0x1, 0x4, 0x10, 0x9, 0x10, 0xc, 0x11, 0x4, 0x18, 0x14, 0x0, 0x4, 0x1, 0x11, 0x4, 0x8, 0x0, 0x4, 0x1, 0x21, 0x18, 0x38, 0x9, 0x11, 0x21, 0x19, 0x39, 0x3c, 0x1, 0x3c, 0x31, 0x21, 0x18, 0x4, 0x38, 0x14, 0xc, 0xc, 0x14, 0x31, 0x1c, 0x3c, 0x39, 0xc, 0x1c, 0x19, 0x11, 0x1c, 0x31, 0x10, 0x31, 0x8, 0x14, 0x19, 0x21, 0x39, 0x38, 0x1c, 0x21, 0x9, 0x39, 0x3c, 0x3d, 0x39, 0x3d, 0x3d, 0x3c, 0x3d, 0x3d, 0x31, 0x38, 0x3c, 0x3d, 0x4, 0x1, 0x0, 0x0, 0x10, 0x1, 0x4, 0x10, 0x8, 0x0, 0x0, 0x4, 0x0, 0x1, 0x0, 0x8, 0x19, 0x38]
def r2sG : List Nat := [0x5, 0x28, 0x1d, 0x20, 0x35, 0x29, 0x30, 0x5, 0x1d, 0x24, 0xd, 0x15, 0x2c, 0x15, 0x25, 0x29, 0xd, 0x34, 0x1d, 0x28, 0x30, 0x2d, 0x30, 0x2c, 0x35, 0x29, 0x34, 0x20, 0x1d, 0x24, 0x2d, 0x1d, 0x5, 0xd, 0x25, 0x35, 0x2c, 0x29, 0x25, 0x15, 0x1d, 0x34, 0x2d, 0x1d, 0xd, 0x1d, 0x35, 0x30, 0x2c, 0x15, 0x35, 0x15, 0x29, 0x28, 0x34, 0xd, 0x2d, 0x28, 0x2c, 0x5, 0x5, 0x28, 0x29, 0x35, 0x1d, 0x20, 0x2d, 0x15, 0x30, 0x30, 0x20, 0x34, 0x24, 0x5, 0x24, 0x5, 0x34, 0xd, 0x35, 0x1d, 0x28, 0x2c, 0x15, 0x30, 0x15, 0x29, 0x20, 0x25, 0x20, 0x30, 0xd, 0x5, 0x2d, 0x29, 0x34, 0x24, 0x28, 0x28, 0x24, 0x29, 0x30, 0x25, 0xd, 0x28, 0x2c, 0x15, 0x20, 0x20, 0x30, 0x34, 0x1d, 0x2d, 0x29, 0x25, 0x35, 0x1d, 0x2d, 0x1d, 0x1d, 0x34, 0x15, 0x35, 0x2c, 0x35, 0xd, 0x2d, 0x2d, 0x35]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x3d3d3d050505, 0x3d3d3d0d0d0d, 0x3d3d3d151515]
def goalM : Nat := goal_383 &&& dom_383
def NN : Nat → Nat
  | 3 => 3
  | 4 => 60
  | 5 => 470
  | 6 => 386
  | 7 => 43
  | 8 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe883e2a2ab03b71197fcf35f
  | 4, 0 => 0xfeab825ffe9745dcfe13aa20fb5fbfdce92e97d8e858fc2ae558b5aee3441260e041adcedf459d42ddc93971dcb0a6afd57c7c53cc8f9249cb0ab840ca171decc8fe8b2ac4e56677c4e1a3f8b92005a0b823f514b7da187db524d60fa8dc5cd6a56dea1ba22cec1aa20630fca1c720d6a172ba8aa114595892a114459062112b8e7ad0958e1505518d623dd384ec95a382b77c6d753a3bc86e07b2aa68ead53f624251d3621b96b56188204361464147611f8629602dae8558f674474e90364e4d9425c24c7b93004b1cbd1a490a143b42cce22639dbc5b9319553ff1b70e7f1172a208206cdabdd037804fd02cab0f6
  | 5, 0 => 0x2293deb72286bf6a2248c8c92241ac95222e1373222434eb21ea1811217b4bf520e014451fa0a6a81f757ae71f336b6c1cfd8e321ceb9b141bc6fe5f1ae95c0f1acfafe01abccf8c1a439c811a3c396e19ddd83c19aa973b194be68318e1c7b018ce456317fdf67317c07cfb17b0c6ce177772a21736ca3915bd2e7c153dacc315311b1d133c1f7a128235601225534311d985b31010aff51007960a0fef613b0e7748940d2bba7f0cbfbd7a0c610cc20bf2d3070be8e0bb0b69189d0b27bc410a6e659b097c0e6b07f9d1b307444f7906b83c1a067a38a30653fc8e062bbcb705e52e650599cb1c054bd05c04f8cbf604cd5deb03ecf6130330e5cf013d7a15
  | 5, 1 => 0x46a418944655139a4626c1e8461656fe45856ee6454c591444e75cb443cec9f242bcb6a142309eb641de77ba411e813a40e07dc340cc3f694094d22b406d8eb13f24d9b43f1f9ea13f1c42353ee225293ecf36433ea70efa3e5872673d88905a3be733df3bb41c793b19ccf13b0b2c473acad3453986f83d388ae7b138817d6037f978023653434c35ea7964358bc8ac33aabaac330a88e93289648a3249646f322b556131900dc9309db6992fdaade52f3902bf2f1712c62ea53e4f2dee54f32dc799d52d75a4bc2d6241942b4e1c3b2aae70032a5af4ca2a3b3ee02913c92928b518712892cfa928134252275efd342612e4fd251d3d3824e4d2d023a17cc0
  | 5, 2 => 0x6c9ae2496c86fbee6c600bd06c4506736c284b366bb8f31469958a756903071068653abe67c4eb6366ea342d664309ae6609fec365cfe1e965bfa84b656c27ca6540b9bf64aa388864a074d763ab04fd62897347624251d3622cd4756146414760ee0fa160a8a06b5fac8fdf5ef4d3cd5ebaf1f25e302c0e5e2203465d17994c5ce8a4855b34a22e5a1344dc59c8728359a7e89b594cfd8f5930614158ccd89c5849b7445811b7935801060c562f872955c2f3ef554f43c954d09cbf54c59107542f4e3753bc0b4552d6f539528151c851dae4ad4fd7b1ca4f34ea804e90364e4dddf96c4d9774f44cf1c2484b71aadd4ae033e6495fa1cd481597674786fc2f
  | 5, 3 => 0x9791131f966099de9580228a9427dbce93bc8a779328eaf192e6a52f92c18f809147d8a89101caeb9064f50d9024af3e8f464b5f8e7ad0958da7cebd8d491e058d2ba6f18cd4b4358c7da04c8c0d87fb8aa55db588dd1eae887372378831d2a6880fb7cf87f94eb587e7cccc87c88d348543ab7484cc08c083d5b76983cd28ba81537019807a37b67f3cf0687f0f73fb7e7a9cbd7e7777c07e5e975c7d95bd237ba8289f7b942fda7b1757287b12f6c67a51341079ebd47679552384783c90c277f7658f77f67f1776e4ad14757330b174b91d2274a1541a7408d13473d749f972a4b22c724ce1877201dc1471d41ecb71ad63ad6fbce0ec6e867da56d03c1d5
  | 5, 4 => 0xb4f96bbdb4dfc40ab43f33f3b390b1ceb33175b2b3049e6fb29e5a9eb2781f0cb2779f80b212473fb1e4290eb185c7dcb14f3e8bb107adf3b0ad9365b02d003aafe1ea09af3c2a7bae961efeae617d30ae5db5ffade69b2fad61a573ad4ec040ad30ada9ac45a43dabedb0eeab478e66aa5ed2e3a9cd42e3a987d2f8a976919aa91defb3a7af85aaa6e5832ba69a1dbca6596376a5fe6a58a58211d0a3fbe369a3e2c9fea3b63d3ba371dd51a31282c9a22cec1aa1b84b74a1046921a02fbbd19ef52e1e9eec3f199e602bba9e2228439e00ea419dd3ac579d7e4b0e9cea00149c5decb59c27784d9bd7da8e99b95b909978a9b9994d3bae98f5c6f998cf0bdb
  | 5, 5 => 0xd14a7bb4d12ee7ddd0ccd27fd033fa3cd0209714d01cfbc3cf20eb37cf0c059acd926904cd3d458ecd33b84ccb83afb7ca494ff1ca3b142fc97106d8c9148fcbc861c79bc81eae44c818a93ac7a0a321c74ce42dc710761dc6e74c7bc6889bc3c6599ba5c5964493c3ff97e8c3df1bbfc3b860a1c322ba40c30b4bc7c26e32b6c1e21f57c1ca7871c0e2c92ec0bc0e10c059166cc043c6e9bfbb31f2bfb6f1a8be621207bdd4e88abd01f201bc8e5d97bc7599f4bc437d38bbe4cc80bb8f4ebfbb37ef7dbb0c8172ba42b856ba3bce57b9d60313b96e08a8b95e1ba9b9233b95b7ef709db7b6f57eb7637191b75f9b8ab7489648b6c49e4eb62bdea4b55ff208
  | 5, 6 => 0xf3c7b3e1f348af71f262b953f211d180f1f34000f1bb347cf1706223f0d850e1efb9a733efb47ff1ef6f8144eebf091deea43c41ee6ea547ee485046ee321e4bed9cdbdcec3fc0baec38f212ebaf0002eb7e9c40eac5459aea44626ee6dcda20e6aadc8de684216fe61ec92ee59e154ce53f6494e4d12ad9e2a94470e243e4d6e1ad33e4e1a3c993e11ad2d7e0ef64cce0be19f6e0bc221fe094a122e090b414e0217657df5f0bd7ddd9c4d2ddbe469edc8f4c54dbac524cdb76b992daa69fabd9bbfddad97596b2d95d66e4d941081dd83de08dd73f2de5d71f37ccd7132a15d6d705b4d5c4cd63d3dab323d3510061d2f8c108d2477a9fd1d68f13d14c4270
  | 5, 7 => 0xff8a4b6bfd8f667dfd021b26fca36a6efc65e56ffbaa8c39fb80fb51fb60651cfa62798ef9a2c682f96922cdf850900bf7b3c2e9f5ffdf1df5d81baef5d2e1ebf5c9f2e6f5a12e65f503ce91f4bf88ecf417c0def3dd3473
  | 6, 0 => 0x2ebd731e2dee54f32db5b2dd2d75a4bc2cb60edd2c575e252984e25028c33670284ca04328134252274c75c8256c3388250d82d0241d2fd824000e6222abafec2293deb72228847921232dd12096ae6e2079048e2060cfbf2022cc481e82f8591e5e90ba1e3784801de0fb051d9c08f31d02e0851c880e9b1af66afe1acfafe01a6a579f18a7e5b81789428e171dbb0416de645815bd2e7c148ece6b1225534311ec1f360ffa7feb0fbe106d0f2c4af60ef22e1c0cfe2d5a0b6453460b0a0d470a105bd4099814990984c6ef0944114b07444f7906d32b830653fc8e05d65b6e047f88ad04341b570334c50302d427d702b9f6a9025700ba012dbc7000ec6a28
  | 6, 1 => 0x5687c58254a056785485867d5441a5c0534b1fb9523d81b05204fa0351b16e5151a88ae2509407fc4fa482f14f34ea804e2ffb6d4df625ac4d9774f44cdf981a4a4d612c4a24b51249ff8d32494d8c10494a2ca7488e9346482fe28e482b45f9465be7e846311eac45fd373044460e5c44265af943e2c35c435ae6114298e71242871327425759d442316b0e41cda7124149bbcb412fc6e540a3b3863fc98de63ee689ae3cac98fc3c796ab83c312e9c3bf6415c3bb05efd3acbc1763a9f8aff372b90eb3692d1413505427434edaf9d34ecfcee3412eb4433054d3b327ded8b327939dc322c839b31ecba7931b9c5af30ff3cc12f0d86ab2efd119b2ec86fcd
  | 6, 2 => 0x802e4f707ff13e087f900a827eaae0547ded2fcd7dab303e7d6c41737cfb6a6f7c8fd8bb7b7aa2287b69c6d27b3e32aa7addb3737a6869d77a5134107a09b91f79deb990787e4f9777fc9e6276ade4857517cdda74b91d227367d0a672a98a6d71d754c071d41ecb70db53be7085eca77032c250701a11fe6ed843656ca6b3576c6c8c656c4506736be58edd6b5a01f66b2c38376a9034056a39e10768f34ca868dd7e2568c5b770681f6d336711cf2a6685bbcb650bbeb065024caf63a820d76268c231620abc3061c1332d60c765b660627abc5e808d765cd9a9d95a663c115a3e713b598e48545972218b5934b48759306141579ca9095760398b573df851
  | 6, 3 => 0xb0edb9d2b03203c4b02bdf96af7648c1af62e599aeea3562ae2a4801ad8e852dacade7ceac4f3716ac092051abb50ed8a9bd887ba8ece28ba74ea5caa4086f5da332fe04a2a89f32a207a696a06dd1da9f6683e59eec3f199e4662f69d1561749cea00149c4440869b23c2299ae752ab99ffe627990d267498f5c6f998ec034898276f9897b4a2c69731bf229666080d9508321d93555a6e9306806392e927fd92bc0a07927e6e7c9245326b91ef972890eae009909789298fe26c6a8f80e27f8ec0617f8e61b0c78e58c91a8df3770c8d7ea37a8bd00b3a89e30108898a6a5f88b8e01f887adca886cb04748448b87d829be04d825e8695822987dd80c911c1
  | 6, 4 => 0xd2e84465d2c73222d2477a9fd16eec76d1358e85d0a97b26d08be0edcdc86615cdc4382acd98ca1fcd58b4e5ccdfe839cc3cc5e9c9294ec4c8b0246cc855b79fc7430a2ec73718d2c6c7d15fc667421ec604b4f5c43709a2c3df1bbfc3bc6993c323a93ec2cce36ec2b1ca53c26e32b6c2456a57c208fad9c125c9a9c12042a6c0e2c92ec059166cc016f1dbbf4917c6bdef82f7bd28ad1fbc141ba5ba3bce57b973e88ab8e86ffdb83e9e0eb82815c5b7c9650db7331d80b6a8623cb61bbbcbb50b2ceeb473bf25b44a0874b411ad49b390b1ceb3786c48b3375494b3059859b2ba60ccb2b76243b29e5a9eb1b4e60cb1776c94b107ec5eb10763d0b104a936
  | 6, 5 => 0xfe4a8b5afdebdaa2fbaf2ee5fb7e49c5fad67edcf9fadaa9f9d8eb57f96922cdf8fec5b7f8ca5d59f8b04844f85d71b4f84b64c4f7d8f2dff74b9fb1f6b9c127f62dadc8f53953dff46fc3d1f4028019f34c98b7f34be566f03500eeeedaafb9ee96fe63edb99719eca0c8ddec04c4abeaf3f0ade9ab8079e75126cae7389a09e6aadc8de6a9fc4be54caa32e513e5bfe5112b25e497237fe42d787ae3620906e2a94470e1ad33e4e0b15727e02f146adf84c6ecdf56cbe4def81b2cddca0a6adc060ee4dbedfdfcdb4da194db3c6d19daa4f1e7da5865a2d8f1ab6bd867a800d7be52b1d73f7ff3d5fa1723d5b63666d5a9b448d5378f5cd4c21be0d476a807
  | 6, 6 => 0xff89502efeb9beca
  | 7, 0 => 0xfcde5778f71871dff6b9c127eaf3f0ade8865fd0e702f0b4e5537acfe3c1d732e335c3d3e054aec2d3b21256d1358e85cc003137c2be4c71c2a4578bc1ca31ebb479dde1af7648c1a4d17b18a323d1d69c6afba499574d2185f419537b69c6d2782e51cd69393e0e6711cf2a61c1332d52aa1f2b4b29f2c94637ada744460e5c44099ede4149bbcb3a9f8aff3537f89933054d3b30ead9672f8f29321af66afe195f7430121598db0b8b0e64
  | 8, 0 => 0xe3c1d732653667d8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x735e333746144374441a3
  | 4, 0 => 0x73442f1b474735e444735e44264a1745b444735b442f474735b444a1765e334a15e32254a174441c45e442f0e4a1865d2f4a1875e2f4a15e2f0849663332d4a15b2f084a186705b4
  | 4, 1 => 0x865b2f004a186745e4865b2f2d4a7745e444a1865b2f4a15b3b384a186745b4a15b3b084a1862f1c4745e440048b5e442f4967367334a1745e444a174441b4745b44004735e442f4
  | 4, 2 => 0xa1775b3b4a1745b254a15e44324a18e5b2f4a18e745b48b5e562f4a182745b4a1745e564735e562f4a1875c2f4865e2f00498442f194a1745b564a1865e2f4a1862f1b4a15e3b384
  | 4, 3 => 0xa1745c444966353344a18c5e4446361442f4a1775e3b463442f1a4a18d5e2f48d735e2f4a1745e254735e2f254a18e5e2f4a18e745e4
  | 5, 0 => 0xa196562f195a1635e562f5a16c67442f5a1675b442f5a1675b3b255a1967c67255a196562f165a174675b445736c67442f5a19c442f195a167442f035a1675e56345a1675e4d2f5a163442f065a190442f135a19677633b5
  | 5, 1 => 0xa1963b25135a170635b445685e442f005a16f67442f5a1675e3b1e5736f67442f5a19086672f500a1865b3b4a1673b34065a19067512f5a1632f2502596632f2500597672f25005a19665562f5a4a1765e445a19664562f5
  | 5, 2 => 0xa167442f1b5a1765e562f5a1673b251b5675b442f005a174675e445a1562f1602596562f1600573675e442f57967443b005a19367562f5a1895e562f59663442f1359667342f005a18167562f5a196442f135a182635b2f5
  | 5, 3 => 0xa19686672f5a4966756535a1675444025a1855e442f5a196673b3859b442f1600596675444005a1968674675a1675e552f5a19667440d5a167443b1a5a19668562f5a1966349445a1635b2f255966353442f5a1902f25165
  | 5, 4 => 0x67442f1b005a1962f25165675e3b25005a15e2f25225a19663522f5a17e67442f5a196672f215a1442f1302596442f13005a1967d63345a19067562f5a196442f155a3675e442f56f67442f005a1962f1e16500a1865e3b4
  | 5, 5 => 0xa1442f16065a167442f045a186672f0259686672f005a1755e442f5a196652f255a19644190b5a196642f2559668562f005a1962f25195a1635e2f255a1962f19115a196632f085a167442f0f5a1895b443b5675e442f005
  | 5, 6 => 0xa196745b445a193672f255a1903b34165a1895e2f255a1865b442f5a1964427165a181672f255a15e562f165a195442f165a1675e342f5a17f63442f59067562f005a19669632f5a1967467565967367562f5a18f5e562f5
  | 5, 7 => 0xa190672f1e5a196682f255a1675e54445a186675b2f5a1907067445968b67562f5a16d67442f5a1746d67445a15e442f075a189443b1b5a1765e2f255a1635b3b345a1967c63345a12f2516025a19663332f5962f2516005
  | 5, 8 => 0xa1967c44165a19663563b5a196745e445a1865e442f596735e442f596442f19135a190672f25500a1745b444a4a196561659667562f005a15e442f135a1966744325a19267562f5a196442e165675f442f005a19082672f5
  | 5, 9 => 0xa196672f1f5a1675e3a345a19682672f5a186675e2f597442f1600596682f25005a196672f1e5a1967c63405a1967c44195a1967067445a18163442f5a16a67442f5a1963b34195895e443b005a1635e3b3458167443b005
  | 5, 10 => 0xa196634d2f5a15e2f25165963b3416005968d73672f5a17a675e34500a1745e44490672f2500500735e442f467562f02005a19674672559673672f255a196867c635a196522f165a1968e672f5a1675b562f5a1968e74675
  | 5, 11 => 0xa196562f135a1672f1e025a19687642f5a167442f06596672f1e005a1673b25065a19677673b5a16f67562f5a19062443b5a1907463445a15e44312f55e443b37005a19b562f165a1966756545a1968d672f5a1966356345
  | 5, 12 => 0xa18067442f5a5a1895e2f5a1725e442f5a19b442f13596672f25005a196332f165a15e3b37345a196863b195966356532f5a196633b1e5a192672f255a1675e562f5a167562f1b5a196863b165a196462f1659063442f2d5
  | 5, 13 => 0xa19663552f5a19067522f567442f06005a196865b2f5a1968c67445967463442d5a1907d67345a182675b2f5a1655d442f5a170675b4455e443b16005a167442f095a1967463445a1867f632f5967363442f596747363445
  | 5, 14 => 0xa19b2f25165a193442f165a1745b442f5a181442f165a16e67442f5a15e3b34165a196442f145a1675e4b2f5672f2502005a19a442f135a1645c442f5a196563b165a1675b2f255675e562f005a179673b255a16b5e442f5
  | 5, 15 => 0xa196672f085a19067332f5a4a16756025a1885e442f5a1962f25135a163442f1c563442f2d025a196865e2f5a182675e2f5a167442e025a1675e2f1e5a16f672f255a170675e44500a1865b2f4a174634402596746344005
  | 5, 16 => 0xa18a67442f5a1635b442f5a1635b3b255a1967c63255a167442f1a5a174635b445a17963443b5a190442f165a1903b25165a19663342f5a19687672f5a19d9067565a1965634165a1964d2f165a1675e2f255a1672f251b5
  | 5, 17 => 0xa15e47442f5a19086632f5a15e442f0c5a1966354445a1963b1e1659667522f005a1966734305a167442f015967d6734005a1855e443b5a17f67442f5635b442f2d500a1865e2f463442f02005a190442f195a1745e442f5
  | 5, 18 => 0x90442f1600567443b1b005a1735e442f5a15e443b395a1967444165a191442f1659673442f165a15e442f225a1895b442f5a19d9667565675e2f25005a1964435165a1675d442f5a16f63442f5a19067563b5a1675b3b345
  | 5, 19 => 0xa17863443b5a1675e442e5a1966753345a196442f195a1967464445a1963b25195a1635e442f5a1967444195a163442f1b5a1635e3b255635b442f005a174635e445a1963b19115a16761442f5a196633b085a1765b442f5
  | 5, 20 => 0xa1906756345a190674d2f59667442f0e5a19686632f5a196633b385a1443b16065a4a1675e565a1968674635a1963b3413596442f2d195a199442f165a1675c442f5a19663440d5635e442f2d5a1845e442f5a196552f165
  | 5, 21 => 0x963b251600576735e442f5a1895e442f5a189442f1b5a18167442f5a1865b443b5a19063562f5a192442f1659686632f2d5a16860442f5a1673b341b5a17f63443b5a19667332d5a167332f0259667332f005a1765e44265
  | 5, 22 => 0xa165442f025a19467562f5a190673b1e5a164442f025a196867c675a19567562f5a1442f1902596442f19005a19663583b5635e442f0056761442f005a1765e442f5a176442f1b5a167562f065a196672f20596442f16005
  | 5, 23 => 0xa15e3b37255a19674635656860442f005a196342f165675e3b34005a1907467445907367442f59667563b005a186632f025a196442f1859686632f005a1967667335966863442f5a1675e522f5a1966732255a196442f175
  | 5, 24 => 0xa196634c2f5a18163443b596736744265a16760442f5a17c7863445a19666562f5a19067552f5a15b442f195765e442f005442f1602005895e442f0058167442f005a15b442f165a19663562f5a15e44372f596443b19135
  | 5, 25 => 0x967367442f5a18f5e442f5a1675634025a1674d2f025a7635e442f5966756340059674736744596674d2f005a1675e332f5a167442f055a16f442f165a186635b2f5a16d63442f5a168442f025a1746d63445a1965444165
  | 5, 26 => 0x96673b1e005a1655e442f56760442f005a19967442f5a1645e442f5a15e442f195a1672f25065a190632f255a15e442f165a1442f1b165a15e3b25165a163562f0259663562f0059767562f005a1967467445a1867f672f5
  | 5, 27 => 0xa190562f165a1675e563b5a196862f195a198442f165a19067342f5a19682632f5a186635e2f5a196632f1e5a1967063445a1963a34165a19644190d5a190674f44568442f02005968b67442f5a196862f165a195672f255
  | 5, 28 => 0xa167442f1c5a1867f633b5a19663440b55e442f16005a196632f255a1967463255a196632f115a1746744025a1968e632f5a18a67562f5a1635b562f5967467440057367442f025a1968e74635a1967b67345a19686652f5
  | 5, 29 => 0xa1685e442f596632f2d255a167552f0259667552f005a1906754445a196672e255
  | 6, 0 => 0x67442f02005a1966756482f6a19667442f1e6a196673b3416600a1675b442f5a19067442f26600a196562f16500a17967443b500a19667342f5a1966b67442f6a1675e442f2a6a19663442f196a1966f67442f6a196674e442f6a17a675e443b6a196442f2d166
  | 6, 1 => 0xa1675e3b255a1969067562f6a1675e5a443b6a19e9067443b6a5a196442f16600a196442f135a1968867442f600a16f67442f5a8a196442f166a19676442f166a196442f1600600a19b442f16500a1966754445a19689442f166a19667442f1b6a196442f16106
  | 6, 2 => 0xa19686672f5a1675e56442f6a196673b2f256a1967467442f6a1906763442f600a1635b443b500a1967c6344596675e442f00600a190443b165a1675e442f2c6a1898167442f600a196633b345a1907d67443b6a1675e44422f600a1675e442f500a167442f1b5
  | 6, 3 => 0xa1908967442f600675e442f005a19667442f22600a1962f25165a167442f260269667442f26006a1966747442f6a183675e443b6a1966756532f600a19067562f5a19667442f0c6a167442f250269667442f25006a1968567443b600a196673a345a19067442f2d6
  | 6, 4 => 0x966763442f2d6a1968467442f600a196443b195a4a196442f166a1a09067443b600a1635e443b5a1966763442f6a4a1966756446a19667633b256a19667442f246a196746763446a1907667442f6a1966344432f6a1675e5b442f6a1967367442f6a19667443b396
  | 6, 5 => 0x967d67443b00600a1895e443b596767367442f600a18167443b5a1968967442f6a19667443a2f6a196673b3a256a19690672f256a196442f160a6a1966745442f6a19663443f2f6a1966756422f6a19676674426600a19686633b5a19663443b2f600a19667562f5
  | 6, 6 => 0xa19067442f066a19f9067443b6a196672f2a256a1966750442f6a1675e442f256a167442f2d0269667442f2d006a8966763442f6a16763442f026a2a196442f166966763442f006a1967667442f6a19667443b3060096443b16005a1966752442f6a1675e442f1b6
  | 6, 7 => 0xa167635b442f6a18967442f026a19067442f166968967442f00600a15e443b375a1966744372f6a19689673f2f6a196673b3725600a1963b34165a1675e442f266966745442f00600a190672f255a196443c3b16600a167562f025009667562f005a1966754442f6
  | 6, 8 => 0xa196675e562f6a1968f67442f600a196672f255a1969567442f6a19667562f1e6a5a167442f026a19667442f066a1968963443b6a1906744412f6a8a167442f026a1969063442f6a19667564e2f600a196672f1e5a17667442f026a167442f02006967667442f006
  | 6, 9 => 0xa1675e442f2d600a167442f065a1966764442f6a19663443b376a19667442f196a1968663442f6a167635e442f6a19667562f25600a19063442f5a19667443b31600a15e443b165a19667442f166a196673b25166a19644432f166a196672f2c256a19663442f2a6
  | 6, 10 => 0xa196442f16126a189675e442f6a196635a443b6a19647443b16600a1672f250250096672f2500500a190673b345a1766f67442f6a1968667632f600a1675e562f5a19667442f236a196443f2f16600a19567442f5a1968367442f6a196443b2f166a1966765442f6
  | 6, 11 => 0xa19663443b166a1966867442f6009663442f2d5a19663442f2c6a196674d442f600a19667442e5a8a1675e442f6a1966344422f6a4a167442f026a176675e442f600a19663442f5a1675e442f00600a196633b255a167442f1602600a19674634459667442f16006
  | 6, 12 => 0xa163442f025009663442f005a196443b3a166009767442f005a19690442f166a4a1967667446a1966763562f6a196675e2f25600a1675b443b500a1967c67445a1906744432f6a19663443b196a1966356442f6a5a1675e442f600a4a19667565a19d9067442f6
  | 6, 13 => 0xa1968967562f6a196442f2a16600a196443b135a7a1675e442f6a1967167442f6a19d9667442f600a19667522f5966867442f006a1967b67443b6a19663443b366a19067443f2f6a1966759443b600a1967d67345a19067443b2f6a1675e443d2f6a196635b442f6
  | 6, 14 => 0xa196635e442f6a1968567442f6a5a19667562f6a4a1675e442f6a196443b3716600a1635b442f5a1675e442f166a8a19667562f600a190442f16500a167443b1b5a1967667562f6a19667562f006a1966755442f6a196442f1613600a1675e2f2550096673b34005
  | 6, 15 => 0xa1968167442f6a1908967443b6a196672f2524600a196442f16500675e443b00500a1963b25165a19667442f126a1967d673b256a16744432f026966744432f006a1965a443b166a196672f25226a19663442f25600a19667332f5a183675e442f600a19686673b5
  | 6, 16 => 0xa19665442f5a196765e442f600a19664442f5a1967567442f600a196442f195a1a09067442f6a196672f2d256a19644312f166a1966748442f6a196442f2c16600a1635e442f5a1969367442f6a196895e442f6a19644422f166a19663442f266a19667632f256
  | 6, 17 => 0xa1895e442f500a18167442f5a4a19667562f6a19689672f256a19667562f16600a1675e3b34500a19667563b500a19686632f5a19067442f2a6a1968f67562f6a1967463442f6a167443f2f0269667443f2f006a19663443e2f6a19656442f1669667443b2f006
  | 6, 18 => 0xa1675e442f286a1967d63443b6a19b67442f166a19067442f2b6a1a09667442f6a8a196672f25600a1765e442f5a196674a442f6a19667442f07600a1442f16025a1966744302f60096442f16005a19676672f256a196672f25006a19067443b37600a19367442f5
  | 6, 19 => 0xa1968667442f6a1906744422f600a19663562f5a1966753442f600a19067442f500a190673b255a1675e44432f6a190675a443b600a196675634500a196674d2f5a19667442f136a19663442f2d6a171675e442f6a5a196672f256a19f9067442f600a19668442f5
  | 6, 20 => 0xa1675e443f2f6a1967663442f6009668442f005a19f9667442f600a196673b1e5a1675e443b2f6a1968963442f6a1906756442f6a1967c6763446a1965e442f166a19067443b166968967443b006966744302f006a19667633b346969067442f006a19067442f2c6
  | 6, 21 => 0xa15e442f1659667443b37006a190675b442f6a196442f26166a196672f25166a1969267442f6009067442f005a196673b3a34600a196746744500967367442f5a6a19667562f6a1966757443b6a1967c63443b6a167442f2a0269667442f2a006a196442f25166
  | 6, 22 => 0x96673b25005a19647442f166a196673b3734600a19267442f596675a443b006a1968667633b6a1966756432f6a196672f25236a1967667442a600a167443b065a19667443b196a1968663443b6a1966756442f600a19667552f5a1966744312f6a4a196672f256
  | 6, 23 => 0xa16756442f026966756442f006a19667563f2f69667443b16006a19667443b3669667442f2c006a1675e443b3a600a196632f255a190675e442f6a196672f251d6a19663442f296a5a19689672f6966744422f006a196675b442f6a1967267442f6009667442f005
  | 6, 24 => 0xa19067442f256a19663442f166
  | 7, 0 => 0xa196672f25500a19067443b5a5a19667442f6a8a19667442f6a1967667442f6a19667442f006a1968967442f600a19667562f5a19667442f2d6a1966763442f600a196443b165a1967d67443b600a1675e442f5a19667442f266a19667442f256a196675e442f6
  | 7, 1 => 0xa19067442f5a19667442f2a6a1968967443b6a19667443b3a6a1969067442f6a1966763443b600a196442f165a19667443f2f6a19667443b2f600a1675e443b5a1966744432f600a196673b34500a19663442f5009667443b005a4a19667442f6a19667442f166
  | 7, 2 => 0xa19663443b500a167442f025009667442f005a1966756442f6a19667443b166a19667442f2c6a1966744422f600a19667442f500a196673b255a196675a443b6a19667443b376
  | 8, 0 => 0xa19667442f5a19667443b5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88cccc0088cccc02200223333333300880088888888880220022002200220044004444444444011001100110011000ccccc000ccccc003000303030303000c000c000c000c0003333333333330000cccc8888cccc0003333030333330000cccc00cccccc0003333000033330000cc00cc00cc00000000033333333
  | 1 => 0x80808080c0c0c0c202020202020202040404040404040403333333333333300cccccc00cccccc03333330000000000cc00cccccccccc03300332233223300cc00cc0ccc0ccc03300330033003300cc00cc00c000c003300330011001100cc00cc0000000003300000033000000c000c0c0c0c0c0030003000300030
  | 2 => 0x444444444444444511111111010101044444444000000011110000111100004444000000000001100110011001100440044000000000110000001100000040444044404440450101010101010100c0c0c0c0c0c0c0c3030303000000000c0c00000c0c0000300030003000300080c080c080c080c202030302020303
  | 3 => 0xc000c000c000c003000300000000000c0000000c0000002233223322332233888888888888888a22222220000000088808880888088822202220202020208800880088008802200220000000000808880888088808a0202020202020204c4c4c4c4c4c4c4d31113111311131144cc44cc44cc44cd111111133333333
  | 4 => 0xc4c4444444444447131000031310000c4c0c4c0c4c0c4c3130313030303030c4c0c0c0c4c0c0c3111311131113111c444c44444444447100310031003100c0ccc0ccc0ccc0cf031303130313031c0c0c0c0cccccccf030303030303030c0c0c0c000000003030000030300000c0c0000000000003020302020202020
  | 5 => 0xcc000000cc00cc03300000033000000cc000000c0000003300000011000000cc00000000000003232323232323232c8c8c8c800000003230323030303030c800c800c800c803131313131313131c4c4c4c4c0c0c0c3131313111111111c4c4c4c400000003131303031313030c4c4c0c0c0c0c0c3131111131311111
  | 6 => 0xcc440000cc440003311000033000000cc44000044440003311000000000000cc40cc40cc40cc43310000033100000cc0ccc0c0c0c0c0f300330033333333cc00cc00cc00cc03300330031003100cc00cc00c000c003300330011001100cc00cc0000000003300220022002200cc000000cccccccf300000033330000
  | 7 => 0xccc00000c0c00003330000000000000cc88cc88cc88cc8b322332222222222cc88cc8800000003322222233222222cc880000cc880003322000022220000cc80cc8080808083311331133113311cc44cc44cc00cc03311331111111111cc44cc4400000003311330033113300cc444444cc444447311111111111111
  | 8 => 0xccc4ccc4ccc4ccc7331333131313131ccc4ccc4c0c0c0c3331333111111111ccc4ccc400000003331000033310000ccc0ccc0ccc0ccc3330333033003300ccc0ccc0c4c0c4c3330333030303030ccc0ccc000000003330330033303300ccc0c0c0ccc0c0c3330303030303030ccc00000ccc00003330000033000000
  | 9 => 0xccccc0c0c0c0c0c3333222222222222cccc444444444447333003333333333cccc00cccccc00cf333003333330000cccc00cc00cc00cf333003300000000cccc0000cccccccf333000033330000cccc0000cc000003333000031310000cccc0000c0c00003333000011110000cccc000000cc0003333000000000000
  | 10 => 0x3333333333003300cccccccccc000003333333331313131ccccccccc0c0c0c3333333311111111cccccccc44000003333333300330033cccccccc00000003333330033003300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3fdbc40189a9165a39ff9d7f7811debb7fffc401cfff3f7a7bfffffff813ffff480884018cac101a7986092c4811c9310808840088a8101a3186082c0810c81137f7400043532f600279f6d3b00236ce17b74000024009400069d2c1a00222c83fffc40189e9165a39ff9fff7811defb7def84018dec103a7bb6abbf6811c97b1daf840088e8101a31a68aad2810c8597fffc001cf5f2f727bfffffff803ffef7fdbc0018d0d065279ff9d7f7801dfab7fffc0018d4d06727bffbfff7801dfeb3fffc0018b490f5239ffdffff803feeb3fdbc0018901065229fb957f7801d6ab60400001451726204a102512500115267fffc001475f2f625afffff7f0033fef
  | 1 => 0x7def84139dec903afbb6abbf6a11c97b480884139cac901af986092c4a11c931b5e70800214000a00630a2932048004a7fffc401cfff3f7a7bfffffff813ffff3fffc4018be91f5a39ffdffff813fefb0000040088a01018210000080810c0107fffc401cfff3f7a7bfffffff813ffff5fbfc4018eec195a79efdbede813ebf97fffc4018fec197a7bfffbffe813ebfb1fbfc4008ae8195a31efdaeda812ead9021044008aa01958214950488812e29017b744008ae019582169d2c9a812e2d80000040088a01018210000080810c0100024040002e8190810044a80801228500210400042132f40004954409002368402104000020009400049504080022280
  | 2 => 0xb7f7588463536fe50679f6d3b4ca36ce8210588462136fc50449544094ca368480001884200040850400000004c8000080241884625269a50600628084ca204480001884200040850400000004c80000a0401884611366a50610241214c8140680001884200040850400000004c8000080001884601260a50600200004c8000417b7508442536f450069d6c1b48236cc0210508442136f450049544094823684fdef8c13bdec90baffb6abbf6a59c97b80000c12b8a09098a50000080a58c010c0240c1234ec90a8d6042a8002580950e0400813350480a0ce102112424901225daf84139cec901af9a68bad6a11c9797dcb84139dac901af9b6893f6a11c93b
  | 3 => 0x33ec401366050000040015a41404000033ec000040050000000005a40000000033ec401260050000000005a400045fbfe77b9eec995af9efdbedeb37ebf94808a77b9cac901af986092c4b35c9310000277a98a09018a10000080b34c0104000237b14048000c8000100432501200000237a1000800080000000032400004000237b14048000c8000100432501200000237a1000800080000000032400000808a76888a8101a3186082c0934c81100002368000000000000000001240000ffffdc97fffffffffffffffffedbfffff7f758977757efe5ce79f7d3f6cb37eebfffdc84ebfb7fff37fffeffbcdafedfffffd885675f6fe75efffff7f4cb3fef
  | 4 => 0xb7f77bec63536fe50679f6d3b5ee36ce80243bec625269a50600628085ee2044a2507bec63136fe50659745295ee368682107bec62136fc50449544095ee368482107bec62136fe50649744095ee3684b7f77bec63536fe50679f6d3b5ee36ceb7f77bec63536fe50679f6d3b5ee36cea0403bec611366a50610241215ec14061fbff7eccafb7f5f31efdeedbdb6fedd17b773ec42536f450069d6c1b5a636cc7ffff3ed475f6f675afffff7f5a73fef021073ec42136f450049544095a63684000033ec000040050000000005a40000000033ec421269050000400085a62004000033ec000040050000000005a40000000033ec000040050000000005a40000
  | 5 => 0xe0403bff7517e6a5ce10251257ed1526c0003bfe7416e0a5c600200007ec010480003bfe7012e0858400000007ec000480003bfe7012e0a58600200007ec000480003bfe3000c0858400000007ec00004a18f7ffdebfff5ff9cf5d6cdfb7ffb5000037fe98a0d01da10000080fb4c010021073fe5213ef458049544097a63684400033ff5417e605c800050057a51524b7f77bec63536fe50679f6d3b5ee36ce82107bec62136fc50449544095ee3684b7f77bec63536fe50679f6d3b5ee36ce80003bec200040850400000005ec000082347bec62536fe5064976c095ee36c482107bec62136fc50449544095ee3684b7f77bec63536fe50679f6d3b5ee36ce
  | 6 => 0xc0243bfe7656e9a5c600628087ee2144c0003bfe7416e0a5c600200007ec010480243bfe7252e9a58600628087ee204480003bfe3000c0858400000007ec0000e2507bff7717efe5ce597552d7ef37a6c0003bfe7616e9a5c600600087ee2104fdefbfffbdecd0bfffb6abbf6ffdc97bfffffbff775fefe7defffff7f7ef3fefe0403bff7517e6a5ce10251257ed1526a0403bfe7113e6a58610241217ec140680003bfe7013e6858400040017ec1404a0403bfe7113e6a58610241217ec140680003bfe3000c0858400000007ec0000c0003bff3404c085cc00010047ed0120fffffbff775fefe7defffff7f7ef3fefc0243bfe765ee9a5d6046a8087ee2944
  | 7 => 0x80003bfe7212e9858400400087ee200480003bfe3000c0858400000007ec0000e848bffffdbff6bfff962d3e5ffddd37c808bfffbcacd09ffd86092c4ffdc93180003ffeb8a0d09da50000080ffcc010c808bffffcbef0bfff86292c4ffdc935c0003ffe74bef0add604280007fc0914c0003ffe34acd08dd404080007fc091080003bfe3000c0858400000007ec0000f7f77bff7757efe5ce79f7d3f7ef37eee0403bff7517e6a5ce10251257ed1526b7f77bfe7353efe58679f6d3b7ee36ce80003bfe3000c0858400000007ec0000e0643bff7757efa5ce106792d7ef3566f7f77bfe7757efe5c679f6d3b7ee37ceb7f77bfe7353efe58679f6d3b7ee36ce
  | 8 => 0xf7f77bff7757efe5ce79f7d3f7ef37eeb7f77bfe7353efe58679f6d3b7ee36ce82107bfe7213efc58449544097ee3684b7f77bfe7353efe58679f6d3b7ee36ce80003bfe3000c0858400000007ec0000c0243bfe7656e9a5c600628087ee2144e2507bff7717efe5ce597552d7ef37a6e0403bff7517e6a5ce10251257ed1526a2507bfe7313efe58659745297ee368682107bfe7213efc58449544097ee368480003bfe3000c0858400000007ec0000e0403bff7717efa5ce106512d7ef3526c2107bfe7617efe5c649744097ee378482107bfe7213efc58449544097ee3684c0003bfe7616e9a5c600600087ee2104c0003bfe7416e0a5c600200007ec0104
  | 9 => 0x82107ffe72b3ffcd8449544097fe3694c808bfffbcacd09ffd86092c4ffdc931b7f77ffe73f3ffed8679f6d3b7fe36deffffffffffffffffffffffffffffffffdfbffffefefef9fff7effaedaffeebddc0243ffefefef9bdf7046a888ffee9549fbffffebae8d9dfb5efdaedaffeead980003ffeb8a0d09da50000080ffcc010ffffffff77ffffefdefffff7f7ff3fffc0243ffe76fef9add6046a8087fe2954c0003ffe74b6f0adc600200007fc011480243ffe72f2f9ad8600628087fe205480003ffe72b2f98d8400400087fe201480243ffe72f2f9ad8600628087fe205480243ffe32e8d98d94044a8087fe285080003ffe30a0d08d8400000007fc0010
  | 10 => 0xe0403ffffdb7f6bdef10251a5ffdd536c0003ffefcb6f0bde70020080ffcc114b7f77ffefbf3fffda779f6dbbffef6de82107ffefab3ffdda54954489ffef694b7f77ffefbf3fffda779f6dbbffef6de80003ffef8b2f0bda70020080ffcc0149fbffffebae8d9dfb5efdaedaffeead980003ffeb8a0d09da50000080ffcc010e0403fff75b7f6adce10251257fd1536
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xff178fefbdf76f4effbf54ff6ba9febb9b6e42600c94ea09988e79cf91056d959b6e42600c94ea09988e79cf91056d958b06022008944a08980e40cd0100689100803c14c34815f2004082002c52024800803c14c34815f2004082002c52024874139dffbfeb2f767fb194776af9d6eb00001c1003480072000080000850004800001c10034800720000800008500048757bcfefbdf7af4f7fbb3df7faadffaf757bcfefbdf7af4f7fbb3df7faadffaf74138defbde32f467fb114776aa9d6ab75138fefbdf72f4e7fbb14f76aa9feab74138defbde32f467fb114776aa9d6ab7479c1cb3423a00567b13d32d2ad9526116842400c14aa09188a398390052d85
  | 1 => 0x100082020000040100020020080200001000820200000401000200200802000001c9303490072222080000858004affffffffffffffffffffffffffffffffff97bfffffff7ffeffffd6ff6ffbfefbee97bdbff3eb55f6e775c67c6ffad27a9bee7e74cfdcfffb98cefbcfbd576fdd9bee7e74cfdcfffb98cefbcfbd576fdd8b863e34cbdc5ffa984ec2cd2d526ad98b863e34cbdc5ffa984ec2cd2d526ad98b863e34cbdc5ffa984ec2cd2d526ad98a863c34c3c855f28044c24c2d5242588a863c34c3c855f28044c24c2d5242588b843210421c50b8804ec288055228509bee6264cc94ff8998ce7bcfb5076f958b862224c8945f88984e42cd25026a91
  | 2 => 0x4803d97c34b15f2266182102cda124a04803d97c34b15f2266182102cda124a04803d97c34b15f2266182102cda124a00803010420810b0004082000452004000803010420810b0004082000452004004000183000300002621001000881002040001830003000026210010008810020000000000000000000000000000000004803d14c34a15f2044182102cd2124804802104c0021580044102102482120000011c9b23690072623080200a58806a00011c9b23690072623080200a58806a000010100208003000008000005000400001008b20210000623000200208802200011c1823680072401080200a50806800010c8b21610042623000200a08802a
  | 3 => 0x7478c1401402a00505813d12d0a5150464108100100200040501041040a0100000684000000080010000290090040104fbfffe7cfffcffffd9deffefff77effdfb7fc2683cb4ea0dd99e7defd325edb5ea17802830a04004c114446c4320c030fb7fc2683cb4ea0dd99e7defd325edb5fb7fc2683cb4ea0dd99e7defd325edb57079c0483420a00541903d22d225852460118008302000044110042042208020fb7ec2601c94ea0d998e7dcfd1256d95fb7ec2601c94ea0d998e7dcfd1256d9504813d9fe36b15f2667182302eda926a04813d9fe36b15f2667182302eda926a8f863fb7cbdf5ffabe6fc2dd2dda7adb15e87fd7cf5fbffb3eebbb93bcdf3fcf
  | 4 => 0x8e843d97c34b55f2a665c2182dda125a8bec7210421cd0b9804eeb8895562954fffee3e7dc97ff8dbfef7fdff5af7f97fffee3e7dc97ff8dbfef7fdff5af7f97fffee364dc96ff8d9dcf7fdff5a77f9574f8fdd7d74bb5f727e1bf12fcff174e6490bd97d34b15f6276186106cfa124a7478c1c31403a00527a13d12d0ad1506fffeff74dfdeffff9dcfffdffdf77fddfffeff74dfdeffff9dcfffdffdf77fddfffee364dc96ff8d9dcf7fdff5a77f95fffee364dc96ff8d9dcf7fdff5a77f95ee96a124d08255848545465c65a252108bec62004014d089804e6b88950629148a842000400050808044420805020010ff7ec3601c96ea0d9d8f7ddfd1a57d95
  | 5 => 0x106840400400a001008039029005050400684000000080010000290090040104006840000000800100002900900401040000000000000000000000000000000000000000000000000000000000000000ffffe36cfcb6ff8ddddf7ffff7a7ffb5ee97a12cf0a25584c555467c67a2d230ffffe36cfcb6ff8ddddf7ffff7a7ffb57479c1483422a00545913d32d2a59524fffefff7dfdfffffbfefffdffdff7fdffffefff7dfdfffffbfefffdffdff7fdfee96bdb7d3cb55f6a765c65c6dfa525aee96bdb7d3cb55f6a765c65c6dfa525afffef374de9effbd9dcfffdff5f77fd5fffef374de9effbd9dcfffdff5f77fd58fec7f97c35fd5fba66feb98bdde3b5e
  | 6 => 0xe87010420890b10040ab009456014400e87010420890b10040ab009456014400803010420810b0004082000452004000803010420810b0004082000452004074f9e1cff423b58567f13f32f6af972600e860004000908100402b009406010464119d9b336b0076673184304af8906a7579c3cb3c37aa0d7fbb3db3d2adbda77479c1cb3423a00567b13d32d2ad95267479c1cb3423a00567b13d32d2ad95267479c1cb3423a00567b13d32d2ad95266411818b302300046731043042a890226411818b302300046731043042a890227079c0483420a00541903d22d2258524116842400c14aa09188a398390052d850168420000148009000a298090042904
  | 7 => 0x8bec62004014d089804e6b88950629148a842000400050808044420805020010ff7fc3eb3cb7ea0dffbf7dffd3adfdb7ff7fc3eb3cb7ea0dffbf7dffd3adfdb7ee1781ab30a34004e735447c43a8d032fb7fc2683cb4ea0dd99e7defd325edb58b6c42000014c009800e6988910429148b6c42000014c009800e698891042914ff7fc3eb3cb7ea0dffbf7dffd3adfdb774f9fddff76bb5f767f1bf32feff976e74f9fddff76bb5f767f1bf32feff976e6491bd9ff36b15f6677186306efa926a6491bd9ff36b15f6677186306efa926a74f9f1db762bb0b567f1bf32d6ff956604e87d97c34b95f32661ab10bcde134e04803d97c34b15f2266182102cda124a
  | 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee97bdbff3eb55f6e775c67c6ffad27aee97bdbff3eb55f6e775c67c6ffad27a8bec7210421cd0b9804eeb8895562954ffffe3effcb7ff8dffff7ffff7afffb7feffe1eff4a3f585e7f57f7ef7afd736ffffe3effcb7ff8dffff7ffff7afffb7ffffe3effcb7ff8dffff7ffff7afffb7ee97a1aff0a35584e775467c67aad232fffde3cb7437f08de7ff7fbad7afbd36fffee364dc96ff8d9dcf7fdff5a77f95fffee364dc96ff8d9dcf7fdff5a77f958bec62004014d089804e6b88950629148aec60004000d08180446b0895060114
  | 9 => 0xfffef374de9effbd9dcfffdff5f77fd5fbfff2787ebcfabdd9deffefd777edf58e843d97c34b55f2a665c2182dda125a9bee7e74cfdcfffb98cefbcfbd576fdd8bee7e34cbdcdffb984eebcdbd566bdd8bee7e34c3dcd5fb804eebccbd566b5c8b863e34cbdc5ffa984ec2cd2d526ad98a863c34c3c855f28044c24c2d5242589bec72504e1cfab998cefb8b95572dd58bec7210421cd0b9804eeb88955629548aec70104208d0b18044eb08955601548bec7210421cd0b9804eeb88955629548bec7210421cd0b9804eeb88955629548a843010420850b08044c208055200508b843210421c50b8804ec288055228508a843010420850b08044c20805520050
  | 10 => 0xfefffdfff7ebf5f7e7f5ff7effffd77eeefffdbff3ebd5f7e775ef7cfffed37effffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffee97bdbff3eb55f6e775c67c6ffad27aee97bdbff3eb55f6e775c67c6ffad27aef97bfbffbff5ffeff7fc6fd6ffafafbee97bdbff3eb55f6e775c67c6ffad27afefdf1db762bf0b5e7f5ff3ad7ff9576
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x820e00000104180000020820000002108000000420e00000084180000010808000000008000000000e00000000180000000028000000004000000000600000000080000000008000000000
  | 1 => 0x1820c0000030404000005084000000a107000001420c00000244200000048830000008106000000c210000001841c0000030830000006101000000a21000000144180000028808000004108
  | 2 => 0xa220e000014041c000026083800004c101000009820000001244200000248838000049106000009020e00001204080000240808000012107000001c210000003841c000007083000000e101
  | 3 => 0x312040e000623081c000c09103800180e207000301440e000600881c000c011030001002206000100840e000034041c00004888380000901070000118210000023041c000046083000008c101
  | 4 => 0x800c40c000e24081c001c051030003806206000700840c000e00881c001c011030003004206000511840e000a03881c0014031030002804206000500440e000a00881800120210300018d0207
  | 5 => 0x2491840e001634081c002c48103800588c207000b00840e001524081c002a281038005006207000912040e001223081c002446103000480e207000901440e001200881c0022461030004006208
  | 6 => 0x4a0a240e009404481c012807103802408c207004802240e009000881c0118249040023006206004600840c008c00881c0118011030015490207002a80440e005123081800a2011040014402206
  | 7 => 0xb24811860e011423081c022807103804500a207006a82440e00d502881c01a8489038035090207006a0a240e00d412481c01a0481038034012207006801440e00d002881801a0011038025412207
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
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 160 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_160 : ∀ i, 160 ≤ i → i < 169 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 160 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 169 → wireOK i = true := (range_split (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64)) (range_split wireChecked_96 (range_split wireChecked_128 wireChecked_160)))
def wireS (i : Nat) := if i < 169 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 169 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 169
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
  | 3 => 1
  | 4 => 27
  | 5 => 375
  | 6 => 444
  | 7 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc4bdeca8
  | 4, 0 => 0xfb18a250e2bad1edc4741110b9768b85b309e4a5a6af633c9f39b40b9a989de3989eb1288b87988689b5caa87a65dabf76adf2ea69cd8cd063aac3d2626051ff4d12625046e5f190369966b53333d60b31e8888c23a17cc0237ac1a222e74b3019a978920fef613b042c0d13
  | 5, 0 => 0x3025b92d2eb1ac052e108c772a9280592a6173312924165028ebdc40285a13d1271655d926940ce9259b66ac2570740f2497744b2278f9c721b268fa2060cfbf2022cc481f59356d1e5e90ba1af66afe1a6a579f19d5282319d1777d1952b1e91905a3c518503e881808401617d6235a17d52a8416027dab15b23a5c15531fde149d7b97147b11091436202612500780123c07f61173c5b51034f2250fd6416d0fbb749a0f6807b20f2c4af60ef22e1c0ea037970e61368f0d96839b0d8218a10bb40a190b0fc0460aea80a90a1cbd450a105bd409844875096ddf5b07dab1f006fa6a0e05ec9d8c057b435c047f88ad02ba506701049b2800b1810e008404a1
  | 5, 1 => 0x55fdf76b546d51ae5324649b52b1b91f52aa1f2b5216f3f84f0d5ac54f06f9aa4ee770c64ea848f24e2f9c214df625ac49ca484549610d34485bdd2147fd2c69470ad53946f0086646affea646493ba04574288e4553ac6544db03ad4441741443e2c35c43a5448f4377d9674362163742ebc60842b883d74294d34c4259f710425759d441cda7124095f0ed3f9904343d595d263bb05efd3a9f8aff3976f56c38d802373756a90f36f7f857367fbd9435caf08035be991a358863cc355839e7351a1ad635054274342218813412eb4433ec302633d6de7c337966f53358b9b4331ab63d318ad39f316f3ed731567aaf31357d5730f2a3a030ead9673093f2e8
  | 5, 2 => 0x7afb8d177addb3737a6f8c3f7a41313f7928538f782e51cd77403d8275ee93fb757710bf7551c519752d4e937517cdda74805dbf73f7ea0d7351bea172f29d6b72e4f2c97287577972319208717410f17082b5627032c2506f9d3f306e93afdd6e9295eb6d2390a86c39d6406b20111f6b1ee79168dd7e2568516ac6681f6d3367f8b21566bd70ba65a20920653667d864ff258f640dd24563b8757c639ce9276321c48a63150b4f62ba89ee62b10a30628b588d628a4f126232aa9c61c1332d619606fd60989d9a600bd3495fc821cd5f8eb4525f32d7445cc2323a5c9f51985c9459ad58c832465887babb57cc5b675757601457395e09566fc35c56025f9c
  | 5, 3 => 0xa322e3a5a27ee441a26ef0aca1bdbfc7a0ba5e1f9ec1fb6a9c6afba49c4440869bd177559bc3d4239bb0ca149b72c69d9ad17cf39a558d3499c74f37992557749827272397f1f6ae9731bf2296b23d6995e53339952171d293f6c6069399e3e993068063926a30c4917c26b090c2684a90a31a3390a0db9c8fd5c7358ec0617f8e61b0c78e344e208df3770c8dd59d688d6763ad8cf18a178baa6fb98b84ec7a8a9ca3378a2b490788b8e01f887adca8871f616e870e5bc286e15df7865fba9b85f419538579b3c9856186b984a576758461cac8845a9aa28394d985832aac45822987dd815298a87f900a827dab303e7d7fe3b57cf58bf77bd5681a7b69c6d2
  | 5, 4 => 0xcf6ab652cf5166a9ce6652eecdc4382acd98ca1fcd72e020c8c158e7c86d6840c864990cc855b79fc81f73d5c80316e3c78ae7a4c741f269c605e405c4314747c3e782cfc2cce36ec240d00fc20962d1c1773562c124e8fcc12042a6c056b5cfbfcd030dbfaf7074be37caf6bcb67f83bc3f63ebbc141ba5bba7fe02b8704c24b75f0a0ab73f8126b7005952b5c96ef2b50b2ceeb44a0874b3a58a30b29ec3b9b1bc0612b15e8d17b0c09067af7648c1af62e599aeea3562ae4db32ead48f903acc2ace1ac429df5abfd54efabcf8570aaf20c22aab20770aa8859cfaa29a917a9388e23a8ece28ba8278f7ea65d1b10a5b82e9ea4417ab6a4086f5da398c591
  | 5, 5 => 0xff0a4dc9fcde5778fc87876cf96b0fbdf8fae912f8abe5e1f71871dff6b9c127f68c5e80f62dadc8f615e4c0f5912b94f4028019f350c193f2835967f1a752f6f01a7ef8ee7e17acedfb8c94edb99719ececbc24ec550e6cea520ecbe9ab8079e85ec4d3e5aa1b88e42d787ae3fedfb8e3c1d732e3a1651be335c3d3e299419fe2285881e1ddce6fe19c4522e18063efe15bb379e0686aeaddf6427cdb4da194db3d0329db1fc907db1c7941dac18e35daa4f1e7d7e45402d66dbe4fd5d12ed4d4292597d4182c9bd3f5e26ed1d940e4d18accfdd1358e85d0a97b26
  | 6, 0 => 0x2a6173312962e93a289d7f4b28885e3d26460bbe25bbc8ca24a78eaa243b9df423bc365422dde50422d0d7132100ebab1fbaf39c1f8b2de01f28ee071ee1a9111e48fa021d61377d1c7348851c47f0511b386f901acbddc71a81b71a19780575195f743017da98b31756a91c16a25f60145db8a313b9c311124c7d47121598db1156fd101116768010f5732510e8f32d109d7f541034f2250fd6416d0f85a7b30f6807b20f4114950ef334200eefe14a0b8b0e640afefb050ae6a622099fbfb70986ee2008f8b390083f951a06b88e9104c36f2003fc830603fa344103d3173b03b5e5e901fcf09001fa9aa10112603d0106f93800e12dae00c9958b0030e67c
  | 6, 1 => 0x4ecd458b4e47719d4d99e4c54d74c1dd4c06e7864b3ffb6c4b29f2c94abdd948494068f6483c620547dcd74c4637ada745ab9a48449839e4444e756c4441741444099ede43dfc31f43bc545e438ca306437d8b7f4377d967433ec29142e5c3df41be9d26413f45b740bda86c3f559bb83e8ac9123e0a75e93df4d4423df21a033de0a4813b21a1e03a0288b939c16f50393df5b338a7ae26389daa1c3848117737bbfe183749e053364d22af3537f89935259d0434d6177a343d686b340c7ccd33ab64fa32ebfd3a327c7d0432624a7831a0703c317d563131430c2d31005a5930ead9672f9ed8a72f3fda462eed41ef2d3836de2d299f7e2ce82b992b321921
  | 6, 2 => 0x7332181f70e5847a70b76d15704f405f703d27fd70235e056f7ca5436f496b4e6d7d12cd6d5f81be6ccab9e86c6881536b90307d69393e0e6877815a67fc7d5966c80b7566c3bcfe66c13ad865ac714065a20920653667d86513c2316446730f63fc740c639ce9276352d6ca62bc2c9961a94713610858a46084115f5f542ded5f3e9b105f3174415eee99cc5ee01e1c5e540abd5e21dcbe5dcf7d955d7a9f8a5d261f245cc2323a5cb8b8815ca9234c5c2c0a365b9ff6d75a4c472b59ccaf0c59414839592f979c58b4109958add89e574216ff56acf56156848cfb54cebd055489a33d545cd50b52aa1f2b52007193516491bd50796b0a506b030a504cdaad
  | 6, 3 => 0x964799e59598f8d894c9e0f5938a29819360afdc92e61e959132a11390b5a53b90a0db9c900e76628f25c5448e72be008cff9f0a8c7e9ded8c15ac668ba063bc8b84ec7a8b14505d89df576689d3a35a8946a85785f41953857c0569857113ac856ec4e784b94e4f827b89de8241554381357f0280fde0d4801619aa7f6599de7f5504e57ebc55d67e8bd46d7e881a727dffc10e7dbfabec7da426277d1812c87cc1f5777c3128037c198fe07bf065337b80e0d17afb8d177acb015e7ac136d27a7cad1d79d2025a79bff56a7979e6f5794d8385788d0285782e51cd780b1a12779422d4761bee3675488a7c74e8e1f874d7e0ad74a3baee747577fd744bcd4e
  | 6, 4 => 0xc1ca31ebc18bff01c13e1e8cc0ca2c5ebdedfb5ebd4d74f1bb989a3cba123ac2b79a6cebb750cc4db70e598cb6ac893fb67a6c83b6476d72b5d72424b5810d73b51ff5a0b4e69fc1b4d3ee5bb479dde1b418b767b3c54776b36f8b01b36186d4b3409a61b2f1e6d7b2c8d7c5b2b79cd3b273cd67b0ecc6deb0b46aecb0821751b0180edeae1a988cadbd5085accb4d93ab5134f3aaf972f6a9550c6ba8c1066ea6821376a5e25b97a4d17b18a3491945a323d1d6a294aa3ba1ed9534a0ffbe869ff788ff9f558bab9c6afba49ad404d69a6a56d39a272de599574d21994ab40098cbbc439852f4fe9816f00697d04698975ed02b97443339971257e396d99fb1
  | 6, 5 => 0xe494df46e3c1d732e37bfdece335c3d3e2d1e269e2a423ade299419fe2065f60e0632a72dea8d90cdddf9d47dbb301e1dbb18e7edb4354c3db3492a6dafec81ddae6b231da7a5398d8f38acbd7fc5628d7f91da1d7e93eb9d740a434d61c95b5d614e71ed5faf238d59c4180d520cc98d5012384d4881d89d4547410d3798aa9d2a898c5d21a5b9ed1191397d0b6ed31d02f1cc8cff00117cf929df7ce626c70cdf06ea1cc9e836fcc3269eecc003137cbc1f1d2cabebd4dc9a57ac7c99fd69fc9008e79c7d0788ec7ac3e4dc7a5af52c7902569c771c7d6c5ba9f02c58b717ac57e2f84c4ec6a0dc487a40bc40d77b8c3e18351c344b8bcc2be4c71c29a51a8
  | 6, 6 => 0xfffcab18ffc0ee5cffc0349afee0d219fe6ffb15fe5e4c57fdf10938fcde5778fcc1f08dfcb2c350fc8b3068fc3f9204fbf13dc3fbdcfa7dfb738a5afb534a36fb439ac1faa4ff3afa598b61fa0c502bfa0185a3f9f2e03df8aa157cf71871dff696896cf68c5e80f66e977af66afed4f4a6a8c5f3ab496ff2f4b397f2d73ca8f2835967f256cf10f204cb47f1fa7d4df1024a4cf09884d1ebae71adeb64c08beaadceb4ea520ecbe9ca0698e99fdeb7e953c3a4e8865fd0e869efc8e7ad1545e72101e6e7146636e708ad03e702f0b4e68852d7e6847fb2e6804f56e66f4d47e63be0ffe5537acfe5134bd5e4f948cd
  | 7, 0 => 0xfdf10938e7ad1545e7146636dda09adccc9e836fc7ac3e4dc57e2f84c50133acb9bca21d938a29818cff9f0a788d02856921a5eb6888f6dc66c80b75653667d8438ca306433ec291390efd913848117736487f0126460bbe1acbddc71944d73e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x61
  | 4, 0 => 0x184226c3a4683069818dc3a41e157841e9060ff83d343103
  | 5, 0 => 0x9608526b6a86841a006030276178b44f9e67c2b0e10404038602708c078312b104275715ee1098b24d041440a0d933390c18824b7c2ad0e2
  | 5, 1 => 0x140c1e16c7806262ab760e182a9d662a10a6610146a60c5102ac3b83bfd800341931e0072086f14216110d7466c062a8b3340329dc39ce10
  | 5, 2 => 0x14fc1e5589159a10a813985b4500063049a723309a180c1801830bc7360fa0789f416b089400a4b099ba4ae44830c0f80d62301b00736480
  | 5, 3 => 0x123150ca09595ca27599a67805044aafe031385984c18550119e90e519a249798246545997f5a6754d101ead19d004000cc21558c201466a
  | 5, 4 => 0xc140209019461e0c3068c06330a64d0a2ac72006254a0e100598c82bc41950c183050ac3130c3acee1004b2c185121791d0024460b30724d
  | 5, 5 => 0x15a05d2e41caa4f1e949230f0af23054fbcb00f5000c70c362cb9614305170201842180f2cd2f610ab1a14626c0138c0
  | 6, 0 => 0x22060c4e2989a6000481082408a142860910b826012cc48a10c0f894a298c914c44124308d8a145418912058083708633105048100318b1
  | 6, 1 => 0x8600004324609406c00c2e0811b186030a2e29b190244089c018560000080c40b060a2a24500146cd8a18a0da8023060a386c609100402c
  | 6, 2 => 0x30615001850c4a00482143050e5a102b9101dc881c2048a0000608283050002304251020731145440e1230d8914324e01409b2562cc600
  | 6, 3 => 0x1945163a30e9b36030046450009420470c1c3c29b422400c36c0506cb945492a2848118310b9422800a18a908c628923114058801224201
  | 6, 4 => 0x14e4a8158000081420a8014e400610004b412284c212221085821005100070c1008d84402048116044014209901c02848e187430c125c501
  | 6, 5 => 0x182c09618245080c1063018332806238003422848a507c40a2628f011818431019450a58bc0800a9610814c5a9d082020c4818485002948a
  | 6, 6 => 0x43082b3623853418cdc80106c09b0924549001050aca5451900480891408094188418a1020609187080a2a28c0a2a28a00202861d
  | 7, 0 => 0x142850610204060c043060c18307141830a0204088
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 39 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_160 roots_160 5 s ws hint
  | 1 => checkCutEntry dom_308 roots_308 6 s ws hint
  | 2 => checkCutEntry dom_322 roots_322 5 s ws hint
  | 3 => checkCutEntry dom_347 roots_347 4 s ws hint
  | 4 => checkCutEntry dom_350 roots_350 5 s ws hint
  | 5 => checkCutEntry dom_362 roots_362 5 s ws hint
  | 6 => checkCutEntry dom_376 roots_376 7 s ws hint
  | 7 => checkCutEntry dom_377 roots_377 8 s ws hint
  | 8 => checkCutEntry dom_382 roots_382 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_383 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_160 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_308 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_322 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_347 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_350 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_362 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_376 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_377 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_382 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_383 goalM u ys) : RunD dom_383 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_383 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 60 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_432 : ∀ i, 432 ≤ i → i < 456 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_456 : ∀ i, 456 ≤ i → i < 470 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 456 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 470 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 z5_144) (range_split z5_168 (range_split z5_192 z5_216)))) (range_split (range_split (range_split z5_240 z5_264) (range_split z5_288 (range_split z5_312 z5_336))) (range_split (range_split z5_360 z5_384) (range_split z5_408 (range_split z5_432 z5_456)))))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 386 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 386 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 z6_168))) (range_split (range_split (range_split z6_192 z6_216) (range_split z6_240 z6_264)) (range_split (range_split z6_288 z6_312) (range_split z6_336 (range_split z6_360 z6_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 43 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 19 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 43 → Z 7 i = true := (range_split z7_0 z7_24)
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
def RootG (s : Nat) := ((roots_383.map (· &&& dom_383)).sublists.all
  (rootCheck dom_383 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_383 roots_383 goal_383 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_383

theorem low_383 : Lower dom_383 roots_383 goal_383 9 := S_383.noCircuit

def dom_384 : Nat := 0xffffffffffffffff
def goal_384 : Nat := 0xf5fff520e4ece4
def roots_384 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_384 : Lower dom_384 roots_384 goal_384 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_383

def target (x : Fin 6 → Bool) : Bool := (69242797578054884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 13]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_384.testBit r.val = true →
    roots_384.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_384.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_384, Avail mask256 roots_384 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_384 hfan 0 roots_384 roots_384 rfl hsup0
  set out := (execN C.gates roots_384).getD C.output 0
  have hout : out &&& dom_384 = goal_384 &&& dom_384 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_384.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_384 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_384 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_384).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_384)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_384).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_384 &&& mask256 = dom_384 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_384 = goal_384 &&& dom_384 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_384, hd63, hout]
  have hncT : ¬ IsConst dom_384 goal_384 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_384 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_384 roots_384 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_384, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_384 roots_384 0 roots_384 from rfl) hwsD
  have hL := low_384 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126714__k10_aux

theorem PEqualNP.Outside.V_meta_126714__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69242797578054884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69242797578054884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126714__k10_aux.upper, PEqualNP.Outside.V_meta_126714__k10_aux.lower⟩
