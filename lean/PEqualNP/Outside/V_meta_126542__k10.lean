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
namespace PEqualNP.Outside.V_meta_126542__k10_aux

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

def dom_89 : Nat := 0x4400440044004400
def goal_89 : Nat := 0x440000000400
def roots_89 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_89
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(14, 46), (26, 10), (58, 42), (14, 10), (62, 46), (58, 46), (26, 42), (30, 46), (14, 42), (58, 10), (30, 10), (62, 42), (26, 46), (30, 42), (62, 10)]
def r1sG : List Nat := [0xe, 0x1a, 0x3a, 0xe, 0x3e, 0x3a, 0x1a, 0x1e, 0xe, 0x3a, 0x1e, 0x3e, 0x1a, 0x1e, 0x3e]
def r2sG : List Nat := [0x2e, 0xa, 0x2a, 0xa, 0x2e, 0x2e, 0x2a, 0x2e, 0x2a, 0xa, 0xa, 0x2a, 0x2e, 0x2a, 0xa]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xe0e0e0a0a0a, 0x1a1a1a0a0a0a, 0x1e1e1e0a0a0a]
def goalM : Nat := goal_89 &&& dom_89
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0d76fed
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x110011000000000022000000220000004000400040004000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x128d3f7b6d99
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7d400010b1
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_89 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_89 goalM u ys) : RunD dom_89 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_89 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_89.map (· &&& dom_89)).sublists.all
  (rootCheck dom_89 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_89 roots_89 goal_89 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_89

theorem low_89 : Lower dom_89 roots_89 goal_89 4 := S_89.noCircuit

def dom_121 : Nat := 0x500050005000500
def goal_121 : Nat := 0x40000000500
def roots_121 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_121
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(40, 42), (40, 8), (26, 10), (24, 8), (58, 42), (26, 42), (56, 42), (24, 10), (40, 10), (56, 8), (58, 10), (26, 8), (24, 42), (56, 10), (58, 8)]
def r1sG : List Nat := [0x28, 0x28, 0x1a, 0x18, 0x3a, 0x1a, 0x38, 0x18, 0x28, 0x38, 0x3a, 0x1a, 0x18, 0x38, 0x3a]
def r2sG : List Nat := [0x2a, 0x8, 0xa, 0x8, 0x2a, 0x2a, 0x2a, 0xa, 0xa, 0x8, 0xa, 0x8, 0x2a, 0xa, 0x8]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x181818080808, 0x1a1a1a080808, 0x282828080808]
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x74e3af66
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x140014000000000280000002800000400040004000400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x19d4ff7e4c34
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x41c400035f5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_121.map (· &&& dom_121)).sublists.all
  (rootCheck dom_121 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_121 roots_121 goal_121 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 4 := S_121.noCircuit

def dom_166 : Nat := 0x5500550055005500
def goal_166 : Nat := 0x440000000500
def roots_166 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_166 : Lower dom_166 roots_166 goal_166 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 40, 42)] (by decide +kernel) (by decide +kernel) low_89

def dom_170 : Nat := 0x550000005500
def goal_170 : Nat := 0x440000000500
def roots_170 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_170
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(44, 46), (40, 42), (14, 46), (40, 8), (14, 10), (12, 8), (12, 46), (40, 46), (44, 42), (12, 10), (40, 10), (14, 42), (14, 8), (44, 8), (12, 42), (44, 10)]
def r1sG : List Nat := [0x2c, 0x28, 0xe, 0x28, 0xe, 0xc, 0xc, 0x28, 0x2c, 0xc, 0x28, 0xe, 0xe, 0x2c, 0xc, 0x2c]
def r2sG : List Nat := [0x2e, 0x2a, 0x2e, 0x8, 0xa, 0x8, 0x2e, 0x2e, 0x2a, 0xa, 0xa, 0x2a, 0x8, 0x8, 0x2a, 0xa]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c080808, 0xe0e0e080808, 0x282828080808]
def goalM : Nat := goal_170 &&& dom_170
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x56160f35314ae6a4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000140000001400220000002200110000001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa58bfb751814e7eb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49c700c5cfd73028
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_170 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_170 goalM u ys) : RunD dom_170 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_170 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_170.map (· &&& dom_170)).sublists.all
  (rootCheck dom_170 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_170 roots_170 goal_170 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_170

theorem low_170 : Lower dom_170 roots_170 goal_170 4 := S_170.noCircuit

def dom_175 : Nat := 0x5500550055005500
def goal_175 : Nat := 0x440000000500
def roots_175 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_175
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(44, 46), (40, 42), (14, 46), (40, 8), (26, 10), (24, 8), (58, 42), (14, 10), (12, 8), (62, 46), (12, 46), (40, 46), (44, 42), (58, 46), (12, 10), (60, 46), (26, 42), (56, 42), (30, 46), (24, 10), (40, 10), (14, 42), (56, 8), (58, 10), (14, 8), (30, 10), (44, 8), (28, 8), (62, 42), (26, 8), (26, 46), (12, 42), (28, 46), (24, 42), (56, 46), (60, 42), (28, 10), (44, 10), (56, 10), (30, 42), (30, 8), (60, 8), (62, 10), (58, 8), (24, 46), (28, 42), (60, 10), (62, 8)]
def r1sG : List Nat := [0x2c, 0x28, 0xe, 0x28, 0x1a, 0x18, 0x3a, 0xe, 0xc, 0x3e, 0xc, 0x28, 0x2c, 0x3a, 0xc, 0x3c, 0x1a, 0x38, 0x1e, 0x18, 0x28, 0xe, 0x38, 0x3a, 0xe, 0x1e, 0x2c, 0x1c, 0x3e, 0x1a, 0x1a, 0xc, 0x1c, 0x18, 0x38, 0x3c, 0x1c, 0x2c, 0x38, 0x1e, 0x1e, 0x3c, 0x3e, 0x3a, 0x18, 0x1c, 0x3c, 0x3e]
def r2sG : List Nat := [0x2e, 0x2a, 0x2e, 0x8, 0xa, 0x8, 0x2a, 0xa, 0x8, 0x2e, 0x2e, 0x2e, 0x2a, 0x2e, 0xa, 0x2e, 0x2a, 0x2a, 0x2e, 0xa, 0xa, 0x2a, 0x8, 0xa, 0x8, 0xa, 0x8, 0x8, 0x2a, 0x8, 0x2e, 0x2a, 0x2e, 0x2a, 0x2e, 0x2a, 0xa, 0xa, 0xa, 0x2a, 0x8, 0x8, 0xa, 0x8, 0x2e, 0x2a, 0xa, 0x8]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0xc0c0c080808, 0xe0e0e080808, 0x181818080808]
def goalM : Nat := goal_175 &&& dom_175
def NN : Nat → Nat
  | 3 => 4
  | 4 => 14
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfa5302d8e432dac2b743336138a2fbea
  | 4, 0 => 0xf4509217b2bd456eb21e852da5742d819f018bce8a2ebc9963613e4b60929da05ff3dd5f467b39e545f6ae1832bf804525114539190706b7
  | 5, 0 => 0x7731f1d07693318f0aefe647
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xd973cb83e863d743
  | 4, 0 => 0xdca747630476504c6314c7324c8764c7644dc734dc754a7604cb734ca724c9764e7634
  | 5, 0 => 0xc7634c7654ca764
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x15401540154000002a802a80280028005500550000000000aa00a000aa00a0015401100154011002a802200000000005500110055001100aa000000aa00000140014001400140022002200220022004400440000000000220022002200220014001400140014000002a8000002a800000000055005500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffff7edfba7beffd9ff6ffcfce6c14d2ba4bffffffeff7f5ffdf7befa2f4ce4c10c2a240fffffedfff7bffdf7acfa270e7b99f24d7858d8073a522d48c0010802240727f8c5add2b184660db287a002085305d8f3193eb2d45b4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x308fd027be47308fd027be47308fd027be4710054004ae0574ffd2bffed7308fd027be478b002d40012800000000000010054004ae0574ffd2bffed7308fd027be478b002d400128effabffb51faffffffffffffcf702fd841b8
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 4 => 12
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9b4a28fc020ca31acc4fb2ea4d56d409e62cb8d7731f1d07693318f4557edd7393221f8186846760c3a193d0aefe647
  | 5, 0 => 0xf28f800baf0357c57d4ff3567c4039356a3d53ef5ed18b94
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xcf4bf0
  | 5, 0 => 0xd0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_89 roots_89 4 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 4 s ws hint
  | 2 => checkCutEntry dom_166 roots_166 5 s ws hint
  | 3 => checkCutEntry dom_170 roots_170 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_175 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_166 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_170 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_175 goalM u ys) : RunD dom_175 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_175 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_175.map (· &&& dom_175)).sublists.all
  (rootCheck dom_175 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

theorem noCircuit : Lower dom_175 roots_175 goal_175 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_175

theorem low_175 : Lower dom_175 roots_175 goal_175 6 := S_175.noCircuit

def dom_205 : Nat := 0x200020002000200
def goal_205 : Nat := 0x200000000000200
def roots_205 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_205
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(41, 57), (25, 57), (25, 9), (41, 9)]
def r1sG : List Nat := [0x29, 0x19, 0x19, 0x29]
def r2sG : List Nat := [0x39, 0x39, 0x9, 0x9]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x191919090909, 0x292929090909]
def goalM : Nat := goal_205 &&& dom_205
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x49d415a825e81b291adc0042
  | 3, 0 => 0x25e81b291adc004203ed0a07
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
  | 0 => 0x8000800000000020000000200000000008000000080000000002000200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_205 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_205 == dom_205) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_205 goalM u ys) : RunD dom_205 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_205 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_205.map (· &&& dom_205)).sublists.all
  (rootCheck dom_205 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_205 roots_205 goal_205 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_205

theorem low_205 : Lower dom_205 roots_205 goal_205 4 := S_205.noCircuit

def dom_229 : Nat := 0x2200220022002200
def goal_229 : Nat := 0x2200000020000200
def roots_229 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_229 : Lower dom_229 roots_229 goal_229 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2000200020002000, 9, 13)] (by decide +kernel) (by decide +kernel) low_205

def dom_236 : Nat := 0x22002200
def goal_236 : Nat := 0x20000200
def roots_236 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_236
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(25, 29), (13, 29), (25, 9), (13, 9)]
def r1sG : List Nat := [0x19, 0xd, 0x19, 0xd]
def r2sG : List Nat := [0x1d, 0x1d, 0x9, 0x9]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xd0d0d090909, 0x191919090909]
def goalM : Nat := goal_236 &&& dom_236
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x94eb46ac72ec9e8d6528a801
  | 3, 0 => 0x9c08be6f72ec9e8d6528a801
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0x383388d2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880000020002000080008000002200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_236 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_236 == dom_236) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_236 goalM u ys) : RunD dom_236 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_236 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_236.map (· &&& dom_236)).sublists.all
  (rootCheck dom_236 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_236 roots_236 goal_236 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_236

theorem low_236 : Lower dom_236 roots_236 goal_236 4 := S_236.noCircuit

def dom_284 : Nat := 0x88008800
def goal_284 : Nat := 0x80000800
def roots_284 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_284
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(15, 31), (27, 31), (27, 11), (15, 11)]
def r1sG : List Nat := [0xf, 0x1b, 0x1b, 0xf]
def r2sG : List Nat := [0x1f, 0x1f, 0xb, 0xb]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xf0f0f0b0b0b, 0x1b1b1b0b0b0b]
def goalM : Nat := goal_284 &&& dom_284
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc72960feab75905879133b05
  | 3, 0 => 0xc72960fe973d786e79133b05
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe2e0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88000000800080000800080000008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_284 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_284 == dom_284) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_284 goalM u ys) : RunD dom_284 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_284 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_284.map (· &&& dom_284)).sublists.all
  (rootCheck dom_284 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_284 roots_284 goal_284 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_284

theorem low_284 : Lower dom_284 roots_284 goal_284 4 := S_284.noCircuit

def dom_285 : Nat := 0x8800880088008800
def goal_285 : Nat := 0x8800880080000800
def roots_285 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_285 : Lower dom_285 roots_285 goal_285 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880000000000, 15, 47)] (by decide +kernel) (by decide +kernel) low_284

def dom_308 : Nat := 0xa000a000a000a00
def goal_308 : Nat := 0xa00080000000a00
def roots_308 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_308 : Lower dom_308 roots_308 goal_308 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x800080008000800, 41, 43)] (by decide +kernel) (by decide +kernel) low_205

def dom_353 : Nat := 0xaa00aa00aa00aa00
def goal_353 : Nat := 0xaa008800a0000a00
def roots_353 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_353 : Lower dom_353 roots_353 goal_353 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 41, 43)] (by decide +kernel) (by decide +kernel) low_229

def dom_357 : Nat := 0xaa000000aa00
def goal_357 : Nat := 0x880000000a00
def roots_357 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_357
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(45, 47), (41, 43), (15, 47), (13, 9), (15, 11), (41, 9), (41, 47), (13, 47), (15, 43), (41, 11), (13, 11), (45, 43), (45, 9), (15, 9), (13, 43), (45, 11)]
def r1sG : List Nat := [0x2d, 0x29, 0xf, 0xd, 0xf, 0x29, 0x29, 0xd, 0xf, 0x29, 0xd, 0x2d, 0x2d, 0xf, 0xd, 0x2d]
def r2sG : List Nat := [0x2f, 0x2b, 0x2f, 0x9, 0xb, 0x9, 0x2f, 0x2f, 0x2b, 0xb, 0xb, 0x2b, 0x9, 0x9, 0x2b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xd0d0d090909, 0xf0f0f090909, 0x292929090909]
def goalM : Nat := goal_357 &&& dom_357
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x71c6f560561f9e3a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000a0000000a000880000008800220000002200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9a63fd9d2114deeb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49c700c5cfd73028
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_357 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_357 goalM u ys) : RunD dom_357 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_357 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_357.map (· &&& dom_357)).sublists.all
  (rootCheck dom_357 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_357 roots_357 goal_357 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_357

theorem low_357 : Lower dom_357 roots_357 goal_357 4 := S_357.noCircuit

def dom_361 : Nat := 0xaa00aa00
def goal_361 : Nat := 0xa0000a00
def roots_361 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_361
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(15, 31), (25, 29), (27, 31), (13, 29), (25, 9), (27, 11), (13, 9), (15, 11), (13, 31), (25, 31), (27, 29), (25, 11), (15, 29), (13, 11), (27, 9), (15, 9)]
def r1sG : List Nat := [0xf, 0x19, 0x1b, 0xd, 0x19, 0x1b, 0xd, 0xf, 0xd, 0x19, 0x1b, 0x19, 0xf, 0xd, 0x1b, 0xf]
def r2sG : List Nat := [0x1f, 0x1d, 0x1f, 0x1d, 0x9, 0xb, 0x9, 0xb, 0x1f, 0x1f, 0x1d, 0xb, 0x1d, 0xb, 0x9, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xd0d0d090909, 0xf0f0f090909, 0x191919090909]
def goalM : Nat := goal_361 &&& dom_361
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd5835545
  | 3, 0 => 0xaa3cf8f024519544
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x34b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000a000a0000a000a000000aa00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4e36b1c94e36b1c9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x170f170fe8f0e8f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 2, 0 => 0xbb284531
  | 3, 0 => 0xbb284531606bc717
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
  | 0 => checkCutEntry dom_236 roots_236 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_361 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_236 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_361 == dom_361) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_361 goalM u ys) : RunD dom_361 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_361 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_361.map (· &&& dom_361)).sublists.all
  (rootCheck dom_361 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_361 roots_361 goal_361 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_361

theorem low_361 : Lower dom_361 roots_361 goal_361 4 := S_361.noCircuit

def dom_363 : Nat := 0xaa00aa00aa00aa00
def goal_363 : Nat := 0xaa008800a0000a00
def roots_363 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_363
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(45, 47), (15, 31), (41, 57), (41, 43), (27, 59), (25, 29), (27, 31), (15, 47), (25, 57), (13, 29), (45, 61), (25, 9), (27, 11), (13, 9), (15, 11), (41, 9), (13, 61), (25, 59), (27, 63), (41, 61), (13, 31), (45, 63), (41, 47), (25, 61), (41, 59), (15, 63), (25, 31), (13, 47), (45, 29), (27, 29), (15, 43), (25, 11), (41, 11), (15, 29), (45, 57), (27, 43), (13, 11), (45, 43), (27, 57), (27, 9), (45, 9), (15, 9), (25, 63), (13, 63), (41, 63), (13, 43), (13, 57), (27, 47), (15, 61), (45, 59), (41, 29), (25, 43), (45, 31), (27, 61), (15, 59), (45, 11), (41, 31), (25, 47), (13, 59), (15, 57)]
def r1sG : List Nat := [0x2d, 0xf, 0x29, 0x29, 0x1b, 0x19, 0x1b, 0xf, 0x19, 0xd, 0x2d, 0x19, 0x1b, 0xd, 0xf, 0x29, 0xd, 0x19, 0x1b, 0x29, 0xd, 0x2d, 0x29, 0x19, 0x29, 0xf, 0x19, 0xd, 0x2d, 0x1b, 0xf, 0x19, 0x29, 0xf, 0x2d, 0x1b, 0xd, 0x2d, 0x1b, 0x1b, 0x2d, 0xf, 0x19, 0xd, 0x29, 0xd, 0xd, 0x1b, 0xf, 0x2d, 0x29, 0x19, 0x2d, 0x1b, 0xf, 0x2d, 0x29, 0x19, 0xd, 0xf]
def r2sG : List Nat := [0x2f, 0x1f, 0x39, 0x2b, 0x3b, 0x1d, 0x1f, 0x2f, 0x39, 0x1d, 0x3d, 0x9, 0xb, 0x9, 0xb, 0x9, 0x3d, 0x3b, 0x3f, 0x3d, 0x1f, 0x3f, 0x2f, 0x3d, 0x3b, 0x3f, 0x1f, 0x2f, 0x1d, 0x1d, 0x2b, 0xb, 0xb, 0x1d, 0x39, 0x2b, 0xb, 0x2b, 0x39, 0x9, 0x9, 0x9, 0x3f, 0x3f, 0x3f, 0x2b, 0x39, 0x2f, 0x3d, 0x3b, 0x1d, 0x2b, 0x1f, 0x3d, 0x3b, 0xb, 0x1f, 0x2f, 0x3b, 0x39]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xd0d0d090909, 0xf0f0f090909, 0x191919090909]
def goalM : Nat := goal_363 &&& dom_363
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 34
  | 5 => 26
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe67fb020
  | 3, 0 => 0xd4951b6fbe77a40fb817efc2a22b89c39c0a4e7e769d736267e0ed0121a6934c
  | 4, 0 => 0xf923b830f774a0d9f32bc4b4db2d6c0cd74b5868c50a8de1c383c175bfa1add1b9a9ba55b821943ab7bc4a0ab229a0beb1c4568e992126a989187dfe8380902982819d7f81777c127e9f89db78a7965f70daa1906c036e7d6bd6e59265e2333863f181cb5930f6f95419307e4a3cedba4835b3044075581c3f7f85543876c4cf341f765a2ad4c19c
  | 5, 0 => 0xff44f375f8296fcadd6c93adc5c2e916be42cf7fbddd854f9975389793f286ae84c0c520806da6b870daa1906ecb8a7b6ab9664b5930f6f9530fbbb452f062b850d53e574d17c8383f6b82c2392b93c02dc96685182ed30316ee9e0c120d97be0c15a442000ed391
  | 6, 0 => 0x70daa1905930f6f9182ed303
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xa12
  | 3, 0 => 0xbc8077ac4c1729620b3c5e078904ef129d8e53
  | 4, 0 => 0xbda464b48e64b3dab4b41eb45a0c44bda0f4c49644b3d8b405a273b49604062f23b49e14b4de847a0824b562b492cc44
  | 4, 1 => 0x7a0e44c5de94bd926492c834c5de84bd9064b20e64bc9e44c5ed2493ce44c5a474b3d214c5e4b45a4c44c5e4f4b3d014
  | 4, 2 => 0xbbd04493c824
  | 5, 0 => 0xb3d6a4ad9eb411417b3d2967ad48505ecf425ed27ad7167ad2a0b3d074b524f5ae2cf5a16d27ac8b693d6a503d692202f693d01693ce967ad065
  | 5, 1 => 0xf5a0898b49eb5059693202cb4190127ac880c5a4b4b3dcb42decf5a141692cc96a3d685
  | 6, 0 => 0xb3d694b3d684b49eb4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000aa000000aa00000000000000a8008800a8008800a2002200a2002200a000a000a000a000a0000000a0000000880088008800880022002200220022000a000a000a000a000000aa000000aa00000022000000aa0000000000aa00aa0000000000aa00000000000000a000a000000000000a000a00000000000000aa00
  | 1 => 0xaa00aa00aa000000aa00aa00a000a000aa00aa0000000000aa00a800aa00a000aa00a000aa00a000aa00a000a000a000aa008800aa008800aa008800aa000000aa008800a0008000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x22884c8a486197000000000000000086182ca620450d279e7d359dfbaf2dcd36b365a31668300000000000000086182ca620450d279e7d359dfbaf2d32c94c9a5ce997cdd77b375b79e68fdd77b375b79e68fe69eedaee977bf222884c8a4861970c416a124a11628222884c8a4861970c416a124a116282
  | 1 => 0x3be95edb5ee9d7ddd77b375b79e68f19611251168840defbeffefeb77ff3efbeffefeb77ff3cd36b365a316683a6986cae68659f222884c8a4861970841020242004082
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd775c4637bf0776c635c4403af05147ffbc3bffff56fb9355fc636bdaf663359c023efd06e31351c0236bd06627dabc39cf7650db82543c63089af24cca63fdc102f91c288a3b9c840f88908003918000f8001940393b410fa6211400023410026211400023410026208003918000f80008003918000f800
  | 1 => 0xf7ffc6e7fff07fff7ffc6e7fff07ffe6bfc6c4bef059df7ffc6e7fff07fff77dc463fff07f7f77dc463fff07f7ffffc7fffff57fff7ffc6e7fff07fff7ffc6e7fff07ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6105000000610300000061020000006101000000610000000051020000002103000000210200000021010000002100000000000500000000040000000003000000000200000000010000000000
  | 1 => 0x2440c2030013408202001240920100038092000002406200000004d1030000049101000000e103000000a105000000a103000000a102000000a101000000a100000000910300000091010000009100
  | 2 => 0x950304d303
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked : ∀ i, 0 ≤ i → i < 25 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 25 0 = true)
def wireS (i : Nat) := if i < 25 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 25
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
  | 2 => 2
  | 3 => 21
  | 4 => 75
  | 5 => 45
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xea8a8cf418f24d52
  | 3, 0 => 0xfeaf84e5fdb94c46fb29e48ffa2d2cfaea8a8cf4ccc22431ca8529bb60325f3f5b728d235a1123fa5419307e4835b3043c1308153be37e053954164e2c988bf82b6d57ee24d6776f1804137c0669c12c06465bbb
  | 4, 0 => 0xd5b43c0ad15364eccfbc488ecf518be8ccc22431c5f3ca22c5c2e916c43ccd4dbf48d13abe42cf7fbddd854fb2ddfc3db2202490b1bada60b18b5050aefbe899a60b984aa45f2b68a2405e439a7e49ba94fbfb78944571579262c8538dabe5c781e973cb7f660d067e46ad447a34283a7944d1c1789e1a317624cda074575730743c34be70daa1906ebef8806ab9664b64c172cf60325f3f5930f6f95576e0fd547124dd530fbbb45160a45d50206f664867696c48545abf402cfc063ed822ee3c48bb373650c7bb2b5c07e726695ffb1fdfcda61ef691651ae11b47182ed30316ee9e0c136f00e7120d97be10cd62c70da4ef2b0c0c28140ad56f4b05eaeccf
  | 4, 1 => 0xfff2f953ff44f375fb73d4bbfa3baab9ece7559ce87df2f8e818a8c8e7b20e6de70411bcdd6c93add6f27bd1
  | 5, 0 => 0xfc846ffbf2b1c097f25ca246eed10dfdeb84ba77e466cacbdf564c0edbd5774fdbd223c7cb1eb348bf0caf9bbc9e39b9b11ee32eab9c3145a7876227a5a43dc9a2405e439e5428189817514f910843448dfa933287525b26867535128055637f7bbb6ebf70daa1906fe37d0464c172cf5930f6f9587314a15757ccf84cf86f3c4a5121cd44f95e33443089044269f67c424200be3985ae9c2c86de6d1eee6a2d182ed30317b87e2814fb7acc0c0c2814003330b4
  | 6, 0 => 0xf2b1c097f25ca246df564c0e9e5428185757ccf8003330b4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x81c
  | 3, 0 => 0x1070f3d04457de40675d6d7410410793
  | 4, 0 => 0x40d1901542ca2146455192d765000078b2004c129144c1001c341a3802502102952d315014f51404401260a445141551
  | 4, 1 => 0x74c144c14501e582
  | 5, 0 => 0xa0000000040040810800020080450400c1080100280002140048041100040
  | 6, 0 => 0x40001040
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_229 roots_229 5 s ws hint
  | 1 => checkCutEntry dom_285 roots_285 5 s ws hint
  | 2 => checkCutEntry dom_308 roots_308 5 s ws hint
  | 3 => checkCutEntry dom_353 roots_353 6 s ws hint
  | 4 => checkCutEntry dom_357 roots_357 4 s ws hint
  | 5 => checkCutEntry dom_361 roots_361 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_363 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_229 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_285 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_308 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_353 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_357 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_361 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_363 goalM u ys) : RunD dom_363 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_363 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 z4_24)
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_363.map (· &&& dom_363)).sublists.all
  (rootCheck dom_363 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

theorem noCircuit : Lower dom_363 roots_363 goal_363 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_363

theorem low_363 : Lower dom_363 roots_363 goal_363 7 := S_363.noCircuit

def dom_393 : Nat := 0x300030003000300
def goal_393 : Nat := 0x200000000000300
def roots_393 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_393 : Lower dom_393 roots_393 goal_393 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x200020002000200, 56, 57)] (by decide +kernel) (by decide +kernel) low_205

def dom_431 : Nat := 0x3300330033003300
def goal_431 : Nat := 0x2200000020000300
def roots_431 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_431 : Lower dom_431 roots_431 goal_431 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220022002200, 28, 29)] (by decide +kernel) (by decide +kernel) low_229

def dom_487 : Nat := 0xc000c000c000c000
def goal_487 : Nat := 0x8000c00080000000
def roots_487 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_487
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(15, 31), (30, 31), (62, 63), (14, 46), (15, 47), (62, 46), (14, 31), (30, 63), (14, 47), (15, 63), (62, 31), (30, 46), (15, 46), (62, 47), (14, 63), (30, 47)]
def r1sG : List Nat := [0xf, 0x1e, 0x3e, 0xe, 0xf, 0x3e, 0xe, 0x1e, 0xe, 0xf, 0x3e, 0x1e, 0xf, 0x3e, 0xe, 0x1e]
def r2sG : List Nat := [0x1f, 0x1f, 0x3f, 0x2e, 0x2f, 0x2e, 0x1f, 0x3f, 0x2f, 0x3f, 0x1f, 0x2e, 0x2e, 0x2f, 0x3f, 0x2f]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3e3e3e2e2e2e]
def goalM : Nat := goal_487 &&& dom_487
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x910e1da707629629
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c00000000000c0000000c000000080008000800080004000400040004000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2424aca61211edee
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfbbc46c7e7d71828
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_487 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_487 goalM u ys) : RunD dom_487 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_487 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_487.map (· &&& dom_487)).sublists.all
  (rootCheck dom_487 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_487 roots_487 goal_487 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_487

theorem low_487 : Lower dom_487 roots_487 goal_487 4 := S_487.noCircuit

def dom_510 : Nat := 0xcc00cc00cc00cc00
def goal_510 : Nat := 0x8800cc0080000c00
def roots_510 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_510 : Lower dom_510 roots_510 goal_510 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 30, 31)] (by decide +kernel) (by decide +kernel) low_285

def dom_549 : Nat := 0xf000f000f000f00
def goal_549 : Nat := 0xa000c0000000f00
def roots_549 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_549 : Lower dom_549 roots_549 goal_549 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 56, 57)] (by decide +kernel) (by decide +kernel) low_308

def dom_556 : Nat := 0xf000f0000000000
def goal_556 : Nat := 0xa000c0000000000
def roots_556 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_556
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(58, 59), (41, 57), (41, 43), (56, 57), (40, 42), (58, 42), (40, 43), (40, 57), (41, 59), (56, 59), (56, 42), (58, 43), (41, 42), (58, 57), (40, 59), (56, 43)]
def r1sG : List Nat := [0x3a, 0x29, 0x29, 0x38, 0x28, 0x3a, 0x28, 0x28, 0x29, 0x38, 0x38, 0x3a, 0x29, 0x3a, 0x28, 0x38]
def r2sG : List Nat := [0x3b, 0x39, 0x2b, 0x39, 0x2a, 0x2a, 0x2b, 0x39, 0x3b, 0x3b, 0x2a, 0x2b, 0x2a, 0x39, 0x3b, 0x2b]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a2a2a2a]
def goalM : Nat := goal_556 &&& dom_556
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfcd6bb07d5fecd4d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000000c000c0000000000a000a0000000000500050000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xae2928211106eef9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x638bdf75ebcf1430
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_556 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_556 goalM u ys) : RunD dom_556 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_556 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_556.map (· &&& dom_556)).sublists.all
  (rootCheck dom_556 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_556 roots_556 goal_556 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_556

theorem low_556 : Lower dom_556 roots_556 goal_556 4 := S_556.noCircuit

def dom_557 : Nat := 0xf000f000f000f00
def goal_557 : Nat := 0xa000c0000000f00
def roots_557 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_557
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(58, 59), (41, 57), (41, 43), (27, 59), (56, 57), (40, 42), (25, 57), (25, 9), (40, 8), (26, 10), (24, 8), (27, 11), (58, 42), (41, 9), (26, 59), (25, 59), (40, 43), (24, 57), (40, 57), (41, 59), (56, 59), (26, 11), (25, 11), (26, 42), (41, 11), (56, 42), (58, 43), (41, 42), (58, 57), (24, 10), (27, 43), (40, 9), (40, 10), (24, 9), (27, 57), (56, 8), (58, 10), (41, 8), (27, 9), (27, 10), (25, 8), (26, 8), (24, 59), (40, 59), (56, 43), (25, 43), (26, 57), (24, 11), (40, 11), (24, 42), (26, 43), (27, 42), (26, 9), (25, 10), (58, 11), (56, 9), (41, 10), (56, 10), (27, 8), (58, 8), (24, 43), (25, 42), (56, 11), (58, 9)]
def r1sG : List Nat := [0x3a, 0x29, 0x29, 0x1b, 0x38, 0x28, 0x19, 0x19, 0x28, 0x1a, 0x18, 0x1b, 0x3a, 0x29, 0x1a, 0x19, 0x28, 0x18, 0x28, 0x29, 0x38, 0x1a, 0x19, 0x1a, 0x29, 0x38, 0x3a, 0x29, 0x3a, 0x18, 0x1b, 0x28, 0x28, 0x18, 0x1b, 0x38, 0x3a, 0x29, 0x1b, 0x1b, 0x19, 0x1a, 0x18, 0x28, 0x38, 0x19, 0x1a, 0x18, 0x28, 0x18, 0x1a, 0x1b, 0x1a, 0x19, 0x3a, 0x38, 0x29, 0x38, 0x1b, 0x3a, 0x18, 0x19, 0x38, 0x3a]
def r2sG : List Nat := [0x3b, 0x39, 0x2b, 0x3b, 0x39, 0x2a, 0x39, 0x9, 0x8, 0xa, 0x8, 0xb, 0x2a, 0x9, 0x3b, 0x3b, 0x2b, 0x39, 0x39, 0x3b, 0x3b, 0xb, 0xb, 0x2a, 0xb, 0x2a, 0x2b, 0x2a, 0x39, 0xa, 0x2b, 0x9, 0xa, 0x9, 0x39, 0x8, 0xa, 0x8, 0x9, 0xa, 0x8, 0x8, 0x3b, 0x3b, 0x2b, 0x2b, 0x39, 0xb, 0xb, 0x2a, 0x2b, 0x2a, 0x9, 0xa, 0xb, 0x9, 0xa, 0xa, 0x8, 0x8, 0x2b, 0x2a, 0xb, 0x9]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x181818080808, 0x191919080808, 0x1a1a1a080808]
def goalM : Nat := goal_557 &&& dom_557
def NN : Nat → Nat
  | 3 => 2
  | 4 => 38
  | 5 => 22
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf3b7e5be89839b0f
  | 4, 0 => 0xf3473bd2f23079d8efa036c9e02846b1cff1dd8cc90be6ccc68752eab703b3a5b5ecf1abb47e4f1cb22994dab112d2e0ae129023a4380e84825290cb7b6c9a0b76b39e5d759cdc637525779a6fcda79d6eb6e5a36972886e62b9b2945f0e20a95caeb27c557bedc754652bcd508485d848920d39425cf8a62b8def3c20dc54131fc592190d14d8930bc1d9780867914c062ee1d304dbe2b8
  | 5, 0 => 0xfc7afb25c10504a8ba1f0de8b8051835a1f556789fcd5412836aab3c7c84b47c710dc8a56daa84156b2dba5e679baa0f66c48d5552b8f7973d98a21d30f620a9253fbcd21b5a05d11a4343d714740f11135d4d17015519f0
  | 6, 0 => 0x65ab6c1c5ec5755c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2d241eec93
  | 4, 0 => 0xdda6c4dda2a4deacb4dc0e34b40e04dd8e54dd9844dda0b4d9c624dc5834b45804de2cf4ddecf4dc5c34de2c74ddec74
  | 4, 1 => 0xdeacc4dc5634b45604deacd4dd1834b51804deace4b48e04dd9e14dd8e14de9e34d59e04b45004de8e34d58e04de6c74
  | 4, 2 => 0xd9cc34b1cc04dda474dd96648bc60489c604
  | 5, 0 => 0xdda2f1aeed138d77689c0bbb562f506ed1626ed48b1776ac4ea0dda2e406ec73273768b177ab44ea0dc5e3405a2f02037138d01689c080dda2b4
  | 5, 1 => 0x1bb51880deacf406f563a7b7689d7bbb44ea0dda074
  | 6, 0 => 0xdda2f4dda274
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a000a00a000a0000000000a0008000a000800a0000000a0000005000f0005000f005000f00000000005000c0005000c0050005000f000f005000500050005003000300030003003000300000000001000300010003000000f0000000f000000c0000000c0000003000000030000000000f000f00
  | 1 => 0xf000f000f000000f000f000c000c00f000f000a000000f000f0000000000f000c000f000c00f000c000f000000f000c000c000c00f000c0000000000f0000000f000000f00000000000000e000c000e000c00e000c0000000000c000c000f000f00c000c000c000c00c000c0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x252821e44948a8ce0100002009082006242821c4404088c8242821c4404088c8dbd7de3bbfbf7737cbc118399f1d3137dad6d61a36b25611feffffdff6f7dff9dad7de1bb6b7573173a3bd2bab5fa5f6438118298b1d213653839c2bab1f253601010821890d2126000000000000000001010821890d2126343ee7c660e2cec8
  | 1 => 0xffffffffffffffffcfdd5afddfbd7b3fefe939fddf5db9ffcbc118399f1d3137fefef7de76f2ded9fefef7de76f2ded9cedc52dc56b05a19cac0101816101011fefef7de76f2ded9cac0101816101011ac7c63d454e0dac98840001014001001bc7ee7d674e2dec98c5c42d454a05a098840001014001001
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd0d5fc46d57fe8df10047c04541fc05f5045fc04557fc85f00004c04101ec05bffffb3fbefe13fa4300e30004e811024736fb0916fe11a24effb83fbabe03fa02f2a03b92a8017208c90436e900625d200004004100600528c90036a80002580ffffb3fbefe13fa4736fb0916fe11a248c90036a80002580cff183fba1602f80
  | 1 => 0x300e7c045e9fd07f736ffc957fffda7f300e7c045e9fd07f300e7c045e9fd07f736ffc957fffda7f300e7c045e9fd07f736ffc957fffda7f300e7c045e9fd07f00004c04101ec05b00004c04101ec05b736ffc957fffda7f300e7c045e9fd07fffffbffbeff9ffad736fbc916ff9da2d300e3c004e99d02d
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x40818002040800102020006103000308100018404000a20200041020001081800084080004202000000400000018000000800000020000000
  | 1 => 0x4d0208040098206004910300070818002840c0014204000a101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked : ∀ i, 0 ≤ i → i < 31 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 31 0 = true)
def wireS (i : Nat) := if i < 31 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 31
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
  | 3 => 1
  | 4 => 59
  | 5 => 31
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x5f59fd15
  | 4, 0 => 0xfdc56e24fc7afb25fa2d3292f9167098f5041307ee92b89ae1ad6918d4ea7dddcead8f48cb554c09c554faeac10504a8c08d9fdfc061199abcbd8f6eba98c407ba1f0de8ac359914ab1e0544a6b34ad29d3bfcaa9b90bc2f93c0d64d92a25ab78c7d52c988c169c37cc54c477cb7a6fd75df5587726c2923715567296b2dba5e65b92e7065ab6c1c5ffad00f5ec5755c5c61e4875864121252ea965f505dab934e481ee24a00e71f447e98dd38385d2536c57a053273e5fc318c24582f3f7f062ef4aebf2e28bd0c252034101e6e58771b5a05d11a4343d7181727fa14740f11135d4d170750cf52015519f0
  | 5, 0 => 0xff1e4fc9fb4eee99f468f7d9ecafbb14eaa134e7beeb0ef5bcbd8f6eb50ce645af9f47c7a8db4d38a8b95107a7748acaa6b34ad29ff756979d3208a6938f1195878293d07990e55177f3bf6565ab6c1c5ec5755c533a530a447e98dd3f19e52f3ba1046b2e1c5dfa2d77c0692c25b39224b913bf11d3f9bc0aee02fc
  | 6, 0 => 0xb50ce645938f1195533a530a2e1c5dfa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x16
  | 4, 0 => 0x340b88426480c8a00016a504a84ae000c209950780603acaa4910c7016e5420a0ca6954080
  | 5, 0 => 0x44640481088460882108424184220802110446
  | 6, 0 => 0x8422
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 4 s ws hint
  | 1 => checkCutEntry dom_308 roots_308 5 s ws hint
  | 2 => checkCutEntry dom_393 roots_393 5 s ws hint
  | 3 => checkCutEntry dom_549 roots_549 6 s ws hint
  | 4 => checkCutEntry dom_556 roots_556 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_557 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_308 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_393 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_549 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_556 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_557 goalM u ys) : RunD dom_557 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_557 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 38 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 38 → Z 4 i = true := (range_split z4_0 z4_24)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 22 0 = true)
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
def RootG (s : Nat) := ((roots_557.map (· &&& dom_557)).sublists.all
  (rootCheck dom_557 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

theorem noCircuit : Lower dom_557 roots_557 goal_557 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_557

theorem low_557 : Lower dom_557 roots_557 goal_557 7 := S_557.noCircuit

def dom_582 : Nat := 0xf000f000f000f000
def goal_582 : Nat := 0xa000c000a0000000
def roots_582 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_582 : Lower dom_582 roots_582 goal_582 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c000, 44, 46)] (by decide +kernel) (by decide +kernel) low_487

def dom_615 : Nat := 0xff00ff00ff00ff00
def goal_615 : Nat := 0xaa00cc00a0000f00
def roots_615 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_615 : Lower dom_615 roots_615 goal_615 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 28, 29)] (by decide +kernel) (by decide +kernel) low_363

def dom_619 : Nat := 0xff000000ff00
def goal_619 : Nat := 0xcc0000000f00
def roots_619 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_619
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(45, 47), (41, 43), (44, 46), (40, 42), (14, 46), (15, 47), (40, 8), (14, 10), (13, 9), (15, 11), (12, 8), (41, 9), (44, 47), (12, 46), (40, 43), (41, 47), (14, 47), (13, 47), (40, 46), (44, 42), (15, 43), (45, 46), (12, 10), (12, 9), (41, 11), (41, 42), (14, 11), (40, 9), (13, 11), (45, 43), (40, 10), (14, 42), (15, 46), (41, 8), (13, 8), (45, 9), (14, 8), (44, 8), (15, 9), (15, 10), (12, 47), (40, 47), (13, 43), (12, 11), (14, 43), (12, 42), (40, 11), (13, 46), (44, 43), (41, 46), (45, 11), (45, 42), (44, 9), (44, 10), (15, 42), (13, 10), (14, 9), (41, 10), (15, 8), (45, 8), (12, 43), (44, 11), (13, 42), (45, 10)]
def r1sG : List Nat := [0x2d, 0x29, 0x2c, 0x28, 0xe, 0xf, 0x28, 0xe, 0xd, 0xf, 0xc, 0x29, 0x2c, 0xc, 0x28, 0x29, 0xe, 0xd, 0x28, 0x2c, 0xf, 0x2d, 0xc, 0xc, 0x29, 0x29, 0xe, 0x28, 0xd, 0x2d, 0x28, 0xe, 0xf, 0x29, 0xd, 0x2d, 0xe, 0x2c, 0xf, 0xf, 0xc, 0x28, 0xd, 0xc, 0xe, 0xc, 0x28, 0xd, 0x2c, 0x29, 0x2d, 0x2d, 0x2c, 0x2c, 0xf, 0xd, 0xe, 0x29, 0xf, 0x2d, 0xc, 0x2c, 0xd, 0x2d]
def r2sG : List Nat := [0x2f, 0x2b, 0x2e, 0x2a, 0x2e, 0x2f, 0x8, 0xa, 0x9, 0xb, 0x8, 0x9, 0x2f, 0x2e, 0x2b, 0x2f, 0x2f, 0x2f, 0x2e, 0x2a, 0x2b, 0x2e, 0xa, 0x9, 0xb, 0x2a, 0xb, 0x9, 0xb, 0x2b, 0xa, 0x2a, 0x2e, 0x8, 0x8, 0x9, 0x8, 0x8, 0x9, 0xa, 0x2f, 0x2f, 0x2b, 0xb, 0x2b, 0x2a, 0xb, 0x2e, 0x2b, 0x2e, 0xb, 0x2a, 0x9, 0xa, 0x2a, 0xa, 0x9, 0xa, 0x8, 0x8, 0x2b, 0xb, 0x2a, 0xa]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xc0c0c080808, 0xd0d0d080808, 0xe0e0e080808]
def goalM : Nat := goal_619 &&& dom_619
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x310ac619
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff0000000000f0000000f000330000003300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xaa3f422a6b2cd84ffdfdbdfdb4fb37b5fabfef2e7beefd4f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x504bb701a23ff03f000283010027b0350d10007e08800d40
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 3, 0 => 0x4de81c2a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_619 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_170 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_619 goalM u ys) : RunD dom_619 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_619 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_619.map (· &&& dom_619)).sublists.all
  (rootCheck dom_619 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_619 roots_619 goal_619 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_619

theorem low_619 : Lower dom_619 roots_619 goal_619 4 := S_619.noCircuit

def dom_625 : Nat := 0xff00ff00
def goal_625 : Nat := 0xa0000f00
def roots_625 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_625 : Lower dom_625 roots_625 goal_625 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00, 28, 29)] (by decide +kernel) (by decide +kernel) low_361

def dom_628 : Nat := 0xff00ff0000000000
def goal_628 : Nat := 0xaa00cc0000000000
def roots_628 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_628
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(45, 47), (58, 59), (41, 57), (41, 43), (44, 46), (56, 57), (40, 42), (62, 63), (60, 61), (45, 61), (58, 42), (62, 46), (58, 63), (44, 47), (60, 63), (40, 43), (56, 61), (41, 61), (40, 57), (45, 63), (41, 47), (44, 61), (41, 59), (40, 46), (56, 59), (44, 42), (62, 61), (58, 46), (45, 46), (60, 46), (56, 42), (58, 43), (62, 59), (41, 42), (58, 57), (45, 57), (45, 43), (60, 57), (62, 47), (62, 42), (40, 61), (44, 63), (40, 47), (56, 63), (41, 63), (40, 59), (60, 47), (45, 59), (56, 43), (60, 59), (58, 47), (58, 61), (44, 43), (41, 46), (44, 57), (56, 46), (62, 43), (60, 42), (45, 42), (62, 57), (40, 63), (44, 59), (56, 47), (60, 43)]
def r1sG : List Nat := [0x2d, 0x3a, 0x29, 0x29, 0x2c, 0x38, 0x28, 0x3e, 0x3c, 0x2d, 0x3a, 0x3e, 0x3a, 0x2c, 0x3c, 0x28, 0x38, 0x29, 0x28, 0x2d, 0x29, 0x2c, 0x29, 0x28, 0x38, 0x2c, 0x3e, 0x3a, 0x2d, 0x3c, 0x38, 0x3a, 0x3e, 0x29, 0x3a, 0x2d, 0x2d, 0x3c, 0x3e, 0x3e, 0x28, 0x2c, 0x28, 0x38, 0x29, 0x28, 0x3c, 0x2d, 0x38, 0x3c, 0x3a, 0x3a, 0x2c, 0x29, 0x2c, 0x38, 0x3e, 0x3c, 0x2d, 0x3e, 0x28, 0x2c, 0x38, 0x3c]
def r2sG : List Nat := [0x2f, 0x3b, 0x39, 0x2b, 0x2e, 0x39, 0x2a, 0x3f, 0x3d, 0x3d, 0x2a, 0x2e, 0x3f, 0x2f, 0x3f, 0x2b, 0x3d, 0x3d, 0x39, 0x3f, 0x2f, 0x3d, 0x3b, 0x2e, 0x3b, 0x2a, 0x3d, 0x2e, 0x2e, 0x2e, 0x2a, 0x2b, 0x3b, 0x2a, 0x39, 0x39, 0x2b, 0x39, 0x2f, 0x2a, 0x3d, 0x3f, 0x2f, 0x3f, 0x3f, 0x3b, 0x2f, 0x3b, 0x2b, 0x3b, 0x2f, 0x3d, 0x2b, 0x2e, 0x39, 0x2e, 0x2b, 0x2a, 0x2a, 0x39, 0x3f, 0x3b, 0x2f, 0x2b]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x3a3a3a2a2a2a, 0x3e3e3e2a2a2a, 0x3e3e3e2e2e2e]
def goalM : Nat := goal_628 &&& dom_628
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeda162d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00000000000000cc00cc00000000005500550000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcb8f48e5ed015da2090c00c58c001c82fbdf6fe5efa5fdf2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x384abb2d056f53a6f7b7fed3fbd8fcdb06a000827a800c50
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 3, 0 => 0x6a41bf02
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_556 roots_556 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_628 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_556 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_628 goalM u ys) : RunD dom_628 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_628 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_628.map (· &&& dom_628)).sublists.all
  (rootCheck dom_628 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_628 roots_628 goal_628 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_628

theorem low_628 : Lower dom_628 roots_628 goal_628 4 := S_628.noCircuit

def dom_629 : Nat := 0xff00ff00ff00ff00
def goal_629 : Nat := 0xaa00cc00a0000f00
def roots_629 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_629
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(45, 47), (28, 29), (58, 59), (15, 31), (30, 31), (41, 57), (41, 43), (27, 59), (44, 46), (25, 29), (56, 57), (40, 42), (62, 63), (14, 46), (27, 31), (15, 47), (25, 57), (60, 61), (13, 29), (45, 61), (25, 9), (40, 8), (26, 10), (24, 8), (27, 11), (58, 42), (14, 10), (13, 9), (15, 11), (12, 8), (62, 46), (41, 9), (12, 29), (58, 63), (26, 59), (13, 61), (44, 47), (25, 59), (27, 63), (60, 63), (12, 46), (40, 43), (14, 31), (24, 57), (56, 61), (41, 61), (40, 57), (13, 31), (45, 63), (41, 47), (28, 31), (25, 61), (24, 29), (30, 63), (26, 31), (44, 61), (14, 47), (41, 59), (15, 63), (25, 31), (13, 47), (40, 46), (56, 59), (28, 61), (45, 29), (44, 42), (62, 61), (27, 29), (60, 29), (58, 46), (15, 43), (45, 46), (12, 10), (26, 11), (62, 31), (25, 11), (12, 9), (60, 46), (26, 42), (41, 11), (56, 42), (58, 43), (30, 46), (62, 59), (15, 29), (41, 42), (58, 57), (14, 11), (45, 57), (24, 10), (27, 43), (30, 29), (40, 9), (13, 11), (45, 43), (40, 10), (14, 42), (24, 9), (15, 46), (27, 57), (60, 57), (62, 47), (56, 8), (58, 10), (41, 8), (27, 9), (13, 8), (45, 9), (14, 8), (27, 10), (30, 10), (44, 8), (28, 8), (25, 8), (15, 9), (62, 42), (15, 10), (26, 8), (25, 63), (12, 47), (24, 31), (26, 63), (40, 61), (44, 63), (28, 63), (24, 61), (12, 31), (13, 63)]
def r1sG : List Nat := [0x2d, 0x1c, 0x3a, 0xf, 0x1e, 0x29, 0x29, 0x1b, 0x2c, 0x19, 0x38, 0x28, 0x3e, 0xe, 0x1b, 0xf, 0x19, 0x3c, 0xd, 0x2d, 0x19, 0x28, 0x1a, 0x18, 0x1b, 0x3a, 0xe, 0xd, 0xf, 0xc, 0x3e, 0x29, 0xc, 0x3a, 0x1a, 0xd, 0x2c, 0x19, 0x1b, 0x3c, 0xc, 0x28, 0xe, 0x18, 0x38, 0x29, 0x28, 0xd, 0x2d, 0x29, 0x1c, 0x19, 0x18, 0x1e, 0x1a, 0x2c, 0xe, 0x29, 0xf, 0x19, 0xd, 0x28, 0x38, 0x1c, 0x2d, 0x2c, 0x3e, 0x1b, 0x3c, 0x3a, 0xf, 0x2d, 0xc, 0x1a, 0x3e, 0x19, 0xc, 0x3c, 0x1a, 0x29, 0x38, 0x3a, 0x1e, 0x3e, 0xf, 0x29, 0x3a, 0xe, 0x2d, 0x18, 0x1b, 0x1e, 0x28, 0xd, 0x2d, 0x28, 0xe, 0x18, 0xf, 0x1b, 0x3c, 0x3e, 0x38, 0x3a, 0x29, 0x1b, 0xd, 0x2d, 0xe, 0x1b, 0x1e, 0x2c, 0x1c, 0x19, 0xf, 0x3e, 0xf, 0x1a, 0x19, 0xc, 0x18, 0x1a, 0x28, 0x2c, 0x1c, 0x18, 0xc, 0xd]
def r2sG : List Nat := [0x2f, 0x1d, 0x3b, 0x1f, 0x1f, 0x39, 0x2b, 0x3b, 0x2e, 0x1d, 0x39, 0x2a, 0x3f, 0x2e, 0x1f, 0x2f, 0x39, 0x3d, 0x1d, 0x3d, 0x9, 0x8, 0xa, 0x8, 0xb, 0x2a, 0xa, 0x9, 0xb, 0x8, 0x2e, 0x9, 0x1d, 0x3f, 0x3b, 0x3d, 0x2f, 0x3b, 0x3f, 0x3f, 0x2e, 0x2b, 0x1f, 0x39, 0x3d, 0x3d, 0x39, 0x1f, 0x3f, 0x2f, 0x1f, 0x3d, 0x1d, 0x3f, 0x1f, 0x3d, 0x2f, 0x3b, 0x3f, 0x1f, 0x2f, 0x2e, 0x3b, 0x3d, 0x1d, 0x2a, 0x3d, 0x1d, 0x1d, 0x2e, 0x2b, 0x2e, 0xa, 0xb, 0x1f, 0xb, 0x9, 0x2e, 0x2a, 0xb, 0x2a, 0x2b, 0x2e, 0x3b, 0x1d, 0x2a, 0x39, 0xb, 0x39, 0xa, 0x2b, 0x1d, 0x9, 0xb, 0x2b, 0xa, 0x2a, 0x9, 0x2e, 0x39, 0x39, 0x2f, 0x8, 0xa, 0x8, 0x9, 0x8, 0x9, 0x8, 0xa, 0xa, 0x8, 0x8, 0x8, 0x9, 0x2a, 0xa, 0x8, 0x3f, 0x2f, 0x1f, 0x3f, 0x3d, 0x3f, 0x3f, 0x3d, 0x1f, 0x3f]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xc0c0c080808, 0xd0d0d080808, 0xe0e0e080808]
def goalM : Nat := goal_629 &&& dom_629
def NN : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 70
  | 5 => 353
  | 6 => 347
  | 7 => 56
  | 8 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1fb002cf
  | 3, 0 => 0xbe1edae49da3e7d7828322b7496b2c3405c6c879
  | 4, 0 => 0xdcccd221db48836bd41c1a3fd2931fb9cdaa1738c9ebfe28c3f1985dbdf1f8a1bcecf03fbb2d73f9b7e10b94b3302524b2ba7feab1acc16cb110a9e0ad8daf3ca9b1b57fa58ce6c2a388ed50a2f71992a2bb2fada24b9a0f9c3129f997de28f9973ab1b596f9bbc0958ca09d945eecbe8f321c108f1b8263849b86667fae83be7c7c09d17c63c2427535dc25739b24f972eb6fb46fcac69a6ca161dc6b7c76f56b37837763ccb0065a9acf34507db2614db980734cadf56548068ba841357a083e9facd83de91212317d688b3107c35130a0dfe82f3ac7ef283792ae278383de22c2de322249655b21445cf91b3835011503ead910e4d8a906e016bd04a1107b
  | 4, 1 => 0xfa42e437f76a1176e6309021e00465b6dfbaebafddde509b
  | 5, 0 => 0x3377a3b03376ba2032598a77320ccbb331a319c631275f8330171ad42fb684cf2f9fcfce2f97ab252c16bb392bcfa3432b5beb4e290fbd1824bf5250248060bc1f356c781f2c1ce21dde9c781ddaba3e1d1455881c9dd0a21c964fb21c4d90e61aa4a2c01a859fe8179f11fb17486c9f16b4c1541696174915d0b3cb155b0e91151de59a13664852133b904c123403ea106af058102e3de31024dbc80fbc81e10faf368e0ecc0e910dc353ff0c09f5950bd18e820ba16f540b8fe1d30b5900320a8265e009e321670782e2450711cc4d0684f9910597a839050ce363038da9c60389a197036c8b5402771633024054e60231e7b801e4fb9f00d3644a002f55b2
  | 5, 1 => 0x618e719161467cb6613277df60b70d826092ccdc604bb0c05ee6d5385eb7e3b35d4c76505cb09ae25c1e4b9f5b1ee012595246ce58ce76955836561957837ab05690a088567a0b8356695ab754ad22d0545bd3e852ce61ea50884a6850627b794f6625764e977b694c5869ee4bed27d44be2c4b44b9af64a4977f823496d2a774872efc1483d83bb47d82ee347b8d1fd47229f0346bada9f46a93d61462b2f40451facc044150dbb43812cb84301ab2940c0427b3eef8cea3eee1a743e393d593de912123cf869953c6f8af93c1f5e5c3bdf139f3bdccc2e3ad7833c39c4c9c4396678d7383d3a0f37c712f9375f0b0835f1399f35f10bd935147f943484b09b
  | 5, 2 => 0x912c515f90b8a3b48f074cba8eb314bb8d1362bb8cbbd88e8c9d91278b8bd3068aa5c7fd8925be5c88d9b44187dc389087d12122878e66b7877c633f8665634e83ec60238282262681c961fc818d1264810b581980f53d5c7f73d3447ea001d97e7c99197cf0039e7c9cf1f97bf865807b51ec357a4702967984148d778faf94768f120a768aa732761b645f75f857ea75bc1f67758033b774e8133b7475aece73856750732f0b7871beb31871b7e2b06fb06cec6ee348316e7b16aa6dd98f4d6db0cfba6d741b9d6c555fa26bc823f96b5821896aae60d3689ee4f66794600d6657fe0765877a306519df376330de5e63102f1662cf53c3629229406201f970
  | 5, 3 => 0xbbe0f062bad38fffbace36eab946a735b7554c2eb71c7e3bb64a152bb4b0fb8eb3aca948b39c5129b2ae9d66b2a100b7b27e9605b2108118b1efad8db1e2f6e8b18f2028af39ee21adece829ac655874aa13e2a4aa0d1d73a9ba71a1a9000042a8674e4fa801d6c5a776377ba75917e3a718cd26a66f5995a4d4fec4a392550aa376f396a1403b7f9f7687c99dd8e4099c7f3ee69c646eed9c3456d49c1eb1819be89b7b9b94637c9b6198ef9b1e3c669ae393199ac9b7c19a94e8ba9a3ea5f59958a2a2989bd29897589b5a9695a4d596070d1d96000cac950204bb94b26fe3946fb578939f31a192f6f93b92aad6c59266163f9265e87991e0fa7c912e48ee
  | 5, 4 => 0xebfe1321ebfd48e9eb4051fcea728481e794a863e68af2e7e554bf6de55491a7e4d6b997e4792fbbe4315918e25338e7e1c8cb91e1c460b9e1551de6e1321171e04c8ae4dfaa81bcdf49f457df0f9e5cdd5af5fbdcf19c37dc284d38dbea0fd5db14de79d9e912b2d8db5434d87342e6d7f871cdd7c7f1a2d7500a57d701dd80d69393b3d5268ed3d51e6941d4d5ebf4d4bc4204d268a596d191b78ecea1a1cccd3e400cccbb798acbe7f3a3cab78018cab75252ca25ac5aca208ebfc97a2cd7c8c23f23c669603fc5b16d79c4891377c35fbcc1c2319bdbc1201d61c07dcdb0c07d9feabf9bceabbe4274babe2f945fbdd60391bdb18e89bcae1ed6bc307bc6
  | 5, 5 => 0xffebd036ffab8579ffa96efffeb8c25cfeae9312fe3abc86fd01d2a6fca5759dfb9384d3fb6c07dcfad330fbfabbe9eaf92ed7dbf907aabbf8592e28f83d63cbf74e65f5f6ecbcfdf6c58c8df606b646f438789ef3789389f36c41a8f34d497df2fa8db3f2ca36b8f2c8203ef11a90f0f023c849eee2fc73eea117f3edf1e23aec6de877
  | 6, 0 => 0x2afc88a129b9f04f29138e6728259a6b276a510a26f1827326ac8fe5266325bf248ca9c02458f399242f9b3623575b6422c2179b223c5d52217653d920f84e0320baceca2072a99c20325edf2030176e1e7cf8bd1e1b4fc51df41f551c90854f1c684de21c2973571c1a5e391b8dae981a9ad4701a7bdc4519906ce41915bde91780770016ba6f7916760ca315cfaabb1598d09f1485bdc8146e09fa13f31b0e132bdbb112edb3101216ebb110f302a30faf368e0db985af0c6b39a00c0f50900bf94ad10b5febe00b44cdb309129d9006d9148406d84a4c06cd6aa0060c644f05d56a47035615c80340ebfd01f345fa01d59e2801cb0e8d01c1bfe40029eb78
  | 6, 1 => 0x617d1e76604bb0c0602b90395ef5a5c15e9a4dd65c9ec8185c43125c5b75302a5ae25d4a5addf2725a6eaf9f5a5dc6e05a4ba32a593b5e7b590c38a358c4137557c13cbe5774c47e56e5179756ce6296560b2df055c3fb0a5541def154bbf359516eb7b850241478501b6f394f5fb1fe4ed2863b4e93e1694e5faf224e52a5134e1da38f4c94b02e4c2ae9e24baef3844abf96b44aab4947474b411345c3852d454f5f50447543a8433a207841f1377a3f722b523ecda4c33eadd6d23ead9b0c3de3541c3c89a159386e108f375cd0ab33ed21b833bb6aab3300214a3110e9f730abb52e30360ff42eb1750d2e405f152cc63b012c90cefb2c8e1e432b093f46
  | 6, 2 => 0x89fde68b8948fb96880ee33087e5a04a85e6767b849a770b83df2daa837ecf3982fcb320824ca8a2822c2f4980d28a2680b852be8080d9967ffd095d7fb4e42f7f36de597eb20d787dd530c87dbf33507da89e4b7d6d2aa37d2cdfe67c0d79427bed29097bea13b77ba5b9787a4da3f07992e516798b065679554ffb79451cd17914df4078c300b8782777b377910e4177490a17761b645f74fb063573d703fd73a977f8731bba9c725e7c13716ba1eb710f23ce70ed9c156fdf1e466f628fb06eabbc416e5131cb6de96d676d2cff816ca9b7956c5f11156c5d9bf46be1b1f76aafbf80683fab6367ee0b0b66c82937661cad3c6517a4da647209d962cfe459
  | 6, 3 => 0xbdc4379dbd8ed561bd359fe5bd2e9f74bcebe0e4bc309783bc1b3ce2bbe102abbb735f78bb505303b9d9d434b9d9698db90f8d44b81da1ddb764a369b7462431b5be947cb5a43a5fb56fea1db4f65de7b2b62410b1f6e51bb12e945bb0545124b0077cd1af8d7146af0acb58af0a9d92aeffb3eaade3ef75aabcab7fa9608da7a7b3f989a501be0ca3cb84c1a2ac2285a2294ed1a1c43bf0a102a0b49f26db3f9e1c0e8e9d99f2759ceab22f9caec67f9c971bbe9ba441969ad2aac89a99da0a96f44bf79642f8cd95a8df3a94f031f1944d47ee919cdf4690b8a3b49036cc2c8fd401328fcd77be8f92ad208ec2f2d58e6068b38c57a29e8c5522058ab67f89
  | 6, 4 => 0xe9602ea3e94fa30ce8256573e7d1965de794a863e6ca6173e63846dfe5710782e3dcb19ee36e14aee35f0e8ee201588fe1551de6e13682ebdfd4a27dde4b1103de3e76a2dcaf6536da15a5c9d9e575c8d9654279d93f13e0d91e4055d91d761dd7892039d6cdd6d8d64fd102d43871cbd3ef1161d2bae132d142756cd0515e61cfdbf361cf939d3ccea4ca43ce9227dace87aaabcd9dec5dcd345708cd2a43facbe7f3a3caa5865eca5f65ecca2f5f48c9a1dc21c854ae39c7373548c5d99271c5b83240c5978067c445f22ac3fdccfcc362e99cc2faf645c2faa4a0c291c1e2c280a029c25138dec2081c1dc1c37b82c0aa2c49c07b9878bfca6560be872e22
  | 6, 5 => 0xfef7ee00fe7e9d1ffc9f621cfc4cfc09fb9bb7dffa94737cf8c1553af7f8fbd0f7b99392f7915c25f511f739f4e07123f4c70bf2f4b2e51ef4818923f3489cb7f2169f3ff04c9611efa59893eed5b120eeb888c0ee366ca7ee1226d8edb324bbece00041ead844d1ea2f9799
  | 7, 0 => 0xf9ec1bdff9a9ad0af4bf4b31f27c60a2f0629bd0eb2c5fc4ea28b587e646913ae61e59cdd9654279d08e5637c03c9b5fbe68f109bd718b95b88bbd0bb187a248a2d38208a13f2c24a083e2c39c70ed1d9a11dfbc9949a9279581df9b938c2ebc8f8f9e5c8db3d8e78c0744c97f25f6087ae4a04679437d3170aaedde6c622e7067d21a79674ffe605ff904b85a6eaf9f52ff0781496af01a4396e0aa4348f1013eb112203d5f83e33d175eb53c1487fe3b21add63a17464a39952a31307e352228f8d71d227a1f601bb01beb18406cf80f5c8a860d66d9a70ab670ff08ac3ed9
  | 8, 0 => 0xd91296715f37eb8606cd6aa0
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x349f2
  | 3, 0 => 0x1a4f01372c889f6b88cfb1e16771da23
  | 4, 0 => 0xd3710814ece50914ece57914ece56114b9292074ed720274eda6e2e4ed9ae214eda6db14ed8ee284ece54114b9156014b9196014d3718814b8f90814ec8488d4
  | 4, 1 => 0xed7109c4ecf16114ed716174ed7242c4f3db59e4ed71ca64b8e51014ece4f114ed71f284e12960f4ed8d0914eda6da14ed8d6114b8ed0814b9296874b884e814
  | 4, 2 => 0xe1725234ed7141d4ecf90914eda6e284e17a5284f3db02c4ed7188b4e171da14ece59914edc2fac4ed8ee2b4b8e5601472c48814ed92e2c4b8e54014e1a6a9e4
  | 4, 3 => 0xe1296914eda50914b8edca14e1716954ed71da14ed7108b4e1796154c771081472848814e1712154ed156114eda6e2f4eda6e2c4ed196114c7716014eda58914
  | 4, 4 => 0xf76dca14edc2e2d4ece50114edc2e244b8f16014ec84e914
  | 5, 0 => 0xedc35b122b2909a221d7b5c80b012f9ed7202c5e1ad61522a03b5c72a1384a42748af0b9560285e1716182abe76dc80c5786994848af6e17109b5edc2e211cbe7b406245785c950122f0d372aa15
  | 5, 1 => 0xf7c2dc042bc35a12a457b5c7a843af6e1aae215e1710982aa03b3962453b70d7717af0b8b0d015edc35dc58b7253c581d784a58608af0dbaee315ed724b958bc2e414205786fd7710af0b8f50815
  | 5, 2 => 0xe1bee4058bdae4a42757b70424472e5b9290875edc34dc42bc2e2134057b69b9290af0b95e4ac5e12909822b721a12a1d7b5c58683af080a0a915eda6e4042bc252522394076b8e57a00ed71cac4
  | 5, 3 => 0xed72db962bc305c94a17b70d1710a80ed8ee2c4b9256150ebe76dc80857ce3b92962f6b919cac5f3da02122bc376094b1786fb9010af0948488d5edc35ac22b7252c141d654342443af6b884d075
  | 5, 4 => 0x1d9ca1229e71dc9485785c6ab0aaf6e1014115e15602122b2a4ac221d75dc581c2af0dbaee215e17253d50bdb86b42457b7380b08af099018915b929f210eb72521141d7b40624482f6b8e50815
  | 5, 5 => 0xe129ca822bc36c06245785c94f982ebb8843855ed7202120be7b5c6269784a6ab08af0b955ca85e78ee4a58b72546581d7b74b90162dc8084381594c488e0ebc2e40424d4076c7710a70b8e54155
  | 5, 6 => 0xf3dae3942bdae49581d785c95013af0c1716155e1725404cb725211c1d75dc94a03af6e9720215e1a6e4a5cbc2e4958057b7080bc8af6d771cac5edc202c22b720280e157863b92942f0b9320215
  | 5, 7 => 0xe182e212abdb85c6ab17b5cb6e50a80ed71e2c4e17ae4a58baee4a581d786094b08af6e771cac5f1dae3942bdae4072a1785c5068aaeb94c48875eda6e3942bdb5dc7285784a72b08af6b945cac5
  | 5, 8 => 0xd3725210ebc2f5c9485785c5858aaf0c1290915edcee3d58bc31dc58557b6bc77162f9ed7161a5e12941a22bc2e4a86a1784c80848af9ed71ea15edc2e3950bda02122417b5c94e542f6e1716195
  | 5, 9 => 0xe12961622bc1ca12a45784a58688af0db010915edaee310ebdb5e3b885786394b08af9ed7109a50171cb1029db86bb8ad75dc58543af094f50915edc2e3d50bdb85c4265652122383af0d7718815
  | 5, 10 => 0x80848870ab720282a1d786394848af0b8e50935e17254758bdb85c50697b70b8f562ebb884a875e155ca122bc2e5780b17b73b8b0d2eb94b08875edc2e3f42bdb83d62457b70c17162f0c7710955
  | 5, 11 => 0xedc2e2c2cbdb85c58697b63b92962f0d7716015e1b6e3134b2a028221d7b70b9050af6e0c4d115edc2e404cbdb1dc80b175ca42443a80ed71f214edd6e3958bc161a2a45785c80880af6e182e215
  | 5, 12 => 0xe171e2c2abdae5572857b63b8c54af6d7716075ed8ee4042a03b5c8cb13b4072848af6eb71ca15e084d1522bc2e4342557cdc80840af6b9262ac5e17253e50bc2e4a50294076d3718a76e17179a5
  | 5, 13 => 0xedaee210ea02e394205385c80a00af0950d091595016110ebc2e4a585d4076b9156270cf7252c5ed8ee4a42bc35dc42057b7072848af3b9016015ed29ca122bc2e4a90b17b5cace562f9b92a2ac5
  | 5, 14 => 0xedc33dc62bc2e405805786db8b0d2f6e0b0d115edcee3c58bc203122054070b9292270cf725215e196e212abdb83d42457b5cace50af6b9014075b9560210ebe7b5c92b17cf6b7010af094f16115
  | 5, 15 => 0xb8b0d070ab01095221d786db884d2f6e084d115edc2e4758bdae40581d7864b92962dc95090875b929ca80ebc2e2c2a29785cab2562f0cb29091501c2f4a589e7b6280c57b4062443adc94d56075
  | 5, 16 => 0xb884d070abc24ac2a457cf6d7718af0b929a2c5e17253116a03b5c42750070b9296a70b8f90955e17109514a03b69b8853b5c72c48af6e171e2c5e12961114bdae4a78b17b6eb8e50af9ed71f215
  | 5, 17 => 0xe172ac658bc375b80857b5c808402f0b9156155e1a653122bdb867b8b16e4a50683af0b9196155edc32dc42bc2e4a5075785c94dd0af094f90915e12909114bc34dc94a1705c94b03af9e18252c5
  | 5, 18 => 0xe1aee4a48bda021221d7b70cf710af095156115e1710951cb7253d421d653134443af0d5725215e1aee282abc34dc94b1784a8cb08af6e17160a5e129d2122bc202122057b5ca90162e0b9290875
  | 5, 19 => 0x94e50910ebdae3942457b7092b08af0db96e215e129ba122be7b6bb8b17b70b8f90af6e17108a5ed7253e42bdb86ab8c57b5ca9010af0b9294185b9296160eb71ca12a1d6e4a58683aedb9010875
  | 5, 20 => 0xed76e4042bdae31341d785c80844af6e17159a5edc2e4658be7b6bb8857b5c8b0162f6b92a32c5e1aee5558b7161a2a1d785c94845af6e0c488e5e17189a02be7b4070b1785c5874aadc950d4075
  | 5, 21 => 0xe1aee5542b7109a2a1d785c72840af0dfaee2c5b929ca102b2961a221d7df6b8e50af6e7aee2c5e17252d58bc2e213a556e49581c2af6b92a2ac5e084a911cb7203942057869b884aaf9ed720285
  | 5, 22 => 0x76e1aee285
  | 6, 0 => 0xe3c25404245b85ca92a0216e1726ca8085805c950d0875e12a021221dbb70b9010916e1725406c85ae569501607601c25405045785c94c4d116e186e4a80c58070d7290915e1724c05855a54062a48876e1bae4a4269badc95010876
  | 6, 1 => 0xf7db85c8085ae4a80c43866b92a038581dbcf09501c2c601c25405845785c80c54816e12a03154458079ed720215e1725394245ae5695010876e17294a8085bcdcb12a031601db86bb8b17cf0d77252c6b92a0210e11b84a93016116
  | 6, 2 => 0xe1aee4a80a18076e172028501c2e558085405c95256075f3c2e4a80a1b85db92a0216e172531341d8076e1aee215ed72031521db970b901895601db9dc80b1786bb94652c6f3c35dc9485b85c951602c6e1aee5894c5b85c95010816
  | 6, 3 => 0x1c2e4a6ab16e4a80c48876f3c25406245b75c95010876b92a039421db84d95010916edc2e4980b1b97095018916e1725404221b84f95018916e17252c3445ae4a80e10876e7c35dc94b18000ed71ca14edc2e40421dbb5c95010876
  | 6, 4 => 0xe1a6e4a80858070b929cac5b92a02c341d807094e5891501c20212a45786eb92a4ac6e17254972b1b85c9484d11601db85c80bd4076e17202c5e1725405809bcf0b92a02c601c2e4a72a14070db720315edc2e4a92b18076e1018915
  | 6, 5 => 0xb92e540421dbcf0b9010956e1ae5405845b85c9484d076e172540620d8070b92941a5e1aee589485b85cb72a0216b92a021341dae4a8084386601c305c94b1786bb901615601aee4a621d785c94b0d076f372c4a8085b84a808488e6
  | 6, 6 => 0xe1465405845ae4a80848876e17254672b1bcf09501091601c2e4a7a8578589501891601c2531344579f0b9016156efc2e4a80b1b86bb8c5495601c305c94857b70b9010816e1aee404255b85ca72a02c6e12a2404245bb70b96e0316
  | 6, 7 => 0xb92a1b1521d806bb9296075b92a1c0421db9f09501611601db85c7ac57af0b92a0286e12a0312241b85ca72a021601c2e4a58594070b8e5095501c2e4a5869786b94c5491601c36dc80854070c77252c5e1ae54042458076e1010915
  | 6, 8 => 0xe18a5406245b85c95010906f3c2e4a6269806bb9290875edc35dc94b1b85c950188c6f3dae4062a58070b8b0d155e9c2e4a80b1805c80843855e1725312239bb70d77202c601c31dc9485407094e50915e18ae4062558070b955ca15
  | 6, 9 => 0xedcee4a80b18070b884d155f1db85c8085ba70b92a0216b92a4c0581d807094b0d115edc35dc62a5b86ed77252c6edc35dc8085b86bb929cac6edc2e5180b1bcf6e17202160172540501d7cf6b92a021601db85c6269785cad2a0286
  | 6, 10 => 0x1dae4a7285785ca329cac6ebc2e405855bcf0b929ca16e172549581dbb70b92a0286e172aca8085bb70b96e0216e1ba54070b1b86bb929c216012a031221d785cb32a0316edcf85c80b1bb70d772521601dae407285785cb1010956
  | 6, 11 => 0xe12a0212241bb70c5720316ebc254058458070b929e2c5e7c2e4a72b1b86eb92a0286e17254072a1b8589501091601c25213445786bb929891601c2e4a8685405c95016075e1bb5dc9485b869b929ca16e1aee4a72858076e171ca15
  | 6, 12 => 0x1c32dc94854076b9018875e1725212239baf095010916f372540621db95c9501887601db85c58697d70b92a0316e1725406219b86bc77252c6b93e540621dbcf0b92961a601c2e406205784062a4a91601db85c7a857af0b9010956
  | 6, 13 => 0xe15a5404245aedc95010876e7c2e4a5869bb75e17202c601c2e4a5829785c950141a6e1720385855805c8084a875edc2e5880858076e17109a5e1aee4a621db86bc7725216e1728ca5869bcf0b92909a6e15a5405845b85cb12989a6
  | 6, 14 => 0xedc25404245bcf0b929f316edc2e5680b1807095256115e1b6e4062a5b85c80e50956edc20315245b863b92a02c6e1aee4a4245bb75e172021601c2e4a7c854070b92908a5ebc2e4a72b1b85c80e1095601c2e495855404a80848875
  | 6, 15 => 0xe1aee4a581db85c95010866e18ee4a80858070b92a32c5e1ba5404245b84a80e5091601c2e4042057af0b929ca16e172c4a5869b86db962021601c25312239785c95262ac601c34dc94c5784a80e10916d772540581db86db92a0216
  | 6, 16 => 0xe1720210e15b5dc94c54876d772540421d8076b901087501c2e4a8ab16e5195016076e17202c3455b8f0b92a0316e1b2e4a8085bb70b95a0216f372540421db85cad29cac6b9018a90e15805c94c4d075e172aca7285b863b9298a96
  | 6, 17 => 0xe17202134558076e1724ac5e172b4a7285b85c95018806e172540501dbcf0b92a4ac6e12a02c3445b85ca12a02c601c2e4a4239786bb9290876e1725405851b9dc9501607601c35dc94a1785cb12909a6e1725ca8085bb70b901c2c6
  | 6, 18 => 0xe3c25406245bb70b929ca16e12a0213445b15c9501887601c35dc94b17cf0c52a0316e12a031221dbb70b9018916edc375c8085bb70b901ca16ed7254072858070d7298915f3c2e4a80c1bb70b901c216e7c2e4a78b1805c94e50875
  | 6, 19 => 0x1c2e4a42757b70b929ea16e1aee4f94c5bb70b90161a601c252122394070d372521501e7b5c80c5785c94e58916e1bae4a7285bb70b901ea16f3c2e4a7c85b85c8084a916017252c341d7df0b92a0216e1725404249b85c95016076
  | 6, 20 => 0xe1bae4a5869b85cb52a0216edc2e4042698000ed71cb14eb72540581d8070b9296185e3c2e4a8085b85c9d2a031601db86bb8c56e58950108760172521341d7cf0b12a0216edc2e4a5869bcf0d772531601c35dc58557970d7725316
  | 6, 21 => 0x70b9290985e172a4a80b1b85c8084a876e17254042018070b9014155edc2e4a4269b85c95018aa6e196e5894858070d7710955b9018a92a1d8070d7296115
  | 7, 0 => 0x1c35dc94c54b00e1aee4a80858000edc2e4042a0385ca32a02c601e785c95010b00e172c4a80c58000e17253134a0386bb92a02c6e17254062a48b8001c254042454000e17253962a00070b90109550003b70b9018a80f3c2e4a80c58072e17254062c0385c9f2a0316
  | 7, 1 => 0x1c2e4a80e163000172540421d4070b95a54042c0385cad2a02c601c254062a48b00ebc2e4a80858070b9018a92ac03af0b92a02c601c2e5895010b0001c2e4a42694000b92a0310ea00070b92961a501c315c95018b0001c2e4a7285785c95018a90ee039f0b92a02c6
  | 7, 2 => 0x17254062a43b0001c35dc94b14070b92a02122dc2e5895018a9701c2e4a8084d300e172540621d8000e1aee4a62a0385c950161a601c2e4a80c48b00e1bae4a80858070b92a03942c0385c9501c21601db85c95010b0001c2e4a92b14076e17203152de785c95018a97
  | 7, 3 => 0x385c950162f0dd7254062a5c000e12a03122bdb85c95018a9701c2e4a93016300e172540421d8000e17254050a00070d7725215
  | 8, 0 => 0x70b92a0315e17254062a58070b92a0215
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000ff000000cc000000cc000000cc00000000000000770000007700000033000000ff00000033000000330000000f000f000f0000000f0000000f0000000000ff00ff0000000000ff00000000000000f000f00000000000cc00cc000000000077007700000000005500ff00000000000f000f00000000000000ff00
  | 1 => 0x550000005f000f00550000005500000033003300ff00ff0033003300f000f000330033003f003f00330033003300330033003300300030003300330000000000110033005500ff0011003300110033000f000f000f000f0005000f0005000f00030003000f000f000000ff00ff00ff000000ff000000ff000000ff0000000000
  | 2 => 0xaa00aa00a000a000aa008800aa000000aa003300aa003300aa000000aa000000aa000000a00000008800ff008800ff0088008800880088005500ff005500ff005500ff00550000005500ff005000f0005500dd005500dd005500cc005500cc005500cc0055000000550055005f005f0055005500550055005500550050005000
  | 3 => 0xcc00cc00cc00c000cc00cc00cc000000cc00cc00c000c000cc00cc0088000000cc00cc000f000f00cc00cc000000cc00cc00cc0000000000cc000000cc000000c000cc00c000cc00c0000000c0000000bb003300bb003300bb003300aa000000aa00ff00aa00ff00aa00ff00a000f000aa00aa00aa00aa00aa00aa00aa000000
  | 4 => 0xf800f800f800f800f8000000f8000000f000ff00f000ff00f000ff00f000f000f000f000ff00ff00f000f000f000f000ee00cc00ee00cc00ee00cc00ee000000ee00cc00e000c000ee00cc00aa000000ee00cc0000000000cc00ff00cc00ff00cc00cc00ff00ff00cc00cc00ff00cc00cc00cc00cf00cf00cc00cc00cc00cc00
  | 5 => 0xff003300ff003000ff003300ff000000ff000000ff00ff00ff000000ff000000ff000000f0000000ff000000cc000000ff00000088000000ff00000000000000fe00fc00f000f000fc00fc00fc00fc00fc00fc00f000f000fc00fc0000000000fc00f000fc00f000fc000000fc000000fa00f000fa00f000fa00f00000000000
  | 6 => 0xff00fc00f000f000ff00f000ff00f000ff00f000f000f000ff00f00000000000ff00cc00ff00cc00ff00cc00ff00c000ff00cc00ff000000ff00cc00fc00cc00ff00cc00f000c000ff00cc00f0000000ff00cc00cc00cc00ff00cc00aa000000ff00cc0000000000ff008800ff008800ff00880088008800ff003300ff003300
  | 7 => 0xff00ff00ff00f000ff00ff00ff008800ff00ff00ff000000ff00ff00fc00fc00ff00ff00fa00f000ff00ff00f000f000ff00ff00cc00cc00ff00ff00cc000000ff00ff00aa000000ff00ff0088008800ff00ff000000ff00ff00ff0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc094140520901140150085093c04a0080014100500900040050004001400a00800000000000000000000000000000000cc809d01f1a091833383e719ac2c2961cc949d05f1b091c33783e719bc2ca969cc808d00f12091833283e319a82c09612762230a9620ca082a5a6a6481f14ae004000100902080002202620080200860f3f7760f2e945b489d7c8d6d3dd5e29a3363620a0e044a08887c086401d14292d095540528941140952485093c04a01a0234720d0c944248056004441540e098f3e354032a845b00997c8d2d2cd52212f3b554072a94534095748d0d3cc4a01a2362220a06004a080858086401d14280c094140520901140150085093c04a008
  | 1 => 0x336b62fa0e4f6e3cc87c18e643d35696332940f20a4f6634c074188642c21416fff7ff5fffb5fbdbfffffffdbdffeffbdc95dd55f9b5b1d3f7a7f799bc2ead7bffe3af5af721fb9bfadffbfda9ff4fe3fdc38d52f321b993fa9ffbb9a8bf0f63dc818d50f121b193f287f399a82e0d630c008950d121a09362837290802a0d61ffb5dd57fbb5f3d3f7f7ff9dbceead7bfd818d52f321b193f297fb99a8ae0d63276223ca9663ca286a5a7a6683f14ee4272001c29263c22062527a0682e00c642762234a9621ca086a5a7a6481f14ee0fff7ff0fffb4dbcbbfffef7dbdfdebfbcc949d05f1b091c33783e719bc2ca9690c008900d12080832283621080280961
  | 2 => 0x80140d04613080c11603a008980c806900422208040008080808006001114280ccc2af08f520998b3a8be379a93d4be10042220804000808080800600111428000000000000000000000000000000000cc94bf0df5b091cb3783e759bd2ce9e90014220c04100048040000401100c088ffbdddf7fbfff7f7f7f7ff9ffeeebd7f3f29c9f2db6fe6b7e2f77a96c2ea1d77dc9dddf5f9ffb5f7f7a7f79bfe2ebd7f7fbdd0f79adf7776e5f45f9776e2bd1e333d50f70adf6674c5741c8656c2b41e332940f20a4f6634c074188642c214167febf2fb9ecf7f3ee9fc5ff767f37f967fa9d0f39acf7736e1f45f9766e23d165c89d0f198cf3536e1a4579366223d16
  | 3 => 0x23c72ad0cde466c056004465740f09c022862a80c4e462c0060004643405094001c50a508de0464052004025600b01c000822a8044a042c0000004243005084236a22aa064a4e2c0858086643d15284001c10a500da0464050004025600b00c000800a0004a04240000000242001004022862a80c4e462c0060004643405094001c5025089c0444052004005400b01800084020080c04040020000040001010fdc3af5af721b99bfa9ffbf9a9bf4fe30c42ab58d521a89b6a8b72f0813b4fe1ccd6bf0df5b099cb3f8be779bd3debe9cc949d05f1b091c33783e719bc2ca96980562f0c653088c91e0ba068991dc2e900422b08452088890a0b2060811942e1
  | 4 => 0xd89dfe3d6d9c35df95a585d97d0ef19b100962380c0c241c802400c041025092dc9ddd35f9bcb5d7b7a7e799fc2eb97bdc9ddd35f9bcb5d7b7a7e799fc2eb97bfbfffe3f6f9c7fdf9dfd8dfd7ddff39bd89ddc35699c35d795a585997c0eb11b027e72ad0cde4e6c0d6804665751f29c026a62a80c4e4e2c0868006643515294001c50a508de0464052004025600b01c004a22a8044a0c2c0808006243115284000800a0004a04240000000242001004cebcffadfdfed7ef37e3e75fff6cf9fdf3ff76af2ede5f6c9d7c8d6f7fd5f29e337f72af0ede4e6c8d7c0c6657d1f29e237e72af0ede4e6c0d780c6657d1f29c023c72ad0cde466c056004465740f09c
  | 5 => 0xffebeffaff6fffbffafffbffebff5ff73f6bebfadf6feebfeaff7af6c3fb5ff7f3ff76ff2edf7f7cdd7c9def7fd7f69e336b62fa0e4f6e3cc87c18e643d35696100940f0084f2434c024108242021416022862f80c4f663c406010c643425494000822f8044b243c400010c243025484000800f0004b24344000108242021404d89ddcb569de35f795a5859b7e0eb11fdabdfebd6dde77ff95e585df7f4ef19fd89ddcb569de35f795a5859b7e0eb11f080888b0414a24b700810092420a1105dabdfebd6dde77ff95e585df7f4ef19f122962b80c4e663c806400c643425096d8dffe3d6d9c3ddf9dad85f97d1ff39b080888304108249700810090400a1101
  | 6 => 0xd89ddcf569df35f7d5a5959b7e0eb51ffbfffeff6fdf7fffddfd9dff7fdff79fd89ddcf569df35f7d5a5959b7e0eb51f080888f0414b24b740811092420a1505337f72ff0edf6e7ccd7c1ce657d3f69e337f72ff0edf6e7ccd7c1ce657d3f69e336b62fa0e4f6e3cc87c18e643d35696123d72fd0cdf667cc56414c65742f49e101d50f508df2474c52414825602b41e100940f0084f2434c024108242021416023c72fd0cdf667c456014c65742f49c004a22f8044b2c3c480810e243135684000800f0004b24344000108242021404337f62fe0e5f6e7ccc7c18e653d3d69e001c22fc045b247c440010c25302d48cffebeffaff6fffbffafffbffebff5ff7
  | 7 => 0xffffffffffffffffffffffffffffffff3f7febfedf7feeffeeff7af6d3fbdfff3f6bebfadf6feebfeaff7af6c3fb5ff7debdfffdfdfff7fff7e7f7dfff6efdffdcdffffdfdffbdffffaff7fbff3fffffdc9dddf5f9ffb5f7f7a7f79bfe2ebd7f0e3cfbfdddffe6ff67e376d6d76afdfd0e28ebf8dd6fe6bf62e372d6c36a5df50c4aabf8d56bacbf6a8b72f2c33b5fe50c1cabfcd57ba4ff668372d2d32addedcc9c9df5f1fbb5f77783f79bfe2ebd6d0c0889f0d16ba4b762837292c22a1d65
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbfffe7f6a7fbe231020310fff0a941009860a5e6a7ebe2310203105740a94100880025442760e2310203104200a941003fffc7922571a220000100eef029000037ffc2b2809b0000000000bdf0000000279f421000100000000000a8b00000003fffc3f6a3db4200000200bff00840003fffc3f6a3db4200000200bff008404137ffc2ba909f1908548401bdf4421a4100000008100419085484010004421a4100000008100419085484010004421a41106080a2808f0008448400154040180037ffc29a10111900100001acf402020037ffc2b2809b0000000000bdf000000037ffc2b2809b0000000000bdf000000037ffc2b2809b0000000000bdf00000
  | 1 => 0x37ffc2b2809b0000000000bdf00000000000000000000000000000000000006537ffdabbd09f1d88dcfc09bdff463a650000180950041d88dcfc09000f463a2437ffdabbd09b1d80987809bdff062224279f5a1950101d80987809a8bf0622240000180950001d80987809000f0622240000180140000480887808000b04200037ffc2b2809b0000000000bdf0000000279f421000100000000000a8b00000003fffdbf7ebdb4242004a24bff10ce4003fffc3f6a3db4200000200bff008400037ffdab3c09b0000004800bdf1042041bfffe7feb7fffb39568711fff4eb5b00bfffe7f6a7fbe231020310fff0a94100880025442760e2310203104200a941
  | 2 => 0xffc000384d5a045ddffffeff000fd6ffffc000384d5a045ddffffeff000fd6ffff679f5a1958141dcefdfcefa8bf56beff4000180958041dcefdfcef000f56beff4000180958041dcefdfcef000f56bedbffffe7f6afffe27f6787f6fff0f9dddbc00020648a8e405f6786f61100d0dd00bfffe7f6a7fbe231020310fff0a94100880025442760e2310203104200a94100880025442760e2310203104200a94100bbf5e5e6a7ebe23102031077e0a941009860a5e6a7ebe2310203105740a94100880025442760e2310203104200a941003fffc7b2a5fba220000100fff02900003bf5c5822561a22000010066e0290000080005002560a22000010042002900
  | 3 => 0xdbc80025442f64e27f6787f64200f9dddbc80025442f64e27f6787f64200f9dddbc80025442f64e27f6787f64200f9dddbc80025442f64e27f6787f64200f9dd9affffe7f6affbe2772303f6fff0b9c59ad860a5e6afebe2772303f65740b9c59ac80025442f60e2772303f64200b9c5db400000000804004e6584e60000509cdbd860a5e6a7efe23d6787d25740f959db400000000004000c6584c200005018ff679f5a1958141dcefdfcefa8bf56beff4000180958041dcefdfcef000f56beffffffffffffffffffffffffffffffffffc8003d4d7f64ffffffffff420fffffffc40a3a7dda9e5ddffffeff991fd6ffffc000384d5a045ddffffeff000fd6ff
  | 4 => 0xffc000246c9eaefdffffb7ff510ef3dfff4000000818041dcefdb4ef000e529effffffe7feb7ffffbdffb7dbfffefb5bffc800254c3764ffbdffb7db420efb5bfff7ffe6ba94bfbdbdffb5dbfdfef31bffc00024081424bdbdffb5db400ef31bffd860bdefffefffffffffff574fffffffc8003d4d7f64ffffffffff420fffffffc8003d4d7f64ffffffffff420fffffffc8003d4d7f64ffffffffff420fffffbec8003d456f60e6f7ab7bfe420bbde5dbffffe7f6afffe27f6787f6fff0f9dddbffffe7febffffb7f7787f7fff4fbdfdbd860a5eebfeffb7f7787f75744fbdfdbffffe7f6afffe27f6787f6fff0f9dddbd860a5e6afefe27f6787f65740f9dd
  | 5 => 0xff4000180958041dcefdfcef000f56beff4000180958041dcefdfcef000f56beff77ffdabbd89f1dcefdfcefbdff56beff4000180958041dcefdfcef000f56beff4000180958041dcefdfcef000f56beff40001801480404ceedfcee000b54bcff40001801480404ceedfcee000b54bcbe40001801480004c6a978ee000b14a4ffc8003d4d7f64ffffffffff420fffffffd860a5eebfefffffffb7ff574efbdfffc800254c3f64ffffffb7ff420efbdfbec80025442f60e6f7ab33fe420ab9c5ffc00024081c24bdffffb5ff400ef39fff4000000818041dcefdb4ef000e529effc0003c095c24bdfffffdff400ff7bfbec0003c014c20a4f7ab79fe400bb5a5
  | 6 => 0xffc8003d4d7f64ffffffffff420fffffffc0003c095c24bdfffffdff400ff7bfffc0003c095c24bdfffffdff400ff7bfbec0003c014c20a4f7ab79fe400bb5a5ffd860bdefffefffffffffff574fffffffc8003d4d7f64ffffffffff420fffffffc8003d4d7f64ffffffffff420fffffffd860bdefffefffffffffff574fffffffc8003d4d7f64ffffffffff420fffffffc8003d4d7f64ffffffffff420fffffffd860bde7efefe6ffeffffe574bfdfdffc8003d4d7f64ffffffffff420fffffbec8003d456f60e6f7ab7bfe420bbde5ffc000386dda8e5ddffffeff110fd6ffffc0003865ca8e44dfeffefe110bd4fdff679f5a1958141dcefdfcefa8bf56be
  | 7 => 0xffc8003d4d7f64ffffffffff420fffffffc8003d6dffeeffffffffff530fffffffc8003d4d7f64ffffffffff420fffffffd860bdefffefffffffffff574fffffffc8003d4d7f64ffffffffff420fffffffc8003d4d7f64ffffffffff420fffffffd860bde7efefe6ffeffffe574bfdfdffc8003d456f64e6ffeffffe420bfdfdffc8003d4d7f64ffffffffff420fffffffc8003d65efeee6ffeffffe530bfdfdbefffffff7effbe6f7ab7bfefffbbde5bec8003d456f60e6f7ab7bfe420bbde5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1083000000084100000004206000000210200000010808000000840000000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x4880800000244000000010210000000810400000040818000002040800000102020000006106000000308200000018408000000c202000000610000000028808000001041800000082080000002108
  | 2 => 0x708080000038400000001a20c000000d1010000006084000000304180000018202000000c1000000005084000000284180000014208000000a10300000050810000002840400000142000000009106
  | 3 => 0x2688100000134404000009a200000004c106000002608280000130410000009220c0000049104000002488080000048418000002220c000000e108000000708300000038410000001c206000000e102
  | 4 => 0x10031020000600881800030044080001802201000006888300000340418000012220c000008d1060000046882000002344040000118208000008c101000002888300000140418000009a20c000004d103
  | 5 => 0x1c011008000c038818000601c402000300a20600018051008000c018818000600c402000280620600014031020000a018804000500440c0002802204000140110080009028804000480c402000200a204
  | 6 => 0x204690080010134808000809a402000404920400020051008000e124810000701440c000380a2040001c051008000e024804000701040800038062060001c031020000e018804000700440c0003802204
  | 7 => 0x2a0710300012134818000909a404000484d2010002407103000120308180009018408000480c201000240510300012024804000901040800048062060002401103000112308040008890402000440e201
  | 8 => 0x9a051008004d024804002681040400134022060009a011010004d00880400260144080013008204000980110200049028810002481040800124022040002c4890300016140818000b09a40c000580c206
  | 9 => 0xa20610080051020810002802440c001400e206000a00710080050030818002801440c001400a204000a0011030004d038818002681c402001340c2060009a061008004d030800002681440c001340a202
  | 10 => 0x1220610080091018818004880440c002440220100120011020008d134804004681240200154d0206000aa4610300055048818002a81840c00150d1206000a848903000540388180028918402001440e204
  | 11 => 0x1aa03103000d124481800688904020034406201001a024902000d0024804006800440200254d02060012a281030009404881800488a040c002444d206001222610200091048818004881c40c002440c206
  | 12 => 0x6c8a04898335009134c052a0609a602950300e3014a81803180960d1244c1834488a060c1a140913060b122061808584d030c042c0609a602142344d3010022a0510300114134818008a00c40c0035450206
  | 13 => 0x11813491306
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 124 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 28 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 124 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 124 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 124 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 124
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
  | 3 => 4
  | 4 => 102
  | 5 => 610
  | 6 => 734
  | 7 => 77
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x980888986ad937774e1ec4393f1afcb7
  | 4, 0 => 0x9af2c44a9633ef6096000cac94d491f894cc13b69476c7ac93ee36989207ca3f91e0fa7c9103272e903724728e1175898c70f07c87dc3890864835f3863ca6547d01f0b47b8dfcf57afae9cf7923a66178dae37b78cff22a77bc91d775ce1921754d570173bd2fb4738567507099befc6c817f576a7919ea67e34cba66498f7f63d19074610b5e7260013e755cf556fa5a216461581abb3d570b729250f3a72a4fcfc2354ad56c624987b98e3f9fc9873f1afcb73eee1a743965044c328270ed320ccbb33023b69f2cdffb052bb4b94122e34b61223c5d5220a99c1b1ef32136155b0e91137aa5d912e606a111334645102e3de3086cc0790604b7e00597a839
  | 4, 1 => 0xffb42bbefb593ca6f9c8afaff97fe196f6a3026cf4818923efc500beed9d83afed2ffdc6ed2f338ee8f45bbbe8c88a1ae7359883d8d174dad6e63c4cced3a062cc881008cc440f81c5672661c436e26cc2319bdbc1201d61bf9bceabbb39878cb5c5f254b56f9d73b5504d1ab27e9605b0237c6cafe7ebd9a9ba71a1a8bd4e16a6614610a5cc31d2a1403b7f9c9383949c3456d49c157dbe
  | 5, 0 => 0x1b3922491b294c4b1a1280e019fdfdce1967cad4194a8e841949d7ad18a435c718406cf817983bad17252b5b16f393861598d09f1546d6fa15280d46145dc6561420fcad141cc71d13f31b0e13d9f61d1351101e11b1149d11a1bd761157b08f11334645106cb1161022ee830f977c6f0f843ef20f5c8a860f3d95660cbb44a20c6888ec0c56f7e10bb681920b5f1e3709dbf71609129d9008c66cac0878851208366570083637aa07a4034a0787718707870de606c9dc6c06ada68f069b527606324d8905d56a470533409a049eb64804295acb03db206102dcd29b02c522e202b22d4a0269986101f345fa01c20c0e010b9184001d61eb000fb918000007a2
  | 5, 1 => 0x35fb56f635760a2f3541e2153515102a34fa821b349ca014334da91f331f1f2933137226309b6462304b2ce930360ff42f9b53412f86aadd2f4318d82ecd739e2ec3b9872e2d3fcf2dca8d472d334aa82d231e432ce7f5f92cc63b012cb8de032c90cefb2c8b52e32c88a8d22bb8055b2b9af7782b97729f2b093f462afc88a128afc68d28609354285068cd285059c127fc623e277e5c68270bd2f726ab01e026813c7225858488254cf8752539934625138dbb23f1ebd52363ac012287cf6e227a1f6022609b0a223c5d52219cce0a2072a99c20325edf2030176e1fc269a51faa22b81dd195341c90854f1c6d98121c1a5e391bc9d18a1bb01beb1b5f676e
  | 5, 2 => 0x501b6f394fcfc2354ec59adb4dfca3b14dc5c3c24d6a54694d0f82384cd951a74b9a7bcc4b1ef6f24b082c894aab49474a4957e34a23ea3249894bfb496d44a1496af01a49503f0e48cfd303483ac74447c55f884784874e468fbaa44666d15b45e1708445d3d1db4507f82045071ddb43d977f0433a20784299dbe1428bc8bb4243d3a141dbd0dc41d79b4c41867ff14128740240e648063ff5fb8b3f9830dd3f90ed043f722b523f5c91a53eb4ef693e0d4fca3d175eb53ce517633c89a1593baec25f3b5978833a84d7343a4fc3433a14996939952a3139780c243899541c3861d90d381849fc37bb8b16375cd0ab36c25b3a36ad843a36a60273365b4b83
  | 5, 3 => 0x6d28beea6ce9a6746c74013a6c454b0b6c0006466be1b1f76b86a3d16aaac3986a0559ad6997af73693977c8683fab63677e3048674ffe606747308c66b4e14966498f7f661cad3c658ec799653c250c6517a4da6462baf163654e2962cfe4596180869b61087d4e60832794601f0a435ff904b85e9a4dd65e58dc945e5638915cb801c55be813fe5b5e5ca25b44e59d5b15e7235a6eaf9f5a4ba32a5a216461593b5e7b58c4137558aa8f1f58238818574934a0566a9abc56539d12564e936256318bf4560b2df055ee95985541def1550d5b1654715b1a5465d60f540e8dcd53794ccd531b407651fa1000517c0a2a517b8e46515f9a8f50e52daa50c1c4ea
  | 5, 4 => 0x87df080d87ad3d70870736d486f6275f86684d078657785885de5c4784e62c88839e92d383410d2b82fcb32082b9e4ea822c2f49821699a2814ff729814fc96380d28a2680b4f29f7fe9787e7fb4e42f7f9a33237f36de597f13f4c57ed088bb7e84af147e7ddcb37e4cd2537e3a055a7daed41c7d1c30a27bcbbf037ba5b9787adc3fd8798779bc795d210479554ffb78fd0d86782239f277d0585d771a2a9576fe54fd754ae0887400263373f21fc173d57ba373493aa872d3956e72558f987203ff2a71e673f5716c07107158bf8771262227710f23ce70469cea701e0fda6fea171e6fdf1e466f70222f6f2e54756eabcd226e6dfa336da6c4c06d2cff81
  | 5, 5 => 0xa15d5dfda05239299ffe84f29ee0f6569e2d1f749d99f2759cfcabe99cfc7e239ce928a49c66a1519b076af49af945279aebc27c9ad83f1c9ac064649a1a027c99bada759949a92797285ebe96fcfb7196f44bf79668fe58965392f89642f8cd95d31046958729cb950729b194e36343947c0f3c9476c7ac93b5e4de93b0121f93499bc893178f8792ab09bd92458c7e9140e93c91162dc190a9e0b19063493c904e43698f93fbc98f8552908e90e8de8e8e0f498e75a7978e6068b38db3d8e78d4e5b648d18bbd08c5e12e68c5522058bb44b2f8bb1d77c8b993cf78b96cbde8b65fdd58b00233c8a12fd3689fd7f6389d86bdf89d47bf18965348b88715755
  | 5, 6 => 0xbb77eb81bb4782ebbb473dcabb1cc960b9e886e8b9d9d434b9541126b90f8d44b88bbd0bb876235eb831b9f6b7dfdfcfb7d0002bb799bd78b7922375b7319b30b5400851b4f65de7b3f114f5b39f8344b3773d42b271a0b4b220534fb215b318b13a570ab0901803b025ade7afd16dd1afbf942cafaf935bafa71519af4737e1af433e8aaf0acb58af0a9d92ad76c8bbad6b391cad484912acca433cacc07e99ac72c265ac5c33e5ac38b0e2abde2891aafe910eaadd30ddaa539bb5aa3d9d9ea9608da7a9470951a8bfd23aa7639512a6e8b4dea656659ba5d26fbca532f78fa359f230a2bc8fbda2968a32a2297c97a2294ed1a1fc14c1a1e71b72a1c95846
  | 5, 7 => 0xd13d19d1d0fdee2dcf939d3ccf842c75cf4b1dadceeaa16ece49cf0ece3e529dccfac49accf694faccd067b2ccba4022cbf660d1cbe7f3a3cbcfe481cb4cd68ccb2d5758caeff34acac2ed3ccac19d6fca9e59f9ca83db61ca828f9cc9febf63c9a1dc21c931e8cec893134bc84be217c7e565a2c61e9ba1c5f78d8cc4d8035ec4b48803c487b0dac404a035c3fdccfcc3984f79c3700fa0c362e99cc326f697c2a2ddb4c282ee27c2550435c2481f27c2215712c0d263b6c0a19e03c07b9878c07642fcbfd036e4bf484754bf06a4e2bedc10a6be6a208fbe69447dbe433ef2bdee8489bd628228bd2e9f74bcc53ef4bc4bbd0dbc3a991dbc1b3ce2bba55a74
  | 5, 8 => 0xeed5b120ee366ca7ed031b83ecfdcdc7ece9ce91ec73b84aec56bde7ead844d1ea801323ea28b587e9b652a0e9aea1c5e96a572ce9602ea3e9506a2be8db91f2e83f9346e794a863e763116be71f10e4e705788ae6ca6173e646913ae63846dfe5ab7423e580bc1de54e90e1e39e700ce352694be32f4bb0e2681a54e2049f21e1593d1ce046b976e021ccc2df4afffcdef52b39dde69b25dd9ec462dd9e2c03dc9e303bdc9e0275dc7edfe2dc4e52c3db57c961db2b1dcfdab359a2d9d7e3bbd9654279d9480643d9129671d7520f34d7167ea1d70a1a1ad6f3f28ad67240b3d616c83cd48580b7d477ee5bd4771389d442f5c4d43871cbd22e90fdd1ee9ad0
  | 5, 9 => 0xffd9f5e1ff2d21cafef7ee00fe8cba44fe52abfffe14cf14fde4c344fd05f1dcfcc97e11fc7aa2c3fc314ecffc0f9662fb9bb7dffae96289f9ec1bdff9acddb1f9aabc65f97b5886f8222969f7047e21f6aa03d2f511f739f4fb8ce7f4bf4b31f4818923f372a249f297eb28f2778ab0f2169f3ff1b26e29f19131dfef598159eedb7b83eed6365c
  | 6, 0 => 0x18bfc4a718b37417180d80c817d5fdbb17948b211610c93014b139aa13d9f61d13d92dfc135e80ec12cfcec31276580311aea5eb110bfa4610f2c6dd1098e9f4107efcf30fa4afb40f5c8a860e35aa930dbae78f0d8a2c670d66d9a70d5e97070d0e36470c1475860bbfbbb80b5f1e370aaca8c70a19b92409aa90860882f9230825f9b207e3abd807b72c8607b6f5a207754c3e07751e7806f7df3b06cd6aa0068c1cf906324d890623be010623903b053c869e05359cf004f8263304cd572a04a331c804a1129103efb1b403edc69c029fda530274770601f1141801c89d83014df11d014127fa0106768300f1796000d998ce0084fe18007ea546000f110f
  | 6, 1 => 0x32733d103270bc0a31f5373a31bd7df031b2d2053155eec3310a89de307e35222f8d86322f0b35ac2ef1088c2eed2ba42eeabaab2e96a1d22dc9e53e2d77be772d231e432c8c16002c5f5b292c5121a62b8ff66d2b5164742a538c3b29dff5da2985c44728bbdf47288e2adb285fa2462812541127b321d727b2511026f9406a2614abc225c0234024eecf8924b6f8792474a00224527489230596162300e64c227a1f6022609b0a21b5531121a4ddcf215b4f9020a4daf32062cf601f74e9d01ed9dbff1e8c6bf61e8383501e7c8a311de91c491dd8969a1d65aa6e1cc481281bb01beb1b7e53851b15a67a1acba9dd1aa634411a1f413119a984171956d80f
  | 6, 2 => 0x46a0ed8d4624127145eea3c945d3d1db44c9aa8144a4a5bd441739fe43dff78a43df1b8443b0cdbc437fb9644348f1014332c7e6432b6a3042db8bfa42595dcb41dd839e4119551b4100651440965d9c4079214c3fff29493f3d90d63ef632ee3ec6ce753e9806fc3e53be233d175eb53d122bef3c89a1593c1487fe3bec846d3b9c7fe03b21add63afd2f2d3aedb9433a8e53273a84d7343a69f2523a3920b63a305d7d3a17464a3a0dbdc139dd879639c3be0239952a3138d0503e38a38d713871452e3861d90d3798b20b376dc2b836e47fda36990d913667130835a2162b3515102a34fc34dd34b0675b3460cf8333858aa932e5145a32b2fa6232782e1b
  | 6, 3 => 0x5ae9b5785ae7432f5a6eaf9f59115d9958bca3cb589638e658814fb257c9f72a5689c3c25677ac6f5610e0a955fc066655b72f75555bd2975554e31354b4149954715b1a5406086352fd7e8f52c6056752b8339b51fa1000517c0a2a5158dd3b51364ce650e52f9050c1464b50c06a45500d844350045f214fda09e84fca8dfa4f8e58654f7efb954f035ce94eef98244e5143e54de29fc74d878a564d53f6794d02a3834cc264db4c300ed84bdb550a4bd032274b9a7bcc4b8a48a24b88a9024b49c4534b2d65604b207e9d4b082c894a6ca3844a1e1a3b49a87501496af01a49414824492f91e847e44c2f47d2c5d84723368e46f4624546d519fd46c2cb81
  | 6, 4 => 0x6ef3f2506ed81d4b6eb618ee6e69792d6dd227146d6409db6d0236386cb6e83e6c6be64f6c622e706c570b8d6c07997f6b806b636b3904bf6b080ab86af2e8c66aaac39869ab4c9d69a09c3e693977c8692ed29968b512b968a88d7268599f3e6816f6b967d21a79678a1790674ffe6067355dc26712257c670628fc66ab5d6d668b246d65f14f5a65629e73654385496465f4ea6445e237632cce90630a94be62dd552762b4a1266242dfb661aa1930615e61636129f170601f0a435ff904b85f8a978e5f37eb865f14b6f35ee953a65eb479535e9f1ca25e4c709a5d89de4b5cf381e65cabdcbb5c92e6e55bc73eb15b8408935b3292a65b072f595af0cbb8
  | 6, 5 => 0x837203a483611be2834465278316a6c6830fb74282e6448e82c9b91c823868c98237e6d182157b4a8205c22c81d29d17814ff729814fc96381489cc280c2636d80b9dbb080a1714e8087162e805112637ff073097fcc38047f2c91117f25f6087f0effb67ee3218c7e5618577ccde2f77cb4cbc47bcbbf037b77948c7b6eec917b6e1c957ae4a0467aa6de387a77f52b7a2f57c179f9255a79916f5078de29237746e9dd77465da97730bd5376fe54fd7690b4e3767bd49c7663166676414be775f42da375f0e8867594347c7593983a7578ef50755372ab753aedff73e114ac73d88cef738457f572c90e94722e9923716c0710714743ab70613a5f6f08c4f6
  | 6, 6 => 0x9ab2f13d9a5313219a44ef33997c61199949a92798ddb0a39854b4ef97fd5e1197eb2b18977f583b976620cc973abd7f968b1dfb95b7bfd9959c8cfb9581df9b95657f5c9544ebbf953e241094f6416094e363439478f927945ddd6393c7e46293a294029254febc920f913191cdfca89193170e9184734c9100c8e290e7a2bf90de8b3c90ae1cda909c1d579098f8608feece3c8f8f9e5c8f310cb58f1935928ea587828e75c3548db3d8e78d957ed48d3090fb8d010b178b7e0d718b36b2f18ab356338a62cdae8a1d9f4a8a162ded898b5002898642cf88ed18fe88d8a03a88203e858803c04d876b6c5f8584cb598573affb84f733c284603b4a8417da55
  | 6, 7 => 0xb21b0f79b219ce4eb2036021b1fb4ff3b1d7fcd4b187a248b12c122bb106fea7b0d51ccfb054ff2eafe22b14af50f385af14e8afaef49107ae812b9dae75aed6ade79b66ad242099ac5ad19aac38b0e2ab8a4dc3ab84e214ab3c531caa6f9ff3aa39d669aa2032e9a9e877b2a9d04470a9b225a8a92c317aa91bc137a91302a9a8a01fb6a89f7475a810d4afa802ad90a7b91e7fa73461e2a7263df4a6d6e214a572da3da539c0b8a5000d03a4e714b0a4b36d42a44ac36aa3436fc4a3262e10a2d38208a2968a32a224dd80a1d79021a1d2c718a0dbcfb29f9ace2b9eb519aa9e65c20d9e2d1f749e218e0d9de217a39d7a47219bbe25b49b9d27c99ad7cfbe
  | 6, 8 => 0xc915ae3ac8dc32fec7dd0e86c7a5449fc6f810efc6344552c60f891ec5c09a1ec57cf930c53a2c6ac4657098c453ccabc3dc0d4ac3d22d4ac3ad0776c33cb3cac0fdb491c05752a9c0526a71bf8fc1d9bf7939fabf19d2b4bef02484be68f109be56f186be2b8e39bd8225c0bd718b95bcc21cd5bcc16db8bc35bc79bc069c53bbfb5743bba55a74bb5d655abb473dcabafbbfc5ba3d1670ba1a1a43b9e8d702b99aa9acb930ac89b90d3338b88bbd0bb844c089b7e1e2a6b7d87379b6d10a43b6937469b65b6509b621dd6fb5b3407fb5816e77b4e0204cb4468460b3e9a11eb39e68edb3819b41b37baebcb3487358b2f68aa7b2b22e7cb2af62c2b2919ddd
  | 6, 9 => 0xdc109c7fdbf0b055dba63263dba26f95db721546db673406db57c961db3b1120da96b02fda1acabfd9fc2173d9c610f1d9b71209d9a0337cd98deac5d9654279d94521f2d9129671d8bb6814d868e9d2d81f6515d8011ab9d7a15f3fd661ec1ad5bd81bfd4e50624d4898fa0d479ee7fd406ebb5d35e4d75d2c3d117d2a1e8dfd26f1749d22d23d6d1e516f4d1bfd0e1d13d19d1d12d819ed0fe43f3d08e5637cfdbc26acf7f9bbecf5ab10bcf27a4b8ceec0cedcee48dedced29107cec120d4ce668817ce1747a6cde62afecde17779cd4ca217cd397bfecce4c230ccd99f4dcc92de86cc35490ccb03fd08ca5785c3ca3e27a1ca045200c9febf63c9249b0d
  | 6, 10 => 0xf3bb7faaf3a07b61f33d79d4f2d7a786f116c90bf0629bd0f0607b96f012321cef5eccddef5193dcef47fa3aef0bc4a5eead29f3ee928109ee0d3ea0edfb8ccaed340e29ed19b7eced013fe8ecaaf8b3ec9488ccec89d889ec5a9cb5ebfc55eceb2c5fc4ea8598c9ea28b587ea1b298ce9c5a2d1e7e5bd31e6fabc80e646913ae6445f58e61e59cde60aa36ee6054393e5b14af8e59cb6d5e55edcc4e532dee1e4bfa2ebe3f3d1bce2fd25a4e2a834e4e2a67e49e2980f0ae26a76dae17b056ee1593d1ce0f563e7e09f3578e052bf68dfa889c8df8493e2df36bb25df1a06f7df0e7297defe92f3def10c00deb06571dd89f984dd5e1ab6dc8230a9dc3bffcc
  | 6, 11 => 0xffe006bcffb8f647ff464197fe2d6aaefe21bb1afe059290fcf380ddfc215c46fb44aaf1fad5a6e1faa4ce17fa778d00fa6ac63cfa657f6bfa4e5900fa26015ff9ec1bdff9af7cdbf96e8805f942417af936ae44f8f344eef78541c2f64221ebf604735bf59c8735f54fe774f546121df4bf4b31f42527c2
  | 7, 0 => 0xd423ecf2d202b7e5d1adfe17d123fdc2cebe828cce6e74cccda56ee5bfba7f46b97bfd3eb7b198b5a8a717eba66524c2a4b1c10ba36d1df4a1d57100a01ab6809983d6019702ae0295ca04c990dbc61490ae1cda8ed193ee8cf2bfb5867828c0801170f47bb96c0c7b8e08bf7b6e1c957a0b0b19799836ff753aedff738457f572c90e946eb618ee6e69792d6cb6e83e6c570b8d686b25955f37eb865e4c709a5b8408935a9497275493c9e14dfe97dd4bdd62d04b88a9024afea8ad48992d77478019d03a305d7d3460cf833356a8292ecc6d00286a853e2474a002203fcfad1e8c6bf61aec58d119f5616b16d371ef135e80ec0fa4afb40ce1761b06cd6aa0
  | 7, 1 => 0xfc2948fbf9ec1bdff8ee63a9f4db6e03f48ece42ee907aaaee6d0464ea8598c9e471c5afe1a95da8e0b9ec3cd9245c96d9129671
  | 8, 0 => 0x6e69792d4afea8ad203fcfad1e8c6bf619f5616b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xcdcdcdcd
  | 4, 0 => 0x10cd923b93c88dafcf93272b92c4cd9287938dcd928dcb90afcec9c7cec5cdaf9276933bca889392932bc692cdce2b1d2bc434c68b9309a0937d8bd089938d92
  | 4, 1 => 0x928bbb92c4b5c592cccd8b2bcecd90c63b926b92c5accd3f6ec48d1b90936b937dcdc6cd92cd
  | 5, 0 => 0xa520c6a088b0d2b55870e785e326baf17a7aa1f1a930853082e0c0b0d49084d1b3d935c9370213d30310009403b011069221040ac0e400c670e521b8f0a03af
  | 5, 1 => 0x2f0910b74f6d32603d3f1bb029529393003f0d1a990d2860b8b9511b723fb10a312b93a3939350022e10516b30873d0c61bf93933d9f2e60106f8e2f3d5f422f
  | 5, 2 => 0xac9393889f07150bb50a580a2b8e2b1b9700890c401a7c2b8a150c87931a00302f4d71aa406b081f757e109e23ad1e9a931ab6050c182e0dc21b679c52a17093
  | 5, 3 => 0x896e8d95084f213e02aba89b874e9057afba03095b7c2b9f56600d7f36a31b8b108b6552875aa13f2b8f3f3122100d0d686d1a641fa60c34311cb5b5218e6a23
  | 5, 4 => 0xa10015311b8f10246d1053aa7004a4817a0c05933d931e852bc30d29ac8d7f7b3ebd01932b280509291b2e1f9e1d2b882b3e77013f2e102401ae0c08083f3466
  | 5, 5 => 0xdaf1a8ba28a232410106314ba3a66a910a58793723e90b29b01870b1b3f3dba0d385b65223d879f52752b021f0983730168006d1f84022210281b8b93601c59
  | 5, 6 => 0x3d212f1a6da20cc04110298b8d40092b2b21852808932b8f3f53220e70053e28076f76af289393091a10bc3e8d101b2367301b09934c0e2121299d1a1b669303
  | 5, 7 => 0xc1273d0d253b1a21af8d15620c6b1f988a073e227d93b3911e088b0554af6b8e757214953e2b28281b2f005610840b741b3d081a930d5b340aaf283f0caa7c82
  | 5, 8 => 0xb45f1001240e01858b80107c0478933d246b058f2faf8cbe860907109301020e9b3f2b938b058d056f761a53a60c078b940e0623292267000b3f1c3f1e967963
  | 5, 9 => 0x4f03b96c6d235d54002f2b0d750c2a2b7d6b1a3493070b33b55b22b71b299508b387
  | 6, 0 => 0x2f1c1a543000001f2f041e010c3a23042941499e0d014b2f159e1b1c0122000e0c1f9e0c02032e0f1f250c0d2e07031a11070b1e602f221c05050c2f1b086008
  | 6, 1 => 0xe310e211522291b2e221707370d10383a3e150000242f220030224d1f1f0c3800000c3e0002380c22021b050e24324647201b112f293a2c424f1f000e111e44
  | 6, 2 => 0x301540151401221b85090a00473e083e0d0e09080c230105872f0e3e0b881c2201461f1702320722004a1e151118081b2c0800010b221322021b010100290d1f
  | 6, 3 => 0x2c1e4f840d751c023e010d2902023284031c38021e083a1b3e1b0d842208054f0b29210b851f1c022201851b383f454302078717403e3e29001b388575020700
  | 6, 4 => 0x31c3c2d1f0b001c1f1b49140d02291f3e253d0302460c1c0e44250b24280022101f0e011c22250729001f0e022901361e1275223e1b3929754d291a35841f07
  | 6, 5 => 0xc0e0c0c601f01011b1a1b4002033e0b1f44000e2207041c0b3e00280822460b00223f0b04250100080122291a1f1a21290e012f2f2f150b0048421f320e0807
  | 6, 6 => 0xa1a2f3200000232153254223122023e4454221c0b011c2f1a0d3a3e2f141b543d183a1c2c1a250d9e232f081c15152900233a2245000b021e25080c1b0a0325
  | 6, 7 => 0xd080e1b3e1a0c29223e0e2f013a1702380c230e030e0710280146011b370b3f1a220b170e0c2f2c2f1b3f033e1a04073308220e2f2f00041502290d0e21221c
  | 6, 8 => 0x294f0e3e3f190c1b226008213e00073e080803133822250b872923363e01870b1f02012f1c2e140c130e46410003873d0d3d3a3f0c15250704024716110e2200
  | 6, 9 => 0xb0a018400230801034d020d3e2900850d061b023f1b3f0b4d321a371722320d311a2f3f03160e221b2f4f3d0b32378532291f293e4f1b170300050e08193815
  | 6, 10 => 0x804321f0000081a03321c012f2f0d3e0d002c54130d1f0b2f26002505070b1f012f291f130d3e323f02001b001a2f2e0e04001b1b751f1c0c1a3d30252f1f4d
  | 6, 11 => 0x151f463e221f0c601a1a1701321f073e1c301f1b25010b013f302f02331a
  | 7, 0 => 0x111102010104110200010001010102010101020002000101000e0100010e0e040202011c04040104010011040403010104000100000100010101010201030101
  | 7, 1 => 0xe1c0202011101040201000006
  | 8, 0 => 0x101010104
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_175 roots_175 6 s ws hint
  | 1 => checkCutEntry dom_363 roots_363 7 s ws hint
  | 2 => checkCutEntry dom_431 roots_431 6 s ws hint
  | 3 => checkCutEntry dom_510 roots_510 6 s ws hint
  | 4 => checkCutEntry dom_557 roots_557 7 s ws hint
  | 5 => checkCutEntry dom_582 roots_582 5 s ws hint
  | 6 => checkCutEntry dom_615 roots_615 8 s ws hint
  | 7 => checkCutEntry dom_619 roots_619 4 s ws hint
  | 8 => checkCutEntry dom_625 roots_625 5 s ws hint
  | 9 => checkCutEntry dom_628 roots_628 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_629 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_175 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_363 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_431 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_510 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_557 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_582 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_615 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_619 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_625 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_628 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_629 goalM u ys) : RunD dom_629 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_629 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4_48 : ∀ i, 48 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 22 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
private theorem z5_96 : ∀ i, 96 ≤ i → i < 120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 96 = true)
private theorem z5_120 : ∀ i, 120 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 120 = true)
private theorem z5_144 : ∀ i, 144 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 144 = true)
private theorem z5_168 : ∀ i, 168 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 168 = true)
private theorem z5_192 : ∀ i, 192 ≤ i → i < 216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 192 = true)
private theorem z5_216 : ∀ i, 216 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 216 = true)
private theorem z5_240 : ∀ i, 240 ≤ i → i < 264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 240 = true)
private theorem z5_264 : ∀ i, 264 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 264 = true)
private theorem z5_288 : ∀ i, 288 ≤ i → i < 312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 288 = true)
private theorem z5_312 : ∀ i, 312 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 312 = true)
private theorem z5_336 : ∀ i, 336 ≤ i → i < 353 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 336 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 353 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144))) (range_split (range_split (range_split z5_168 z5_192) (range_split z5_216 z5_240)) (range_split (range_split z5_264 z5_288) (range_split z5_312 z5_336))))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
private theorem z6_72 : ∀ i, 72 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 72 = true)
private theorem z6_96 : ∀ i, 96 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 96 = true)
private theorem z6_120 : ∀ i, 120 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 120 = true)
private theorem z6_144 : ∀ i, 144 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 144 = true)
private theorem z6_168 : ∀ i, 168 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 168 = true)
private theorem z6_192 : ∀ i, 192 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 192 = true)
private theorem z6_216 : ∀ i, 216 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 216 = true)
private theorem z6_240 : ∀ i, 240 ≤ i → i < 264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 240 = true)
private theorem z6_264 : ∀ i, 264 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 264 = true)
private theorem z6_288 : ∀ i, 288 ≤ i → i < 312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 288 = true)
private theorem z6_312 : ∀ i, 312 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 312 = true)
private theorem z6_336 : ∀ i, 336 ≤ i → i < 347 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 347 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split (range_split z6_72 z6_96) (range_split z6_120 z6_144))) (range_split (range_split (range_split z6_168 z6_192) (range_split z6_216 z6_240)) (range_split (range_split z6_264 z6_288) (range_split z6_312 z6_336))))
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
private theorem z7_48 : ∀ i, 48 ≤ i → i < 56 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 56 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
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
def RootG (s : Nat) := ((roots_629.map (· &&& dom_629)).sublists.all
  (rootCheck dom_629 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

theorem noCircuit : Lower dom_629 roots_629 goal_629 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_629

theorem low_629 : Lower dom_629 roots_629 goal_629 9 := S_629.noCircuit

def dom_630 : Nat := 0xffffffffffffffff
def goal_630 : Nat := 0xaacccccca00f0f0f
def roots_630 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_630 : Lower dom_630 roots_630 goal_630 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 16, 24)] (by decide +kernel) (by decide +kernel) low_629

def target (x : Fin 6 → Bool) : Bool := (12307437060927459087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [11, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 12]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_630.testBit r.val = true →
    roots_630.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_630.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_630, Avail mask256 roots_630 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_630 hfan 0 roots_630 roots_630 rfl hsup0
  set out := (execN C.gates roots_630).getD C.output 0
  have hout : out &&& dom_630 = goal_630 &&& dom_630 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_630.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_630 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_630 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_630).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_630)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_630).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_630 &&& mask256 = dom_630 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_630 = goal_630 &&& dom_630 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_630, hd63, hout]
  have hncT : ¬ IsConst dom_630 goal_630 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_630 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_630 roots_630 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_630, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_630 roots_630 0 roots_630 from rfl) hwsD
  have hL := low_630 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126542__k10_aux

theorem PEqualNP.Outside.V_meta_126542__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12307437060927459087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12307437060927459087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126542__k10_aux.upper, PEqualNP.Outside.V_meta_126542__k10_aux.lower⟩
