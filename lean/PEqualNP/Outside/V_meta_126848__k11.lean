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
namespace PEqualNP.Outside.V_meta_126848__k11_aux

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

def dom_126 : Nat := 0x202020202020202
def goal_126 : Nat := 0x2000200000002
def roots_126 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_126
def pairsG : List (Nat × Nat) := [(17, 49), (57, 49), (9, 1), (17, 1), (41, 33), (41, 49), (9, 33), (17, 33), (25, 49), (25, 1), (57, 33), (41, 1), (9, 49), (25, 33), (57, 1)]
def r1sG : List Nat := [0x11, 0x39, 0x9, 0x11, 0x29, 0x29, 0x9, 0x11, 0x19, 0x19, 0x39, 0x29, 0x9, 0x19, 0x39]
def r2sG : List Nat := [0x31, 0x31, 0x1, 0x1, 0x21, 0x31, 0x21, 0x21, 0x31, 0x1, 0x21, 0x1, 0x31, 0x21, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x90909010101, 0x111111010101, 0x191919010101]
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9d5d613
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x20202020000000080800000808000200020002000200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x130cb3c5ff76
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7cc8918000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_126.map (· &&& dom_126)).sublists.all
  (rootCheck dom_126 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_126 roots_126 goal_126 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 4 := S_126.noCircuit

def dom_150 : Nat := 0x2222000022220000
def goal_150 : Nat := 0x2022000020000000
def roots_150 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_150
def pairsG : List (Nat × Nat) := [(21, 53), (25, 29), (57, 61), (17, 49), (21, 29), (57, 49), (21, 61), (17, 29), (25, 61), (17, 53), (57, 53), (21, 49), (57, 29), (25, 49), (17, 61), (25, 53)]
def r1sG : List Nat := [0x15, 0x19, 0x39, 0x11, 0x15, 0x39, 0x15, 0x11, 0x19, 0x11, 0x39, 0x15, 0x39, 0x19, 0x11, 0x19]
def r2sG : List Nat := [0x35, 0x1d, 0x3d, 0x31, 0x1d, 0x31, 0x3d, 0x1d, 0x3d, 0x35, 0x35, 0x31, 0x1d, 0x31, 0x3d, 0x35]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x393939313131]
def goalM : Nat := goal_150 &&& dom_150
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc92dbe6d782f833a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000000000022000000220000008080000080800000202000002020000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1424b5260851f7ae
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xef6d51d6d7d72828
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_150 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_150 goalM u ys) : RunD dom_150 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_150 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_150.map (· &&& dom_150)).sublists.all
  (rootCheck dom_150 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_150 roots_150 goal_150 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_150

theorem low_150 : Lower dom_150 roots_150 goal_150 4 := S_150.noCircuit

def dom_153 : Nat := 0x22222222
def goal_153 : Nat := 0x20002022
def roots_153 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_153
def pairsG : List (Nat × Nat) := [(25, 29), (9, 13), (21, 29), (9, 1), (17, 1), (21, 5), (9, 29), (17, 29), (9, 5), (17, 5), (21, 13), (25, 13), (25, 1), (21, 1), (17, 13), (25, 5)]
def r1sG : List Nat := [0x19, 0x9, 0x15, 0x9, 0x11, 0x15, 0x9, 0x11, 0x9, 0x11, 0x15, 0x19, 0x19, 0x15, 0x11, 0x19]
def r2sG : List Nat := [0x1d, 0xd, 0x1d, 0x1, 0x1, 0x5, 0x1d, 0x1d, 0x5, 0x5, 0xd, 0xd, 0x1, 0x1, 0xd, 0x5]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909010101, 0x111111010101, 0x151515010101]
def goalM : Nat := goal_153 &&& dom_153
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcfe06cd8109c70e2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800022002200808080802020202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfeb5994b2424dbdb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc54cc7cfe73018
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_153 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_153 goalM u ys) : RunD dom_153 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_153 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_153.map (· &&& dom_153)).sublists.all
  (rootCheck dom_153 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_153 roots_153 goal_153 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_153

theorem low_153 : Lower dom_153 roots_153 goal_153 4 := S_153.noCircuit

def dom_175 : Nat := 0xa0a0a0a0a0a0a0a
def goal_175 : Nat := 0x2000200000002
def roots_175 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_175 : Lower dom_175 roots_175 goal_175 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 1, 3)] (by decide +kernel) (by decide +kernel) low_126

def dom_187 : Nat := 0xa000a000a000a
def goal_187 : Nat := 0x2000200000002
def roots_187 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_187
def pairsG : List (Nat × Nat) := [(17, 49), (17, 1), (3, 1), (35, 33), (51, 49), (3, 33), (17, 33), (19, 49), (35, 49), (35, 1), (19, 1), (51, 33), (3, 49), (19, 33), (51, 1)]
def r1sG : List Nat := [0x11, 0x11, 0x3, 0x23, 0x33, 0x3, 0x11, 0x13, 0x23, 0x23, 0x13, 0x33, 0x3, 0x13, 0x33]
def r2sG : List Nat := [0x31, 0x1, 0x1, 0x21, 0x31, 0x21, 0x21, 0x31, 0x31, 0x1, 0x1, 0x21, 0x31, 0x21, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x30303010101, 0x111111010101, 0x131313010101]
def goalM : Nat := goal_187 &&& dom_187
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8f7fd5fb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00000000a0000000a00008000800080008
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x12c63669ffbc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7e48c88000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_187 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_187 goalM u ys) : RunD dom_187 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_187 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_187.map (· &&& dom_187)).sublists.all
  (rootCheck dom_187 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_187 roots_187 goal_187 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_187

theorem low_187 : Lower dom_187 roots_187 goal_187 4 := S_187.noCircuit

def dom_212 : Nat := 0xa000a0
def goal_212 : Nat := 0x800020
def roots_212 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_212
def pairsG : List (Nat × Nat) := [(21, 23), (7, 23), (21, 5), (7, 5)]
def r1sG : List Nat := [0x15, 0x7, 0x15, 0x7]
def r2sG : List Nat := [0x17, 0x17, 0x5, 0x5]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x70707050505, 0x151515050505]
def goalM : Nat := goal_212 &&& dom_212
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x339e51813056a68a2f906372
  | 3, 0 => 0x46fafcd2339e51812f906372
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
  | 0 => 0xa000008000802000200000a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_212 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_212 == dom_212) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_212 goalM u ys) : RunD dom_212 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_212 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_212.map (· &&& dom_212)).sublists.all
  (rootCheck dom_212 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_212 roots_212 goal_212 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_212

theorem low_212 : Lower dom_212 roots_212 goal_212 4 := S_212.noCircuit

def dom_213 : Nat := 0xa000a000a000a0
def goal_213 : Nat := 0xa000a000800020
def roots_213 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_213 : Lower dom_213 roots_213 goal_213 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000000000, 7, 39)] (by decide +kernel) (by decide +kernel) low_212

def dom_225 : Nat := 0xa0a0a0a0
def goal_225 : Nat := 0xa080a020
def roots_225 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_225 : Lower dom_225 roots_225 goal_225 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000, 7, 15)] (by decide +kernel) (by decide +kernel) low_212

def dom_229 : Nat := 0xaa00aa00aa00aa
def goal_229 : Nat := 0xa200a200800022
def roots_229 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_229 : Lower dom_229 roots_229 goal_229 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 19, 23)] (by decide +kernel) (by decide +kernel) low_213

def dom_241 : Nat := 0xaa000000aa0000
def goal_241 : Nat := 0xa2000000800000
def roots_241 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_241
def pairsG : List (Nat × Nat) := [(51, 55), (21, 53), (19, 23), (21, 23), (17, 49), (51, 49), (17, 23), (19, 55), (21, 55), (17, 53), (51, 23), (21, 49), (19, 49), (51, 53), (17, 55), (19, 53)]
def r1sG : List Nat := [0x33, 0x15, 0x13, 0x15, 0x11, 0x33, 0x11, 0x13, 0x15, 0x11, 0x33, 0x15, 0x13, 0x33, 0x11, 0x13]
def r2sG : List Nat := [0x37, 0x35, 0x17, 0x17, 0x31, 0x31, 0x17, 0x37, 0x37, 0x35, 0x17, 0x31, 0x31, 0x35, 0x37, 0x35]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x333333313131]
def goalM : Nat := goal_241 &&& dom_241
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa779474975073de9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000000a0000000a000008800000088000022000000220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2421090ab4a54b5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfbb3e7cf45cdba32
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_241 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_241 goalM u ys) : RunD dom_241 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_241 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_241.map (· &&& dom_241)).sublists.all
  (rootCheck dom_241 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_241 roots_241 goal_241 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_241

theorem low_241 : Lower dom_241 roots_241 goal_241 4 := S_241.noCircuit

def dom_245 : Nat := 0xaa00aa
def goal_245 : Nat := 0x800022
def roots_245 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_245 : Lower dom_245 roots_245 goal_245 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a0, 19, 23)] (by decide +kernel) (by decide +kernel) low_212

def dom_248 : Nat := 0xaa00aa00aa00aa
def goal_248 : Nat := 0xa200a200800022
def roots_248 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_248
def pairsG : List (Nat × Nat) := [(51, 55), (21, 53), (19, 23), (7, 39), (35, 39), (21, 23), (7, 23), (17, 49), (17, 1), (3, 1), (35, 33), (21, 5), (7, 5), (51, 49), (35, 55), (17, 23), (3, 23), (19, 55), (21, 55), (17, 53), (7, 55), (3, 39), (35, 37), (3, 33), (17, 5), (51, 23), (3, 5), (17, 33), (21, 49), (51, 39), (19, 49), (21, 37), (35, 49), (51, 53), (7, 37), (35, 1), (19, 1), (51, 33), (21, 1), (7, 1), (17, 55), (3, 55), (7, 53), (35, 23), (21, 39), (17, 37), (3, 37), (19, 53), (3, 49), (19, 39), (35, 53), (51, 37), (19, 33), (35, 5), (19, 5), (7, 33), (21, 33), (51, 1), (3, 53), (17, 39), (7, 49), (19, 37), (51, 5)]
def r1sG : List Nat := [0x33, 0x15, 0x13, 0x7, 0x23, 0x15, 0x7, 0x11, 0x11, 0x3, 0x23, 0x15, 0x7, 0x33, 0x23, 0x11, 0x3, 0x13, 0x15, 0x11, 0x7, 0x3, 0x23, 0x3, 0x11, 0x33, 0x3, 0x11, 0x15, 0x33, 0x13, 0x15, 0x23, 0x33, 0x7, 0x23, 0x13, 0x33, 0x15, 0x7, 0x11, 0x3, 0x7, 0x23, 0x15, 0x11, 0x3, 0x13, 0x3, 0x13, 0x23, 0x33, 0x13, 0x23, 0x13, 0x7, 0x15, 0x33, 0x3, 0x11, 0x7, 0x13, 0x33]
def r2sG : List Nat := [0x37, 0x35, 0x17, 0x27, 0x27, 0x17, 0x17, 0x31, 0x1, 0x1, 0x21, 0x5, 0x5, 0x31, 0x37, 0x17, 0x17, 0x37, 0x37, 0x35, 0x37, 0x27, 0x25, 0x21, 0x5, 0x17, 0x5, 0x21, 0x31, 0x27, 0x31, 0x25, 0x31, 0x35, 0x25, 0x1, 0x1, 0x21, 0x1, 0x1, 0x37, 0x37, 0x35, 0x17, 0x27, 0x25, 0x25, 0x35, 0x31, 0x27, 0x35, 0x25, 0x21, 0x5, 0x5, 0x21, 0x21, 0x1, 0x35, 0x27, 0x31, 0x25, 0x5]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x70707010101, 0x111111010101]
def goalM : Nat := goal_248 &&& dom_248
def NN : Nat → Nat
  | 3 => 2
  | 4 => 59
  | 5 => 90
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xed5ed2207eff46a4
  | 4, 0 => 0xf6274928eb9b29b5e7ca532ad9afbb74d5ba8517cf86a65cca8ee2c4c94764bfc2ca7348c2968268c20ea025be1bc26cbc592848b9f888a7b79ed0f5b76ae015aedf8159a9701a10a4305d5a9c9366a9977fdee69341eec4914c50748219cc6f813b3b1e76cf8dbc74a0398b73a399467212cf146cc0e0a06ba3eb696a57130066e72cc166328c1464e7abb763752aaa62716c1359880bef595030a55512408352d33f2e510688234e954f0c4a8996ac34c770ce3196191b2fabbcb12da901de2c2764bf28b77e8025aa7348223a8d0921f4b61a1eecbc51190b73d813ea33581089d22a0a0ce0b307771300
  | 5, 0 => 0xcf3d93a0ca8ee2c4c411f14db46409b1ade7183aa80991c2a76064ada438623ea3a0b945a26cb4efa18ca04b9e9bde649dbf70cc9bac18e9989e304c95f99497953dcf1e92cd7e4e8ec0dda78d728df98c508cd78c2b0ff48ad36d9a89c38d348525dc5e848d6a5a80ff6da180e7ec3c7ecf3b997e97eae17cdc33dc7be153b7752b0ac56ad4948e5a0d530755b12983502ac15b4f42dfb84946d73b493e092b491e9a67451acf6642cfbf6040c50bf83eac859b3c5f7de33c52cde93c1edd0938ae0d45382f942437faab15319f56e52f301b5f2ca70cb328e45a4e22dc875c22ac67b91dbe33511db8b7fb1c33dbda17f5ebb813ea3358129290fe0b9d81bd
  | 5, 1 => 0xff7b114afe2fcfa2fd5f3df0f857963af7b2de2bf6d8c77df51d1078f293b7f2f164e256f057e85def8ab7e8ef0b0ff4eb9b29b5e99ba8abe867a455e6394003e18a3af3df8909badd417d58dc28cee2dbf9c6b4d90c1843d5ba8517d4debe4fd4328c5dd36d7d5f
  | 6, 0 => 0xc1137ad7a26cb4ef989e304c97468df28d728df97747b4e66aed3cf758217a5355b129834f42dfb848c5ee4112268aed05b36a95034be7d5019030d0
  | 7, 0 => 0x12268aed
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x999285402268a3
  | 4, 0 => 0x22286150079948340299994900792304402489e6d008923804026792390089218040267921900a626ca4022798290089e54a402264a1500a6238a402988a190064a1444
  | 4, 1 => 0x89e653294099948540299d9450089e5ca402264a010099e64a402248f1500a6260a4027798490089b285402679649008e248e40299d239008e2486402238a1500a674864
  | 4, 2 => 0x1e38a1100a6248d489e38a154078a184402278c29009d948040299d84922650285502995949008e264a40299d9290079548440298923100a5948140225d21500a624874
  | 4, 3 => 0xa675d2402679949009a165240299523900892385401e6ca110089e38a40123851100486144402248c15007994824
  | 5, 0 => 0x2279c652502279218550227de64a50298996125022799491502589e48e5022652405502281e48e502489e64a5022652385502279940a50008e26524000a676524000899285402279938a50238994855
  | 5, 1 => 0x298994915021799484502889e652502279948a5022799289500089e48e4029899512501e652284502789e5d2589e6522856000792384402279d6525022792385502989e64a5000792184400089e48c4
  | 5, 2 => 0xa6248e402279238a5000a62486400089e64a40227922865000652144401e6523845022654485502389e652502689e652500079928440299de6525022653485502279950a502279928550267994905
  | 5, 3 => 0x892185400089e38a400089e286402285e48e502285e486502789e48e502489e652502279b48a500089e6124022799490502789e4865022859490500089e552402989948a5000899485401e6524045
  | 5, 4 => 0x2589e6525000899480400099e6524000a626124029899490502789e64a5022799288502279240e502989948e5022652285500089e6ca40227924065000892385402279948950227994815000a6264a4
  | 5, 5 => 0x22859512502989e48e502279948b50227994d2502989e486501e654484501e652144502285e64a5027899485500089e5d24
  | 6, 0 => 0x2989e652589e6524140899485489e652394089e64a48a1799496789e6525029899492279948a5022792390089e48640227994900799484489e65449627994855
  | 7, 0 => 0x89e6524
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000a0008000a080008000800080800080008000002a002a002a002a2200aa002200aa2200220022002222000000220000200020002000200a000a000a00aa0a000a000a000a0000aa000000aa00000000aa00aa00000000aa0088000000002200aa00000000220022000000000000aa
  | 1 => 0xaa002200aa0022aa000000aa0000aa000000880000a8008800a80088a200a200a200a2a200a200a20000a000a000a000a0a000a000a00000a000a000800080a000a000800000a0008000a00080a0000000a000008800aa008800aa880088008800888800880088000088000000880000
  | 2 => 0xaa00aa00aa0000aa00aa00a00000aa00aa00880088aa00aa00880000aa00aa00800080aa00aa00220022aa00aa000000aaaa00aa00000000aa008800aa0088aa008000aa0080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x210009080020209042001210004041200000000000000006f7ffb7bffefefb73b4aff9b3bfbbff42400c5026432268848018a04c8644d10100104090040822fdffdf7edff7efbbb9ffacedbfaf9e54a52a7468278ab2c3dd3f7d4ddbf9bee7ba7efa9bb7f37dc7605df1276f66fa848018a04c8644d11481468404b11248
  | 1 => 0xd6b562e5f61d534fad6ac5cbec3aa69f12d401931011002f7ffdefff6f77e7f33006b89323933d42400c502643226888c00a62480a0c350100104090040822210009080020209000000000000000008c00a62480a0c350100104090040822edff9d7ecde6ecbbdbff3afd9bcdd97713f441db121320ae25a803262022005
  | 2 => 0x35bf5cbdfda776dbc32c186bb2446c33edff9d7ecde6ecbb89fa20ed89099056956065791283a2ccb2c396bbb4cedb3ad5a9d5e4de2ecb308b020ac89019047ffffffffffffffffbdab5f6fb1eb9ef
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd0d4f6094eefb0fa20086c0088df01f44010d80111be03ef7fde4ffddc83f82ffffe9fffbd07f35dff793ff7720fe08a02c201a8041041646ce40685481802a7e201f2bb007f004e4403e562009e035fd387e56f00f8c426008d807019b6400001000040300c90980036014006c02130006c02800d80426000d805001b00
  | 1 => 0xeffbdfffbfbfffce50163c0d487f839ca02c781a90ff0738c069f02223fc07ffffffffffffffffef67ffc9febff93ff6377f8353bfec3fac0eff06a27fc07f581dfe0d44ff80feb03bfc1a89ff01fc6034f81111fe03f84048f02021fc067d7f4f7f95fefbefa20086c0088df01f44010d80111be03e80000b000217c065
  | 2 => 0x1ecfff93fd7ff27fbd9fff27faffe4ff7b3ffe4ff5ffc9fef67ffc9febff93fdecfff93fd7ff27ffffff7fffdfe7f9bffffeffffbfcff36f67fdc9fe3f9926ce03cf81b91ff07f9c079f03723fe0ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x50810002840400122020006104000308100018404000820800041020001082000084080004202000000400000018000000800000020000000
  | 1 => 0x24812402008d102002488080120410001c204000a104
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
  | 3 => 2
  | 4 => 88
  | 5 => 132
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x9e3e88e935a0d15e
  | 4, 0 => 0xc91820c0c6fa5d07c612abfbc5dc005ec411f14dbf5f0ee7be29c90faf19bda8aa0378aba6a8b30ea3a0b945a1cd70e99fcfe2ba9dbf70cc989e304c972d98ed953dcf1e8e5c0f128d728df98c2b0ff488caaec68898229d824dbd4f80ff6da180dcae0080853e4c80136d277e9a3de37e87b17c78be3244765e38e2735c0f29640889456320a94a60adc3a85d634aa95cd15c495bc0261c58217a53543aa350509bd5734f42dfb848c5ee41439bd6e042cfbf603e0afb833c1edd093652d7c3322e8b1f30e7b7542ea54a252aabe18a2a185ea42437162b2044e11a1ea1ae081d8f2b231c33dbda1824bc9112268aed0fc0bb820bc5e50905b36a95040bae9f
  | 4, 1 => 0xfe4a2f9ffad9027ff88058c7f8100c1df135da28f057e85dedf87995eb9cebc5e99ba8abe7256907e3e4c805e3ba6032e297ef9ce217479de10a714fdfbae6b5dd288853dbf9c6b4d87da243d70c2928d36d7d5fcf5ef909cf3d93a0ced48227
  | 5, 0 => 0x80683d8a7fde59757ba275467747b4e676b31dab71942d036fd0cb776cdd90406aed3cf7663e37e760adc3a85e7a1c9f58f86bf758217a5357fd1078537a1d01528da92f521e43fb4dccc9a44bbd31524bae59fb4a9b82664a7759c148c5ee41478b203645ab23a3441e90ef43a3f752434be8bf42de96b740683ca03f4f435e3d9ed40a3c61a5403b137d2c39eb4b29385b969737e3da7b36d8c867338afeee2a037a67251d509923fd74ee21b1ec381bbcf13119f1ae4618d0a441187bb5fe184bc411174b9cde174141da12268aed11ce769a0f9d1b630d7f2d9b0c159f8707f8f21d05c241ec05b36a950530cccf034be7d502e09ac5019030d0002d503a
  | 5, 1 => 0xf966b416f8100c1dede0d58ceba4677feb1c87a4e5c31f06e5c03291e584a411e4a09aa0e185593ddbc20005da75a98dda51a05fda40a9abd895e95ad6c48be1d643e1ead5450e8ed4b221cfd3d3ff3fd280c698d250d4abcde5f146cd6a4707cd539f00ca8dc663c9c38e1ec98d98bbc77c3c24c4167969c13ee00ec1137ad7c048914fbe9da189be97ebcbbd42a44cbcaea809bb3aa898b59efa66b4a05a7fb49bd7cdb0e82c5daeb7775badf45b32a8b171e2a8684f469ea5ab3a9e07441b9df7ffde9819336197468df293f6d2fa925537fd90c99c7b9048f2848f3a98c68c39e74b8946d82588cb30a788bfab9384567c2384228b4381814cbe810e44f8
  | 5, 2 => 0xfe9f49d9fdbf5a45fccd4fcafb3ff2a9
  | 6, 0 => 0xd280c6989ea5ab3a90c99c7b81814cbe521e43fb434be8bf0d7f2d9b05c241ec
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2b5
  | 4, 0 => 0x19c092b0659ce45181f248cd04b587a8c105040508c253928e0a1704cc091940418d290c18284a27
  | 4, 1 => 0x90d216a48e92923804809140739141
  | 5, 0 => 0xc2430a8612002481064184e4224811b9810a40303061005c43c0a421c2419142024855108408c61
  | 5, 1 => 0x204600806921124091539b00d08c252114098c04084a3185c419081090841cc302042184ce470027
  | 5, 2 => 0x8ca1
  | 6, 0 => 0x2102108484
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_187 roots_187 4 s ws hint
  | 1 => checkCutEntry dom_213 roots_213 5 s ws hint
  | 2 => checkCutEntry dom_229 roots_229 6 s ws hint
  | 3 => checkCutEntry dom_241 roots_241 4 s ws hint
  | 4 => checkCutEntry dom_245 roots_245 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_248 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_187 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_213 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_229 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_241 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_245 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_248 goalM u ys) : RunD dom_248 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_248 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 59 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 59 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 90 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 90 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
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
def RootG (s : Nat) := ((roots_248.map (· &&& dom_248)).sublists.all
  (rootCheck dom_248 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_248 roots_248 goal_248 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_248

theorem low_248 : Lower dom_248 roots_248 goal_248 8 := S_248.noCircuit

def dom_249 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_249 : Nat := 0xa0a2a0a2a080a022
def roots_249 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_249 : Lower dom_249 roots_249 goal_249 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 1, 9)] (by decide +kernel) (by decide +kernel) low_248

def dom_255 : Nat := 0xaaaa
def goal_255 : Nat := 0xa022
def roots_255 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_255
def pairsG : List (Nat × Nat) := [(11, 15), (7, 15), (9, 13), (9, 1), (3, 1), (7, 5), (3, 15), (9, 15), (9, 5), (7, 13), (3, 5), (11, 13), (11, 1), (7, 1), (3, 13), (11, 5)]
def r1sG : List Nat := [0xb, 0x7, 0x9, 0x9, 0x3, 0x7, 0x3, 0x9, 0x9, 0x7, 0x3, 0xb, 0xb, 0x7, 0x3, 0xb]
def r2sG : List Nat := [0xf, 0xf, 0xd, 0x1, 0x1, 0x5, 0xf, 0xf, 0x5, 0xd, 0x5, 0xd, 0x1, 0x1, 0xd, 0x5]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303010101, 0x70707010101, 0x90909010101]
def goalM : Nat := goal_255 &&& dom_255
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcf025a7497ca331c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00a0a088882222
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x998d2222fe73018c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4ac7cfe700c3ff3c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_255 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_255 goalM u ys) : RunD dom_255 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_255 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_255.map (· &&& dom_255)).sublists.all
  (rootCheck dom_255 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_255 roots_255 goal_255 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_255

theorem low_255 : Lower dom_255 roots_255 goal_255 4 := S_255.noCircuit

def dom_256 : Nat := 0xaaaa0000aaaa
def goal_256 : Nat := 0xa0a20000a022
def roots_256 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_256 : Lower dom_256 roots_256 goal_256 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 7, 39)] (by decide +kernel) (by decide +kernel) low_255

def dom_267 : Nat := 0xaaaaaaaa
def goal_267 : Nat := 0xa080a022
def roots_267 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_267 : Lower dom_267 roots_267 goal_267 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 9, 13)] (by decide +kernel) (by decide +kernel) low_225

def dom_268 : Nat := 0xaaaaaaaa
def goal_268 : Nat := 0xa080a022
def roots_268 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_268
def pairsG : List (Nat × Nat) := [(11, 15), (19, 23), (25, 29), (7, 15), (21, 23), (27, 31), (7, 23), (9, 13), (21, 29), (9, 1), (17, 1), (3, 1), (21, 5), (7, 5), (3, 15), (17, 23), (7, 31), (9, 15), (3, 23), (9, 29), (21, 31), (17, 29), (19, 31), (11, 31), (25, 31), (9, 5), (17, 5), (27, 15), (27, 29), (7, 13), (3, 5), (27, 23), (21, 13), (11, 13), (25, 13), (25, 1), (11, 1), (19, 1), (21, 1), (7, 1), (3, 31), (17, 31), (9, 31), (25, 23), (19, 15), (11, 29), (19, 29), (11, 23), (25, 15), (7, 29), (3, 13), (21, 15), (17, 13), (25, 5), (11, 5), (19, 5), (27, 13), (27, 1), (9, 23), (3, 29), (17, 15), (19, 13), (27, 5)]
def r1sG : List Nat := [0xb, 0x13, 0x19, 0x7, 0x15, 0x1b, 0x7, 0x9, 0x15, 0x9, 0x11, 0x3, 0x15, 0x7, 0x3, 0x11, 0x7, 0x9, 0x3, 0x9, 0x15, 0x11, 0x13, 0xb, 0x19, 0x9, 0x11, 0x1b, 0x1b, 0x7, 0x3, 0x1b, 0x15, 0xb, 0x19, 0x19, 0xb, 0x13, 0x15, 0x7, 0x3, 0x11, 0x9, 0x19, 0x13, 0xb, 0x13, 0xb, 0x19, 0x7, 0x3, 0x15, 0x11, 0x19, 0xb, 0x13, 0x1b, 0x1b, 0x9, 0x3, 0x11, 0x13, 0x1b]
def r2sG : List Nat := [0xf, 0x17, 0x1d, 0xf, 0x17, 0x1f, 0x17, 0xd, 0x1d, 0x1, 0x1, 0x1, 0x5, 0x5, 0xf, 0x17, 0x1f, 0xf, 0x17, 0x1d, 0x1f, 0x1d, 0x1f, 0x1f, 0x1f, 0x5, 0x5, 0xf, 0x1d, 0xd, 0x5, 0x17, 0xd, 0xd, 0xd, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1f, 0x1f, 0x1f, 0x17, 0xf, 0x1d, 0x1d, 0x17, 0xf, 0x1d, 0xd, 0xf, 0xd, 0x5, 0x5, 0x5, 0xd, 0x1, 0x17, 0x1d, 0xf, 0xd, 0x5]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x70707010101, 0x90909010101]
def goalM : Nat := goal_268 &&& dom_268
def NN : Nat → Nat
  | 3 => 3
  | 4 => 18
  | 5 => 25
  | 6 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa67c2dcb4d7d0c472c2bb92b
  | 4, 0 => 0xe6814be2ae4ff0c88d822a5e881a31c179f5bcf177ee281676a019e974cde3d26c30d74261895092606fc9495615836a4c358f543ce9ebf4376b63fd2ed97e142eb2d4e4130d281c
  | 5, 0 => 0xc2a389d0b4da41d6a074e76096a2858780800dff74f301eb7068313d6eb7f2fb6b1ea57a5879c4a74ec3199a41fc2f7c3df5b50b3b71de6e3884eb46376b63fd36c471a33563cf2228e35fb31501540014a4b1bf13d14651138b2a7612f4737d11b7489d
  | 6, 0 => 0x9ad2bbd28a0557433f0f3c543df5b50b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x16918ec519d9483
  | 4, 0 => 0xa3ca34b49a247a0a24a41e54a3d884a4e4d4a3d484b4925405a453b3d054b3d8844948247b502483da24b49ab47b5004
  | 4, 1 => 0xa49e646a0824
  | 5, 0 => 0x93da912d1ed5a168f6a42a0a3da847b5220abda940940f6a04947a4a250520f6a568f6a16af6ad2b67b5285a45ed4a82cf6a12927b50b46ad245
  | 5, 1 => 0x147b9a95051a822029279528f6a0ea0a3d054ad1ed4ad9ed5a56927b56b46a4825
  | 6, 0 => 0xa3dab4a828f6a528f6a50a0a3da84
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa00a8a88888a0a0a0a0a0a0a000a0a00000a080a0808888888822222222222200000a2a0a2a0a0a0a0a00aa00aa002200220000aaaa0000a0a0000000aa
  | 1 => 0xaaaaaa00aaaa8888aaaa0000aaa0aa00aa88aa88aa80aa80aa22aa22
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8ec3583d3714054baf3bc7cfe355e5ec0050060900898ac0008004100101110001000820020222000080200800481235e378d97c62b43594390e4d073a97942072149a0a612a29fff7fdff7ffb7edfffaff9f6ff76753b89e53e16475fd5a2030048208612a20311a96498a3dab240010040100090240806018060056848
  | 1 => 0x1dfe7f9fe7fea5edfdfffdfffefafebff3b95a6d9d7095368ed358bf3734276bbf9ff6fbef3dabbe3b1d64f5dc59176d779ae5f9fba97b5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x723eee0e73f6835a702ffc0267ff05ffeffff83fffff8ffbd1fff07b9ffc1ff1805de0123fb02ecf47ffc1ee7ff07fca04cf8044ebe03debf660ff76283f841004c000205002090b8003e11800f800100007c0000070046e088f8c604be5285c001f08c007c01cff443fdb809fa278fe8803b7013844c2e000f846003e00
  | 1 => 0xf47ffc1ee7ff07fce05ff804cffe0bf8c02ef0091fd81767a3ffe0f73ff83fef47ffc1ee7ff07fde8fff83dcffe0fffbff77ff7ffb7fad
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x28410000a1020002840400091040001841000061020001440400041020000841000021020000840400000040000000c0000002000000040000000
  | 1 => 0x23409204490148040048102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 23 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 23 0 = true)
def wireS (i : Nat) := if i < 23 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 23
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
  | 3 => 3
  | 4 => 30
  | 5 => 45
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x783b5b631de57055147124d6
  | 4, 0 => 0xf09fb975cc8fb037c364521fc1dc5e35b840797ab4da41d6b4aa001ca5e336448a6fb7418a05574388df1e8886591515847312a380800dff78053348760a5ccb5e0a33f55dea8e6c3df5b50b3563cf2233202ac0316fec7e2fbb8e051759742b138b2a7610ea366b0af9448d098eea87030a3d6e00e9e40e
  | 5, 0 => 0xea6db433e5e8545be2b227bfd7ff2ac0cf21da35cc8fb037c48eaf12c264973ec1adae66b80a515fb6a67d20a33934dea307115e9ad2bbd294486ac48a055743831237fd7e4148937cc8a5de6a96dae85f0415b55dea8e6c58cbc89350af99ea468bf2603f0f3c543e2d2f7533047ad831f7f69331277feb2f48d92928be881b2494d1131684779012552e280ffa26820dbd509e0d4404300bd0f4870962af4d0732ff90049ff7b20419f3970369703600e9e40e
  | 6, 0 => 0xdbd509e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2251
  | 4, 0 => 0x10b19906118c4301253284c39908028c93390f
  | 5, 0 => 0x30c410b8453012908c850840210c2300442009c9141c1005ad28462
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_153 roots_153 4 s ws hint
  | 1 => checkCutEntry dom_225 roots_225 5 s ws hint
  | 2 => checkCutEntry dom_245 roots_245 5 s ws hint
  | 3 => checkCutEntry dom_255 roots_255 4 s ws hint
  | 4 => checkCutEntry dom_267 roots_267 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_268 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_245 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_255 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_267 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_268 == dom_268) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_268 goalM u ys) : RunD dom_268 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_268 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_268.map (· &&& dom_268)).sublists.all
  (rootCheck dom_268 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_268 roots_268 goal_268 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_268

theorem low_268 : Lower dom_268 roots_268 goal_268 7 := S_268.noCircuit

def dom_271 : Nat := 0xffffffffffffffff
def goal_271 : Nat := 0xa0b3a0b3a091a033
def roots_271 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_271 : Lower dom_271 roots_271 goal_271 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 12, 13)] (by decide +kernel) (by decide +kernel) low_249

def dom_294 : Nat := 0x303000003030000
def goal_294 : Nat := 0x3000000010000
def roots_294 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_294
def pairsG : List (Nat × Nat) := [(17, 49), (57, 49), (24, 16), (56, 48), (17, 16), (56, 49), (24, 48), (17, 48), (25, 49), (57, 48), (56, 16), (25, 16), (24, 49), (25, 48), (57, 16)]
def r1sG : List Nat := [0x11, 0x39, 0x18, 0x38, 0x11, 0x38, 0x18, 0x11, 0x19, 0x39, 0x38, 0x19, 0x18, 0x19, 0x39]
def r2sG : List Nat := [0x31, 0x31, 0x10, 0x30, 0x10, 0x31, 0x30, 0x30, 0x31, 0x30, 0x10, 0x10, 0x31, 0x30, 0x10]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x111111101010, 0x181818101010, 0x191919101010]
def goalM : Nat := goal_294 &&& dom_294
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x10f18c3
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x303000000000000c0000000c00000202000002020000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x118abfb76b93
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfac0001123
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_294 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_294 goalM u ys) : RunD dom_294 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_294 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_294.map (· &&& dom_294)).sublists.all
  (rootCheck dom_294 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_294 roots_294 goal_294 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_294

theorem low_294 : Lower dom_294 roots_294 goal_294 4 := S_294.noCircuit

def dom_320 : Nat := 0x30300000
def goal_320 : Nat := 0x20100000
def roots_320 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00]
namespace S_320
def pairsG : List (Nat × Nat) := [(28, 29), (21, 29), (28, 20), (21, 20)]
def r1sG : List Nat := [0x1c, 0x15, 0x1c, 0x15]
def r2sG : List Nat := [0x1d, 0x1d, 0x14, 0x14]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x151515141414, 0x1c1c1c141414]
def goalM : Nat := goal_320 &&& dom_320
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xda0ec35597f2b9cc187e9ada
  | 3, 0 => 0x97f2b9cc83d60444187e9ada
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0xe2e0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc00000020200000404000000300000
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_320 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_320 == dom_320) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_320 goalM u ys) : RunD dom_320 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_320 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_320.map (· &&& dom_320)).sublists.all
  (rootCheck dom_320 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_320 roots_320 goal_320 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_320

theorem low_320 : Lower dom_320 roots_320 goal_320 4 := S_320.noCircuit

def dom_321 : Nat := 0x3030000030300000
def goal_321 : Nat := 0x2030000020100000
def roots_321 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_321 : Lower dom_321 roots_321 goal_321 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000000000000, 21, 53)] (by decide +kernel) (by decide +kernel) low_320

def dom_359 : Nat := 0x3333000033330000
def goal_359 : Nat := 0x2033000020110000
def roots_359 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_359 : Lower dom_359 roots_359 goal_359 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 25, 29)] (by decide +kernel) (by decide +kernel) low_321

def dom_363 : Nat := 0x33330000
def goal_363 : Nat := 0x20110000
def roots_363 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_363 : Lower dom_363 roots_363 goal_363 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30300000, 25, 29)] (by decide +kernel) (by decide +kernel) low_320

def dom_367 : Nat := 0x3333000033330000
def goal_367 : Nat := 0x2033000020110000
def roots_367 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_367
def pairsG : List (Nat × Nat) := [(28, 29), (21, 53), (25, 29), (57, 61), (60, 61), (17, 49), (21, 29), (57, 49), (28, 20), (24, 16), (56, 48), (17, 16), (60, 52), (21, 20), (21, 61), (56, 61), (17, 29), (25, 61), (24, 29), (17, 53), (28, 61), (21, 52), (56, 49), (57, 53), (60, 29), (24, 48), (56, 52), (21, 49), (17, 20), (60, 53), (57, 29), (24, 20), (17, 48), (25, 49), (28, 52), (21, 16), (60, 20), (57, 48), (56, 16), (25, 16), (28, 16), (60, 48), (24, 61), (17, 61), (24, 49), (56, 53), (24, 52), (17, 52), (28, 53), (56, 29), (25, 53), (21, 48), (25, 20), (57, 52), (60, 49), (25, 48), (56, 20), (28, 48), (57, 16), (60, 16), (24, 53), (28, 49), (25, 52), (57, 20)]
def r1sG : List Nat := [0x1c, 0x15, 0x19, 0x39, 0x3c, 0x11, 0x15, 0x39, 0x1c, 0x18, 0x38, 0x11, 0x3c, 0x15, 0x15, 0x38, 0x11, 0x19, 0x18, 0x11, 0x1c, 0x15, 0x38, 0x39, 0x3c, 0x18, 0x38, 0x15, 0x11, 0x3c, 0x39, 0x18, 0x11, 0x19, 0x1c, 0x15, 0x3c, 0x39, 0x38, 0x19, 0x1c, 0x3c, 0x18, 0x11, 0x18, 0x38, 0x18, 0x11, 0x1c, 0x38, 0x19, 0x15, 0x19, 0x39, 0x3c, 0x19, 0x38, 0x1c, 0x39, 0x3c, 0x18, 0x1c, 0x19, 0x39]
def r2sG : List Nat := [0x1d, 0x35, 0x1d, 0x3d, 0x3d, 0x31, 0x1d, 0x31, 0x14, 0x10, 0x30, 0x10, 0x34, 0x14, 0x3d, 0x3d, 0x1d, 0x3d, 0x1d, 0x35, 0x3d, 0x34, 0x31, 0x35, 0x1d, 0x30, 0x34, 0x31, 0x14, 0x35, 0x1d, 0x14, 0x30, 0x31, 0x34, 0x10, 0x14, 0x30, 0x10, 0x10, 0x10, 0x30, 0x3d, 0x3d, 0x31, 0x35, 0x34, 0x34, 0x35, 0x1d, 0x35, 0x30, 0x14, 0x34, 0x31, 0x30, 0x14, 0x30, 0x10, 0x10, 0x35, 0x31, 0x34, 0x14]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x111111101010, 0x151515101010, 0x181818101010]
def goalM : Nat := goal_367 &&& dom_367
def NN : Nat → Nat
  | 3 => 2
  | 4 => 40
  | 5 => 19
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4b0c7473e8980a2
  | 4, 0 => 0xff415cc0ed03e997dffb44dadc7ba108d0107a3bcbd4f78dca470e92c6a508c0c564405ac169d5f4b8f9198db55f4a9dad4388a7ad36c53aa9a182d5a9102f37a0cb9e6d99cab46095c6fff89224fa268548c4cd7dfeacd97737a3ea6ad22b5856dfed564c40bc7243363a4c38cb619638bdbe5e35b5d16835295bc42c8745ed274b6edc209de6761efda8901cfbe0a41c5f1a3d0ef3cde20c53c4ef02e36292
  | 5, 0 => 0xf327c65bd50cbfd9ad4388a7a9a182d5962c27f987a9dd8e7f9050767dfeacd968de7251604428f54a35d95b39dc676b2d71409e299c6e8127a7d4f5226ca2291eca9c570b799b570aa44f0a
  | 6, 0 => 0x7fcd688c0aa44f0a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x22821e6c93
  | 4, 0 => 0xb54e24e44e4489c834c1ca44b45ac4dda274e58e54c48e44c59e74c38e44c59274e59c74d5a2d4b45a04c5a874c35444
  | 4, 1 => 0xb1ca24e45a44cd8e54c5a674c44e44b38e24e5a274dd9c74cd9c74b44e04c39a44e59cd4b44e14c59c74eda274e5a074
  | 4, 2 => 0xe59aa4c58e64e5a0d489c824cc4e44c5a074c54e44e5aa74
  | 5, 0 => 0x72d13a0316395398b44eb8b45c75062ce3a62d16ad418b35498b45a4505a2712033689d317b44ea0c5aa740622d2203968b5338b44ea0c5a274
  | 5, 1 => 0x31673531689c8a0c44e44
  | 6, 0 => 0xc5a2d4c5a274
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0400000c0400003000000030000000888800008888000222200002200000088000000880000020200000202000004c4c00004c4c000113300001111000044440000444400003330000033300000c0c00000c0c000003300000033000000cc0000000000000000000333300000000000088880000000000000330000
  | 1 => 0xcccc0000cc440003333000033000000cccc0000c0000003333000022000000cccc000044440003333000000000000cc440000cc440003300000033000000c4c40000c4c40003111000031110000c4000000c4000003033000030330000c0c00000c0c00003030000030000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2a410314211011112a41031421101111c4bc88ab58ab68eec4b400a24082008cc4b400a24082008c0008000808206042fff7fff7f7df9fbd3b437754a75497113b437754a7549711d5befcebdeefeeeed5b6fce3d6cf8eac00088809182968620000000000000000729ddd8f9a3f6b67409c888b182b68660008880918296862
  | 1 => 0xfff777f6e7d6979dfff777f6e7d6979daf63237465d09599cdf622f265c2949cbf637774e7d497998d62227065c09498fff777f6e7d6979dfff777f6e7d6979d3b4b775caf74f7533b437754a75497113b437754a75497112a498b1d393979732a49031c293071532a41031421101111
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc132cc14d537f15d00020c004117c05d30473c0269dfc0ff30473c0269dfc0ff00020c004117c05d10072c00619fc05feff8d3ff9e603fa0fffdf3ffbee83fa2cfb8c3fd96203f00fffdf3ffbee83fa22ec813eb0a400ea0fffdf3ffbee83fa272edf2272ee814a28d1201d8d1052b4500020000410500458d1001d890002b00
  | 1 => 0xffffffffffffffff72effe276fffd4ff72effe276fffd4ff72effe276fffd4fffffdffffbefaffba72edfe272efad4bacfbacffdd737ff5d00020c004117c05ddfbfeffdf7bfff5fcfbacffdd737ff5d00020c004117c05dffffffffffffffffd137ec14f5bff15f5027ec0465bfd05f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x48104481030e1030a1040a1030610306102041040210402103021020000400003000020000100000
  | 1 => 0x8d10349102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 4 => 41
  | 5 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff1125d2f327c65bf2e96133f17a5cdfeb1b0f73e76921eed67cc64cc2358111b85f53ceaf0580edadf47b18aa527546a29a5a20a1b05f6fa09700af9cd0ee77962c27f99426c2128f7c415689e80c507fcd688c7e3bc4ef790e8ced6579b07b622d031951a4ba8a4a74c6894868ea8b3c194aa639dc676b2f51e3ab2d71409e27a7d4f5226ca229225fdebc1eca9c571e3948b915c01a3112afc8a20b55417b0aa44f0a
  | 5, 0 => 0xffd602a3fcd2f710f4b969f8d8975de4d7d031aab6f0ee3aaf0580eda01207f99e6292149e062bfb9cd0ee7797bdcb9693e4843993ad31c08d0ddba6830e820e7fcd688c7f5c948961d5cc924edb23424dc077664cf94b2c2ce37dfb2a1ca8672939789228dd12791ebb6ab717e4c2241101ff880ce6e5180b55417b08d64b42
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x271580401ec6a60049c450a0a3080e1600053a0055be2121d46
  | 5, 0 => 0x39045280801004521c801904410882280e700842
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_150 roots_150 4 s ws hint
  | 1 => checkCutEntry dom_294 roots_294 4 s ws hint
  | 2 => checkCutEntry dom_321 roots_321 5 s ws hint
  | 3 => checkCutEntry dom_359 roots_359 6 s ws hint
  | 4 => checkCutEntry dom_363 roots_363 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_367 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_150 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_294 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_321 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_359 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_363 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_367 goalM u ys) : RunD dom_367 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_367 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 z4_24)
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
def RootG (s : Nat) := ((roots_367.map (· &&& dom_367)).sublists.all
  (rootCheck dom_367 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_367 roots_367 goal_367 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_367

theorem low_367 : Lower dom_367 roots_367 goal_367 7 := S_367.noCircuit

def dom_368 : Nat := 0x3333333333333333
def goal_368 : Nat := 0x2033203320112033
def roots_368 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_368 : Lower dom_368 roots_368 goal_368 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333000033330000, 1, 17)] (by decide +kernel) (by decide +kernel) low_367

def dom_422 : Nat := 0xf0f0f0f0f0f0f0f
def goal_422 : Nat := 0x3000300010003
def roots_422 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_422 : Lower dom_422 roots_422 goal_422 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 16, 17)] (by decide +kernel) (by decide +kernel) low_175

def dom_464 : Nat := 0xf000f000f000f0
def goal_464 : Nat := 0xb000b000900030
def roots_464 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_464 : Lower dom_464 roots_464 goal_464 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 20, 21)] (by decide +kernel) (by decide +kernel) low_213

def dom_476 : Nat := 0xf00000
def goal_476 : Nat := 0x900000
def roots_476 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc]
namespace S_476
def pairsG : List (Nat × Nat) := [(21, 23), (22, 23), (22, 20), (21, 20)]
def r1sG : List Nat := [0x15, 0x16, 0x16, 0x15]
def r2sG : List Nat := [0x17, 0x17, 0x14, 0x14]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x151515141414, 0x161616141414]
def goalM : Nat := goal_476 &&& dom_476
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xebc80ed7b55b3f1c0ceb33c0
  | 3, 0 => 0xebc80ed7b540037b0ceb33c0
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
  | 0 => 0xc00000a00000500000300000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_476 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_476 == dom_476) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_476 goalM u ys) : RunD dom_476 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_476 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_477 : Nat := 0xf0000000f00000
def goal_477 : Nat := 0xb0000000900000
def roots_477 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
theorem low_477 : Lower dom_477 roots_477 goal_477 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000000000, 21, 53)] (by decide +kernel) (by decide +kernel) low_476

def dom_482 : Nat := 0xf000f0
def goal_482 : Nat := 0x900030
def roots_482 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_482 : Lower dom_482 roots_482 goal_482 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a0, 20, 21)] (by decide +kernel) (by decide +kernel) low_212

def dom_485 : Nat := 0xf000f000f000f0
def goal_485 : Nat := 0xb000b000900030
def roots_485 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_485
def pairsG : List (Nat × Nat) := [(38, 39), (21, 53), (7, 39), (21, 23), (22, 23), (54, 55), (7, 23), (54, 52), (6, 4), (21, 5), (38, 36), (7, 5), (22, 20), (21, 20), (6, 39), (22, 55), (6, 23), (38, 55), (21, 55), (7, 55), (38, 52), (21, 52), (54, 39), (22, 52), (54, 53), (54, 23), (6, 5), (38, 37), (21, 37), (6, 36), (6, 20), (7, 37), (7, 4), (22, 4), (21, 4), (38, 4), (54, 36), (54, 20), (6, 55), (22, 39), (7, 53), (21, 39), (6, 52), (38, 53), (22, 53), (38, 23), (6, 37), (38, 5), (21, 36), (7, 20), (22, 36), (22, 5), (54, 37), (7, 36), (38, 20), (54, 4), (6, 53), (7, 52), (22, 37), (54, 5)]
def r1sG : List Nat := [0x26, 0x15, 0x7, 0x15, 0x16, 0x36, 0x7, 0x36, 0x6, 0x15, 0x26, 0x7, 0x16, 0x15, 0x6, 0x16, 0x6, 0x26, 0x15, 0x7, 0x26, 0x15, 0x36, 0x16, 0x36, 0x36, 0x6, 0x26, 0x15, 0x6, 0x6, 0x7, 0x7, 0x16, 0x15, 0x26, 0x36, 0x36, 0x6, 0x16, 0x7, 0x15, 0x6, 0x26, 0x16, 0x26, 0x6, 0x26, 0x15, 0x7, 0x16, 0x16, 0x36, 0x7, 0x26, 0x36, 0x6, 0x7, 0x16, 0x36]
def r2sG : List Nat := [0x27, 0x35, 0x27, 0x17, 0x17, 0x37, 0x17, 0x34, 0x4, 0x5, 0x24, 0x5, 0x14, 0x14, 0x27, 0x37, 0x17, 0x37, 0x37, 0x37, 0x34, 0x34, 0x27, 0x34, 0x35, 0x17, 0x5, 0x25, 0x25, 0x24, 0x14, 0x25, 0x4, 0x4, 0x4, 0x4, 0x24, 0x14, 0x37, 0x27, 0x35, 0x27, 0x34, 0x35, 0x35, 0x17, 0x25, 0x5, 0x24, 0x14, 0x24, 0x5, 0x25, 0x24, 0x14, 0x4, 0x35, 0x34, 0x25, 0x5]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x60606040404, 0x70707040404, 0x151515040404]
def goalM : Nat := goal_485 &&& dom_485
def NN : Nat → Nat
  | 3 => 3
  | 4 => 22
  | 5 => 20
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xad679ab55982b0040c016539
  | 4, 0 => 0xd7433a83c7fccf0cc427cf6ebd526616bb3b1757adff67f6abc4526b961f85348d4cd18e8cfa951085ea96967e65dfbb753ed3e76f8b3ca35a459e7e4f432ec848fb03803139298c1f51ea981d908b781500ae8505adb065
  | 5, 0 => 0xfc266a3ae26eafdce23595cdd35af2b5d2e297add0a78222c9dd7675bf3cfb50a47821cb93be1338678eb2e162e5a4195b6ba7d55ac4a97946dc1c794273bb2f3593914624ef16081dd51663058a4c45
  | 6, 0 => 0xc95b51828c71e2980751df93
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 24
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x59ec302cc43929234
  | 4, 0 => 0xd48a448bd20493d474941494d59ed403d6637944147ad464ac5ed4a49ed4d65e54bc9e9493d2649148247b4c147a9214
  | 4, 1 => 0x894814c45e549c9e54934c4493d894929244
  | 5, 0 => 0x49ea4a03527952517b50b17b521504a25226a4f6a56516a48b28bda45945ee2ada517b56517b4ea093ca24945ea4aca2f2917328bcab27b5225
  | 5, 1 => 0x45e50a02516910127b4c927b5465
  | 6, 0 => 0x2517952517b52a0945ed4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000c000c0c0000000c00000a000a000a000a0a000a000a00000a000a000000000a0000000a000008000800080008080000000800000700070007000705000f0005000f05000500050005030003000300030100030001000300000f0000000f000000000f000f000000000a000a0
  | 1 => 0xf000f000f00000f000f000c000c0f000f000c00000f000f000a00000f000f000800080f000f000800000f000f0005000f0f000f0000000f0f000f000000000f0000000f00000e000c000e000c0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffefdfbefdbddf5c9c10b203c090b02230305902c2a4e00102041024220a00000000000000000102041024220a222010180080844000000000000000dddfefe7ff7f7bbffefdfbefdbddf5ddcfcfa6fd3d5b100102041024220a000000000000000362ed49ec1b4d4572f57c7f4adfb5e2230305902c2a4e
  | 1 => 0xcddbabe1bf6b6bbffefdfbefdbddf5cdcb8ba0bd294b18d1aa3c1b7626abaf2a9398b5a0ce58d0a8380b5204a1ffefdfbefdbddf5bf2ed79ef5b4de58d0a8380b5204a1c9d12b613e4b2bafffffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x22c0024fc07d0002040020f8078d18fbc09f4fca7f5107bc09b4fc07f5105bc0994ec0271003940030f807a00022c0024fc07d0002040020f8078fffdd3ffdb03f82effc6bffcf07f852e7043f60b03580fffdd3ffdb03f82effc43ffcb03f80cbdc29fbc404f058caa02f46013b58808a00006010a58
  | 1 => 0x7777ff0fbfff4ff7357fd0bbffc4ff7357fd0bbffc4ff7357fd0bbffc4ff7357fd0bbffc4ff7357fd0bbffc4fffffdffffdfeffa7fbddfdfbdfecfa77355fd0b9fec4a73423d6043bfb0fa1003bc0034fc07f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840400a100002040c008101001840c0061020018404006100000840c0021020008404002100000000c0000020000004000000
  | 1 => 0x3808203c02080408d101012440000e101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
  | 3 => 4
  | 4 => 33
  | 5 => 44
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xeb7378b662e3238a31f68cd019a6aa61
  | 4, 0 => 0xe9bae07ce4045901e26eafdcd1be3387d0192f17c967d932c95b5182c6a2a804c6698df5c5aa30b0b3595042a47821cba46e4354a43f07bc95c642e292eac572920c8d79806a4940793addc570e3132b69c24d8d5ff1fa7a5b8719895a8c233e4d0d0c834cbffae53a1cf84b33c29a23215f28c11539c8940e9e10330751df9303729ada
  | 5, 0 => 0xffa78dbaf8773c7beb85d7bbe31b42d9d84cadbdd4542435c95b5182c82f1839c7ac1b3ec1b0ffa9b8917683a524b4c89dc7aeb19d93a3ec996235e695c642e28c71e298806a49407ae1fff67a9ae872771ca27e7282a6dd71a32a9c714f09cc70a5dac06561120b655468ae61ef45ce60ab59e65bcba47458a5c9da4e7b54873a1cf84b3a004db334cc0d5d33587bbb2a91fbe6276a83fa1ae645e716433bce14b45adc115effbc0e9e10330751df93
  | 6, 0 => 0x61ef45ce60ab59e6115effbc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xa5274
  | 4, 0 => 0xa6a508894883448e4304e788878aa86240825c827
  | 5, 0 => 0x10002380000184600c40008070000200c0000c001800601c0310041
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_213 roots_213 5 s ws hint
  | 1 => checkCutEntry dom_464 roots_464 6 s ws hint
  | 2 => checkCutEntry dom_477 roots_477 5 s ws hint
  | 3 => checkCutEntry dom_482 roots_482 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_485 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_213 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_464 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_477 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_482 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_485 goalM u ys) : RunD dom_485 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_485 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 0 = true)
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
def RootG (s : Nat) := ((roots_485.map (· &&& dom_485)).sublists.all
  (rootCheck dom_485 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_485 roots_485 goal_485 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_485

theorem low_485 : Lower dom_485 roots_485 goal_485 7 := S_485.noCircuit

def dom_486 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_486 : Nat := 0xa0b0a0b0a090a030
def roots_486 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_486 : Lower dom_486 roots_486 goal_486 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000, 4, 12)] (by decide +kernel) (by decide +kernel) low_485

def dom_512 : Nat := 0xff00ff00ff00ff
def goal_512 : Nat := 0xb300b300910033
def roots_512 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_512 : Lower dom_512 roots_512 goal_512 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 16, 17)] (by decide +kernel) (by decide +kernel) low_248

def dom_549 : Nat := 0xffff0000ffff
def goal_549 : Nat := 0xa0b30000a033
def roots_549 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_549 : Lower dom_549 roots_549 goal_549 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 12, 13)] (by decide +kernel) (by decide +kernel) low_256

def dom_559 : Nat := 0xffff0000ffff0000
def goal_559 : Nat := 0xa0b30000a0910000
def roots_559 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_559 : Lower dom_559 roots_559 goal_559 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 16, 18)] (by decide +kernel) (by decide +kernel) low_367

def dom_568 : Nat := 0xffffffff
def goal_568 : Nat := 0xa091a033
def roots_568 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_568 : Lower dom_568 roots_568 goal_568 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 12, 13)] (by decide +kernel) (by decide +kernel) low_268

def dom_572 : Nat := 0xffffffffffffffff
def goal_572 : Nat := 0xa0b3a0b3a091a033
def roots_572 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_572
def pairsG : List (Nat × Nat) := [(11, 15), (28, 29), (51, 55), (59, 63), (38, 39), (43, 47), (30, 31), (21, 53), (44, 45), (19, 23), (25, 29), (57, 61), (7, 39), (62, 63), (7, 15), (12, 13), (35, 39), (21, 23), (27, 31), (22, 23), (54, 55), (7, 23), (60, 61), (14, 15), (46, 47), (17, 49), (9, 13), (41, 45), (21, 29), (57, 49), (28, 20), (54, 52), (9, 1), (17, 1), (2, 0), (34, 32), (44, 36), (6, 4), (3, 1), (35, 33), (24, 16), (56, 48), (12, 4), (21, 5), (38, 36), (17, 16), (41, 33), (18, 16), (50, 48), (7, 5), (51, 49), (60, 52), (22, 20), (8, 0), (40, 32), (21, 20), (12, 29), (58, 63), (35, 55), (3, 15), (17, 23), (9, 45), (6, 39), (8, 13), (21, 61), (11, 47), (12, 15), (44, 47), (51, 63), (18, 23), (50, 55), (43, 63), (7, 31), (9, 15), (3, 23), (27, 63), (60, 63), (35, 47), (22, 31), (14, 31), (56, 61), (10, 15), (42, 47), (9, 29), (41, 61), (21, 31), (12, 45), (19, 55), (17, 29), (41, 47), (28, 31), (54, 63), (25, 61), (22, 55), (46, 63), (24, 29), (6, 23), (30, 63), (38, 55), (19, 31), (7, 47), (34, 39), (11, 31), (21, 55), (26, 31), (44, 61), (17, 53), (14, 47), (40, 45), (25, 31), (57, 63), (7, 55), (6, 15), (38, 47), (28, 61), (3, 39), (12, 20), (35, 37), (3, 33), (2, 1), (9, 5), (38, 52), (17, 5), (27, 15), (41, 13), (62, 61), (34, 36), (59, 55)]
def r1sG : List Nat := [0xb, 0x1c, 0x33, 0x3b, 0x26, 0x2b, 0x1e, 0x15, 0x2c, 0x13, 0x19, 0x39, 0x7, 0x3e, 0x7, 0xc, 0x23, 0x15, 0x1b, 0x16, 0x36, 0x7, 0x3c, 0xe, 0x2e, 0x11, 0x9, 0x29, 0x15, 0x39, 0x1c, 0x36, 0x9, 0x11, 0x2, 0x22, 0x2c, 0x6, 0x3, 0x23, 0x18, 0x38, 0xc, 0x15, 0x26, 0x11, 0x29, 0x12, 0x32, 0x7, 0x33, 0x3c, 0x16, 0x8, 0x28, 0x15, 0xc, 0x3a, 0x23, 0x3, 0x11, 0x9, 0x6, 0x8, 0x15, 0xb, 0xc, 0x2c, 0x33, 0x12, 0x32, 0x2b, 0x7, 0x9, 0x3, 0x1b, 0x3c, 0x23, 0x16, 0xe, 0x38, 0xa, 0x2a, 0x9, 0x29, 0x15, 0xc, 0x13, 0x11, 0x29, 0x1c, 0x36, 0x19, 0x16, 0x2e, 0x18, 0x6, 0x1e, 0x26, 0x13, 0x7, 0x22, 0xb, 0x15, 0x1a, 0x2c, 0x11, 0xe, 0x28, 0x19, 0x39, 0x7, 0x6, 0x26, 0x1c, 0x3, 0xc, 0x23, 0x3, 0x2, 0x9, 0x26, 0x11, 0x1b, 0x29, 0x3e, 0x22, 0x3b]
def r2sG : List Nat := [0xf, 0x1d, 0x37, 0x3f, 0x27, 0x2f, 0x1f, 0x35, 0x2d, 0x17, 0x1d, 0x3d, 0x27, 0x3f, 0xf, 0xd, 0x27, 0x17, 0x1f, 0x17, 0x37, 0x17, 0x3d, 0xf, 0x2f, 0x31, 0xd, 0x2d, 0x1d, 0x31, 0x14, 0x34, 0x1, 0x1, 0x0, 0x20, 0x24, 0x4, 0x1, 0x21, 0x10, 0x30, 0x4, 0x5, 0x24, 0x10, 0x21, 0x10, 0x30, 0x5, 0x31, 0x34, 0x14, 0x0, 0x20, 0x14, 0x1d, 0x3f, 0x37, 0xf, 0x17, 0x2d, 0x27, 0xd, 0x3d, 0x2f, 0xf, 0x2f, 0x3f, 0x17, 0x37, 0x3f, 0x1f, 0xf, 0x17, 0x3f, 0x3f, 0x2f, 0x1f, 0x1f, 0x3d, 0xf, 0x2f, 0x1d, 0x3d, 0x1f, 0x2d, 0x37, 0x1d, 0x2f, 0x1f, 0x3f, 0x3d, 0x37, 0x3f, 0x1d, 0x17, 0x3f, 0x37, 0x1f, 0x2f, 0x27, 0x1f, 0x37, 0x1f, 0x3d, 0x35, 0x2f, 0x2d, 0x1f, 0x3f, 0x37, 0xf, 0x2f, 0x3d, 0x27, 0x14, 0x25, 0x21, 0x1, 0x5, 0x34, 0x5, 0xf, 0xd, 0x3d, 0x24, 0x37]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x30303000000, 0x60606000000]
def goalM : Nat := goal_572 &&& dom_572
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 33
  | 7 => 26
  | 8 => 26
  | 9 => 7
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x35478d38
  | 5, 0 => 0xf430d6e62e7159c7
  | 6, 0 => 0xffed9a8af524d58ef478fda7ed2150fae7b445c4e2fee1fbd0f490dec804e1d0b25fee6ba8da090b9ade55429ac32da17b3832d67ac5db0d752cf13774297a2b6baeec0064a033555be8f0e85a4f42775738c89656b1c8ce47af81c0445019af3d6089e839c1173932fc7e7c30f3712a2feffa1e2bedc5d11fe8d88b1218d58e0efd143c
  | 7, 0 => 0xd1aafba8cb6cc003c8f8b2c0b7a3874fb4bbb986a67683649f67cab9827719247e7ba7e06b51a55e689eda7664a6682a623567bb5d5aa9fa5b2e4aac50cbda8247b5b6953c2cf4da34824e4b30f8fd812b08aee725fb5ca01082e40b0e5684bd0e3d328905640497
  | 8, 0 => 0xfdf4a2a0f9fc3054f08412d6e45de151ddb2f137d7cf11d9c9d81675c7abb727c083ac48bd4946fdb7aa7e56a3ac4ce7a392fab3836a9b7e7391a1515e4e7aea58bcfd23572b3dcc51bfab724d2885243bcc4b8e34bd92e330c2219f21f40ce01ae55435147be17a
  | 9, 0 => 0xee12c54dd43a869fb749d50ab03b1c5f8ff96af65d017f5155d97472
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 52
  | 9 => 46
  | 10 => 40
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x81a4074
  | 5, 0 => 0x9a06911d582c91025
  | 6, 0 => 0x612447102679844f24768d84491c4661628910366584911c3661644910266112c910367982891c4665859124367112471436960698447696061228764911c51036799611247695849138765912451036
  | 6, 1 => 0x79124714466113491c4661124710369604911c5695e60a247696461244769584911c167de61124768184913c766113091c3695e4491c567182891c367584491c36698447103661228710367184491c26
  | 6, 2 => 0x9636112476
  | 7, 0 => 0x1e61124711807de61244767185934490dc095859244160258184911da5818592441701f798591259c616491203779c61244705de718592440779859549111e279c616491779859244405e07984911c470257984491d9e7185912487
  | 7, 1 => 0x7185d64910de181c616491779c6d84911ddf798594491779c61649119c07184491c360184911c40d80616449103685e71859125e58185954917
  | 8, 0 => 0x1e7185924487020798592444700095e616449681e718593491879c617593491801e71b61649170007184911c3685e718593491881e71b616491801e7185d649170007185912436000616491103602179c616491700079c61124760007984911c4601c6164d24437
  | 8, 1 => 0x79859124460007de6164916000960616491601e718595491701e718593449781e718595491801e718592441702079c612447700095e612447681e7185924418
  | 9, 0 => 0x718592443601e7184911d8079c616449601e616491119e718593491781e71859245c095e6164916
  | 10, 0 => 0x79c6164916
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaaaaaaaaaa0000aaaaaaaa88888888aaaaaaaa00000000aaaa0000aaaa0000a0a0a0a0a0a0a0a0555555555555555533333333333333330f0fffff0f0fffff0f0f0f0f0f0f0f0f030333330303333300ff00ff00ff00ff0000ffff0000ffff00000000ffffffff00000000aaaaaaaa0000000033333333000000000f0fffff
  | 1 => 0xffffffff0000ffffffffffff00000000ffffff00ffffff00ffff0000ffff0000ffff0000cccc0000ffccffccffccffccff00ffffff00ffffff00ff00ff00ff00fcfcccccfcfcccccf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f00000f0f0f0f00000f0f00000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00
  | 2 => 0xffffffffffffff00ffffffffffff0000ffffffffffccffccffffffffff00ff00fffffffffcfcccccfffffffff0f00000ffffffffcccccccc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9c20648813b02891148468823a070eac9868c05802902d920c0640c028255a2d9020400002102090040440802801082c8c00648811a008111084280232060e8c0000809000200101008208001022508062971b27ec47d06cc379973cc1d8a152151476809779120db1e86f137e428d82dffbff7dd3dfaffeff67f7ff2fa5df3ddde87568939f2ef2be65e3cf2e050e2d151076009359020cb16067132e008d0046eb84bd29a065715c97b8ee923b529453fb9a75425ea78eed6254fd0da1d1310dddaddbb5eacf27f9b2ad6756aed6c30d48a4d811a80f0338822843162656810514248095680205b1a02d03560284820dd9ad5991ca8f26f922a56706a4d601
  | 1 => 0xf3fbda754a5fb7deef6f56fdadf1f93df22252244a1530d8064d5298a951293cbd147fcaffffdaffb3fdef13ffdeafefac04658abda15871129dab02f25e2ecea800410a28815870021d8200a05c2a4cfbfffb7ffedffffeef7fd7fdedfdff7ffbfffb77d65fbf8eef6a57fd6de5fd7bb9147b42d65f9a8ea36847116dc4ad6beaef89ff6ca6fdf34e9f98ecd1ff72ff22178a976c60d10d419a1c30d1faf1d222038a176800d108401a103081f8715022138a154840910c410a143081f0f110200400822c20500100980800d05a20c2eaeb897f6886edf24e1790ec81bd727d9d68e4d813b82f933c8668c33e275ead9d2064c813b82a93348468833e070ead
  | 2 => 0xff367feefffffaffb7fdff9bffdfaffffe2677aeffb578f916ddfb9afb5f2ffefbfffb7ffedffffeef7fd7fdedfdff7ffb367b66de5fbadea76d5799edd5ad7ffaefdbff6eb7fdfb4edfdafcf9ff7bfff22652a66e3570d906dd5a98f95b29fefaebdb7f6a97fdfa4e5fd2fca9fd7b7d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa06efffffffdfdfb770440803b7f3ffea86fffff7ef7ffff7e0440802bff7bfda06edeb67ad538db660440802b5139bca004e7cffdb9ddf117040000327e2ecebd2fffffffffffffff0208001dffffff421000000000000000f9b73cc000000077f4160091590001a1fffffffe408d825deb18300246220ee867ffff2f81d13100c00000000000000065e3cf2200000055e0100000400000a067ffff2e008100c7f884a52080046054ffffffe23b12945deb18300246220ee8625cff0d81d1311d912149852ac72499b2ad6754aec6431d812149852ac7249902084314aec643159000008108000081b2ad67540084021d810000000202048822ad670480c001
  | 1 => 0xffefdeb67ad73adfee6f5effafd1f9bde26edeb67ad538db664d5298ab5139bcba17ffdfffffffffbf9da300fffeefefa214e7cffdb9ddf1179da300f27e2ecea204e7cf7cb1ddf1160d0200a27e2accb80ffbffffffffffff0000001dffff7f7def7b7adf7ffb9feb625cff1dc5fd7b38077b5adf7ffb9fab0000001dc4ed6baa1fefffffbfffff5f980000d1ff7effff3fffffffffffffff9a1c30ddffffffea2fffff7ef7ffff7e08101089ff7bfdff2fdeb67ad73adfee0a1c308dd1f9bda214e7cffdb9ddf117980000d07e2ece880be9ff6ea6fffe5e00000001bf727dbdefffffffffffffff0648c33fffffffb86fffffffffffffff0440803fffffff
  | 2 => 0xfa7fffffffffffffffddf398ffffffffe27efffffffdfdfb77ddf398fb7f3ffefa6fffffffffffffff4d5298bffffffffa6ffffefffffbdfef4d5298bfd5fdffea7fffffffffffff7fdd5298fbff7fffe27efffffffdfdfb77dd5298fb7f3ffeea6fffff7ef7ffff7e4d5298abff7bfd
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x308380000018414000000c208000000610200000030808000001840000000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x908380000048414000002420800000121020000009080800000484000000022200000000e105000000708200000038408000001c200000000a10800000050838000002841400000142020000006108
  | 2 => 0x288838000014441400000a2208000005110100000280840000014040800000a0202000004d104000002608100000130400000009220e0000049101000002408400000120404000002c2020000012108
  | 3 => 0xc0110000002130800000022a202000011410100000688828000034441000001a220400000d110000000680810000025440400001282020000091107000004808400000240404000011820a0000055101
  | 4 => 0x14071028000a018820000500c40e000280620500014031008000645480400031a2404000188c2050000c0b10080006048820000302440a00018122020000c0910080006044800000301c40a000180e202
  | 5 => 0x24071000001202881c000900c40e0004806204000240310000012008800000702240000038062040001c031000000e008800000522a40200028d1205000140b1008000a048820000502440a0002812201
  | 6 => 0xa24810080051038814002881440e001440a2050002c461028001614481c000b0a240a000584c2000002c0910080016044800000a898400000488c205000242610000012038814000901c408000480e202
  | 7 => 0x1a203102800d1018810006880c4000034402200001308a90080098144804004c0244020025051205000b28a10080059250804002c82c4020015515201000aa4a10080055230814002a02240000144d1205
  | 8 => 0x2304a90080118124804008c02c402004600a2010022a4810080115230814008a898400004540e2050022a0710200115038808008a81c4000035051205001a808900000d114481000688244040034411200
  | 9 => 0xae8a005180d7412250c06380b0146031c058063018c81c05182c640e018c16320700c60519038063008c81c0118017416454c0434289a260a1a044d1300002b2281008015912080400ac8244020056406201
  | 10 => 0x15d46048301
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 39 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 39 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 39 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 39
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
  | 6 => 83
  | 7 => 703
  | 8 => 339
  | 9 => 43
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xbdbad0b6b8d0bccbb21cc75fab14303bab066859a8e7d0eda392fab3a18585cca0ca1f219ea518559ba30db99a1755ba9494550e92bfa90d922cc821900068d38cbcfb738a0a7d3c86f1e07383f5f05a8207cc887e0f5a3c7d861b8c77a3a37974973cbe74297d7769904ec963addcde5cfbabbb5c7b464558bcfd235738cbe25692b2ba5656d02b4eaeccbc4c826d6e43310ed242c4b8fd3bcc4b8e3a6b8ea83968179c39661e9637d4978e365a458e363c6a1934bd92e3331fd078321c596c2866bf5627a6249b26eca9df21f40ce01f33aa851cd227741c7766071ae55435196993f914afe4ff0b7baf790a53556809fbf84a098eb720094c34f102c67e1c
  | 6, 1 => 0xffe175dfff91554bfdf4a2a0fc05c2cef9fc3054f12c6342f08412d6f0808b5bef959e75ef0e2439e9e0a512e928deaedbda72e4d9ae1396d43bb1add38fd9c6cc382d19c083ac48bfdf7576
  | 7, 0 => 0x165bdebe161b607615aaf6f515653d681425b19a13fda56313a474e1136e95611357233a1288b04611c64d481194d57e113afeb7108dfb00108cbea2101cf310101ba3370fb89c5c0f4449ac0f0185af0ef2837c0ed4fd100e41de8b0e2f6aa70de050250c95bc360c3025590befff770b2d9dd90b2284d00afaa66d0ae4e73e0a82b96109f677e309a86bcf097f45a1097f4255095537f908e3b3580895d519084c0a8e0837b30d0835910107f8a01807c6446507983db6076bbb26073325e006d1977a06d133fa0694c2350687481d0618503a05ab6a770583d1110511794804d064d10464947102463e4701dfe0b3010b81900104b42a008d7bba002ec6ea
  | 7, 1 => 0x3018f5cb2ff39f242f9ebac62f8670182f6d1de42ef12fa72e8223a12e1f778a2dd5e4112d7eac952d0c54cc2c60eef42c35d6762b3290202ae3339f2ad101ba29ea1d3829517290289b6973282ec36b2815713726c958ff255630fd2529f37d24d8560c24a2f727245dbecd23efb98522edaba222b12ef0227289a02254b62c2212c39d21ea34962177dccd21677a512116a4f6202b40b220277b751ff747391ff56ef21e9a33da1dfc33251df565bf1d0b47481d030f481c9476741c47a89d1c0377111b2ad9a91adb9ef91a5aa7f61972931919570811191c8807179c9ef117919cb6176707ad16ed2f0316c4ecbb16a7a1ad168319a41682538b167f29bb
  | 7, 2 => 0x486b9cc5485d290d47dc3ca4479d057f46da15bd46b0993045bd00e6459ded534566e491450622cc44efaef644732a794430796e43cb7e794384a18742f9159c41c48e9a41a79db341905702413b6545409d73883f0375323ef2c9303ed8ed253eae537e3e6d10033e3d99173e2fd1353e2a98cc3d71fd593d1bf2473cd921923b6671ed3b5cfef23b22fa393a6372fa39c2e4c23971aacd39385a3238c4dd7b3899c69c387cf532384c711c371be02136db4df6363c6a193620a0303578c84e34b3dda73464faff3457b942344e46473413a16833da108a33b8069c33102a5c329dd29332176792318eb2df316e3c87314d692030f8d5e330341d6c303247ff
  | 7, 3 => 0x61c7627360bc300e609ba7105f8feac15f6459b65eb7656b5d13824f5d017f515c8704475b6d297d5b2e811c5b26af105af64afc5aef23a75ab8a9c85a96d7c959bb8990595bb8d45814ae2d57f655b75789f01b5774b73156f6b15b565e118d55d9747255ca845455b239a6553eb09b5431b23f53e76061539e25065385da58536bd2a9535d66b7531098e052d27e1452b64cc852368d0151d54e51511522fd5047ce894ffee2eb4f0819274ef1c5a04ee29ddf4e5a8cf94e2ff7f04de987784d7e93dd4d5415874d24cf014d20604a4d09a7604ca773e14c7614214c5dcf794c36255b4c2e2dab4c1021324c07482c4b4480574ab382c34a97a0934a07ce47
  | 7, 4 => 0x7c42909f7b43b31d7b2021bf7a5716df79837ee179717365789e7b0c786dfc59785ddb127854aa2577f91bf4776cef35770af8d176e2cb0276d0c1e3765f42f5765ea49375a6ff4a749f89047480d24772a62222722f62307225ef3571fe46de71ebea7c71a80441711be71e70e3dc69705c843e703804826f9230596f43ea976f03dbc06d6cbf2a6d025b646cd4c4926c6b07056b9ca6a46ad97ffd6a38ec4f69bc6b2669904ec9698d146868ff83c268e057d568badc8d68832f496803f4df672e5981667312616658320f664a590865854d72656bfb3e655c4e5a6438425e6430b85d62fec6b962fa256762f4f55762adb27b628c736e6272417f622d0e09
  | 7, 5 => 0x95455bba954362b494e71d759492ddb293d7cc4393d352ba93a98caf938b73e2934ff48a92fb6e899297b0df92646ea391ecb7d991b813ea91903a9990bc969c9061903f8ff96af68ff3586c8f02fc3d8ed0cc8d8e3d634f8e29d7d78d8425078d6fa4d48c82e1ee8c6c2dc88c0b0fa78bf9d5ff8bd6858c8bb117008ac1d3288a7a9db889cec5d18999b324898804718952d794894e9e1a8869664f8833b00887c248c386822b6c85d653858574e5528463ec6383b31a7d839abc238394a9d48236f38f8128f3f380dc035b803070bd80231ba0802195a67f6c93bd7f2619507f1dbf9e7e9642097e8b9be07e7ea6d87d291a647d0a0dee7c9f7e7c7c85f129
  | 7, 6 => 0xa944cd73a8d770e7a86f31f2a862bd1da7ff01ada76e9db8a76b4f4da7352dc1a6bf7766a6bea662a697cd48a636e1dca6365dcfa574db23a524619da4fdeaeca4f94880a3f3a3ffa3b74bbea2d8c486a241a4fda22a221fa21667e8a1549df8a101dc92a0b4955ca0855b69a05ceacca01eb4169fe0fc489f9d3cf39f8bf1c29ea1fd1b9e99c5e79e276e1e9de74f559dccb4f09d76ddb19d70dda59c6d66999c14133a9c0945a09bfb0ed09b7eb5c19b6c59759b0132a19ae20b659adfce409ab8455a9a8eb4af9a8d7d6a99ad2ed59941b916990ffb6b98f5fe4c98c6cc95981c464697f0ba0897ba4e499715297c9677bd2a9648d2c695d69c05955cb4e8
  | 7, 7 => 0xbdbc8780bd78731bbd569d44bd481cb7bd055fc0bc9c44d0bc878051bc427209bc1d1430bc138905bbd530dfbb887e76ba2307cfb9f6f76eb99bfd76b95c1f28b91f90c3b8db78a7b8ad38fab7d2bcfab7a8f6efb749d50ab63e8ff7b6213c1eb5e1844eb5902909b5449823b53ea0b5b3f4dcd0b3686ebfb313de72b2f1f352b27ab3a1b275c1e6b274a0a9b25d1361b23ccd8fb2341449b227ef9eb20248e0b1d7cf0ab1ce7d6cb1838f47b165918ab1514e89b12db808b03b1c5fafd5efccaedd696eae7a07f8ae49084eadce3011adcd7a96ada685f3ad649c78ac125034ac08012bab7b52adaa05ad29aa00588ba9d5084aa9744f92a95ae657a9536d8d
  | 7, 8 => 0xd55b9081d4f739cdd4e60e6fd43a869fd2b65212d28c47b6d22f524ad21ac315d1cce4d6d1bac628d16ca0bed1566dadd0b4fbead0a706fad0818bb2d008a737d00843b7cfc156d2cf635938cee27a34cebddfc6ce39c186ce07748ecd742e72cd6d5593cd52d7cdcc1034ebcbe37303cbb00db8cb7f1c4fcb7d8f0bcb7d4e04cb349801cabe2c2bca546425c9fc16e0c9f3d846c98e1198c9791836c93615f1c85246a6c825829cc7b58e37c72a8082c6493954c5fb65fac5a4d914c545c248c45b15b3c3fc10f4c39e49b8c3101f35c298176dc1ff52e4c1ee9c81c1c8d20ec190a127c18ac36bc171ea6ac1438dfbc124aa0ac0a7fd53bfcda32bbe3fe853
  | 7, 9 => 0xec0790f8ebac9855eba52384eb7e1f2aeb5b58f9eb222eefead47602eaa78c21ea4107f8ea289e1be9e08265e99c6404e93d90ece8cb3923e8bab8e2e881f5cbe77e2438e773e2dce72b167be6e489dbe626c786e5f2c308e5b41e25e542f83be5423ef7e4a63fcce4966ad9e46f7636e37b5bc5e2f8d20fe2d0f16ee29557f5e1edd638e1d83598e1560784e114a939e00dbdb6dfec86acdfb96348df382235de9ce5a9de4dbcd2de49630fdc8e32f7db3dab48d9f61155d9ec9e5ad9e0ee8ed9b44a16d9ae803cd98f9349d902a855d8ed43cdd8c5b32fd8c1f39fd88a9c10d886d6fcd7e73de9d7c3a15ed76b5498d74538fcd73f0427d654e205d60e4952
  | 7, 10 => 0xffff0634ffb3f673ff86098aff84fbfeff3d1588ff18459ffed227d0febf958ffe971ab2fe7e7e7afe554becfe24198cfdeaed64fda54c19fc8bca0cfbb3721efb3e6e67fb2e4632f9f5fb7ff9611aa0f9554771f92dd199f903a508f848f742f82e5cddf821a1bdf81934f8f7f28f48f7d4e514f6b5bc52f696936ef66671a5f6436489f5e05daef517e2e5f4d7ef7ef4a423e9f4081177f3eb797df367d1f7f3148182f29b222af25261f5f21bf636f20fcb3bf1ef030ff1d10e6ff165d328f13eb912f0e2d86af0aa7ab3f0a863e1f04f03a7efa703a7efa50aa1ee12c54dee09f4d8edf34286ed6d60dced0fcc39ecf958ccec786dd0ec20b13c
  | 8, 0 => 0x32c6a5cf3263f9b831c32ec331b30d7c315f0dca3150d6fa3138d49f30d47deb30797d6f2f1583e82ee5f83b2c9d909e2b9e9af02b5379482a9b23e4295172902900b4f728a5bcb427ed790926e602c326c74c06250036df24f1d90e2209c14921d8aa181fbe639e1f96edc61eda7fdc1eb180c41dbf2e791c7f660e1c02e4e51bd38e2718b98c2017b274fd179ba568167ebc1d14c25be7147387c814445611140ddc3213ec0a3311f546a6111d5c610ecd7e060de1f81f0db3a33c0d359d660cda57470cc838990c5bdf350b8bbf6b0b15b62809efeca509d69a7107852a5a075d3abb07540f0805b24c6804e56c620499b2c101c0cf2f00f26ece002f4827
  | 8, 1 => 0x63ff7f476371691462a89ff7620d6f8d61fe340660c081b7608a602b6014a9d06013f4555fecffb25bf8a09c5b8b47325ab5abb1574464ab56c7b2945619d07f55fdc57d555e780a53fb90b352652dd551d26b815169512f4ef1c5a04eb1e7524cfebf194cd3f7294c50a0f34b0d46544a93910d494aa4fa48be36e9479295b94789dc73472d973446d9577145d1eda14541e848452bb7f644aae8624433319843cfd0224323f83b42a809fe41a234a63fd89f2f3fd242ec3fc0243e3eca17bc3e0da1cd3d084ce73ce7d84a3cc117773c153f903b9517d93b8c25f93a7a29c73a4a87f93860df7e37fc88ca36aa6622360a5d8635db239333ac494933227d1a
  | 8, 2 => 0x8b9a7c8c8b992cb38b3625d88ac1d3288a2db7a8895dd9a18911bc2487a84624860042dd84fccbd184d2c17584613cd484135e9584013fe783b31a7d83490ab082fc9636824f20f6824ebd7681f4635f81a9d2f78128f3f3811ec7de80803b458077f719804dee4d7dd7bdf57dc3c7c37db0481d7c42909f7c3a52057bd48b577b7c8fb07a98c06579fc07f67922d59576abcfae7673e45e749a204b73e927a1739f2b39733d135672141cea71e3fb216f4bd97f6f36b6b86ee55b736d42739e6cc11cc26b58cb236b3d020a6af4746f69904ec9679e3ab867851a746722ad0067108e5265be9174655e0be1655be55d64bb1a686448c29f6438425e6414f72b
  | 8, 3 => 0xb9fc0058b8db3bf4b7acf0edb7794bf6b5f481dbb5e0fc76b41a71fab399a266b351fb4fb34b2de9b2d3f579b258d772b1cb75bdb19e29acb1838f47b0316723afebc5d8af8e44b8af359018adb8d1c0acf2671babb1a6e8aba7945fab7128a0aaea7c7eaabb0592a9ffad1da99d0106a96bd003a9536d8da8fc3611a8fa3d0ba8aceb64a889de48a7de7870a7787976a6ea9da8a690c6e1a64e8b36a4c9dd97a38532d1a1eb8460a0506e97a039bc459e34edaf9deb9d439da1d2b89cee05e09c26fc249bea8a5f9b0132a199ba5c9b9941b916979476b894dbd1b49492ddb29452b81d9242763791ffdd07909436918ed4acb68d8425078d2aad3e8c0b847c
  | 8, 4 => 0xeae0405beac36ef1eaa4dc92e9877a69e8f3ed30e8dba282e78c552be72b167be7125d9fe6918e0be576f742e4386609e33f4fa2e286305de27a972be25f6f8ae1f09bdde1b397a3e183f5d5e0b0bd65de7c5035de2570bcde139a83dd44ebefdc06615adae1e332dabcacbbda70651bda5beaf6d963f390d7c1c93cd6fd65ddd6a4388cd6363344d4593d5cd2c7c583d271ba71d23be8b1d0bc3a17cf7791e2cedaf033ce8e225ccd52d7cdca8c625dc9ad816cc972257ac90dcec6c8a2587dc74aa3c2c638f60bc5eaeea0c58557c3c40cc707c3d7ebcbc3753fb4c2d474bfc2621cf6c18ac36bc11b76cfc088584ac026c9e4be769f18baa031c9ba7a062e
  | 8, 5 => 0xff18459fff123350fc4e4806fbadfa39fba0a51cfab21684faa3a2ccf8037aa5f611f838f2084b3af1dccc71f071128bedacebaceda378b1ed71f1d3ed6973f8ecf3ebfdecc677f9ec9f0221
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1f56a71faeab44034e5f2c308c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430ba47a138b40748eeb158ad0fa4234630a0e187959437159c8f8b65ae8302b3d677cbd18269904ec962a89ff75df820a75b40b6ca4e31041e46d9577144efaef6448b58423f5575473ef2c9303e51fe3b3ddfa6723d084ce73ba45360358f846f2b694f54242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x5e61948194494a445d084e4e524e81494d874d4658986046829b0140826d539a969b6a6d999a479b989a865e9e6795949f7e984b949d97505d49106a97974949
  | 6, 1 => 0x9c4d4395919b7498a04e9552956d9a9746555c
  | 7, 0 => 0x3f4c020c02404c855b0c0f137d5a7660455f5c652f3f457d5a4f41682a085407628064885f5b635b54886183571439625f513f8a105e898a1d131d167f5a7f88
  | 7, 1 => 0x7f4516597c54515e605b511c0e51565b625556201013398970850f5672188a177f6572603a4583857e66545b3a4c0d561f8057396e3c62541c562f1c08936180
  | 7, 2 => 0x410d06701612415b441422886b7c68628854658007542c723a8239805c6c51373f3f0f44052557051010706145201d8e5f2f575784275b83842a272086455a6e
  | 7, 3 => 0x5a7d0c655f2f33304c417f1f6e415f59708f2f00058888693d1c665a6c390c427c1d5f89834044880c842d4a3f1c5f51702f5b025486827d5414921716852f45
  | 7, 4 => 0x8b788858686e1f594f7c10347e6b0645877c7f4d8a5b5b4f1f707d787d717c0c70723a034c570c484c013e17235a6927045a0c70597c4f438c1e707c4f040341
  | 7, 5 => 0x7d7f0f4708255f0d51467d5c5d6254804c321d20082000676b7d68136b62664b415687854f10137c3488855f10501f451650101c1c394c1d4f42392027703f62
  | 7, 6 => 0x48203e1c17804f1557794f710c177d7c2f130f071f490314644951800d34693e7f66693a14396c421c4f6c7d3a6727805a2b090073176245393a7f065a54026e
  | 7, 7 => 0x9303568a7c8904853d428569781c496c712778285b0b161062413341145b2d8537903e8014548d48137f533307021b515e4c163f564c7d6837003933855b6b43
  | 7, 8 => 0x86850311563f4f3e3f4e581a39237c564c88484d857c0d87374b85391f80570d0a571d0f567c2d564505415170853a8061826a7580597d3a70536d621c135666
  | 7, 9 => 0x62885a177f1384106483453963645d44800f4757573671512f4f5f5188872b567a2f3f4264205863855a403f467d7d5163724c6516714878867f7b13205f6378
  | 7, 10 => 0x5f77577e4e6f847035621717565a40055b5a5f0d292441175260392d493f5f5a4c5705540f3f00458689174100802f167c394f2f1d5741217f3f202d57391c
  | 8, 0 => 0x2e021912182e39382d190a173b12383a191e383b13040a273827041912073112261a38191b0e180e1a190931120d18181908040c2e2f0f1a19183831020e1502
  | 8, 1 => 0xc040b263312000a1512263126382f02071219042619392e1a00101e26081a083b072104201e1d1f0e0912191726071a311107181508023808021908391e0d08
  | 8, 2 => 0x160e150d3b09271918150a260a141709191512313113263807041c041d071538151e18090919262f16261509381e0e3307272e260102180910310e0726310f3b
  | 8, 3 => 0x2e0a1904260c2e2d3b1a3b0e3a0414151a2f0a193b09040e2d02121326160a0e1a12022e07380a2e38183b0a311a3b081e091f07082e15100202171a0a203909
  | 8, 4 => 0x808262e0219161c31043a091e071a3b09380826052e030905151c31082d313b07153b2e1e3a092e04150c31151c1a0a272e120e071e1f1a1e1d0a1e1a18262e
  | 8, 5 => 0x70e1e020218041838080e1d0a0a3107310202
  | 9, 0 => 0x8020405000504050500050407000505050200000005010200050008020005070005040000000000080507
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_249 roots_249 9 s ws hint
  | 1 => checkCutEntry dom_271 roots_271 10 s ws hint
  | 2 => checkCutEntry dom_368 roots_368 8 s ws hint
  | 3 => checkCutEntry dom_422 roots_422 6 s ws hint
  | 4 => checkCutEntry dom_486 roots_486 8 s ws hint
  | 5 => checkCutEntry dom_512 roots_512 9 s ws hint
  | 6 => checkCutEntry dom_549 roots_549 6 s ws hint
  | 7 => checkCutEntry dom_559 roots_559 8 s ws hint
  | 8 => checkCutEntry dom_568 roots_568 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_572 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_249 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_271 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_368 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_422 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_486 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_512 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_549 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_559 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_568 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_572 goalM u ys) : RunD dom_572 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_572 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 z6_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 7 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 0 = true)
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
def RootG (s : Nat) := ((roots_572.map (· &&& dom_572)).sublists.all
  (rootCheck dom_572 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_572 roots_572 goal_572 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_572

theorem low_572 : Lower dom_572 roots_572 goal_572 11 := S_572.noCircuit

def target (x : Fin 6 → Bool) : Bool := (11579775760253165619 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [9]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_572.testBit r.val = true →
    roots_572.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_572.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_572, Avail mask256 roots_572 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_572 hfan 0 roots_572 roots_572 rfl hsup0
  set out := (execN C.gates roots_572).getD C.output 0
  have hout : out &&& dom_572 = goal_572 &&& dom_572 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_572.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_572 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_572 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_572).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_572)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_572).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_572 &&& mask256 = dom_572 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_572 = goal_572 &&& dom_572 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_572, hd63, hout]
  have hncT : ¬ IsConst dom_572 goal_572 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_572 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_572 roots_572 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_572, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_572 roots_572 0 roots_572 from rfl) hwsD
  have hL := low_572 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126848__k11_aux

theorem PEqualNP.Outside.V_meta_126848__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579775760253165619 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11579775760253165619 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126848__k11_aux.upper, PEqualNP.Outside.V_meta_126848__k11_aux.lower⟩
