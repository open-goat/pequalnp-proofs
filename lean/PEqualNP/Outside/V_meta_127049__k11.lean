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
namespace PEqualNP.Outside.V_meta_127049__k11_aux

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

def dom_31 : Nat := 0x404040400000000
def goal_31 : Nat := 0x4040000000000
def roots_31 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_31
def pairsG : List (Nat × Nat) := [(34, 50), (34, 42), (58, 50), (58, 42)]
def r1sG : List Nat := [0x22, 0x22, 0x3a, 0x3a]
def r2sG : List Nat := [0x32, 0x2a, 0x32, 0x2a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3a3a3a2a2a2a, 0x3a3a3a323232]
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9d9761e32467c0261b3272d3
  | 3, 0 => 0x9d9761e32467c0261159174e
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe234b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000000000100010000000000002000200000000000040400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_31.map (· &&& dom_31)).sublists.all
  (rootCheck dom_31 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_31 roots_31 goal_31 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 4 := S_31.noCircuit

def dom_32 : Nat := 0x404040404040404
def goal_32 : Nat := 0x4040004040400
def roots_32 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_32 : Lower dom_32 roots_32 goal_32 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040400000000, 26, 58)] (by decide +kernel) (by decide +kernel) low_31

def dom_33 : Nat := 0x4444444444444444
def goal_33 : Nat := 0x44444044444400
def roots_33 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_33 : Lower dom_33 roots_33 goal_33 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 34, 38)] (by decide +kernel) (by decide +kernel) low_32

def dom_65 : Nat := 0x4444444400000000
def goal_65 : Nat := 0x44444000000000
def roots_65 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_65 : Lower dom_65 roots_65 goal_65 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_31

def dom_66 : Nat := 0x4444444444444444
def goal_66 : Nat := 0x44444044444400
def roots_66 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_66
def pairsG : List (Nat × Nat) := [(2, 10), (2, 18), (34, 50), (34, 42), (6, 22), (34, 38), (6, 14), (6, 38), (58, 50), (62, 30), (58, 42), (62, 54), (62, 46), (58, 26), (6, 30), (34, 54), (2, 50), (2, 14), (34, 46), (2, 38), (2, 42), (6, 46), (6, 54), (2, 22), (2, 26), (58, 54), (34, 18), (34, 10), (58, 46), (6, 10), (58, 30), (6, 18), (58, 18), (58, 10), (62, 26), (62, 22), (62, 14), (62, 50), (62, 42), (62, 38), (2, 46), (2, 54), (2, 30), (34, 14), (6, 26), (6, 50), (34, 26), (6, 42), (34, 22), (58, 14), (58, 38), (58, 22), (62, 18), (62, 10), (34, 30)]
def r1sG : List Nat := [0x2, 0x2, 0x22, 0x22, 0x6, 0x22, 0x6, 0x6, 0x3a, 0x3e, 0x3a, 0x3e, 0x3e, 0x3a, 0x6, 0x22, 0x2, 0x2, 0x22, 0x2, 0x2, 0x6, 0x6, 0x2, 0x2, 0x3a, 0x22, 0x22, 0x3a, 0x6, 0x3a, 0x6, 0x3a, 0x3a, 0x3e, 0x3e, 0x3e, 0x3e, 0x3e, 0x3e, 0x2, 0x2, 0x2, 0x22, 0x6, 0x6, 0x22, 0x6, 0x22, 0x3a, 0x3a, 0x3a, 0x3e, 0x3e, 0x22]
def r2sG : List Nat := [0xa, 0x12, 0x32, 0x2a, 0x16, 0x26, 0xe, 0x26, 0x32, 0x1e, 0x2a, 0x36, 0x2e, 0x1a, 0x1e, 0x36, 0x32, 0xe, 0x2e, 0x26, 0x2a, 0x2e, 0x36, 0x16, 0x1a, 0x36, 0x12, 0xa, 0x2e, 0xa, 0x1e, 0x12, 0x12, 0xa, 0x1a, 0x16, 0xe, 0x32, 0x2a, 0x26, 0x2e, 0x36, 0x1e, 0xe, 0x1a, 0x32, 0x1a, 0x2a, 0x16, 0xe, 0x26, 0x16, 0x12, 0xa, 0x1e]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x3a3a3a0a0a0a, 0x3e3e3e0a0a0a, 0x3e3e3e0e0e0e]
def goalM : Nat := goal_66 &&& dom_66
def NN : Nat → Nat
  | 3 => 14
  | 4 => 65
  | 5 => 40
  | 6 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf791bbfff17ee447e8069ed387ed73e085edab32856621ec7fc64c917ecd02de7294957e526583a53f0c6df13abd23b638295d1e0aead1b3
  | 4, 0 => 0xe4a425b4da8cfc49d2cb86a5cc4fc176b9bddcd8a9ec701da5326a18a4ac549d9d766b3c9b97045f926b0d5c91f52bf98f53763b87ed73e084a27604843bb9eb803468187977a6517294957e6f8d0da46ae8b42a639d6398633e2b3361c3580b5f1e58f25bcb4eae5a342f42583b481f558fd5c84de54cd14a7f87774a69d72446bd195542c5a1793f0c6df13d81f3483abe4d1032cc1f7430ea57442f56db722f30f5812980ffca28897af22765375c229deef7229d7efd2207ae3b208226891f2687db1d26bf2d1d0536d81c45dcf91bd8a56d14509cbc0e475b3b0c57937b0c0563be09cda97907644a68073d7bc7068d753d063605a802ea98a60260b4a0
  | 4, 1 => 0xf791bbff
  | 5, 0 => 0xdeeae29addbca1c3d9ae9778d14b1000cd99560bb8eaa9c4b7bb3a84a990e470a4332d03a27a15329cfa818196935a699636870e838a62b17e32f42d7977a6517931c75871e411bc5f1e58f25d89a31f5c72e69b528205054ff2befa4c2b6c824bc5433e460c7aae44241819337a96102f6c8bc52c81cc2f2b063bf82765375c268c8a36234c55fa2032e9be1874575a0e475b3b09cda97909102f73068d753d
  | 6, 0 => 0xd82e20d39d766b3c4bc5433e0ff34046
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8dc48dc482389e38dc60a378a18dc592381b28e470f379c28d2206371220e4711370a20e34863
  | 4, 0 => 0x85c612485e486479c4854a1c5124a1c48148dc48d4a27712485c4854a2238c485e7124a2770a4a1d7124a1a48647de712485e70a4a2070a4
  | 4, 1 => 0xa2238d4692180401c48837196124a12184499c6124a2471248dc6924a1c4834a1c489471a2804a1c4844a1c2894a257124a1c4884a1c2844
  | 4, 2 => 0x79c48e401e712301e70a371848a4a1c60a471210047184914a2268e4a214864712348479c48a4a212864a1e70a479c49149dc48049e37124
  | 4, 3 => 0xa0d2864a23712470c28049de712489e7124a0c2864a1c5d2471834a4a1c4d24a1c2ca4a5c484479c48f479c34a401c60a371848747185524
  | 4, 4 => 0x237123
  | 5, 0 => 0x2885c49289dc6925a1c48d116889c692501c692012885c48a5a277123540a1c484485e71235686923465a21712456889c48d50289dc490085e7124a1c68d2940a1a4864
  | 5, 1 => 0xa1c48e3140a1c48b4a2171b4940a1c30a401e712352885c6925a1c48c294001e7123a1e712356871244c5028852192885c490502879c492885c48e5a21712195c6923405
  | 5, 2 => 0xa1c48e356889c48c501c48c0100a1c34a4a1c552356871234a5a21712116871a6125
  | 6, 0 => 0x287123500a1c48c402885c492871a48d5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880080000000000110000001100000020202020202020200404040404040404080808080000000001100110011001100220020002200200004000444444444000800080008000800011110000111100000202222222220000040400000404000008080000000000000011111111100000002000000020000000044444444
  | 1 => 0x888880808080808111110100000000022220002222200024444000044440000888800000000000111011101110111022202220220022004440444000000000888080808880808111010100000000022200000222000004404440444004400880808088808080910011001100110022002200000000004400400044004000
  | 2 => 0x22222222000002024444444400000000888888808888888111111101111000022222220222022204444444044004400888888800000000111111001111110022222020222220204444404044440000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7c01fea4007e00f803fd4800fc018587e50302d684f4f035f9fa52f9e9006bc094a5907fc02b7ff03fc058005030206841ff00adffc0ff829e001b3f005f07fc02b7ff03fe0ff8056ffe07fc14f000d9f802f8290001809005907fc02b7ff03fe0a78006cfc01780b700a1fb40d3
  | 1 => 0x7d61ffe4c0ffa0f803fd4800fc03fa7ffafcfdf97be00ff52003f007c01fea4007e00fac3ffc981ff41f007fa9001f803e00ff52003f007d61ffe4c0ffa0f803fd4800fc01f007fa9001f807f48ff5e04bf2cfe9ffebf3f7e5ef803fd4800fc01f007fa9001f803e00ff52003f00
  | 2 => 0x3fa7ffafcfdf97ff48ff5e04bf2c7d61ffe4c0ffa0f803fd4800fc01f587ff9303fe83e00ff52003f007c01fea4007e00f803fd4800fc01f587ff9303fe83e00ff52003f00
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2002048200101501104018802787cc29776d7830f067ad11250f0140c000220a18748aa61b2626d8e9154c364c4db7b7c3fed8363572040430802020c9a2748e0f853a7dee2ff6c9332da080422810040901008000200811ed707fb609894c00000000000007b5c1fed826253
  | 1 => 0x9e5f70a5dfb7e8108e8049b66692cbb16e3e0f58b59762dc7c1eb1600444004831209bf7f79effbfbe736feb3dbf7f748483c0127c9ca89ebf38a7ddf5e0100e0049b262824ab0621e0750862fd767937774de1e8cfda22ce1f8b7559e4d9d924040a0081a0a04425d1451267240
  | 2 => 0x1251f11d3eced684a3e0127d9dacffffffffffffff77dfb75ff7fefb7ffff3dfffffee6fff67b7fffed0947c024fb3b59effdffffdffd7efbfdeebf7fdfb5d77add7edfbb6
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x38404000c101000284000009102000244040008100000184080006101000184000005102000084080002101000084000000002000000040000000
  | 1 => 0xd00248040048100
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 3 => 2
  | 4 => 42
  | 5 => 32
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x7977a65173f37b1d
  | 4, 0 => 0xdeb2416ed82e20d3d14b1000be715704bcf01a3db6cb193eaea61825a32c43a79d766b3c98ab12d796935a6993b171c27f24adf76b524cd2673ed356646f3bff5d4918f15c72e69b5b7ed17757e239714e870efa4bc5433e482d9f6d4333f6d340dc2f093a34a8df2f6c8bc52a72635b295ab30d26bbc95125d5f053254ba53421a3b8251ca5ea7a1b5fa27217194da715c2d9a714664d0f10363cd40d833c3c095e8c8a0943c573
  | 5, 0 => 0xf7618d59dddb2879d82e20d3c772b70fc72b0892c4563df9c231ef7abca9d7c2ba354bf9a3176c459d766b3c88112d8f848140586dc267606b524cd265ff0eaf52bc28aa3dcf45a92e00ae282dcc6e6429635f162862d15d22d531da1ce8fcdf17194da714664d0f1267cc0f124ee2be0ff340460d6e2afa07cef32401e2be29
  | 6, 0 => 0xdddb2879ba354bf952bc28aa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x22a
  | 4, 0 => 0xa14180c6308c1c20e00c0c801ab608c631e0610da01006f1a4c0
  | 5, 0 => 0x1002028005000000180000000118c6008c000042
  | 6, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_32 roots_32 5 s ws hint
  | 1 => checkCutEntry dom_33 roots_33 6 s ws hint
  | 2 => checkCutEntry dom_65 roots_65 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_66 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_65 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_66 == dom_66) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_66 goalM u ys) : RunD dom_66 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_66 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 14 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 65 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 65 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
def RootG (s : Nat) := ((roots_66.map (· &&& dom_66)).sublists.all
  (rootCheck dom_66 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_66 roots_66 goal_66 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_66

theorem low_66 : Lower dom_66 roots_66 goal_66 7 := S_66.noCircuit

def dom_192 : Nat := 0x808080808080808
def goal_192 : Nat := 0x80008080808
def roots_192 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_192
def pairsG : List (Nat × Nat) := [(35, 43), (51, 19), (59, 27), (35, 3), (59, 43), (35, 19), (51, 27), (35, 11), (51, 43), (59, 19), (59, 11), (51, 3), (35, 27), (51, 11), (59, 3)]
def r1sG : List Nat := [0x23, 0x33, 0x3b, 0x23, 0x3b, 0x23, 0x33, 0x23, 0x33, 0x3b, 0x3b, 0x33, 0x23, 0x33, 0x3b]
def r2sG : List Nat := [0x2b, 0x13, 0x1b, 0x3, 0x2b, 0x13, 0x1b, 0xb, 0x2b, 0x13, 0xb, 0x3, 0x1b, 0xb, 0x3]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x232323030303, 0x333333030303, 0x3b3b3b030303]
def goalM : Nat := goal_192 &&& dom_192
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9edf8e44
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080800000000808000008080000800080008000800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ffff7ab4614
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x44493335d5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_192 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_192 goalM u ys) : RunD dom_192 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_192 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_192.map (· &&& dom_192)).sublists.all
  (rootCheck dom_192 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_192 roots_192 goal_192 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_192

theorem low_192 : Lower dom_192 roots_192 goal_192 4 := S_192.noCircuit

def dom_193 : Nat := 0x8888888888888888
def goal_193 : Nat := 0x888088888888
def roots_193 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_193 : Lower dom_193 roots_193 goal_193 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080, 35, 39)] (by decide +kernel) (by decide +kernel) low_192

def dom_214 : Nat := 0x88008800880088
def goal_214 : Nat := 0x8000880088
def roots_214 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_214
def pairsG : List (Nat × Nat) := [(35, 39), (55, 39), (51, 19), (35, 3), (55, 23), (35, 19), (51, 23), (51, 39), (35, 7), (55, 7), (51, 3), (55, 19), (35, 23), (51, 7), (55, 3)]
def r1sG : List Nat := [0x23, 0x37, 0x33, 0x23, 0x37, 0x23, 0x33, 0x33, 0x23, 0x37, 0x33, 0x37, 0x23, 0x33, 0x37]
def r2sG : List Nat := [0x27, 0x27, 0x13, 0x3, 0x17, 0x13, 0x17, 0x27, 0x7, 0x7, 0x3, 0x13, 0x17, 0x7, 0x3]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x232323030303, 0x333333030303, 0x373737030303]
def goalM : Nat := goal_214 &&& dom_214
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x10becfb5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880088000000008800000088000080008000800080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ffff76b4a12
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x20cc3a33d3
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_214 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_214 goalM u ys) : RunD dom_214 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_214 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_214.map (· &&& dom_214)).sublists.all
  (rootCheck dom_214 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_214 roots_214 goal_214 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_214

theorem low_214 : Lower dom_214 roots_214 goal_214 4 := S_214.noCircuit

def dom_360 : Nat := 0xc0c0c0c0c0c0c0c
def goal_360 : Nat := 0x40c000c0c0c08
def roots_360 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_360 : Lower dom_360 roots_360 goal_360 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 2, 3)] (by decide +kernel) (by decide +kernel) low_32

def dom_372 : Nat := 0xc000c000c000c
def goal_372 : Nat := 0x40000000c0008
def roots_372 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_372
def pairsG : List (Nat × Nat) := [(2, 18), (34, 50), (2, 3), (51, 50), (51, 19), (35, 3), (2, 19), (2, 50), (35, 19), (34, 18), (35, 50), (34, 3), (51, 18), (51, 3), (34, 19), (35, 18)]
def r1sG : List Nat := [0x2, 0x22, 0x2, 0x33, 0x33, 0x23, 0x2, 0x2, 0x23, 0x22, 0x23, 0x22, 0x33, 0x33, 0x22, 0x23]
def r2sG : List Nat := [0x12, 0x32, 0x3, 0x32, 0x13, 0x3, 0x13, 0x32, 0x13, 0x12, 0x32, 0x3, 0x12, 0x3, 0x13, 0x12]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x232323030303, 0x333333030303, 0x333333121212]
def goalM : Nat := goal_372 &&& dom_372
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
  | 0 => 0xff3a3018b5384ac7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x48ad7db6974968b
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_372 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_372 goalM u ys) : RunD dom_372 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_372 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_372.map (· &&& dom_372)).sublists.all
  (rootCheck dom_372 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_372 roots_372 goal_372 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_372

theorem low_372 : Lower dom_372 roots_372 goal_372 4 := S_372.noCircuit

def dom_387 : Nat := 0xc0c0c0c00000000
def goal_387 : Nat := 0x40c0000000000
def roots_387 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_387 : Lower dom_387 roots_387 goal_387 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080800000000, 50, 51)] (by decide +kernel) (by decide +kernel) low_31

def dom_388 : Nat := 0xc0c0c0c0c0c0c0c
def goal_388 : Nat := 0x40c000c0c0c08
def roots_388 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_388
def pairsG : List (Nat × Nat) := [(2, 10), (2, 18), (34, 50), (34, 42), (2, 3), (35, 43), (51, 50), (51, 19), (58, 50), (59, 27), (58, 42), (35, 3), (59, 43), (58, 26), (2, 19), (2, 50), (2, 11), (2, 42), (34, 43), (2, 26), (58, 27), (35, 19), (34, 18), (35, 50), (34, 10), (51, 27), (35, 11), (35, 42), (58, 43), (34, 3), (51, 43), (58, 18), (59, 50), (59, 19), (51, 18), (58, 10), (59, 11), (59, 42), (51, 3), (59, 26), (2, 27), (2, 43), (34, 19), (35, 27), (34, 11), (34, 26), (35, 10), (58, 19), (35, 18), (51, 11), (58, 11), (51, 42), (51, 26), (59, 10), (59, 18), (59, 3), (34, 27), (35, 26), (51, 10), (58, 3)]
def r1sG : List Nat := [0x2, 0x2, 0x22, 0x22, 0x2, 0x23, 0x33, 0x33, 0x3a, 0x3b, 0x3a, 0x23, 0x3b, 0x3a, 0x2, 0x2, 0x2, 0x2, 0x22, 0x2, 0x3a, 0x23, 0x22, 0x23, 0x22, 0x33, 0x23, 0x23, 0x3a, 0x22, 0x33, 0x3a, 0x3b, 0x3b, 0x33, 0x3a, 0x3b, 0x3b, 0x33, 0x3b, 0x2, 0x2, 0x22, 0x23, 0x22, 0x22, 0x23, 0x3a, 0x23, 0x33, 0x3a, 0x33, 0x33, 0x3b, 0x3b, 0x3b, 0x22, 0x23, 0x33, 0x3a]
def r2sG : List Nat := [0xa, 0x12, 0x32, 0x2a, 0x3, 0x2b, 0x32, 0x13, 0x32, 0x1b, 0x2a, 0x3, 0x2b, 0x1a, 0x13, 0x32, 0xb, 0x2a, 0x2b, 0x1a, 0x1b, 0x13, 0x12, 0x32, 0xa, 0x1b, 0xb, 0x2a, 0x2b, 0x3, 0x2b, 0x12, 0x32, 0x13, 0x12, 0xa, 0xb, 0x2a, 0x3, 0x1a, 0x1b, 0x2b, 0x13, 0x1b, 0xb, 0x1a, 0xa, 0x13, 0x12, 0xb, 0xb, 0x2a, 0x1a, 0xa, 0x12, 0x3, 0x1b, 0x1a, 0xa, 0x3]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x232323030303, 0x333333030303, 0x3b3b3b030303]
def goalM : Nat := goal_388 &&& dom_388
def NN : Nat → Nat
  | 3 => 2
  | 4 => 81
  | 5 => 216
  | 6 => 48
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe193d73281912678
  | 4, 0 => 0xc62744ccc605e7ccc5fa9ecfc402c6b3c4016343c3f77db6bfde6b7ebf3baf67bed6d4bbbebc8baabeb142adba2486a7b991fd22b986b425b8800826b5601d7eaee6bdddacd12a2aacc5e12dac54b42dac3ea0a5ac3357a8a926ecb5a6a8b5c3a2b55d6d9e1d8cbf9873da7a9868917d924f6c038f5be4308b38ec6b8a3155a880ba9e6b7d7720437869f8f67398e037736b7e3b73327f4c720336b06b169c7969a9e886697e900669780dac664583ba63ce5b67632f5eb5611af5326084ac6f5ac655794850046e350469733356dc702df13f782cdfd7cb2bab2c5b25f3b3fa218f5f9e1228edcf11b0d3c70abcd8ff0a8d09b30706ff53053ce91d021855e8
  | 4, 1 => 0xfb2c655dfaae906cf00a5cc5e51f85ebe459debee44e95c1e41ec675e38c3cf0e0fa3340dff4f763ddd4c3fdd8e70f37d85485b2d7ff1387d6c5939bd5e78aa0d13e66d2
  | 5, 0 => 0x47ee1ed947e2d5dc45d5868d45ca3d9045b7451445382157452ef19f4523a8a244a597d243222058418d55433eaa9d983e85863e3acb932c3a3909a73a0ce907395f3e6c3953f56f38fd48a838a7e799374709d63596f2f83510a20c345b04232f4371af2ea9e67c2e9e9d7f2847d2c8279d537e25933e2321d7145d20fa8c4a1eeba5791e22149b1bcffdc21b91e2981b40f3141b16497819ef458e19e3fc9118aaaff41638ed9f1570b8da13f27f6413489fc6133d56c91118485b1111c6011092a2441089728c1029d10e100018bf0e7ca1450ce7d6300a051e8508bf17ec08b3ceef056769f404fc5b4504b9bf5904ae765c039489640389406702829468
  | 5, 1 => 0x98fb1b029873da7a9868917d96a2db2d96021825941bd05892e9837192838ca4925290b0920fe51091807288905083cd8dc706258d347ca08ac3df2d8a20141c88f5ed66886363e180a729d78011391b8005f01e7ff14d9d7ddb088d7dd0c5a37ae23c5978df1b407398e037732b055172ca2ea96f71123f6f00db346ede88ba6e6e51af6bec88e96a3c720b6864c2ca678632ba677ae9bd66d567bc665643ff65f739816460e4ec63ce5b6763c3126a61fd5c1a61ad7eb7615c9912611af5325e5ce8125dca5e8d5dad119d5d6a65fd5bab04ba5a6b2f2055a00b5d539df6cd50757cd5503761ab4d502f074c01aac44b6bba084b60710b4ade6cb248650f08
  | 5, 2 => 0xe2591025e24dc728e08780e8e023426bdf4d0051deb98f21dc51f845db8451fbd41998d9d40e4fdcd181979dd16bf6ebd0f5c155d056dc32d01d47a1ceef0a51cee3c154cecb9a1bce74dc32ce391096cddd1555cc3ba41ccba78295c9fdcc1cc7926acec7290bb7c6987151c68d2854c26c8538c1d9fbb3c16f3d20bf695e40bee17312bec5932fbe2e18e9be292f82bd9b6c79bd08e2f4ba2486a7ba193daab870ddf1b378c0f9b28087a0b1ad6e79b196b978b17b2bd3b008b9eaaf794762ae15e474adb39112ada84815ace3978da7ac7932a70d319ea58391969f542bc59d0a41dd9cdc188a9c5b81199c2bb1cd9c2068d0999391839936334b990663ff
  | 5, 3 => 0xffb58510fea34b2ffc938e49fc5da76dfc37e9e1fa0b462cfa046769f9f91e6cf978bca7f386f225f2d397fcefe9bcc3eeed7383eda90974ecf1b2a1eb2d79cbe81e400ce69b7401e63c388be602eb43e549c67be41ec675e3863b09e2f3b184
  | 6, 0 => 0xfcca7366fab1db1afa0b462cf299cd6aee3b92f9ed843c26e3863b09cecb9a1bc824f453c565c719bd9b6c79b99613e6b870ddf1aee0bbf6a76cf23f9ae5e8399a261b08990663ff98fb1b02973564b290e7e71c88f5ed6683cb5ede8083d7227c2d462e7b74c5de6f00db346afd188c6689c30665d28a046460e4ec64559bef628fe59f543080525108065a4de2b88c4d502f0746681012465cc7154538215734ed8da82de583351c628747193d397918aaaff413eb6f191092a24400480e95
  | 7, 0 => 0xfb44649f4de2b88c193d3979
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1c2f1a6e5b083
  | 4, 0 => 0x8694a864870993147ad8c0d486ccb8d48694d0648709b30462bd28648ed868846cc57a148ed8b8d4589430046cbc68a45e94b86486e9b084629430046cc52894
  | 4, 1 => 0x7a94c0648709b2e486d988c48709b31486c1286486e188d46c94c03486d860847ad8b8d4870961f4870969848709b084866068648894b86486d868848694d864
  | 4, 2 => 0x30343004869440646c9440046c94c094863440646c34400486d8b0d46c94b83486d9088487096974865c68646c5c68048701b31484d9798486a4f9846cbcc0d4
  | 4, 3 => 0x8705b31486b068646cb0680486b9286484d979746cb9280486a4f97487098ad46cbcb8d48709886484d9880486c5286486c468646cc4680486d988147a94b864
  | 4, 4 => 0x8688b86486fdb31484d98af4863450646c3450044a5c30042e3430046c94b8946cc578d48a94b86472d9297472d8b8d46c94900486d898d45e94c06486c43044
  | 4, 5 => 0x86c50864
  | 5, 0 => 0x86d92980cb0d2a1301961c16c94bac36c60686586d8c0d10b0db294a6161a530182ac38494b86584d929700b0dfb64a6161a52e1812c34a6080656c94c1000b0d2971a195b252e3402c36c94b815
  | 5, 1 => 0x86d8e971ab0db252e3961b662606ac34a70c0658694b8608b0db2c4a0161b24a5c32b66494b805010db181a90db274a6161b64a78bac36cbd29758694c110cad9298220161b65894fac36cb52985
  | 5, 2 => 0x8694b900cad929720015b25325c02c34a5c300586f992530a01eb64a6121b662bd2ac36c5ca0d586d909720b0d29f2e195b253e5c028086d9825486d962542b0db25485d61b64a8cbac384d98985
  | 5, 3 => 0x8694b910cad9297220161982e3432b6305c680586d96a52eb0db252e1961a5425c32b64a84b80586d8b8d0cb0db171a2161b65294bac34a5c305586d92980eb0db25302d61b630345ac37ed92975
  | 5, 4 => 0x86e9b252eb0dd362e3561c26494c2c36cc509856c94c0600b0db264a5d61c26cc4bac986d8b8d586d98971ab0d29c2e1940436c5c6a437c94f9858694c140cad9298280161b64e94bac36c94b8f5
  | 5, 5 => 0x10db311a90df324a5d403d6c94ba4376d9298586c52980cad98a5300161b662b52ac36cc52865950db171aa021a530190043303432006c60680486f9b181aa021b64a2121a74a60328086d86884
  | 5, 6 => 0x8709b2530b0e136303561be4a7cbac34a5ca0656c94b9400b2e1b62e3561b65694c2c36c950175010db2c1a8021b65c95004384d98a436c94b87586d96250cb0db252e2d40436cc52a436c5c68b5
  | 5, 7 => 0xd9297008021971a1900362e3402437cd8b8d5869d2970cb2a1b6589565366494bac378d9298587099252eb0db31425d52982e1802b64a5c300586d929818b0db181a3140365e94c2437ad92985
  | 5, 8 => 0x970db2c4ab0df2530195f364a6002cb6cc929758701b2530b0e1253e5d5b264a5c02c98694b86586edb252eb0d925304561b6623452c36294b8656cc529700b0db32303540436c3452008694b864
  | 5, 9 => 0x86d92980ab0deb64a5d61c26c6082ca6c9509758709b252eb0e1362e354043629432006cc5280486d92971ab0e1363e6161b65694baca8694b8658694f9822b0dbb64a5d40436cc50a004a603004
  | 5, 10 => 0x6c94c0d00b0db324a5d61b66a94bac36cc8b8d586d929802b0db251a2165c34a5c32c384d9098586d8c111ab0de364a5d4043589432006cb1280486d929718b0db171a3161b66894ba806cbd2974
  | 5, 11 => 0x86f92970caf9b252e01403662bd2a436ca129f586d97a530b0e136629561c06c94bac382d9298587092980cb09b25300161b24a5c8ac36ca92a158d0d2970cb0d2980c0961b64a5c22c34a606865
  | 5, 12 => 0x86d90971ab0db252e1561c26c5c82c36cc98a55910db171ab0db17203561b62e3402c384d962558709b1f2eb0d2980c1161a53e5c8ac36cb128d586c92980ca012970c0121b64a7cbac36c7cb8d5
  | 5, 13 => 0x86d8c141ab0e136425d5bb64a5c02c36cc9625586d8b911ab0db25425d61a53e6032b64a7cc005
  | 6, 0 => 0x10df364a61404986d92975010db314a5d400086d9297400021b62e3500434a60b86500d92982e0140436c94b865010db252e5165c36c94c176010db314a61400086d9298400021b6303525436c94c176010db25301940436c94c145
  | 6, 1 => 0x10db324a6140008694b8640001b252e0100437cd9297586d929f305d804384d92985010db253035404b86d9297586d9925305d800086d9625400021b6629521c26c94c176012a1b64a5d61b64a60b8d600021a5301900006c94c004
  | 6, 2 => 0x10db252e4540436c60b8d5010db25425d61b64a60b866010db252e4140436c94b805010db253e5d40436cc92975010db25304540436c950985010e1364a5d40436c94c105010db252e3540436c94f98586d92a1305da1b64a60b806
  | 7, 0 => 0x10db25305d40436c94ba0086d92984
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c000c0c0c00c000c0c0c0c0c00c000c000c000c00c000c0000000000c0000000c000000800080008000800400040c0c0c0c0040004000400040000c0c0c0c0c0c0000c0c00000c0c0000c0c000000000000c0000000c0000004040c0c0c0c000040400000404000000c0000000c00000000c0c0c0c
  | 1 => 0xc0000000c000000c0000000000000080c080c080c080c8080c0c08080c0c8080c0c080808088080c0808080c0880808080c0c0c0c808080808080808404040404040404404040400040004404040400000404404040400000000404000404040004404000004040404404000004040000400040004000400
  | 2 => 0xc080c0800000000c0808080c080808c0800000c080000c040c040c040c04c040c040c000c00c040c0404040404c040c000c040c00c0404040c040404c000c0c0c000c0cc000c000c0c0c0cc000c000c000c00c000c000c000000c000c0008000800c000c0000000c00c000c0000000000c0008000c000800
  | 3 => 0xc0c0c0000000000c0c08080c0c0808c0c080800000000c0c04040c0c0000c0c04000c0c0400c0c000c0c0c000cc0c000c00000000c0c00080c0c0008c0c00000c0c0c0cc0c00000c0c0000c0c00000c000000c0c000008080000c0c0000000c0000c0c000000000000c080c080c080c08c080c0808080808
  | 4 => 0xc0c0c0c0c0c0000c0c0c0c0c000c00c0c0c0c08080808c0c0c0c000c000cc0c0c0c00040004c0c0c0c00000c0cc0c0c0c00000c00c0c0c0c00000404c0c0c0c00000000c0c0c000c0c0c00c0c0c000c0c0000c0c0c000c000c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x71b7f446fefc8ff71b7f446fefc8ff71b7f446fefc8ff71b7c446fe408ec41a0044420000c061b48444ea008e01003700214fc01f1003700214fc01f3017f002defc83f3017f002defc83f3017c002de4082c0000000000000001003700214fc01f1003700214fc01f3017f002defc83f0000300000bc013
  | 1 => 0x8e480bb901037008e480bb901037007fb7ff76fefdaff7fb7ff76fefdaff7fb7cf76fe41aec6fb48f74ea01ae06fb4bf74eabdaf36fb48f74ea01ae0904b708b15fe51f904b708b15fe51f904b708b15fe51f904b408b154250c904b708b15fe51f8048308901be513804800890102500804800890102500
  | 2 => 0xeffc8ffdeb03fe0effc8ffdeb03fe0cfe80ffd21037c09e4b7bbb15ff71f9e4b4bbb154370c9e4b7bbb15ff71f8e480bb901037009e4b7bbb15ff71fbe5ffbbbdffff3f8e483bb901bf7138e480bb901037008e480bb901037008e480bb901037008e480bb901037008e480bb901037008e480bb90103700
  | 3 => 0xcfe80ffd21037c0effc8ffdeb03fe0effc8ffdeb03fe0dfeb4fff35437cccfe80ffd21037c0fffffffffffffffffffcfffff43feceffc8ffdeb03fe0cfe83ffd21bf7d3cfe80ffd21037c0cfe80ffd21037c0cfe80ffd21037c0cfe80ffd21037c0cfe80ffd21037c0effc8ffdeb03fe0effc8ffdeb03fe0
  | 4 => 0xffffcfffff43fecffffcfffff43fecffffcfffff43fecfffffffffffffffffffffffffffffffffffffffffffffffffcfffff43fecfffffffffffffffffffcfffff43feccfe80ffd21037c0cfe80ffd21037c0cfe80ffd21037c0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcefd67ffde7ddffff7fddfa7f9ebd78c18447a0e0c9d6000000100808144041840780e0c1c6880844220204890ff7fddfa7f9ebd7041000580c08146ffffffeff7f7ebbcae52787d071c3900802205806142842e52385d071429ffffdfeaf7b6e9b428402809020409880004020000810ff7fddea7796a93
  | 1 => 0x3102980021822000000000000000009c79f57f6f5dbf6daedf7a7f375eb998e9f727e375eb8daedf7a7f375eb9ff7ffdef77d7ab39869f5276355ab067960ad89caa54f049002588c2854e42840290982854d00800210882854c251208580c8a146671608d81c8a147251208580c8a14663860a8090a2409
  | 2 => 0x8022058061428b96bfd2763d7ab0310ad820238628077f7bbddfdfb76f73e7bb95f9fb76d67962add9ceb56f77f7bbddfdfb76f77969ad8bdaa74ffbe7bf87f1f3e39ffffffeff7f7ebb73e7bb85f1f36293182ba05a1e362810e1b305e17162842e52385d0714290080220580614283163b90561d3220
  | 3 => 0x802215886956cbd7bfd7f6fdfbf6000020150849164359ada78afae7ce779edaf8bfae7cfbd1adc7a2f8ebd6000000100808144bd1adc7a2f8ebd6ff7fddfa7f9ebd7351ad8782f8e3c631029810298a3441008d0302b0c3c4041840780e0c1c6000000100808144fbefffa7f3f7eb998e9f727e375eb8
  | 4 => 0x359afa7dafef7ee73e7bb95f9fb76d98e9f737eb7dffc8c98667f8e6ddfe0490225d8c6956ecae52797d879d7d42e52395d87956d42842295986956d00802215886956c77fffbfdffff7ef359afa7dafef7ee73e7bb95f9fb76d
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x14204284004080061040c2041840028820510204208084081080000040000600008000080000
  | 1 => 0x12040070810a104
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 76 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 12 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 76 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 76 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 76 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 76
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
  | 4 => 102
  | 5 => 283
  | 6 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x99ce787c99c8bcd09936334b990663ff98fb1b0297ce7f5d95a36b619598226492b1188a9291302d8ff177ae8ce6b1118b5a94b38ac3df2d8a618df189ce22cb861abb5f843fdda07b74c5de7ae23c5978df1b40784c91bb75570a4c7360353e706714be705bcbc16f00db346e6e51af6a3c720b687dfb5e6460e4ec64559bef63c3126a632c0ec361ad7eb75e9d10355e91c7385b8105544de2b88c4d502f074c951c234a7fbfee49ed366937b17ccc371591c53596f2f831cd5bb42e89dfa22847d2c827b5494326b4df4026863d7f2543694b24b0dfc62479ff37245d36a6193d397918aaaff4161d7f64156100fc145a5bd006fe663106260845017170b0
  | 4, 1 => 0xfb211c60fabff9e7f78ac901f2bb8387ecfb6b92ec0690d1e7a0aebce4ec6843e4e11f46e08780e8dd836ebcdbe0927dd9a1d73fd9398b33d7581d20d41f8859d3ac979dd334246bcb372a93cb1aac07c6987151c68d2854c496f6c1bfbb55a3bf695e40bf070d04be160474bd48082fba193daab12fa31cb008b9eaaf794762a9fc895fa92f44eaa513ce6ca4fc582ca0424d0f9dfa60e8
  | 5, 0 => 0x30d9d586303bdb152cd1d6ca2cc68dcd2c86eb142a5c80b829b768ff2924df7a28c43cb02843e86c2640c7532543694b24e5cb5923b006b12309c5302111100620bc406f20957c461ff9fb401f8b013f1f7e2efe1ef877ba1de8960e1d1532e01c6287471be544251bcda04b1b767f3e1b2968d4193d3979191fb8ce16e656da15de85ba15c120e51539b6d5151a659e1508985113bf8ff5137964c2112871ac1095e827107e298f0f59b5a10f0f2aca0ea25ece0e829dbd0d3d234e0b3e8f720b3346750a836c450a4efdee08bdf5cc08b5838a08b2accf082c2479074a94710513b63804a45db10457c9950456e2350402688602d7960701a3cc0a00480e95
  | 5, 1 => 0x7095c9a9707f2fb9700578706fbf04f56e8317b16bdfebe26aaeacb2698ffd0068fa3ebd6689c306657f549964d2cc8564559bef6415f466628fe59f627f9afa617755dd616c0ce05e44045e5d7bf1045ce9677f5ae6466659342a48585585c4560bb0505561bf82553afb59549f7a53537e948a5165fc3e5159fdbd512c96cf5108065a4de2b88c4bde580f4b4bce8a4a7fbfee49bfe4b149ae1764492b4690472a68e34697df5e46681012465cc71545cdf0bf453b673a43b4a9dd41870b1d3fe40e853fd8c5883e799a033d1c493f3cbfb1893bf04a963bd9b0a639dd989e3862ab78377d151a3771cd1234ed8da83454bfaa31e443f331cd5bb43151ba6e
  | 5, 2 => 0xa72a4aaca5351b13a4fd451ca4aaf783a4648408a3409aaaa1a1f9caa0856af59f53d5a49f48e2c89e357c139dec8a1e9d1c31369d10e8399c5042429c390ea89b77c88e9abf3a2f9a261b0899c8bcd098cad7ae973564b29702038296343c3792b41c8791e151e08ec237b08de92cfb8ba1aecc8b3976d48983b06f88f4cb46886241c187a7e5ae869e04d6869d7741860b7b5185d215e2853330bf83cb5ede82aa419481c28da48083d7227ff444127f61ba8d7ee99f1e7e9a13ac7e58462e7d07ef667bcfe7f67b74c5de7b3d5e7179b2ca3b783e187a762c8a30754ea2fa73fa1d6473eed46772ec22a97267b28b71c1c85271be1aed7165309c70de1283
  | 5, 3 => 0xe53e7d7ee1ae2b57e11ba1d2e0cb39c7e09437c2deb86d01de3d7152dbcfc9bfd9da9a26d98f0099d897a43bd7e619bdd5dded32d5b7e5cdd5a97edbd4706068d41876b9d4100477d2a5155ed1c1b049d1b6674cd06e3725cf64b942ccfe4cf7cb9c3998cb17ef85cb0ca688cad9bb4ac824f453c7ee0f36c68cb04bc565c719c4d33d94c4c77204c28eac0ec1a0f2c6bfdef5e7bf885a7abd07c0d4bada7df5ba47f470b9d8afd2b99613e6b93f671fb9038a61b8debd13b853875ab84c338eb7bf3391b68b6994b5548bb1b40739a0b38f1e31b2fdc541b1a2257cb1439fcaaee0bbf6ae4e3271a997f23fa961f548a89f9c77a894537aa7bc277ea791a1bc
  | 5, 4 => 0xffbd6e98ffb2259bfea7823bfcca7366fb965c02fb44649ffb322f5efab1db1afa9df29cf9c40d08f7e16c01f7766094f5808fe8f4c06312f42dd98def7ffd08ee64461dee3b92f9ede4e632ed843c26ec991a56ec64b2a4ead8afebea462666e9fa0ac4e97c9588e5e91edd
  | 6, 0 => 0xfe69b26dfb44649ff4c06312e24f39bbe1ae2b57c3b5567dc01ae3ffbd9a4a59b8debd13b499c325aa2c1f79a2220f259b9d3f0c88f4cb46869e04d67ff444126afbf66c61fb6f385d7bf10451f885c34bde580f449710c533ffb0e931e443f328d671f11f8b013f1653aa6a0add9d1701922c65
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80aa7494e380810b4011b40508c8953903905f16002a724c5500ae0c81048c21014aa12da1184a0
  | 4, 1 => 0x120081a5029c16280008e416a54e385a0001204c0f090005
  | 5, 0 => 0x2054e000630142003941010200b0200000018800015a408c002902148c0a7002a0380008c83811c0
  | 5, 1 => 0x80040aa0439ce12040053880284ee080e1014240008c01c230154e01424538002040101c002100c
  | 5, 2 => 0x90003812a01ce753a011808000201000e1004802a40929c23000e02841280005010e95388301ce4
  | 5, 3 => 0x200a3681a138c00000235000a7040e3a9c10100418020094a4604041902c202450c8e018da053807
  | 5, 4 => 0x29c70040028c00000053a801380e11c860
  | 6, 0 => 0x40000000000000040008020000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_32 roots_32 5 s ws hint
  | 1 => checkCutEntry dom_192 roots_192 4 s ws hint
  | 2 => checkCutEntry dom_360 roots_360 6 s ws hint
  | 3 => checkCutEntry dom_372 roots_372 4 s ws hint
  | 4 => checkCutEntry dom_387 roots_387 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_388 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_192 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_360 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_372 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_387 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_388 goalM u ys) : RunD dom_388 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_388 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 81 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 81 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 216 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 48 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_388.map (· &&& dom_388)).sublists.all
  (rootCheck dom_388 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_388 roots_388 goal_388 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_388

theorem low_388 : Lower dom_388 roots_388 goal_388 8 := S_388.noCircuit

def dom_389 : Nat := 0xcccccccccccccccc
def goal_389 : Nat := 0x44ccc0cccccc88
def roots_389 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_389 : Lower dom_389 roots_389 goal_389 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 34, 38)] (by decide +kernel) (by decide +kernel) low_388

def dom_402 : Nat := 0xc000c000c000c0
def goal_402 : Nat := 0x4000c000c00080
def roots_402 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_402
def pairsG : List (Nat × Nat) := [(6, 7), (6, 22), (6, 38), (55, 39), (55, 54), (55, 23), (6, 39), (6, 23), (6, 54), (55, 7), (55, 22), (55, 38)]
def r1sG : List Nat := [0x6, 0x6, 0x6, 0x37, 0x37, 0x37, 0x6, 0x6, 0x6, 0x37, 0x37, 0x37]
def r2sG : List Nat := [0x7, 0x16, 0x26, 0x27, 0x36, 0x17, 0x27, 0x17, 0x36, 0x7, 0x16, 0x26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x373737070707, 0x373737161616, 0x373737171717]
def goalM : Nat := goal_402 &&& dom_402
def NN : Nat → Nat
  | 3 => 12
  | 4 => 20
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa4689fe18e61b3be8973ac4f7fc4a860753f8bd0658a53ae4a10a6c230ee7ed430cf4e7415aa0a900d0526330acc5dc8
  | 4, 0 => 0xc2fed527922529388cc4e8e1753f8bd048497915412303ee38d9f9153837a0b335925a4730ee7ed42997de8327e17069275f16181faf705c1a29ff3a0ee0e05d0d0526330b815029094887be05ae85e2
  | 5, 0 => 0xc2fed527753f8bd030ee7ed4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x835071620e0b41b9883831070594e2819c103383cc7438ce051994603
  | 4, 0 => 0x9c188483d034831284829034620c04041033ac1884831014ab1004941034820624831044040a33831074620e04ac1854
  | 4, 1 => 0x831034820a34820604041883
  | 5, 0 => 0x831034041883041033
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0008000c00080c0004000000000c0000000c00080c0000000c00000c0000000400000c000000000000080008000c000c080008000800080800080000000008000000080000040004000400040400040000000000000c0000000c00000c0000000000000800000008000000000c000c0
  | 1 => 0xc000c000c00000c000c000800080c000c000400040c000c0000000c0c000c000000080c000c000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe38e38e38e38e38e38fffe38e38e381c70001c70000001c7
  | 1 => 0xe38e38ffffffe38e38
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7fb9147b35b25121106eb2e90480a0d16914a4d84c2496a3
  | 1 => 0xdfebfdd5eb5db5d95c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_402 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)], [(0xaaaaaaaa, 31)], [(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_402 == dom_402) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_402 goalM u ys) : RunD dom_402 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_402 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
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
def RootG (s : Nat) := ((roots_402.map (· &&& dom_402)).sublists.all
  (rootCheck dom_402 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_402 roots_402 goal_402 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_402

theorem low_402 : Lower dom_402 roots_402 goal_402 6 := S_402.noCircuit

def dom_403 : Nat := 0xc0c0c0c0c0c0c0c0
def goal_403 : Nat := 0x40c0c0c0c0c080
def roots_403 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_403 : Lower dom_403 roots_403 goal_403 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c000, 6, 14)] (by decide +kernel) (by decide +kernel) low_402

def dom_422 : Nat := 0xcc00cc00cc00cc
def goal_422 : Nat := 0x4400c000cc0088
def roots_422 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_422 : Lower dom_422 roots_422 goal_422 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c0, 34, 38)] (by decide +kernel) (by decide +kernel) low_402

def dom_426 : Nat := 0xcc000000cc
def goal_426 : Nat := 0xc000000088
def roots_426 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_426
def pairsG : List (Nat × Nat) := [(6, 7), (34, 38), (35, 39), (2, 3), (6, 38), (35, 3), (6, 39), (2, 38), (2, 7), (34, 39), (6, 3), (35, 38), (35, 7), (34, 3), (2, 39), (34, 7)]
def r1sG : List Nat := [0x6, 0x22, 0x23, 0x2, 0x6, 0x23, 0x6, 0x2, 0x2, 0x22, 0x6, 0x23, 0x23, 0x22, 0x2, 0x22]
def r2sG : List Nat := [0x7, 0x26, 0x27, 0x3, 0x26, 0x3, 0x27, 0x26, 0x7, 0x27, 0x3, 0x26, 0x7, 0x3, 0x27, 0x7]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x232323030303]
def goalM : Nat := goal_426 &&& dom_426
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
  | 0 => 0xba2604511824e7db
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4ad6dbd7f76d0892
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_426 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_426 goalM u ys) : RunD dom_426 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_426 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_426.map (· &&& dom_426)).sublists.all
  (rootCheck dom_426 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_426 roots_426 goal_426 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_426

theorem low_426 : Lower dom_426 roots_426 goal_426 4 := S_426.noCircuit

def dom_434 : Nat := 0xcc00cc00000000
def goal_434 : Nat := 0x4400c000000000
def roots_434 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_434
def pairsG : List (Nat × Nat) := [(34, 50), (34, 38), (35, 39), (55, 39), (51, 50), (55, 54), (34, 54), (34, 39), (35, 50), (51, 54), (35, 38), (51, 39), (55, 50), (55, 38), (35, 54), (51, 38)]
def r1sG : List Nat := [0x22, 0x22, 0x23, 0x37, 0x33, 0x37, 0x22, 0x22, 0x23, 0x33, 0x23, 0x33, 0x37, 0x37, 0x23, 0x33]
def r2sG : List Nat := [0x32, 0x26, 0x27, 0x27, 0x32, 0x36, 0x36, 0x27, 0x32, 0x36, 0x26, 0x27, 0x32, 0x26, 0x36, 0x26]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x373737262626, 0x373737272727, 0x333333323232]
def goalM : Nat := goal_434 &&& dom_434
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4bae933741145c6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000c000c0000000008800880000000044004400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xba383028ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5371eeee088cf773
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_434 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_434 goalM u ys) : RunD dom_434 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_434 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_434.map (· &&& dom_434)).sublists.all
  (rootCheck dom_434 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_434 roots_434 goal_434 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_434

theorem low_434 : Lower dom_434 roots_434 goal_434 4 := S_434.noCircuit

def dom_435 : Nat := 0xcc00cc00cc00cc
def goal_435 : Nat := 0x4400c000cc0088
def roots_435 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_435
def pairsG : List (Nat × Nat) := [(6, 7), (2, 18), (34, 50), (6, 22), (34, 38), (35, 39), (2, 3), (6, 38), (55, 39), (51, 50), (51, 19), (35, 3), (55, 54), (55, 23), (2, 19), (6, 39), (34, 54), (2, 50), (2, 38), (6, 23), (2, 7), (34, 39), (6, 54), (2, 22), (35, 19), (6, 3), (34, 18), (35, 50), (51, 54), (51, 23), (35, 38), (51, 39), (35, 7), (34, 3), (6, 18), (55, 7), (51, 18), (55, 22), (51, 3), (55, 50), (55, 19), (55, 38), (2, 23), (2, 54), (2, 39), (35, 23), (34, 19), (35, 54), (6, 19), (34, 7), (6, 50), (34, 22), (35, 18), (51, 38), (51, 7), (51, 22), (55, 3), (55, 18), (34, 23), (35, 22)]
def r1sG : List Nat := [0x6, 0x2, 0x22, 0x6, 0x22, 0x23, 0x2, 0x6, 0x37, 0x33, 0x33, 0x23, 0x37, 0x37, 0x2, 0x6, 0x22, 0x2, 0x2, 0x6, 0x2, 0x22, 0x6, 0x2, 0x23, 0x6, 0x22, 0x23, 0x33, 0x33, 0x23, 0x33, 0x23, 0x22, 0x6, 0x37, 0x33, 0x37, 0x33, 0x37, 0x37, 0x37, 0x2, 0x2, 0x2, 0x23, 0x22, 0x23, 0x6, 0x22, 0x6, 0x22, 0x23, 0x33, 0x33, 0x33, 0x37, 0x37, 0x22, 0x23]
def r2sG : List Nat := [0x7, 0x12, 0x32, 0x16, 0x26, 0x27, 0x3, 0x26, 0x27, 0x32, 0x13, 0x3, 0x36, 0x17, 0x13, 0x27, 0x36, 0x32, 0x26, 0x17, 0x7, 0x27, 0x36, 0x16, 0x13, 0x3, 0x12, 0x32, 0x36, 0x17, 0x26, 0x27, 0x7, 0x3, 0x12, 0x7, 0x12, 0x16, 0x3, 0x32, 0x13, 0x26, 0x17, 0x36, 0x27, 0x17, 0x13, 0x36, 0x13, 0x7, 0x32, 0x16, 0x12, 0x26, 0x7, 0x16, 0x3, 0x12, 0x17, 0x16]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x232323030303, 0x333333030303, 0x373737030303]
def goalM : Nat := goal_435 &&& dom_435
def NN : Nat → Nat
  | 3 => 2
  | 4 => 173
  | 5 => 327
  | 6 => 76
  | 7 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xceb14e55255620d3
  | 4, 0 => 0x5e4470005d5b179d5baec1b95badb4745ae8dc045a69e84f5a22129c582f01c257bef4145770722b5593536a54f3395c5292dd8f52924142515ada4c4dd47a8c4d260372497501ab4937a1e84781c73045c68299430f1f783fb0eaba3ec0d7143a14f02839a1faad37ebabb436902c8b2f7f69382f1cd2632f03d9c92d06543a2ccc04292c4c76872b6cb8c72a9132112a8c53432780e3182732fd532642e9ad2508361e24b9d28f2203a37520461dd71f6dbe4d1de2f26818d5c8031867098217017bd1151c904013c67430120e65dc114f4ff70fa2550d0f02f5b10c8a48b70c3be52809e4b4c20985b60e082574490517f55b03f5c14003c2811301fff953
  | 4, 1 => 0xbefd3a78bc416291b99750d9b968b1b3b9181d8db8c81dd0b79e45d3b3e34091af03f008aedcbc07aed3d440ad536d5bab4fef49ab29935ba92dbfeda8bc209ea8699ddba37f12d3a2de97cda0677394a04a30699f0fcd0f9db1ad709c54952a982bf3ad97569355967a5771957b22d694d57ff492eafa7c8f078b9d8c10cb7f8c04ac098a3f8e1e89b6abe6880f40bc87a1e8ee8591ec5a852f5585833ff7947fdc526b7f0012de7edd45007dfc6a0a7dc10fe47bb49ad579f3766178b597e278131b1072e7d5b6703ce17b6fee5f926f9153556dc217bf6d7126c36b6de3056920f05c66b0bf3f640e004c620c4e9661f2ef1261b58f4f617588fa6037aa7b
  | 4, 2 => 0xff4a332ffef75c85fddda558f92f8ee1f8d16290f81be631f4356a28f2bbcab1f29db565f166c75bf15eb26bedbba94aed6ec3deeb4493aceaa6cd79e911f664e10ec94ae0b1a17ae063d73fdf8f114ddeb9bde5dbdb0c95dbab35e7da1fc7fed9c98e0fd8e0c504d8c04ec5d7c1e6e8d40a301fd2153e40d1e65a9cd1945fc9d01c333accd46c1fcc9590d7ca07f144c890dbe3c770617dc62fe3c9c3a780c2c36315acc35d1f2ec32d4880c2129819c13a0e05
  | 5, 0 => 0x308e883e306efbab306e35743038128a300c64d6300014822ed5c7b02ed2e7a62e7f45412d08858a2c3556112be6e3df2b7be5b62ad7d0ea2ad2352a28bdabc828b6f2a3279629fb2566f5eb2562c64e2548d4ae240f955122386e511ff301531f753e0b1e28a1ad1deca89b1cd2ef351ccb89671c3eb8db1b4f530b19146c7e1867098217f10e4417f0480d16b3911c16131616158fd7ac1539bb2c148a982313c6743012fdf84f12e91ad712c296f31259e383123c61010f7e27130e6f43db0daa4b4a0c960db10c7ba0460b91a7ea0a29e5320910e4bf08f6aac8077513ec076b4f4306df6bf00608e0970517f55b03a4e90b0385efde02ff3426015f7c0d
  | 5, 1 => 0x5f3402735d10dac75bb2350b5b6d19c35b5339825a68d3ca59f9d2c7599807e15948546159115e6958f7ee5058e04e215896ba43588d421a585c1a3d5748e31755bc07b65443479353e0333c539855885382700252e03ee7527e9e5b5267d64751a3d13550ccad4250a462e14faa57734f0280f14e74f5924dd47a8c4dd087e44a9c16a24a367b244a0f6afc4981cfc4496b563048b5fff148b3b668473eae6846b6150c467757164614c04145ffab6e43f77f1d43dc59f442ef2c5c41ea8604417079e8407a00e93ea67aa03de0b3b53c802de13b664d813b04829b3865d6cc37f32b72356b931735568d253550dc9c33cd407233c5fd9b323927fc30ed68c9
  | 5, 2 => 0x8e52dce38e1641ac8c04ac098b59b9fe8aed5c008a4002d18a18c1bc89ed9d0786faf27986985ba48591ec5a858ee9988533c00983d6a7c3830386f08241efa28137e1328086ab0b8082c3c5806889ce8033b0387ff466507fc1276c7f0012de7dc10fe47d58fa917d4c53867d047e8a7cc7b1487b36b0ba7a71132c76a25a427386bea272e6c131721b6e947215f54871af444d711223a1710b2f8170da07a46fc669526fb93efc6d13fef36b5e2c4e6b1dc1b66a22143b69c4023b68676d33682844da6804d65e67b5c2d167433a056682257765f048fa65deded1654c7bb56543227d64db0d2a649330b4632727d3628b046361ffbd2b6131a3cf6003ff2e
  | 5, 3 => 0xc392a395c2e62accc2e5640fc2584730c1ec482bc1a95fd6c0a471c3c088f99dc02f9debbfe4e4d1bef8b6fcbebc56efbc6bf793bac748f6ba14f99db8fd1ca5b89a85d0b40a06b0b365f1e4b2e56903b2441d27b17d6324b143d10eafb234d2ae1b7baaae01f3d2add6f5a8acdd721daac258abaa46cf13a96e5ac4a8d38817a86ac911a766f76aa6f51e75a6d0ca4aa6942f13a5ae8022a567610aa358c2e5a1970c36a07f2f3ea028d1a99fa633e39f16490b9debbbb59dc7dc269db1ad709c54952a9b8c19499b86565f9b8174579ae8047d9a2c798b99c62fc099b5ce99994208cf9904987298ddfdbf9734476b939ca7039279ca8591c8e1ac90581eb9
  | 5, 4 => 0xfc50bd0bfbff3bb6fbfa3677fbf4aa4afb4886c9fadb61a1fa6b2d70f8a6c1a7f7759747f62d25d4f441165af418204af3a32387f310d0b4f23401f8f0f58e2df092f758ed940148ec9a07f4eaa6cd79ea632582e98c217ce8e18ea6e88f83e9e84be6aae7c2236de7285469e6f382c6e6cc45c8e5fa655ae3d2cfa4e376bce3e2e90e31e1b4d2eee16078c1e0a5a50cdfd2912ddc1090fcdc050fbadb64de6adb641833d9e49179d9e3f678d97f5139d86c08a6d7723a4cd771bccad671c875d51613e1d4e9e4fad3274f33d228e012d0ae7d4ed0119682cfcdf943cf4fd792cf443606cd5690e5cc85a017ca6b20cac788ceb9c6b6225cc57c0f92c51978bd
  | 5, 5 => 0xffe91c1bffa641d0ff77071bff4a332ffe7852c1fe380421fdd846b5
  | 6, 0 => 0xdb64de6adb024795d671c875d5cdb3a9d26880bcd03eb76dc8e28b5ac6b6ee4bc2e6f103c02f9debbebc56efbdf3db0ebd4fc642baf0bb42b3196cb4ae9acbcaac555eccab48903ea92de6e0a7b1b084a63e6988a56da645a3a379f4a340e31fa028d1a99eb063ff987d52f7981abc229559084193d771659341c96992090b89886e397587aae44286faf2797ac3dc0276cbfad0740d64e1716c826a68676d3364ce661f57d354dc4e4ea5a44b1eb4684806f408467757164313de133ea67aa035d0b83d3535e5902df969af2b78a6842b5e6c8d28b6f2a326288d392566f5eb135d4ff212fab91d1039053c0eb5f2a00ce908840ccae7470a29e53206e5162a
  | 6, 1 => 0xfe7852c1fd74811af52c5de3f1abf7cbf0f58e2deeed61dceda59175ec665ca7e9ee6924e65c3040e5fa655add2f0abb
  | 7, 0 => 0xb7c0ca064b1eb46832a0c701135d4ff2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x37616a7df7323
  | 4, 0 => 0xe5b9bb24e48cf0e4928c9064e5ba9374e5111924e55519d4e4dc90d4efa6ab74e5c70374e52e0a34ab05ba54e562aa34e5551994948c9064e5566a34ef4e0a34
  | 4, 1 => 0xad251864e52e4a34e54e0a34ed55b954e5ba9234e48c90d4dd55b864cd560b74efa6aa34e5c70234ab052a34e5a2d234e54db954e55518f4e5251124e55518e4
  | 4, 2 => 0xab252064aadda994e5c2ab74dd55aa34e5b9b924ed551954dd551864cd560a34e5bb0b74e5564b44e54d1954ed560a34e5b99234e5bb4324dd55bb54e5091924
  | 4, 3 => 0xe5b91924e555e234ab251834ed4e4a34ab24f864ef05b924aa8cc864c3560b54e4dc7094e519b924ef563a34aadc7064e5bb0a34e5564a74ab191864e54e4a34
  | 4, 4 => 0xab460b54ef051924e48c7094e5191924e569b9e4e5562a34aa8c7064e4c11924e5551964ef5609e4e5564b34f9c69234aad51994e5c2aa34e525b914e4dcc924
  | 4, 5 => 0xe48c90e4f9a6aa34ab051824e56919e4e5561a34ab05aa34d1560b54e48ce924e3a19064e5563a34e5aeaa34e5beab74ab051864e56eaa34e5251914e48cc924
  | 4, 6 => 0xe4ed18e4d3551864a7251864e54e2234ab25ba04e5720a34e5562234e5051924ab05baf4e5251934e5beaa34ed561a34e5a1b8e4e5a74324ab3a0b54e5a1b9d4
  | 4, 7 => 0xe5551974e5b69a34e5567b74e5561234ab259864ab251a04e5aaab74e55518d4e28c9064e5554a34ef560b24e5a118e4d355aa34e555b87492e51924efbaab74
  | 4, 8 => 0xe5567a34e525d124eb560a34e5aaaa34fdcb8b24ed251924d105ab246e487064e525ba64e5253924e5551874e725b924ab1dbb54ef55b994e5a51924efbaaa34
  | 4, 9 => 0xe5566b74e5baaa34e5c69a344648706482dda924b5551864e5564234e5551884ab1daa34ef551994e51db924e5a1e37482dc9064e566aa34e55a4a34ab1d1864
  | 4, 10 => 0xef560a34e56919244654906482d51924e511b924e5564a44edc6aa34ab111864e51d1924e52e0b74828c9064e5c59094e5551984
  | 5, 0 => 0xe5564ac46bcaac946417949464872f2ab05bb55e5564a324bcb455828d79416eb892f292dce125e596ac946bca4a33c496ac982d51a80e5551994e355ba30cbcaac9628d7e72ab051ad5928ce065
  | 5, 1 => 0x1caaa31c9564b764196bd592dc32f2d355ba35e54e4b746bcb45546557bd5928c32f2ab324b7501251920c9569496e1979559d051af7e5562235ab25ba10cbf2ad2928d7e72aa8caaf2ab251945
  | 5, 2 => 0x1caac1469df95592797e72ab251af2cf564b75ab257230cbcaac16a8d79716e8c92f2928ce125ab25ba50cbcaac9888d6ac96eb432f2ab3a4b75e5260a324bcaac146197bf292dc92f2c3564b55
  | 5, 3 => 0xe555aa32ab564b246196bd5928c32f2dd560b75d1564b20cbcaac17a8d7955948c32f2cb4a4b75e5c6aa33cbcaacc928d7955a9251afae5560a35ab4a4a30cb564a342194072e3a19272aa8ca865
  | 5, 4 => 0xab25bab0ca03b5592dd3955928c32f2cf564a35e525bad24a038d5461930d592dc32fae5551955ab252a30cbcb4416ec94072a725ba72ab3a4a35efca4a324bcb2c96ec96ac97c8c32f292dd0925
  | 5, 5 => 0xe5564a304b564b758197952928c92f292dc9095e5251a124bcb755828d79496e4862f2ab1dba35ab25b920cbcaac96a8d7968ab25aad582dd1865cb564b70cbca4ae46497bf2e355baf2d0dd9155
  | 5, 6 => 0xe5564b714bc9ba324397968a0dd92f2b555ba35c3564a30cbcb45292dd6ab7465432f2ab25ea35f1569496ebca4be46497955928c2af2ab25bb65e52592324a03969aa8d0072a7251a5582ddaa35
  | 5, 7 => 0xab251920cbcaac9508d7a72ab251af7e5c6aa35e5564c046b564b86e194072e28c9272c325b925f9caac746bcaac96ebd4076ab251a7292dc90b5ab29ba30cbcb8d56e85795582dcf2f2dd55bae5
  | 5, 8 => 0xe5564b646ba2ac96e1979496e4882f7ab260b7501caac76e9caac46e8d7961ab24f2fce54a4a3501560b70c9caab73c5579416e8c92f2ab051995e5964b724bca4a324257949464862f292dd5925
  | 5, 9 => 0x1c9b921c9564b84619796892f91af2c3251925e5c6ad246bc9ba32a497971aa8d0af2ab0519e5f7caac946bdf95592c9405582ddaa72d14a4a35e5baac946bdf95592857e5592ddaad592dd1865
  | 5, 10 => 0xe5c70d56ebf39496e497455928c32c96eb89065e52519220bcb4496ec57bd593051a80e5563a3401560a30c9caaa33c557c72ab251afee5564b25e5564c646bcaac97e8d7e55928c32f2e3559235
  | 5, 11 => 0xe57eac96ebcaed592dd407246487200e56aaa34e5a24b564a02aa32a19396892dd62f2ab0519c5e525ba324bcb4496e49405582d51a72ab25199501caac46e8039416e492ac96ed432fcab25aa35
  | 5, 12 => 0x1ca0a3249caad282dd7963ab25bad592d51865e5560b742bca4bb464979496e4832f2e386aa35e5569c946bf394946497955928c72f2bd564b75e592ac96ebd7955928d7bf2aadcaa80ab291864
  | 5, 13 => 0xe586ac942bcaab742557955928c22f2bf564a35e576ac946b564a30c157971aa8c92faab251865e525bb524bcaac16ec94055928c3255928c3025e5a24a324bcaac964257bf2ab051a80e5562234
  | 5, 14 => 0xe5a2ac164bcaad2828d7955828d0af2dd55ba35e5251920cbcaac946697cf2ab251af2bd564a35ab25baf0cbcb0d592c9795582b91ae892dd9065fbcaac946bdf95546557d7292dc9280e48ca924
  | 5, 15 => 0xe586ac16ebcabd592dd7bf2a7251af2ab0519b5f5ca4a324be2ac96ed57e72e3551af2ab491955efcaac946bcaaa34255795582b51a80e5251924e582ac96ebcaac17c8d79496a8c92f2ab059235
  | 5, 16 => 0xe5564b718bcb055928d7952928cf280e5baab74e52542324bcb0d56e556ac96e7832f4e5251925e5560b724bcaab746657965ab05baf2ab25ba55ef560b746bcb8e8aa8d7955648caaf2d1559155
  | 5, 17 => 0xe5564a546bcb8d56a8d795592b51af2aadd18e5e58aac96ebcb0d5828d64b7464832f2ab259235e55eac946bca4be46797971aa8c32f2d125ba85f1ca4b724bcaaa324397955a0c91af2ab4a4a35
  | 5, 18 => 0xe5a2ac16ebcaac946314072aadcca00e5baaa34ab05bae0cbeb971aa8d6ac96e7032f2c3551955ab2519e0cbcaac146497966ab25bad5928c301501deac16e9cb0d592dd4072ab19ba72ab460b75
  | 5, 19 => 0x1caac6469564a30c117e77ab251af2ab460a350125b920c9caac96ea979559d05baf26eb890e5edcaac946bcb655a48d7955465492f2ab25b905e5564a300bcb8e86ec96ac16ed572f2ab05ba35
  | 5, 20 => 0x39556e393966ab251af2ab263a3501deac1469cb0d5928d6ac9828c32fae5564b25
  | 6, 0 => 0x1eb95592dd4000e555195401caac96ed54072d1564a3501ca4b75c494000e5560a3401caac96e19407ce5564a3501caac96e8d4072d1564b75000395582dd395592ddaa3601f395592dd405592dd706501caac94649795592dd1866
  | 6, 1 => 0xefcaac96e8d8000ab25b86401ca4b746494072ab25b9e5e5564b75c49b965ab25bae6e5564c16e8d805592dd186501e395592dd4072d125bb2501eb955928d4000e5564a34e5564b764b98072ab25aa35e5569496eb98072ab251865
  | 6, 2 => 0x1caac94671795592dd706601caac9828d4077e5564b7500039496e49395592f9ba36e5564b7648db968ab25bb260002ac946193955a525ba36e5564b75c8db968ab25bae601caac16eb94072ab25b9c501caac946797e72ab25bae6
  | 6, 3 => 0x1caac9648d4072d1564b2501caad2928d4072ab251a15e5564b746498072ab25723501caac96eb57961ab25ba3601caac96ec94077e5564a35000394946490072ab4a4b7501caac96e857d72ab25bae6e5564b76ab98072e355ba35
  | 6, 4 => 0x1cb0d5928d4072aadd195501caac96eb14072ab25b92501caac16e8d4072cb564b75f9caac96e8d8072ab25bab5f1caac96eb98000e5c6aa3401cb0d592dd4072ab25f235
  | 7, 0 => 0xe5564b75ca03955928d0072ab25ba72ab25ba35
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000c00000c0000000c00000c000000000000088000000880000800000008000004c0000004c0000440000004400000c00cc00cc00000c000000cc00000000cc00cc00000000cc000000000000c000c0000000008800cc0000000088008800000000440044000000000000cc
  | 1 => 0x44000000440044440000004400004000c0004000c040004000400040400040000000000c00cc000c00cc0c000c00cc00cc0c000c008c008c0c000c004c004c0c000c000c00cc0c000c000c000c0000cc00cc00cc0000cc008800cc0000cc000000cc0000cc000000440000cc00000000
  | 2 => 0x80008000cc00cc8000800080008080008000000000800000008000004c004c004c004c4c004c000000004c000c004c000c4400cc004400cc4400cc004400444400880044008844004400cc00cc44004400cc004444004400440044440044000000444400440000000044000000cc00cc
  | 3 => 0xc0004000c00040c0000000c00000c00000000000008c000c008c000c8800cc008800cc8800cc008800888800cc0000000088008800cc00cc880088008800888800880088000088008800000000880044008800448800000088008888000000880000880000000000008000c0008000c0
  | 4 => 0xc800c000880000c400c400440044c400c000440000c4004400c40044c4000000440000c000c000cc00ccc000c000c000c0c000c000c00040c000c000c00000c000c000800080c000c000800000c000c000400040c000c000400000c000c0000000c0c000c000000000c0008000c00080
  | 5 => 0xcc004400440044cc004400000000cc004000cc0040cc004000cc0000cc000c00cc00cccc000c00cc000ccc000c000c000ccc000c00000000cc000000cc00cccc000000cc0088cc000000cc0000cc000000880000cc000000440000cc000000000000c800c800880088c800c000c800c0
  | 6 => 0xcc00c000cc0040cc00c000cc0000cc00c000c400c0cc00c000c000c0cc00c000880080cc00c000440040cc00c000000000cc008800cc0088cc008800cc0000cc008800000000cc008000cc0080cc008000cc0000cc008000800080cc008000000000cc004400cc0044cc004400cc0000
  | 7 => 0xcc00cc00cc0088cc00cc00cc0044cc00cc00cc0000cc00cc00c00000cc00cc00880088cc00cc00880000cc00cc00800080cc00cc00440044cc00cc00440000cc00cc00400040cc00cc000000cccc00cc00000080cc00cc00000000cc00c000cc00c0cc00c000cc0080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5000402488089005000402488089000000000000000810a00149000820000000000000000c1ffc074fffc8ff40f5c0606ffc0dfc1ffc074fffc8ffc1ffc074fffc8ff0051c0402dec0cb0000000000000000050004024880890051c0402dec0cb0000000000000000051c0402dec0cb0051c0402dec0cb
  | 1 => 0x51c0402dec0cb000000000000000005000402488089005000402488089000000000000000cfffc57ffffceffcfffc57ffffceffcfafc53fdb74e76cfffc57ffffceffcfffc57ffffceffcfafc53fdb74e76c1ffc074fffc8ffc1ffc074fffc8ffc1ffc074fffc8ffc1ffc074fffc8ffc1ae0034d210834
  | 2 => 0x3051fac02def1cb30003a80000310030003a80000310030003a800003100cfffc57ffffceffcfae053fd210e34cfafc53fdb74e76c1ffc074fffc8ffc1ffc074fffc8ff810a0014900082040f5c0606ffc0df40f5c0606ffc0df40f5c0606ffc0df40f5c0606ffc0df40a4002042100140051c0402dec0cb
  | 3 => 0x30503ac0248b18930003a80000310030003a800003100ffafffbfdb77f76fffffffffffffffffae3fbfd213f34ffae3fbfd213f34bf5bffdfbdeffebbf0a3f9f9003f20bf0a3f9f9003f20bf0a3f9f9003f207ef5ffeb6fff7df3e003f8b00037003e003f8b00037003e003f8b000370030503ac0248b189
  | 4 => 0x3e003f8b000370070f5fae06fff1df30003a80000310070f5fae06fff1df30003a8000031003051fac02def1cb30503ac0248b18930503ac0248b18930003a80000310030003a80000310030003a80000310030503ac0248b18930003a80000310030503ac0248b18930003a80000310030003a800003100
  | 5 => 0x7ef5ffeb6fff7df7ea43fab42137143e503fcb248b7893e003f8b0003700fffffffffffffffffafffbfdb77f76ffafffbfdb77f76ffae3fbfd213f343e51ffcb2def7cb3e003f8b00037003e003f8b00037003e003f8b00037003e003f8b00037003e003f8b0003700bf0a3f9f9003f203e503fcb248b789
  | 6 => 0x3e503fcb248b7893e003f8b00037003e503fcb248b7893e503fcb248b7893e003f8b00037003e503fcb248b7893e003f8b0003700bf0a3f9f9003f20bf0a3f9f9003f20bf0a3f9f9003f203e003f8b00037003e003f8b00037003e003f8b00037003e003f8b00037007ef5ffeb6fff7df7ea43fab4213714
  | 7 => 0xffae3fbfd213f34fffffffffffffffffae3fbfd213f34ffae3fbfd213f34ffae3fbfd213f34ffae3fbfd213f34ffae3fbfd213f34fffffffffffffffffae3fbfd213f34fffe3ffff69bfbdfffffffffffffffffae3fbfd213f34ffae3fbfd213f343e503fcb248b7893e003f8b0003700
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcea3629e0bca1b90621209c03481b10201200c02481b0142104b823089610421009803081211200242420408d0020020040040090fdb657f27986c4b142004b02100841fdb657f27986c4be9965342588640acca242920982009543654b23186c41543654b23186c41a9800340480000a142004b02100841
  | 1 => 0xa9c88b41cc3120ea9c88b41cc3120e8ea9a29d0f591b98a88a2050c510980208a005045109037753dfcf36cff7fdf65ff2f9a6e4f75765df2f1a6e47b9d41f60f824e4e35741df0f124e4731541d60f024e46ffb777fe7bcedfb563774be33cedf1162124bc23489f10201200c02481b00201200c02481b0
  | 2 => 0xfdb757fa7b8ed6b4423409a038a121000100080208120400240020082000bbdcbf65fc75ede0248a8058471294b9dc9f61fc35e4ebfe9affdef79bffabc9ab4dce793bebde98ff9ef39b6ffffefff7fdf7edfebdefb47dcf769eabc8ab45cc7129e0248a80584712940248a8058471294fdfedff3fdb7e4f
  | 3 => 0xca8ae2070cd3098c88ac2030c9300800088001041100071565d62f0a6e46563774be33cedf1563774be33cedf10201200c02481b0fdb757fa7b8ed6b543754ba338ed614017500a128e5200001000802081204216700610c6490543654b23186c414016500210864000000000000000004623609e03ca1b1
  | 4 => 0x421ff00f16df5b0abc9ab4dce793beabc9ab4dce793beebcaeb47ccf329ea9c88b41cc3120effbff7ff7fdfdfbceabe29f0fdb1b9ca8be20f0edb1b8ca8be20f0edb1b8462be09f07db1b1420be00f06db1b08a89a20d0e591b88a89a20d0e591b80629a09d07591b10209a00d06591b0ccabc29b0f9b129
  | 5 => 0xabc8ab45cc7129e0248a8058471294ebdefb47dcf769eebdefb47dcf769efdfedff3fdb7e4ff9dedf63fcb7e4e315c9d61f435e46004888018431204fdfedff3fdb7e4ffdfedff3fdb7e4fe9dedb43dcb760e405ed80394b7604a9c88b41cc3120e004888018431204563ff4bf37dfdf1cebff29f1fdf5b9
  | 6 => 0xebdffb4fdeff7beebdffb4fdeff7beefebebdfcffb3bfceebea9f8ffb3bd467ff89f97ff7b5abc9ab4dce793be0249a80d86793b4fdffdffbffbff6fe9dfdb4bdebf72e004988098639324edffdbdbdfbf72fe9dfdb4bdebf72e446bc89b87bb325004988098639324ebdefb47dcf769eebdefb47dcf769e
  | 7 => 0xfffffffffffffffebdffb4fdeff7beebdffb4fdeff7becacbea0f8efb3bc567ffcbfb7ffff5425ff80f96ff7b4466be89f87fb3b5abc9ab4dce793beabc9ab4dce793be8ac9aa0d8e793bc1669acbda779bf50669a89d87793b50249a80d86793b4effffbdfdfff7bfeffffbdfdfff7bf
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2040c00081020001840c00061020001440c00051020001040c00041020000840c00021020000001400000040000000c0000002000000040000000
  | 1 => 0x212480c008d1030023040c004d1030013040c004910300124408004810300120408000e1030003440c000c1030002840c000a1020002440c0009102
  | 2 => 0x1213080c384c2030e12480c380a2030e01880c38022030a13080c28492030a01880c28062020a00880c28022020600880c180220205010808084c203
  | 3 => 0xd012480f40062039113080e44062035123080d440e2035023480d400d2035002880d300c203
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 127 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 31 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 127 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 127 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 127 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 127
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
  | 4 => 139
  | 5 => 368
  | 6 => 41
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x77da3152761ba3a075160ea57386bea272dbcc9771c2156a7138be7f70c828b3701c4375701030de6d13fef36ada11c766822577665f95c76543227d6336ad6e5e48b8155d9db63959f9d2c758f7ee50552575c853720a0852f3469e52eff59e525c246051aaeb5c50a302f54e74f5924b1eb468472b92c84330d452432fc70d41a42535417be56040adc95b407a00e93f318cd73d1566033b664d813b4e01783af41ca139f5f6e538dcece53691f08235f7082b35568d253535e59032a0c70129d365ed28b6f2a326b39f7022e8601a22d014111e14031b1e123f241cc59c6219e64cec13ce892012eecb60115578861039053c0eb98b7005debec30261c22b
  | 4, 1 => 0xe6cc45c8e6796f1ee65c3040e55fb7f1e3d2cfa4e2619d92de77b44edbb77cc1db72f39edb241910da3ddd4ad4f0d677d451b948d2e3fd97d228e012d09408fdd02ffdedcdde42d9ca202be6c3bda0f1c2a62ba9bfe42f08bebc56efbb8c42b8bac9354fb98b9c6db417a370b2cf2f5eaeeba3ffac7e3187a8d38817a76641a1a6c214b0a6b5089da67f4d11a63e6988a538257ca3c3752aa028d1a99f23eb9d9c35b0099b65532a98836565968602a1966db698965ecea0943baa1890581eb990559ab08febb0748b59b9fe8a60aa668a4002d1889a30dc87c48b0187aae4428533c00984ae86c683d6a7c383b7c2a27f479c077edd832e7ed8a5ee7cfd356f
  | 4, 2 => 0xffe91c1bfec31658fc9ea2d9fc50bd0bfb4886c9fadf8af9f2e53e8eec9a07f4eb77d3d9e9820bece8adeb54
  | 5, 0 => 0x2908fe6828c159bd279de08b272a4caa268ed70426288d392599e1d124e1e63024afeae9245fefa022e8601a22d014111fe7e9651e5c6c0f1ddca3f01cb7f8291ae7cd5f1abcc8fc1a2abff919bb3a9518109ad71782271b1657da4916437e39160157da16006ec215759db513b768aa1368f678135d4ff213556e0b13204ac612fab91d12b62c161289e97a112cfadb10cf12f610cc8eed103fbe611039053c101fb2fa0f6a2e520f07977d0eac5f430e10e99d0d519e960d1bf46a0ce908840ccae7470c63f8c90ab6f70e0a878d700896c7640770286106a1ea85061c3f6205aab446055eb68904e44a0e044d9c0003c0cb74038c9d0203235909000be1f7
  | 5, 1 => 0x52fe45de525c24605214f0875097afa8508e29794ee597474e9fea1c4e5537164e4ea5a44cda92724cce8e4e4b437a084b1eb4684aa93a6c4980da174801a3964792daa447863791472b92c845fa81e745c10a9345372f3a4492ed60446b62b8433447a442d54c1b4266a45a41e2021c417be56040ca66fa401bcdf23f318cd73d2dd8503bf0028d3b4e017839e9e8e0384ebfdb3826757a38103c123684938a35d0b83d359029ec3535e5903406cb963318ad5132a8ad6032a0c701321e293b31917d952f83b62f2f14ed3d2eada5612e2667b42df969af2d7c94802c46ef532b9e382d2b78a6842b5e6c8d2b34197d2b07d6e129aae842294a7c54291f016f
  | 5, 2 => 0x90aff9799069d9bb90559ab08e77310e8d3092bb8d1a59538ce973a38c95b6d88adad57e8a2addb4889d15ea87aae44287a3d87f8728467c8549eebf85091f20848dd37081ae8c2480c41b68806010587ff075437f479c077deea28d7ae6c9337ac3dc0279fbdd1e796b781e7899ac6b786c869377da3152763fc36d71c2156a71ba0af9716fafa0705142436c7c181d6b7c33456ada11c76a2965a768f2d2a968eabf6168ca006a66d3247d660b6a7b65587fd96449c3e16420073263c1676f632314fa62b8c35361fec77e61f325c560b4c0b3608df66b601bbf045e246cdb5cae43f25c928181599d812d59982cc7593156e657d354dc56c43f43546deff4
  | 5, 3 => 0xb5b531b4b5acd9cdb4fcf012b3cda866b38caa23b2f9bc82b1124862b0fe6d94b0d98cd8af24999eae9acbcaae5dc69eae3834f5ad75ec8dacfe222bacfa4178ac60f435ac555eccabadde99ab492967ab299f5baa838ebbaa6776a8a9da59c9a9bfb23ca92de6e0a826845ca80b0c36a808631fa7f01716a7b1b084a67ac995a63e6988a59846baa4893225a35f5457a347084ea32158b6a11b0351a058245ea0391cfc9f15b4409d0bc0d79cdc46699b0ebcbc9afc0c1c9a414c7b98e5931d98c5e3a79880802d986e62aa9694b66e966c8ff493e306ce93d771659364b69a934518089341c96992df329492abb1f492446b449205a15491e965859124e85e
  | 5, 4 => 0xdedc2330ddaf386ddd2f0abbdbc328f3db253620db024795dacbb7a8da70c704d9049304d81a6528d77c2765d70f25f5d6e4635ad67d8dcfd5e42d3dd5cdb3a9d56b1cd4d45d5e25d2d3189dd2c49c1ed10e3415d03eb76dce7df3a9ce75955fcdde42d9cd7add79cd35cf4ecd2612cecc421b8ecbe8d51acb8dc6bec9fe9ae2c99035c9c936e587c909e5dac8e28b5ac87bc509c7a28705c7463be3c6dbb405c69be865c4f6122fc4b11d54c42bcc00c2e6f103c1f2d99dc166a412c1660911bf9c77c1bef44ce5bef3cf63bdf3db0ebd4fc642bbdd41bebbc4f5b5bb9f461dbaa961ccba55e895b9d88360b835b8ebb8308fe7b7c0ca06b793a1a7b6d1ea2b
  | 5, 5 => 0xff80ae47fda81745fd74811afd11ea45fcfa3457fcbbcdc5fb2dd97ffa44a98cf9be739af8bd759af851258ff8411bf4f802af0df70039acf6e2186ff5f15674f5e7df63f52c5de3f4c1e8c5f3fdb2dff23909a7f1abf7cbf018d9fdeefb7b36ee621aa4ee617e89ed8af330ec651daaeba2287ceb510604eb080277ea8146bfea341c47e9d338a6e702c0e0e6f919b4e65c3040e5ba16bae542ab9ae52a29dee4c008f5e466c281e3814e4fe37c4910e2afec18e187d341df438f0bdef7a9e0
  | 6, 0 => 0xf3b7420ed3753a1bcdde42d9c4b11d54bd303f17b7c0ca06b5acd9cdb38caa23a1d7fb2e9fb7cb849e0c4f339d2eec669b0ebcbc90aff9797deb75577bcb45ad7b68aed87a4c60e87493fa5671865fac66d3247d5b8064f357f0243752fe45de508e29794e5537164e028e5f49d120594801a39638103c1232a0c7012f83b62f2f11c007224eef6b202ebfc11cb7f82918ccc503168d412e162aaa5915cffc7e10403f20
  | 7, 0 => 0x9b0ebcbc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xd061b1dab141086c06cd2b81002880886104d460461c61444a8000185906081164e448c31a0e2dd121461441426c6006
  | 4, 1 => 0x14c7e6c82884124141900dc431a9214a49458861228848921a4053004a809011a63019249c4185906916042a521a4105
  | 4, 2 => 0x3118402c1a2be6162
  | 5, 0 => 0x460a201618031048240000d10001238148510530414730244208090c49b18628c00009e48090090604104018c146110
  | 5, 1 => 0x8218619011a0001421c108618618018110610a14130518688619730470454a1861800c5102182194002180306180885
  | 5, 2 => 0x6c831215230614a01618514148410c0861800050001921120410051861811441810103861811850420081012845c0186
  | 5, 3 => 0x600218e0803821822862120063210061411866574821414e411208c0011809022c6146140182180180180000142006
  | 5, 4 => 0x5718c14416228008428600000608140618568010100230118e08e1861863016223cc11200421d0241a2106146109004
  | 5, 5 => 0x618a48500510148085948418848c493486004382046105102019192042006485006205
  | 6, 0 => 0x8208208618208008208618a040046002086081086083086082086000086
  | 7, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_214 roots_214 4 s ws hint
  | 1 => checkCutEntry dom_372 roots_372 4 s ws hint
  | 2 => checkCutEntry dom_402 roots_402 6 s ws hint
  | 3 => checkCutEntry dom_422 roots_422 7 s ws hint
  | 4 => checkCutEntry dom_426 roots_426 4 s ws hint
  | 5 => checkCutEntry dom_434 roots_434 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_435 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_214 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_372 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_402 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_422 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_426 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_434 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_435 goalM u ys) : RunD dom_435 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_435 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_168 : ∀ i, 168 ≤ i → i < 173 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 168 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 173 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72)) (range_split (range_split z4_96 z4_120) (range_split z4_144 z4_168)))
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
private theorem z5_312 : ∀ i, 312 ≤ i → i < 327 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 312 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 327 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144))) (range_split (range_split z5_168 (range_split z5_192 z5_216)) (range_split (range_split z5_240 z5_264) (range_split z5_288 z5_312))))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 4 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 0 = true)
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
def RootG (s : Nat) := ((roots_435.map (· &&& dom_435)).sublists.all
  (rootCheck dom_435 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_435 roots_435 goal_435 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_435

theorem low_435 : Lower dom_435 roots_435 goal_435 8 := S_435.noCircuit

def dom_443 : Nat := 0xcccc0000cccc
def goal_443 : Nat := 0xccc00000cc88
def roots_443 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_443 : Lower dom_443 roots_443 goal_443 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc00, 2, 10)] (by decide +kernel) (by decide +kernel) low_426

def dom_453 : Nat := 0xcccccccc00000000
def goal_453 : Nat := 0x44ccc000000000
def roots_453 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_453 : Lower dom_453 roots_453 goal_453 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888800000000, 50, 51)] (by decide +kernel) (by decide +kernel) low_65

def dom_454 : Nat := 0xcccccccccccccccc
def goal_454 : Nat := 0x44ccc0cccccc88
def roots_454 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_454
def pairsG : List (Nat × Nat) := [(2, 10), (6, 7), (2, 18), (34, 50), (34, 42), (6, 22), (34, 38), (35, 39), (2, 3), (6, 14), (35, 43), (6, 38), (55, 39), (51, 50), (51, 19), (58, 50), (59, 27), (62, 30), (63, 31), (58, 42), (62, 54), (35, 3), (55, 54), (55, 23), (59, 43), (62, 46), (58, 26), (63, 47), (2, 19), (6, 30), (6, 39), (34, 54), (2, 50), (2, 14), (34, 46), (2, 38), (35, 47), (2, 11), (2, 42), (6, 46), (34, 43), (6, 23), (2, 7), (34, 39), (6, 54), (2, 22), (6, 15), (2, 26), (58, 54), (58, 27), (35, 19), (6, 3), (34, 18), (35, 50), (34, 10), (51, 54), (51, 27), (51, 23), (58, 46), (35, 38), (35, 11), (55, 31), (59, 47), (62, 31), (35, 42), (6, 10), (51, 39), (58, 43), (58, 30), (35, 7), (34, 3), (6, 18), (51, 43), (59, 31), (55, 47), (62, 47), (58, 18), (59, 50), (63, 39), (63, 30), (59, 19), (55, 7), (51, 18), (63, 43), (58, 10), (62, 26), (55, 22), (59, 11), (62, 22), (59, 42), (51, 3), (55, 50), (55, 19), (62, 14), (63, 46), (62, 50), (63, 27), (63, 54), (63, 23), (62, 42), (55, 38), (59, 26), (62, 38), (63, 15), (2, 46), (2, 23), (2, 54), (2, 27), (6, 31), (2, 15), (34, 47), (2, 30), (2, 39), (2, 43), (6, 47), (34, 14), (35, 46), (35, 23), (34, 19), (35, 54), (35, 27), (51, 47), (35, 15), (34, 11), (6, 26), (58, 47), (6, 19), (34, 7)]
def r1sG : List Nat := [0x2, 0x6, 0x2, 0x22, 0x22, 0x6, 0x22, 0x23, 0x2, 0x6, 0x23, 0x6, 0x37, 0x33, 0x33, 0x3a, 0x3b, 0x3e, 0x3f, 0x3a, 0x3e, 0x23, 0x37, 0x37, 0x3b, 0x3e, 0x3a, 0x3f, 0x2, 0x6, 0x6, 0x22, 0x2, 0x2, 0x22, 0x2, 0x23, 0x2, 0x2, 0x6, 0x22, 0x6, 0x2, 0x22, 0x6, 0x2, 0x6, 0x2, 0x3a, 0x3a, 0x23, 0x6, 0x22, 0x23, 0x22, 0x33, 0x33, 0x33, 0x3a, 0x23, 0x23, 0x37, 0x3b, 0x3e, 0x23, 0x6, 0x33, 0x3a, 0x3a, 0x23, 0x22, 0x6, 0x33, 0x3b, 0x37, 0x3e, 0x3a, 0x3b, 0x3f, 0x3f, 0x3b, 0x37, 0x33, 0x3f, 0x3a, 0x3e, 0x37, 0x3b, 0x3e, 0x3b, 0x33, 0x37, 0x37, 0x3e, 0x3f, 0x3e, 0x3f, 0x3f, 0x3f, 0x3e, 0x37, 0x3b, 0x3e, 0x3f, 0x2, 0x2, 0x2, 0x2, 0x6, 0x2, 0x22, 0x2, 0x2, 0x2, 0x6, 0x22, 0x23, 0x23, 0x22, 0x23, 0x23, 0x33, 0x23, 0x22, 0x6, 0x3a, 0x6, 0x22]
def r2sG : List Nat := [0xa, 0x7, 0x12, 0x32, 0x2a, 0x16, 0x26, 0x27, 0x3, 0xe, 0x2b, 0x26, 0x27, 0x32, 0x13, 0x32, 0x1b, 0x1e, 0x1f, 0x2a, 0x36, 0x3, 0x36, 0x17, 0x2b, 0x2e, 0x1a, 0x2f, 0x13, 0x1e, 0x27, 0x36, 0x32, 0xe, 0x2e, 0x26, 0x2f, 0xb, 0x2a, 0x2e, 0x2b, 0x17, 0x7, 0x27, 0x36, 0x16, 0xf, 0x1a, 0x36, 0x1b, 0x13, 0x3, 0x12, 0x32, 0xa, 0x36, 0x1b, 0x17, 0x2e, 0x26, 0xb, 0x1f, 0x2f, 0x1f, 0x2a, 0xa, 0x27, 0x2b, 0x1e, 0x7, 0x3, 0x12, 0x2b, 0x1f, 0x2f, 0x2f, 0x12, 0x32, 0x27, 0x1e, 0x13, 0x7, 0x12, 0x2b, 0xa, 0x1a, 0x16, 0xb, 0x16, 0x2a, 0x3, 0x32, 0x13, 0xe, 0x2e, 0x32, 0x1b, 0x36, 0x17, 0x2a, 0x26, 0x1a, 0x26, 0xf, 0x2e, 0x17, 0x36, 0x1b, 0x1f, 0xf, 0x2f, 0x1e, 0x27, 0x2b, 0x2f, 0xe, 0x2e, 0x17, 0x13, 0x36, 0x1b, 0x2f, 0xf, 0xb, 0x1a, 0x2f, 0x13, 0x7]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x232323030303, 0x333333030303, 0x373737030303]
def goalM : Nat := goal_454 &&& dom_454
def NN : Nat → Nat
  | 4 => 4
  | 5 => 42
  | 6 => 101
  | 7 => 53
  | 8 => 10
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe9d137b6c5e6db5e7b3f8a0062aa2bc9
  | 5, 0 => 0xff42dcb9eb6f7e7be297c6d3e1369b9de0365c47d88b036dd26ddd0bb9064d81b6b68d49aa3d8eefa6a0e19aa2ec5d5c9cb3c4eb9ac9a1ae96f27531958f0ae994d866a594a3e4d186c3574b8669e8a68003612a6e1ab34a63f42ef162301cd75bf9903c5582ff255427757b4f18c2d447ae772143c5b36b4048aff83a7b9d182e9106a5240015531c8bf4441afa2c7b13a295c1130521db0fcb69440ca999c60c2a199f087cefbb
  | 6, 0 => 0x9ecec6d999fb4a1a913ab9499122d74f8e9150fb8e4708908e0fb8218c24f2ca8af001568983cda1847300c1831777177fcb03927f7d91437dd7bd917d8f6c217bcf84b27a5ad2b3769e78bd76491125760ca3ac715c19556f4d472a6993a5526974469865eb0acf62206dcf5a72baa259f121c85750eb2455a4c9935452db1f4bac6d39460004bd439fb7323ebb6ae03dd85c483dbd03233ba458aa39c5fb62303cbb7a2be3e5e62bb7f0c2231378522205b36121e3e8f321a0a0952186333a1fed08e81e71a2c81e5649a31ce572261bb4e28a1ab4f9fe14856bb81437f969137d8bde10269d390b91b2cb0979085207048d840374671d01b69a0d015ddea7
  | 6, 1 => 0xfc686f29f98ca06af256ce3def746220ede71d08ec2af94bead28c96ea37b34ae7964c31e4bb3818e2817751e1109f64dc2c5312dbe20aa7d6380992d60c738fd2fa0568ce806388c9937535c676d610c5e289c7c5e276cdc0f06283be504322b9698b6db80c62f2b70f48afb41b97f6b1f653eab12e8253aee54f0ca57d5590a562e74aa298f360a1eddd369ff629f89f5aef36
  | 7, 0 => 0xfc9da548f4d28b63efdd1be5ed4044bee9465bf4e8598d09e3641d8be163c2bee0e65586d938a259d8b7097fd46d572ccdbec875ca7254f0c6974351bd815297bd604d09b88be319acc7bf2da04c1af19bab59dd924373958962bc3e85ca753b8497840b846d4cc0807c81c4781e85b16cad04bf6a945a466918f42668fd9b01665c33e85f2cbd165af23ac95ad3e7825aa7f25e5a374d9850d3ea8f4f5d6ba14d464b3f426d8d7a36d24aa935f48f2035d530663579ddf4301113992b70528526d3a47020b3c4ed1927b4e61000a1000b1c54ae
  | 8, 0 => 0xc1337531b4ba76d7a5998c2797ed9c9d89e23c65680c43ab55c3a60c2b8da6e40828a3f503333477
  | 9, 0 => 0xd4898dc3
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | 9 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xc6d7dd4bab85b4ae16c04b5d2404
  | 5, 0 => 0x9e168f01583cb2405c6785a3d6e6922425698549016169218059e16921d5a5cf24059e285a496ea8f2c95a9d68901617184805a9a3c901616985405baa69525616983405
  | 5, 1 => 0xbab85a416ea1a4895aa13cb0171a9f75a5c6a7da3d6285b600568f309016e85a4815b9a60d2571a9f48b579a3c9015a489180568f24501676922475ae1690015a64f2405
  | 5, 2 => 0xa922c9016e69838959e385a496e85a3c25ba285b616eaa16955ba768f257185a48259da48901719da4895
  | 6, 0 => 0xa617da4806698592240685a60f2406c2ea9a48969216984806ba169854967da612240685a6522406baa85a3c0602e85a4825ba56984876ba995f6926c6eaa168f69a16984806baa85a4d2602e9da4895
  | 6, 1 => 0xbaa95f692685a612440689a612240602a6922405b9a6164876ba16983c76ba985f68f6aa585a4806b9f6983c96bee6983c96ba285a60f6b9a615247685a6121c060216993c05c2e6985896baa6922476
  | 6, 2 => 0xae285a48068a17da61260319e169258a16984006baa6922406b9a60f247602ea216925c6ea9a48966984d22406b9a6154896aa17da480602ea9a3c95baa85a483602e85a61556984891c06ba36984896
  | 6, 3 => 0x2e9e168f5ba46984896aa285a4806ba785a489601a60f2405ba2698489685a6120c06ba569848a602e69854959616984c0601a652240502785a480595f69848069616994806baa85f68f6ba16985126
  | 6, 4 => 0x31a9f6925ba285a6106ba16983ca6c6e6983c96baa95a4896aa16934806b9a613489685f6983c06b9a61448969626984806c617da60f6ba9921692685a6122806baa8e16926b9f6984836ba16984886
  | 6, 5 => 0x95a612240685a6164806baa85a3c96baa9216926ba785a4826ba169848468a16983c0602a85a3c05baa8a1692669848a24068e16984806b9a6122486aa16922406c6385a6126bab8a16926b9a60f2406
  | 6, 6 => 0xba79616926ba589a6126bac9e16926ba16985476baa85a4876
  | 7, 0 => 0xba585f69849c00216994805ba58e169849c085a612240602eaa16920180ba56984896031baa85a498085a613480602e85a61649ae85a6122477c2e85a61225c002eaa168f502e8e16984980baa85a489602285a612018002a85a4805
  | 7, 1 => 0x2e85a60f018002ea9a4895031ba16983dae85a612240702eaa585a4980ba16984d26c6e85a61225c0ba1698487602ea617da4980b9a616489602e85a60f2580ba485a612602e7da61225800216983c0502fb9a6122580ba285a6126
  | 7, 2 => 0x31b9a61225b1ba585a612702e860698498085f6984806000b9a60f2540ba1698483603185f698498002e9e1692502e95f69849ae9616984897000698489016e9217da612702585a6120180baa85f692602e6984891d80c2e6984896
  | 7, 3 => 0xba17da60f602e69848901ae961698480702e85a6122980c2eaa16926
  | 8, 0 => 0xba16984806c6e85a612602e85a60f5ba169848960216984805c2e85a612602eaa16925ba17da612602e6984895ba585a6126
  | 9, 0 => 0x2e85a6125
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4444444444444444444444440000444444440000444444440c0c0c0c0c0c0c0c00cc00cc00cc00cc0000cccccccccccc0000cccc0000cccc0000cccc000088880000cccc000000000000c0c00000cccc0000c0c00000c0c000004444cccccccc000044440000444400000c0ccccccccc00000c0c44444c4c00000000cccccccc
  | 1 => 0xcccc000000000000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc88cc00cccccc00cc88cc00cc88cc88cc00cc00cc00cc00c0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0000000008888cccc8888cccc8888cccc888888888888cccc0000000088888888cccccccc888888888888888888880000cccc00008888000088888888
  | 2 => 0xcccccccc0000cccccccccccc00000000ccccccc0ccccccc0ccccc8c888888888ccccc0c0ccccccccccccc0c0ccccc0c0ccccc0c0c0c0c0c0ccccc0c088888080ccccc0c000000000cccc8888cccccccccccc8888cccc8888cccc888888888888cccc888800000000cccc0000cccccccccccc0000cccc0000cccc000088880000
  | 3 => 0xcccccccccccc0000cccccccc88888888
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf84fff48a13018da845bffeff61a8b7ff84fff48a13018da845bffeff61a8b7f7007bf48a130189a840bf6eb761a8b27affbef200695337d5ff7ad7f9529e5dddfffff101c4605e73bfcfffff0e07fffddffff00000000e3187cfffff0200fffddffff00000000e3187cfffff0200fff8df840000000006118740914802004d88df840000000006118740914802004d85007bf00000000820008f6eb70000b2750041000000000820008528060000a22d84fff00000000c20058ffeff0000b7fd84fff00000000c20058ffeff0000b7fddffff00000000e3187cfffff0200fffddffff00000000e3187cfffff0200fff5007bf00000000820008f6eb70000b27
  | 1 => 0x220000ffffffff1ce78300000fdff000700410fffbfbfe9ae40b52806fdf9a2227b000ffffffff3dffa700100ffff480220000ffffffff1ce78300000fdff000220000ffffffff1ce78300000fdff000200000efe3b9fa18c40300000f1f80005007bfdff96acc82a008f6eb7ad61b27500410dff96acc82a00852806ad61a22000000dff96acc00a00000000ad61000dfffffb75ecfe7e77bfcfffff9e57fff8ff840b75ecfe7657bf4091489e574d88ff840b75ecfe7657bf4091489e574d857b7bfb75ecfe7a77bacf6fb79e57fa707b000b75ecfe7257ba4001009e57480020000b75ecfe7046380000009c57000020000b75ecfe7046380000009c57000
  | 2 => 0xffffffffffffffffffffffffffffffffaff840ffffffff7dfff709148ffff4d8720410ffffffff9ee78b52806fdffa2227b000ffffffff3dffa700100ffff4807207bfffffffff9ee78bf6eb7fdffb27720410ffffffff9ee78b52806fdffa22720410ffffffff9ee78b52806fdffa22220000ffffffff1ce78300000fdff000220000ffffffff1ce78300000fdff00077b7bfffffffffbfffaff6fb7fffffa727b000ffffffff3dffa700100ffff48027b000ffffffff3dffa700100ffff48027b000ffffffff3dffa700100ffff4807207bfffffffff9ee78bf6eb7fdffb27220000ffffffff1ce78300000fdff000220000ffffffff1ce78300000fdff000
  | 3 => 0xaff840ffffffff7dfff709148ffff4d8aff840ffffffff7dfff709148ffff4d8
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1098857aeb74b0930cf1b0cfa65aaa7d0098055aea1020030ce110cf8258aa5910888422a974b09200f1b003a452a22d594208299ebd31cb117e81611529e51dc0e106569d4770e40abd3e09d0f0f9eeff7ffbfd77ffdfffff5eeffe7faf5ff7ae1f61d8669a4d6f5c484dfe4b281fd3ae1761d8468a4d6d5c084dfc4b281dd22217415842084d0d4c0009dc4b081cd0ae1d61d064924c665c484cbe4a201bc3a61d61d060024c244c004c9e4a001ac2dd78bbfd77f792f3bf5ee6ee36af4b7700180158621000030c4000ce02080a51dd6abaad37ff93fbb35ee76235af4737180a802827fc91db1058a162252a0735dd68baa535f792f2b35ee62234a74327
  | 1 => 0x8004028800200000a110018050a008bfbfffff63facf3fffc3fffeefdf1ef3ff7ffbad76bbcf7ff74ecff67faf57937f7efbad73fd9f9bf756e3f63f8f4635ff7efbad76bb8f7bf74ec7f63faf47133f1ef9a962b88f1bf542c1f62f0f0611fffdfff775f7def6ffdffebefef75be7a6bdf7d66142ce34ee817e9eead61ae22295455240004c044c81189cca5018c0ef7f7bdd769b4f6fff4e4ffe5bad5fd3ef777bdd568b4f6dff0e4ffc5bad5dd22217415842084d0d4c0009dc4b081cd0ff6ffaa535ffdffef35eef327da757a7ef677a85148b4f6cf30e4f3059a5558251609a2511659290a316a20034874024cd603a8514830260b30e462010a54102
  | 2 => 0xae9f65daee9a6d6f5ce95dffcb78bfdb2297455aca086d0d4ca119ddcb58bcd8fffffffffbffffbffff7ffffffdffeffeff77fd7dc8b6f6cffaf5fbddbf5fdcafffdfff7fdf7fef6fffffebffef7fbeff7fdfff7f967feb4efb7fe9ffed7faeea6bdf7d6e942ee34eea17e9fead6baeae7f57fd7d8036e24efa75e9ddad5f8ca22954552c8006c044ca1189dca50b8c8ffeffea7bdfffffef3ffff33fdf7f7afffe7fea79deffffcf3bfff31fdf7f5aeefe77e879c8b6f6cf3af5f31d9f5f58a2287440288086d0c40a11911c950b488dde8bea7bdf7b2f2b3fff623b4f7e32f51e09e279965b290a3b7b201b4d7e02c41e01e0798012200a3a7120190d5e008
  | 3 => 0x73f7df7fdb6dff9defb7bbddffdffcfceff77fdfde8b6f6dffaf5ffddbfdfdda
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x4882000000244080000012200000000210700000010828000000841000000042060000002102000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x708380000038414000001c208000000e103000000708100000038400000001a20a000000d1040000006881800000344080000018206000000a10500000050820000002840800000142000000009105
  | 2 => 0x688818000034040c000011a20a000008d104000004688100000234400000011820a000008c104000004608100000230400000009a20e000004d10300000248828000004840c00000222060000010103
  | 3 => 0x14069010000a0248140005012404000280920000014011028000a0088100005004404000248c205000124610100009124814000111a40a000088d202000044610280002230808000109a4060000849205
  | 4 => 0x1c051010000e028800000701240a00038092020001c049000000e008814000700440800038022030001c011010000d124814000511a40a000288d20200014461028000a230808000509240a000280d205
  | 5 => 0x2246102800112308080008918400000440e205000220710100011038800000881440a000440a20200020069018000e34480c000711840a000388c2020001c269018000e124814000701440a000380a204
  | 6 => 0xa24610280051038814000b1a240600058d02030002a681018001513480c000a824406000540e2030002807101800122308140009118404000484d20300024071018001202481400090124040004802203
  | 7 => 0x1a005102800d0028808006801240a0034009202001a00490000091038814004881c404002400d20500120069010008d2308140046918408002348c2020011a249028008c124814002a824406001500e203
  | 8 => 0x228269018011403880c008a01a4060045002203001aa28101800d504880c006a8204060035402203001a809101800d404480c006a004406003440a205001a205101000d013480c006809240a003400d203
  | 9 => 0x2c824011819600e048c0cb007004606550380a3052a81c0118286514038c0c326a02460616340493050b1a004981058d0024c002a6801460a153400a3020022a269018011503880c008a81a406004540c203
  | 10 => 0xac01c28181c6016134c0e280689260ad9150113036c8a009181b6450038c0db228004606d9058503036c82809181b5049234c15a82481c60ad41240a3056a09201182b5009028c09a804814600590480e303
  | 11 => 0x1590484d303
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 50 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 18 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 50 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 50 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 50 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 50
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
  | 4 => 1
  | 5 => 146
  | 6 => 819
  | 7 => 358
  | 8 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x1bfbf992
  | 4, 0 => 0xfcb5ffce
  | 5, 0 => 0x67a14b79609e67226052df4c5f5638b25f451a5b5d9800ce5af23ac9595a2ba257fea1f85750eb24567a5a00537466db5324411952e8d4ad52e5afcf50d3ea8f4e788edd4b85a39e4b77732f49c97a474970869d48c2fb5347d0e9eb44fa729a4434720b439ee8f040df93b7409f02dd405d458e405871753c74d8703c11c9423c10371c3ac30a3e3725ea9636ab138e32c13f1b305518bf2fd4b9032cb3c91a2c199a292950364926d3a47024a5f5cc23c9c2bc22d1e57a205ec5ae1f46999d1e90e23c1dde34761ad978ab1a5a02fe183f55bb17d85cfd16f4ac4c159384a811f0075211686fd90d407d850b1c54ae0a213a59037ff6d600934353002fedda
  | 5, 1 => 0xd938a259d8e329a9d6450988d4a26d1dd4898dc3d41ef952d41bfbc0d277f3a5d0ae0f12cf4ce42ccf1a521fce9a3666cdbec875cc90d7a8c6c11e7bc57f4bdbc1e55080be183656bd993863bd815297bc0c1631b465947eb3046cdab27066abae9b804fad680d7cad0f0253a59b37c4a10c57dea02a50839ece672f9e9f4eea9d1dced09b03391699f8ee2b98ae44bc978716f2974d1d189744e0e4930c2de492e4308d9137170090af22798eb6f4c68bd706598af001568962bc3e87d0a247879514a787076b06824cdbc37e799e067d6890797d0e47c77c6f1f387c6211857afc6a1d76e8436773f787a77164c4d36e71141a6e6220706c8b3a516c02ff7e
  | 5, 2 => 0xff2228e9fd9250e4fc8805f9f5b12017f52eaaf7f3560d0ef1384e95ef32cf48ecbfaf7ceafdb04ae50dc81ae4dbf391e26b5acce0ae1885dd9bd388d9c44a8fd9775b35d93a4df6
  | 6, 0 => 0x15ca8c4e15c0587b158c0775157a92231502d8f014bfe90b146cd52713740a8e13371d7e126e66f61225d51c1210841e115b5c68105239ef102c96241000a1000f8811530ed8e31c0e733e340dd655d50dcdbd180d68e2460d2d89210c561fb10c35dbf70c35289f0c2fc1050c16363c0bb9758a0adbba010abc5b470a6108d50a30028009cee4ba096f366809422b3e082dd55e0828a3f5080ebf00080c6d5e07e2490d07d5ca8907d32b45077ef756073c51c706e52eca0689dc580686d5690685e42f055de77e045f554203b397ca03333477030bfd5c02f4ff5302e4baf202cffd120276f7be0271bd79026a36c5021bc91701ceade90172b12f00b61ee9
  | 6, 1 => 0x2b8da6e42b1bcc1f2a8dd5712a81e8ba29a065ff298da59729850cda28445ad827c3ab2527b237ed275c107b274740952734d15026fada9726f761dc26ebee2326e3a5c125fb1a4625f9460625bb15702528da7424c2e1962450ece0241eac9323e19f5423b2829e2361492e2319346122bcb93022a92935228eb784226a676422460eaa223e252b222d762021413da220df5af020b5604120b3c4ed1fb42eef1f5649841f49be7b1f293d151f063ebb1e290d3b1dc1af881d509f2c1cd232201bb7d1a21b79aca21b5b595b1b3939931b2f64371b246fb81a1acb0d1927b4e617a80a78175bc2fd1754b85b164d841c1647b6aa15eb461c15d8b85515cd0761
  | 6, 2 => 0x3eb85b6e3e7bd21c3e7408f23e62cc5b3e6078f73e001f073ded7b133dac352a3d6f21a13d1960533cf88d643c98b0a03c645e2a3c3d6ba73c38b3503c1c46103bc0f39e3b435ec93b2323dd3ad1fde83aa47a883a28f28a3a24fa613944f09839042e33376c324c37348bcf372be31935ed444235d5306635d21acf35badf493579ddf4356dc41b34f8044f348f9b0c3413e7f7327dedff324bf49d31cfb32a311a1e3530d5ce7730bced49304c1ef63036c5782fbb12632f934fa42f8f1d3f2f84e3d82f8344ef2f4aa4972f09e4f22ec090042e4f771c2e4281f32dcba6f52d3476982d1bc29b2d0258e32c6914d52c4cb8eb2c46f8202c0dd8b32c013b1e
  | 6, 3 => 0x52e847de52d526bc52cae56e52b7918f524a988d51ed71d8518c80285132d9535104087f509ecd45503a335650350ab0500538dc4fe798614f91a8ea4e1bb87b4e1282ee4dfaa7714d5160534d464b3f4d0995b44cf53a5a4c931c234c644af84c45f7b14c1a028d4c04e1774c036eb84bc6a0d14b157d5f4a649ee04a44d0414a092f704a06c6de49ea2e1749c97a4749bbfb1c496f319547ea9a7e47b88ae04783af824754c3f6472f5757468cfd4f4651e71445da0d9e44f4be9943a6a7ac4291d48d426d8d7a4239e7d9420fe2b541942fa0418c65874107f8784103f39d4058717540554ab24049a4a93fef0e903fe952873f7b85273f04cc003ee796ac
  | 6, 4 => 0x63624af262e9bac9629ddb0762549c4d624c65506173b50c61417e5d613950736122abf5611afd2c60f4d57a60ef080860d38cca60c9bbc96067a9d95fe119485fd260ee5f451a5b5edf4ac75eac50375e6d67395e49e71f5e1f14ee5df7571d5df5654d5dad12a85d95387b5c8ef9e85c73e5335c32cbb65bf3ae365ad3e7825abcb76a5aa7f25e5a8b04555a7e6ed25a6fab305a30b0a65a17dc5f5a05e89b595477a1593521bf58c7f0a657ce441757ca4f895737caba56dd2d5556cb0f2656ca732d565bca4a55c3a60c55a76f75557d4b245563aca55533cd995519f96d54d753de5417053953e41d8a538d60e9536854d45344c8a35324d51452f016ef
  | 6, 5 => 0x77b11b867765eb66773c856a771dd0aa76d2871676c0eb87764c9a8b75cf2c2175aef8e77576937c753345d274f7129273b1f25073544fac72f41a6972ef1a7c72929f4b71f721b871ee91f3710e37d370fc4b45709284be7082f4836f6009d06f44b0ab6f31d9f46edc24d66ea766b16e7a5d076e4390ba6e25cdd76d6386f16d507a936d4f31066cdd7caf6cbb58416cad1c7c6cad04bf6ca349926c8b3a516c4449096b5cb19f6b48f8ac6b0038b86acaf94b6a55523d698c5a746918f42668fd9b0168971a8168744f116858072a680c43ab67b3c53367a4e9386779837e67754098669c8458665c33e86573d2c06569958b64f6c51463c674df63693af0
  | 6, 6 => 0x8e463a4e8df04cc98d730dfa8d1d6a0c8c5fe5148c1cbd658c118ae58af9c6c98ab98da08a81b5018a52c2f38a414fbb8a1d54cd89fae07c89e23c6589d3b567899be17d893b570b89287b2f8825235b88070f80878b2faf86e004ae86c7aabe86c3976e85b2b965856a5b9c84d1ef8584cd3cf9841d544684024c4983b583c482af0916821161fb81aeea0e80ea58f580c06a6180b82509807c81c4804870ca7fbd19a57f4f562a7f3be3d77f27e1ae7ed150797e70d08e7e57ef607e53a4bb7e408f467e08c4707dc851617db9c4417db3fed07da0fccf7d6890797ce542097cd9fbb77b2479827afc6a1d7a25a74f79c9d052797e95df791354f27882f62f
  | 6, 7 => 0xa278ed63a2786a55a2517184a1f26f87a1eb3497a16dc75fa141d6faa10320c0a0bfd72ba0765bc7a05293a6a04c1af19fe7dff09fdb1ef79f87a5329f7b47f89f597fd19f27c86e9efbc7d19e9f0a969e3370789e2112979dca580f9db23bab9cf1e9eb9b8253549b7b3bed9b1657099aed3a5e9ae184b49a9ac26d99df158b99c01432993e7b58988a893f98022e6e97ed9c9d9756fd339708512296bc716096965327961ff50695f3b27f94f4c9059427ff6693750fb59315d97e92e4308d92687d78924373959213fba6920c7d6b920c69a091e1c7fd91be2b209141a9c391373f6890d8a15f90a7561b90927b8c9034da298f66e4a58f27679e8ea2fa8f
  | 6, 8 => 0xb7275c8bb6b3f63db6890955b64aed9fb6228945b5fabdabb5cd8067b559fd3cb508ef4eb4ba76d7b4896f27b433abd2b3e3a53bb28f66e7b27685b9b273c122b20b0752b1d29529b16176f6b13cdd5fb0bda1f2b010e6e9affc1a63aef362c6ae9b804fae108c4eadefb189adcb4b68adc7b697ad9e3460ad7af72dacf3b6aeacee8f2aacc7bf2dabd26f88ab60bdc7ab21ca29ab13e2caaa93207baa79b24caa47a2aea9fdf348a9ec6bb9a9cdcdcda9c707e3a954820da8e0fee2a86ee999a7d803b0a7c76f59a7b2de76a693309ba615b811a60a12b5a5d84503a5998c27a59637eaa56c1b0ea55d0bb3a4efdf88a4d2ccd1a4ad39f9a4484ff4a2a5f356
  | 6, 9 => 0xc9ee0c40c9b9b644c92571cdc8e8efc7c793a60ec76932c0c6ef6125c5df675bc55df3cbc4d6559ac4ccf8adc3c86841c3867f2ec36a2e38c2cf4e96c2c190e8c27a0119c2276f9fc1cd07d3c18f94c5c1596806c14cf467c1337531c1236ad0c0d83c1dc0a51239c08a1c93c015ad9bbfff9fb6bffefb46bfb6f6dcbf483d97bee02037bed3dd9abed2f8c3be9ad9e0be2d86d5be1df69abdf53530bdbc6affbda6f662bd40b7eabd251721bd18f52bbcc79161bc950069bc7726edbc33e2a3bbe4651fbbc4398dbba625b2bb004ab2bafe8908badf1830ba68afe3ba565a58b999504db894e4ccb865fb62b7ea30f9b7c2e567b78bb33fb784ce0db729a798
  | 6, 10 => 0xdc8d7ff2dc1517d1dc0dffcbdb7ff2bddb39cceadac7fdfbdab46cd6d9df9547d9cb9d38d9b4ce43d9af26bfd9a99b82d95c5fc5d8974d80d896126dd82d5ee0d6f93fa4d6f24f2ad521b719d4fe6113d4898dc3d47b06c5d47129ffd42b1effd3e2a869d39d3b95d3564e69d337f133d2d5d2edd2683f10d25865b5d1fdbb8fd1aebc64d17ae9fed1108044d0c03f10d0b96a9ad0b07f75d08812d9d074347bd05a0ac3d0148198cf8b4b48cf1a521fce46b6a9cdbd0728ccf42d21cc410f01cbe6bfa0cbc05f4ecba3c687cba1e94fcb97c7e3cb54c658cb25b603cae8a24ccaaab288caa2a784ca7254f0ca356959ca2919aeca24e2a1ca0d0861c9f33ab2
  | 6, 11 => 0xf0d906dbf095bd46f060ff21f042abdaf0428922f02aac8af016b6b6f0136c6ceea0a2b3ee8eac13ee8ac1e1ee7e00e8ee73f1c9ee3553deee0fb577ee0edfc7ee018a63edb7e6a6ed6a7457ed4044beed02911cec8491bbec33fafeebb73352eb4d3dc2ea530c6fe8a80580e88e162be8598d09e851b960e7aad868e75b1649e72d6b30e6776d0ce6579bd6e6449b92e5800d4fe55f2cf7e4e7cbe1e4e2ebe8e4a03f89e355961ae3328b72e2b50f97e1f46e76e1ecf143e1afa280e163c2bee13ee84ce13b36c6e0f806e0e08da55ce066d55fe0037f8fdfb0ef8ddfaefdbddf7fb803defe1f29deb254edde78e0aaddc632e4dd8b81ebdd661e15dd297dcf
  | 6, 12 => 0xffbd4d82ff735cb1ff40ff81fec26b81fe9c2a29fe939427fe87b87efe6c5f59fe6b0392fda56ed7fd434920fd33af99fcdef26cfcc6de90fcb8fe6dfcad7298fc9899f7fc6e2d59fc2ceae4fbcaf840fb6acec0fb683f4ffb664d7ffb19a10dfa11d5def96be6cef8fd09fdf844cfb4f82e2292f81557c5f788c491f759bc82f6ceca6af67c00f9f660a71af65ca23ff619174bf6014fcdf5f78316f5b12017f59aefcef56c1e05f513bf53f4d28b63f4a8b2ecf49b816ef3875a68f272f3ccf2627bcff25c0414f1c3c351
  | 7, 0 => 0x2aaad0ed2a5840eb2a564f1b29fdf2f029d1abf6294d12752893b584278543362734d1502678c62d25889b5c245c1fa12398b48820f947551fc908771fa5b2711f85bee21f5100bd1f187b5d1e12f1b21dcceda71d64f24d1cffb7131bf292b81b0de5971ad398f91ab5eeaf18cc400a1864588618378e5217ee7805175ccc2d17380d901667b0ac164b17e5161ce4ea14174b881390412512ede71d123af76c1153ef4d1007917a0f7da6f80e6fb99f0ded4f550d68e2460d341cbb0cb634800caa8e770bbe8ff80bad9d090ab868fc097a4a2108c547f808bbc12208999d1e0760b03305a5da6604a2cd730233049d01ceade901c2bbce0074d1c500204ff3
  | 7, 1 => 0x54b62b19543ad1665343cb845340ee7c5151009f512e26c74f0a3d374e724bc94e70eefa4dc222114d190ed74aef3e894a69ae3e4a5df9544a3f1fe94a293b2f4a1aae0f49b2b982493ae58548afdac0483d2cbf47cfd0f74758ca464751d9cc4719668246cacd2a45f3ba7344445ddf43fbc74343f8a47a432e0b66423015ef4012dc1e3fead5ea3f50044a3dc6218f3cf36e8c3ce3de513c9eecba3b8ef5fb3b3d0ea43b08507f3adfcbec39c470bf391c420f390e064a385f380437a9e27a3782c8e9372be31935ed444234ddb4073484266533fe4190334f56de320199b631d4bc8e31a414c030275ead2ead4f1e2d911f1a2d8395c32d5c60f52c334abc
  | 7, 2 => 0x85ee32a7854bcbe68423cf358344e8e481bae70a818be733809495a07faca82d7bf997507b544c947af370547a2c3536799412747954a07c78f6c87a76f40a4976da9c1a76a88c7c75fe00d67541e8b074e678a67435171d740158fc726afc8371749b287115a98b705f3f166ed954236e5359556d640a8e6d507a936d3e7d0e6d2669326cd4c77e6c8045ac6be88f006b88b23c6b5cb19f6a13257967bc18c36620fe0065fe87ea65d589cd64d4ce8f64c21c6b64bf0cf9649cab3163e640bc6384838860c57eb45fccaced5ed105615ec967465e74e5745dc9fef95c7c39ad5ae9ed54597e53da587da73358750e76585bd03556d6f7ae56b3acc156a23989
  | 7, 3 => 0xb2a58560b25efe5cb1b2fbf9b143d5b6af8e011faf3e3c54ae55f8f6ae108c4eabe0a1d1abc9fd53aa3741b9a9ec6bb9a8323fe8a6d48dd5a62c8706a5bd4993a4bf2dbda2d9eb08a1df1c18a182a0e7a170053da1645e459fc9be3f9f429fa09e5873439e34b2479e0fa6329dcc26729d97684d9ce9ac9a9c5bcb699b7b3bed9a38fa4898d6b6f498a1f8cf97f8b1b197ed9c9d970b9c5696b5ea5f966df22f9660ecae964ef60e961aa01295c61e4095438aca91344ead9029520f8e4df90a8e04e58d8d3925eb8c3edf2f8afbc3ae8af0f60789a1a1b8895faccc8958898c894d1fe688f5ea378894cc7188271f5a8825235b874001fe873fb03185fb8689
  | 7, 4 => 0xe3bcaccbe1afa280decf50c4de8f48d0dd8b81ebdd0fced6dcbb4d04dbe8fb21dbde90c6db6fdb3edb39cceadad7100adab970c9d8da6830d8d3d9b3d81a5f58d7c5dd86d798aec1d5a3150cd4fa1451d4898dc3d44332dbd3dfe124d39d3b95d004a4d3cf2f0042ced7e18ccecb2093cdf8236acc5adb59caae9901ca0658a5c8f983c5c8cf1727c8b015cec82430acc77a8adbc5441f07c4a5bc21c3baa650c3144f86c2eca821c2586ce4c24cfc7ac1337531c1312961c0fc6b3cc0472303bf105cccbd9dfd37bd39f0a9bb750801bb2a45e1bb018c81baef95e1b8eae218b80ad84fb7546ddab634d663b499519cb433abd2b4211849b410ca38b31568d1
  | 7, 5 => 0xffb040acfdafc628fd7b0803fd36b845fd1dd717fcad08c4fc79e687fbe42ebdfab060eafaa36bc1fa1c99fef99ab424f8ddeccef85f1740f4a544a6f4871513f3bcfa49f25a2fd4f117ee63f0bd096ff07f9661f0136c6cefc232fcef7a1e2feef1b5beeeefa152eea6f878ee3198c0ed99cb5aece71d94ec1518bdeb672889ead495bdea98e02aea229956e9cf19cce67bb4dbe4d9aa4e
  | 8, 0 => 0xec29f245dad0a36dd4898dc3c5fb9df2b630039aa970b8a4a91c36d2a15afe1f9510ff9c878b2faf846bc21d83b557a8809495a0782ae7217120178b6e4005e66a2d104069f8521b6699e4165d95387b5aaee2d85751dfd547545a224557b24831230639
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x7b
  | 4, 0 => 0x7b
  | 5, 0 => 0x7b7594a39e94609ca59a0874013c127139a695af9895089cada594977bb0ad04a31ba64f4f47ad941b5031254e1194022525089b3a95aaa4ac0a9464997c3a94
  | 5, 1 => 0x4839a44b037b47a79825a0a68f94491da41202630da9a3a29d98951ba83aaea47b9b49ab7ba5a37b9e94a53b969a53a7064e491dafa11d959d49134b114f9f75
  | 5, 2 => 0x1b9c50b039391200947b98509b95047b4f4f
  | 6, 0 => 0x11e7e1f061426067c3c7d026e841f8a41113052516d12114b3d65043e735c59250d33111d1c7f06116f12141f1a111e02523b1f171b523225441d517e317a6e
  | 6, 1 => 0x2e6f360559303b3e47471f5c927c0d595f11416e02270b1212134041524f4207120b511b061d8d431f300f410a3d0e7a794a84347a0d4f530d11525c795b0000
  | 6, 2 => 0x5158302639591a1f163d08473c6f515b585f0c001b11124107266f916069397e683c0542430d01073f43114f83841f7a4a410d58114f12267f071d761a068852
  | 6, 3 => 0x721d4a3e1d5a1a581f431b0752074f01064c47630c001d4a847a01391a6e081a72394102117b47302805134e351136514a640f7e7f141f5c04454f02346f6e05
  | 6, 4 => 0x813c06004f3b25474f835c797f0205374f1b130159417f134126151f0d401a92818a59833b7c510c360c125f1d510d7d7b0824060d5c4a232561814f4a3c514f
  | 6, 5 => 0x476f35027702773b7e287f25110d7e3b4a235c3f46404e58397b3b39064f615170721a114f8e5e0a6e6a39811f814e6848146e622138117a811a6b42070d141a
  | 6, 6 => 0x81734d40064134384a664f4f2b3922521a1a0171062014115b7a02581401184a653f72417b126926020711067c720d123551443b0d8112263900081a7b7f4d26
  | 6, 7 => 0x2644813f785574415211368e344a124c384f13250665111f04267108040205333b62471d1c0d4e071b0611764b0d004f5160515932267f524f5b061a6f462325
  | 6, 8 => 0x4b0681787c5d5551512f414812551a26121a235211071b513967253b66627c12398200900207114f414d7046117645250706527e1e391d09411d1b0b520c5481
  | 6, 9 => 0x1251011d1a1b4376854f1a4f2b30110705660b0a020d220a3b053078320608415a7e4c4e464b7d441445331f061f3011381f06255239250d727f252751478c0d
  | 6, 10 => 0x773065b572a745a4551414a11830e0d6e07514b03234d010087842c782355113b02793b372c7a5e7a076e133347303d1847520239301a583b00804f620f116e
  | 6, 11 => 0x3b4a4783021a7993441274550778334101556e6c47077f072506515256057730546e38511e817a110a8b124f817e6786767d073906521d523961660c3570111d
  | 6, 12 => 0x474a12665f475839071247255a07061e3f431a5e580a304f6600110c0d844a3e26731f5c1459391d7d3b33634a42657e890026
  | 7, 0 => 0x23042312160e192b071e2b141e11140d1e1b10141b07291b0010120e080719071608230000041a002b1e12120507272d1b0716120e0d121e012319080d192929
  | 7, 1 => 0x7291b052d052b162d1004111e2d1a2b0b16081207141e07122b27061b11290b001e0b2a191a19120b082d1e001b29082b071a16141b141b2714051b141b121b
  | 7, 2 => 0x2a021e191e2b0919071e120b120212001b230e2d071a0e08111e1b2b1623121a071414021b04072a0b1b011b12122d2b1b2a0e101e1e1e161e1923142b1e1b1b
  | 7, 3 => 0x1e0e29001400270008122b02290e2d00141b141e1907101227120b141210270412100e081c0b00002b021e1e0e111b141b0b001a122d14102d0700270708070e
  | 7, 4 => 0x110d26121414231229001627161e1010260012030005070e272b1e262d0702162914291b2916101427081a2229270707270b1e112b02121412002611142d10
  | 7, 5 => 0x14191629001b00231b02161406271012072300050404192306270219072d292316060e121b0e
  | 8, 0 => 0x5020305020505020500050200020505050202000502020202
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_66 roots_66 7 s ws hint
  | 1 => checkCutEntry dom_193 roots_193 5 s ws hint
  | 2 => checkCutEntry dom_388 roots_388 8 s ws hint
  | 3 => checkCutEntry dom_389 roots_389 9 s ws hint
  | 4 => checkCutEntry dom_403 roots_403 7 s ws hint
  | 5 => checkCutEntry dom_435 roots_435 8 s ws hint
  | 6 => checkCutEntry dom_443 roots_443 5 s ws hint
  | 7 => checkCutEntry dom_453 roots_453 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_454 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_193 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_388 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_389 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_403 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_435 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_443 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_453 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_454 goalM u ys) : RunD dom_454 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_454 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 42 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 42 → Z 5 i = true := (range_split z5_0 z5_24)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 101 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 101 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 53 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 53 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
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
def RootG (s : Nat) := ((roots_454.map (· &&& dom_454)).sublists.all
  (rootCheck dom_454 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_454 roots_454 goal_454 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_454

theorem low_454 : Lower dom_454 roots_454 goal_454 10 := S_454.noCircuit

def dom_455 : Nat := 0xffffffffffffffff
def goal_455 : Nat := 0x3374fff0ffeeffaa
def roots_455 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_455 : Lower dom_455 roots_455 goal_455 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 16, 18)] (by decide +kernel) (by decide +kernel) low_454

def target (x : Fin 6 → Bool) : Bool := (3707869803783847850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [11, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [9, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_455.testBit r.val = true →
    roots_455.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_455.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_455, Avail mask256 roots_455 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_455 hfan 0 roots_455 roots_455 rfl hsup0
  set out := (execN C.gates roots_455).getD C.output 0
  have hout : out &&& dom_455 = goal_455 &&& dom_455 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_455.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_455 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_455 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_455).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_455)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_455).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_455 &&& mask256 = dom_455 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_455 = goal_455 &&& dom_455 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_455, hd63, hout]
  have hncT : ¬ IsConst dom_455 goal_455 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_455 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_455 roots_455 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_455, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_455 roots_455 0 roots_455 from rfl) hwsD
  have hL := low_455 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127049__k11_aux

theorem PEqualNP.Outside.V_meta_127049__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3707869803783847850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3707869803783847850 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127049__k11_aux.upper, PEqualNP.Outside.V_meta_127049__k11_aux.lower⟩
