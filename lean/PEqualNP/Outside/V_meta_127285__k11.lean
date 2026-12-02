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
namespace PEqualNP.Outside.V_meta_127285__k11_aux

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

def dom_145 : Nat := 0x22002200220022
def goal_145 : Nat := 0x200022
def roots_145 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_145
def pairsG : List (Nat × Nat) := [(17, 21), (17, 1), (37, 5), (33, 1), (53, 21), (17, 5), (49, 21), (37, 21), (33, 5), (37, 1), (53, 5), (49, 1), (33, 21), (49, 5), (53, 1)]
def r1sG : List Nat := [0x11, 0x11, 0x25, 0x21, 0x35, 0x11, 0x31, 0x25, 0x21, 0x25, 0x35, 0x31, 0x21, 0x31, 0x35]
def r2sG : List Nat := [0x15, 0x1, 0x5, 0x1, 0x15, 0x5, 0x15, 0x15, 0x5, 0x1, 0x5, 0x1, 0x15, 0x5, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x111111010101, 0x212121010101, 0x252525010101]
def goalM : Nat := goal_145 &&& dom_145
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3498143
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x22002200000000880000008800020002000200020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ff73639c694
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x868b5f5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_145 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_145 goalM u ys) : RunD dom_145 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_145 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_145.map (· &&& dom_145)).sublists.all
  (rootCheck dom_145 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_145 roots_145 goal_145 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_145

theorem low_145 : Lower dom_145 roots_145 goal_145 4 := S_145.noCircuit

def dom_162 : Nat := 0x222200002222
def goal_162 : Nat := 0x20000000222
def roots_162 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_162
def pairsG : List (Nat × Nat) := [(33, 41), (45, 41), (37, 5), (13, 5), (13, 9), (33, 1), (37, 41), (13, 41), (33, 5), (33, 9), (37, 1), (45, 5), (45, 9), (13, 1), (37, 9), (45, 1)]
def r1sG : List Nat := [0x21, 0x2d, 0x25, 0xd, 0xd, 0x21, 0x25, 0xd, 0x21, 0x21, 0x25, 0x2d, 0x2d, 0xd, 0x25, 0x2d]
def r2sG : List Nat := [0x29, 0x29, 0x5, 0x5, 0x9, 0x1, 0x29, 0x29, 0x5, 0x9, 0x1, 0x5, 0x9, 0x1, 0x9, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xd0d0d010101, 0x212121010101, 0x252525010101]
def goalM : Nat := goal_162 &&& dom_162
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xebb4efefe114c6ddcc024d2a9378834e56d875a70c99a801
  | 4, 0 => 0x9378834e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2c07a13f61eb0f567aa3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000880222200000000880000008802020000020208000000080002020000020200880000008800000002222
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffdf67b89afcdeb89a032147652098
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x52d300c352d3090c0000f6f3ad2cff3c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_162 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_162 goalM u ys) : RunD dom_162 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_162 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_162.map (· &&& dom_162)).sublists.all
  (rootCheck dom_162 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_162 roots_162 goal_162 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_162

theorem low_162 : Lower dom_162 roots_162 goal_162 5 := S_162.noCircuit

def dom_168 : Nat := 0x22220000
def goal_168 : Nat := 0x2200000
def roots_168 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_168
def pairsG : List (Nat × Nat) := [(17, 25), (17, 21), (29, 25), (29, 21)]
def r1sG : List Nat := [0x11, 0x11, 0x1d, 0x1d]
def r2sG : List Nat := [0x19, 0x15, 0x19, 0x15]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1d1d1d151515, 0x1d1d1d191919]
def goalM : Nat := goal_168 &&& dom_168
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9f2befd799570b9418ccf9fb
  | 3, 0 => 0x99570b9464b9f0a718ccf9fb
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
  | 0 => 0x880000020200000080800000220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_168 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_168 == dom_168) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 42350 zs symsG zs (hk 42350 zs)
theorem ori_ok {u ys} (h : RunD dom_168 goalM u ys) : RunD dom_168 goalM u (ori ys) :=
  pickMin_runD 42350 ys h symsG ys (hk 42350 ys) syms_ok h
def Z (s : Nat) := bar dom_168 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_168.map (· &&& dom_168)).sublists.all
  (rootCheck dom_168 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_168 roots_168 goal_168 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_168

theorem low_168 : Lower dom_168 roots_168 goal_168 4 := S_168.noCircuit

def dom_169 : Nat := 0x2222000022220000
def goal_169 : Nat := 0x200000002200000
def roots_169 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_169 : Lower dom_169 roots_169 goal_169 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222000000000000, 21, 53)] (by decide +kernel) (by decide +kernel) low_168

def dom_174 : Nat := 0x22222222
def goal_174 : Nat := 0x2200222
def roots_174 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_174 : Lower dom_174 roots_174 goal_174 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22220000, 1, 17)] (by decide +kernel) (by decide +kernel) low_168

def dom_175 : Nat := 0x22222222
def goal_175 : Nat := 0x2200222
def roots_175 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_175
def pairsG : List (Nat × Nat) := [(17, 25), (17, 21), (29, 25), (29, 21), (17, 1), (13, 5), (13, 9), (13, 25), (17, 9), (17, 5), (13, 21), (29, 9), (29, 5), (13, 1), (29, 1)]
def r1sG : List Nat := [0x11, 0x11, 0x1d, 0x1d, 0x11, 0xd, 0xd, 0xd, 0x11, 0x11, 0xd, 0x1d, 0x1d, 0xd, 0x1d]
def r2sG : List Nat := [0x19, 0x15, 0x19, 0x15, 0x1, 0x5, 0x9, 0x19, 0x9, 0x5, 0x15, 0x9, 0x5, 0x1, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xd0d0d010101, 0x111111010101, 0x1d1d1d010101]
def goalM : Nat := goal_175 &&& dom_175
def NN : Nat → Nat
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb6728cc2774494c65e7e45662a48787109e37a9b
  | 4, 0 => 0xef1a03ecbc74f0e2b61469bb7a999a9419e84ec2
  | 5, 0 => 0x9636d4ae
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xa9435103a31375236513
  | 4, 0 => 0xa7544a9754a8734a75340a733
  | 5, 0 => 0xa753
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x22220000888088822022202880088020220000808080820002000080808082020000008800880220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x16c7fe767ffff9d96c7fe767cec06260c4c1898313
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x123cff7e9d5138a1028b150000d3aa0217b1d040a
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 11 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 11 0 = true)
def wireS (i : Nat) := if i < 11 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 11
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
  | 2 => 1
  | 3 => 7
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x21242a03
  | 3, 0 => 0xb3c567c89adb82149636d4ae5b694144480413f41de7ce0304051411
  | 4, 0 => 0xf6c05ebde223cb5abf6f1d6d9636d4ae3abf5ea0036e1d50
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x3
  | 3, 0 => 0x1fb
  | 4, 0 => 0x10
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_168 roots_168 4 s ws hint
  | 1 => checkCutEntry dom_174 roots_174 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_175 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_168 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_174 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_175 == dom_175) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 42350 zs symsG zs (hk 42350 zs)
theorem ori_ok {u ys} (h : RunD dom_175 goalM u ys) : RunD dom_175 goalM u (ori ys) :=
  pickMin_runD 42350 ys h symsG ys (hk 42350 ys) syms_ok h
def Z (s : Nat) := bar dom_175 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
def RootG (s : Nat) := ((roots_175.map (· &&& dom_175)).sublists.all
  (rootCheck dom_175 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_175 roots_175 goal_175 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_175

theorem low_175 : Lower dom_175 roots_175 goal_175 6 := S_175.noCircuit

def dom_176 : Nat := 0x2222222222222222
def goal_176 : Nat := 0x200020002200222
def roots_176 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_176 : Lower dom_176 roots_176 goal_176 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_175

def dom_204 : Nat := 0x8080808080808080
def goal_204 : Nat := 0x8000000080800080
def roots_204 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_204
def pairsG : List (Nat × Nat) := [(15, 31), (55, 63), (47, 63), (39, 7), (15, 7), (55, 23), (39, 63), (15, 63), (55, 31), (47, 31), (39, 23), (15, 23), (55, 7), (47, 7), (39, 31), (47, 23)]
def r1sG : List Nat := [0xf, 0x37, 0x2f, 0x27, 0xf, 0x37, 0x27, 0xf, 0x37, 0x2f, 0x27, 0xf, 0x37, 0x2f, 0x27, 0x2f]
def r2sG : List Nat := [0x1f, 0x3f, 0x3f, 0x7, 0x7, 0x17, 0x3f, 0x3f, 0x1f, 0x1f, 0x17, 0x17, 0x7, 0x7, 0x1f, 0x17]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xf0f0f070707, 0x272727070707, 0x2f2f2f070707]
def goalM : Nat := goal_204 &&& dom_204
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x18fc92530dfeb019
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808000000000808000008080000080008000800080000080008000800080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf76e1122aa95556a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc6cfe743c7bc38
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_204 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_204 goalM u ys) : RunD dom_204 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_204 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
  (rootCheck dom_204 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_204 roots_204 goal_204 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_204

theorem low_204 : Lower dom_204 roots_204 goal_204 4 := S_204.noCircuit

def dom_214 : Nat := 0x88008800880088
def goal_214 : Nat := 0x8000000880088
def roots_214 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_214
def pairsG : List (Nat × Nat) := [(35, 51), (39, 7), (35, 3), (55, 23), (55, 51), (35, 19), (39, 23), (35, 7), (39, 51), (39, 3), (55, 7), (55, 19), (35, 23), (39, 19), (55, 3)]
def r1sG : List Nat := [0x23, 0x27, 0x23, 0x37, 0x37, 0x23, 0x27, 0x23, 0x27, 0x27, 0x37, 0x37, 0x23, 0x27, 0x37]
def r2sG : List Nat := [0x33, 0x7, 0x3, 0x17, 0x33, 0x13, 0x17, 0x7, 0x33, 0x3, 0x7, 0x13, 0x17, 0x13, 0x3]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x232323030303, 0x272727030303, 0x373737030303]
def goalM : Nat := goal_214 &&& dom_214
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3678e94d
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
  | 0 => 0x1fffe60c6f5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x445cbc94ca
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_214 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_214 goalM u ys) : RunD dom_214 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_214 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
  (rootCheck dom_214 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_214 roots_214 goal_214 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_214

theorem low_214 : Lower dom_214 roots_214 goal_214 4 := S_214.noCircuit

def dom_230 : Nat := 0x888800008888
def goal_230 : Nat := 0x80000000888
def roots_230 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_230
def pairsG : List (Nat × Nat) := [(35, 43), (47, 43), (39, 7), (15, 7), (35, 3), (15, 11), (39, 43), (15, 43), (35, 11), (35, 7), (39, 3), (47, 7), (15, 3), (47, 11), (39, 11), (47, 3)]
def r1sG : List Nat := [0x23, 0x2f, 0x27, 0xf, 0x23, 0xf, 0x27, 0xf, 0x23, 0x23, 0x27, 0x2f, 0xf, 0x2f, 0x27, 0x2f]
def r2sG : List Nat := [0x2b, 0x2b, 0x7, 0x7, 0x3, 0xb, 0x2b, 0x2b, 0xb, 0x7, 0x3, 0x7, 0x3, 0xb, 0xb, 0x3]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xf0f0f030303, 0x232323030303, 0x272727030303]
def goalM : Nat := goal_230 &&& dom_230
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4c1b89cc2c5317f9ac8c24c9abf11a195d67d1315c06dc1
  | 4, 0 => 0x15c06dc1
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2c07a13d51fb0f567ac3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800008800888800000000880000008800808000008080800000008000080800000808008800000088000000008888
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffef57b8aafceeb8aa0311475510a8
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61e300c361e30a0c0000f5f39e1cff3c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_230 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_230 goalM u ys) : RunD dom_230 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_230 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_230.map (· &&& dom_230)).sublists.all
  (rootCheck dom_230 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_230 roots_230 goal_230 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_230

theorem low_230 : Lower dom_230 roots_230 goal_230 5 := S_230.noCircuit

def dom_231 : Nat := 0x8888888888888888
def goal_231 : Nat := 0x8808080088880888
def roots_231 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_231 : Lower dom_231 roots_231 goal_231 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888000088880000, 15, 31)] (by decide +kernel) (by decide +kernel) low_230

def dom_241 : Nat := 0x8888888800000000
def goal_241 : Nat := 0x8808080000000000
def roots_241 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_241
def pairsG : List (Nat × Nat) := [(35, 51), (35, 43), (55, 63), (47, 63), (47, 43), (55, 51), (35, 59), (39, 63), (39, 43), (55, 59), (47, 59), (39, 51), (35, 63), (39, 59), (55, 43), (47, 51)]
def r1sG : List Nat := [0x23, 0x23, 0x37, 0x2f, 0x2f, 0x37, 0x23, 0x27, 0x27, 0x37, 0x2f, 0x27, 0x23, 0x27, 0x37, 0x2f]
def r2sG : List Nat := [0x33, 0x2b, 0x3f, 0x3f, 0x2b, 0x33, 0x3b, 0x3f, 0x2b, 0x3b, 0x3b, 0x33, 0x3f, 0x3b, 0x2b, 0x33]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2f2f2f2b2b2b, 0x373737333333]
def goalM : Nat := goal_241 &&& dom_241
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdf760f7c
  | 3, 0 => 0xdf760f7c525725de359b90a40b1fdec3
  | 4, 0 => 0x525725de
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x1193
  | 3, 0 => 0x119311a38d141103
  | 4, 0 => 0x11a3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000000000008800880000000000808080800000000008080808000000000088008800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x42248418efbc10437be7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbeed77de108cef738821
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 5 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 0 = true)
def wireS (i : Nat) := if i < 5 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 5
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_241 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_241 == dom_241) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 42350 zs symsG zs (hk 42350 zs)
theorem ori_ok {u ys} (h : RunD dom_241 goalM u ys) : RunD dom_241 goalM u (ori ys) :=
  pickMin_runD 42350 ys h symsG ys (hk 42350 ys) syms_ok h
def Z (s : Nat) := bar dom_241 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
def RootG (s : Nat) := ((roots_241.map (· &&& dom_241)).sublists.all
  (rootCheck dom_241 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_241 roots_241 goal_241 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_241

theorem low_241 : Lower dom_241 roots_241 goal_241 5 := S_241.noCircuit

def dom_242 : Nat := 0x8888888888888888
def goal_242 : Nat := 0x8808080088880888
def roots_242 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_242
def pairsG : List (Nat × Nat) := [(15, 31), (35, 51), (35, 43), (55, 63), (47, 63), (47, 43), (39, 7), (15, 7), (35, 3), (15, 11), (55, 23), (55, 51), (35, 59), (39, 63), (15, 63), (35, 19), (39, 43), (15, 43), (35, 11), (55, 31), (47, 31), (55, 59), (47, 59), (39, 23), (35, 7), (15, 23), (15, 27), (39, 51), (39, 3), (55, 7), (47, 7), (15, 3), (55, 19), (47, 11), (35, 63), (35, 23), (35, 27), (39, 31), (39, 59), (15, 59), (55, 43), (39, 19), (55, 27), (47, 23), (47, 27), (39, 11), (15, 19), (47, 51), (55, 3), (47, 3), (35, 31), (15, 51), (39, 27), (47, 19), (55, 11)]
def r1sG : List Nat := [0xf, 0x23, 0x23, 0x37, 0x2f, 0x2f, 0x27, 0xf, 0x23, 0xf, 0x37, 0x37, 0x23, 0x27, 0xf, 0x23, 0x27, 0xf, 0x23, 0x37, 0x2f, 0x37, 0x2f, 0x27, 0x23, 0xf, 0xf, 0x27, 0x27, 0x37, 0x2f, 0xf, 0x37, 0x2f, 0x23, 0x23, 0x23, 0x27, 0x27, 0xf, 0x37, 0x27, 0x37, 0x2f, 0x2f, 0x27, 0xf, 0x2f, 0x37, 0x2f, 0x23, 0xf, 0x27, 0x2f, 0x37]
def r2sG : List Nat := [0x1f, 0x33, 0x2b, 0x3f, 0x3f, 0x2b, 0x7, 0x7, 0x3, 0xb, 0x17, 0x33, 0x3b, 0x3f, 0x3f, 0x13, 0x2b, 0x2b, 0xb, 0x1f, 0x1f, 0x3b, 0x3b, 0x17, 0x7, 0x17, 0x1b, 0x33, 0x3, 0x7, 0x7, 0x3, 0x13, 0xb, 0x3f, 0x17, 0x1b, 0x1f, 0x3b, 0x3b, 0x2b, 0x13, 0x1b, 0x17, 0x1b, 0xb, 0x13, 0x33, 0x3, 0x3, 0x1f, 0x33, 0x1b, 0x13, 0xb]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0xf0f0f030303, 0x232323030303, 0x272727030303]
def goalM : Nat := goal_242 &&& dom_242
def NN : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 28
  | 5 => 64
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf4fe5b
  | 3, 0 => 0xfad33789c05ebda660c36e2b562269082459ce85
  | 4, 0 => 0xf5502799f0323266dc3cbddbda691de1d8a81b46d38a2613bd5c5235bb5a370eb34e2559a36b6095939fc967924f7b128b02e7908707f8e584283e557b8b5c7e798739327478e73f6f5af20c5b405e3b422cf47d3e194d6a3385f0942ae90ebd21616236147709c10dfe9ff60bda27ea
  | 5, 0 => 0xfeaed6f0f9e18cd6ef682648eabff0a5e55daf30df70d40adebf0738ca9d9f42ca786ff1c9a33187c65d6a4cc32ac7bcc27a4768c1064fb0c0782c41b7befd20b5b44b3cab2bc64fa88955c8a77666cea7092304a36b60959d1b6e9b98bdbe9a9020dcc38f4e4d7587a44fac7dd7969679aed7c77762ce8f728879fb7111f5f06591c4a76565d13c5ec8afc35e9993b05cf4e2d05b874d8f5a87f59f5696c46556610a17565433ec556a006c5379932852ea6bb85178cf3239aabfd638963d7a348ccaa332205b872eb4a454240593972294203b215564ae1f82d3bc1994fef418b882d715c64f3b131c9529122b008910f81d1d08a32e9b087b9006046c9603
  | 6, 0 => 0xf4861b7bea7ba463b049bb82a88955c89dce0b807eccccfa762feb236db35e0c63e6a4f65897885b44a8a21027b2156e0dc123ce08a32e9b
  | 7, 0 => 0xdc123ce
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
  | 2, 0 => 0x154083
  | 3, 0 => 0x152c43016344301540b3550185454f2004
  | 4, 0 => 0x20345090054f34a40153cb01008153cb454f18501403cd102400d14409005503c6401e55035007d538b400f182010080f18240153440d00546140401f54b15008151854
  | 4, 1 => 0x153c61100546144401e54d110040f342401f58f35007d6345401f1850900550345401f54f21007d5185400d14201005503494
  | 5, 0 => 0x7d53450d5f7553cd57d954f355f54f347501f345091b54f34057de54e354054f180481b54f355f54f341501f54f2d1f5513c6502054f19007d534547d53c6155f50f3425
  | 5, 1 => 0x7953cd015f5d53c657d534c155f3cd242581e54f355550f34050153cd111f54f34457db54f315f5533cd5015345111f54d185581550f355f54d14457d53cd0d5f54f3865
  | 5, 2 => 0x54f349015f6d5345501f54f191f6153cd57da54f35407d518547dc54f35403cd08040203cd091f7953c657cf345095f3cd3025015345011f5513cd57cf34609408153454
  | 5, 3 => 0x7d53cc195f7953cb57de54d155f54f30957d550d155f54f246554f345015f5d53cd57d548f35553cd18057de54d255f54f34b501f3c6092054f346501540f351f3ce3425
  | 6, 0 => 0x7de54f355f5543cd57db54f35407d53c647d53ce354054f340402054f351f54f34557d53cd315f54f34657d53cd25407cf342401f54f35007d53454
  | 7, 0 => 0x7d53cd4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800880088008800880088000000000080808080808080808080808000000000808080008080800080008000888888888000800080008000080808880808088808080808888888880808080808080808008800880088008800880088000000000080008000800080000088880000888800000088000000880000000088888888
  | 1 => 0x8888888800000000888888008888880088888800888800008888880000000000888880808888808088888080888800008888808000000000888880008888800088880808888808088888008088880080888800008888000088808880888088808880888088008800888088800000000088088808880888088800880088888888
  | 2 => 0x8888888888008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x55b1058ca485628a6009014000c3dfff1ff7db77cf3bf6378f92c78d7bb07ccf49d72ab620b19490ac556c416329215894227c1985b1461881390e0da70e1000700412441aa93be9cd6dea755277d39adbd4ea24ec271525890fbebfb7f5fcfdca113e0cc2d8a308408086024281
  | 1 => 0xef7efef3fb7afdaf760f99e93ae71ce81b03c061c639d0360780c38f7ffc7fdf6ddf3cefd8de3e4b1e39dfb1bc7c963c6bdd83e67a4eb98a0a3a42593a1d449d84e2a4b12208280901406047bffe3fefb6ef9f7ffc7fdf6ddf3cefd8de3e4b1e176c4f63ab69dbaad882c65242b1
  | 2 => 0x7fffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa86bec08fee47a000710018dc0f02041631cc326c800004000060180810580530c833ddf8ffde739f6420012000c300cfbf7d3fd679be6fffff7ffff3fcfefdf4e719e6c995e504fdc046e108800008000802001010c70009810c840bc41c0f9018000788000e0777e3bf79c87c1
  | 1 => 0x11038810c6f07df3fffc3bfff8fde6ffe877dfe1f8881c40863783e79bdfadff1f9b6f37bf43be3f06c4406204303c0d3cdefd0ef8fc1bffffff3dfffe7ef37bf5bfe3f36de6f7e877c7e0dd43dfe67ff76fda86bec08fee47a000710018dc0f3ffbfbce3ffd9ff77ffff7fff7fd
  | 2 => 0x5cb5f60c7f7a3f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1c2062841050818a1020c2081840c308104102042080840c1081000040000600008000080000
  | 1 => 0x26881c9102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 3 => 1
  | 4 => 41
  | 5 => 127
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x191d8571
  | 4, 0 => 0xd44713dec92bb804c27a4768c0782c41b3c1832eb0ee35a8ad4318d1a88955c8a5aad79ea41fecc7984645178f956caf8dafe722879078a37eccccfa7e5553777d9b1b8c79aed7c779375e44762feb2372208abe708685dc601e1fdc5a87f59f59f55c49556a006c3ee81ec13460ecb12d0d86c92c5f447027b2156e2294203b1994fef4191d8571131c952910f81d1d0dc123ce0d35b3ba08a32e9b0867b8fd02893321
  | 5, 0 => 0x75a47b0f74c7eb9f728e834f723eb9e97154f0126fa55a516dce0f5f6db35e0c6d9f87036d708e1c6d20c4b66cf0cfdd6a4e4e5269ae55c963e6a4f65ce692fd5cbf87f85897885b4b11ed7c49f8a204499ae74944a8a2103fa55b673f8aacdd3c44ea243b7c11c5397ee1e43970d7e638c682c83612d4e83478e8b12e12ee042d92a4332ba0ac902ace81972a4f7cf928084ebe27b2156e25b2ada22537b9fa24460872215d51bc208a02661f7fe6461f28133f1a61f11318a077c2188327ff15a3cdba14ae12cc1382828f0eff32d10ed9b4ac0e770d1b0dc123ce0d56b5490d06ebe30c1a53860abc5fe306d6a8d7063cd2d50630d9a302cfe09b021f7e0c
  | 5, 1 => 0xfdb1eb68f709f90df4861b7bf4434b8bf3ffa7d1f249e48ff1058e94ef705e36ea7ba463e77dd8f7e39a2c7be2d2e992de83845edcf60984dafd4aa4d6222561d4f24e22cf7ad07ccc556c4bca5cdb49ca3aad22c59734dbbf0e3a6cbc52f334ba7a2fddba481840b3147caeb049bb82af9d2addadf6877bad176965a5f944c2a4870545a0db4f8fa0b3dfcb9dfe50ce9dce0b809d9812959d3b722a99b0b6b798b0164d9848b45f9551b19e94cc8d609492c1848ec7d9cb8da6814f8cb4cfc78c2fab898c2b1bd88bcdc08e8b1fdd268543d65d83e1bb6082b27d1d7f0f11a27eccccfa7e5553777adb9bc079e5e0d2799698a8762feb2375bda68d
  | 6, 0 => 0x99b0b6b77adb9bc079e5e0d2728e834f723eb9e9244608721f7fe64602cfe09b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x7
  | 4, 0 => 0x73948029cc8139c173c875ae205c02b095680b5273a0e3228ee
  | 5, 0 => 0x22444084012256c1108410004004410948e040a02088210884109044ac8239561208653858420850
  | 5, 1 => 0x2c42110202008c208100904448885004e01102108422010e41044c724e48384000042210841108b
  | 6, 0 => 0x1104220884
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_204 roots_204 4 s ws hint
  | 1 => checkCutEntry dom_214 roots_214 4 s ws hint
  | 2 => checkCutEntry dom_230 roots_230 5 s ws hint
  | 3 => checkCutEntry dom_231 roots_231 6 s ws hint
  | 4 => checkCutEntry dom_241 roots_241 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_242 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_204 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_214 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_231 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_241 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_242 goalM u ys) : RunD dom_242 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_242 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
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
def RootG (s : Nat) := ((roots_242.map (· &&& dom_242)).sublists.all
  (rootCheck dom_242 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_242 roots_242 goal_242 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_242

theorem low_242 : Lower dom_242 roots_242 goal_242 8 := S_242.noCircuit

def dom_243 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_243 : Nat := 0x8a080a008aa80aaa
def roots_243 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_243 : Lower dom_243 roots_243 goal_243 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 17, 19)] (by decide +kernel) (by decide +kernel) low_242

def dom_252 : Nat := 0xa000a000a000a
def goal_252 : Nat := 0x800000008000a
def roots_252 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_252
def pairsG : List (Nat × Nat) := [(17, 19), (35, 51), (49, 51), (17, 1), (35, 3), (33, 1), (17, 51), (33, 51), (35, 19), (33, 3), (17, 3), (49, 19), (35, 1), (49, 1), (33, 19), (49, 3)]
def r1sG : List Nat := [0x11, 0x23, 0x31, 0x11, 0x23, 0x21, 0x11, 0x21, 0x23, 0x21, 0x11, 0x31, 0x23, 0x31, 0x21, 0x31]
def r2sG : List Nat := [0x13, 0x33, 0x33, 0x1, 0x3, 0x1, 0x33, 0x33, 0x13, 0x3, 0x3, 0x13, 0x1, 0x1, 0x13, 0x3]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x111111010101, 0x212121010101, 0x232323010101]
def goalM : Nat := goal_252 &&& dom_252
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeb1974df22a0dd5c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00000000a0000000a000080008000800082000200020002
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfbb6ac4d1112eeed
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc649c7cfd73028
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_252 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_252 goalM u ys) : RunD dom_252 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_252 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_252.map (· &&& dom_252)).sublists.all
  (rootCheck dom_252 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_252 roots_252 goal_252 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_252

theorem low_252 : Lower dom_252 roots_252 goal_252 4 := S_252.noCircuit

def dom_253 : Nat := 0xa0a0a0a0a0a0a0a
def goal_253 : Nat := 0xa080a000a080a0a
def roots_253 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_253 : Lower dom_253 roots_253 goal_253 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 17, 25)] (by decide +kernel) (by decide +kernel) low_252

def dom_265 : Nat := 0xa0a0a0a0a0a0a0a0
def goal_265 : Nat := 0x8000000080a000a0
def roots_265 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_265 : Lower dom_265 roots_265 goal_265 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080, 29, 31)] (by decide +kernel) (by decide +kernel) low_204

def dom_287 : Nat := 0xaa00aa00aa00aa
def goal_287 : Nat := 0x8000000a800aa
def roots_287 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_287 : Lower dom_287 roots_287 goal_287 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 17, 19)] (by decide +kernel) (by decide +kernel) low_145

def dom_294 : Nat := 0xaa000000aa0000
def goal_294 : Nat := 0x8000000a80000
def roots_294 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_294
def pairsG : List (Nat × Nat) := [(17, 19), (17, 21), (49, 51), (55, 23), (53, 21), (55, 51), (17, 23), (17, 51), (53, 51), (49, 21), (53, 23), (49, 19), (55, 21), (55, 19), (49, 23), (53, 19)]
def r1sG : List Nat := [0x11, 0x11, 0x31, 0x37, 0x35, 0x37, 0x11, 0x11, 0x35, 0x31, 0x35, 0x31, 0x37, 0x37, 0x31, 0x35]
def r2sG : List Nat := [0x13, 0x15, 0x33, 0x17, 0x15, 0x33, 0x17, 0x33, 0x33, 0x15, 0x17, 0x13, 0x15, 0x13, 0x17, 0x13]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x373737131313, 0x353535151515, 0x373737151515]
def goalM : Nat := goal_294 &&& dom_294
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x50150653303946e9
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
  | 0 => 0xff3cb5383028cfd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1a4565aeded1212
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
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_294 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_294 goalM u ys) : RunD dom_294 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_294 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_294.map (· &&& dom_294)).sublists.all
  (rootCheck dom_294 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_294 roots_294 goal_294 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_294

theorem low_294 : Lower dom_294 roots_294 goal_294 4 := S_294.noCircuit

def dom_299 : Nat := 0xaa00aa00aa00aa
def goal_299 : Nat := 0x8000000a800aa
def roots_299 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_299
def pairsG : List (Nat × Nat) := [(17, 19), (35, 51), (17, 21), (49, 51), (17, 1), (39, 7), (37, 5), (35, 3), (55, 23), (33, 1), (53, 21), (55, 51), (17, 23), (17, 51), (33, 51), (35, 19), (17, 5), (53, 51), (49, 21), (33, 3), (53, 23), (17, 3), (39, 23), (35, 7), (49, 19), (37, 21), (33, 5), (39, 51), (37, 7), (35, 1), (55, 21), (39, 3), (55, 7), (37, 1), (53, 5), (55, 19), (39, 5), (49, 1), (37, 51), (35, 23), (33, 21), (37, 23), (33, 7), (17, 7), (33, 19), (49, 23), (39, 21), (35, 5), (49, 3), (53, 19), (39, 19), (37, 3), (53, 7), (49, 5), (55, 3), (53, 1), (39, 1), (55, 5), (33, 23), (37, 19), (49, 7), (35, 21), (53, 3), (55, 1)]
def r1sG : List Nat := [0x11, 0x23, 0x11, 0x31, 0x11, 0x27, 0x25, 0x23, 0x37, 0x21, 0x35, 0x37, 0x11, 0x11, 0x21, 0x23, 0x11, 0x35, 0x31, 0x21, 0x35, 0x11, 0x27, 0x23, 0x31, 0x25, 0x21, 0x27, 0x25, 0x23, 0x37, 0x27, 0x37, 0x25, 0x35, 0x37, 0x27, 0x31, 0x25, 0x23, 0x21, 0x25, 0x21, 0x11, 0x21, 0x31, 0x27, 0x23, 0x31, 0x35, 0x27, 0x25, 0x35, 0x31, 0x37, 0x35, 0x27, 0x37, 0x21, 0x25, 0x31, 0x23, 0x35, 0x37]
def r2sG : List Nat := [0x13, 0x33, 0x15, 0x33, 0x1, 0x7, 0x5, 0x3, 0x17, 0x1, 0x15, 0x33, 0x17, 0x33, 0x33, 0x13, 0x5, 0x33, 0x15, 0x3, 0x17, 0x3, 0x17, 0x7, 0x13, 0x15, 0x5, 0x33, 0x7, 0x1, 0x15, 0x3, 0x7, 0x1, 0x5, 0x13, 0x5, 0x1, 0x33, 0x17, 0x15, 0x17, 0x7, 0x7, 0x13, 0x17, 0x15, 0x5, 0x3, 0x13, 0x13, 0x3, 0x7, 0x5, 0x3, 0x1, 0x1, 0x5, 0x17, 0x13, 0x7, 0x15, 0x3, 0x1]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x111111010101, 0x212121010101, 0x232323010101]
def goalM : Nat := goal_299 &&& dom_299
def NN : Nat → Nat
  | 3 => 4
  | 4 => 12
  | 5 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb3a7efb9870f259d28c758821628ea41
  | 4, 0 => 0xdace564fd69a9067d69528e2cfd4bf2f8697f572784d5bc774cdb6726d53c4a769d7db9350e0fa272850285726a79775
  | 5, 0 => 0xb1e6eaa9adadbd3c4f65f0214be64acc
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xf943f523f423fc93
  | 4, 0 => 0xdc804fd744d8504fc814fd534d8404d8604f8414fda84fdb84fd434fe844
  | 5, 0 => 0xfdc84fd854fd844fd864
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa00000000aa00a000aa00a0aa000000aa0000a800a800a800a8a800a000a800a0a8000000a80000a000aa00a000aaa000a000a000a0a0000000a000008800880088008888000000880000220022002200220a000a000a000a0a0000000a00000000aa000000aa00000000aa00aa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffff7ffffdecfeadbff6a7fdb773d7dd2f3282d41373d1debdec2dffad28de2cbde425fda520d60c2d2000d40120d00efded7dffedacfe2cbde425fda520d60c2d2000d40120d00a344c099e8c089a282400009400009005cbb3f66173f765d3421bda025adf29f102128200125301d2d0cd7d2bec8c2e20000080000213015
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x400802680a3e36ffdd5fd7fd6f2c0673c84b56fd0f7e7fffdddffffdef3e36ffdd5fd7fd6f2c0673c84b56fd0ff7f9efb7f6fd17f43630ef9556d5156424006380425415045c5f3ec999faf9ab0c0632c80952f90ba3a0c13666050654c9cf106aa92aea9b080610480902e80bd3f98c37b4a902f0ffffffbff7fd97f5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x4688
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 16 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 16 0 = true)
def wireS (i : Nat) := if i < 16 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 16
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
  | 3 => 1
  | 4 => 21
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb0284a64
  | 4, 0 => 0xd31aeb12cfb89c90cd897ca6cb9b91c2b1e6eaa9adadbd3c98525b608ad122df892891fd84ef649069d41f52682be29b4f65f0214be64acc391b8aef34e25d822d7e1d6224eb345524d083022327f220147993a2
  | 5, 0 => 0xb911414ab4e3487daf582a5f94bbeb6377cfe6d411d924e70d9ff77a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x4
  | 4, 0 => 0x24610129206a0491
  | 5, 0 => 0x48008
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 3 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_145 roots_145 4 s ws hint
  | 1 => checkCutEntry dom_214 roots_214 4 s ws hint
  | 2 => checkCutEntry dom_252 roots_252 4 s ws hint
  | 3 => checkCutEntry dom_287 roots_287 5 s ws hint
  | 4 => checkCutEntry dom_294 roots_294 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_299 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_214 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_252 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_287 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_294 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_299 goalM u ys) : RunD dom_299 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_299 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
def RootG (s : Nat) := ((roots_299.map (· &&& dom_299)).sublists.all
  (rootCheck dom_299 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_299 roots_299 goal_299 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_299

theorem low_299 : Lower dom_299 roots_299 goal_299 6 := S_299.noCircuit

def dom_324 : Nat := 0xaaaa0000aaaa
def goal_324 : Nat := 0xa0000000aaa
def roots_324 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_324
def pairsG : List (Nat × Nat) := [(35, 43), (33, 41), (47, 43), (39, 7), (45, 41), (15, 7), (37, 5), (13, 5), (13, 9), (35, 3), (15, 11), (33, 1), (33, 43), (13, 7), (35, 41), (39, 43), (15, 43), (35, 11), (33, 3), (37, 41), (13, 41), (35, 7), (13, 11), (45, 43), (33, 5), (37, 7), (33, 9), (35, 1), (39, 3), (47, 7), (37, 1), (45, 5), (45, 9), (15, 3), (47, 41), (39, 5), (13, 1), (47, 11), (15, 5), (15, 9), (13, 43), (33, 7), (33, 11), (37, 43), (45, 11), (35, 5), (13, 3), (35, 9), (37, 9), (39, 41), (39, 11), (37, 3), (15, 41), (45, 7), (47, 3), (45, 1), (39, 1), (47, 5), (47, 9), (15, 1), (37, 11), (39, 9), (45, 3), (47, 1)]
def r1sG : List Nat := [0x23, 0x21, 0x2f, 0x27, 0x2d, 0xf, 0x25, 0xd, 0xd, 0x23, 0xf, 0x21, 0x21, 0xd, 0x23, 0x27, 0xf, 0x23, 0x21, 0x25, 0xd, 0x23, 0xd, 0x2d, 0x21, 0x25, 0x21, 0x23, 0x27, 0x2f, 0x25, 0x2d, 0x2d, 0xf, 0x2f, 0x27, 0xd, 0x2f, 0xf, 0xf, 0xd, 0x21, 0x21, 0x25, 0x2d, 0x23, 0xd, 0x23, 0x25, 0x27, 0x27, 0x25, 0xf, 0x2d, 0x2f, 0x2d, 0x27, 0x2f, 0x2f, 0xf, 0x25, 0x27, 0x2d, 0x2f]
def r2sG : List Nat := [0x2b, 0x29, 0x2b, 0x7, 0x29, 0x7, 0x5, 0x5, 0x9, 0x3, 0xb, 0x1, 0x2b, 0x7, 0x29, 0x2b, 0x2b, 0xb, 0x3, 0x29, 0x29, 0x7, 0xb, 0x2b, 0x5, 0x7, 0x9, 0x1, 0x3, 0x7, 0x1, 0x5, 0x9, 0x3, 0x29, 0x5, 0x1, 0xb, 0x5, 0x9, 0x2b, 0x7, 0xb, 0x2b, 0xb, 0x5, 0x3, 0x9, 0x9, 0x29, 0xb, 0x3, 0x29, 0x7, 0x3, 0x1, 0x1, 0x5, 0x9, 0x1, 0xb, 0x9, 0x3, 0x1]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xd0d0d010101, 0xf0f0f010101, 0x212121010101]
def goalM : Nat := goal_324 &&& dom_324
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
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 4 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x6c8bdec0
  | 4, 0 => 0x8310c3646c8bdec0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_162 roots_162 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_324 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_162 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_324 goalM u ys) : RunD dom_324 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_324 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_324.map (· &&& dom_324)).sublists.all
  (rootCheck dom_324 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_324 roots_324 goal_324 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_324

theorem low_324 : Lower dom_324 roots_324 goal_324 5 := S_324.noCircuit

def dom_326 : Nat := 0xaaaa0000aaaa0000
def goal_326 : Nat := 0x8a0800008aa80000
def roots_326 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_326 : Lower dom_326 roots_326 goal_326 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888000088880000, 17, 19)] (by decide +kernel) (by decide +kernel) low_169

def dom_328 : Nat := 0xaaaa0000
def goal_328 : Nat := 0x8aa80000
def roots_328 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_328 : Lower dom_328 roots_328 goal_328 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88880000, 17, 19)] (by decide +kernel) (by decide +kernel) low_168

def dom_333 : Nat := 0xaaaaaaaa
def goal_333 : Nat := 0x8aa80aaa
def roots_333 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_333 : Lower dom_333 roots_333 goal_333 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 17, 19)] (by decide +kernel) (by decide +kernel) low_175

def dom_334 : Nat := 0xaaaaaaaa
def goal_334 : Nat := 0x8aa80aaa
def roots_334 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_334
def pairsG : List (Nat × Nat) := [(17, 19), (15, 31), (29, 31), (17, 25), (17, 21), (29, 25), (29, 21), (17, 1), (15, 7), (13, 5), (13, 9), (15, 11), (17, 27), (17, 23), (13, 31), (13, 25), (17, 9), (17, 5), (13, 7), (13, 21), (29, 27), (29, 23), (17, 3), (15, 23), (15, 27), (13, 11), (15, 3), (29, 9), (29, 5), (13, 1), (15, 5), (15, 9), (17, 31), (17, 11), (17, 7), (13, 23), (13, 27), (29, 7), (13, 3), (15, 25), (15, 21), (29, 19), (15, 19), (29, 11), (29, 1), (15, 1), (13, 19), (29, 3)]
def r1sG : List Nat := [0x11, 0xf, 0x1d, 0x11, 0x11, 0x1d, 0x1d, 0x11, 0xf, 0xd, 0xd, 0xf, 0x11, 0x11, 0xd, 0xd, 0x11, 0x11, 0xd, 0xd, 0x1d, 0x1d, 0x11, 0xf, 0xf, 0xd, 0xf, 0x1d, 0x1d, 0xd, 0xf, 0xf, 0x11, 0x11, 0x11, 0xd, 0xd, 0x1d, 0xd, 0xf, 0xf, 0x1d, 0xf, 0x1d, 0x1d, 0xf, 0xd, 0x1d]
def r2sG : List Nat := [0x13, 0x1f, 0x1f, 0x19, 0x15, 0x19, 0x15, 0x1, 0x7, 0x5, 0x9, 0xb, 0x1b, 0x17, 0x1f, 0x19, 0x9, 0x5, 0x7, 0x15, 0x1b, 0x17, 0x3, 0x17, 0x1b, 0xb, 0x3, 0x9, 0x5, 0x1, 0x5, 0x9, 0x1f, 0xb, 0x7, 0x17, 0x1b, 0x7, 0x3, 0x19, 0x15, 0x13, 0x13, 0xb, 0x1, 0x1, 0x13, 0x3]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0xd0d0d010101, 0xf0f0f010101, 0x111111010101]
def goalM : Nat := goal_334 &&& dom_334
def NN : Nat → Nat
  | 3 => 3
  | 4 => 64
  | 5 => 156
  | 6 => 44
  | 7 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x89c5bc1842664bfc003b72cf
  | 4, 0 => 0xfb8f4ac2e0d32d89d34e8740d176dd86cba12348bffa9477a87e711ea0e6d4a3a0d580eb9f8df9f29b86e7c698f8b3e48cee03d9886ba10087865ed587450b058700450a86f9fa8c83f46c66838ab046837d87167bd66d4879fb36b578708bfd711eb7396d1ad0df68251fc666efc21a623116cb5c7cf3515b7487e3579c70c655fe77a85347412a52c9857f4f6d84e94f377e8f48f03e0545502cf642ba1f3f41ff4c22417c8ba33ec98d4f3d3918583bc4a0e837e5d79937b3cf7b361fae12359fa4a1358b10b532158b14303a54812c3102392a940fbd1eac5b121e465d841d0f69741c341d6c13d4323012bc111d0c7edd6b08cda3f207801acc04871207
  | 5, 0 => 0x4821ae7f4469a134430d73c142d182db42605f99419fd12e3f3659a93f0586db3d6ef34d3b6659f33b3fa0f73978f6843906d79838502d7037e515c635ddcd52359849083589951634a3661f33e050cf3353ec863230286231aacbc72fe4a2402f3d26822b4e69232b4ad9c82b11370d2a7cb84a28b685482835b1562671416823c0d42f23a74f552098c3bc1d6bf32f1b6907651a99a7871a49f266185f89ee180b51b217bbe7ec16bd23c41600eee61581ffa41406e3de12ca608f11bb3b5d112d3b31108c4e8b103de74a1020d70c0de12dc50bba39590976eb3d08d6e54b068a5de004bb953704686495035519e102ba828b025869a200da4b6100647e3b
  | 5, 1 => 0xb8f9a057b6a39c07b5a4e825b1adeaeeb175d579ac7ada9eac0a796eaa8c881aa9cc3a16a7e93cbca7149b01a4fd530ba3224e47a088156f9fe4736d9dd0765a9dcbf49d9b9264569902c45293c0fa8d9053ce5990092cdf8cce55f58c195954861db228816ea2c17fa8793a7dd0cf807db9247f7d9e02f67b8afaaf7a91f70a783bf2ba7817e7c677fb1542750f4b5774ed09e374e61af97445769f736bce4b72e5477b718dd78a6ae3ab6768b34e1766dfc50d66027ff763a8ae0162f019b861ea13f461799cba5a590a4358607da8577e9a4a56c7333b5623913955c26cb255397c11540f942651d182224fc445904f004b504c15ef8349e5f99f4845cbc2
  | 5, 2 => 0xff237779f66cd052f1aa1ef0f1a577bff129fd54eebe353fee593e1ced1443fbeae283ebe9930a52e42314b3e189f794d72d1c2acfd9b828caa04f7ec9695b6ec853c813c75ee52ac653ebeac498f2e4c2d8c2bdc01dda02bf160317be0658d3bcc97bacbc3e4c7dbb4eb9bebaa78261
  | 6, 0 => 0xf031c480e6d93829cc03f72dc8e1f664c46543acc218bc41bf245289b52261deab07f5e1aa06d120a7f82e909117c8998d69728c8a58137789994ecb8374485176ebcc1175f6e9286c9e5cd16b617faa6045eeec56da99b251e4e8994d820d5b4aca6e464a2a685447dde0e9437109f83078e24d2fb175722db7428c2d8f7c272d70ffe02c3606f42b0e18de28c191732495e4b422dd7a9d2025db881a23d3a1118cc42c115c92d7108217f200698620
  | 7, 0 => 0xf675e4e7acb502b37104f87b70b0c03f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x4b546ce42a4c6d969b3
  | 4, 0 => 0x8b0cf944acc4f0a486d18a144250500486dd69b4ad40f97490c518a4ad4151b4ad2d51f4ad0cf934ad0d8a54a0a90804aec4f8a4acc4e0a4ad0d59b468c500a4
  | 4, 1 => 0xad4d5214ad210954aca9081486f98a14ad0cd144acc4e8a4aca8f824ad0d8994ad315214acbcf8a4ad495214ad3d5214ac6ca0a486c4d8c4ad215274970d89b4
  | 4, 2 => 0x626c5004ad3d51f4870189e4b32d521468c508a486d189f43e505004b10cd94462b4d8a480c551b480c4d8a486f18a34910d3144a0a8f80486c541b486c98a14
  | 4, 3 => 0xaca90824ad410974ad2d5214aaa90804ad455214acbd084486c530e4ad35ca147cc508a4ad550974ad0cf9548f0d8a2486c569e486f18a64ad395214ad0d2944
  | 5, 0 => 0xad121b13eb5aab142296b43628492d691098a15ad0d5211cb62b433e516443425002d086c4f80500c4f8a0095a1b562856b315a7c52d686c511b5ad0d89f2eb5a9c362856b478684a2d680c551f5
  | 5, 1 => 0xad058a114b5a1b13e216b4362842ad662b908a5b95a42128b5a4c362856b313e2802d6a0f15215b35a82a42b59e354229404380c4da5662845075ad558aa42b5a03962854056aaa90a5686cd8a15
  | 5, 2 => 0x10d89b00966b21282961b1547c02d69d0d8a15ad3e1b13eb5a1b13e596cc3628462d9970d8a15015a1313e9598a1142161b13e5002d686c50915ad0e03136b5a0b154856b4362845ad686b4f945
  | 5, 3 => 0xb50e03c42b5a1bc62916b31422832d686e95215ad221b042b72b313e296b3c548452d67ec508a5ad5642a42b5a1b13e196b4686c4fad686e90945acc508a12b598ac42296b5086b10ad67884a0a5
  | 5, 4 => 0xb3018a114b5a1b1423d6b435884a2d6870989f5ad221a728b5a83154856b35628452d6950d8a15b30d8a842a02b5054852b50628452c36284700586f18a200b1e1b142016ec786c50ac372c50805
  | 5, 5 => 0xad01e2a42b5a1b142356b5186c50ad6627c5085b9223b142b5a1b862856b31425052dc8f0d8a15ad55cb142a02b2128292cb15a8452c380c4f805b3018aa42b5aa4362856e56867ca2d68684a045
  | 5, 6 => 0xad0d8a71cb5a8313e296e4362b4fad686ed8a15ad0de3144b721c0627d6b313e2832c37ac50805ad0dbb136b5a1b142316b4b86c50ad586c50805ad0de314eb598aa42296b4362a50ad686f10975
  | 5, 7 => 0xad0d8a12eb5a03154856b4362841ad680c508a5ad361bc42b0de2a42016e4374c50ad690c57a15ad09e3142b5a1b14209405684f10a5686c5421586f109400b5a831547d6b35627c5280ad4151f4
  | 5, 8 => 0xacd58a014b121b13e016b5086c4dad6970d89f5015989b149598aa3e296b4378d50ad686c50875ad0d89b30b72b3142116843628402d6627ca0a500c508a0095a1bc424140563e50525662b508a5
  | 5, 9 => 0xad0d8a102b5a1b1546d6b43627c12d686c50865ad0de2728b5a1b1507d6b4c86c50ad686c4d94586c552100b5a7c36285405686c4f2436284a005
  | 6, 0 => 0x16ab43627d404378c50805015a43154856b4378c56a16b75a1bc6285805686c55215ad424436285805690c508a5ad0e03c6285805686c509450002b4342512b4886c50846ad221b15885ad56910d8a1601661c062854056a10d8a15
  | 6, 1 => 0x15a3c362856b4378e98a16015a1b962856b5586f18a160002b43626d005686c551f5015a1b13e51400086c50804015a1c062856b4886c55216ad221b14229ab4886c50946015a44342514056a10d89f50002b313e292b4378c50806
  | 6, 2 => 0xb35a1b15485acd686c50946015a1b15c85405686c4f805b35a84362858059acc508a5015aac36285400086c4f804b55a1bc62858056870189f50172b486285405686c508e5
  | 7, 0 => 0x15a1b13e802b4362852b4378c50ad9ad0d8a15
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2aa02aa020202020202000000aaaaaa00aa22aa00aa00aa00aa008800aa000000a800a800a000a00022aaaa0022002200200020000a000a000200020000aaaa
  | 1 => 0x22222222222222002222202022220022222200002202220220222022202000000aaa0aaa0a0aaaaa0a0a0aaa0a0a0a0a0a0a0a000a0a08080a0a00000a000a00
  | 2 => 0xa0a0a000a0a08080a0a00000a080a080a020a000a000a000a0008000a00000008a8a8a8a8a8a00008a888a8888aa88aa88aa00008888aaaa8888888888880000
  | 3 => 0xa8aaa8aaa8aa0000a8a8aaaaa8a8a8a8a8a8a800a8a80000a800a800a8000000a2a2a0a0a200a000a0aaa0aaa0aa0000a0a2a0a2a0a20000a0a0a0a0a0a0a080
  | 4 => 0xaaa0aa00aaa0a8a0aaa0a0a0aaa08880aaa00000aa8aaa8aaa88aaaaaa88aa88aa880000aa0aaa0aaa0a0000aa00aaaaaa00aa00aa00a000aa008800aa000000
  | 5 => 0xaaaaaa88aaaaaa00aaaaa8a8aaaaa0a0aaaa8888aaaa0a0aaaaa00a0aaaa0000aaa8aaa8aaa8aa00aaa8a8a8aaa8a0a0aaa80000aaa0aaa0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x70043309900070043309900070043309965dfe7cfff9b405f224ff69900070043309900070043309900070043309900000000000000000000000065dfe7cfff9b00070043309900000000000000070043309900070043309965d8e78ccf02
  | 1 => 0xda7f3a7ff6fdda7f3a7ff6fdda7f3a7ff6fd9a27187330fd9a27187330fdda7f3a7ff6fdda7f3a7ff6fd9a201830006400070043309965dfe7cfff9b000700433099000700433099000700433099000700433099000700433099000000000000
  | 2 => 0xfff8ffbccf66bfa0ddb009669a2018300064fff8ffbccf66fff8ffbccf66fff8ffbccf66bfa0ddb009669a20183000642587c5c3399b0007004330992580c58009022587c5c3399b00070043309965d8e78ccf022580c5800902000000000000
  | 3 => 0xffffffffffff9a27187330fdfff8ffbccf66fff8ffbccf66fff8ffbccf669a2018300064fff8ffbccf669a2018300064fffffffffffffff8ffbccf66ffffffffffff9a27187330fdffffffffffff9a27187330fdfff8ffbccf66fff8ffbccf66
  | 4 => 0xfff8ffbccf66fff8ffbccf66fff8ffbccf66bfa0ddb009669a2018300064fffffffffffffff8ffbccf66fff8ffbccf669a2018300064ffffffffffff9a27187330fdfff8ffbccf66fff8ffbccf66fff8ffbccf66bfa0ddb009669a2018300064
  | 5 => 0xffffffffffffffffffffffffffffffffffffffffffffffffbfa7ddf339ff9a27187330fd9a27187330fd9a27187330fdfff8ffbccf66fff8ffbccf66fff8ffbccf66fff8ffbccf669a2018300064fff8ffbccf66
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf7ecfcefa7f93080a80184a8008000008028ff6efeef2fd1f76cfcef27d1f76c74ee23d1c76c04ec2151470800a82051c76c54ee2351012c50ae2350b966fe4f0fd03100700a02d00100500a0250f64024400081300020000080b866fe470f80
  | 1 => 0x3180f80b86f80180880984780180500a82783180700a82f80180000880783080a80184a83100700a02d0010000080050fffeffffbff9fef6ff579fa9fef6ff579fa9fed2af519ca94e928b119c29ced20750982946900110902908928b119c28
  | 2 => 0x10900a86056012d00ac6156010900a86056002d00a46106010100084056000100004006000100004006000100004006feffaff5fdaf469901b0f02fceff8ff5fd2fff7f77fe7bd7471901b87057fe7ffff77f87ce7f07f47907461901b07007
  | 3 => 0xff7f77fe7bd7471901b87057ff7fffff7fd7cf7f57fe7b574f1b03b87857471901b8705708130310580600110110500601ad50aee37e00810000c02ef76d74ee63d7470900a86057312d70ae63d6010900a86056012d50ae6356012d00ac6156
  | 4 => 0x99b8bb9fc7e09bf53befb7e01bd51bef37e09bf03bcf97e019901b8f07efeffaff5fdaffefffff7ffafceff8ff5fd2f469901b0f02ffed3af51dcaf46910110d02fb8f7ff57dfae08938b11dc2e00910110d02e08930310d82e00910110d02e
  | 5 => 0xcfff8ffdfd7f4f9b8bb9fc7fcfff57fefb7f47bd51bef37fcfff07fcf97fffdbaff9fcff47bd51bef37f479901b8f07fcfffdfffff7f4f9b8bb9fc7fcfff57fefb7f47bd51bef37f479901b8f07f09bfdbbfff7e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x244000008102000204000006102000184040006100000144080005101000144000004100000084080002101000084000000002000000040000000
  | 1 => 0x6124800180920006008800140420000234408008c10200124408004910000120408004810000038408000d10200030408000a101000284000009101
  | 2 => 0x50234809340a2004c024801244820211038808404d2020e030808380a2020e008808340a2000c124800280c2020a01880828062000a0088082802200
  | 3 => 0xd000880a340c2028c0188023002200
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 94 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 30 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 94 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 94 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 94 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 94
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
  | 4 => 88
  | 5 => 217
  | 6 => 45
  | 7 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9998b7c493d3eb808d36d33f8ab0558885f8da96855fe93f8080ea957f2689a67a8224b477bbadcf76ebcc11739b85b2718dd78a708a76cb705a0f216bd530446b617faa6702493965c117f860d98b5d5de4c6205c8b42c354df4fe8540f942653d874e451503a6e4b01ce1b493a6a8647dde0e94730638c3dd435d43ab6d2c83a8f851235abf27d354546732fba1c162f3d26822dbe8da42db9c47a2d67d06d2c5436cf2c2340952a275d01281e25f2248668d823af86ac2318265e2025db881f02751b1d6bd4931b55a4c017bbccdb1570cb97154224fb13c0e96312ca608f10b75a510ed767630d0990990bcc064d068a5de004ffb32802eb9b96023b97df
  | 4, 1 => 0xfe7de797f297627bf0d57d35ec6b0a9be561de31e1e3fc91dc18518ad9144137d5191f17ca4d74a3c2bdfb37c203feecbcc97bacbb4eb9beb52261deaec10c98acb502b3a7149b01a653ad6da2dc4860a2cf91aaa2ad85d09dd0765a9d995718
  | 5, 0 => 0x30a913a22fb175722e667d8e2e5161a72e36b3842dbe8da42db7428c2ce7be9d2cb59a522c3606f42b9e7c0c2a1d40742901b98128c1917327cd870f2683a6a925843f3c235d0dfb22dd7a9d22b37fe1223cd9d0207bc31e2025db881f4adac51efa87861ef26be31e981ba91cb4011b1c8b962d1ad93cba19e7cbcd1851ec4c17633447170f9d591640d21c15d3adb015c4d96115abebed154224fb14dfa775127f48751221538a11ebf93e10cba44c108217f21020d5030fc8ffe30e72fd7d0e49de6b0daaab350c2dd6b10bd99e750bcd1e830aa2d9bc0a6ea4ce08f261cb08e534bd08bdc19204ef5a5a0488a16e034f557e02cb00780154312800698620
  | 5, 1 => 0x694023e869210a1868bb69ba681b054867a8ce1e67a76b5c66d7c24566a4ab87657f5c416045eeec5ea688c45e080bab5a42fa265a28d8ee5a007e4e58e64f575863206256ff6ef651a219ce507411ea4f5914254f41e21e4e887e504e54196a4e4983a24d0d821e4b07d98e4aca6e464aa0d95d4a2a68544a1528034957dd8e47dde0e947601d4846484aab4613c72646122875444909be43767f6e432247324262db93402ddd7a3e9c1f603e05085b3da59b923c2dd3243b069de73adb13613ab067673a61de21395252af39402317384efed237d12d94378f3fdb3557e2d534bede9034a41a5c345888b433e2cd4f32eefb0f31abae59318b3f6930e4880b
  | 5, 2 => 0xbef5e2b5bebe334bba89061ab52261deb4f858dbb4a49e3daee45223ad584c4aad3f91e5ad0fe475acb502b3ac373f12aa8f6dd6aa06d120a82fb765a676f2f8a3e7058ea3b0fa16a196d94a9ee312979c7d2a9e9afe6ed99ad905969998b7c49849608491c794f3908207598e728f0a8d9c4de08b1a8a638aba4eb18ab259898ab074248ab0558889b1aaf18626da928618d5f4825c9ced817311118152be4a80c53938803c2e1f7f2f22397f2689a67f2114307ea689427d6ab0427aa56a3f7a6d1cd379f1ead8797257a675f6e9287251fc387235802b7104f87b70b0c03f70adbc566ed7e8986e98b21d6c9e5cd16bb70a056b617faa6abffd246968fa1b
  | 5, 3 => 0xf7cacd7af675e4e7f1b910c4ef4f993fec79005cec73a32eeaeea4e1e7ff7c74e14f79dddd4498a0daec3acdda42e98dda13b674d8fb8afad0891032ce591a4ecd987deacc50af37cc03d891c8e1f664c5561857c33fbab7c218bc41c1f95725bf245289
  | 6, 0 => 0xf675e4e7f1ba4b30daec3acdd13a4a4ec9103db0ba71a273afec3526acb502b3a676f2f89ba98b399ad905969a39d2608fffb4b9835b4a0e7f2114307104f87b70b0c03f6c014fb56a72b08469210a1863905cd95f28fb5e5ed4c3225b7fbb7458632062572730b94b152e9c431cd1bc42ddf88f3500b60734bede902f5d3d362dc726372dbe8da42d1cc7a427e052a1278c1a65270b9e182441ac78211a77a51d06ad181cb274dc1a4f0e031640d21c0d3e8cc2
  | 7, 0 => 0x63905cd934bede90
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x45cb6b001464100ced8c470155e22d41c62c0400c18713e60c30cbb5371f28442d06a70c052025218c9c0008308840f0
  | 4, 1 => 0x1db69c2e48a7014ada1d9c40adbc1100704
  | 5, 0 => 0x1912910d318019700060a04310330045030f0414070002cf4510113516182c30405883560c328a0462811c6343040299
  | 5, 1 => 0x10f1032831100da49058b0110113511810400cd18344720428a04428128a34728658000004300a00018138a0400c0101
  | 5, 2 => 0xc14912911111810800560db0c64002984d110004f3462800410ca0581c049828a54f04404d4463cb254106443295283
  | 5, 3 => 0x111581804400164001074524965814403ca2c7
  | 6, 0 => 0x40000081000001001000001040000000000040000040001000001000000001
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_175 roots_175 6 s ws hint
  | 1 => checkCutEntry dom_328 roots_328 5 s ws hint
  | 2 => checkCutEntry dom_333 roots_333 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_334 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_175 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_328 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_333 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_334 == dom_334) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 42350 zs symsG zs (hk 42350 zs)
theorem ori_ok {u ys} (h : RunD dom_334 goalM u ys) : RunD dom_334 goalM u (ori ys) :=
  pickMin_runD 42350 ys h symsG ys (hk 42350 ys) syms_ok h
def Z (s : Nat) := bar dom_334 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 156 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 156 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 44 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 20 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 44 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_334.map (· &&& dom_334)).sublists.all
  (rootCheck dom_334 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_334 roots_334 goal_334 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_334

theorem low_334 : Lower dom_334 roots_334 goal_334 8 := S_334.noCircuit

def dom_337 : Nat := 0xaaaaaaaa00000000
def goal_337 : Nat := 0x8a080a0000000000
def roots_337 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_337 : Lower dom_337 roots_337 goal_337 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888800000000, 49, 51)] (by decide +kernel) (by decide +kernel) low_241

def dom_338 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_338 : Nat := 0x8a080a008aa80aaa
def roots_338 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_338
def pairsG : List (Nat × Nat) := [(17, 19), (15, 31), (49, 57), (29, 31), (61, 63), (35, 51), (17, 25), (17, 21), (35, 43), (55, 63), (49, 51), (47, 63), (33, 41), (29, 25), (47, 43), (29, 21), (17, 1), (39, 7), (45, 41), (15, 7), (37, 5), (13, 5), (13, 9), (35, 3), (15, 11), (55, 23), (33, 1), (53, 21), (61, 57), (55, 51), (17, 27), (17, 23), (35, 59), (33, 57), (17, 51), (33, 43), (53, 63), (13, 31), (45, 63), (29, 63), (33, 51), (17, 57), (39, 63), (49, 59), (15, 63), (13, 25), (35, 19), (17, 9), (17, 5), (13, 7), (35, 41), (39, 43), (53, 51), (29, 57), (13, 21), (61, 59), (15, 43), (49, 21), (35, 11), (55, 31), (33, 3), (47, 31), (37, 41), (53, 23), (49, 25), (29, 27), (61, 31), (55, 59), (47, 59), (29, 23), (17, 3), (39, 23), (13, 41), (35, 7), (45, 57), (15, 23), (49, 41), (15, 27), (49, 19), (37, 21), (53, 57), (13, 11), (45, 43), (33, 5), (39, 51), (37, 7), (33, 9), (35, 1), (55, 21), (39, 3), (55, 7), (47, 7), (37, 1), (61, 41), (45, 5), (45, 9), (53, 5), (15, 3), (29, 9), (47, 41), (55, 19), (29, 5), (39, 5), (13, 1), (47, 11), (15, 5), (61, 21), (15, 9), (49, 1), (61, 25), (17, 59), (35, 63), (37, 63), (13, 63), (33, 59), (17, 31), (49, 63), (13, 43), (37, 51), (13, 57), (35, 23), (17, 41), (35, 27), (53, 59), (45, 59), (33, 21), (39, 31), (37, 23)]
def r1sG : List Nat := [0x11, 0xf, 0x31, 0x1d, 0x3d, 0x23, 0x11, 0x11, 0x23, 0x37, 0x31, 0x2f, 0x21, 0x1d, 0x2f, 0x1d, 0x11, 0x27, 0x2d, 0xf, 0x25, 0xd, 0xd, 0x23, 0xf, 0x37, 0x21, 0x35, 0x3d, 0x37, 0x11, 0x11, 0x23, 0x21, 0x11, 0x21, 0x35, 0xd, 0x2d, 0x1d, 0x21, 0x11, 0x27, 0x31, 0xf, 0xd, 0x23, 0x11, 0x11, 0xd, 0x23, 0x27, 0x35, 0x1d, 0xd, 0x3d, 0xf, 0x31, 0x23, 0x37, 0x21, 0x2f, 0x25, 0x35, 0x31, 0x1d, 0x3d, 0x37, 0x2f, 0x1d, 0x11, 0x27, 0xd, 0x23, 0x2d, 0xf, 0x31, 0xf, 0x31, 0x25, 0x35, 0xd, 0x2d, 0x21, 0x27, 0x25, 0x21, 0x23, 0x37, 0x27, 0x37, 0x2f, 0x25, 0x3d, 0x2d, 0x2d, 0x35, 0xf, 0x1d, 0x2f, 0x37, 0x1d, 0x27, 0xd, 0x2f, 0xf, 0x3d, 0xf, 0x31, 0x3d, 0x11, 0x23, 0x25, 0xd, 0x21, 0x11, 0x31, 0xd, 0x25, 0xd, 0x23, 0x11, 0x23, 0x35, 0x2d, 0x21, 0x27, 0x25]
def r2sG : List Nat := [0x13, 0x1f, 0x39, 0x1f, 0x3f, 0x33, 0x19, 0x15, 0x2b, 0x3f, 0x33, 0x3f, 0x29, 0x19, 0x2b, 0x15, 0x1, 0x7, 0x29, 0x7, 0x5, 0x5, 0x9, 0x3, 0xb, 0x17, 0x1, 0x15, 0x39, 0x33, 0x1b, 0x17, 0x3b, 0x39, 0x33, 0x2b, 0x3f, 0x1f, 0x3f, 0x3f, 0x33, 0x39, 0x3f, 0x3b, 0x3f, 0x19, 0x13, 0x9, 0x5, 0x7, 0x29, 0x2b, 0x33, 0x39, 0x15, 0x3b, 0x2b, 0x15, 0xb, 0x1f, 0x3, 0x1f, 0x29, 0x17, 0x19, 0x1b, 0x1f, 0x3b, 0x3b, 0x17, 0x3, 0x17, 0x29, 0x7, 0x39, 0x17, 0x29, 0x1b, 0x13, 0x15, 0x39, 0xb, 0x2b, 0x5, 0x33, 0x7, 0x9, 0x1, 0x15, 0x3, 0x7, 0x7, 0x1, 0x29, 0x5, 0x9, 0x5, 0x3, 0x9, 0x29, 0x13, 0x5, 0x5, 0x1, 0xb, 0x5, 0x15, 0x9, 0x1, 0x19, 0x3b, 0x3f, 0x3f, 0x3f, 0x3b, 0x1f, 0x3f, 0x2b, 0x33, 0x39, 0x17, 0x29, 0x1b, 0x3b, 0x3b, 0x15, 0x1f, 0x17]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xd0d0d010101, 0xf0f0f010101, 0x111111010101]
def goalM : Nat := goal_338 &&& dom_338
def NN : Nat → Nat
  | 4 => 5
  | 5 => 75
  | 6 => 195
  | 7 => 87
  | 8 => 14
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe0934afcbd5f6cc08ae788c4671ae21e1234cb90
  | 5, 0 => 0xe3c6fb4fdf885deddc7c336bd3fb7cd8d1cf9c8fd0ba6152c902e96dc868ab88bb584563b027b630ae209cebaca81989ac36b442ab766300a69adcaaa209eeac9e427d5697565a2895a0e293959abf5594bf5ef89472bd1e932038af931ef61989954e22817ab67d7f302a4e7f261e087b13add87a75d6b073934cb872be5ecb72179ff16ddb3e0666910b1c65c7288662e371b8609b99ba5e9e55f35d7897b55750a06856904c7252a7017542c4647640cb83c33e7ad4563cdbae0d3adb48833a0b85f136cac09f30b56c852c6a1e402b3c4f192a5acb7e20595c9813966b540f057d560e181f2e0c0dfe1407742f910465278d03dedb95027b3ee401baeda2
  | 5, 1 => 0xfbe15e41fb662f34f864d436f6d54136f6261a37efd35de4ec2bb8f8ebdf49f7eb426fe6ea86f921e994bdc8
  | 6, 0 => 0x4f3ccf104d8d1a494d667a834d300857498ca529494cbe03494093d148e810a248a115a5480da56d4410611743d9eeeb42fe9c1741fa48f9411ba97b3fefa7293db5c0103c7ad41d3c1d1df73ba58a8b376bcac737598bf4353b68ff35208af932a161072c9d34412c6a0bf72c5de1c52a906d8829ca0cd926f15fe6217313c0216ca50e20dd45941f68f2a61dd727211cbb51de1ad20de41aae8b251a2456ae196c79ef188530651884234317bed9891739d027168ce1f5163c5c301515e234102a8f250e1e50ab0dfa90470bbfc8c80ba705710b1b85cf08138e4f070181a8066e117006044dd6054c711704a401d2048b15be03f7871d03beaeb9020b135a
  | 6, 1 => 0xa679eaaba4b482dfa0ff019d9fd12fcb9d1d3c5d9d11b48c9a2a63e5994326b99921b18f963431cb95292292950f84b09379eadf8e6ea26a8db055698caa6cfa8b41d90e89ca1f4389965142898b198787e7198f87e0369a875b96fb871fe558854990cb85131e9f82ae969982a26c6780f1756f7e632d827cebf44f7a33d05179ebffae79dd5f41784670867721d03673e3727072ffdc8070f315c76fb6dd6f6f236d376cab1e126c29ffdd6866debf68306c9366ee5b5d6601f60763909be762750ecf61ad232161184cc25f0b86095d460c4a5bcbe7ff5acfa06059bf214658a1647d5627bf70561f5908561a51d154f610ff5426785552ce528551d5c8e8
  | 6, 2 => 0xfadb4020fada3d00f9a24302f8f8446ef7488fa7f721efe1f70f0074f6eb7db5f686a831f5ca5427f513f732f3c75191f2e3527ff2764765f06b0ce6ee2f54d9ee157c9febb5be57ea3782d7e98125e2e7cdef60e51f7f99e4f1b071e4d83b96e2eef79ce2cb74dddfd4a791dedc0057de566c11de4805eadc9df76dd4a7b824d441d641d4286096d3858237d2cb7239d2c39ac1ceb339f5ce8afb28cca7ff76c8958f46c7b5b1bfc6307b79c5936bb1c423b4c0bf707da7bed15792beab6961b9f5d13cb9e60483b8edf562b6065b1fb4912473b3d4253ab21072a1b0db9877b0655326b003abe8afbfc334af07e675adb2fc7baab14ebaaa5cbc4da81a538a
  | 6, 3 => 0xfde1edb3fda9979efc89c7e3
  | 7, 0 => 0xbca54ea5ba8582afba2cff80b459f62faf2f048fa9cc8ee8a85181ce9ce60e199b0efbb79a7ad9ea958f86db90807d858f1c15ff8d3853d38b69458c8ab168cd895c7ed3865ad11281bfbbee7dff52f775d0049c6f26dc916eee867c6b59088f6a3d334c6853ef5268306c93670f43055b7c71b55a0cafda596faafc53eff2de520cf72c4f9b5aef4f8cf4c844ca7115441061174408899f434c35954295d8a03ff828d33decee5437756a573568a39e354fd0ce301646702d7f4b402d5688ff2bd84d7f253627812220875521aa4204215584d91ea81e6f1ba1ab2b1b992981195f426817fef66413154d1f0d3275db09e19cc308138e4f0807641d03883c8d
  | 7, 1 => 0xfc86c7ecf864d436f6580d7df236644de6c50827e2ab0400e0fbcc4de0349816d98b700bd8ee6043d8334a3bd4a1c6c6d2f211ffd2cb7239d295000dcc48e9f4cc148f3ec75f40afc56b6733c55279f6c31ab7c6c081bdeebe74f735
  | 8, 0 => 0xdc9df76dc351e60ab49124739ec43a1e9d1d3c5d6c29ffdd517986f44ad05ee945e6b5a443d9eeeb2db679842073f36d199670ac0bbfc8c8
  | 9, 0 => 0x9efb6862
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
  | 4, 0 => 0x4e6860b48cb4d1248668a0d4826890d45a689014
  | 5, 0 => 0x8cb4d1422ae56a5360160af5a9cd2c35a6ca035809cd0d02b19fa7343556a84e6c1aad4e6818054e6868c06b11fad4e6960ab4e686ac25a6ca0358cbd6a736b0539a1a2d63395a6cb2c65a68a035
  | 5, 1 => 0x829cd8d12ae56a84e6d40435a68a2488268a0d588b4d9406b05cad3c51632732341ac15a9cd97588e569a28ab4d140605602d4e68028082b4d1248d0169a28b05f9a283560af36506ac67264a0d5
  | 5, 2 => 0x86e4d941ab1939a1a0d602d34500ac1385068358cfd69a28b1d7ad3651632f5a6ca2c162b4d14582e8d941ab1939c1a0d5fa734340ac63650683588b539a06b05c9b2435633934506ac132506835
  | 5, 3 => 0x8268a111ab056a7342d60ad36504a9b2834181582e56a73ab19cad3649632d32501ab9345068158268a0d14b1569b280d60af4e6c6ac15a6ca10582e4d961ab04d141a0d5fad4e6802bf4e6868c5
  | 5, 4 => 0x109cad3451569b280c02c15a9d11a5365068c06b05ca73a355cad345002a7343418158cb4e1406ae4d141a3160c034506abf5a68a015
  | 6, 0 => 0x8ce56a73615a3395a9cd95682b539a1a0da0b95a9d11b68ce569b284da3394e6ca0d682e59ad4e6da0b9646ca0d682c96a7360d80467eb539a58cb96a7360da0c05a9cd1460104d941a0d633f5a9d21b682e56a03645a3385a9cd836
  | 6, 1 => 0x1156a7360d60b9689cd8d682e55a73635a0ad586ca036010539a1a0d60b65a9cd836829d21b1a0d80417eb4d14582b969b280d80415eb4d94582e939b1a21a0b962b539b682e539b1a2da3394e98d8d68cf9cad4e6da3395a6ca036
  | 6, 2 => 0x8cfdca73635a0b95a9cd0568ae56a736519cb75a9cd80682e539a2835a33d72b539b68ce5bad4c6da32d529cd83682e56a7426d80414e6868a582e539b3035a0b9529cd8d6829d21b1a29a3396eb4d94672b539b0601a23f72b539b6
  | 6, 3 => 0x119cad345163375a9cd8368ce569b2845a3395a90d94682f1c9b2835a0ad3660a03682b549b280d80395a6ca00582e4d941a15a0ad4e6c283682e57ad4e6da0b95a9cd876829cd941a0da3396eb539a68d01c2d4e6d80417294d8d5
  | 6, 4 => 0x82e56a73e69a0b75a6ca03600e56a734015cad4e90d8068ce592d36518041809cd0d5011969b280d60c04e90d8d68ce56a6486da0ad586ca1160105cad364960b96eb4d1460109cad3651634072b4d9468ce572d4e6da0bf726ca0d6
  | 6, 5 => 0x10dcad365160b75a9cd03682e59273635a33968b539b68ce5c27363580465a9cd0358cb53a4360da0b93650688682b539b100d802d4e6c180582e582d4e6da0b94e6c88d682e539b1a1da0b95cb4d94680e56a73601a0b95a9cd086
  | 6, 6 => 0x82e5a2d365180415eb539b582e592d3451a0bf5a9d01a682e539a1a21804172b4d96572b539b280180415a68a03582b4d94220da0ad486ca0368ce56a73661a3395aa539b68ce56a63651a0b94e94d8d68ce56a7364da0ad5280d836
  | 6, 7 => 0x82e58ad3651a32d4e98d83682fd6a73435a33c72b4d94682e56a73609a0b96eb529b68ce56a7466da32d4e6ca0368ce56a74c69804672b529b582c969b280da33f70b539b6829cd8d100da2395a9cd8368ce56a73451a0b96c9cd8d6
  | 6, 8 => 0x7ee56a73601a0b94e6c68568301bad4e69a0ad4880d83682e56aa4e6d804176b4d945011a02d4e6960bf5ab0d9460111cad365163405a9d21b60105fa7343560ae4e6c683682fd3a43635a3394e6c683682e569b2829a33f72b4d946
  | 6, 9 => 0x82e5ba7406980445a9cd83582e5b9b2835a0b95eb4d94682e56a03451a0b9365068a68ce592d4e6d8046726ca0d50111cad4e6960b95aa501b6010602d345160ad4e68a03683016a4365180415a68a11582e4d941a0da3395a9cd916
  | 6, 10 => 0x8301a2d4e6da0b96e9cd0d682e569a2835a0b95a68a0f682d56a7360da0ad4e84d83682e5b2d4a6d8046729cd0d58ce5b2d4e6da3394e90d8d682dd3a0360da0a94e6c683682b501b280da33970b4d94682e56a73639a3395a9d29b6
  | 6, 11 => 0x82e592d4e698041749cd8d583016a7366180417268a0d582dd39b1a0da0b9365088d682e5b2d3651a0b9486ca0d682b53a0340da0ad3650683682b4d941e0da0b95a9cd86682e56a7362da0a736345036011939b1a0d63395a9cd846
  | 6, 12 => 0x20c0726ca0d60115cad365160b95c9cd8d6
  | 7, 0 => 0x105cad406ca30082f1cad365180417eb562736c0004472b539b582e56a736341b8082b539b280d804172b539b14c0004172b529b50119fb95a9cdb4180e56a73651c04172b539a28d05cb65a9d21b782e56a7406c1b8082e56a73661804172b54a736c020b95a9101b6
  | 7, 1 => 0x20b936506a8082b53a0360d804672e16a736c020b96e9cd8d60105cad4e6c8b0082e56a74069804172b4d941ac020b95a6ca0f60105ca7363453000119ca73635400083016a734a020c05a9d21b60105cb55a9cdb0082e539b1a0d80417ee569b28c020b96e9d01b6
  | 7, 2 => 0x105fad4e90db008ce56a7360da0b95a9cd941af05cb768b539b700020a736341a808301ca7363580008ae56a736a020b95ab0d94600020b94e686a8082e5b2d4e6d8041729d21b1ac020ad4e6c68360105cad4e686b0082e56a74a6da0b95a9d21b1ae020b964b539b6
  | 7, 3 => 0x105cad4e6c430082b54a7360d800072b539b00b05fb95a9cd8d70105cb75a6ca34172b56273651c0008ce569b28b05fb95a9d01b70119cb75a9cdb0082e569b280d804172b539b0ac020b94e6ca0d601056ac4e6c1b4172dd6a7360dc00082fd6a734a020ae5a9cd836
  | 7, 4 => 0x20ad36501a808301cad3651a0b95a9cd9406e020b95cb539b600020b95a68a28082dd6a7360d804172b4d9422c020b95a90d9468301cb75a9cdb8001196a7360d404172dd6a734c0234072b539b682e5bad4e90db8082fdca7363580008ce56a734a023395a9d21b6
  | 7, 5 => 0x82e5a2d4e6d800082b539a06a020ad4e90d8360119cad4e98db008ce56a73651804172c969b28c020b94e6c6886
  | 8, 0 => 0x82e56ac4e6d8041729cd8d582e56a73635a0bf72b539b682e56a7406da0b95a9cd94601056a7360d60c072b539b60105cad4e6960b95a9d21b60105cad365160b96eb539b60119cad4e6d60b95a9cd836
  | 9, 0 => 0x4172b539b5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a000a000a0000000a00000000aa00aa00aa00aa00aa00aa0000000000aa00a000aa00a000aa000000aa000000a0aaaa00a0aaaa00a000a000a000a000a0000000a00000000a00aa000a00aa000a000a000a000a0000aaaa00aaaaaa0000aaaa0000aaaa0000a0000000a00000000000aaaaaaaa0000000000aa00aa
  | 1 => 0xa0000000a00000008a880a008a880a0088a800a088a800a08888aaaa8888aaaa8888888888888888888800008888000022222222222222220a0aaaaa0a0aaaaa0a0aaa000a0aaa000a0a0aaa0a0a0aaa0a0a0a0a0aaa0aaa0a0a0a0a0a0a0a0a0a0a0a0a0a000a000a0a0a000a0a0a000a0a00000a0a00000a00aaaa0a00aaaa
  | 2 => 0xaa0a0000aa0a0000aa00aaaaaa00aaaaaa00aa00aa00aa00aa000000aa000000a0aaa0a0a0aaa0a0a0aa00aaa0aa00aaa0a0aaaaa0a0aaaaa0a0aaaaa000aa00a0a0a0a0a0a0a0a0a0a0a0a0a000a000a0a0a000a0a0a000a0a00000a0a00000a0a00000a0000000a000aaaaa000aaaaa000a0a0a000a0a0a000a000a000a000
  | 3 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaa0a0a0aaaaa0a0aa00a000aaaa0a0aaaaa0a0aaaaa0a00aaaa0a00aaaa00a0aaaa00a0aaaa0000aaaa0000aaaa0000aa000000aaa0aaa0aaa0aaa0aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aaa00000aaa00000aa0aaaaaaa0aaaaaaa0aaa0aaa0aaa0aaa0aaa00aa0aaa00aa0a0a0aaa0a0a0a
  | 4 => 0xaaaaaaaaaaaa0000aaaaaaaaaa0a0000aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa000a000aaaaaaaa0a0a0000aaaaaaaa0a000a00aaaaaaaa00000000aaaaaa00aaaaaa00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xef5dd05117f9d2c9de1dcf1fee9317e5ed55905117f9d289de1c4d1b2e921724ca5950511731d0c9ca198e14ea1306c50a185011050150498a118a14ea0106c5fde78bdbdfffaf98fd5e757b2ffe5b22c841005117318088c81804102a1202000800001105010008881000102a000200e75dd04012f8d2c1560dcf0fc49315e5271cd00000c852411605cb0fc48115e5f7efcbcadafeafd0754ff76fc5ff59e3f5e78bcadafeaf90754e756b05fe592210a20b8ac8062d1021423060016c480202aa4aa6000229620163b2a4c169a0cb020840000000004000018204c00100c1
  | 1 => 0x24242000002600a000801000a01800000010050000080800000022000200c841005117318088c81804102a120200f5e78bdadffeaf987d4e756b27fe5b2245008b5a0f902a982d0c5401238a4b2200000010050000080800000022000200baff74a5f06fd567d2f3abfedc75b4ddf7ffdbcadafeffd1774fff6fc5ff5de712ba5b8ac8067d512343ba64c16d4cc7e75dd04012f8d2c1560dcf0fc49315e5271cd00000c852411605cb0fc48115e5271cd00000c852411605cb0fc48115e52514900000c852011604490b04801524021850000000504102018a04c00104c5021850000000504102018a04c00104c5f5e78bcadafeaf90754e756b05fe5922
  | 2 => 0x21874242000506702a18a84d001a4ddf5e7afeefafeafb675ee75eb15fef93a10a22faee8062d3621e230e0116ce81a000024242000002600a000801000a018dafb7fffff37fdffebfbbef4fb7feedfef5df47537f9d2efdebdcf9ffe93b7fdfde7afffffffafbefdfe75fb3ffefb3afde7afffffffafbefdfe75fb3ffefb3ad8e32fffff37adbee9fa34f03b7eea1ad8e32fffff37adbee9fa34f03b7eea1a18a22fbfed072d3ea9f230f03b6cea1a080024352501002e88b000903a00a218080024352501002e88b000903a00a218f5e7afeefafeafb675ee75eb15fef93ad0e32feefa36adb661ea34e0117ee81a10a22faee8062d3621e230e0116ce81a
  | 3 => 0xdafb7fffff37fdffebfbbef4fb7feedfd8f33fffff37fdbfebfa3cf03b7eee1ed8f33fffff37fdbfebfa3cf03b7eee1e2f1cf43525c9526f9eb5cb9ffe81b7fd0a1874352501506f8ab18a94fa01a6ddca5974753731d0efcab98e94fa13a6dd0a1874352501506f8ab18a94fa01a6dd081034352501502f8ab008903a00a61cd8e32fffff37adbee9fa34f03b7eea1a18a22fbfed072d3ea9f230f03b6cea1ad8e32fffff37adbee9fa34f03b7eea1a080024352501002e88b000903a00a218f7ffffeefafefff777efffefd5fffdff37beffaee8ce7f7737e7fbefd5edfdff12ba7faee8067d7723e3bae4d16decdf271cf42420c8526716a5cb8fd481b5fd
  | 4 => 0xff5df57dfffdd6fffebdcfdffe97fffdff5df57dfffdd6fffebdcfdffe97fffdfdf7bfffffffffbffffe7dfb3ffeff3efd55b57dfffdd6bffebc4ddb3e96ff3cfdf7bfffffffffbffffe7dfb3ffeff3eff5df559fffdd6ddfe9dcf5ffe975ff5fd55b559fffdd69dfe9c4d5b3e965f34fd55b559fffdd69dfe9c4d5b3e965f341aba7fbfed077d7fabf3baf4fb6deedf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1ea4690ca047351b45acaa0b514471441c8460000001241b00a02a0350002044a14016f35fb8cae092534104aebb84a100400000001000000010010420000420a14006714d38caa082534104aa3a84a1a14004100110c8a082504104aa0084a1a3201fefffee9be0d74f80088fffd180a10006614d288aa0824300008a3a8080a1000400010088a0824000008a008080004012f35eb842401013410424bb042100401092129040401010410424810421a3201fffffeedbe0d74fc0088fffd18102201beffeee1340550f800805ff510000000000000000000000000000000000e5083ff7dfeaeae7be43e020cffba0cba10016f35fa8cae0924340008ebb8081
  | 1 => 0x401b800000000004280014f000000a1adfffe91ca0577dbfedbcfffff3447f7ffd5fc6714d38eabeaad35df5ea3a8ebbdf7fdbfffefe7bfefd9fddfde7ff5f3bdd7fc1120e366afebd9a5dfde38a4f3bdd5fc010001068bea8905df5e2000e3b22803eedf1c995014265a2021c75b0c41ee47bfffeff775b55bfeb0f75ff75651ee4691ca057751b45bceb0f714475651ee47bfffeff775b55bfeb0f75ff7565bfe47ffffffffffbd7ffeb0ffffff5e51ee4799eb2d7755b55bceb0f75c575651ee4690ca057351b45bcab0f714475641ee4691ca057751b45bceb0f714475651cc460100011641b00b06b07700024651ea47beffeef375b55afaa0b55ff7144
  | 2 => 0x5cdfe0100011641f28b07ff770002e7f5ebffbeffeef375f7dafbefb55ff7b5e5ebfe90ca047351f6dacbefb51447b5e5c9fe0000001241f28a03ef350002a5ee15b86714d38caa4aa5355f4aa3a8ebbe15b96f35fb8cae4ba5355f4aebb8ebbe33b9fefffee9be4ff4f94f88fffdb9a423b890ca04611046d0c94f801445b1ae11b86614d288aa4aa4314f08a3a8a9a401b800000000004280014f000000a1ae11b8400010088a4aa4014f08a008a9ae11b8400010088a4aa4014f08a008a9a401b800000000004280014f000000a1a423b9beffeee13447d0f94f805ff5b1a401b82614c280204280314f0003a0a1a401b800000000004280014f000000a1a
  | 3 => 0xfddfe6714d39eebfaaf37ff7fa3aaefffddfe6614d39aebfaaf33ff7fa3aaefe5cdfe0000011241f28b03ff770002e7efffffd9eb3d7fdfffffcffffffc5ffffffffed1ca157fdbfeffcfffffb44fffffddfe6714d39eebfaaf37ff7fa3aaefffddfe4100111ecbfaaf07ff7fa00aeff5cdfe0000011241f28b03ff770002e7effbfef6ded6fbfbfefefbefbdb7efbdeffbfed0ca147bdbfefecbefbdb44fbdefd9fe6614d29aebfaae33ef3da3aaadefd9fe4000101acbfaae03ef3da00aade5efffbfffeff775f7dbfffff75ff7f7f5efff99eb2d7755f7dbcffff75c57f7f5effe91ca057751f6dbcffff71447f7f5efff99eb2d7755f7dbcffff75c57f7f
  | 4 => 0xffffe4182115fdbfebfc7ffffa04ffff5effe0182015751f69bc7fff70047f7f5effe90ca057351f6dbcbfff71447f7e5effe0082015351f69bc3fff70047f7e5affc0082015151c69bc1fff30045f3e1ef7e0182015751b41bc7fdf70047f751ef7e90ca057351b45bcbfdf71447f741af7c0082015151841bc1fdf30045f34ffffed1ca157fdbfeffcfffffb44ffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2880800000144000000008202000000410000000010808000000840000000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x5081000000284040000014200000000910100000048800000002041400000102080000008101000000308480000018420000000c20e0000006106000000308280000018408000000c2020000006100
  | 2 => 0x240830000012041400000902040000048101000000708480000038420000001c20a000000e1020000006084800000304200000018204000000a10900000050840000002841c000001420c000000a105
  | 3 => 0x46883000002344080000118210000008c102000002688400000134408000009a202000004d1000000026084000001304080000092210000004910500000248810000012440400000922000000048108
  | 4 => 0xc0290080006008804000300440000014042010000426900000021248040001092400000084820100004049008000202480000010104020000805201000040210080000244408000011a210000008d107
  | 5 => 0x120410080008010804000311a410000188c2080000c2690400006134800000309841000018492080000c24900800061248000003090410000180c2080000c061010000602480400030124000001808201
  | 6 => 0x18031048000a234820000509a410000284c20800014249040000a1208040005018410000280c20200014041008000a018820000500c404000280620100014029008000a01080400050044020002802200
  | 7 => 0x202690080010124804000800c402000388c2080001c261040000e1248200007090410000380c2080001c061010000e028820000701440400038062080001c031010000c1248200006090410000300a209
  | 8 => 0x2c4890100016234808000b118404000584d2020002c2610100016124808000b090404000540e202000242690080012134800000909841000048492080002404100800120148040008890402000440a201
  | 9 => 0x9a261040004d1248040026892400001340c2080009a061010004d028804002681240200134092000009a041008004d018804002680a402001340220100098241040004912082000248104020012009201
  | 10 => 0x1182690400055244808002a918404001540e202000aa0510100054234808002a01c404001500a202000a2461040005103882000288144020014408201000a2011008005023482000280144100014002201
  | 11 => 0x1220510100091018820004880c4040024402201001202690080090018820004800c40a0024006201001200310000090014804004800440200240022000011a261040008d1308080046818410002340c202
  | 12 => 0x1a202100000d0124820006801441000340062080012a2610100095048808004a81c40400254062020012826901000940188080048918404002444c208001222410100091038820004881c404002440c202
  | 13 => 0xa8242498085049134c04282480c602004548c2020022a2410100114028808006a9224040035449202001aa24101000d5018808006a092404003500a202001a803101000d1120804006880c4100034404201
  | 14 => 0x4a0a20118096416234c08b06a92260458234913022c11a071811608d028c08a8468146101a2340c3020d09a061810640e244c08320701460419038063020b0a0469840584d028c042c268046021604049301
  | 15 => 0x6a92001180b5490008c01aa28014610d5140023016a89005180b5448008c05aa02014602d5010023016a122031843500a030c21a803018610990480e3024c8240618126412018c092a280046029504006301
  | 16 => 0x8c014071814600a030c0a300500c605140284d3088a00c4698445002124c062801092600d9250063026c9220618136454028c09b224818604d8254063026c0aa051813600a030c09b003018604d524006308
  | 17 => 0x56006234c0a326a00c6051925006302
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 73 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 73 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 73 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 73 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 73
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
  | 4 => 13
  | 5 => 271
  | 6 => 1136
  | 7 => 435
  | 8 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe991c1e7e9907f51d7d5f9fad700a6c19ce47b71907360668c55e6f27e3bb9206889404c4491c54e42c464762ca7daa4078e0089
  | 5, 0 => 0x3fe932843f735df33e4a59163decee543d1f7f0d3a5e552c396dd3b939612b6537756a57376389a935b8bea1332e5ecb3239d2a130b56c852ecb83dc2eae33c02e6f2d842d8f75ab2c9d34412c7938572bc929ac26634ffe26565c8b26348b1f258fc022251914182349fdeb22076e472200154621aa4204214583d720e6670720d74cf01ee75fb91ebd20441e989c331b9929811ae8f51b1acc9fab1902ed3318853065151343d611dfbf7b0ff2fbf10f876c340f8557800f600e430ba603d10b47241a0a9d176c08b62ae7089d779a0846b69907214548070cf17206dfae3305b7abfc04677ad80463e4f70439f8e1030d9af70113d44b00b1779c007c0d30
  | 5, 1 => 0x81c005b78190c3d58137eacf7e35509f7db371047d6f0c9a7ce57a977c810d85794c8ea77851ed5075d0049c7501aae67355009071f6667a714441ad6f4777d56eee867c6e8a33f66d3e8e4a6cac81ba6bdce0ab6b008fbf6a3d334c690d860d681b7880681a30146605fc2b6605147f65728bf365380a2d615b69576035f8065d2438d55c875ec45abf727c596fa401593a865d57ecb9e057509db4561f590855cf46a0550bea2d53fb6fa8539366cb52a69ef552621017520cf72c4f91f3204efe82e84e1613774dc122494b49516b4b3ca9174a8b08c749786ce548b2505d474e67a345c322b6445722a4444c76fe42802db4425ba9a340b79dbd3fefa729
  | 5, 2 => 0xc3295a0cc2dc6eb7c081bdeebf707da7bd3b63b5bc4a86cdbc39b0deba8aaf73ba2cff80ba2443f9b940ccdeb8935681b71b59afb59165dcb4ef9c41b45abd2db3b79582b2b9eb9bb27c4ea5b03f7003afdf6b88af216c29ae22f036ace4c12eab5074cfaa2fc3c3a9a4063da944fcdea85181cea7383c8ba494e4e0a3ce54f8a33feb5da3165d88a1c58a42a0cf93699efb68629eece91e98c4b856986d0a389701c7bb96af40d1964ce422963431cb9429272d9300733292f50a03914ac7d291019bba8f9fee1b8ee0e4c18baa17518b69458c8acce04689ca1f4389c821ef86dd289886b8797285b1e6ff856eca6a8504525183d8c2a9836780ad83448c54
  | 5, 3 => 0xf53173c0f51c0f6af4e93be0f42d9d15f3ee3f8ef2d1973ef26dc5bbf20ab7e8f063ba27ee995afdee5a6b1ced246878ecf3cb73ecec0ceeec916ec4ebf5574feb30ee8ceaaeffaeea5b9b53e92ed351e81f48bbe7f5977fe6f0a672e6e5a0ffe6daf46be535597de3294917e31ca0c3e2b680cae0851595e0349816dce9d429dcb8ffc0dc457e9ddc3d04bedade671fdaa15b1ed9e7e384d97ba63fd869a91ed82aa2e2d7d54e77d74aeb09d683bf58d666f049d5849f0ad4bbd0ced4a1c6c6d403755cd27ec38ecefc97ebce174813cc148f3ecbf1a281ca4aa41aca02eef3c714357ec6ebf23ec6d96af8c63affddc5eac726c5646a43c452a215c3d4377b
  | 5, 4 => 0xff52053dff33976efe64688efdbac7a9fdb6e506fd0aa64afceb73e3fc0d9b5bfada3d00faba7206f87ede3ef864d436f85f38f4f7fd6850f6137fa7
  | 6, 0 => 0xf688fed0f3f3c940f1bb9d50f0494400efebb3a0ef2e6de0edfecbf0eb86d060e41b17c0e284a970e05dd8d0dfe91730df01b700d8733040d61b13f0d277ac70ce1d0970ccf17e90c8ace6c0c6d2f870bdaf0570bbfc8c80a92ed000a70fa190a161d4409b71e490975fd41094244c408ae22f708ada843089d13230846b69908138e4f0807641d07d354db07b9186307a936b407a062520749be0206e5d17106dfae3306a76413064b24b30639efe0056868f60565ac7a05062d5504d90ab804c037e804236c3a03e9ecd803c2cfe803ba4b5b036be9ea02733cf1021b29bf01f44f8f01c8dd2301711665010c517500f7fd1c005b6859004ec00500432e7c
  | 6, 1 => 0x1dc4565a1d624d9c1c79affe1bea53b31bd9213b1bc112641ba1ab2b1b9929811b61fb3d1ac37d031abda3101a9e7c0a1a80fb6b1a7c39da1a45c7ae19d482cc19bafd7c199670ac185dfe03182d1c8518178ff517b844a717a7f847178de0e5176a7aa91758d87516c4dc34168c84ca1684cadb167f87c0161229d315e8e5fb15d9d3be158d626815192369147b7131146ec8dd145b4c66143ad82f140f26e8140c6c2e13cd0d05139e408013984b871380c8311378f0b913154d1f12d761c512bc9caf12acf9cf128e8c00124455d112063fba11ceb7d5116a2eab11161ea91111d99810641beb1031d7fc1004de620ffaa9b80fbf0f300fb7f4fb0f7cbe28
  | 6, 2 => 0x2d461e542d0e29a82ca840422c3f63082c3ca84e2c12e6b52c01bb802bf6dffa2b8a83812b0afca32aecd8cf2ad897b22a5bcba12985b7f6297d16f429749fa728b8cbbc289678c22860488d28023cf427ef4b5027deba35272ef75a26cffdef26348b1f25eec0ad25de372f254f1d6f2536278124c965df24adaa19249b14ef244a97fd2427c46623b52208238e45c923894756236059f8234df08322dcd4f6226071e82225e6652210244821a4fb23217d5e4621245a66208d385f2073f36d202bbf962000a4fc1fcc15ff1f462e611f3e60751f3d2ef11f0bc2091f00f8631efcb90f1ea81e6f1e8e571e1e89fc6c1e3e35081e29b00c1ddc72aa1dcb5d01
  | 6, 3 => 0x3a47d84b39eb364e39ad9a6639abf36b398f7fb139714dde396f264738da28f538a821ee3865a4903830e11c3807b50a37d2345837cf799e37c4566c37a0d3ad376e9c95374056ef373ffe1537149c8d36a4f27d3681f922367faa1f3624c9d736241a6335973e523596610d3568a39e354fd0ce3519265934e1f81534a07869347f4ef83471ed0b342e24c7339eb04033821ca0337a0a2f3349648632ca754b32a161073242544b31ee245f319cb60f314e00d3312ee5923124beaf30b56c8530922559301b5550301646702ff84b292fdaf7d72f74d5452f2f8ae32f2c2cbd2f2117192ebcc0ea2ea8a5cc2e75cfc82e3407892e2ce5f42deedfa82db67984
  | 6, 4 => 0x48e34ad048c7b46a4870b78947beb91847515339469fe2664689535d467704fd466693484600bfac45e6b5a445a0ce0a4544c78745406bb6445722a4445045cf443b5e284431f7a04410611743fb00af43d9eeeb43c3b26c43a8268a4394de1d434c359543016de542f17e1242c7da1c42ae4f6d429df0d84295d8a0428e7c1e420957d44209285241c6a5dd41af7e83418961c94179d7a44170aade416ed0284166272c41255b0c40febb4640ddc13f40c8491a40c683ca406ad0fd3ff828d33f95b3f43f951b033f01589c3ebea9bf3e9743ab3e16dce53d6663a13cdde6393c34ff803c0023cb3b4c26a93b0d11163b078b1a3ac96fa93ac61e913a80e158
  | 6, 5 => 0x5897d1c4585fb461582a8fdd577d4ff4573dbf775738ffb756f7deaf569382f45687b91e565f5b15564bcea6553f172d553dd47d54fdca1754f8513454ba9ccd546e37f554650c5054618fa153fb6fa853eff2de51a54da851832a75517986f4515224fb50de4d0d502ecb274fd5f4254fc4c8f04f9b5aef4f786e324f4a984a4f4178f34f2f155a4f2793f24f2236cc4ee627694ea0ea304e67e1234e5f417e4e1bc5f24dfdee9e4dc69d2d4d961e374d7730024d37ad174d0b26684cde9b474c7150d74be649fc4b952c464b8a7fc94b605fc74b27ec534b24c3424ad05ee94a8aaa964a634ca54a55154d4a44d2af494b57cb4913b33348f934f148f47605
  | 6, 6 => 0x65da7dbe65d0554c657735c665604477655e09e06512c9c864ffedf5649df7c6648b568a6489913a646cd539644606ed640e66386401bb966358287362750ecf61de9ff6617108096170cff160efc9dc60dc8fff60b51510609159af6069ad5a5ff0e49f5fba87e35f4cd10f5f1c9c395f0f34195e8c7d195e742b555e09f8795def5c5b5de5fd595d46009b5d3a462d5d3233b75d2438d55d0353a85ce7bd425c8853f55c875ec45c74c84c5bc51a3d5bacf3985b96d4975b8f97725b7c71b55ad9aca65ac614c05abd49595aa95c355a7a980b5a28efb35a21cfe75a0cafda59ce393159a64e7659596e7d5944d2ee593bb88c5901b2ef58cce5ed5897dd07
  | 6, 7 => 0x73d29ce373a87f9172e450a272da9ddb72a934d97263f7a07258c32971f6667a71df596771ded36271bf383671bb859a714441ad70cbef94706d8b336fe99fc16fccfc706f0079476eb758386ea288a56e1a670e6e07e01f6de1380c6d8572696d105a776cca98936cb2ff436c56b4756c2d709d6c29ffdd6bf090af6b8279806b7d52b36b5d20776b59088f6aba10f96ab8b7696ab1b7416aa7c1f66a85a8846a3b32136a06050869eb410469d5701b69cd657569b36695689c7c14685f07476853ef52681a301467e8f7dd67be0e1f679482c36757eb8d6756643a67166389670f430566ec56486676629e6658e610663f8d7b663f345a6601938765dfdf71
  | 6, 8 => 0x865e1247865ad1128637162f858e7cd3855415c685515b0c85355de5850b92b88484428d8454671f83a82904838727a28360dbf082caa8fd82c2917d828a2dd38259e7d2825771578245da0381414d8b80f6c97b80d71a5080cb45f480c6611880a958f28076bd4d8064a7b37fe431377fca42987f5a61067f1e977d7e9f6ba97e6c69a57e2344d77e08ee4f7debfd237d9773ff7d7d85307d7a2c977c539c477c22c1d17b766d127a966b767a5f3d3279fb19c579b6bf7b79abb3f179804d4f79221d18791843b978c0d78777e985c57739cdf07737baa076e5578476c716827646d75c763aad2a7598d6587592aa71753684e47445ac3373f1d89773da90bb
  | 6, 9 => 0x9603ac68958f86db94ea4f369492df619432ef09942ba2049421c3d493a30a149385230d936ad5439369708e9345042492ccf32192c9025992a05fa1928b1ee09283d90591e391a591525938910e659690ca012c90807d859053d0629045e7419042caa9903aa6cb90020f228ff07e0d8fdd8b118faf86378f90d5d68f0945388ddf11838da8b3c28cf2f9bc8cdb677c8c9d96418c9602268c69fd338c54e9408c4843388c4646568c15b5bf8c0accdb8c098e9d8bace1e28b63b1548ac960878ab168cd89f5e9c989d4f43889cc728e88f2ea9888610536885d89e788443da18809cb1287928b758767b7148734bc77870d8e5186ba7175868c7dbe8661e95a
  | 6, 10 => 0xa61a7ec7a619b332a5ac714ba5860395a4e574d2a4e50a98a4a5bc64a49a27c0a4122de0a41086e5a3b0deaea39becaba39a275ba38319dba372152ea322cd0fa31d6e76a2721c6da26a846fa268be94a2627919a23bd953a2056727a1f75834a0f9762fa0e68c9ca00c669fa003a4489f13221e9f050be39efdf8629efb68629ec43a1e9e498f7d9ddf28929d4331619d1d3c5d9ce52a889ce35bb99cc0eeaf9cbb8f9f9c8064569c4feb819c42c9d89bbad0fe9bb2944d9b89d20c9b3bd52c9af2cd9d9aea4f289a9601799a7ad9ea9a3f8b519a0b968c9907567098a6a4b09846969a978a9d269758244596cfa7c996ce9f7196c2753f967b165f963cb375
  | 6, 11 => 0xb3dac77eb37293a7b37047c9b2fdba22b2f46d61b2d54b03b2ccde97b2ab160ab296e6f2b243aa24b21b6b1ab20664bdb1ff316ab193010cb1904558b1839d04b17f7ea2b1748dc1b16bc132b12e2162b11d1017b0d76db7b0c921adb06c3367b00562a1afead918afb7c806afa4ff30af04e67eaefedb91aef2b15fae968b1aae8c6df7ae872721ae2b71e0adc21466ad824a19ad3c6951ad187640acda5ffaacb5f808ac911587ac27f150ac203761ac1b0903abc4b80bab4254b9aab2c297aaa61a43aa7389cfaa6aac6aaa16ddb7aa0a3563a9c82127a9aa936ea9a7d8b4a8fbd725a7f19149a7dfc257a7c7491da7a3b155a74279b3a67355c9a66881ae
  | 6, 12 => 0xc06c82d0c04a8faac0404039bff7853dbf65795fbf100c2dbed2cb6fbec6231bbea391e9be8dd8fbbe3de75abe0298c1bdf3a684bde73ddfbdcea3fcbdc03dd5bd63b6eebd30e0eabd1dd26bbd004b69bca54ea5bc35158ebc246a13bc1f0860bc119a21bbe11acebb9ff42ebb63197abad19407ba93311dba91ace1ba8582afba3a879fba3368b0ba2a4a99ba295c6ab9a60c6db929b24fb8935681b878417cb85c283db84ed37bb83398afb7dbc37cb7ab90ceb7844be7b748307db734547eb71d269db6c0f284b6b47ef7b6b3b0dfb6868fc8b646e675b628a4e5b59c1182b564e33eb5207ed4b4b73ff4b4b3874bb4912473b44fcd09b42a87fbb4132b76
  | 6, 13 => 0xcd8b2e97cd7f388bcd79bae1cc2174c3cc1dc6c5cbf72f06cbee4b13cbdd60facbc9fcddcba75c14cb8a568dcb545d56cb058723caff669ecae5046aca366339c9812fb3c968d9b2c95caf80c919332bc8b38456c8a88242c88941c6c84b55cdc84a90d3c83ff8e7c7d53b50c7c1dbf1c773ec1ec76e2008c76cae4ec7633310c6ece76fc6b76341c688c88dc684f589c653bcf3c5c87497c5558057c4d855a9c4bc839fc4bb3717c4a99a0cc40ae1f0c3699fc6c364fd40c3582402c351e60ac33a601ac2f789e5c2cb8ef0c28cf86dc28476c3c2351b51c2233bebc1a252f1c183b593c15c7229c1368b98c125f007c0d6e1fec0a93581c07b01cec077b00a
  | 6, 14 => 0xdaacf813da77008cda55c48fd9d6caaed98c519cd9795a71d960675ed945bbb8d8e7a21bd8d971a1d8334a3bd8314526d7b44613d799a7e0d783f569d777cb37d754b725d74a035dd72f2c0dd71792bdd70c1764d70193b2d687385fd683bf58d663b5a0d661f050d63c70c5d6376349d61779ffd605df3bd5c23edad5428c12d5308789d4f28bd9d4d72befd4b6cc57d46a9882d3feb5edd3b6ff0cd345f7c5d2f8a3a7d2ea9447d2cb7239d259988ad24a3491d222a199d20981a6d1b87497d102cd6fd04472ebd03f1138d029e14ad01b35b3d00bff9ccfc2bb91cf898c7fcf0a92cdcf056229cec44dcbce78aae9ce1fc9bdce174813cdc7a430cda32190
  | 6, 15 => 0xe8c7c0fce850909de80c0560e7f55e8de7724c59e75e69eee71e96fbe6fd6d8ae6e37615e6cfdf90e6c50827e64699c4e5f410d9e58630d3e5656061e4ed6e6fe4c30078e48193efe44e02e5e4293f80e4034da9e375adefe3256b01e306a682e2e456a3e2da8cc8e2ab0400e29973e2e28ad0f8e289308be285b439e250e66be1b16bd3e1aa4b4fe1671aeee0fbcc4de0c358d9e0ab0486e03c1e6ddffd69d2dff73debdfe03f35df936f30df751850df1d238fdec5e14fde837d28de80c841dd8c8018dd6919dddd5a259edd357f8ddd21cf89dd1a52a0dcc88b1adc9df76ddc4366dcdc3b1e10dbb2e6e2dba18514db9ed0ecdb6a9c3adafe73abdae0340d
  | 6, 16 => 0xf678420af65c99c9f650f141f63cdcbcf62cc635f611755cf59f190af58dedd5f516f140f4fe1e70f4ac6f8bf4a68e9bf48e1a1ff43246e8f42da59bf407805bf3e00a27f39ed6b0f36ef185f327e65bf2e24530f29fa8d2f286b1cff267a885f2290a18f213a56ff190ee6ff0c8ba0ef094fb77f0671187f04f1bb0f044c8bbf036a50df023839cefe0d435ef3b8212ef176ac6eedf9194eed8d97fee9d1f75ee39dc6eee31fd55ee188589edfb20e7edddc8c0ed443d23ed241c85ec0d9e43ebe73b2cebc49db0ebbf15f6ebb9b0b8eb66f7deeb30ee8ceb2fd96eeb264080eb121245eb09909beafbae59eaf0a2cfea92f4f8e9fd2e4fe9c1e4dbe9a813cb
  | 6, 17 => 0xffec6356ff86ad8aff1d748cff0853f3ff001bb0fecd7e34feb3c692fe244cf9fe09f440fde40400fd4f5f0cfd4651c8fd39a974fd1c88bbfd0147c2fcefb25afcef062ffce6168ffcc6f019fc86c7ecfc40838bfbb6ecb2fbb0318dfb9f0658fb91d1c5fb48b499fb1274fefae510fffadaa02dfa66a29cfa5c5ce3fa4a35a5fa183199f9cd1d60f9a9d2bef8e4b1daf81eec9cf7cf8e8bf78fc7e0f78e0290f77a0c7cf771eda8f6fa95a0f6dfcc30f6b97cbaf6aad9d0f6a408fff68e7fa9
  | 7, 0 => 0x1fcc15ff1fa483071f8478b01ec7443d1e95c7681ddfde741dceb33f1d7111d61d07e6711c8743971c82c2331c3832701b0d10051a40c60319a153e4190c37fb1887689117b844a7170811e6167aa1d8162a63b015571cbe155575c314f5cd8c14835eb113dbc14f134a56051261fcf0123e650d122b7b7a113ef892110886661049fac10eb09bb30eac4db80e4f4f990cf7832b0bead1910bbfc8c80b889a840b847a2f0b681a910b50856a09b78e5b0853bbcc0810909a07ce978e07bc690d07b5ddba07ab3dd806c9e61706350bf505e1a661052f3a4e04ca11eb03d4698f03c8c7e303b31d59037da37602ebe5e6022d6bce0187b98700f4751500572c71
  | 7, 1 => 0x41fbc2e641ae26de41a3a152418961c941840016416b56ee414cd1d24120b81e406de1ef3fe8bdb13f2a09ad3ecab2ca3d62b5a33cbe686c3c994c343b9a66f73ac61e913a89ebec39b0de70398f7fb138a821ee3831d64d363b2c533609af7e35d2720b35c7f86e347f4ef832e741cf32d4eeb432a1610732a122f33195569631852f173137673c3126519330a74c6f3017ba4d300b11f93005eeac2fd2c7d92f2c2cbd2ea1f40c2e453a472b8a76702b7f767d2b6e4b482aeafb4b2a4a6c8829c5484a2920b25a288febf42862157b24d64e7224c5233d241a39e12364c6582344204822c46d802244ad6c211e8a5920e9ee0e206e41fe203cc5291fdb79f8
  | 7, 2 => 0x6a4bd3d868bdf2e1683f847e6838cea367fe6b9867efc8ae67b89a6a6756643a649f570663a9adda62a028ed60f92b2c6068481660661afa5e47ff4d5e1809605e1682785cfe9f965c809ca85c74c84c5aac47cb59957f7b58af9f105814ce6e5738ffb75636a2695555364955219a6f54cb9f70546a59df5429458152ec5770514258b0513c2cc94f3e16914ed26cb14e3dddff4e0d79f84dc131d44d8855ba4d2b6ef04bf5e7724ad1407a4a9930a5496257d348f232e448741aeb485c819b483ceca7479a130747914baa47891959476451ed46df2daf46cac1d6462fef66461ec43145af8760456883ea44fbedea44f7aaa143a2c0a7436790774217b57c
  | 7, 3 => 0x90b243a190834f538f0b45e08ea73c7a8e9713fc8e85e8c78d69d0a88d1e10198cac2a008b6747aa8872edf487d173a887c9b9b98731d760872dd4d9860d996085c0600f85b3b7bb858422de855415c685515b0c851a2cc884018b8d838944af8375e9c1817c7df681095ef98103fe0e8043aa187f25d2097ea6a01d7e1406c77d0e5b277ca2f8877bb5e8f779f311d5799a820d78ca29a778b8fe72788eace0788cde11786d134277232be6771200b176b31d0574cbc48374b0d8c87445f8647360189d72f25fd972a4120f71e584d57164ed0b70cff8396fbdef4a6f6072706f1ad2c86e34a1386cfbdb906c8da3776c29ffdd6bf2d1996bab917a6aef14d7
  | 7, 4 => 0xb4912473b45fccdab3dac77eb2b599bcb2b2f86eb2ab160ab20d37f8b20b72a8b1251777b0da09e1b09ff339b09e4f51afe08e5aaf608164af3eaa5aaecd4328ae4dc22facf214d8ac911587ac0e5e87aab41525aa993d65a94ca3e8a8ea1e5ca6e032a5a6db4feba67f2df6a6190b64a53934e4a21dfb4da1b50d09a079e63ca06605f7a00e0f489f65c16d9f165fff9efb68629d57d5939d46aa5e9ccf725f9be9c2919b582d229af423019ad308e49ab98e859a17575799bcddec99b12f61992c0b2398a9cdc1989052779733af8b967b165f95f298f794d334a79421c3d493c8bca293551326933f25c992c6a8f592c66dee92c24d2491d2273d914593da
  | 7, 5 => 0xdb302fe2dabfcb68da5d48ead931ea71d8acc633d71d541ad5e2e6a4d5535516d404ba9fd3238ed4d23b0ab6d1d6488dd13a2f4ed0822600cfdbc940cfc981d4cf9bb797ce8c00f0ce484286ce2cac20cd8e5d42cc7a66c9cbee4b13cbe75f81cbb71ccfcb6dde91ca46a1cdca0f7389c9a4a33fc790bd84c76e2008c69a2527c642b8f5c5d9600ac583f6cbc4326249c2c81953c173ba05c06c82d0c035548cc02b1647bfe5d90ebfacd001bf60b4d0bcad1cfabc6cdb31bbcdfb5bbb89c18dbb167ee0b9ab9588b903a7f6b8df01e5b794bf4fb781f75eb70a0203b700646ab6a3e6f6b692bbc1b689b665b5c3b326b59c1182b5804d06b53fef8db4d9ccfb
  | 7, 6 => 0xfeeda2a0fdadd24bfd4e7d7bfd2e7402fd26e09efc0e4f65fade917cfa79e2f6fa68b7c1fa37d976f92c5098f407805bf3e8217ef39c6035f314a65af2781821f233b37ef21c092ef1bbac2bf1926853f09f4fe4efe45a87efaee572edd407bdedb0b921eda28ae8ecbb5bf0ec09bb60ebdb5a54eba42c10eac53c2dea670bf6e9d1ccefe5c5b851e5b48d1ce5647638e51f7f99e4b9eff4e44fe23ce35b4797e289308be177d2bde111eb4ee022410fdf8eca58de607bb5ddc4ac17dd725f7bdc66c929dbecb0d4dba64a5f
  | 8, 0 => 0xede7e765cdc58b86c6108e4ea71760e9a1ec3b4d9efb68629b8f5b669b0a372890e971e5790157eb78f02cb6719c1b4f6e6bcf7c62d757314f099af520a570420d2eb16f09eebc9f040b97d3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb90cbfcde1937bf833096fc282827
  | 5, 0 => 0x230fc32bf200549694583b44e4074c042a40098e2042a4c05d76e885c2080f109b6ce0260a3d89af85502410218202416191212dd219089682c15810650ce5033780c000882c2af4
  | 5, 1 => 0xd15832694e01d6e76099c0ea4b32415c83f6e33ccc227d028d0f00ac3c9a660ebe606b9734382a227bbb9c7120a0860e1413adcca4e0f0680c864388972400a8821a15323e408ea
  | 5, 2 => 0x7e08980140a92dfe2e478689ae77081c2a2f09b41f6040a805ba611f8542e005e86828170285c444001135350a0a04444ec0004014403b3edea6f4d96a0876433be0669000143300
  | 5, 3 => 0x25985e6608609c4415178559efd1c8688049889e02e217fbdc0274112d09a4e37bd8e622790002ae20b889722209a7421060d1442653139d12ceb6084dfa230315057107a8061415
  | 5, 4 => 0x644e2b710882a047b41968203bbc1dee0
  | 6, 0 => 0x6681842303a0812aa62013812051c9f928150ca500e38040a05444588804495308d1460645ab0e89e04000e8b13219006062905410b35381834824d150124e0aa58203403a787222
  | 6, 1 => 0xa911220525295a8aa038143c04528105c4017108407e01b0cfc014d06c2a744a044444e030156a4a05824d6130a81826d0661c4a6a63301012145d0156240370882003111540e20
  | 6, 2 => 0x2029d2e1a03938cc1030984d27d098894454400110e2e388b8f08703854c8386b204ccd00201cfc5400af808173b2f816223301c143335059b61a09a1cf204691ccd87e680783407
  | 6, 3 => 0x4d0c8d26447024140a5584c4c161001d886c0d0140a6b2008cec051b868ccb256a7138766ba94e49e3c8e440d254b356a07290b934064d268ea804b01400bf3a1e00605318341212
  | 6, 4 => 0x1e814ec4a3c0ac8034528144a11309d8cc1d309a5a64e1b0a8121332880060b5102c260102101620a02804a8010a98d6a962295040d4041501803370200e690281c2627029715c96
  | 6, 5 => 0xf25054a008b14448520020a80c099392808081f8222764010e82843a8c26643b0802607281f426d22c138c20a27328d203119e034031c0250007019d14a3e662890013480240ed2
  | 6, 6 => 0x29044463f4e0150843339e128800b18cf0003a1b80e11692e0147f331000a24101f02c9c5c0882a310ea68b813321a51a1a4c81440684e0680a153613984aa18814ec04170593e19
  | 6, 7 => 0x1c02c06a23d1900207691900e5e30b10be072381c80200a8800e54029b420404a0489cd25107826b60a9002aa243888e813061e0101a659d8066405081b2723a84c7020589001205
  | 6, 8 => 0x5ab045c3944b6162b8028747209189982a3d3a2517010611980a7c3f0547054200580e58038b90e646807900054d174141504050cc14331d0c84002b41425441a00449601b384015
  | 6, 9 => 0x1ea281404439f91e0305af978050481c406d24024d23b03995200430814209a6804c46070d9384661180402a645884542070a8900c1664a99707e2c9880eb603a64cebb0d34144b1
  | 6, 10 => 0x4d00410974a0f480762a184cc9158a040c05150112cb13d330b234330589e05171d00a021d1912ca2169d89c171a004c2310311c98a10381c2c734a10cd2a505899467201811ac05
  | 6, 11 => 0x63080024f001d1347703ad57c072701c1c0f2715cc81b039c540a102814c274030180e541504d701b1c9000a073db70ec964384128381c8bc2c570882c0a222e8143466611502605
  | 6, 12 => 0x639009c69029a4140b0d02c0c9a5004cc4bb0184d0e66540b80a99019a40207110140cac30a70fa74229a40e23038a48016088a83c392721d387f039a820da368880c840fae88007
  | 6, 13 => 0xf0140615333391840049f8ec0b3c004fa200b8540e7f09a6846690a9f8f0033b2a80c13308680607019ed4c063b0205404170c4801f0a8e00c0603a51460b490554c6408ad44007
  | 6, 14 => 0x418213864242ed62cc0280192050a8150aa60e08cb60a348894807281a40e220d0d0c864348241c060ab48cca149859a678101840ed03f04c8e0b0809846cd082692cc20301c1023
  | 6, 15 => 0x19844c0e02824ec07108597a3809b403c01029acd20332058c209270e1909a1ca20a81e138800ea83b18938154a014347e0f0b8467d0419cae1169028c23c3081880031501d4864
  | 6, 16 => 0x1fa712a080805cfca2170140cd14d1980620668a83294018100ed1008d15e13150140e220d824ec7d0f288062351004e896040ac1c07348885c1304824262066a880c665e0300a05
  | 6, 17 => 0x201d812821308c9c1a15064d40a05854125b3c01d24d52a151a0301595408030e828683030a0446a5320a4be9c3b34814053082c0606
  | 7, 0 => 0x282c4630028606e41078e41e0b0090422231301408371c8983c23088786e0f1182008031507864160e0f450071c8f41a3b0f0c03c0b0c05808230381c021c160f4460d068780a16
  | 7, 1 => 0x18b06a050e0b038080c0606416118c80216048a87a07028784605058600e011501c0a32088140e0b0000416010288c463d0f0a8300b058201e1119104540f088443c03150ec0826
  | 7, 2 => 0x182c000b0f00438090880c380d018147a0b028142c05150785808028c02c410b0782232038e46a1c02878641e0686058070381476001d82c7a35190c8300b0b01c22230381c3c2a
  | 7, 3 => 0xe0141a0f0888c5432160d40a2a1c88c220b190041e050381c4606028180830150c07239150581e1e20870762a058441a301501c4c0b088146e411d8786035058ec4c30090100037
  | 7, 4 => 0xf83c0a260281c3026088982207190587a370380c0a3d000d410180e08c2205068d4382c150340e3701044461e058702c1c13014820d0685882070388c4c090b0042c0b1b88c0008
  | 7, 5 => 0x15014162c160581a08068a80a000583c2c180f0b07a051d9040e3003844103b1c8980e16088ec6e30150140a071a8443c11088a83c050b0146401038446e0b160f43c41118782205
  | 7, 6 => 0x443c07078581032078d46e050386072350f0144607058206a070b0ec0841180000e061182c3c2a0381c580f11878301c028b0540b1c81c0e23
  | 8, 0 => 0x201008008040401008040208040200201040041001
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_176 roots_176 7 s ws hint
  | 1 => checkCutEntry dom_242 roots_242 8 s ws hint
  | 2 => checkCutEntry dom_243 roots_243 9 s ws hint
  | 3 => checkCutEntry dom_253 roots_253 5 s ws hint
  | 4 => checkCutEntry dom_265 roots_265 5 s ws hint
  | 5 => checkCutEntry dom_299 roots_299 6 s ws hint
  | 6 => checkCutEntry dom_324 roots_324 5 s ws hint
  | 7 => checkCutEntry dom_326 roots_326 6 s ws hint
  | 8 => checkCutEntry dom_334 roots_334 8 s ws hint
  | 9 => checkCutEntry dom_337 roots_337 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 42350 ys) ys = true) : ¬ RunD dom_338 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_176 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_242 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_243 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_253 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_265 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_299 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_324 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_326 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_334 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_337 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_338 goalM u ys) : RunD dom_338 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_338 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 42350 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 75 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 75 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 195 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 195 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 87 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 87 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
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
def RootG (s : Nat) := ((roots_338.map (· &&& dom_338)).sublists.all
  (rootCheck dom_338 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 42350 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_338 roots_338 goal_338 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 42350) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_338

theorem low_338 : Lower dom_338 roots_338 goal_338 10 := S_338.noCircuit

def dom_339 : Nat := 0xffffffffffffffff
def goal_339 : Nat := 0xdf4c5f00dfec5fff
def roots_339 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_339 : Lower dom_339 roots_339 goal_339 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 12, 13)] (by decide +kernel) (by decide +kernel) low_338

def target (x : Fin 6 → Bool) : Bool := (16090340026049388543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_339.testBit r.val = true →
    roots_339.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_339.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_339, Avail mask256 roots_339 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_339 hfan 0 roots_339 roots_339 rfl hsup0
  set out := (execN C.gates roots_339).getD C.output 0
  have hout : out &&& dom_339 = goal_339 &&& dom_339 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_339.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_339 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_339 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_339).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_339)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_339).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_339 &&& mask256 = dom_339 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_339 = goal_339 &&& dom_339 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_339, hd63, hout]
  have hncT : ¬ IsConst dom_339 goal_339 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_339 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_339 roots_339 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_339, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_339 roots_339 0 roots_339 from rfl) hwsD
  have hL := low_339 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127285__k11_aux

theorem PEqualNP.Outside.V_meta_127285__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16090340026049388543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16090340026049388543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127285__k11_aux.upper, PEqualNP.Outside.V_meta_127285__k11_aux.lower⟩
