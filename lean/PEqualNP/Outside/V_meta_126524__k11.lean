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
namespace PEqualNP.Outside.V_meta_126524__k11_aux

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

def dom_35 : Nat := 0x4400000044
def goal_35 : Nat := 0x400000040
def roots_35 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_35
def pairsG : List (Nat × Nat) := [(2, 6), (2, 34), (38, 34), (38, 6)]
def r1sG : List Nat := [0x2, 0x2, 0x26, 0x26]
def r2sG : List Nat := [0x6, 0x22, 0x22, 0x6]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x262626060606, 0x262626222222]
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8538e2a81cc7187f102cb0c7
  | 3, 0 => 0x8538e2a87d307dd61cc7187f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd2e242
  | 3, 0 => 0xd2e4ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880000000100000001002000000020000000044
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 39 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_35 == dom_35) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_35.map (· &&& dom_35)).sublists.all
  (rootCheck dom_35 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_35 roots_35 goal_35 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 4 := S_35.noCircuit

def dom_39 : Nat := 0x44000000440000
def goal_39 : Nat := 0x4000000400000
def roots_39 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_39
def pairsG : List (Nat × Nat) := [(18, 50), (18, 22), (54, 22), (54, 50)]
def r1sG : List Nat := [0x12, 0x12, 0x36, 0x36]
def r2sG : List Nat := [0x32, 0x16, 0x16, 0x32]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x363636161616, 0x363636323232]
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x96ad793086aeb8b024ecf712
  | 3, 0 => 0x86aeb8b03f26c28324ecf712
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
  | 0 => 0x8800000000000100000001000000200000002000000000000440000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_39.map (· &&& dom_39)).sublists.all
  (rootCheck dom_39 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_39 roots_39 goal_39 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 4 := S_39.noCircuit

def dom_41 : Nat := 0x44004400440044
def goal_41 : Nat := 0x4000400400040
def roots_41 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_41
def pairsG : List (Nat × Nat) := [(18, 50), (2, 6), (2, 34), (18, 22), (38, 34), (54, 22), (54, 50), (38, 6), (2, 50), (2, 22), (18, 6), (38, 22), (38, 50), (18, 34), (54, 34), (54, 6)]
def r1sG : List Nat := [0x12, 0x2, 0x2, 0x12, 0x26, 0x36, 0x36, 0x26, 0x2, 0x2, 0x12, 0x26, 0x26, 0x12, 0x36, 0x36]
def r2sG : List Nat := [0x32, 0x6, 0x22, 0x16, 0x22, 0x16, 0x32, 0x6, 0x32, 0x16, 0x6, 0x16, 0x32, 0x22, 0x22, 0x6]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x262626060606, 0x363636060606, 0x363636161616]
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3c9ca26e
  | 3, 0 => 0x8080f09232b05ac2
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
  | 0 => 0x8800880000000100010001000100200020002000200000000440044
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd8f0d8f0270f270f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x71558eaa71558eaa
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
  | 2, 0 => 0xebe5a9a5
  | 3, 0 => 0xebe5a9a53408bea6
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
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_41 == dom_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_41.map (· &&& dom_41)).sublists.all
  (rootCheck dom_41 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_41 roots_41 goal_41 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 4 := S_41.noCircuit

def dom_42 : Nat := 0x4444444444444444
def goal_42 : Nat := 0x404040404400440
def roots_42 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_42 : Lower dom_42 roots_42 goal_42 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 2, 10)] (by decide +kernel) (by decide +kernel) low_41

def dom_55 : Nat := 0x444400004444
def goal_55 : Nat := 0x40400000440
def roots_55 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_55 : Lower dom_55 roots_55 goal_55 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440000004400, 2, 10)] (by decide +kernel) (by decide +kernel) low_35

def dom_58 : Nat := 0x4444
def goal_58 : Nat := 0x440
def roots_58 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_58
def pairsG : List (Nat × Nat) := [(2, 10), (2, 6), (14, 10), (14, 6)]
def r1sG : List Nat := [0x2, 0x2, 0xe, 0xe]
def r2sG : List Nat := [0xa, 0x6, 0xa, 0x6]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xe0e0e060606, 0xe0e0e0a0a0a]
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa8867e719ef505d503cdf09f
  | 3, 0 => 0xb3913c0fa8867e7103cdf09f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd242e2
  | 3, 0 => 0x383348e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880101002020044
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 15 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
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

def dom_63 : Nat := 0x4444000044440000
def goal_63 : Nat := 0x404000004400000
def roots_63 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_63 : Lower dom_63 roots_63 goal_63 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400000044000000, 18, 26)] (by decide +kernel) (by decide +kernel) low_39

def dom_66 : Nat := 0x44440000
def goal_66 : Nat := 0x4400000
def roots_66 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_66
def pairsG : List (Nat × Nat) := [(18, 22), (18, 26), (30, 22), (30, 26)]
def r1sG : List Nat := [0x12, 0x12, 0x1e, 0x1e]
def r2sG : List Nat := [0x16, 0x1a, 0x16, 0x1a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1e1e1e161616, 0x1e1e1e1a1a1a]
def goalM : Nat := goal_66 &&& dom_66
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3fe6685a35036d922c891559
  | 3, 0 => 0x3fe6685a35036d921e1bd7b7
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
  | 0 => 0x8800000101000000202000000440000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_66 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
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
def RootG (s : Nat) := ((roots_66.map (· &&& dom_66)).sublists.all
  (rootCheck dom_66 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_66 roots_66 goal_66 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_66

theorem low_66 : Lower dom_66 roots_66 goal_66 4 := S_66.noCircuit

def dom_70 : Nat := 0x44444444
def goal_70 : Nat := 0x4400440
def roots_70 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_70
def pairsG : List (Nat × Nat) := [(2, 10), (2, 6), (18, 22), (18, 26), (30, 22), (30, 26), (14, 10), (14, 6), (2, 22), (2, 26), (18, 10), (14, 22), (14, 26), (18, 6), (30, 10), (30, 6)]
def r1sG : List Nat := [0x2, 0x2, 0x12, 0x12, 0x1e, 0x1e, 0xe, 0xe, 0x2, 0x2, 0x12, 0xe, 0xe, 0x12, 0x1e, 0x1e]
def r2sG : List Nat := [0xa, 0x6, 0x16, 0x1a, 0x16, 0x1a, 0xa, 0x6, 0x16, 0x1a, 0xa, 0x16, 0x1a, 0x6, 0xa, 0x6]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e060606, 0x1e1e1e060606, 0xe0e0e0a0a0a]
def goalM : Nat := goal_70 &&& dom_70
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe54cab35
  | 3, 0 => 0x14254a8f1102b1fd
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
  | 0 => 0x8800880101010100202020200440044
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd8f0d8f0270f270f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5669a9965669a996
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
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
  | 2, 0 => 0xca3800e0
  | 3, 0 => 0xca3800e038233cb0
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
  | 0 => checkCutEntry dom_58 roots_58 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_70 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_70 == dom_70) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_70 goalM u ys) : RunD dom_70 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_70 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_70.map (· &&& dom_70)).sublists.all
  (rootCheck dom_70 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_70 roots_70 goal_70 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_70

theorem low_70 : Lower dom_70 roots_70 goal_70 4 := S_70.noCircuit

def dom_72 : Nat := 0x5555555555555555
def goal_72 : Nat := 0x1515151515401540
def roots_72 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_72 : Lower dom_72 roots_72 goal_72 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 4, 6)] (by decide +kernel) (by decide +kernel) low_42

def dom_107 : Nat := 0x5050
def goal_107 : Nat := 0x1040
def roots_107 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_107
def pairsG : List (Nat × Nat) := [(4, 6), (4, 12), (14, 12), (14, 6)]
def r1sG : List Nat := [0x4, 0x4, 0xe, 0xe]
def r2sG : List Nat := [0x6, 0xc, 0xc, 0x6]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xe0e0e060606, 0xe0e0e0c0c0c]
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x779cd3113ddf63e9013970da
  | 3, 0 => 0x779cd31111f52e45013970da
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8242e2
  | 3, 0 => 0x82e4ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa00101008080050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 15 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_107.map (· &&& dom_107)).sublists.all
  (rootCheck dom_107 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_107 roots_107 goal_107 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 4 := S_107.noCircuit

def dom_115 : Nat := 0x50500000
def goal_115 : Nat := 0x10400000
def roots_115 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_115
def pairsG : List (Nat × Nat) := [(20, 28), (20, 22), (30, 22), (30, 28)]
def r1sG : List Nat := [0x14, 0x14, 0x1e, 0x1e]
def r2sG : List Nat := [0x1c, 0x16, 0x16, 0x1c]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1e1e1e161616, 0x1e1e1e1c1c1c]
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb7a36d814247aa8922ae9568
  | 3, 0 => 0x4247aa8922ae95680bbf9f2d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0xe220b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000000101000000808000000500000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_115.map (· &&& dom_115)).sublists.all
  (rootCheck dom_115 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_115 roots_115 goal_115 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 4 := S_115.noCircuit

def dom_119 : Nat := 0x50505050
def goal_119 : Nat := 0x10401040
def roots_119 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_119
def pairsG : List (Nat × Nat) := [(4, 6), (20, 28), (20, 22), (4, 12), (14, 12), (30, 22), (30, 28), (14, 6), (4, 28), (4, 22), (20, 6), (14, 22), (14, 28), (20, 12), (30, 12), (30, 6)]
def r1sG : List Nat := [0x4, 0x14, 0x14, 0x4, 0xe, 0x1e, 0x1e, 0xe, 0x4, 0x4, 0x14, 0xe, 0xe, 0x14, 0x1e, 0x1e]
def r2sG : List Nat := [0x6, 0x1c, 0x16, 0xc, 0xc, 0x16, 0x1c, 0x6, 0x1c, 0x16, 0x6, 0x16, 0x1c, 0xc, 0xc, 0x6]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e060606, 0x1e1e1e060606, 0xe0e0e0c0c0c]
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x10a2835b
  | 3, 0 => 0x7ec93f0d419a2be3
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a00101010100808080800500050
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd8f0d8f0270f270f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x715a8ea5715a8ea5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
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
  | 2, 0 => 0x22acbff
  | 3, 0 => 0x70442728022acbff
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
  | 0 => checkCutEntry dom_107 roots_107 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_119.map (· &&& dom_119)).sublists.all
  (rootCheck dom_119 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_119 roots_119 goal_119 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 4 := S_119.noCircuit

def dom_156 : Nat := 0x555500005555
def goal_156 : Nat := 0x151500001540
def roots_156 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_156 : Lower dom_156 roots_156 goal_156 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 4, 6)] (by decide +kernel) (by decide +kernel) low_55

def dom_163 : Nat := 0x5555000055550000
def goal_163 : Nat := 0x1515000015400000
def roots_163 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_163 : Lower dom_163 roots_163 goal_163 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000, 20, 22)] (by decide +kernel) (by decide +kernel) low_63

def dom_206 : Nat := 0x88000000880000
def goal_206 : Nat := 0x8000000800000
def roots_206 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_206
def pairsG : List (Nat × Nat) := [(19, 51), (19, 23), (55, 23), (55, 51)]
def r1sG : List Nat := [0x13, 0x13, 0x37, 0x37]
def r2sG : List Nat := [0x33, 0x17, 0x17, 0x33]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x373737171717, 0x373737333333]
def goalM : Nat := goal_206 &&& dom_206
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb2c04eda7af2d25841a923d9
  | 3, 0 => 0xae95943b7af2d25841a923d9
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0x39338882
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88000000000000800000008000000800000008000000000000880000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_206 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_206 == dom_206) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_206 goalM u ys) : RunD dom_206 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_206 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_206.map (· &&& dom_206)).sublists.all
  (rootCheck dom_206 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_206 roots_206 goal_206 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_206

theorem low_206 : Lower dom_206 roots_206 goal_206 4 := S_206.noCircuit

def dom_207 : Nat := 0x88008800880088
def goal_207 : Nat := 0x8000000800000
def roots_207 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_207 : Lower dom_207 roots_207 goal_207 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88000000880000, 7, 23)] (by decide +kernel) (by decide +kernel) low_206

def dom_211 : Nat := 0x8888888888888888
def goal_211 : Nat := 0x808000000800000
def roots_211 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_211 : Lower dom_211 roots_211 goal_211 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 23, 31)] (by decide +kernel) (by decide +kernel) low_207

def dom_230 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_230 : Nat := 0x2a2a000000800000
def roots_230 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_230 : Lower dom_230 roots_230 goal_230 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 21, 23)] (by decide +kernel) (by decide +kernel) low_211

def dom_339 : Nat := 0x303030303030303
def goal_339 : Nat := 0x303010101000100
def roots_339 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_339
def pairsG : List (Nat × Nat) := [(33, 49), (0, 32), (16, 48), (41, 57), (16, 24), (25, 57), (0, 8), (17, 49), (41, 40), (25, 24), (9, 8), (33, 32), (16, 49), (33, 57), (0, 24), (16, 56), (9, 57), (0, 48), (17, 57), (0, 40), (1, 49), (33, 40), (41, 49), (16, 8), (1, 32), (9, 24), (33, 48), (17, 24), (25, 56), (41, 56), (17, 48), (16, 32), (1, 8), (25, 49), (9, 40), (41, 8), (25, 8), (41, 32), (16, 57), (0, 56), (1, 57), (0, 49), (16, 40), (1, 24), (9, 56), (17, 56), (33, 56), (1, 48), (1, 40), (9, 49), (17, 32), (9, 32), (33, 8), (41, 48), (41, 24), (25, 48), (17, 8), (25, 40), (0, 57), (1, 56), (9, 48), (33, 24), (17, 40), (25, 32)]
def r1sG : List Nat := [0x21, 0x0, 0x10, 0x29, 0x10, 0x19, 0x0, 0x11, 0x29, 0x19, 0x9, 0x21, 0x10, 0x21, 0x0, 0x10, 0x9, 0x0, 0x11, 0x0, 0x1, 0x21, 0x29, 0x10, 0x1, 0x9, 0x21, 0x11, 0x19, 0x29, 0x11, 0x10, 0x1, 0x19, 0x9, 0x29, 0x19, 0x29, 0x10, 0x0, 0x1, 0x0, 0x10, 0x1, 0x9, 0x11, 0x21, 0x1, 0x1, 0x9, 0x11, 0x9, 0x21, 0x29, 0x29, 0x19, 0x11, 0x19, 0x0, 0x1, 0x9, 0x21, 0x11, 0x19]
def r2sG : List Nat := [0x31, 0x20, 0x30, 0x39, 0x18, 0x39, 0x8, 0x31, 0x28, 0x18, 0x8, 0x20, 0x31, 0x39, 0x18, 0x38, 0x39, 0x30, 0x39, 0x28, 0x31, 0x28, 0x31, 0x8, 0x20, 0x18, 0x30, 0x18, 0x38, 0x38, 0x30, 0x20, 0x8, 0x31, 0x28, 0x8, 0x8, 0x20, 0x39, 0x38, 0x39, 0x31, 0x28, 0x18, 0x38, 0x38, 0x38, 0x30, 0x28, 0x31, 0x20, 0x20, 0x8, 0x30, 0x18, 0x30, 0x8, 0x28, 0x39, 0x38, 0x30, 0x18, 0x28, 0x20]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x90909080808, 0x191919080808, 0x292929080808]
def goalM : Nat := goal_339 &&& dom_339
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbc812ecc
  | 4, 0 => 0x4b3af45d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8d04
  | 4, 0 => 0x8d14
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x303030300000000c0c00000c0c00030003000300030080808080808080901010101010101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2070402824602909c3842452d88492b492ea103e32410728fbfff93f7f752fa9040006c0808ad056
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdeaff7e6f57fb9af3ce2fbc27e57f2bd6f517ddd3aade77804020342005530a9fbfdfcbdffaacf56
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 2 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_339 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_339 goalM u ys) : RunD dom_339 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_339 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) := ((roots_339.map (· &&& dom_339)).sublists.all
  (rootCheck dom_339 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_339 roots_339 goal_339 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_339

theorem low_339 : Lower dom_339 roots_339 goal_339 5 := S_339.noCircuit

def dom_415 : Nat := 0x3333333333333333
def goal_415 : Nat := 0x3333111111001100
def roots_415 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_415
def pairsG : List (Nat × Nat) := [(29, 61), (33, 49), (0, 32), (16, 48), (21, 53), (41, 57), (20, 28), (4, 36), (16, 24), (25, 57), (37, 53), (0, 8), (4, 12), (17, 49), (45, 61), (20, 52), (41, 40), (13, 12), (25, 24), (37, 36), (29, 28), (45, 44), (9, 8), (33, 32), (0, 36), (13, 61), (16, 49), (21, 61), (20, 60), (33, 53), (4, 28), (33, 57), (5, 53), (0, 24), (41, 61), (16, 52), (16, 56), (25, 61), (20, 53), (9, 57), (0, 12), (0, 48), (4, 44), (17, 57), (17, 53), (16, 28), (0, 40), (4, 52), (37, 61), (1, 49), (33, 40), (41, 49), (21, 52), (45, 60), (29, 57), (20, 24), (5, 12), (16, 8), (25, 28), (41, 44), (1, 32), (29, 53), (9, 24), (33, 48), (17, 24), (4, 32), (13, 44), (21, 49), (20, 36), (25, 56), (41, 56), (37, 49), (5, 36), (13, 28), (4, 8), (21, 28), (37, 44), (9, 12), (45, 53), (17, 48), (20, 12), (45, 57), (16, 32), (1, 8), (20, 48), (29, 60), (25, 49), (37, 52), (33, 36), (9, 40), (29, 12), (41, 8), (13, 8), (37, 32), (45, 36), (45, 40), (25, 8), (41, 32), (29, 24), (45, 12), (5, 61), (4, 60), (0, 28), (16, 53), (16, 57), (33, 61), (0, 56), (9, 61), (0, 52), (17, 61), (16, 60), (1, 57), (4, 53), (0, 44), (1, 53), (0, 49), (20, 61), (5, 52), (20, 56), (16, 40), (1, 36), (13, 57), (4, 24), (37, 60), (9, 28), (17, 28), (33, 44), (21, 57)]
def r1sG : List Nat := [0x1d, 0x21, 0x0, 0x10, 0x15, 0x29, 0x14, 0x4, 0x10, 0x19, 0x25, 0x0, 0x4, 0x11, 0x2d, 0x14, 0x29, 0xd, 0x19, 0x25, 0x1d, 0x2d, 0x9, 0x21, 0x0, 0xd, 0x10, 0x15, 0x14, 0x21, 0x4, 0x21, 0x5, 0x0, 0x29, 0x10, 0x10, 0x19, 0x14, 0x9, 0x0, 0x0, 0x4, 0x11, 0x11, 0x10, 0x0, 0x4, 0x25, 0x1, 0x21, 0x29, 0x15, 0x2d, 0x1d, 0x14, 0x5, 0x10, 0x19, 0x29, 0x1, 0x1d, 0x9, 0x21, 0x11, 0x4, 0xd, 0x15, 0x14, 0x19, 0x29, 0x25, 0x5, 0xd, 0x4, 0x15, 0x25, 0x9, 0x2d, 0x11, 0x14, 0x2d, 0x10, 0x1, 0x14, 0x1d, 0x19, 0x25, 0x21, 0x9, 0x1d, 0x29, 0xd, 0x25, 0x2d, 0x2d, 0x19, 0x29, 0x1d, 0x2d, 0x5, 0x4, 0x0, 0x10, 0x10, 0x21, 0x0, 0x9, 0x0, 0x11, 0x10, 0x1, 0x4, 0x0, 0x1, 0x0, 0x14, 0x5, 0x14, 0x10, 0x1, 0xd, 0x4, 0x25, 0x9, 0x11, 0x21, 0x15]
def r2sG : List Nat := [0x3d, 0x31, 0x20, 0x30, 0x35, 0x39, 0x1c, 0x24, 0x18, 0x39, 0x35, 0x8, 0xc, 0x31, 0x3d, 0x34, 0x28, 0xc, 0x18, 0x24, 0x1c, 0x2c, 0x8, 0x20, 0x24, 0x3d, 0x31, 0x3d, 0x3c, 0x35, 0x1c, 0x39, 0x35, 0x18, 0x3d, 0x34, 0x38, 0x3d, 0x35, 0x39, 0xc, 0x30, 0x2c, 0x39, 0x35, 0x1c, 0x28, 0x34, 0x3d, 0x31, 0x28, 0x31, 0x34, 0x3c, 0x39, 0x18, 0xc, 0x8, 0x1c, 0x2c, 0x20, 0x35, 0x18, 0x30, 0x18, 0x20, 0x2c, 0x31, 0x24, 0x38, 0x38, 0x31, 0x24, 0x1c, 0x8, 0x1c, 0x2c, 0xc, 0x35, 0x30, 0xc, 0x39, 0x20, 0x8, 0x30, 0x3c, 0x31, 0x34, 0x24, 0x28, 0xc, 0x8, 0x8, 0x20, 0x24, 0x28, 0x8, 0x20, 0x18, 0xc, 0x3d, 0x3c, 0x1c, 0x35, 0x39, 0x3d, 0x38, 0x3d, 0x34, 0x3d, 0x3c, 0x39, 0x35, 0x2c, 0x35, 0x31, 0x3d, 0x34, 0x38, 0x28, 0x24, 0x39, 0x18, 0x3c, 0x1c, 0x1c, 0x2c, 0x39]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x90909080808, 0xd0d0d080808, 0x191919080808]
def goalM : Nat := goal_415 &&& dom_415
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
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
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
  | 4 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb4e2022a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_339 roots_339 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_415 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_339 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_415 goalM u ys) : RunD dom_415 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_415 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_415.map (· &&& dom_415)).sublists.all
  (rootCheck dom_415 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_415 roots_415 goal_415 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_415

theorem low_415 : Lower dom_415 roots_415 goal_415 5 := S_415.noCircuit

def dom_470 : Nat := 0xc000c000c000c0
def goal_470 : Nat := 0xc00040
def roots_470 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_470
def pairsG : List (Nat × Nat) := [(7, 23), (54, 22), (7, 6), (55, 23), (38, 6), (7, 22), (38, 22), (54, 23), (39, 23), (55, 22), (54, 6), (39, 6), (38, 23), (39, 22), (55, 6)]
def r1sG : List Nat := [0x7, 0x36, 0x7, 0x37, 0x26, 0x7, 0x26, 0x36, 0x27, 0x37, 0x36, 0x27, 0x26, 0x27, 0x37]
def r2sG : List Nat := [0x17, 0x16, 0x6, 0x17, 0x6, 0x16, 0x16, 0x17, 0x17, 0x16, 0x6, 0x6, 0x17, 0x16, 0x6]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x70707060606, 0x262626060606, 0x272727060606]
def goalM : Nat := goal_470 &&& dom_470
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x753f8bd0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000000000c0000000c0000080008000800080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ff6a3456b2d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x19f59189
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_470 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_470 goalM u ys) : RunD dom_470 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_470 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_470.map (· &&& dom_470)).sublists.all
  (rootCheck dom_470 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_470 roots_470 goal_470 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_470

theorem low_470 : Lower dom_470 roots_470 goal_470 4 := S_470.noCircuit

def dom_482 : Nat := 0xc0c0c0c0
def goal_482 : Nat := 0xc00040
def roots_482 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_482
def pairsG : List (Nat × Nat) := [(7, 23), (30, 22), (7, 6), (31, 23), (14, 6), (7, 22), (14, 22), (30, 23), (15, 23), (31, 22), (15, 6), (30, 6), (14, 23), (15, 22), (31, 6)]
def r1sG : List Nat := [0x7, 0x1e, 0x7, 0x1f, 0xe, 0x7, 0xe, 0x1e, 0xf, 0x1f, 0xf, 0x1e, 0xe, 0xf, 0x1f]
def r2sG : List Nat := [0x17, 0x16, 0x6, 0x17, 0x6, 0x16, 0x16, 0x17, 0x17, 0x16, 0x6, 0x6, 0x17, 0x16, 0x6]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x70707060606, 0xe0e0e060606, 0xf0f0f060606]
def goalM : Nat := goal_482 &&& dom_482
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcdd0a111
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000c000c00080808080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x12a2bfed672d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfac0001189
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_482 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_482 goalM u ys) : RunD dom_482 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_482 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_482.map (· &&& dom_482)).sublists.all
  (rootCheck dom_482 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_482 roots_482 goal_482 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_482

theorem low_482 : Lower dom_482 roots_482 goal_482 4 := S_482.noCircuit

def dom_485 : Nat := 0xcc00cc00cc00cc
def goal_485 : Nat := 0xc000400c00040
def roots_485 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_485 : Lower dom_485 roots_485 goal_485 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 6, 7)] (by decide +kernel) (by decide +kernel) low_207

def dom_487 : Nat := 0xcc000000cc
def goal_487 : Nat := 0x400000040
def roots_487 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_487 : Lower dom_487 roots_487 goal_487 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800000088, 6, 7)] (by decide +kernel) (by decide +kernel) low_35

def dom_495 : Nat := 0xcc000000cc0000
def goal_495 : Nat := 0xc000000c00000
def roots_495 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_495
def pairsG : List (Nat × Nat) := [(18, 50), (19, 51), (19, 23), (18, 22), (54, 22), (54, 50), (55, 23), (55, 51), (18, 23), (18, 51), (19, 50), (54, 23), (19, 22), (54, 51), (55, 22), (55, 50)]
def r1sG : List Nat := [0x12, 0x13, 0x13, 0x12, 0x36, 0x36, 0x37, 0x37, 0x12, 0x12, 0x13, 0x36, 0x13, 0x36, 0x37, 0x37]
def r2sG : List Nat := [0x32, 0x33, 0x17, 0x16, 0x16, 0x32, 0x17, 0x33, 0x17, 0x33, 0x32, 0x17, 0x16, 0x33, 0x16, 0x32]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x363636161616, 0x373737161616, 0x373737171717]
def goalM : Nat := goal_495 &&& dom_495
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x2714082c
  | 3, 0 => 0x979604cc22e918d9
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
  | 0 => 0xcc000000000000c0000000c000000c0000000c000000000000cc0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe8f0e8f0170f170f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa6a3595ca6a3595c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x1d636a60
  | 3, 0 => 0xada994621d636a60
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
  | 0 => checkCutEntry dom_39 roots_39 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_495 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_495 == dom_495) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_495 goalM u ys) : RunD dom_495 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_495 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_495.map (· &&& dom_495)).sublists.all
  (rootCheck dom_495 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_495 roots_495 goal_495 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_495

theorem low_495 : Lower dom_495 roots_495 goal_495 4 := S_495.noCircuit

def dom_502 : Nat := 0xcc00cc00000000
def goal_502 : Nat := 0xc000400000000
def roots_502 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_502
def pairsG : List (Nat × Nat) := [(35, 51), (38, 34), (54, 50), (35, 34), (55, 51), (35, 50), (38, 50), (54, 51), (39, 51), (54, 34), (39, 34), (55, 50), (38, 51), (39, 50), (55, 34)]
def r1sG : List Nat := [0x23, 0x26, 0x36, 0x23, 0x37, 0x23, 0x26, 0x36, 0x27, 0x36, 0x27, 0x37, 0x26, 0x27, 0x37]
def r2sG : List Nat := [0x33, 0x22, 0x32, 0x22, 0x33, 0x32, 0x32, 0x33, 0x33, 0x22, 0x22, 0x32, 0x33, 0x32, 0x22]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x232323222222, 0x262626222222, 0x272727222222]
def goalM : Nat := goal_502 &&& dom_502
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4bae933
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000c000c00000000088008800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x12a53feb6d39
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7d40001191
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_502 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_502 goalM u ys) : RunD dom_502 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_502 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_502.map (· &&& dom_502)).sublists.all
  (rootCheck dom_502 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_502 roots_502 goal_502 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_502

theorem low_502 : Lower dom_502 roots_502 goal_502 4 := S_502.noCircuit

def dom_503 : Nat := 0xcc00cc00cc00cc
def goal_503 : Nat := 0xc000400c00040
def roots_503 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_503
def pairsG : List (Nat × Nat) := [(18, 50), (19, 51), (19, 23), (35, 51), (2, 6), (2, 34), (7, 23), (18, 22), (38, 34), (54, 22), (7, 6), (54, 50), (35, 34), (55, 23), (38, 6), (55, 51), (3, 51), (2, 50), (18, 23), (3, 23), (18, 51), (2, 22), (3, 6), (35, 50), (7, 22), (19, 50), (18, 6), (38, 22), (54, 23), (39, 23), (19, 22), (38, 50), (18, 34), (3, 34), (54, 51), (39, 51), (54, 34), (39, 34), (55, 22), (55, 50), (54, 6), (39, 6), (2, 23), (2, 51), (35, 23), (3, 50), (7, 51), (38, 23), (3, 22), (38, 51), (19, 6), (7, 34), (39, 22), (35, 6), (39, 50), (19, 34), (55, 34), (55, 6), (35, 22), (7, 50)]
def r1sG : List Nat := [0x12, 0x13, 0x13, 0x23, 0x2, 0x2, 0x7, 0x12, 0x26, 0x36, 0x7, 0x36, 0x23, 0x37, 0x26, 0x37, 0x3, 0x2, 0x12, 0x3, 0x12, 0x2, 0x3, 0x23, 0x7, 0x13, 0x12, 0x26, 0x36, 0x27, 0x13, 0x26, 0x12, 0x3, 0x36, 0x27, 0x36, 0x27, 0x37, 0x37, 0x36, 0x27, 0x2, 0x2, 0x23, 0x3, 0x7, 0x26, 0x3, 0x26, 0x13, 0x7, 0x27, 0x23, 0x27, 0x13, 0x37, 0x37, 0x23, 0x7]
def r2sG : List Nat := [0x32, 0x33, 0x17, 0x33, 0x6, 0x22, 0x17, 0x16, 0x22, 0x16, 0x6, 0x32, 0x22, 0x17, 0x6, 0x33, 0x33, 0x32, 0x17, 0x17, 0x33, 0x16, 0x6, 0x32, 0x16, 0x32, 0x6, 0x16, 0x17, 0x17, 0x16, 0x32, 0x22, 0x22, 0x33, 0x33, 0x22, 0x22, 0x16, 0x32, 0x6, 0x6, 0x17, 0x33, 0x17, 0x32, 0x33, 0x17, 0x16, 0x33, 0x6, 0x22, 0x16, 0x6, 0x32, 0x22, 0x22, 0x6, 0x16, 0x32]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x70707060606, 0x262626060606, 0x272727060606]
def goalM : Nat := goal_503 &&& dom_503
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x116f89f6
  | 4, 0 => 0x71c2156a3cdc60f2275858ce
  | 5, 0 => 0x90aff9791cb7f829
  | 6, 0 => 0x32a0c701
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | 6 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1883
  | 4, 0 => 0xa884fa141a03
  | 5, 0 => 0x3d8d28f514
  | 6, 0 => 0xf624
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00cc00000000cc004400cc0044cc000000cc0000c000c000c000c0c000c000000000880088008800880c000c000c000c00000000cc00cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x77293fcb880fb083868dd5de36ebb738401d55614aa87b5ac3fcb900ef4035283fcb800eb00ffd72ea63c9b44e4a53c0346ff10bf88d6c03477f04f7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9ca68bf8293992bfffffffffffffffc53fcccfbbfaacf63597407d6c66d4000000000000000002dc0c301da04e9ca68bf8293992b63597407d6c66d4
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x9100880c000a1040001841000021010000840000000060000001400000040000000c0000002000000040000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def CN : Nat → Nat
  | 3 => 4
  | 4 => 11
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd24e3b8d827b44284fa5397e16740755
  | 4, 0 => 0x90559ab081ef43a2772ad156619093e83d9fe31e3535e59034d34ebb32a0c70131f1dfd00732460c026637df
  | 5, 0 => 0xf1abf7cbc2e6f103bdf3db0eac555ecca63e6988777962c04b1eb4684abc1d934801a39638103c1235d0b83d32a0c7012df969af26288d39135d4ff212fab91d0ce90884
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xb77a
  | 4, 0 => 0x90281883050
  | 5, 0 => 0x41414111121316114
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_207 roots_207 5 s ws hint
  | 2 => checkCutEntry dom_470 roots_470 4 s ws hint
  | 3 => checkCutEntry dom_485 roots_485 6 s ws hint
  | 4 => checkCutEntry dom_487 roots_487 5 s ws hint
  | 5 => checkCutEntry dom_495 roots_495 4 s ws hint
  | 6 => checkCutEntry dom_502 roots_502 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_503 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_207 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_470 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_485 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_487 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_495 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_502 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_503 == dom_503) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_503 goalM u ys) : RunD dom_503 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_503 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
def RootG (s : Nat) := ((roots_503.map (· &&& dom_503)).sublists.all
  (rootCheck dom_503 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_503 roots_503 goal_503 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_503

theorem low_503 : Lower dom_503 roots_503 goal_503 7 := S_503.noCircuit

def dom_520 : Nat := 0xcc000000cc000000
def goal_520 : Nat := 0xc00000004000000
def roots_520 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_520
def pairsG : List (Nat × Nat) := [(27, 59), (30, 26), (62, 58), (63, 59), (27, 26), (30, 58), (62, 59), (27, 58), (31, 59), (31, 26), (62, 26), (63, 58), (30, 59), (31, 58), (63, 26)]
def r1sG : List Nat := [0x1b, 0x1e, 0x3e, 0x3f, 0x1b, 0x1e, 0x3e, 0x1b, 0x1f, 0x1f, 0x3e, 0x3f, 0x1e, 0x1f, 0x3f]
def r2sG : List Nat := [0x3b, 0x1a, 0x3a, 0x3b, 0x1a, 0x3a, 0x3b, 0x3a, 0x3b, 0x1a, 0x1a, 0x3a, 0x3b, 0x3a, 0x1a]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x1b1b1b1a1a1a, 0x1e1e1e1a1a1a, 0x1f1f1f1a1a1a]
def goalM : Nat := goal_520 &&& dom_520
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe2699ba
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00000000000000c0000000c00000008800000088000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x13133fb76b99
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7b40001149
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_520 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_520 goalM u ys) : RunD dom_520 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_520 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_520.map (· &&& dom_520)).sublists.all
  (rootCheck dom_520 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_520 roots_520 goal_520 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_520

theorem low_520 : Lower dom_520 roots_520 goal_520 4 := S_520.noCircuit

def dom_521 : Nat := 0xcc00cc00cc00cc00
def goal_521 : Nat := 0xc00040004000400
def roots_521 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_521 : Lower dom_521 roots_521 goal_521 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc000000, 43, 59)] (by decide +kernel) (by decide +kernel) low_520

def dom_531 : Nat := 0xcccc
def goal_531 : Nat := 0x440
def roots_531 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_531 : Lower dom_531 roots_531 goal_531 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888, 6, 7)] (by decide +kernel) (by decide +kernel) low_58

def dom_537 : Nat := 0xcccc0000
def goal_537 : Nat := 0x4c00000
def roots_537 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_537 : Lower dom_537 roots_537 goal_537 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88880000, 26, 27)] (by decide +kernel) (by decide +kernel) low_66

def dom_541 : Nat := 0xcccccccc
def goal_541 : Nat := 0x4c00440
def roots_541 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_541 : Lower dom_541 roots_541 goal_541 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000, 7, 23)] (by decide +kernel) (by decide +kernel) low_531

def dom_542 : Nat := 0xcccccccc
def goal_542 : Nat := 0x4c00440
def roots_542 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_542
def pairsG : List (Nat × Nat) := [(2, 10), (19, 23), (2, 6), (7, 23), (18, 22), (18, 26), (30, 22), (30, 26), (11, 10), (14, 10), (7, 6), (27, 26), (31, 23), (14, 6), (18, 23), (3, 23), (2, 22), (2, 26), (3, 6), (18, 10), (7, 22), (14, 22), (27, 23), (3, 10), (14, 26), (18, 6), (19, 26), (11, 26), (19, 22), (30, 23), (15, 23), (31, 26), (31, 22), (27, 10), (15, 6), (30, 10), (15, 10), (30, 6), (2, 23), (11, 23), (3, 26), (14, 23), (3, 22), (11, 6), (15, 26), (19, 6), (15, 22), (19, 10), (27, 22), (7, 10), (31, 6), (31, 10), (7, 26), (11, 22), (27, 6)]
def r1sG : List Nat := [0x2, 0x13, 0x2, 0x7, 0x12, 0x12, 0x1e, 0x1e, 0xb, 0xe, 0x7, 0x1b, 0x1f, 0xe, 0x12, 0x3, 0x2, 0x2, 0x3, 0x12, 0x7, 0xe, 0x1b, 0x3, 0xe, 0x12, 0x13, 0xb, 0x13, 0x1e, 0xf, 0x1f, 0x1f, 0x1b, 0xf, 0x1e, 0xf, 0x1e, 0x2, 0xb, 0x3, 0xe, 0x3, 0xb, 0xf, 0x13, 0xf, 0x13, 0x1b, 0x7, 0x1f, 0x1f, 0x7, 0xb, 0x1b]
def r2sG : List Nat := [0xa, 0x17, 0x6, 0x17, 0x16, 0x1a, 0x16, 0x1a, 0xa, 0xa, 0x6, 0x1a, 0x17, 0x6, 0x17, 0x17, 0x16, 0x1a, 0x6, 0xa, 0x16, 0x16, 0x17, 0xa, 0x1a, 0x6, 0x1a, 0x1a, 0x16, 0x17, 0x17, 0x1a, 0x16, 0xa, 0x6, 0xa, 0xa, 0x6, 0x17, 0x17, 0x1a, 0x17, 0x16, 0x6, 0x1a, 0x6, 0x16, 0xa, 0x16, 0xa, 0x6, 0xa, 0x1a, 0x16, 0x6]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x70707060606, 0xe0e0e060606, 0xf0f0f060606]
def goalM : Nat := goal_542 &&& dom_542
def NN : Nat → Nat
  | 3 => 3
  | 4 => 97
  | 5 => 136
  | 6 => 20
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xedf93cb5d1077697042eea0b
  | 4, 0 => 0xa483cb02a0a665c29e9feac89a6ced9e9a5325c299c87f9494be2a4e93e256ec93567eed916471098fb22cf28d80905686dab37884bbcfd1847b72f8844f1c32837034017c6ffe047b5c766c7a9c84d279ee3c7277f8899f766ba55c6f32f0546b6288e26ab748766a3d1bfa6a2379286990b08166dcab566638f9c365f7f8ed626ee0a75dea05905bd4573559c45be05339310e4fbdff3f4e6988784e410ecb4d0f0cc74b70ad9447e57da843e59268408650653dc15c1e3c9ffeab3bac62e83aadf0c7394249012fa748482cb97e9e2c27171623f5a9d41c1a5a451b2863c419d63a8a193e5e9a173efb4c13e6211313869bb80dc6958808961c0806aba6dd
  | 4, 1 => 0xff91fe8efe4910d0f584504bf5566b0af4ba2d52f06599faef57e55de7a0d975e4b13d14e33676a7e0923ddade47ccb0dbab2490db059c74d176b8f6cf26db36cd22259ec68c5bc7c1df7246c0e3f6f8bd932b98bd0bf3f0b699f349b404481ab22d2278b1a718bcb170642aae12ae80adc4f927aa359823a9b606efa8aba3a5a4956f4f
  | 5, 0 => 0x784458f676f22fbc750f77c272eba5b86fe0d7956f66ab196d44db406ce85a106c33c4d86a7a59aa66dabf1166ad7712663536f5627f63415f61ea2c5ee68c4c5851c01f5739e444530dbe7e517e7356510315764e2894104d0f0cc74c13917948c2c61944c4e6d041c98dca3dc38ff23db985f43c9ffeab3a91087d39424901391fff073855f6d3382191a6361a41f235ccb1e23551540234efc87633f66fe832e4896630a576ca2ff684a82fc509d02c8c937d29e16f461e86196e1da96f6c1c940b8a1aaf20ca19c9b22018b02ad717b2cca517376ec512893d86122a6e1e120ddfa610a247fa10069c140d6fc0850beb62000b2ea3b20a1d8d4a02bed124
  | 5, 1 => 0xee9969b2ee1e0bd2ecce2224e16b1164e02f2b93dfaa61fcde3d58ffde0d5bbadcfc4552dc6a8620d70a31a4d6a04815d3243cd7d24bb4bdd0ce51d8d029e4e4cf18ce7ccca3301acbb5eae6c60d8617c3f8a088c3c99b54c2579d3ec09713dfbd2e0e1fbbdcc742b8f04c67b7b37a92b76cde41b756b197b699f349b474f883b3c6bd48b0143690ae6bc266adf06486add532c4a335a4e39fd9c7809ef20eb39ca7400b9a37c9349952f90498c8581a98800e0c97fd7046965e3e3395c9930a93567eed91b3b5029134af14902398ac8c8332248a92329a898b64648978ab5182f2ee9880cf1c8e8086058b7f86129a7cc558587caebbc47b95347b7a17d196
  | 5, 2 => 0xff8c49affd1cd2d8fc573e3cfb24795dfb21e6e1f56cb67bf4567819f0dea432
  | 6, 0 => 0xfa96459ac8f32a73c5c0a2fec3512c27a5debb4b98800e0c965e3e33954d27cb6b5ec6145d7b4f3e5bfdec59513d209842e3151341c98dca3b43d111391fff0723afa88d1e86196e17b2cca517376ec5
  | 7, 0 => 0x23afa88d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 39
  | 5 => 39
  | 6 => 39
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x264240daa23270d3a43
  | 4, 0 => 0x109a9316801aa1264100356490c2006acd2234010d213108023b55e9100436aad22006a84c10400d509e26905aa42639403e4874c2006a90c034011da93168021b5484500406a909a008ed52164
  | 4, 1 => 0xed21d30801f35686100354270c20082f1ab140105aa424801aae4861003e6a4c82006a4c80d40105aaf48801223302100416abc5a008ad57a4400ed218108023b5626100416a4c5a0078d5a214
  | 4, 2 => 0x105aa412801aa2424d003e6a605a006abd217400d509c268020a530150035262c02006a90c0c400d521b30801aa8262d0047302c42007ed5198400d521600801ab4424d003536605a004864c074
  | 4, 3 => 0xd519320801ab13001003e6a909a008c9d213400d521f30800c0b101d00355e910a00829098640104c0b1080211816210035424482008e90988400d57a4008023a7484d00355eb522006a8498b4
  | 4, 4 => 0xeda98168020af482100182e2c42006884c08400909880e8020a426210035688cc20086d498b400d54a12080209316210021264042006aa9213400d5218028020b5346100414e4c5a008290b084
  | 4, 5 => 0x91093108013a4424d003e486042006a9119340090988008020a426290027484c02005090988401053a4208020bf6abd003d6a4c820082c4c0840084c0b10801aa3302d00446a90ca00302c4004
  | 4, 6 => 0x6ac12184
  | 5, 0 => 0x109a9816905a24302163b548609a808ed5213482f1aa430b05aa4302160bc6a605ac770d5213582d4c0b10ad5221305563b54874c2b55691093586d521320b05213202160a4305042b54860a805
  | 5, 1 => 0x82d521d30b05aa1264160a4302c42c170d498b582f1aa426b05aa4262160b5484c7ac16a74c0b58efdaa430b05cb5486162b54874c28082d5216482d53a426b05fb5264140416a605a3548604075
  | 5, 2 => 0xd4c0b00905aa43a4d60a4326042bc6a90c0056a90c0800b05aaf486140416abd22006a60b8b400d5a21308d52182e2140416a909a414860a88582d4c1316a020b5262d20ab484c42806a849904
  | 5, 3 => 0x82d521820b05aa43c4d5c35484c02b54874c00500d5424268023a4302123b5484c82c16ab121858ed521828b05aa4300940416ac4c2354874c17500d509816905aaf48755e354884c2b54884c085
  | 5, 4 => 0x104c0b10905c35484560b526405ac16a60a0b582f121810ad5221304d5fb54860ba806a91093470d522126ad52213a61403e6a90c2416a90c0558ed5a2430ad521826014035484c02417ed52135
  | 5, 5 => 0x82d4e1816b05c24262160bc4874c2c14874c08501053a4268f1d35486163b54860aa80486040748ed55a426b1daa4302d60b548608ac178d5a245010521810905218101160b5484c82bf6a90c005
  | 5, 6 => 0x6a90c1400b05fb53a61403b6a90c2004860b88482d5a2426b05a982a2d60b66a90c2c16aac98b582d9a9816b05e35485560b54870c2c14860988582d521322a021b5484d0041484c42414a90c085
  | 5, 7 => 0x8ef1aa430b1daa4302160b5484482c16a9098b50091098108d5a24300160b54864c2b5488499056a9109828b05bb5484d60b548709a806a91198482d522030a01218100120bf486042b5484c8005
  | 5, 8 => 0x6aad21300ad5218160160b548649ac16a90c0e582d55a420a023b5302d20a430202ab54860b8b5
  | 6, 0 => 0x82d5a2430a020a4302120b5484c82c16a90c14500d522130801aa4300120bf6a90c2806a90c17482d521826a020b5484d20b86a909ac16a90e9850105aa4308020b5302d20bc6a90c2c16a90c085
  | 6, 1 => 0x11daa430905aa4305560b556909ac16a90c0b5
  | 7, 0 => 0x82d52184
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x400040000ccc0ccc0c0ccccc0c0c0ccc0c0c0c0c08cc08cc0444044400cc00cc00cc000000c400c400c000c000880088004400cc00440044000c00cc0000cccc
  | 1 => 0xc080c000c040c040c000c0008c8c8c8c8c8c0c0c8c0c8c0c88cc88cc888888888888000088808880880088008080808044444444444044404400440040404040
  | 2 => 0xc888c888c888c000c8880000c800c800c4c4c4c4c4c4c400c4c44444c4c40000c400c400c4004400c0ccc0ccc0c0c0c0c0c0c000c0c04040c0c00000c080c080
  | 3 => 0xccc0ccc0ccc0cc00ccc00000cc88cc88cc88cc00cc880000cc80cc80cc44cc44cc40cc40cc0ccc0ccc00cc00c8c8c8c8c8c8c888c8c8c800c8c0c8c0c8c08800
  | 4 => 0xcccccc00ccccc400ccccc000cccc4444cccc4040cccc0c0ccccc0000ccc4cc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x45042404581ceb7087b7f34ff9ffeb2ffff79ff3adc21edfcd3fc35b843d9f926fceb7087b7f34fc000200105a01a92a540169fc43f0140002c108064480100086d10f4900000008020412a5001494840a240a80053f887a000100082d00d4952a00b4fe21fb25fd449b7a70d
  | 1 => 0x18a47bc24065803148f78480cb006291ef09019607ffdd7dedfdd3fdb5b873d9fb26fb7f75f7b3f64dfffeebef6fee9ffffd97dcd49d0a9b400728803005fd625f214074236ac4be4200c801e5015c01014080004d04656c5ea0008a084808b000011410901160000228212022c0
  | 2 => 0xffff7ffbe97f9537c8ffd580eb0a6d015da200c616d5abfe9603bc03ca4fbc676edfa3148f78ca1cbc060134d195b97a8c0029a20850f018a47bc24065803008a68480cb00f7bbefbdffb7f9e523de13036c818a47bc24065803008a68480cb0060014d00008601e523de13036c8
  | 3 => 0xfeb57fd2e07f91b56affa580ef0268015d0200c607fffbffdf4bfcadbf57ffac077853680aed100630bfad5ff4b81fe46d5affeb6b7bf5dab57fd2c07781b7ffffffbfefdf6ad5ff4b01de07fffbffdf4bfcaffff7ffbe97f95b7eafff580ef0bfad5ff4b81fe46d58bfe84019c0
  | 4 => 0xdbf57ffed0f7e537c8ffdda1ebca6f91ffbb43d794da26bb76b7af79b44576ed0f5e5b6b7aefb3f67de6d015db242c796d5abfeb687bf0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1fffffffffffffef5c9f47c717d2deb93e8f8e2fa53522351b14174395bb95c9d7d17bffe9fcfdf97fae56ee57275f45e428d82e0e3a0b595bb95c9d7d17b2b772b93afa2f0002c06040d00acad84a246a48a995b09448d4915221412010212024ea83e028c2705
  | 1 => 0x580c081a01595b09448d4915000000000000001a93daedcadbab3527b5db95b7566a446a36282e872b772b93afa2f0002c06040d00a000580c081a014000b018103402800000000000000002c06040d00afffa7f3f7e5febfff4fe7efcbfd4d488d46c505d0e56c2512352454
  | 2 => 0x580c081a014000b0181034028001603020680500000000000000fffffffffffffeef5f6ff7ef6feffffffffffffffb157c1fd73d8fa3522351b1417426a446a36282e872b772b93afa2f656ee57275f45e428d82e0e3a0b595bb95c9d7d1790a360b838e82d0002c06040d00a
  | 3 => 0xfffffffffffffeef5f6ff7ef6fed8abe0feb9ec7d1a93daedcadbab3527b5db95b756404f03b50b62a8d49ed76e56dd5fffd3f9fbf2ff5fffa7f3f7e5fea6a446a36282e84d488d46c505d0e56ee57275f45e428d82e0e3a0b4851b05c1c7416b2b772b93afa2f2146c17071d05a
  | 4 => 0x77afb7fbf7b7f6ef5f6ff7ef6fed8abe0feb9ec7d7fffffffffffffeaffcbfeeff9fcef5f6ff7ef6fed8abe0feb9ec7d3bd7dbfdfbdbfb
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x408180018410000c206000610200030800001440c000a20400021040001081800084080004200000000400000018000000800000020000000
  | 1 => 0x13408203004688200130410001c208000c10400050820002840c00142040009102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 72 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 8 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 72 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 72 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 72 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 72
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
  | 2 => 1
  | 3 => 18
  | 4 => 191
  | 5 => 172
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xea64265f
  | 3, 0 => 0xeabb4946da26dfa7d89edc92c427b95fc2278257b5f12094ae120266aa7d982a987eafb894b732d58c1d169c7b7b409f35ad32ab351333dd2feb1532272654ad1a4c1e7b17934d6e
  | 4, 0 => 0x51c6f258513d20984f99f37b4c1391794a1f8b4e49cd8246483b8e7141f0cf5941c98dca414890ee411f3d6b409adf3b3fd77fe63f11c4e73c67889d3c3f4b093bda72b93a5e039438a0136b35ad32ab34c0e07d33cc974a3229bb242fc509d02ea3082b2e7e2f002e6148a42b4076052a9b7ab12a21a93426dc16f224f81a1524213ae22402e64a23afa88d2305582e21bd9aa91faa75451ef65ace1e86196e1ddbc90f1dc08d7c1cab0d271c940b8a1a862e2e192adbe118b02ad71896fe5d1889ed3117a0ebc0168b81a3155c9f0f140fd5e712b3765110aa2a4b108922ee0faf601c0d60a5770ce5b5eb0b77826902a6b98001dd7b0c01934550012f29cc
  | 4, 1 => 0x9ef20eb39e77711b9de310d2993ccc5a98b981b398800e0c97d5bdad96c83d82968e0028959aece89468371c9366b0d992ebc14d9290f2fb918b5d578fbb4d878f5693ad8e4485718cb4d5688a83178c8a41e3148a3c7b3b8a17b9e98978ab51881c0985853ea7ad8534af4284f4a44e8449545381b42a6a8164935a80a4cfbe8086058b805d8bde7fc92b957fb87d907b95347b7b33fcbf792fd9f777742757763172c07510f5f37371781a72f020546f66ab196d8a01aa6b5ec6146a2d76b66a1c117d66dabf116697f9146515ad73642c85c95e01ea115dc18be35da177f05d7b4f3e5d5281db5b1c0ebe58dcd1c158caf40458a73f375851c01f571cbfd7
  | 4, 2 => 0xff5c3077fa96459af9966191f56cb67bf52df15df452f4c3f329ce95f2ba3294f2420c13ef5c204aed5d9d2cecbf4f0aebcf8cb8eb3a4f17e9cfd023e845a750e841dd99e8340e0de8043850e4276b54e15b409ce02f2b93da784564da4e1c39d7fa40add6a04815d24bb4bdcdd82922cd6792e9cd4c6608cd2069dacbb5eae6c969ad06c7f6dabbc6bc8ff2c60d8617c5f48ce5c3b55349c350d65ebee5ea8dbc3436fcbb1aafb3b9bc5b6eb756b197b62f35a9b494f2fab457f832af3280cbae89dc98ab01389daadcc50eaa4e044aaa274644aa08f1aca89cfcc9a7daa7a8a79c780ea3b987b2a2b11889a1516970a0d60b909fd83c449f6d6c93
  | 5, 0 => 0x5d7b4f3e5c8efd105bfdec5957656df156d45d3a513d20985050ce6a4fa67e0b4b3acd524b273f4b48b28d8f47d673eb454044b042e3151341d9e5f64146f0043fa493043f8792b33edb0e7a3e3eedd23b43d1113a42aaaf397722683961ec5e34e61e9333cc974a32e0451c322fc0cf31cc47f830de91192d46da912c05a6112a21a93429355706278a7c9323afa88d239ceafc232d0ac72305582e21bd9aa920d1487b20c1293d1e328d0d1dc08d7c1d50e6f01d29ebd41ba7b95c1b979a1e1a862e2e1999dc001983ef28197826e61908914817c3d8a91662b34015b2b20d14c65fdf106449c30f77f7950ef1f28f0c1e40f70ba5d1ca0b0049ae06171828
  | 5, 1 => 0xaf50d563af3280cbae462e9dac9a92f4aa723ed2a962278ea7daa7a8a7a6bdc1a6ee557aa5debb4ba4382bc9a3ad09e0a360fc50a31ab4b9a0b52c2ca00779bf9f0e9caa9e05bc859de310d29cf6bea49b002e8e98903ff89815506c97a3edca977ddef2975d541995918ebc954d27cb93248e82919ae45d8cc2dfd18c5859958bd68da3888c5923886147b3872eca7685edea3181f1c836805d8bde804c8d287fe85a1d7e5969167d6d16e87aa8e24d7866e73677d636ba758a40ae7407673273b97a1f72b127d070708d1e6f675e016f5705d56ef485676e7a58eb6e6ab3a76e647bff6b5ec6146a7273e668134d9c6548e4c764e4fa94648f27b15f659892
  | 5, 2 => 0xff3701b3fafd3afcfa96459afa0d7294f9a9f36cf85710c3f680a27ef4c3a916f480644df3d7ecc9f3bad85bf2b6e21aee9d7301ed8dd8d2eaf8293de70d0fb0df42d965d47bcd85d474723cd36c3356d27ebb96d15f628fd0f4a4efcf4ae31dcd2069daccaecc22c8f32a73c748d0e4c7205737c5c0a2fec52133e9c3512c27c2da9fd6c2521106c231a2a5c1dec64ac15f1e43bf3c7575bd36837db7c3ac7eb66a5f69b3670d08b06a5cacafb4c99a
  | 6, 0 => 0xff3701b3f9a9f36ca4382bc96a7273e65c8efd105050ce6a20c1293d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x180016502c07014eb58003
  | 4, 0 => 0x1502c300d2460c63822f034e039ce0298e50898c8c4821800e60e2d1a8e589c4d1ac0d02e4601a23
  | 4, 1 => 0x898e32ce2a904056acc09013200006026200044010860331a100040906c51004189d27a804704587
  | 4, 2 => 0x2e06c41238042008e03458258e2000c7118cc3119a1899821800d39c12104c63b18b10c4c84410
  | 5, 0 => 0x1082c08842130290004008ce000801000e000002108640004318a40381ad18e0089c231884100426
  | 5, 1 => 0x1084300c401044178c2064407300601824000840118011084a08c66100120800201a46188416084c
  | 5, 2 => 0x1086d108026806110460888203c44118002102210182308c0038046
  | 6, 0 => 0xc6210843
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_70 roots_70 4 s ws hint
  | 1 => checkCutEntry dom_482 roots_482 4 s ws hint
  | 2 => checkCutEntry dom_531 roots_531 5 s ws hint
  | 3 => checkCutEntry dom_537 roots_537 5 s ws hint
  | 4 => checkCutEntry dom_541 roots_541 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_542 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_70 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_482 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_531 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_537 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_541 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_542 goalM u ys) : RunD dom_542 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_542 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 97 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 97 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 136 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 20 0 = true)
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
def RootG (s : Nat) := ((roots_542.map (· &&& dom_542)).sublists.all
  (rootCheck dom_542 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_542 roots_542 goal_542 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_542

theorem low_542 : Lower dom_542 roots_542 goal_542 8 := S_542.noCircuit

def dom_543 : Nat := 0xcccccccccccccccc
def goal_543 : Nat := 0xc0c040404c00440
def roots_543 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_543 : Lower dom_543 roots_543 goal_543 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_542

def dom_548 : Nat := 0xffffffffffffffff
def goal_548 : Nat := 0x3f3f151515c01540
def roots_548 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_548 : Lower dom_548 roots_548 goal_548 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_543

def dom_639 : Nat := 0xf0f0
def goal_639 : Nat := 0x1040
def roots_639 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_639 : Lower dom_639 roots_639 goal_639 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0, 6, 7)] (by decide +kernel) (by decide +kernel) low_107

def dom_645 : Nat := 0xf0f00000
def goal_645 : Nat := 0x10c00000
def roots_645 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_645 : Lower dom_645 roots_645 goal_645 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000, 28, 29)] (by decide +kernel) (by decide +kernel) low_115

def dom_649 : Nat := 0xf0f0f0f0
def goal_649 : Nat := 0x10c01040
def roots_649 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_649 : Lower dom_649 roots_649 goal_649 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000, 7, 23)] (by decide +kernel) (by decide +kernel) low_639

def dom_650 : Nat := 0xf0f0f0f0
def goal_650 : Nat := 0x10c01040
def roots_650 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_650
def pairsG : List (Nat × Nat) := [(4, 6), (20, 28), (20, 22), (21, 23), (7, 23), (4, 12), (14, 12), (13, 12), (30, 22), (7, 6), (30, 28), (29, 28), (31, 23), (14, 6), (4, 28), (20, 23), (5, 23), (4, 22), (5, 12), (20, 6), (7, 22), (14, 22), (21, 22), (14, 28), (29, 23), (13, 28), (21, 28), (30, 23), (20, 12), (5, 6), (15, 23), (30, 12), (31, 22), (29, 12), (15, 12), (15, 6), (30, 6), (31, 28), (4, 23), (5, 22), (13, 23), (5, 28), (14, 23), (21, 12), (15, 22), (29, 22), (7, 12), (13, 6), (21, 6), (15, 28), (31, 12), (31, 6), (13, 22), (7, 28), (29, 6)]
def r1sG : List Nat := [0x4, 0x14, 0x14, 0x15, 0x7, 0x4, 0xe, 0xd, 0x1e, 0x7, 0x1e, 0x1d, 0x1f, 0xe, 0x4, 0x14, 0x5, 0x4, 0x5, 0x14, 0x7, 0xe, 0x15, 0xe, 0x1d, 0xd, 0x15, 0x1e, 0x14, 0x5, 0xf, 0x1e, 0x1f, 0x1d, 0xf, 0xf, 0x1e, 0x1f, 0x4, 0x5, 0xd, 0x5, 0xe, 0x15, 0xf, 0x1d, 0x7, 0xd, 0x15, 0xf, 0x1f, 0x1f, 0xd, 0x7, 0x1d]
def r2sG : List Nat := [0x6, 0x1c, 0x16, 0x17, 0x17, 0xc, 0xc, 0xc, 0x16, 0x6, 0x1c, 0x1c, 0x17, 0x6, 0x1c, 0x17, 0x17, 0x16, 0xc, 0x6, 0x16, 0x16, 0x16, 0x1c, 0x17, 0x1c, 0x1c, 0x17, 0xc, 0x6, 0x17, 0xc, 0x16, 0xc, 0xc, 0x6, 0x6, 0x1c, 0x17, 0x16, 0x17, 0x1c, 0x17, 0xc, 0x16, 0x16, 0xc, 0x6, 0x6, 0x1c, 0xc, 0x6, 0x16, 0x1c, 0x6]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x70707060606, 0xe0e0e060606, 0xf0f0f060606]
def goalM : Nat := goal_650 &&& dom_650
def NN : Nat → Nat
  | 3 => 3
  | 4 => 97
  | 5 => 136
  | 6 => 20
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfa70bd4495afebe91f6dc9ec
  | 4, 0 => 0xa000cef49d5e40869d49a36b9abaf96b97f1291296a7db6193cce06f92e5c1ee90cc6ab18f9ec8958c4a02db8b546e638a6ff221883b716d855260df839eb36c8073eadb7c4e0486796b2ca9785850307683402a762b75bc7455b04b7353ac226abbf97b6a70b9936852e64c67a62baa5ad703e7585150735792ed5655da6085549abb41547a8b5745de6230432f48704152d52b3f6866453c1f334b35bb2a5734a84dde333b3fe5311946ec30a5adf92956492d267300e524a2e3fa1f7570281f6da4121b524b411b41ec001a567c44175499471566d8c714d3510210247dcf0e093e830d5c6b950c1356960af172ac0959cbb006fff30504d333c102fd5320
  | 4, 1 => 0xfbc84f4cf4d58e3ef44fa1f1ef8b3d93ede54d33ebe8d0fbebe10d21e89e9037de6afbbddd14be7fdbbda1c0d695c440d56ff943d426e444d3a5a1edd1234eb0cd89abf5cc6edec9c83f5b4ac440c95cc2f7b45dc1e2e2babca4e885b8184cfab520640db4bad5cdad271ffcab91ecfcaac69cbba7dc8766a399e6cfa2d21df8a00f6a7e
  | 5, 0 => 0x8ae67883893cfe47882ced9d869b75de836bfb2f8120ff207aea7a2e79a1652f7956e35f78f1f6fd785850307666a968759ec54a752335af7289a2a6728176196e7359786c0aa8676a199079639a963a5e62612b5bd0372d58dc0255589b1cac51aaf0c14fcc780d4e83630e4cc1a5af4b61b9574a081ac94a05338e48029b5a47127d3744e2bf18426c325d3ecfb16f3d68484a3b16b20d373a77dc35f162dd34a84dde3497b7ce348454e431eec2f83173335d28370de8276a008926ef70922575c366245d469421282c131fea93e81ed4cf851c70497f1a3d5a0c184858e60fd13bd00f9f8c9e0d5c6b9509921d0308edaa6306fff30505214b4303b1ffd8
  | 5, 1 => 0xf61ea33df581f7e1f3b60183f17f57fcf0d45292efe3ad06eb3ee46de59bdcf9e452c7fad9ab62b8d9736097d72de880d6b9d5b1d68d57bad62738c3d615e96ad577cf3cd426e444d0717eaeceb6cb6acd5e60cccced0099cc154bcdc71bfd81c6425070c4f4fa6cc23b6f86bf8c3091beaffe6fbe21c961b96161f9b7a6b2f1b65d9df2b579f3adb3a4130cb2277e4eb127b8b2b064e796b005ff31afdea3b3ada51678ad2518cda78ee21ba778f988a4e2fbcea4c96984a20023f1a1cefe78a0ed47789fbaf7e79f7cd1919da918239ceaa7939c974bc39b85530099b58d129779b0819743dad1961decbe959f654b9413822490e7dd948f11bba98c2f8d82
  | 5, 2 => 0xff2abb88fea25104fe0cc684fdb54109fd11644bfc8b435ffad5f8def6cb0ce0
  | 6, 0 => 0xf581f7e1efb0f4c9dabc7596c63e0f6bb7a6b2f1b127b8b2a37f7176a2365c77a0ed47789e33bc929db82cf78c2f8d8279a1652f5d194c2c4e0abaae42d2515435f162dd25a65b931c4af8cb13d3dbb5
  | 7, 0 => 0xa2365c77
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 39
  | 5 => 39
  | 6 => 39
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x354464e1a7486990903
  | 4, 0 => 0x10d21310801f243a6100355c90c200302c407400d5121268020b54825003e486042006ad119840105fb55e80209816210041262c42006a4c80d40060588008020b55e9100456abd22006abd2004
  | 4, 1 => 0xd521f30801aaf485d004162604200829d21040101aa426801aa32641003e6a909a006aa098b40105a93168023a42621003536605a006a4c5804011dab130802327484d003546605a0082d4d184
  | 4, 2 => 0xd509120801a2130210028484c420082909884010521314801ab248610024262002004e91093400d582430801ab130010024466042008294c0540060b8b10801aa9424120b5484c728082f1ab14
  | 4, 3 => 0x111aa432801aa43661003d6a4c820082d578b400fdaa330801aa43005003566911a0076d4c0b40084c0b10801aa4464d003c6ad10a008ed5216400d57a4428020b54849002426203a00829c98b4
  | 4, 4 => 0xd521600802398162100354270c2006a84e134011daaf48801f3568610035424c5a006abd6a4400d509e26801aa430310021264042008e9d2134010521610801ab4424d002432603a006aa92134
  | 4, 5 => 0x109a93168021b5484500476a4c5a006a90c03400f9a93208013a4260100436aad220082bd208400ed21d308021b5262d003b486042006a84c10400d5093208020a42619003e6a605a0084605884
  | 4, 6 => 0x48849884
  | 5, 0 => 0x82fd21810a01aa4424d1c3548849ac178d4c0b582d521804b05aaf487560ab484c42b54860a8056a90c1400af1aa442614041302c42416abd21858efdaa430a020b55e911aa43a60bac178d52155
  | 5, 1 => 0x8ef1aa430b05a98162160b66a90c2b55690980500f9aa4308d52213a6160b5304c5a8082d4c0b40105a93168d522130214047486042006a60580482e1a9316ad52182e2d60b54e909ab54884c135
  | 5, 2 => 0x105ab13091daa4302160bc4874c2c17890c0858ed521826a023b5484d20b5486072c770d5213582d522030b05aa4304560b5484c8ac17ed5213582d4e9816afdaa4300160b86a908a8086d52134
  | 5, 3 => 0x82f1aa426b05a93202d5e35486002804860407400d4c171691dab4486160a4304c42808290c08482d4e1816ad522126414041484c424172d521850090c0800905c24262163b54874c2bc74d52185
  | 5, 4 => 0x105aa4268d522130555aa4304c02c16890c08500d52130090daa426415fb54860bab86a90980582d509320ad5221305160b5569082c76a90c0b582d52131ea01aa4466120a43a6042c178d52185
  | 5, 5 => 0x82d521d26b15aa43a615aa43a6002c14860588582d521810b1daa4264160b530545ac16a90988582f1ab448ad5218100160b530505ac14860404500d5a21309052193021403550909a416a908905
  | 5, 6 => 0x8290c080aa01aa1264100416a90b2476a90c14582d521930b05213202160b548649a804860b8846aad22126b05ab4484d5ab4486002c14a90c08582fda9d30ad5218101d403542605a416a90e985
  | 5, 7 => 0x109a9816905aa4264160a4305442b5484c8005011da98168020a7484d20a4305042c16a90e18582d521c26b05bb5484d60b5484c5ac76a90c1556a90c0b00b05aab262d60b66a605ac16a90f135
  | 5, 8 => 0xedaa4308d52182e2160b548602ac76aad2135009109810905fb5264160b55890c2c16a90c105
  | 6, 0 => 0x82d521d30b05aa4302160b548609a8082d521840105aa426801aa4300120b86a909ac178d521850105218108023b5486120bf6a90c2c16aad21350105a9816801aa4426120b54860aac16a90c145
  | 6, 1 => 0x82d521320a01aa4305d20b548605ac16ad12185
  | 7, 0 => 0x82d52184
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4000400030f030f03030f0f0303030f03030303020f020f01050105000f000f000f0000000d000d000c000c000a000a0005000f000500050003000f00000f0f0
  | 1 => 0xc080c000c040c040c000c000b0b0b0b0b0b03030b030b030a0f0a0f0a0a0a0a0a0a00000a080a080a000a0008080808050505050504050405000500040404040
  | 2 => 0xe0a0e0a0e0a0c000e0a00000e000e000d0d0d0d0d0d0d000d0d05050d0d00000d000d000d0005000c0f0c0f0c0c0c0c0c0c0c000c0c04040c0c00000c080c080
  | 3 => 0xf0c0f0c0f0c0f000f0c00000f0a0f0a0f0a0f000f0a00000f080f080f050f050f040f040f030f030f000f000e0e0e0e0e0e0e0a0e0e0e000e0c0e0c0e0c0a000
  | 4 => 0xf0f0f000f0f0d000f0f0c000f0f05050f0f04040f0f03030f0f00000f0d0f000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x82111404a81c7af08dd7f2aff9ffe73bfff57ff1ebc2375fcabfa357846e9f915fc7af08dd7f2afc0002008056013a14ac0345fc23f0210002891001c810100406b08dd0200000080108214a8024550218408580603f846e000100402b009d0a5601a2fe11fb2d7cc62b762f1
  | 1 => 0x1c287b91406a803850f72280d50070a1ee4501aa07ffbef775fdabfbb57c66e9fb15f7eefbddd3f62bfffdf7bbafed5ffffbaf67551a989a50460a803011fbc4bd0c406a42f5897a1800c402e502d401012100008a13155cace0010422280950000208445012a000041088a02540
  | 2 => 0xffff7fdfea7fb13cf0ff3780f52269419c6a00e845eb53fcba03dc05ca8fbb175eeee3850f762a2d51860238cc557ab38c0031980895061c287b91406a803010c62280d5017af7efe7ffbbfae543dc8b037501c287b91406a803010c62280d50060018c4000a802e543dc8b03750
  | 3 => 0xfdea7f97607fa17ad4ff2e80f70261019c4800e807fffbfeff53fd8bf7a7f9fc07b9134a0ce35007423f7a9fe5d81fe85eb57fdbaafde7bd6a7f97407b817effffffbff7bef5a9fe5d01ee07fffbfeff53fd8ffff7fdfea7fb17ef4ff3f80f723f7a9fe5d81fe85eb13fcb001d80
  | 4 => 0xbf7a7fbfd17b9d3cf0ff77a2f53a79e1feef45ea74d2c739deafd6f9a58673bd17a9d76afcefd3f76be69419cea44e875eb53fdba8bdc6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1ffffffffffffff7e51f5b463771efca3eb68c6ee34c944d2d0899c566d765a5eecc77ffd5fdb7f37f3d9b5d9697bb31d206b8292e7223966d765a5eecc76cdaecb4bdd98e80054049019018b3613240f4460b66c26481e88c164c00c10041100cdc81eb00c22e1
  | 1 => 0xa809203203166c26481e88c140000000000000264f66df85dcfa4c9ecdbf0bb9f499289a5a11338acdaecb4bdd98e80054049019018000a809203203000150124064060000000000000000054049019018fff57f6dfcdfcfffeafedbf9bf9d325134b42267159b099207a2305
  | 2 => 0xa809203203000150124064060002a02480c80c00000000000000fffffffffffffed9ff9f7fdf77fbfffffffffffffb237e14ff3dd1e4c944d2d0899c499289a5a11338acdaecb4bdd98ed9b5d9697bb31d206b8292e7223966d765a5eecc7481ae0a4b9c88e00054049019018
  | 3 => 0xfffffffffffffed9ff9f7fdf77f991bf0a7f9ee8f264f66df85dcfa4c9ecdbf0bb9f4881d813e077069327b36fc2ee7d7ffabfb6fe6fe7fff57f6dfcdfce99289a5a113389325134b42267159b5d9697bb31d206b8292e7223840d70525ce4472cdaecb4bdd98e9035c14973911c
  | 4 => 0x6cffcfbfefbbfcd9ff9f7fdf77f991bf0a7f9ee8f7ffffffffffffff76ff2dff7fe3ed9ff9f7fdf77f991bf0a7f9ee8f367fe7dff7ddfe
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x408180018410000c206000610200030800001440c000a20400021040001081800084080004200000000400000018000000800000020000000
  | 1 => 0x13408203004688200130410001c208000c10400050820002840c00142040009102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 72 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 8 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 72 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 72 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 72 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 72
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
  | 2 => 1
  | 3 => 18
  | 4 => 191
  | 5 => 172
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x1bd8b396
  | 3, 0 => 0xf57fedd0e10187a5d1dae2edd091cdeecbceff71b0bb4cf8a7fcd6a67cded48560853b765ac8b0b2578a369354bc3a1d4a6ec3514798b6e2392ff02233d284ca2f9bce181d60ba93
  | 4, 0 => 0x5e8fcce95d194c2c5c70e9fb5bd0372d5b27d4fc59f5d90559014b3a554e65ce53e17dca51c9c1a15108f6e45056cd7f4fbfe1e54ed5fd554d8ce8564d094feb494bb059484f5fb448029b5a42f3202a42eb738c41b904593fd692393dd35e143d68484a3af9ee0d39cea58f398d45df388ae9c035f162dd348454e433dbf2b333c4a39932e4b482321f037631eec2f82eca18d72a956ed9267fb4dc262a902025a65b9325267e57245d4694234268af22bf07f1226ee6351dec17001d7756d51d4698571c434b741a201f1618d70a1714df592712d79a190e5cdac90b25fb030a99aa0809dce60408b3756c076a606d069deb4d045b557703a9f14601872623
  | 4, 1 => 0xa887b2c3a6386ceaa34938f0a2365c77a0ed4778a0099d339ec088349e33bc929d91cf8b9ceaa7939cb14d8c9cae7baf9c6e7bd29a875b3098e07d9397716f639591537493e49a2b90e7dd9490b9523d8da66cb98d8a2e988b297f158b1753cc89e7fa76892b74568888450e881fbea1873f300f8721fc6a869b75de836bfb2f828ad04d8222e6308141bb4e810ebe817ed9f8697d986bdd7cec4d3579a1652f7774a5eb7621df9e759ec54a755ce0a77031c67d6e7359786e45712b6e1af5466d9e90ef6d2a447965dd543c64571168642c8514630dfc69629c182d62639cd762223d2761c4e76a61a34aae611fd6b9611a87d860d928285ff34dc65f07c331
  | 4, 2 => 0xffeb7982ff2abb88fde1a689fd11644bfc8ac674fb5583b0fb347b52fa713060f9eb6653f8cb1b2af8861333f61ea33df5dfd595f5dd438df418f206f1e35894f18b27cef12cc205f0d45292f02bf061efb0f4c9ee28dd33ed8005bbecf47547eb657d86e9d5dd04e499ca03e15edd62e01e7e24dbad8a36d77c9b57d756823ad3b8da2dd1df0ae7d1566f0bd13a30ead091cdeed0717eaecb4cbccbca58f0d9c71bfd81c6342372c5d2e882c54644d4c518452cc3fd2fd5c3cf302dc289fabbbca0d7d2bbedf1cab84ff169b65997d3b494594eb3ddf710b34b444fb068efb4af306d26ade75827addb257caa78dae1aa6fb8e3a9d4b59ca9a3b5c9
  | 5, 0 => 0x5f3d84505e2c74b25d194c2c5c70e9fb59f915d1562a94cb50b355df4e83dbb24e0abaae4dc7ecf74d627b4f4d4ed0bb4cc2e3f14bdb114b4b35800c49ee421b49ae0e8746bec76c45ee63f34466c443441b665343e52dcd437c00c642d251543e5421d43c395db53abdc0da39db5d063974abdb38f19187363a6cc4354964ab2bf4bda52856a58b25b6691425a65b93257509642403adc123f55f7222ac4a73206c18691f23036a1cade94e1c4af8cb1b01e3cc1a201f161980d9fb1806e97a16bdd47b13d3dbb513c7f50a13b8a7bd133e6c31128ac6b6104fb7a00ff820170f1d99860f06a2a10e59df290d03538d0b556797099ece6908b3756c0547dddb
  | 5, 1 => 0xb94e4985b91f548ab907dd8bb8c95e99b7b065d8b4271ecfb303c106b2335d8db21be6f7b1baac07b0ea488eaf38c269af306d26aa6f1e5ba8f31e3ea8e50880a37f7176a333b554a2365c77a0099d339f0141f69e33bc929db82cf79ae9b5f69abdd61d9a9d78f19855db0896da687396c285a295d3fae393107bf09215e33491c8b6e28b564e0b8b310f758a6ec9be8983d48e8888450e842b13a37ef86d517cb42e367c45dce579484d2778b4099c77ff3828776af49d7621df9e75e3c803749ab30472efa1b672ecc51d72d99ea17283396369c5911d6835c80b6552f02e65459ba8635c697062639cd762223d27618688cf614e7407603d73d05fb463be
  | 5, 2 => 0xfb60682afa23e83cf9eb6653f9cf2832f7d72121f6c7da72f6b64bd2f66db690f5418f35f36f6a24f29bef04f20c9141f0fa09c8f0cabf7defb0f4c9eec91abaee67dfcaedc1fba8eb1ef203e8f927d0e887f5cce82127d9e7b012d1e1c5c114e000b58bdabc7596da10a0b8d9aa25d4d76515b9d3bfbc65d303a8acd17ab9cad00df0d0cec4dbd1cebdd653cd475ae9cab69007c63e0f6bc54644d4c0643088bd3e3290bbe07383baaada7cb9716f7a
  | 6, 0 => 0xe8f927d0b303c10679484d2775e3c803618688cf23f55f72206c1869
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0xa019c005830b28160580e0
  | 4, 0 => 0x5c47345a0080623c96c1b0f86004611e514ba516886c1b4e6b00c3380008b060081ed0944603000
  | 4, 1 => 0x3004440cf581a406014339c712b406300433022c114d16083391e202824708040082231020039a2d
  | 4, 2 => 0x84089c0389c07689920ac0d65166100c64c5278886b900030c62b180e089c0a00806688c528402
  | 5, 0 => 0x1046208a4208c31088110b02300060008633c4210c06210c4711c600004000000080421984d3b047
  | 5, 1 => 0x108226b44011801108420088300801504630001200051188436044038c02308021012630c62100c2
  | 5, 2 => 0x91803904026300003c4200042004c1184001000100001004713886d
  | 6, 0 => 0x84310863
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 4 s ws hint
  | 1 => checkCutEntry dom_482 roots_482 4 s ws hint
  | 2 => checkCutEntry dom_639 roots_639 5 s ws hint
  | 3 => checkCutEntry dom_645 roots_645 5 s ws hint
  | 4 => checkCutEntry dom_649 roots_649 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_650 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_482 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_639 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_649 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_650 goalM u ys) : RunD dom_650 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_650 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 97 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 97 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 136 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 20 0 = true)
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
def RootG (s : Nat) := ((roots_650.map (· &&& dom_650)).sublists.all
  (rootCheck dom_650 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_650 roots_650 goal_650 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_650

theorem low_650 : Lower dom_650 roots_650 goal_650 8 := S_650.noCircuit

def dom_651 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_651 : Nat := 0x3030101010c01040
def roots_651 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_651 : Lower dom_651 roots_651 goal_651 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_650

def dom_659 : Nat := 0xff00ff00ff00ff
def goal_659 : Nat := 0x3f001500c00040
def roots_659 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_659 : Lower dom_659 roots_659 goal_659 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 4, 6)] (by decide +kernel) (by decide +kernel) low_503

def dom_683 : Nat := 0xff00ff00ff00ff00
def goal_683 : Nat := 0x3f00150015001500
def roots_683 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_683 : Lower dom_683 roots_683 goal_683 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00, 12, 14)] (by decide +kernel) (by decide +kernel) low_521

def dom_705 : Nat := 0xffff0000ffff
def goal_705 : Nat := 0x151500001540
def roots_705 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_705 : Lower dom_705 roots_705 goal_705 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 6, 7)] (by decide +kernel) (by decide +kernel) low_156

def dom_711 : Nat := 0xffff0000ffff0000
def goal_711 : Nat := 0x3f3f000015c00000
def roots_711 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_711 : Lower dom_711 roots_711 goal_711 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000, 24, 25)] (by decide +kernel) (by decide +kernel) low_163

def dom_718 : Nat := 0xffffffff
def goal_718 : Nat := 0x15c01540
def roots_718 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_718 : Lower dom_718 roots_718 goal_718 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_542

def dom_723 : Nat := 0xffffffffffffffff
def goal_723 : Nat := 0x3f3f151515c01540
def roots_723 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_723
def pairsG : List (Nat × Nat) := [(2, 10), (18, 50), (19, 51), (29, 61), (33, 49), (43, 59), (0, 32), (4, 6), (16, 48), (21, 53), (41, 57), (20, 28), (19, 23), (27, 59), (35, 51), (2, 6), (4, 36), (20, 22), (21, 23), (16, 24), (2, 34), (25, 57), (37, 53), (7, 23), (0, 8), (18, 22), (4, 12), (18, 26), (17, 49), (45, 61), (20, 52), (38, 34), (14, 12), (54, 52), (41, 40), (63, 61), (13, 12), (30, 22), (46, 44), (25, 24), (55, 53), (30, 26), (62, 58), (54, 22), (11, 10), (43, 42), (37, 36), (63, 59), (14, 10), (7, 6), (27, 26), (30, 28), (38, 36), (54, 50), (35, 34), (55, 23), (29, 28), (45, 44), (46, 42), (38, 6), (31, 23), (62, 60), (9, 8), (33, 32), (14, 6), (55, 51), (0, 36), (3, 51), (13, 61), (17, 23), (16, 22), (16, 49), (2, 50), (21, 61), (35, 59), (25, 59), (20, 60), (18, 23), (33, 53), (0, 10), (16, 26), (4, 28), (3, 23), (33, 57), (17, 51), (0, 6), (5, 53), (0, 24), (41, 61), (2, 42), (16, 52), (19, 59), (20, 23), (18, 51), (11, 59), (5, 23), (16, 56), (0, 34), (25, 61), (4, 22), (20, 53), (33, 51), (9, 57), (0, 12), (0, 48), (4, 44), (17, 57), (17, 53), (18, 58), (16, 28), (16, 50), (41, 59), (2, 22), (0, 40), (4, 52), (37, 61), (2, 26), (1, 49), (3, 6), (38, 52), (11, 42), (18, 10), (33, 40), (62, 61), (2, 32), (27, 51), (41, 49), (21, 52)]
def r1sG : List Nat := [0x2, 0x12, 0x13, 0x1d, 0x21, 0x2b, 0x0, 0x4, 0x10, 0x15, 0x29, 0x14, 0x13, 0x1b, 0x23, 0x2, 0x4, 0x14, 0x15, 0x10, 0x2, 0x19, 0x25, 0x7, 0x0, 0x12, 0x4, 0x12, 0x11, 0x2d, 0x14, 0x26, 0xe, 0x36, 0x29, 0x3f, 0xd, 0x1e, 0x2e, 0x19, 0x37, 0x1e, 0x3e, 0x36, 0xb, 0x2b, 0x25, 0x3f, 0xe, 0x7, 0x1b, 0x1e, 0x26, 0x36, 0x23, 0x37, 0x1d, 0x2d, 0x2e, 0x26, 0x1f, 0x3e, 0x9, 0x21, 0xe, 0x37, 0x0, 0x3, 0xd, 0x11, 0x10, 0x10, 0x2, 0x15, 0x23, 0x19, 0x14, 0x12, 0x21, 0x0, 0x10, 0x4, 0x3, 0x21, 0x11, 0x0, 0x5, 0x0, 0x29, 0x2, 0x10, 0x13, 0x14, 0x12, 0xb, 0x5, 0x10, 0x0, 0x19, 0x4, 0x14, 0x21, 0x9, 0x0, 0x0, 0x4, 0x11, 0x11, 0x12, 0x10, 0x10, 0x29, 0x2, 0x0, 0x4, 0x25, 0x2, 0x1, 0x3, 0x26, 0xb, 0x12, 0x21, 0x3e, 0x2, 0x1b, 0x29, 0x15]
def r2sG : List Nat := [0xa, 0x32, 0x33, 0x3d, 0x31, 0x3b, 0x20, 0x6, 0x30, 0x35, 0x39, 0x1c, 0x17, 0x3b, 0x33, 0x6, 0x24, 0x16, 0x17, 0x18, 0x22, 0x39, 0x35, 0x17, 0x8, 0x16, 0xc, 0x1a, 0x31, 0x3d, 0x34, 0x22, 0xc, 0x34, 0x28, 0x3d, 0xc, 0x16, 0x2c, 0x18, 0x35, 0x1a, 0x3a, 0x16, 0xa, 0x2a, 0x24, 0x3b, 0xa, 0x6, 0x1a, 0x1c, 0x24, 0x32, 0x22, 0x17, 0x1c, 0x2c, 0x2a, 0x6, 0x17, 0x3c, 0x8, 0x20, 0x6, 0x33, 0x24, 0x33, 0x3d, 0x17, 0x16, 0x31, 0x32, 0x3d, 0x3b, 0x3b, 0x3c, 0x17, 0x35, 0xa, 0x1a, 0x1c, 0x17, 0x39, 0x33, 0x6, 0x35, 0x18, 0x3d, 0x2a, 0x34, 0x3b, 0x17, 0x33, 0x3b, 0x17, 0x38, 0x22, 0x3d, 0x16, 0x35, 0x33, 0x39, 0xc, 0x30, 0x2c, 0x39, 0x35, 0x3a, 0x1c, 0x32, 0x3b, 0x16, 0x28, 0x34, 0x3d, 0x1a, 0x31, 0x6, 0x34, 0x2a, 0xa, 0x28, 0x3d, 0x20, 0x33, 0x31, 0x34]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x70707060606, 0xe0e0e060606, 0xf0f0f060606]
def goalM : Nat := goal_723 &&& dom_723
def NN : Nat → Nat
  | 4 => 5
  | 5 => 147
  | 6 => 304
  | 7 => 139
  | 8 => 47
  | 9 => 11
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdd1c54f36ac0df064d3d0c1847a1c9e0392aedd2
  | 5, 0 => 0x6fcd9b316bf1e8a86b579f66673e54f1651d720560f75b465fe6a8445eddbddf5e48bf675d4ba46c5d380c655c8084b259d1e8d356453ad353c9b7aa528a564b51ce643f518fd2c74fff68da4f988e394e935eb04c2f9ac94c216a2e4959e10b486e666c45bfca8d44d7401840c622a43eac6bc33dbc45f93bfdcfe43452da3333fa4b5032a2534f326458e43139ed8d309427be2f00789d2e8b51ae2e5356662e1a3fba2dca7f2827da4fae2687cd1a252aef9f23d5f1cf231beb0c2309310721dabc291fca27011d9bc46e1914a3ae1864faad15b65ece132ef98e131f77d512da764d12720b690da3ac8c0af510ad08a9aea5087dbb43049fbc9702bce8ff
  | 5, 1 => 0xe9344a54e547fb69e4a68af7e1b74f98e0215d2ce0165d58deabf60fdbff8ea7d86ff463d5541518d456984bd1e4edd0d133e4aad0d8ef54cdf9efeecad205b7cab1edb9c28364a7c020556dc008e2f7bd71b98ebc312196b56e34fab532fa8cb36da581b2a0f211b24cf5acb132cce8abe6c280a99f3588a9453e67a78ba78ba6c962f0a4cd52039e43edfe997b9b3e992c8b41987b3daa96a759ea94e204df93f8be0b923369008cd4eab48bf539778ac832c08a2fe46c89f9131c883dc24e858f266f82139c93815058e180a871f28016124d7f82fbe87e9dcb927dc62e747d8ba1db7a7fbba479d578d2794d20e577d11fc5776deb57768f0ac0754c2cbf
  | 5, 2 => 0xfdbc6d22fbe23140f9de6e76f9cea343f944750df72abe2cf47c224df3e66ac7f137cee8f086e9b6f0190194ee8326eced6cb649ec897da2ec789db9ec69700bebbe96f6e9f13879e9bad42c
  | 6, 0 => 0x347f967834758a3834477c7733fef904328e151731eddb8431d1651630ebbe7630d0501e30b08408300b7ba02fbfd6f12eeb2efd2eaf6d322e73b3ea2d7106d629b8bbc22978a3712866cae2284df398252aef9f246e5d98241b1e9e237d7bba234cf763227f0f3c2246ec6c218ee03a209f37261ed9e21b19ad0f7717ba9f93168d3ecf15bb748a15b5f96f14f924ba14d31a5d13be13a213226a8412359f8a10be1a65109df1db0d94f6c20cf951720c4b1ea30b5781370ac137ef0879463f0825e5800772c2f306cdba8b05ad9a1c05ad6de80584cd3305842e8a0535f2d504e7d7d804818663043db01e03ce38c10335635c02f412e502d8ecd001fcc8a0
  | 6, 1 => 0x72d739947193bd026f53d0f36e29211a6cb76b706bf10da66af608c46abac3966a93a90a6a72c3bb6888618d67f62735673c207265a1ffd6655ce95a64b1d3d064719cb16226740f620d38d760cc8bc75f3c4d2a5d7e776c5d34d9145a297f8b5a26497d576525ee572ad39055d0b89053e14a985132aeb94fc070c24f24e7574e838fd64e6b3d8e4dbfe2e44d4d8b1b4c7964784c764b784beca8dd4acca14f4a3a6d1f4a1832a9492f2a254463993643c241b54355876242f319cf429b809f420bb58f41d1819341b4fd5741a7d17e41835c29413502a6401133fd3ef9359f3c92b3373be83c18389439413818c02936f5b10b366918bb3633613b3495424c
  | 6, 2 => 0x9fb49cf19c97e6489c7700f99b56205a9aa60a6499d423de984f7a65984a3a2396a694ee9669176396053d6d959b9e4495361587952ecebb95027c7e94992fa29446cc2d9443e8e69430bd20940b57c493f7f90f93e284299139df6e9133e84a90159aa18ef9f35f8ec05c218ea8b6468def94e58d9819b08b962d9b8ad734f98a8efd50899ade24893063b68921360888765cf38793753186bc388186729a29853789118525cdfa842738218310882481229b687e6f15957dde48037d2ffbdb7c3aad5e7bc855957b3cc47879d56e8779cc6be978cb680f7778b991776deb577767c75076fd795676ab7da076614d47757c11b77578bdad74c20af4748a9ab4
  | 6, 3 => 0xd8b595e1d8a00215d735a7b9d72e0d3ad6f2fbf6d6e46aa0d49b89a3d4688b84d1c2c44fd1715b1dd14fa74cd0b2627bd0b2114dd06a2ad2cffbb2afcff31c15cf52371dcf4c5b91cef7ecdbce046672cd7fc030cd4bedbbcc0f67a1c8ae628dc8a448ffc49a3b1ec37878d2c3062109c2ced251c1262395c0e81a0cc004bd60befa6728bd5a35dabd4918d9bcfdbf4ebb53eb2fb939cf75b67b5a44b666fb63b550450eb3ccbe65b2ae7815b2a1a92faf77d4ccad55b7d8acca29f1abc939d1aa9e249baa4cca33a9a821a6a9084021a74a06bba60840cda5c0f1e6a49b6adca4864451a35ffe9da359a4eea2b1d552a2656019a2055696a201ef90a1d7a872
  | 6, 4 => 0xff2909cdfc65b574fb939bc9fb008564fadd5d89f90fb3e1f9092b57f69f4369f553024ef2140940f1a46753f05884e7ef64d5c6eef27dfdeeb9fcb1ee60d009ecb639e7eb955948eb4b24adeb23038beaef3882ea135ccce8988668e8949bc4e7e419f6e76f7224e72f414ce72dbf9be673b8d8e569e7b4e541b56ce4b2b553e4978db2e4405d8ae362f6d7e2d22320e1f6f5dae13cef17e10cce15dfaadfccdc6c717adc13a212dc01c7bfdb6431c0db2b78f3d9f7a247d9532be0d8b686e5
  | 7, 0 => 0x6d21f0cf6c4d48d76a37862d68cd073667d1f20e67b86005661f5c5b65f9a4fb63d289cf608851486079dd2760303ecf5fbde7065d10a3ed5b141d745a26394b56dcfbbf545d939f4f596f2c4ea57ddb4e8b47f14ccd30c84c2f9ac94bef9b8c4981efee48158e8b44eb6005442c676343e42fba417ebc8840f9c5184017c49a40116aeb3f48224a30c31dc130001e092a04de08282c90f52746c34d261bae1725836aef244b3b2e21dd93f720b14afe209152dc204ac0321f438fe71dc6cf1b1c5925451b2eed1e1a2652a218156fc417f48a7516d3a9d61551ad5a1182c6e9108005fa0e52e6f20915a32c08a8d3a307e33d9304aded3203f3e66f016999cd
  | 7, 1 => 0xea777e3ee30dee2ce1a32602ddecc8a3ddd927d4dab6255ad44690afd0ff4274ce9e4f2bcdfbffc3cda38473cc779ceeca28ccd3ca16298dca011952c6bcc5edc4acb3a1bf3fcb31be46a637be04ba19bb98fb5cb6158587b2733a87b1b0eab7b075d99fafc58faca9fdaf58a80f4734a778fdeca4ddab7da4a5e609a42a88f0a3858088a26533e5a1edb8d2a19f9dd5a1394c60a0bfe964a00c13ce9cd20d909bf771059be0cfca995dcebb984b61c69795238695c0f15494e778ab92f6b093920ac84b8d8a630b887329a2884d1f4585649a0b81f97b6978fe337277e33ef077c666a776af6844760af1dd72ac4c0a70e5f13170bd59216e7a8a4c6d4cc780
  | 7, 2 => 0xfbf0b309fa363d69f9ec9f11f3e2998df374cff1eeb6c960ee1e673aedea74b6ec99ef6debdf6627eb430dee
  | 8, 0 => 0xeb5d43d8eb406b8fea7e1bbfe984f6c5e9430aa7e892c0b4e09bf5b7ddb18b15ddaadc85db3264edda067d68d11892cece8e225ccad7f953c6579413c2d37414bd4918d9b38b6fd3b0b06ff8ad37cbf7a5ef21d7a304b73598fd6fd7988b180e940b57c48b6e8f5d84fccbd1824f20f678e4f5a2776deb576f6ab7f16b5615286164799e6013f45553fc1e2650c1bb7d417604ab3d7b1e3a3cc117773a36cad532b9d019252aef9f0670b57b0584cd330544cdf602f5fddb02d72258
  | 9, 0 => 0xf61649e1c43bc065b03b1c5fa42346305df820a73e51fe3b3ba4536030c31dc1242a74e0196926bf167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xdf759044df8eeb24df61bb24dcc8a844df617154
  | 5, 0 => 0xc969c3212b931466ec977edc0c8e2ed8cc4e155df8191c04b8191c1209756464241ae4b4c8a885dfb591c2aac9196120977b2385412b238544825b51d92304b9305564717364c0c8e2e4b1197155
  | 5, 1 => 0x8c5498404bbf2da645577d8645422efc8911935c96a33726b72d322a257224464c4ae47cc91895c91d19308b93032380572467ead1ac6488c9825c919d3238bb7046627176b1462422e46470a815
  | 5, 2 => 0xb519bb204b92d322a1d7255645422e4c119db25c91a19306b9233252557364645422e4b518a905df92d2e2ab92d2e2a25724676c8aae464542005df90a9308b6a32e2a097215262422e4c7763325
  | 5, 3 => 0x8d0d90304b6a3a3260976c6625422ef6480a845dfb591508bbf25a7a4d77b22a1012e4b2c8a895c969e9312b9305650715915121012efc969bb25c969bb212b6a33d26097235645422e4aca0e155
  | 5, 4 => 0xc88c98906bae332385572608cf992efcec8a8459b1919304b69eb212096d322a0802e4b544d1358c8c98304bbf243640d6d15262412efcac8a845c90d90906b9233a641172467cc8aae464542015
  | 5, 5 => 0x648c48304b92b282a115923380802a3384c4825c94191508bbf662648d77e4788c9aefc978a935c8f119312b92f15262575e08cc8e2c6788c9825df926a326b7a3152609735a645412efc88c9835
  | 5, 6 => 0xdfa2d4364b92336641177e4bc8c9aefc7619155c97919312b92d472a4d6f46464c12bc648c4825bcc8a8904b921321211703238080aedb4c4a895df9d92308b99923380977ecb48c9ab238541015
  | 5, 7 => 0x8c8cb1304bc325a464d7251648422c638549825df6191c2ab92d23261d6f32462412e48ce19045dfa2d2326bcac322a2575c6645422e48cfd8235c96a5231cbb58a33825725a8c889ae48ec91845
  | 5, 8 => 0x645420202b93032380177e4c0709ae4c0709895df9119626b9119626255923080802e4b518a945c8c8e1500b930b22a25725db4c84ae08c709825df90e1526a8c989080975648c4c1ae438549895
  | 5, 9 => 0x192ab238557332461012e6c8c8e155
  | 6, 0 => 0xc93e323384d80648cf11935c96a3233c4db25a8c8c99260192f462a4d725a8cc93956c9691931e25b25a8ce51936c95a323384db25a9718a936e5919233825b260b51991b6c969cb22a25b2629f199236c9699312a25b246648ce0b6
  | 6, 1 => 0x1699151209725a8c549846c96a446648d806446709895c9699182a25b25a9f191936c92e3324611b2568cc91836c96a3335c55b25a8c8c98e6c96a332462db24438546896c97a332464db246868c9846c96a33f464db25a8cd0a8a6
  | 6, 2 => 0xc91992c4611b24664542026c8fd9233825b246648c6046c9199274671b260b51898c6c96992d2a25b262a9199236c96a5462a4db232628ce0960191923120d7262b518a936c95a33c648db25ead199156c96a3152631b26088706896
  | 6, 3 => 0xc98e3323855b25e8cc96956c96aa46464db25a7ec91896c96a3233a4db24a8cc91846c8d191c2a258064bd191935c9199202a11806478c91895c9699233c25b25a971919360192f322a2576e48cc8a846c969cb24625b25a8c8cf936
  | 6, 4 => 0xc96a323344db25ab0c8a896c91991c2a25b7e4b4c8a846c9119151211b2628c8ce136c9199232c4db25a64544846c981a323825b25aa31898c6c91991c2a4db246648ce066b5199150809b25a8d05923600c919c12097243648c4846
  | 6, 5 => 0xc111a1c1209b2464a8ce136c96a315263db2638c8c98f6e5923323855b2608cc8e096c96a2342a21b262b4c8a896cf923322a11b25ead199236b51a1a32609b7e48cc8e15688d0e151209b2608cc8e136c92a323384db232464c4846
  | 6, 6 => 0xc9199232e11b2608d1591c6d993146648db25bb48c9896c910a8d1211b24646609846019231c2a4d4064bcc91895c96a3322a15b2468ac8e156c95a3232611b25a8c5ca936df92d43464db25a868c9896c91a1b23011b7e4c11991c6
  | 6, 7 => 0xd992d46464db25a8cc98156c9699151209b25a648c6096c9199283855b25eb518a936c9199233611b24664c4e156c98a3435a8db262648ce096c93233246118064c118e1350191193121172466464a846c96a8ca464d80648c8cb135
  | 6, 8 => 0xc96a33f6455b2638cfd9236c96919c2625b25a8d0d91b6c9199233815b25a8cc91916c9823325071b246649d1846c96a64686c9b25a88cca896c9699202a25b2568cc8e156c9823326271b3e48cc91846c8c98a31211b6e4b4c8a896
  | 6, 9 => 0xc9191952611b263b119915601823323809406fc8c8e15500c91890809725a8c8cd936c8c9198121180646470a895c96a7c66455b25a991919360192d47648d74e4648ce096c982b46647180466470a825c95a3324659b25aa7199236
  | 6, 10 => 0xc96a3325455b464b51a1b26db919233825b25a8c9d1936c9199151211806fc98191c5c91993046718064c0c8e095cf92d322a25b23246704826c9193232611b4e4b4c9189601919232c256d4686c8c026c9191931811b24664549846
  | 6, 11 => 0xdf92d56464dad4686b51826b4c919c1209ad4646609826c96a746648db14664b51826c96a3a32631b7e4b50d9186df923322a11b8e4b519193688d0a890809b25a86c8c096c92a3232611b25eb4c8a896b55a3232609b25a8cc97156
  | 6, 12 => 0xb5196a32609b25a648cb896c91a2b22a11b25bb518a936df92d435a8db7e4b48cc136c96aa466455b25a86b51896df931325a8db263b518a936c9691982625b25a8f191936c96a332464980648c911935d192d46464db26264b51896
  | 6, 13 => 0xc9199282a11b24672c8a846c9699274625b24664c4a846cf92d3246258064b5197155df919232a11b262ad196a36df92d2d464db23246544846c98a3323855b25a5a8c989601923152611725a8cc918e6c9463232611a33246542026
  | 6, 14 => 0xc91992d4679b7e4c7699156c9199182a11a8c6648c2026c96919312118064b519bb25c9199230a11b25b8c8ce136c95a3322a11b1da8cc8a826c96a31c2a4db2638c8ce136c96a3b2464db260b51990c6c93e33f648db25a95199156
  | 6, 15 => 0x1919151211725aa31990c6c91991c2a09b25a8d019236c936332464db4e4b5199156c9693232625b246648c98360192d467a4d725a464c6096c56a3232609b25a6454989601199150809725a46549896c96a4c6464db564648c4846
  | 6, 16 => 0xe592d322a25b1c6648ce026c96992f4625b24678c91936c9823323809b23246242026c97a3322a4db24a8cc919c6db923323855b25a8c8c9916df9315a464d806fc8c8a845c982d232625b25a8ce4a936c98ad232625b7e4a2c91846
  | 6, 17 => 0xc96991c2a25b25a8c60a9360192343640d7246649519c6c96ab467ac9b2628cc96956c919cb24611b23246804846c92e3322a118064b51d1935c91992b4671b6e4c11991c6db919231211b2578cc919c6c96ab462a4dad466470a826
  | 6, 18 => 0xc919fa3384db05a648c482601926c6464d4064b4f59095c96a32d2a4db25a8d0d91e60192323260d725a991991560192d152625725a8d0d8236b4c91951209b23246709896df92d323855b7e4c6c919c6b4c91890809b25a8c9918f6
  | 7, 0 => 0xc96a332464c23e4c76a3324655f262b51a1b246e0325a8d0d6a360192d3246704b00c96a323304d8064c51992d46c03244685448460192d568c8c9b64b51a1b24611c064b51a1b230c0325eb5199156c96ab46648ce380019304664714000c8c918908a000648cc91965
  | 7, 1 => 0x192d3246604b64b55a3325a8dc064b51992746d92d568cc91987c982d46648c9be4c56a332464dc0648cc919508c0325a8cb51936c96a23438544b80c96a332466d8064b53233246d925c688d0a847000325a464c4ae4b5199232631f25a8cc919526e0325a8cc91976
  | 7, 2 => 0x192d4664bd1b64b519923263dc064b4c96a312c03260b51919360192d4a8c8c9b00c98ad46464d8000c91991508b925c688d1184701928c6648c2300c96a326464d8064b51919318c0325a8cc8a9360192d4646549b64b546332464dc064b51919308c03263b5199156
  | 7, 3 => 0x192d3246544b64c56a3324661c064b4c918908c00064b518a935c982d568cc91b80c97a2342a258064b54632326d9315aad199237019233246709b64bf6a3324661f25a8cc919808e0325a8cc8e15601931c6648ce364b55a3324655c06488d118906d92d568cc91847
  | 7, 4 => 0x325a64544ae4b5199232a11c000c91919c26a0325a8cc8c1560192d46648c2b00c96ab4664558064b5191931ec03260b4c91896c96a2342a242380c96a33964558064c56992312d92d4664b51957c91a234467033e4b55a946648dc000c96a33d64b931c688d0e157
  | 7, 5 => 0x192d46648cf3000192f4664554064b519cb246c032568cc919c60192d4b8cc8ab64b55a332466df25a8d0d92326e0325a8cc98236c98ed4686c91b80c919fb24671b262b5199232ae000649b1992350192d4664b4ab000192332460d725aa31992d46e0325e88d11896
  | 7, 6 => 0x192d46868c9b00c911a1c2a258064c56a3322ad92d4f8d11a157c98ad518cc91b80c91992326118064b51991508c00064648ce0950192d4f8cc91b64b5463324611f263b51992326e0324686c918460192d467ec91b00c93e3324671b25a991992330e000648cf19235
  | 7, 7 => 0x192d4688ccab00c96a332588d8064b51992318c032628cc919c6c96ab4686c91b80019232326114064b76a32326c0325aa919923601931da8c8c9b64bd6a2342a25c000c97a33246a0325a971992360192d46648cfb64b519923384dc064c111a1c12c03244688cb096
  | 7, 8 => 0xc969923262580648cc919808c000648cc8e1550192b46648c2364b51a1b25a8dc064b51919c26d931da8cc919870192d43648c4b6488d11951211f25aad1992326e0325a95199236
  | 8, 0 => 0x3263b5199236000325a8d0d92360192344688ca847c98ed4688d119580192d44688ce0970192f5a8d11a15700032608d11a1c60003244688c4846000324688d11966000324688d0e15600000648cc919c5000325e8d11a2360000064b51991550192d4b8d11a2370192d4688d119f7000325aa3199236
  | 8, 1 => 0x325a8cc96a360000064b4c91895000325a8cc91986019305a88d11897000325aad1992360192d44688ca8970192d44688c48470192d4688d0e15701931c688d119c70000064b5191935000325a8cc919c6000324688d0a84601928c688d1184701931da8d11a15700000648cc91845000325a8cc91936
  | 8, 2 => 0x3260b51992360192d4688d0a8470003244688ce0960003262b51992360192d4f8d11a237c96a8c688d11848000325a8cc91956000325a8cc9184601927c688d119c7000325e8d11a1560192d4b8d11a157000324d8d11a236000324688d11836000325a88d0a896c96a344688ca848
  | 9, 0 => 0xc96a2344625b25a8d11a2338e0324688d11846c98ed4688d11b80c91a23446718064b51a2342ad92d518d11a237000325a8cc91ae4c16a344688df25a8d11a232af92d4688d11847
  | 10, 0 => 0x325a8d11a236
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3f3f00003f3f00003f2a3f2a3f2a3f2a33333333333333332a2a2a2a2a2a2a2a15153f3f15153f3f0f0fafaf0f0fafaf00ff00ff00ff00ff00ff005500ff005500d500d500d500d5005500ff005500ff003f003f003f003f0000ffff0000ffff0000aaaa0000aaaa00000000ffffffff00000000ff00ff000000000000ff00ff
  | 1 => 0xaaaaaa00aaaaaa00aaaa8080aaaa8080aaaa2a2aaaaa2a2aaaaa0000aaaa0000aa80aa80aa80aa80aa2aaa2aaa2aaa2aaa00aa00aa00aa0080808080808080807f7f7f7f7f7f7f7f5555ffff5555ffff55555555555555553f3fbfbf3f3fbfbf3f3f3f3f3f3f3f3f3f3f3f003f3f3f003f3f2a2a3f3f2a2a3f3f15153f3f1515
  | 2 => 0xc0c08080c0c08080c0c04040c0c04040c0c00000c0c00000c080c080c080c080c080c000c080c000c040c040c040c040c000ffffc000ffffc000c000c000c000c0000000c0000000bfbfbfbfbfbfbfbfbfbf3f3fbfbf3f3fbfbf0000bfbf0000aaaaaaaaaaaaaaaaaaaaaaaaaa80aa80aaaaaaaaaa00aa00aaaaaaaa00000000
  | 3 => 0xeaeac0c0eaeac0c0eaeac0c0aaaa0000eaeaaaaaeaeaaaaaeaea0000eaea0000eaaac000eaaac000eaaaaaaaeaaaaaaad5d5d5d5d5d5d5d5d5d5d5d555555555d5d55555d5d55555d555d555d555d555d500d500d500d500cccccccccccccccccccc4444cccc4444c0c0c0c0c0c0c0c0c0c0c0c000000000c0c0c000c0c0c000
  | 4 => 0xffaaff00ffaaff00ffaac080ffaac080ffaa0000ffaa0000ff80ff80ff80ff80ff55ff55ff55ff55ff3fff3fff3fff3fff3fff00ff3fff00ff3f0000ff3f0000ff2aff2aff2aff2aff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0eaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaaeaeaeac0eaeaeac0eaeaea00eaeaea00
  | 5 => 0xffff8080ffff8080ffff5555ffff5555ffff555555555555ffff555500000000ffff3f3fffff3f3fffff0000ffff0000ffff0000c0c00000ffff000000000000ffeaffc0ffeaffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ff00ffc0ff00ffc0aa80ffc0aa80ffc00000ffc00000ffaaffaaffaaffaaffaaffaaff00ff00
  | 6 => 0xffffffffff00ff00ffffffffd500d500ffffffffc0c0c0c0ffffffffc0c00000ffffffffc000c000ffffffffaaaaaaaaffffffffaaaa0000ffffffff80808080ffffffff55555555ffffffff00ff00ffffffffff0000ffffffffffff00000000ffffff00ffffff00ffffc0c0ffffc0c0ffffc0c0ffff0000ffffaaaaffffaaaa
  | 7 => 0xffffffffffff0000ffffffffffc0ffc0ffffffffff2aff2a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa2007c153c113ae0010400805a2e3b0ee5688c64c95c4e38c34470943064763cc42eefff95fbdaf4c3004094756f0fd8e5688c64c95c4e38c34470943064763c577ff3fbf7eff5dcc24070146f5bcdf3777bfde7effdedfcc24670943bf8f57796ff7fbbbefff7ee88f24902dfdfdbd792977f9b3eb3b3e608b00902df1f9bc71297739b36a3b1c608b20902cf9b89c316ff73bbb6eff5cc88724802cfdbc9d3967f7fbbbefff7ec804040005f5fdbd755ff83eac3eec51dce537055a5d1c4f145688060c14c4418c242701420c04430b3777fdffef7bbfd510f12b15fbfbbcf2100004440000811510d12b10020200892777f9bbef7b3ec000200005f9f9bc7
  | 1 => 0xe1008c4449100a325384b19c3024362ca0000c0408100a221186818810a4320ce5688c64c95c4e3ad3c4f19c3064763ca0000c0408100a22118481881024320c61008044410008125386b19c20a02428e5688c64c95c4e38d344f09c3064763c61008044410008105304b09c2020242800000000000000021082810800800000fffffffffffffffdef7d7ef7ff7fffff5ffff3fbf7eff5ddee7b7e77efdbcdf31a97739b36a3b1c52c390e63cf1b89c3f77ffffffffffffcc34670947ffffffff77ffffffffffffcc34470947f7fffffe300fc557d113af0430430947a2e3f2ee768fc75fd5d7ef8c34470947a6e7f3eb2177f9f3eb3bbe4010400805f3fbbcf
  | 2 => 0x80000000000000230aa8f2a0080000008800000000000033cb98f6b80000000080000000000000230a88f2a000000000800000000000003348b8769008000000800000000000003348987690000000008800000000000013c398e6b800000005dff83eac3eec51dfe5bf67da5d1c4f10800000000000001340986690000000008000000000000003008862800000000f77ffffffffffffed3c6f19c7ffffffff77ffffffffffffed3c4f19c7f7fffffa2007c153c113ae2118481885a2e3b0ee5688c64c95c4e3ad3c6f19c30e4763c6508806441084c12d3c6f19c20e064386508806441084c12d3c4f19c20606438440880200108440282c0e10c20404430
  | 3 => 0xa8800c0408100a233dbf8feb90a4320ca8800c0408100a223db48dca9024320ced688c64c95c4e3af3eeffbe30e4763ca8000c0408100a2231ac8faa1024320ca8000c0408100a23358d87e91024320ced688c64c95c4e3af3cef7bc30e4763c1a97739b36a3b1c73cbb8f6bcf9b89c31a97739b36a3b1c72cb98f6bcf1b89c31a97739b36a3b1c73cb98f6bcf1b89c31a97739b36a3b1c53c398e6bcf1b89c3080000000000000134098669000000003bd110006a04250b3cffbf6b8a90f0273a9110002a0021033cbd8f6b8a10b00708800000000000033cbb8f6b8080000008800000000000022cb08d4a80000000080000000000000334a98f6b00000000
  | 4 => 0xe9008c4449100a33778db7fd3024362ca8000c0408100a23358f87e910a4320ca8000c0408100a22318c87a81024320c6900804441000813778fb7fd20a024287b97f3df77a3b9d57f3dbeffef3badebff7ffffffffffffdf74df6fd7f7fffffeb00fc557d113af1770db6fd7a2e3f2eaa007c153c113ae0310c86a85a2e3b0eed688c64c95c4e39f74df6fd3064763c6900804441000811770db6fd2020242848008000010000002600a44c20000420888c0218904212133fbbcf7be4c70a88ede88c64c95c4e3bffffffffb0e4763cede88c64c95c4e3afff6fddeb0e4763ce9808c4449100a337fbfbfffb0a4362ce9008c4449100a3377adbfff3024362c
  | 5 => 0xaa007c153c113ae231ae8faa5aae3b0eba977f9f3eb3bbe73dbd8febdf3fbbcf1a97739b36a3b1c72cb98f6bcf1b89c308800000000000022cb08d4a80000000ff7ffffffffffffef3ecffbe7f7fffffaa007c153c113ae231ac8faa5a2e3b0e080000000000000230a88f2a00000000080000000000000220a08d0a00000000e9808c4449100a337fbfbfffb0a4362c69808044410008137fbfbfffa0a0242869808044410008137fbdbfffa0202428690080444100081377adbfff20202428690080444100081273aebfbe20a02428280000040000080231ac8faa00202008ed688c64c95c4e3bf7cff7fd30e4763c6d08806441084c13f7cdf7fd20606438
  | 6 => 0x6d88806441084c13fffdffffa06064384c88802001084403bef9ef6fa04044304c88802001084403befbef6fa0c044304c88802001084402bef8ef6ea04044304c88802001084403bef9ef6fa0404430ede88c64c95c4e3afff6fddeb0e4763cec888c2409184e22bff4edceb064763c4c88802001084402bef2ed4ea0c044305e9ff3bb37abf5c7aef9ef6fef5bcdf3deffffbbbffff7eeaef2ed4effdfdff75dff83eac3eec51feef3fd5fa5d1c4f14c88802001084402aef0ed4ea0404430eb00fc557d113af377adbfff7a2e3f2eaa807c153c113ae33dbf8febdaae3b0eaa807c153c113ae23dbc8feada2e3b0eef68fc75fd5d7efaf3eeffbe7aee7f3e
  | 7 => 0xee88fc353d197ee2bffcefeefa6e7f3e6d88806441084c13ffffffffa0e06438ede88c64c95c4e3bfffdffffb064763c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe8bcfd756ddb5f9a212c878a78686f3e6f3abef56bdbde9a670db7dd3d686e3ddcae2fd505ca5294e31841df75690f5868288c7469584e9a000081083060663c9796738306839104e77d76d7cd1909437732d5636a998d8ac465b68499386577f0e5493ab47461ef98f24922d2d7d3d6f0e5493ab47461ef98f24922d2d7d3d690c5410a9424216598f24822c29791c290c5410a0420014588724822c21381c2f0a449322450418e80704102d05143561742028202208005ce537055851180c1000000000000000000000000000000000251208890a7a061598f1ab10f8e98810210208000838000410d12910d08080100410008902420611882082002869080
  | 1 => 0x68288c74f95c6eba1080810830e4763c68288c74f95c6eba1080810830e4763c68288c74f95c6eba1080810830e4763c68288c74f95c6eba1080810830e4763c08088444d90c2e301080800820a4342868288c7469584e9a000081083060663c0808844449080e10000080082020242800000000900420201080000000841000ffffffff6ffbdfdfef7fffffff7befff97d7738b06a39145ef7f7ef7cf1b89c397d7738b06a39145ef7f7ef7cf1b89c3ffbefff76fdbdf9ee77df7dffd796f7fffbefff76fdbdf9ee77df7dffd796f7fefbefff56fdbdf9a672db7df7d686f3fe8bcfd756ddb5f9a212c878a78686f3effbefff76fdbdf9ee77df7dffd796f7f
  | 2 => 0x1000890042060108008200286100000410008902420611882082002869080000100089004206010800820028610000000000090042020108000000084100000000000900420201080000000841000004100080020004108020820020280801742028202208005ce537055851180c10000000000000000000000000000000000000000000000000000000000000000ffbefff7ffdfffbef7fdf7dffdfd7f7fffbefff7ffdfffbef7fdf7dffdfd7f7fe8bcfd75fddf7fba31ac878a78ec7f3e68288c74f95c6eba1080810830e4763c68288c74f95c6eba1080810830e4763c68288c7469584e9a000081083060663c68288c7469584e9a000081083060663c
  | 3 => 0x68698c7cf97c6efb1882892832e6f6bc68288c74f95c6eba1080810830e4763c68298c7cf95c6efa1080892832e6763c68298c7cf95c6efa1080892832e6763c68288c74f95c6eba1080810830e4763c68288c74f95c6eba1080810830e4763c97d7738b96a7b165ffff7ef7cf9f99c397d7738b06a39145ef7f7ef7cf1b89c397d7738b96a7b165ffff7ef7cf9f99c397d7738b06a39145ef7f7ef7cf1b89c30712328102839000670d36d50d0808012351d02afa35ad6b1ce7be208a96f0a72351d02afa35ad6b1ce7be208a96f0a7004100089024206118820820028690800000000000000000000000000000000000010008900420601080082002861000
  | 4 => 0x6f3abef5fbdffeba778db7dd3dec7e3d6838bc75f9df7eba318c878838ec7e3c6838bc75f9df7eba318c878838ec7e3c0f1ab6c5db8fbe30778db6dd2dac3c299fdff7cf4fab9f55ef7ffeffef3badebffbefff76fdbdf9ee77df7dffd796f7fefbefff56fdbdf9a672db7df7d686f3fe8bcfd756ddb5f9a212c878a78686f3e6f3abef56bdbde9a670db7dd3d686e3d0f1ab6c54b8b9e10670db6dd2d282c290d0a96454b081e102600a44c2020242888cd2a9c956672753b9a497b66c79a8868698c7cf97c6efb1882892832e6f6bc68288c74f95c6eba1080810830e4763c68698c7cf97c6efb1882892832e6f6bc68298c7cf95c6efa1080892832e6763c
  | 5 => 0xe8bdfd7dfddf7ffa31ac8faa7aee7f3effffffffffffffffffffffffffffffffffffffff6ffbdfdfef7fffffff7beffffdaedf776f585f9ea670e54ef071677effbfffffffdffffef7fdffffffff7f7fe8bdfd7dfddf7ffa31ac8faa7aee7f3ee8addd7dfd5c7ffa30a08d2a72e6773ee8acdd756d585f9a2020850a7060673e6f7bbefdfbfffefb7f8fbffd3feefebd0f5bb6cddbafbe717f8fbefd2faebca90f1ab6c54b8b9e10670db6dd2d282c290f1bb6cddb8fbe70778dbefd2fae3c290819b44dd98f3e70318c8ea82aae3c280819b44dd98f3e70318c8ea82aae3c286f3abef5fbdffeba778db7dd3dec7e3d6f3abef56bdbde9a670db7dd3d686e3d
  | 6 => 0xffbefff76fdbdf9ee77df7dffd796f7fffbefff76fdbdf9ee77df7dffd796f7ffdefdf7fff7c7fffbef2ed6ef2f7f7fefdafdf7fff5c7ffeb6f0ed6ef2f7777efdaedf776f585f9ea670e54ef071677efdaedf77ff5c7fbeb6f0e54ef0f5777efdaedf77ff5c7fbeb6f0e54ef0f5777efdaedf77ff5c7fbeb6f0e54ef0f5777effffffff6ffbdfdfef7fffffff7beffffdefdf7fff7c7fffbef2ed6ef2f7f7feffeedff76f78df9fee73f55ff571e7fffdaedf776f585f9ea670e54ef071677eefbffffdffdffffa77adbfff7fee7f3fe8fdfd7dfdff7ffb39ae8faa7aeeffbee8bdfd7dfddf7ffa31ac8faa7aee7f3ee8bdfd7dfddf7ffa31ac8faa7aee7f3e
  | 7 => 0xfdbfff7fffdf7ffeb7fcefeefaff7f7effffffffffffffffffffffffffffffffffbefff76fdbdf9ee77df7dffd796f7f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x108400000008418000000420a000000210400000010818000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x68820000003440c000001820c000000c10500000060820000003040c000001420a000000a103000000508080000028400000001220a000000910300000020808000001040000000042140000002109
  | 2 => 0x88850000004441000000202140000010104000000708500000038424000001c210000000e106000000708280000038410000001c206000000e101000000688500000034420000001a20c000000d105
  | 3 => 0x40710200002030818000101840a000080c203000006888500000344410000011a20a000008d1030000024085000001204240000090210000004810700000240830000012041000000242140000012104
  | 4 => 0xc269018000601480c00011a2414000089120300004469028000223480c0001090414000084820800004241030000212081000010244140000812204000040810500002040810000101c414000080e206
  | 5 => 0x1a091050000d040810000681840c000340c2050001a061018000c1208180006090408000280d20500014069018000a0308140005018406000280420100014021000000a0088140005004406000240c203
  | 6 => 0x1c241040000e1208180007090408000381020a0001c081020000e028814000701440600038092050001c049018000e010804000700440a00038022030001a241050000d120820000689040c0003448204
  | 7 => 0x24061018001202880c0009008402000480420000024011018001112082800088904120004448204000220810500011040810000881c414000404820a00020241020000e24480c00070904140003848209
  | 8 => 0x286890500014234814000a11a406000504820a000282410300014048828000a01c40c000500e20500028071018001212082800090904120004848208000242410200012038828000901c408000480e203
  | 9 => 0x300910200018038810000b09041400058482090002c2410400016120818000b020414000580c2060002c061028001603080c000b00840200058042000002a2410500015120824000a8904100005448206
  | 10 => 0x12a061028009503080c004a80440a00254022030012206101800910108040048808400002340c2050011a0610180048008824000d0904080006811204000340810200019120810000c1a24080006048204
  | 11 => 0x1aa24105000d5120818006a820414003540220a001aa01103000d5008814006a8044060035048206001a804902800d402480c006a008402003444820a001a224104800d11208200068890408003441020a
  | 12 => 0xc01c051828600e028c0c300700c6060046448204002320610200119008810008c090408004600d2040022a2410500115008828008a090414004500d20a001b224102000d9040810006c8044080036048204
  | 13 => 0xc8900918506448038c28322401c606191200c3030c82c2418506115120c28306a890614183444830a0c0900918506048038c283024004614180584c3030c02c2418506012120c28300901c6141803848306
  | 14 => 0xd0900118506848008c18340a0906141a0404830a0d020071850680c244c0c340609060c1a030123030d018051818680c018c0c3402122600194504830a0c9a82418306454234c0c322601460619120d1308
  | 15 => 0xe024071820700e120c10346a8906141a2440e3030d1220618186891008c0c34241a26141a120d13080d0900918506848044c2834240206141a1200e30a0d0900718306848034c28342401a60c1a1200c306
  | 16 => 0xf0900718207848008c103c0c8906081e060483040f0222418207810120c103c0801c6081d460483040e9b02418207448040c103a0d0906081c464483040e1b224182070d1120c10380d0906081c04848304
  | 17 => 0x6c00a01181a64d0030c0d326800460699140063034c82803181a6410038c0cb88c804608590304c3032c22a01185160d5008c14b06a804606583444d3030f2322418207918120c103c240246081e12010304
  | 18 => 0x6c8042418336402048c0db20101460ad90080a3036c80403181b6402014c0db02880c606d8054483066c02a24181b6015018c0db008814606d8044023036c01203181b6009008c0db002814606d801406303
  | 19 => 0x6e8342418237418120c11ba08090608dd008483046e0342418236514120c29b22a004606d91201230a6c8900818536448008c29b224004606d90584830a6c8282418536410120c29b201122606d90084830a
  | 20 => 0x8e0342418247019120c1238068906091c034023048c8900818546448038c2a3224004615190584830a8c8042418546402038c2a302401c615181200230a8c02c2418546015120c2a3006890614dd46048304
  | 21 => 0xac81c24181d640c120c0eb201098607590084830aac80424181d60d1120c2ab068090615580444830aac01a24185474d8120c123a0d0906091d060483048e8182418247402120c123a0101c6091c36448304
  | 22 => 0x19d34448304ce9a02418267411120c133a080906099d03848304ce81a241826740c120c133a010906099c34448304ce01c241826700d120c133801090609590404830a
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 115 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 19 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 115 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 115 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 115 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 115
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
  | 3 => 2
  | 4 => 9
  | 5 => 273
  | 6 => 1383
  | 7 => 1169
  | 8 => 407
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe81400d2e3e2e9e1
  | 4, 0 => 0xef229ff9dde0213fae209c17ad74e50e974c522b8ad9593b8a4d6d1b3e2bf71711cb9db9
  | 5, 0 => 0x55f574ed5532140154dc1e9d5445014053df68484f0c25794dd635764c2f9ac94c2af8094b118cad452a2f7e4434d16342d5ea5b42844daa41cb8f5d41ab52fa3f42988a3ebd1c9339738342376467e0364f52813199cadc30ebbe7630b084082eeb2efd2e65763a2e30130a2d3562282bd463e1277951eb26e7aa692699180d26413bad252aef9f232db7cc2246ec6c21d3cb98209152dc1bef260919c1777a186d91e516cf0745152f304a146bf8b91466471113f6bb511178984b0dde81cd0cf65fa70bb808bb0772c2f3070978c806b49e3306a2824e05c2b78805ad6de80584cd330572337a053b268404aded3204563ae203f3e66f016999cd015b6932
  | 5, 1 => 0x81ffc1668100effd805525b57f653dac7f0808387e5051757e19dfb27d1d295d7cce23557bd897117acc227e7a9685697a8b929078ec3862788f09ff77b2974477946329776deb5776fa988d76c7060874d8366d7318e6617213a26c70672417704068ef70212e57701590a66f46faff6ec2474f6e7a8a4c6e6c59b16e67f0936d7292786d0d11386c13ab706c0473326b89d1116adf192d6a2c546d69423c1a68cd073668bed69b657d5fb0656f0de4655fe03664b1d3d0641026dc6393c0fa62b144576179cc0860de4d58605e7892605df6595f3668125eb060fd5e024d2a5ceb6e845aadbfc35a297f8b5a0751075991e5fd5936c3c958e8e793561a3627
  | 5, 2 => 0xb4c67d10b45f8696b2a1744ab27db9a9b24ffb63b1b0eab7b080078eafffde87afec80ffafb3b2e4ae31e63dad84c303a9ad6623a83870a5a7721c6ca61f286da60ccc74a42a88f0a41c5855a36c6430a2a31e3aa26533e5a257034a9eb56b0b9df673e19d5ec1bc9d01cf2e9ba574a59b516381984b61c698068e2197db25d596bae6bc95c0f15495b2c0b995205aa494b9642a940b57c49352086092ed65af927b0de6921685ae920ac84b909e30c48ebb20c58e7d8db98def94e58b1930af8af713878a4335218a0743b789bc92ef887329a28864f907881996e187ff35f9877839928755378d8675f1cf85ec1051857e42f1846c4f6c84273821820abe46
  | 5, 3 => 0xf5541968f0d39da4f03cf218f0396f99effdce7def05174aef04d139ee5ea88eee278e60eb2e37a4e76f7224e63a47bde614795ce4782003e3b89e92e329b238e312d5d9e2a0313fe093847bdd7030fadc6c6482dc347265dbd74402db5d98e6db3e2f15dab6255adaa7f4bfd9bdc8a3d8d9c383d62ee917d1ba440fd0554b3bd03aea53ced20b14ce47341acde16ec8cdcadac9cda38473cd9553d8cd4bedbbcd419561cca803c6cbe0df4fcb0a9ac2ca15c8dac7a0f206c74de2eac71b3225c7184186c6ff3103c4e9cd4bc46adbcfc3f6180ec3ebf95cc1c0a162c03bc053bf364ce7bd4918d9bb549abbb8b49b26b72a16ebb7223e1ab4e78ffbb4cccffd
  | 5, 4 => 0xffe49d0bff6caa2cfe319205fcc8402afc49039dfbf061dbfb939bc9fb02eb1ffb008564fa1b550ef9ec9f11f9b737bdf9a33481f9092b57f7e65454f71f2fddf7089bde
  | 6, 0 => 0xb70461c0b6724c20b3b7bb40b162e250ad2d9770a6e28ae0a1dcb4d0a02578109f29b7a09e7108f0919864b0909fcc708fd7ce608ab7e6008a8d3a308a36679088bbdb3088b593c0848f65408367bda0832ca6907e28cd207dbaaac06c9c0e006c67a7b06c4d441068f15d9067bf1ed0670b57b066284e00618dd6b06110c1905e3ff3b05884a780584cd33057b17f705769c980565ed6f053208310511771f050c5d9704f173cd04ae1057048db1090485d19c0432f4a403ea313303d7ed2c03c0f51003112545030dad5c02d7225802470668023525ad0214af570204ce0001fd427d01a30fcd016999cd010a591f008ae09f00778cf1007237c1001a4793
  | 6, 1 => 0x17a242111781b63c1779271717710e1a176830a316f5554f16e13e0d16ab7fce167dedc7166ee644164565d5162bab8b15f0866015b5f96f15b5cecc156be2b915491cc11530004414f8ad7514c00ffc14af67a01499310214824c0114764c2e1443ac82140b601d13dde00813abe65d138fcef6138cae92137b64ff1333586a1294fb9b1293ef5c128af9ab1281bc88122ea0f9121ad89c11f963ec11ea95231197cd66118ca543112e126011266c2b10d39a69105757de0fbd92f90f8821ee0f124bd70ecb68690ea5db7e0e7f76810e4cd5ea0dbc35bc0d1eea140cf5a0260ce7d4940ccf95c90cbe909e0c9ba5c50c7d41a20c29270d0bfec0fc0bda4645
  | 6, 2 => 0x220ff205220795bd2201d04721dd93f721a9ca0421a364e921548414214a03e2211c887120b5170b2063464e1fd51c681fbe98a41f374b2d1ee472d51e5362421e439f601e41771f1e4143941df55ab11dde6e481dc9aa391dc6cf1b1da7c58c1d92f8041cd73dfd1cd0063d1ccdd84a1ca706191c9961311c8ec1231c179a0a1bf6e3401be5dc9e1b712b4e1b68f7a01b57ff071b4817411b14fa661b13b3d81b03babc1af15e451ae0691b1adbfeda1aa2eb3b1a837ff51a825bfe1a490e2d1a4367d81a0fc9bf1964e79b1957fea3192d188418b30d0c1893c07e188943661835e97e182ed06f182168b5181a7e9817fe1da417f3e0fa17aa100a17a7c099
  | 6, 3 => 0x2dd4c7ff2dbf47782d42eac12d24226e2ce232042cbbe8032c91bdb82c06a4872bfb74702bf21df02bea34642b9eab312b78221e2b6a59012b33bc382b1c0b502b1566c12ac7cb302a5bb81929aff8d62985410129623a8029602201295808a82914b06328f29cfc28acff74286194e3284ef60f28317ba82807f70c27d2024127bd94ad27af4cd22788af3e277ff8bd275ead802746c34d273c635026f2db0226e7aa6926c9ba7d26c4c9f526702f56263b195d2622145925bbc2e4252e9af3252d85f7252d1f7f252aef9f251cbf04250c0fdb24f5884b24d15cde246acccc244b3b2e23e732ca23672d4d2363e6e8232db7cc2322bd7a22a4c949227e83a0
  | 6, 4 => 0x3939acf139165671390b0a0738e889f838982185388dada63886ecd6385d3aa2384fe9dc384c01983839e2ea382eac3738141ed037d9f6533743de2b36f9f6d136e521b236ad94e336876079365e78ce365a08f1364f424f363adf433601503335d36d27356196f63507406234f8502334cc3cdc34793cc9343f74963438898c3412427433fa97c833e7243133bc0423335f1fe7334a328f32e9984332ba177f32b9d01932ab9f7e3227def43227a199320af5aa31f7b6753199cadc31799654317084503163a69531224fc931224bd430d6badb30d434cc30c31dc130a43dfd306de35730002d972fec60e52fd5cce62f4ecd2e2f163dba2e2598ed2e1bd966
  | 6, 5 => 0x430d4fb942df1c1242c91cbb4276371342691bde4222adff421f8e9b4119d84d4108393940f9c518408e8ee3406e50d23ffa643f3fd0b7ae3faa70963f9606083f8d8afd3f8a36733f699b4f3f5e5fe53f5ae4373f417e653f1c30963ef9d7ad3eee90c33e71a8f83e19b3123de75b993d95cc693d8771543d7b1e3a3d6ced9f3d6297353d1dd1103cfbd4b73ced033c3cc117773c9ecdec3c7d60693c6ee8fd3c53c3973c3f839d3bfc91343bd1b0713b9808fc3b4c9e353af378813ae10bcd3acc62713a97fc0b3a92b27f3a8a39633a5787e13a4847993a36cad53a289a3a3a07f65a39f9823939ce00e239b9952b39b407883981e49a395331e3394e5fd2
  | 6, 6 => 0x4d6dbc8b4d5052384d4e42934d4d2b794d3efade4d3929c14d37cd8b4cfc5e2c4ce662254ccd30c84ca4ee624c25e58d4bfc2a964be093f24bc392f44b8449df4b4cd99f4b458f8f4b44cd9d4b3f3c714b309f324afec0844afce9324a3582ce499ee2604991b2d04933ab3f4931f8134890b0534851e43048259539482439bc48158e8b4794bf2a4763b71947225a87470dcf38470757a846c6e431467385f9465f989d4656282f4622678546160fde461131b545ccede945c0061e4599c94a4588b8d9454e1a4d454a1c7e4539cf1a44eb600544e8b35244cd95e744a23454442c676343fafb1243e42fba43c1410a43b0ee4b43518edc4349c1af43323188
  | 6, 7 => 0x5b270ce95b244a435b141d745ad6f8a85a872e395a346d3e5a036bb059d2c70f595d63ca5940c8815928070658fd980658f1300458e8805a58c907335790e4ee5769cede56dace0356aec7eb5696eea65680abd6563ad4af561a3627560f8d5d55ccdc4f55cc4b7c55a7729f5581b8f85524594354b4827554a81a1654a0f47454725f48540360e653be4b025320c5af5313b72d530919e552f5cc9f52c30216529cfe0e522bed2d5225faf7518ec46b5118f644510d3aca50fa5cb550fa137250e732ba50796abc506bd6854fa650034f7839194f596f2c4f53a1394ee1efd14eab43574e9c3f1c4e9522e24e8b47f14e20daf54d81fe7e4d80f1b94d7b3d2e
  | 6, 8 => 0x6566288a6547591b6517e615644a976c63d31aa263d289cf63c53d6463bfc6f463b6f70063a4c415637b27a6630bc1f7628b0f7b6284c287626f3f27626aaee76254178661d73b8761c026fa61a193486198894e618da30f6189c2ad6177a3ff6164799e615649036151dfe5608fd1a2604ce1e96033d96b5fb3dac65f5c440e5f4ccb155f389bde5f264fab5f06d2175ee220aa5ec03d5a5ea953285e9f580b5e29f4125e22846d5e09fdf15dd2e6225dcc435b5daa207a5d853d8c5d26c4db5cf386505cec61f45cd81b6a5cb7e6e25c8d4bb85c7f60dc5c70f4925c6614ae5c60c7055c26e5f75c150b695c0d09135bac33e55ba880db5b3e7e255b29d800
  | 6, 9 => 0x71ebad3071534fa071422dd270fe56ac70d7bcf970a27f3c70804753705ac66c7029be966fe3dfc86fc584726fb1239a6f9ec7a16f93e9446f6f37656f6ab7f16f631cf76f5c87566ef9f4c26e7a8a4c6e0b56fc6db662b16da6a7366d6605506d21f0cf6d215f9a6d13def76d0d11386cf34de56ce51d4a6cc67bad6cb8cac56caf63946c5ddd2f6c4b10ce6c1b24896bf6a6b46b5615286b173a226af7f51f6af2fc0b6a9934c56a82a0c66a5f665d6a45fa4e6a37862d69eabc5169bd389c69904ec968ee7b8668cb4c12686ea74367fe42d067d4f5eb67cda9a567b8600567ad398b679b99c3679064b066d7d98c66cd8ed766259c8665bc324a656af531
  | 6, 10 => 0x7deb60577dc8a6d97db0205d7d7c5c697d4b4a787d2d3e0f7d24c5b17cec171b7cea4e567ce8f2687cd0f6a67c7d0e5b7c39a6507ba10e607b63cd5d7acb342f7a91f1c77a91d22d7a77a4e57a7477607a61a6a97a4d400b7a478ce77a34866779cfeda379cbaaf679ac1535799f5aef78fe337278ec386278db4d897899e75d7865101178472ffa7840c3bd781f79f877d4d83177c90906778a818877823c71776deb57775fbabc774f0b9376af6844763e8d8775946a6e753e737e7532cf26751f141d750f082774f79c5d743c81997434662c73e660a17351027473393fe4731e18437309f9fc7308cacb72e6af1472787606726ceb3a724285237237be52
  | 6, 11 => 0x888a8c2a8887aba587ecef5987e85bb387e5fda187dd2c77879244c78757e4f086fbfb7f86c2923086aa5b5986a8fe7686655d77864898c885ec1051858be7f385648323852f8b53850c13b084fccbd184ee9b3684e5064e84a2270a847e245c846adaac8460a9108431ebdf84233c35840d64cb83debdb5835bede98319b69383173084830d067f83087e1b82ae7a20827f8530823f6c43823a89e3822ae4f381ac70f2817391988170b665815886b5811c55ab810f091e8101975d8078ce788073298d8070648f806894a58062a9d18037d1c9800d95d67fd4afbb7fae3c8d7efc9b907eb8b3ed7e84c3e97e621a587e5ecb2a7e4985257e3d1ed47e0265b6
  | 6, 12 => 0x9711e3cd96f423c696558ab09651a00c96043cc295c0f15495b06ace95a11e3e957647fd9553669b95504b7194dd5c579494684a942ccc14940b57c49401a28893fd272993ec780093c2239593acf7d193a72bc29377fe5e935cd40593233f739312a4ca92f6b09392d5c5f49295fde092162a1a920bdf6591f05d259191cf9c915f776190e8503e909e30c49083cd0e905de8448fcea6318ebc85f28e09e1b18d2b4a278d10dbb78d00ba648cfd88098ce2852a8c36466d8bfcf5648bcfffeb8b7cdaf38b78637d8b6e8f5d8b605ec28b4e05bf8b14b2b48abad90d8a8cd46d8a7d61d68a7cdea289f6bdc889dcff1e896ad46089544f9088cb3e4588ca5c31
  | 6, 13 => 0xa347ad48a3429e42a338194ea2bf1e17a27a7d85a26533e5a249459fa23bf487a1edb8d2a1e94bbba1e58eafa1835075a1394c60a12ccd8aa1084719a0a7b9c9a070063b9ffd34e99fb7890a9f1be6299f0c23479eea7c459ebc93fd9ebc60309e7d499a9e2c71a49def84cb9d9fc1e49d87c9559d8358159d0601129ce3ce709cd5d25c9cd20d909c807e609c14faa99be0cfca9bb726e49b7e755f9b7e4aae9b2230569b045d1e9afeb6709a27d66f9a04cfee99a6b2d199a2ba1999a242f4996e631398f7545698eee4af98ea94e598e4f7c498dc88b698742d38984b61c6983992019821765b97ed526697dd6a9a97b8f5459730a3f4972f5e3497234217
  | 6, 14 => 0xaffa4072afa91090af6ac8e2af335661aec9a908ae638f0fae580721ae49d4c5ae446b40ad490ed4ad37cbf7ad22247cacfb6612acd9ecd3aca7fb64ac7558f6ac672f18ac648accac1ef76fac05fc11abcd2a93ab6b02beab477651ab1febc2aaec8d1baac071b2aa8fcbe0a9b68f8da9b35859a9abca66a9a06ae6a987d5b3a90d81b3a8cdb1b2a8cda3b5a863163fa800d5e8a7f961d6a7ea6e57a7b1f1cda778fdeca6db0c65a6b55b00a67a6b8ba6600a7ba63fc380a5f798aba5da4240a59e83f5a513c960a5132af6a4e0dc78a4ddab7da4caea07a4c59692a47a98e4a47710f1a42fb134a42a88f0a38dea20a3880af1a3858088a359a274a34a2555
  | 6, 15 => 0xbc5dd5e5bbe5d2dabba98fb4bb59cc9dbad170fcba963445ba4dfc9cba2b72d1ba2535c2ba0230d8b9b0a100b98fc9aab98f03fab914857fb8f18471b8806b91b80ee8d4b7ff2e02b7cf9d9eb7a92442b73e50e0b7288317b6e710bab664d574b6470b56b642e892b6158587b5ea5a65b5cb24fbb594c0c3b571e646b5459445b52557e2b4b62492b3f89a22b3f0ec07b3ba9fb7b38b6fd3b37fd225b37d3f38b37b6d49b344015bb2c961dfb281aea8b2733a87b2451e77b24439c8b20f56dfb1e4791fb1c388bab1bdc6d3b14271c3b13a11feb1122aeeb0d13646b0ca3881b095657cb075d99fb0680632b0619431b04a643eb0436322b02356dcb0040ab0
  | 6, 16 => 0xc8106415c8086f2bc7398414c6bcc5edc6807002c6699f1ec6624d31c6458e13c63d06fec57c3b9cc5671452c4e162a4c4acb3a1c493e16fc4755aaac45ff16bc44f5e3ac43f1432c3d1161dc37c8ff2c35fc6e9c2d37414c2c54379c2bf141dc2ac2428c17022d4c125a8e6c1074fb3c0df6eccc06d1f49c05eab32c01bace5c00e9851bff7b4b8bff70ee1bfa90108bfa4fcf1bf851cbbbf5d456cbf5c8f46bf56daafbf36499dbf281902bf2414a2bec8ab00beb40912bea4405fbe9b2493be909eb1be8e0c86be8b9195be86b828be619001be2d0a07bde2e373bd9cedfdbd7ca741bd4918d9bd3f639dbd35f7c3bd2a3915bcf91dffbcb5bf73bc7835f3
  | 6, 17 => 0xd41c2dddd3dbe5b0d3ac0990d37d9e64d360fe5ad345b481d327f45fd318c6b1d30dbe75d2ea23c7d2b91630d28b3324d20c7ed1d165a6a3d0ff4274d0c64084d0580c24d03b87e8d02e5c0fd00ba291cff79d97cfb82ca0cf45b8cacf3559c0ce8e225cce8875e3ce7ff1c1ce57423fce39c6f3cda7a060cda38473cd6d7249cd68cf73cd112e95ccab0d1ecc9dbfb2cc98050fcc779ceecc3fab1acbf31129cbe921c6cbd58fddcb4c3c7ecb3fb0a5caf5738ecad7f953ca28ccd3ca0e5070c9fa96bec9ed2825c9ac9fd5c9801a6ec96dd689c95cf890c93f0ea8c92dd559c90a5a5dc8ecbda3c8e3444dc8aedde7c866a63ec8614d42c85db091c81422ea
  | 6, 18 => 0xdf8db058df8b1fe1df81e053df6dbd4bdf48aed1ded281d8dec37b8cdebd8057deb2a275de83cd5dde76736bde3ff11cddda14d2ddbfff36ddbfdee8ddb18b15dda35a7add894f9add01d948dcf82b4cdbd3b60adbc5856fdb97d395db75abf9db5f7243db389100db3264eddb243452db114309daffef09dae7611edaac701eda974596da07f996da0254eed99b2bbbd9882553d965fd28d936f6b3d9352666d92a4ed2d8f4a416d8d9c383d8833f47d80174b1d7a2db5ad775c00ad74a2582d6d284ead6915b84d62b493fd617ade8d60d8a9fd60af7e0d607eb06d5a04ff5d5393c63d503c795d4cbe4cdd48a67d5d4625c62d44690afd41ff6fcd41e9489
  | 6, 19 => 0xeb5d43d8eb4f133deb430deeeb05eb6deaa1d2dfea7e1bbfea77a8e1ea304e1eea2d922bea055118e9926d21e984f6c5e976c62ae934cff6e8dd1787e8cd0f8fe8b07cc9e8acd40ee89b0681e88966b9e8550053e82e1e0be715e980e6dc880ee655271ae643f11ee61192b6e60a4f22e5ebb07fe5470a8ae53f66cee4cd5488e450af03e4474697e41b7d16e40c4697e3e96c36e395710be37cdb26e3493e57e3426f21e32b4bf6e30dee2ce2c25bebe2524694e1e20acee1e1f57be1a98406e1a32602e14556abe1183d10e0f692dae0ec9760e0ddb5e0e0c4966ce0b036d4e0ac8fc5e09bf5b7e08dc51ce037eb79e031f58ee013c00cdfb4babddf9693f8
  | 6, 20 => 0xf7986d57f77f24f7f7778808f73ef436f72fb482f720a735f6bb31adf65adecdf649abfaf6377df0f5f88e7ef5f3bfedf5c3e8a3f553f352f54ca0fef526e2dbf4f1f94cf4df5ecff448aaebf43334a3f4308a41f4288a67f39f9dd0f38faed8f34eb4a3f3397831f3187246f30720c6f2fd00d0f2f6d362f2eab581f2c76f6ef2a55773f2887e8df277f829f2764e99f25f389cf1f243e7f193e49af10b4d18f10215d6f0fcc73df0ced1e1f0972e45efef6f22efad929cef7d64c0ef5046d6eea6b37eeea18315ee8aec79ee23cb82edcfd37dedc59bd9ed4f7dbaed253921ecdc2e0aecd71f36ec9c8993ec908882ec43e21eec3ad689ebf2e736ebc10256
  | 6, 21 => 0xfff56baaffddbac2ffc8b863ff7c2560ff487031ff064562fed5fa8cfebe2131fe8f0184fe44e050fdda5b84fdb44c6efdaf2143fd8451c4fd80a9f6fd10a581fcf1d8ecfcc34916fc980e89fc670003fc344e7cfbf65411fbf0b309fb410fa9fb3df601fb31dec8faa367b8fa8d6861fa43d1a0f9f8f329f9604992f9414e27f90ceaa0f84670b8f843c32df8019e2df7f77167f7e65454f7c20e37
  | 7, 0 => 0xb1cb1f30ab052d40a9bd25a0a6e28ae0a0712a809cba4f40993718c097f4255097e41aa08cd6b8308c04d1d0869cb9a082b9e3d081c4a8008198c990812e9d208028ac807aac2080749dc2006e0c14b06d6242306d1977a06a2824e0670b57b0636007b0631ce370620bd3c0618353a05df5b2805de5f9d05783e26056af0ba0544cdf605406a46050cdc2204d97c4904cfa8e504bbc43a04196d8603a7a7ad038f9f8903354fe402f75bd202f5fddb02db817802ba592d0273f8470229321f02246f880222bb2e021e804101d9484101cfac1201b60d15019b811a017b0e44015f4010012ae1990119280e00998ac3008ae09f00778cf1005c8a1200252651
  | 7, 1 => 0x1881ebc51880bbbc185ae1601844827c182077a417bc20f0177fd37d16ff52e4167ebc1d16708b82165680a215c55c5415b5f96f1596511a15962b02158f55171560397b1531d44e1524e29214c1c47914ac3834149a4ea1143162c81400572913b4922612839db91255565b122391de1183b7ed117721d6113d5194112b32e61103f6b010f31c5810e737ec109959ad107932a4103915951002d8c10ff105e10fd5de400fb19ba80f8eff910f78b0750f5e8c8c0ef87a470edabba70ed51c0e0e36e16f0e1930460dd0f89d0daeef0b0daec8f30dab71c50d4a6e390ce95ee50c7515ce0c68e9970c568d9e0c4acf6c0bb355150b8f09bc0b32fa2d0b214b3b
  | 7, 2 => 0x21cfe53d21cf548b21c3d9ad21701c68216837892161cccc20fb4f13204bfaf12016bee3200298561fe31a881fa9b9161f4574cb1f3171391f1122261ef732401ed7802a1ed2190f1e85d81f1e25b0711e0c97d61e05f07c1d7fe65b1d7eeec81d7ee5b01d64beba1d3094751d2b9a591d1a6fce1d14779f1d0d8e921ca711891c4987651c47a89d1c166f5f1c0dc0af1bfe9fb51b8f8cf31b8f4bc21b5aa7ce1b4100cf1b1cce701ac426e21aa326541a7eb0ff1a76b50e1a0a201f1a0397ba19e5040c19dee4d419b9c86819a21453198da03b1979c0cd196a4bff196926bf195af62419439fe719051c8118ff269618e0f11418da7e6718917f94188dce48
  | 7, 3 => 0x2e9119ab2e5b45682e19d2062e173d5e2dbf2a542da7fb5d2d63af442d3b930b2d0065ab2c6bcc602c06a9392bc4046a2bb7e6892b6462c62b4529312b12efdc2ac5b9242abf74ef2a71985b2a6115a229eaa81e29c9f84529b8806129645f4d28ebeb2e28d0b9a828c3c87b286453fd284a95c8283206ce283185772830297a2828853a27c92ef327c003a927bfaf0527872db92773e48627729f0a2734a49f269d048526563c32262b00a125f03b3f25a95f1225a71505259da4162582222e2579e95b2525ce5d2511132624599458242a74e0241c44452417ee2c23df2d012374eeb8234209dd233feebb23005ec522fac333227475ac225f9e292243adf0
  | 7, 4 => 0x38aaebca385cfcb1384956683837a200380de65737d9f653375c328c37554ace36fc90e836817d7636714abb3626291035ddd68935d43dfd359e4073354563363532e67c35017f8434c38519340e40b133fbf0ea33e7243133c9a9ca33a1989933787e35337098c03344a17a3328bb1e3325a21e3320dd60331102a832f6931b32c6243132b6afdd324b5796322e0dfa322dd4a83208116e31ca880231ba427b314d550b3118e8ce31177c4e3113a1c03107d3ae30fde5ef30ec4ec230c4a26f30c31dc130b9688530b4ed2630a43dfd308f3f3f3044b910303e507c303247ff302fc45b300c253e2fedd83d2f775b232f16dd022f04aef82ecdf0172ea07b22
  | 7, 5 => 0x43ed625843e44c0743d2110c43a00a7f43844783436d20fd4332318842e3fef742cf888942c006ca42af5ea8421f8e9b41e9f67e41cb8f5d4178af68417604ab41588a444147409d41325ee1412ed6ee411fbc4141163ed44103ace240f552d240e7773140a8dbb43f96f1e83ee60e733eb9b58d3ead82463e9d54ac3e51fe3b3e4848ff3e43cda03e147c943dea093f3dccbcab3dc1ee473dc00d163d6a19bf3d6993383d0ae1263d0a45743cb7623b3ca51e343c9f00ee3c6c62ee3c62a3793c4d33f53c11bc2c3bdade643ba453603b69ed973b4767533b3548a53b2a11f23b1437703b0f848b3ad63e373aca73853a36cad539bdc70f3982c63438f9f1d0
  | 7, 6 => 0x523c843952080b0b51ea8a5a51c690c8516a1a3c51031a8650fc017750e7afa050cb4eac50af841c507c5774506f7319503e3f22503561ab4ffbc7584ff6ca7d4fb213c74f5a6fd74ef8dc934ebdb7684e7faf9a4e3913c14dfa263f4dd5e7914d81fe7e4d7b070d4d4e1c7d4d4d2b794d10dd8a4d022a3b4cb3c0994cb2066f4ca53e9f4c7917654bb6a0f34af0969b4ae809a44ac694f44a9f809e4a6bdb9049a0cb714991b2d048d5cab5489f1dd048724d8e4860daab47d7b1bf4798997147730c864755ea98474f09db473a6d92471a06f246fd7da24684ec194608b57446052ef345b5059c459bc626458bc1a644cbf20444a33829443d772444306861
  | 7, 7 => 0x5f084a655e88f3ec5e2ba52c5e2810375e27e8d15e02f9755df820a75de9f00c5de42d3e5dc2b9535d9e8de65d93562c5d89a8245d8293f45d6c25365cfe853f5cce2cca5cb463d25caed4de5c5656585c4fc3245c47598c5c46243c5c2b685d5c150b695c0ea0ac5b8aab1a5b4c02ce5b3e7e255add230d5a9cf1fb5a757c235a7095f15a5f46385a55be6c5a531b4a5a3275515a1734ea59edbdc05922ec465874c9ef586155b15811929a57a8e21b5794d92c576dc5035710d06856c28bb955cc4b7c559b09525563e7bf54b6f3ff5477fb7354617bf9542a3bbc540b6d4653a92fe253701c435366c216531098e052fe543752fbe53b52f219fd524c86c0
  | 7, 8 => 0x6cdf737c6cc1acb76cb455396c89352b6bb6c94b6b0f083c6af18cf06acfe7bd6ac4e77d6a66fbe46a5f665d6a3760156a30d79d6a0b08e569a3ebe3699d812669904ec9697c5b60693b145f68b7980568a0e7c3687b523067e36ec267ad398b66e08ffe66c18c79668c788065f1537665af630c651e6c3b650e21d064c0352864bf4ef864b7656c63e93c58639a5bfb636447c96352291b632a33a4630f98c762fd541062bc2e5c62ba6559627d29de6245d47962340199622d530961bfce04619fa6aa613fa0c1611c27176107243760feacb060b6159e605c2bfe604fa935604d29c56031e1ba602bde886013f455600a8d6a5ff7d54a5fb4db715f76da1a
  | 7, 9 => 0x79816c007937019d78b98dbc78ac0d19789de8b6788b7c07787d4b6c7877a19e784f9992782b90ed7828153f77f056fd77c708b577b7b5067764361b76e6e41a76e30130768b2a2d7652f1b8761706b575c905bf75a1eeb7756bfef4753c1a05753b05447520f49f74cc570674c9c23c74653a047412504373a546dd7389c677735fe38773576a6b729a2d5c7286c63371c45d7b718803a1717699eb715adeae7154606c71541dde70fe56ac70e7aaeb700f44b26fdfba5c6fd08cae6fc727d96fc2e2136fc1e1686fa1e9c46f6ab7f16f0092436e66f0826e2595ea6e1d6ca06e076d496dee61c66dc5812b6d7bb37a6d0fd2216d05ba946cf34de56ce6220c
  | 7, 10 => 0x89b463c28960d4fb89484e7f89469bc488dd1cfe8820d24187f2185f87f0511687bdb16a8778745f875998dc8757e4f0873d6cca861d8340861b739b861a5c81860c2be68604fe93859f746a8594dd8485721f6a855f0af68546958085437c8085199a2284f3169584c87a3584adc4fa8374343383079e278302b3d682d329ba82a3767c8200dc4781ff291b80f16ac480d72d1580c250bd80b426948073565a803b18af7f8aa5797f4bd08e7f2cc9a57f21f4997eef988d7e66fa527e0700227d7c5c697d6d9a2b7d30ca3e7c7e1f537c5074e47c2583487c1ebfe47bac4d1a7b954d187ad6deab7a9eb29b7a91dacf7a822e5f7a7502867a1b9e8f79e70955
  | 7, 11 => 0x982c252897f5bbfe97af51b297992d9c976c8913974a5a3996d72ef99673641996305e10960e384b960b423c95f9142495d1758c95c0b75895a54c72955a7cc0954d6df6954c91e494fb892a94e23c7194da3a1b94b9642a949410e3947964ed9475b1e39374011a922a94d2920bb94f91d8814c91cac90e91b5b162914fbd7e90e0506490d4787b907594989062aeff903256f6901489958fb79e608fa7ff0b8f7bf8f38f5d1d708f4ddcde8f2f8aec8f0805b78ed2a9ba8eb02c8e8e902fad8e73c9388dc313158d81b37d8d78445d8cbb13f68bc5c1ec8b90331e8b6a2f168b34a47b8af91e358af32bff8a80d49f8a7a9db88a0743b789d2c2c289c7447a
  | 7, 12 => 0xa92cd7e4a927f774a8f2fe66a8e58ae2a8304dffa82101fba7f341b1a7742969a77276aca673d83ea6375980a61fe198a5ef21d7a5da4240a5d302cca5c07eeda5b24e52a553467da51841d6a4e0f46aa49090eca4234630a41f1cdca36665cda34fd1cea32d150fa32c9765a304b735a2c8d216a28a69a4a206207aa1e9ce2ea19f55e4a1987d1aa13bd84ba0a226f3a08f212da07a6a93a035eceba01c7cbc9fc8eb429f9abfdf9e7b41be9e6f30de9e4ff7719d29fdbe9d17c8749c926e6c9c807e609c5909559bd8f2ff9b361bce9b23fd209af3a5179a9221819a8d58029a56f3b59a56ee569a44d50799717aaf995d02aa994bb00d991a12f1984bb12c
  | 7, 13 => 0xb89da29bb87b6d95b75c797eb73c469db73b45f2b7331637b72f4b60b72bfc32b6cf96beb691c51ab67d5165b6498d71b6187b80b5cd0f4db5b94823b5842c6bb54b867bb521f2c3b4fd6111b4d92eb2b45f8696b3f13f05b399040ab35f22cfb341a868b32ed7b1b326ac41b31e736eb2affa4eb29ddba0b296357eb26c8bf7b24fb636b200e2beb1b80fbab0eb592fb0e12fb9b03b1c5fb02cebc4afa5f0dcaf958b96af78aea8af4bb559aeaa630bae619b76ae45eeb5addc392fadcd7a96ad7dbcd1acb391a9ac9b2b5dac77f2fbac613662ac3fe7ebac139c47abdb73c3abd72b04aaf7e2b6aab8de38aa73fbb9a9ed8289a9b0c0bba9ad6623a9892bd5
  | 7, 14 => 0xc8221efec7c72467c789b6fac775e74ec6cdff6dc6aa3104c69e7be3c63d06fec61a007dc60186c4c5f87b2fc5dd7becc5ba79d8c5b48db1c53cab0cc43bc065c42d8fcac35a0575c31bc820c2d37414c2680f2cc258ab27c25752e9c252406ac1fd94bec1f77d58c1ee6710c1e4e57cc182079fc16eae9ec157bd32c1438dfbc0b58cbbc0b32ea9c0aa5d7fc0315d7ec01ef34ac01bace5bf8fc338bf762f7ebf36499dbedd007bbeb94159be619001bdfcbc5bbdf619ddbde4fe5fbde2da8fbdd44e6ebd71486fbd4b5564bd2dda18bc0feb3abbe6e79bbbddb92cbb9c38d2bb11b308bb07baebbafa93bdba5f8b89b9e986b3b9e1b216b9cec865b93965f5
  | 7, 15 => 0xd93d3743d8ca65f1d884ba12d7bcf525d7b7ad4dd7b32c5bd798d1cad7899138d76504f7d685c6dfd5e58982d5ce1c6ed5443201d54287dbd503c795d4f1a8e7d4e67234d4cbe4cdd47f2a23d4610c5ed42f45fdd3cbe778d33f2676d336eda3d2f50777d2d200f6d2b65212d26feb21d2329e23d2195cf3d1b228ccd18402d9d11892ced0eea763d0aa9ba2d0a3061bd008a737cffdf92dcf73c5f6cf1ed114ced657fece8e225cce6e4f46ce25ac1acddd1641cd18a10accfdd4e0ccf347c4cce33ececcc52a17ccafb531cc7a28d9cc5e9a47cc2a050dcc04c92ecad9106dca5f00a4c9fab0bec9d44da5c96b61ccc92b194cc8e2cba9c8ce9c05c8a64c80
  | 7, 16 => 0xe83c0fdce8049f9ce8008769e7cac35ee7b68681e777d7ade7253829e71705cde6981d2be5e6f022e5752c6ce556f4c1e4cd5488e49a5b9be4966ad9e42ccbb0e414a759e3bffc27e3b9be23e2cdd5dbe283c095e2808961e278fb6ee27552aee26d9beee2692306e2358450e1d015a8e1855be4e0ce06f0e09bf5b7e07f22d5e038dc76e0202b00dfc515b6dfa83d6ddf7726f0dea6c80dde8251e9de6bb4fdde20e187ddfb54c4ddbfff36ddb18b15ddaadc85dda7d5d9dced4dafdc45d921dc4550fadc2439addc15be7adc14de50dc054a56dbd3b60adba656c0dba20923db47ae8ddb3264eddb281890da50817dda067d68d9f9fe92d9e8b399d974ead1
  | 7, 17 => 0xfbf061dbfb53ce19fa8aac1ffa840958fa0e5ac4f9f2d9eef9ac9fd4f93a5051f8dbc959f8037aa5f7f54a0af7dc1040f7aec61cf795dc08f7813a1af7717167f768559bf75dcfb9f75b3d8ef758c29df73ef436f723f022f68a8d0cf61649e1f60c94a5f5a8f601f5002a3df4b303e2f448aaebf42194dbf4211c37f3ed2e75f34eb4a3f2330a03f1dc1f40f183dea1f12a2545f0991095efd88bacefb3ab38ef488b4cef02ebdeee985603ed9b84aeecc83411ecc5cb2aec87d0bfec489e51ebf908a3ebb618eaeb4ce8dfeb406b8feb116ad0ea8af7dbea38b7b6ea258288ea0fa2cbe9661701e9430aa7e93efe78e935373ae8e7163ae8d13bb8e8764198
  | 7, 18 => 0xffc8b863ffc4915eff4da10aff0a3806fe9f4ee8fe8f0184fe395bbcfe0269f8fdf766befd676c26fd666b7bfd5ad674fd0c453afcdb0231fc3cb3e2fc2cf7f1fc049112
  | 8, 0 => 0x1c7f660e1c1160c61b9b06e31b54b30e1b36540e1ae554351ad3e37a19b15e6819728323196926bf194d07b418ed5c08189246be179ba5681773f9151703b38d16c885cc16b4e015169f5cd9167ebc1d167506e1159b56a61563d3161512820214f312d4147387c813b478a21342f02a128177ed11f546a611c9fc591106cdc7108a262d106602d20f970d4b0f52f7e70f1c517e0ecd7e060eb2ba8a0e0c26690dd0f89d0dbed9ef0db6ae630db3a33c0d4c5b2b0d2e3d660cda57470c0c577e0c041eab0ae68dfb0a5133e109efeca50970372308cb2a3507a3890607540f0806d33f740626d89105c078cc02c7e1c6019bcd0d01737d88011dc73700f26ece
  | 8, 1 => 0x3f6fb3563f643da43d9cd9ed3d88f5423ce7d84a3c79d3023c5cd0913b41294f3aefec363a9cdd1a395780d4392a121938f32a2037a1d1e4375c328c36cd5a4a35a8333934d1c21a34bd92e333e83ed833c0c900335a9b0e3357dd273354954533513a6032db8bcc3265f79931c32ec331701ec5315f0dca30a94148300c253e2ff1212a2f57be142f1583e82e7627092d6782ad2cf45da32c9d909e2aa950482a9cb8fe2a339e2929f7564d28a5bcb427a4a97826dddbc72616df21259565192547379b24c639ab24ba3ed6248349f2241a19e722f2b39022ccb64422b3913a21b4474220bd10b42085ba6f204508b51dbf2e791d42c60e1d0c61251c8d2d2f
  | 8, 2 => 0x63e020e46285b169620d6f8d619f6a456131850560f5b64260965ffb603fd0126001d5a75ebd6c475e4f53365e471a635bcd8fcd5b7badac5ab5abb15a910ab559428c4e57c4634855fdc57d55e7a0d65516b86d542b0a205400b90d53e9ff7853d9433553ad13b65370575c52b23514526f455b52377d075169512f5111b38450ba5f8b509f8ca34f85907a4f1d7d8f4f1c75a54ed13bb34dcff4e94d476b1d4cae6cf64c8d80f44b550f714a93910d4a3582ce4a258bc549dfd6194969bbff48be36e948a30f4847e56217467f515d455fb1d04541e848440fed9243ee7c4343cfd0224298d5fc412582f040b9cff8409e34a4400015073fd89f2f3fd242ec
  | 8, 3 => 0x83b31a7d836cb1a6834fe32881a2fbbd816c4ed8810644fc801c3ae37f82a65d7f1e4fa97ed5e67c7c3a52057b7c8fb07b4367897b3a17e67ac3e1087ac297f57ab727867a98c06579ff8fe979fc07f67985c09778ba6f2e788b7c07779b444e776a85b476e1ad9c76b73a4776374ac775a33707752fd4817414985b740279ad73f742fa739f2b3972f58c2c7278be20724ff73c71e3fb21712a2db97082196870227bd6700149d46ea16f056e52937b6d97aec66d16df326cb455396c96dad26c33a3606bf5ec266bf2d3266ba4e8a06afb3f026ad5427669904ec96986998d69821e2e690b8184679b211f6722ad006608c41364bb1a68644d15206438425e
  | 8, 4 => 0xb0bd8805b084e60eb0316723ae08364cabb1a6e8a906a98fa8dc75baa8aceb64a89dbdb6a86f1acca6ea9da8a61c3eeda5dd0329a5c07eeda5b35314a3dc3944a3bebdf8a38dea20a32c9765a1914246a184c90da07a6a939f9b20929f36c9de9deb9d439ddb52d89bca85189b0132a199d4553f991cda3d98440b2297de4ccf97b3be8396f519d996608734964fc4fc959b5dd2956af0e49549597394e23c7194dbd1b492bd460990dec3a290761323903af60b8e3ba49e8e3118c78df8b5e78d8425078d452c7b8c0b847c8b9a7c8c8b3625d8895dd9a188c8f86088c3fb85861b4d85861a5c8185cf5b4385b3ccb1857f377784613cd48402ce3783f3378c
  | 8, 5 => 0xed95a377ed2cb79eec663512ebf3dd49ebeba476eb7d2b56eb6b0ca8eace13c6e9b88a37e5685c65e50d18f3e3412cc1e27df1c3e27a972be1c02f6ee089d709e03fa7b4ded75498ddae2572dcf66048dab6ff36d77ae2dbd5f72ec6d4034cd6d3f12e28d35f5289d23eabb7d175aa0ed15e3226d118e234cdef810bcdc8ba32cd869532cb41d630cad8ea57ca1e5d15c9ad816cc98e47ffc92fe007c82a4e78c77d5d96c6457565c492f2f4c2d474bfc2157f87c08ae272c026c9e4bff7b4b8be620e8cbd95ab3dbc41653bbb70a784b9a45e1db981579cb7f96484b6498d71b5459445b51da5ecb5111350b4f2b450b3c7f7b0b35f0bd7b158ad0fb14a7c74
  | 8, 6 => 0xff89d50dff0a3806fee73185feceb7ccfe87aae0fe09dc14fcc25367fb25dc2ffb1f7172fab21684f8ec2452f8037aa5f6b22f67f6b00b97f63e7977f4c886ecf46969daf3c7c4c5f1de1c4af029aa86ee9a4055ee18b783eda65fba
  | 9, 0 => 0xf92dd199f8c4e5c0ee12c54dc708d5a6c0a94172bc1d1430b749d50ab40748eeb158ad0fa0e187959990e4098ff96af68f8b65ae8302b3d677cbd18269904ec95d017f514e31041e46d9577144efaef6448b58423ef2c9303d084ce7358f846f1957081117a485a0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x152a9
  | 4, 0 => 0xa954be024f854b94a6c5
  | 5, 0 => 0x7811d369b4a04ce864381512a9b4ab40fc6f8ac992894774c65721962a892ee092765c6f97c9e54ce4ac3e3cfb4d921247053121387019a9a40f34a1c9df2b23950dc5b4e1a614e9
  | 5, 1 => 0x1a049386f3711cde531a56d0a9b0947c249b97d7cde952d4952aee092cabc9455421c65437c88a8fc092d42492873b92a8454b98fa9b29a6a52dc2a1bda89b4a9f258e94e0482515
  | 5, 2 => 0x782adba929415538530915024c53fbcc909d7c53a50124a54a5e022d4512a9a2a535c11c43401a0ee262688e495a2c8a2ea2a26dce1309998f612883c1e070382a52ae8599be3735
  | 5, 3 => 0x4e26ca66e629f25ed037a7236940945534d02394ddc9259a5528c538445e670712710a9553252889c4a54a5f5d09920a65a4a1214c6e71a51371a331e4cc9c240ce48129cb40deaa
  | 5, 4 => 0xa6380ce511d4048e5ee17d0f1521366c60e053
  | 6, 0 => 0xa39d1285a23d386a541abf682335a9bea4376811d3636a1cd9d86637339a53665518269cae4b08c1323a99e8333329a8c911aad4de471abd0b4603704c68d323d0a146e845a93802
  | 6, 1 => 0x30b568ca63a4a1dc1309a6824135353e332f4e4be845a45bf534e7388a82cd809d59ab47b026c54470911cb49ab34d26c901b0d0049a5a84cb44709a748ef533354c2135aa2e5e33
  | 6, 2 => 0x97c58273e4a96ab5324e0dec036098cd34133322dc84901522189a1ba5535411b11dc74444a6970351ba2c6e1309a706ae92d26e7471691208eb809849de121b199f3472d1206af5
  | 6, 3 => 0x6c91dee47991bdbf5ab03a4dc13332746d47b004c6a6e4aa6a64b809cc2843509969b4bb77a6e6f41531906a13a3d11395c2d4de606609bdce65a1b348b436819692a9a09b912af3
  | 6, 4 => 0x23a70b49a0991ccc3309a55eaf74ac35be714ad81e086099b86aef69a6c25327794c6c489945ea4eca12488eda210f8b543331ba8e122496ab810244dc67139829a8c16a53f8b474
  | 6, 5 => 0x4a92292e445af934134e444272f1b11e64da7b5ac6833a3c5454354dd1c26b819848ec5d24508b49a40b412a48371686a6f1a8d46a95373de8274098d946eb090d53b2f1b91d28e7
  | 6, 6 => 0x7796a5e51238a86c355c13ca86668bb1c8f7778d826eb1aa6c2659094206ee95a8d42613828cdea6683b7c6af32d0086eef098d54c661b0d5ee358080938f7871861c6f1a51c2512
  | 6, 7 => 0x53269fe354a8d404f56c270b4474d0ce909b4d51cb49b380d424955ac19eb3a77b60e34b7a84c92f9430d404541b51e8e921a8d5c930244bc2636332e14c126c0d5e93f19d85e749
  | 6, 8 => 0x1b50df3414dc410c9509256907109126969da526da43548a68a86f51378a866434e86c484e3dd2a9d76244666f1a91ca8f94d21970331b0d68e361b1246c5a1a84a14b4980d6d835
  | 6, 9 => 0x531508f5569849726ea1256689d4da2c26a5693d22f083826d4c9b28d2dea132a96936331b808a80283ac426917ad1c254d381a5ee4802198a8662d1988351855a2aeef0934deaf5
  | 6, 10 => 0x7a968a95223a5425414ea2ccc1338a686b411b26e686e690d93a3619ce22e124d84c68029c049a4351b26a9236419b86d6509d05b29a1984c906f749b804f57a3492a364eb7aaeec
  | 6, 11 => 0x382e1c6471b1b8cd191aa9a84d21b275d8956b91d2a442051c685a370d4248b24519fa489c0d46c9a4d3b8b4741ad0826361a8088ef77a0ccdc9db022cdf471bb5ccc54098486e37
  | 6, 12 => 0x4d1bc265337c006a137b1513847099994a957a272c0661aa70cc131bd46b8a6778d86c367a169d89a23b6a8e95a39bde2546f04c91605aa70e65a3733dee477a3dd20356b84a84f3
  | 6, 13 => 0x2d2706c1224d49da6fb28d9e0139e4c9345aa3cbc261333049a6a64d00826951b0dd3449535927745b48d82cb54a8d8261309bde8e954ab7ce2131b515234d4951c254796d2d38be
  | 6, 14 => 0x7712266d02a22c6a549a559860276a5424340984c2633311b8929aa380a9270240d8e2121ab659c12240d5ee6eb4921ee9b998a5394ca3bd2ae179ea6c6e9a79a569cc0334110d5c
  | 6, 15 => 0x531992aef1a8092a350124068c509a55c83409bdc2636092d452125338e234619a5659591a9c0de1337a81b2d6243bc26a6320de8e364d848b466b1ccd1695774f490bb4a8da8e5a
  | 6, 16 => 0x242686b09198d4ccef85bdc6b5c2735892544d2997036a3b268af02a268b4e4099c1343323d653a9b1b00936137b9a4dc131a950266e2d1c28e9cb38d923284d9b4a8f73804ce048
  | 6, 17 => 0x685146666778d5ecef9a3d5ded3a43de80a67a3c1ee6e4e9bc8e704fd71a29a4da56a454762986a476dcf0cce44dce824d64d8fe04130911c26db6980824132404c8eef7791ccc36
  | 6, 18 => 0x984de8f57237824357604e50487b55268833734024a687bd1dc13ac26995464d3d46a9b4e152b4ef2a22eb2131b2d426f27684c26db1a29824541a848dc33098f29cee09d55a617
  | 6, 19 => 0x3c1867e9d791ac9036978d65ecca51c52a161aa68de5a7a99a5e47ad04eb0ec7a8486705a2504e85a7604c6c131a9bac5412a0d4266680b8e88361aa692b2c691188ed2a3968b4d1
  | 6, 20 => 0x5ad60de50098d4049d1b0d86c8ba0bc8266fa384ea06f783cc66121ab486af572168dc024d048c4347aa986a9d1a0d4b547448086c3609d096a3509bd1de9ba3ad404f42d51a5049
  | 6, 21 => 0x29a8e9aa99b934135f53426f498390e14309a98803719920910f24bc2b86fa512265427a848b49b7784c6a49
  | 7, 0 => 0x53afd7035569d020451a84d04b6568f09a0e151d032524d17d0cca4c8f4c88c43840100e60960489d308d8863d24aa17ca100838e8511a9d0aa345a1917402328916ebe1a84d2669
  | 7, 1 => 0x361440235349a532371820912101a9a52c3562a58ac645d1908a36042e42e692f84c269346170ac522b1a886743890d8a9026800ee28090f0846a4babd8a89340dd8a24288f17435
  | 7, 2 => 0x5b154265214a0848c5068cd760e43a7486474cad8d467032fc869a1a9050caf1bb11605119a1c02b909b10a25832ad0ee742b09104650980c10370e228660c20abd14c60e96ca29d
  | 7, 3 => 0x62274027163259263314ae9141d142b8444925914820801020c2c65ca355e470490d6c364311d58b0410050c8600a2c78366321d0e6e370143a8c171d46c3d0115d3a375dae97613
  | 7, 4 => 0x630d596554604d90b4572f17413009e970ad3a9148a11638d866c509a08d44930afc808e5eae5727a5d0d974bf5f04d741d3224cb6431904ce236088a50c691b178103d04ac0925c
  | 7, 5 => 0x1ea4d3a0e1ea186a8b0ba306c9a1a9c4d8ca07220666e43958123d09a6448774624cb40c00904927a292e46633289b12629072757eb42ab1c3a1f4e84ce8861404c680e518ccb464
  | 7, 6 => 0x5b3153a13248248ac60ea34dc21080b492b4439040240432ec6ab409adcc6471584d3a472e23cb8880707466a80484cf4b44b99066010eb14c65200b1d8e134989004215d8cd8c35
  | 7, 7 => 0xeaf10e6119ad8586c2b2283ab45c84d74bf3a0746eb95f0d8c87a1aa198e331b2eca2510e99174c762af50c3d3284c92135d1d0481109b10c6861b1a5729d4c0748e8a562743093
  | 7, 8 => 0x5e9a99499070cc6ab94131826970e8f01e450206578741a84d3c352b1941c0e5e924f4334c0a18c1809a30d435249a87a2822a197abc45a7402330ead8c8636225c20444e9918c5a
  | 7, 9 => 0x572fd8e9d071b4e2bd238198c332e9d06a0128a7492120e8cd120f318a0b608041a4c655620b58abb01a59740e4e9146cb83a1e8922b228d4e8a5362202686639d17a5c388f8b486
  | 7, 10 => 0x218cce2bb4d040ee961ba3cc6005c875763f2082426130b8d4865d5709066994311436ba3a029300109958c23c4ba30661d2a8284808098d48607099d18c451aa40827a1f114aa3e
  | 7, 11 => 0x4616932be14894823532ae518741b0258c09068446aa31d924b6bc3bafd1e635f8380c96372302649219957ec60e8cd04b9043148e691a8dd1e86069b82e092db198cbf3492478bc
  | 7, 12 => 0x480a06a4b4510424c537040a23d1f804a26b363142e5a5b8e86cc60003590816383d1071629d448240928c6ac538800aa40290d9883119ad856133d1dce28a0b96cd8611231c6235
  | 7, 13 => 0x19b18f4431aa688277052e4d8ca072d188c72484ccab43a24c8e091422866330998c1200340d81a332e0c104025f9046aba6211402644d0a092b60e0cd6c9345194203743a18e887
  | 7, 14 => 0x1b9b18c6c638cc9413198d58c552d258922c3603892b8268d478863ba7486864609c5482070245086098cc208a3724d32130715892b41b04c3a080983cd833098750c33042741c36
  | 7, 15 => 0x632ec0236000d026451b0dce8c7360d426744304c268648004b45a00974c8c6498d41249643198c13339e88a6c31a7c02c73d16d16494e900ee24349018e0904a192c9907105687a
  | 7, 16 => 0x4312512331a98c10174ea4c0063098888a130884d8c494110c1245159d134b91b0f88c284e98c260f461253ac6199d06c83610d55ab83d2d0c81d04a686a3508b29340160af5741d
  | 7, 17 => 0x4322d683323874022a20a0504335f820ea011407454c6099b8e8260b8cc665f1a8cc829d1a808929d3a24d68372284c0c103d209040f0998ce24463074dc49120d98490079d03a0f
  | 7, 18 => 0x9a5f819489d1a969189d268d42610099d18c36
  | 8, 0 => 0xc864221a1689c380b0a0301623008782214168e028300402c6e2f0d0201637058681a14048044a0a0a8e45a37008b43031008c4161d0e8202225008bc4625138e022311d8bc7225
  | 8, 1 => 0x1883442091389c222d168ec34390d070101a0082462381c068762003038400b0e0940c01140b428060c0944e11068345a3b068e0322f1c0044e23158444a14168647223128780a01
  | 8, 2 => 0x88842a15070c41c311882450280507838010e038620a03080343b0d09c5a010501834080580c1a1c068804a1a0c8340a20198802a0d168ac30270d09c1a080c0b44e380e0944a0d
  | 8, 3 => 0x138186e2f1d87846381c00462090f0dc0a20040ac0c281c08066390e8445e06058ec022d1889428190e878100b1d8345e0d1289c12060e0444215178240801158c4220b030341a25
  | 8, 4 => 0x30b410230d02c5a2f088b46225158746206040cc023716820341a088bc22310308c3a150e01876011682c3408188502201168dc461c18824162512850223b118380218070704a1c
  | 8, 5 => 0xd0b41c06030044609030440c0a188b41037140cc3a05158501201178ac42180e0201608088504639140642206070c4501115828463700818622d008840a011b804342d0f0bc4c2b
  | 8, 6 => 0x780206040742237040c46201140447601058186225178ec223b
  | 9, 0 => 0x60a05028060a018280c03028140a0602810060a0500c0603028281406
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_72 roots_72 6 s ws hint
  | 1 => checkCutEntry dom_230 roots_230 7 s ws hint
  | 2 => checkCutEntry dom_415 roots_415 5 s ws hint
  | 3 => checkCutEntry dom_543 roots_543 9 s ws hint
  | 4 => checkCutEntry dom_548 roots_548 10 s ws hint
  | 5 => checkCutEntry dom_651 roots_651 9 s ws hint
  | 6 => checkCutEntry dom_659 roots_659 8 s ws hint
  | 7 => checkCutEntry dom_683 roots_683 6 s ws hint
  | 8 => checkCutEntry dom_705 roots_705 7 s ws hint
  | 9 => checkCutEntry dom_711 roots_711 7 s ws hint
  | 10 => checkCutEntry dom_718 roots_718 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_723 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_72 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_415 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_543 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_548 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_651 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_659 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_683 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_705 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_711 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_718 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_723 == dom_723) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_723 goalM u ys) : RunD dom_723 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_723 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_120 : ∀ i, 120 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 147 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 147 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144)))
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 304 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120))) (range_split (range_split z6_144 (range_split z6_168 z6_192)) (range_split (range_split z6_216 z6_240) (range_split z6_264 z6_288))))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_120 : ∀ i, 120 ≤ i → i < 139 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 19 120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 139 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split z7_72 (range_split z7_96 z7_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 47 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 23 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 47 → Z 8 i = true := (range_split z8_0 z8_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 11 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 0 = true)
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
def RootG (s : Nat) := ((roots_723.map (· &&& dom_723)).sublists.all
  (rootCheck dom_723 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_723 roots_723 goal_723 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_723

theorem low_723 : Lower dom_723 roots_723 goal_723 11 := S_723.noCircuit

def target (x : Fin 6 → Bool) : Bool := (4557384528225637696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_723.testBit r.val = true →
    roots_723.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_723.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_723, Avail mask256 roots_723 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_723 hfan 0 roots_723 roots_723 rfl hsup0
  set out := (execN C.gates roots_723).getD C.output 0
  have hout : out &&& dom_723 = goal_723 &&& dom_723 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_723.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_723 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_723 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_723).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_723)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_723).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_723 &&& mask256 = dom_723 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_723 = goal_723 &&& dom_723 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_723, hd63, hout]
  have hncT : ¬ IsConst dom_723 goal_723 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_723 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_723 roots_723 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_723, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_723 roots_723 0 roots_723 from rfl) hwsD
  have hL := low_723 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126524__k11_aux

theorem PEqualNP.Outside.V_meta_126524__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557384528225637696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557384528225637696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126524__k11_aux.upper, PEqualNP.Outside.V_meta_126524__k11_aux.lower⟩
