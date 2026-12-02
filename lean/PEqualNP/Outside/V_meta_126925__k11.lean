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
namespace PEqualNP.Outside.V_meta_126925__k11_aux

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

def dom_104 : Nat := 0x5000500000000000
def goal_104 : Nat := 0x1000400000000000
def roots_104 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_104
def pairsG : List (Nat × Nat) := [(44, 60), (44, 46), (62, 46), (62, 60)]
def r1sG : List Nat := [0x2c, 0x2c, 0x3e, 0x3e]
def r2sG : List Nat := [0x3c, 0x2e, 0x2e, 0x3c]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3e3e3e2e2e2e, 0x3e3e3e3c3c3c]
def goalM : Nat := goal_104 &&& dom_104
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x91538ee4680013153f8a357b
  | 3, 0 => 0x91538ee48dfc388f68001315
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe2e4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa00000000000000100010000000000008000800000000000000500000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_104 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_104 == dom_104) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_104 goalM u ys) : RunD dom_104 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_104 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_104.map (· &&& dom_104)).sublists.all
  (rootCheck dom_104 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_104 roots_104 goal_104 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_104

theorem low_104 : Lower dom_104 roots_104 goal_104 4 := S_104.noCircuit

def dom_105 : Nat := 0x5000500050005000
def goal_105 : Nat := 0x1000400010005000
def roots_105 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_105 : Lower dom_105 roots_105 goal_105 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500000000000, 12, 44)] (by decide +kernel) (by decide +kernel) low_104

def dom_106 : Nat := 0x5000500050005000
def goal_106 : Nat := 0x1000400010005000
def roots_106 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_106
def pairsG : List (Nat × Nat) := [(44, 60), (44, 46), (30, 28), (30, 14), (62, 46), (62, 60), (44, 12), (44, 14), (44, 28), (30, 46), (30, 60), (30, 12), (62, 14), (62, 28), (62, 12)]
def r1sG : List Nat := [0x2c, 0x2c, 0x1e, 0x1e, 0x3e, 0x3e, 0x2c, 0x2c, 0x2c, 0x1e, 0x1e, 0x1e, 0x3e, 0x3e, 0x3e]
def r2sG : List Nat := [0x3c, 0x2e, 0x1c, 0xe, 0x2e, 0x3c, 0xc, 0xe, 0x1c, 0x2e, 0x3c, 0xc, 0xe, 0x1c, 0xc]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x1e1e1e0c0c0c, 0x2c2c2c0c0c0c, 0x3e3e3e0c0c0c]
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfb95e858ef37d2617741b2bd2e701cc902768ed3
  | 4, 0 => 0xae82a9d88e6f442a762ef16a3f648d9439b785ee
  | 5, 0 => 0xae82a9d8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x98339203641376236213
  | 4, 0 => 0x9643495404986449642409623
  | 5, 0 => 0x9643
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x28002800000000005000400050004000a00020000000000140000001400000020002800200028004000400040004000800000008000000040004000400040008000800000000000000500000005000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x38f9fe3ce3e7f8f3ffffe3cfc78070c0e181c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x319b7bf08429496d6d129a0001b594210dada
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 10 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 0 = true)
def wireS (i : Nat) := if i < 10 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 10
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
  | 2, 0 => 0x88b4f48e
  | 3, 0 => 0xdb60f4c2d88dd68db36400beae82a9d88d2c04e47aee0e0e62e09487
  | 4, 0 => 0xae82a9d85c18c56e282f24a8260f977619da13420b955937
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x2
  | 3, 0 => 0x27e
  | 4, 0 => 0x400
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_104 roots_104 4 s ws hint
  | 1 => checkCutEntry dom_105 roots_105 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_104 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_106 == dom_106) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_106 goalM u ys) : RunD dom_106 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_106.map (· &&& dom_106)).sublists.all
  (rootCheck dom_106 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_106 roots_106 goal_106 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_106

theorem low_106 : Lower dom_106 roots_106 goal_106 6 := S_106.noCircuit

def dom_126 : Nat := 0x5500550055005500
def goal_126 : Nat := 0x1100400011005000
def roots_126 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000, 8, 12)] (by decide +kernel) (by decide +kernel) low_106

def dom_136 : Nat := 0x55005500
def goal_136 : Nat := 0x11005000
def roots_136 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_136
def pairsG : List (Nat × Nat) := [(10, 14), (8, 12), (8, 24), (26, 24), (30, 28), (30, 14), (8, 28), (8, 14), (26, 28), (26, 14), (10, 24), (10, 12), (30, 12), (30, 24), (10, 28), (26, 12)]
def r1sG : List Nat := [0xa, 0x8, 0x8, 0x1a, 0x1e, 0x1e, 0x8, 0x8, 0x1a, 0x1a, 0xa, 0xa, 0x1e, 0x1e, 0xa, 0x1a]
def r2sG : List Nat := [0xe, 0xc, 0x18, 0x18, 0x1c, 0xe, 0x1c, 0xe, 0x1c, 0xe, 0x18, 0xc, 0xc, 0x18, 0x1c, 0xc]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1e1e1e0c0c0c, 0x1e1e1e0e0e0e, 0x1a1a1a181818]
def goalM : Nat := goal_136 &&& dom_136
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe916f6c9a0d8bf8e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000140014002200220011001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb3383030ff3900c6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x655cdbf302a1fd5e
  | _ => 0
def HintB : Nat → Nat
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_136 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_136 goalM u ys) : RunD dom_136 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_136 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_136.map (· &&& dom_136)).sublists.all
  (rootCheck dom_136 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_136 roots_136 goal_136 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_136

theorem low_136 : Lower dom_136 roots_136 goal_136 4 := S_136.noCircuit

def dom_139 : Nat := 0x5500550000000000
def goal_139 : Nat := 0x1100400000000000
def roots_139 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_139 : Lower dom_139 roots_139 goal_139 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500000000000, 42, 46)] (by decide +kernel) (by decide +kernel) low_104

def dom_297 : Nat := 0xaa00aa00
def goal_297 : Nat := 0x22000a00
def roots_297 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_297
def pairsG : List (Nat × Nat) := [(13, 29), (27, 11), (13, 9), (15, 11), (31, 29), (27, 25), (13, 25), (27, 29), (15, 29), (13, 11), (27, 9), (31, 25), (31, 11), (15, 9), (15, 25), (31, 9)]
def r1sG : List Nat := [0xd, 0x1b, 0xd, 0xf, 0x1f, 0x1b, 0xd, 0x1b, 0xf, 0xd, 0x1b, 0x1f, 0x1f, 0xf, 0xf, 0x1f]
def r2sG : List Nat := [0x1d, 0xb, 0x9, 0xb, 0x1d, 0x19, 0x19, 0x1d, 0x1d, 0xb, 0x9, 0x19, 0xb, 0x9, 0x19, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xd0d0d090909, 0xf0f0f090909, 0x1b1b1b090909]
def goalM : Nat := goal_297 &&& dom_297
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd952829a8f86ed778bb2236c631ae481606bc7174f807ad6
  | 4, 0 => 0x606bc717
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3567f43b01ea8f587a13
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00a000aa000000a000a0008800880088000000220022000a000a000000aa00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffff9cb2fb5dfdba9cb2024504a2634d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49f149f10191120a0000edf5fe6eb60e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_297 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_297 goalM u ys) : RunD dom_297 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_297 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_297.map (· &&& dom_297)).sublists.all
  (rootCheck dom_297 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_297 roots_297 goal_297 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_297

theorem low_297 : Lower dom_297 roots_297 goal_297 5 := S_297.noCircuit

def dom_298 : Nat := 0xaa00aa00aa00aa00
def goal_298 : Nat := 0x22002a0022000a00
def roots_298 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_298 : Lower dom_298 roots_298 goal_298 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa0000000000, 13, 45)] (by decide +kernel) (by decide +kernel) low_297

def dom_342 : Nat := 0x300000003000
def goal_342 : Nat := 0x200000001000
def roots_342 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_342
def pairsG : List (Nat × Nat) := [(44, 45), (13, 45), (13, 12), (44, 12)]
def r1sG : List Nat := [0x2c, 0xd, 0xd, 0x2c]
def r2sG : List Nat := [0x2d, 0x2d, 0xc, 0xc]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xd0d0d0c0c0c, 0x2c2c2c0c0c0c]
def goalM : Nat := goal_342 &&& dom_342
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xef69cbe1bc04137e8b781f39
  | 3, 0 => 0xef69cbe1bc04137e77ce9751
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe234b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000020000000200040000000400000000003000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_342 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_342 == dom_342) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_342 goalM u ys) : RunD dom_342 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_342 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_342.map (· &&& dom_342)).sublists.all
  (rootCheck dom_342 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_342 roots_342 goal_342 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_342

theorem low_342 : Lower dom_342 roots_342 goal_342 4 := S_342.noCircuit

def dom_370 : Nat := 0x330000003300
def goal_370 : Nat := 0x220000001200
def roots_370 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_370 : Lower dom_370 roots_370 goal_370 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300000003000, 8, 12)] (by decide +kernel) (by decide +kernel) low_342

def dom_373 : Nat := 0x3300
def goal_373 : Nat := 0x1200
def roots_373 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_373
def pairsG : List (Nat × Nat) := [(8, 12), (8, 9), (13, 12), (13, 9)]
def r1sG : List Nat := [0x8, 0x8, 0xd, 0xd]
def r2sG : List Nat := [0xc, 0x9, 0xc, 0x9]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xd0d0d090909, 0xd0d0d0c0c0c]
def goalM : Nat := goal_373 &&& dom_373
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa6a111d739a4cdc42c2f73ab
  | 3, 0 => 0xa9b465a0a6a111d72c2f73ab
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8242e2
  | 3, 0 => 0x383208e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0022004400300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 14 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_373 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_373 == dom_373) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_373 goalM u ys) : RunD dom_373 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_373 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_373.map (· &&& dom_373)).sublists.all
  (rootCheck dom_373 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_373 roots_373 goal_373 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_373

theorem low_373 : Lower dom_373 roots_373 goal_373 4 := S_373.noCircuit

def dom_374 : Nat := 0x330000003300
def goal_374 : Nat := 0x220000001200
def roots_374 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_374
def pairsG : List (Nat × Nat) := [(44, 45), (8, 12), (13, 45), (8, 9), (40, 41), (13, 12), (13, 9), (44, 12), (8, 41), (40, 45), (40, 12), (44, 41), (13, 41), (40, 9), (8, 45), (44, 9)]
def r1sG : List Nat := [0x2c, 0x8, 0xd, 0x8, 0x28, 0xd, 0xd, 0x2c, 0x8, 0x28, 0x28, 0x2c, 0xd, 0x28, 0x8, 0x2c]
def r2sG : List Nat := [0x2d, 0xc, 0x2d, 0x9, 0x29, 0xc, 0x9, 0xc, 0x29, 0x2d, 0xc, 0x29, 0x29, 0x9, 0x2d, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xd0d0d090909, 0xd0d0d0c0c0c, 0x2c2c2c0c0c0c]
def goalM : Nat := goal_374 &&& dom_374
def NN : Nat → Nat
  | 3 => 11
  | 4 => 22
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe034b335d997af3692442f25844372af7d9d8fa962ec9716559761c84177c9573440862f0c2219670986b281
  | 4, 0 => 0xdceedb1ed63a398acf805f87cd6ddc4daf012c3eae2983eea98922bba7a5c63899b2cbee8369a57b80e5fd0373e20e8b6fbc6d7c6212c9e25f8f216a497f64f1427b32e439a90e242463dad123774a912124574b030cff38
  | 5, 0 => 0xcd18845197cf6f6b427b32e42124574b114e007e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 24
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x29223049ea373545403d473034e23001e72028e2301c833000e2273541403dc73
  | 4, 0 => 0x734e64939a747354649b9474728e447354847358a404dc73038e43839a74735474839aa46a8e348b9aa4039a73034e33
  | 4, 1 => 0x7352749394446ad4747354046a9234035673
  | 5, 0 => 0x735494939aa4735474039a73039aa3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc0000000c0330000000000c0000000c00300000002000c000000000022000000220080000000800130000001300440000004401000000010000c0000004c003000000030000000000cc0000000003000000000004c0000000001100
  | 1 => 0xcc000000c00330000002200cc000000800330000001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xef9bae9198e598e5888110641064ef9bef9b8881671a671a516e1064410a410a
  | 1 => 0xbef5bef5bef5ef9b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfb5d5b1546a742054205fb5d4205bdfa04a204a2bdfab958a4ea04a2a4ea04a2
  | 1 => 0x5fb7fb5d5b155fb7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8d018805300a201001244040048101000284040006101000084080002101000084000000002000000040000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 20 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 0 = true)
def wireS (i : Nat) := if i < 20 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 20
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
  | 2 => 4
  | 3 => 16
  | 4 => 37
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x62ec9716531640493440862f246a2f62
  | 3, 0 => 0xf336a86bec944e0deab46aafe2ea5da4bcc34987ae2983ee9e532d216212c9e25f8f216a554c3fc6523c73154fb8ca9d43fb71cf2124574b114e007e030cff38
  | 4, 0 => 0xf5b4cf28f336a86bd8bde202d59c22aacf514bdccd188451bf7af50fb8ec4740ab6fd35ca9a71aa3a8ec2ae4a6de64869f76b8309e532d219b997c8f99d0c3d69915d41797cf6f6b90e6195f79b8175872677966629122995adf627c5a1db0f454c39f59523c73154fb8ca9d44ed488c38dfe6c22e4ef5d32dbdb97b24d49c0e1e789f06114e007e0e06f6e80b834e70058b25f5
  | 5, 0 => 0xf5b4cf281e789f06
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x3b5a
  | 3, 0 => 0x7335538333965415
  | 4, 0 => 0x2222300035300002020252205000230201005
  | 5, 0 => 0x20
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_342 roots_342 4 s ws hint
  | 1 => checkCutEntry dom_370 roots_370 5 s ws hint
  | 2 => checkCutEntry dom_373 roots_373 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_374 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_342 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_370 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_373 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_374 goalM u ys) : RunD dom_374 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_374 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 22 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_374.map (· &&& dom_374)).sublists.all
  (rootCheck dom_374 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_374 roots_374 goal_374 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_374

theorem low_374 : Lower dom_374 roots_374 goal_374 6 := S_374.noCircuit

def dom_375 : Nat := 0x3300330033003300
def goal_375 : Nat := 0x3300220033001200
def roots_375 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_375 : Lower dom_375 roots_375 goal_375 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300000033000000, 8, 24)] (by decide +kernel) (by decide +kernel) low_374

def dom_379 : Nat := 0x33003300
def goal_379 : Nat := 0x33001200
def roots_379 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_379 : Lower dom_379 roots_379 goal_379 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33000000, 8, 24)] (by decide +kernel) (by decide +kernel) low_373

def dom_455 : Nat := 0xcc00
def goal_455 : Nat := 0x4800
def roots_455 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_455
def pairsG : List (Nat × Nat) := [(10, 14), (10, 11), (15, 11), (15, 14)]
def r1sG : List Nat := [0xa, 0xa, 0xf, 0xf]
def r2sG : List Nat := [0xe, 0xb, 0xb, 0xe]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xf0f0f0b0b0b, 0xf0f0f0e0e0e]
def goalM : Nat := goal_455 &&& dom_455
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb8ddcaec329c830e1bdd2faa
  | 3, 0 => 0xb8ddcaec329c830e1b66368a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe220b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000880044000c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_455 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_455 == dom_455) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_455 goalM u ys) : RunD dom_455 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_455 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_455.map (· &&& dom_455)).sublists.all
  (rootCheck dom_455 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_455 roots_455 goal_455 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_455

theorem low_455 : Lower dom_455 roots_455 goal_455 4 := S_455.noCircuit

def dom_458 : Nat := 0xcc0000000000
def goal_458 : Nat := 0x480000000000
def roots_458 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0]
namespace S_458
def pairsG : List (Nat × Nat) := [(42, 46), (42, 43), (47, 43), (47, 46)]
def r1sG : List Nat := [0x2a, 0x2a, 0x2f, 0x2f]
def r2sG : List Nat := [0x2e, 0x2b, 0x2b, 0x2e]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2f2f2f2b2b2b, 0x2f2f2f2e2e2e]
def goalM : Nat := goal_458 &&& dom_458
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf54ef5c055b366ec1d489483
  | 3, 0 => 0xb67c908855b366ec1d489483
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
  | 0 => 0xc000000000008800000000004400000000000c0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_458 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_458 == dom_458) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_458 goalM u ys) : RunD dom_458 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_458 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_458.map (· &&& dom_458)).sublists.all
  (rootCheck dom_458 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_458 roots_458 goal_458 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_458

theorem low_458 : Lower dom_458 roots_458 goal_458 4 := S_458.noCircuit

def dom_459 : Nat := 0xcc000000cc00
def goal_459 : Nat := 0x480000004800
def roots_459 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_459
def pairsG : List (Nat × Nat) := [(10, 14), (42, 46), (10, 11), (42, 43), (47, 43), (47, 46), (15, 11), (15, 14), (10, 46), (10, 43), (42, 14), (15, 43), (42, 11), (15, 46), (47, 14), (47, 11)]
def r1sG : List Nat := [0xa, 0x2a, 0xa, 0x2a, 0x2f, 0x2f, 0xf, 0xf, 0xa, 0xa, 0x2a, 0xf, 0x2a, 0xf, 0x2f, 0x2f]
def r2sG : List Nat := [0xe, 0x2e, 0xb, 0x2b, 0x2b, 0x2e, 0xb, 0xe, 0x2e, 0x2b, 0xe, 0x2b, 0xb, 0x2e, 0xe, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xf0f0f0b0b0b, 0x2f2f2f0b0b0b, 0xf0f0f0e0e0e]
def goalM : Nat := goal_459 &&& dom_459
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd832ea0c
  | 3, 0 => 0xbf38c1d405c15a15
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x20b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000c0008800000088004400000044000c0000000c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe8f0e8f0170f170f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x65a39a5c65a39a5c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
  | 2, 0 => 0xafc8ff1e
  | 3, 0 => 0xafc8ff1e103775aa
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
  | 0 => checkCutEntry dom_455 roots_455 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_459 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_455 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_459 == dom_459) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_459 goalM u ys) : RunD dom_459 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_459 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_459.map (· &&& dom_459)).sublists.all
  (rootCheck dom_459 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_459 roots_459 goal_459 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_459

theorem low_459 : Lower dom_459 roots_459 goal_459 4 := S_459.noCircuit

def dom_460 : Nat := 0xcc00cc00cc00cc00
def goal_460 : Nat := 0x480000004800
def roots_460 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_460 : Lower dom_460 roots_460 goal_460 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc000000, 11, 27)] (by decide +kernel) (by decide +kernel) low_459

def dom_463 : Nat := 0xcc00cc00
def goal_463 : Nat := 0x4800
def roots_463 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_463 : Lower dom_463 roots_463 goal_463 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000, 11, 27)] (by decide +kernel) (by decide +kernel) low_455

def dom_466 : Nat := 0xcc00cc0000000000
def goal_466 : Nat := 0x480000000000
def roots_466 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_466 : Lower dom_466 roots_466 goal_466 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00000000000000, 43, 59)] (by decide +kernel) (by decide +kernel) low_458

def dom_502 : Nat := 0xf000f00
def goal_502 : Nat := 0x3000a00
def roots_502 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_502
def pairsG : List (Nat × Nat) := [(10, 11), (8, 24), (8, 9), (27, 11), (26, 24), (27, 25), (8, 25), (8, 11), (10, 9), (26, 11), (10, 24), (26, 25), (27, 24), (27, 9), (10, 25), (26, 9)]
def r1sG : List Nat := [0xa, 0x8, 0x8, 0x1b, 0x1a, 0x1b, 0x8, 0x8, 0xa, 0x1a, 0xa, 0x1a, 0x1b, 0x1b, 0xa, 0x1a]
def r2sG : List Nat := [0xb, 0x18, 0x9, 0xb, 0x18, 0x19, 0x19, 0xb, 0x9, 0xb, 0x18, 0x19, 0x18, 0x9, 0x19, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1b1b1b090909, 0x1b1b1b0b0b0b, 0x1a1a1a181818]
def goalM : Nat := goal_502 &&& dom_502
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd96d8bcf808ff553
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000c000c00a000a005000500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xba38ff393028cfd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5c720289ebed1412
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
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

def dom_506 : Nat := 0xf000f000f000f00
def goal_506 : Nat := 0x3000a0003000a00
def roots_506 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_506
def pairsG : List (Nat × Nat) := [(10, 11), (42, 43), (8, 24), (40, 56), (8, 9), (40, 41), (27, 11), (26, 24), (58, 56), (59, 57), (59, 43), (27, 25), (40, 43), (8, 25), (40, 57), (8, 56), (8, 11), (10, 43), (8, 41), (10, 9), (42, 41), (26, 11), (26, 56), (42, 11), (10, 24), (42, 56), (40, 24), (58, 43), (26, 25), (58, 57), (27, 43), (40, 9), (27, 57), (59, 41), (27, 24), (27, 9), (59, 11), (59, 56), (58, 24), (59, 25), (8, 57), (8, 43), (10, 41), (40, 25), (10, 56), (26, 57), (10, 25), (42, 57), (40, 11), (26, 43), (42, 9), (26, 9), (58, 41), (27, 56), (42, 24), (27, 41), (58, 11), (58, 25), (59, 9), (59, 24), (10, 57), (26, 41), (42, 25), (58, 9)]
def r1sG : List Nat := [0xa, 0x2a, 0x8, 0x28, 0x8, 0x28, 0x1b, 0x1a, 0x3a, 0x3b, 0x3b, 0x1b, 0x28, 0x8, 0x28, 0x8, 0x8, 0xa, 0x8, 0xa, 0x2a, 0x1a, 0x1a, 0x2a, 0xa, 0x2a, 0x28, 0x3a, 0x1a, 0x3a, 0x1b, 0x28, 0x1b, 0x3b, 0x1b, 0x1b, 0x3b, 0x3b, 0x3a, 0x3b, 0x8, 0x8, 0xa, 0x28, 0xa, 0x1a, 0xa, 0x2a, 0x28, 0x1a, 0x2a, 0x1a, 0x3a, 0x1b, 0x2a, 0x1b, 0x3a, 0x3a, 0x3b, 0x3b, 0xa, 0x1a, 0x2a, 0x3a]
def r2sG : List Nat := [0xb, 0x2b, 0x18, 0x38, 0x9, 0x29, 0xb, 0x18, 0x38, 0x39, 0x2b, 0x19, 0x2b, 0x19, 0x39, 0x38, 0xb, 0x2b, 0x29, 0x9, 0x29, 0xb, 0x38, 0xb, 0x18, 0x38, 0x18, 0x2b, 0x19, 0x39, 0x2b, 0x9, 0x39, 0x29, 0x18, 0x9, 0xb, 0x38, 0x18, 0x19, 0x39, 0x2b, 0x29, 0x19, 0x38, 0x39, 0x19, 0x39, 0xb, 0x2b, 0x9, 0x9, 0x29, 0x38, 0x18, 0x29, 0xb, 0x19, 0x9, 0x18, 0x39, 0x29, 0x19, 0x9]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x1b1b1b090909, 0x3b3b3b090909, 0x1b1b1b0b0b0b]
def goalM : Nat := goal_506 &&& dom_506
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x114f9ce
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000f000000c000c000c000c00500050005000500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xafba20ff78600fc0fffef4ff7bfa0fc3f35fff40bffff1bf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a60f9e53740eb8c0103021048a31443086010640740818c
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
  | 3, 0 => 0x7faf08e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_502 roots_502 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_506 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_502 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_506 goalM u ys) : RunD dom_506 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_506 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_506.map (· &&& dom_506)).sublists.all
  (rootCheck dom_506 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_506 roots_506 goal_506 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_506

theorem low_506 : Lower dom_506 roots_506 goal_506 4 := S_506.noCircuit

def dom_525 : Nat := 0xf000f000f000f000
def goal_525 : Nat := 0x3000600030005000
def roots_525 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_525 : Lower dom_525 roots_525 goal_525 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000, 12, 13)] (by decide +kernel) (by decide +kernel) low_106

def dom_539 : Nat := 0xf000f000
def goal_539 : Nat := 0x30005000
def roots_539 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_539
def pairsG : List (Nat × Nat) := [(13, 29), (13, 12), (30, 28), (31, 29), (30, 14), (15, 14), (13, 14), (15, 29), (13, 28), (30, 29), (30, 12), (15, 12), (31, 14), (31, 28), (15, 28), (31, 12)]
def r1sG : List Nat := [0xd, 0xd, 0x1e, 0x1f, 0x1e, 0xf, 0xd, 0xf, 0xd, 0x1e, 0x1e, 0xf, 0x1f, 0x1f, 0xf, 0x1f]
def r2sG : List Nat := [0x1d, 0xc, 0x1c, 0x1d, 0xe, 0xe, 0xe, 0x1d, 0x1c, 0x1d, 0xc, 0xc, 0xe, 0x1c, 0x1c, 0xc]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xd0d0d0c0c0c, 0xf0f0f0c0c0c, 0x1e1e1e0c0c0c]
def goalM : Nat := goal_539 &&& dom_539
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9aa2ec4796b3dd9c649388f464550a02642ad4dd63325e5a
  | 4, 0 => 0x63325e5a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3ea7aa3cc9e8ceb07ab3
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000a000f0000000c000c000c0000000a000a00050005000300030000000f000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb61cfebcb61cf9eb0614014349e3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x638d638d107000000289fd76ef8f9c72
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_539 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_539 goalM u ys) : RunD dom_539 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_539 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_539.map (· &&& dom_539)).sublists.all
  (rootCheck dom_539 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_539 roots_539 goal_539 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_539

theorem low_539 : Lower dom_539 roots_539 goal_539 5 := S_539.noCircuit

def dom_541 : Nat := 0xf000f00000000000
def goal_541 : Nat := 0x3000600000000000
def roots_541 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_541 : Lower dom_541 roots_541 goal_541 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a00000000000, 44, 45)] (by decide +kernel) (by decide +kernel) low_104

def dom_572 : Nat := 0xff000000ff00
def goal_572 : Nat := 0x6a0000005a00
def roots_572 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_572 : Lower dom_572 roots_572 goal_572 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc00, 44, 46)] (by decide +kernel) (by decide +kernel) low_374

def dom_575 : Nat := 0xff00
def goal_575 : Nat := 0x5a00
def roots_575 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_575
def pairsG : List (Nat × Nat) := [(10, 14), (10, 11), (8, 12), (8, 9), (13, 12), (13, 9), (15, 11), (15, 14), (8, 11), (8, 14), (10, 9), (13, 14), (10, 12), (13, 11), (15, 12), (15, 9)]
def r1sG : List Nat := [0xa, 0xa, 0x8, 0x8, 0xd, 0xd, 0xf, 0xf, 0x8, 0x8, 0xa, 0xd, 0xa, 0xd, 0xf, 0xf]
def r2sG : List Nat := [0xe, 0xb, 0xc, 0x9, 0xc, 0x9, 0xb, 0xe, 0xb, 0xe, 0x9, 0xe, 0xc, 0xb, 0xc, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xd0d0d090909, 0xf0f0f090909, 0xf0f0f0b0b0b]
def goalM : Nat := goal_575 &&& dom_575
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xffd8997e
  | 3, 0 => 0xe8d6dc606f0f508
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
  | 0 => 0xf000aa0055000f00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe8f0e8f0170f170f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a95a56a5a95a56a
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x40ffe741
  | 3, 0 => 0xd848411940ffe741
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
  | 0 => checkCutEntry dom_373 roots_373 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_575 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_373 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_575 == dom_575) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_575 goalM u ys) : RunD dom_575 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_575 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_575.map (· &&& dom_575)).sublists.all
  (rootCheck dom_575 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_575 roots_575 goal_575 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_575

theorem low_575 : Lower dom_575 roots_575 goal_575 4 := S_575.noCircuit

def dom_579 : Nat := 0xff0000000000
def goal_579 : Nat := 0x6a0000000000
def roots_579 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_579 : Lower dom_579 roots_579 goal_579 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc0000000000, 44, 46)] (by decide +kernel) (by decide +kernel) low_458

def dom_585 : Nat := 0xff00ff00
def goal_585 : Nat := 0x33005a00
def roots_585 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_585 : Lower dom_585 roots_585 goal_585 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00, 8, 9)] (by decide +kernel) (by decide +kernel) low_297

def dom_586 : Nat := 0xff00ff00
def goal_586 : Nat := 0x33005a00
def roots_586 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_586
def pairsG : List (Nat × Nat) := [(10, 14), (10, 11), (8, 12), (8, 24), (13, 29), (8, 9), (27, 11), (13, 12), (26, 24), (13, 9), (30, 28), (15, 11), (31, 29), (30, 14), (15, 14), (27, 25), (8, 25), (8, 11), (8, 28), (8, 14), (13, 25), (26, 28), (27, 29), (10, 9), (26, 14), (26, 11), (10, 24), (13, 14), (10, 12), (15, 29), (13, 28), (26, 25), (30, 29), (13, 11), (30, 12), (27, 24), (27, 9), (31, 25), (15, 12), (31, 11), (15, 9), (31, 14), (30, 24), (31, 28), (8, 29), (10, 28), (26, 29), (10, 25), (26, 9), (30, 25), (15, 25), (27, 14), (27, 28), (26, 12), (13, 24), (30, 11), (15, 28), (31, 12), (31, 24), (31, 9), (10, 29), (15, 24), (30, 9), (27, 12)]
def r1sG : List Nat := [0xa, 0xa, 0x8, 0x8, 0xd, 0x8, 0x1b, 0xd, 0x1a, 0xd, 0x1e, 0xf, 0x1f, 0x1e, 0xf, 0x1b, 0x8, 0x8, 0x8, 0x8, 0xd, 0x1a, 0x1b, 0xa, 0x1a, 0x1a, 0xa, 0xd, 0xa, 0xf, 0xd, 0x1a, 0x1e, 0xd, 0x1e, 0x1b, 0x1b, 0x1f, 0xf, 0x1f, 0xf, 0x1f, 0x1e, 0x1f, 0x8, 0xa, 0x1a, 0xa, 0x1a, 0x1e, 0xf, 0x1b, 0x1b, 0x1a, 0xd, 0x1e, 0xf, 0x1f, 0x1f, 0x1f, 0xa, 0xf, 0x1e, 0x1b]
def r2sG : List Nat := [0xe, 0xb, 0xc, 0x18, 0x1d, 0x9, 0xb, 0xc, 0x18, 0x9, 0x1c, 0xb, 0x1d, 0xe, 0xe, 0x19, 0x19, 0xb, 0x1c, 0xe, 0x19, 0x1c, 0x1d, 0x9, 0xe, 0xb, 0x18, 0xe, 0xc, 0x1d, 0x1c, 0x19, 0x1d, 0xb, 0xc, 0x18, 0x9, 0x19, 0xc, 0xb, 0x9, 0xe, 0x18, 0x1c, 0x1d, 0x1c, 0x1d, 0x19, 0x9, 0x19, 0x19, 0xe, 0x1c, 0xc, 0x18, 0xb, 0x1c, 0xc, 0x18, 0x9, 0x1d, 0x18, 0x9, 0xc]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xd0d0d090909, 0xf0f0f090909, 0x1b1b1b090909]
def goalM : Nat := goal_586 &&& dom_586
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 89
  | 5 => 195
  | 6 => 59
  | 7 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x43d434bd
  | 3, 0 => 0x89112f5d34dc429a
  | 4, 0 => 0x846d025782c45fe87d16761b7cb341b17a3ce6da738f53277146f0c36ea369346cbd17586a3fbe6769f4f0d967ca33b6669922bb61d335d16020b4ec5ef5dff95d6a5fdf5d24bd765c92c6ce5a3ea1a259c8ef5857e44e7352a2993050121a014faf82414ce53d934cb64be3485ab627478c71b845aedbaf4482343d440639403f97c6cd3ec805563e01779b3cb5b7403bff30993b4812b23acf241335b03d873276743c2fe5428c2ebc54592c89746e2c5e45f126ee1cb224f445b724e77e3a23b6b3702097b6382065d1d61b6efb9a1860b1461811e27b1640bff811f9423c0ee9881b0e667f4f0a7285f00837bad7074683d6037bfd0f0269382c008880f7
  | 4, 1 => 0xff49ff7bfdd93f5ee91cad3de2f9ba9de1129cfdd7faa9bdd629873ad4bf556fc98d24cebfcdce7bb4648a64b16bb66aaf24a9b8ac56dd09a9c83aaca5574963a43b93f59f4439949ecb4af59be2e41e999c7ffc993c8315988716008b74728b89d241b8
  | 5, 0 => 0x2db1de592d1f584c2bd873812b8197bf2b3ea1172a5f9e202a06ccf52883744a2862634a27a16d092701748e25597e6424e631ac24a9011a2487ffb5237e821923405c3723173f9823150f2922f2f4ae1fb9410b1dd24e591cb0a2581ca25c291c30780519fa4d4b1894a09218174ad717f3e3ce1781ffaa162e754116084af814ded62a1437287512d33d79117ffce61166e10c10d7ddee0fae1de40eeded030dafdabd0ceeb8890c1132890b9f2d620b33984b0abc6dad0a8d3d0c097e82360952e1160873de1f0837bad7074e47d506fe0b410683fe2c0600a0dd0539838b0484167603ef778103bae999036b2d9c02dc318f01ac5c3c011221a9000a270b
  | 5, 1 => 0x6307eb4262dec4b961d335d16196053f60ccd86260aeae92608612ec600d244d600aa0d55fab77115f2cd4c85e9348395d24bd765cc225b65c6c852f5ade595459c8ef5859b1586258b873f3556e763c52ea763752db43ae5069b7954fc2936b4f4880c14eeb0e514d6e6e3f4bdaf1284b141b104a5d540a463ee142456aa6b5438e3083436f472a432619dd432580e54262723d422687b040b7cf4a3dff25ce3d785d753d4fe2b53caee2783c7b30513c48f5c23b7ec0323b6c757b3b1e51733acf24133a558ba63a229337397084bc38b1d31a388f1fa33763615d373e997835759bec336232c530ef7a75302ce0a2301f40932fe5428c2fd013332dfef0b0
  | 5, 2 => 0xdf3d73a5d8ce7a68d629873acf14f300ce280c8acdcf6988cc4b349bc5ef2d6ac50713d1c4fcc2f1c157d927be23f99ab9d62777b647eea9b2fd9b18b0d6f886aed71697aa38f878a9c83aaca5ac9aa9a43b93f5a2547655a0ab095a9deafb709d26ffbb9c19d8ed993c831598871600976b6092969e5c8796199bbc94c1495294ab10f991fb1792914f42db9056cc588f7d76818cfa24848ceaf1fb8a2f22d7861d123a84e9774b81e3a78d7f65d2f27e6d70777b1e52d277bf00917601e1e173e7be2d72bf50f872557796701490df6f6d10bf6f6382da6f12998d6d98b6616cbd17586b18cc1e6a2be5a867c18ca6676b960f675666b66428b8066317516e
  | 5, 3 => 0xfe7f7156eb49d017e7deca46
  | 6, 0 => 0xfcae4ed3e48c4797d91db1d6cbfe4705c41e0ae7c157d927ad05f414a5f15fdaa1b2392b9c19d8ed976b609296b3284b923b864e9056cc588f69e5e28a619731846ad5028299b27f781943e86a2be5a8669b5b0d6585443361ece2b25f2cd4c85d5bb2455a9b62ac5a5e321a5995053d57e035df56471e0b533cf0ea52db43ae4f44cd2f4c0d63ed4830f4e8439984323d31e4083a2587ae36bdfd20355d6272325b54db31091dd12dfef0b02a7783c523c4bbe923150f2922d7de9722b75e02220eb1ba216f39b4206999e41e25f2ab1d5cc5ce156a890411021af60d1cca8003fbc52603686108029f342b
  | 7, 0 => 0x94e205c88299b27f5d5bb24528a6614227dd3465
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x20a42
  | 3, 0 => 0x2121007012083
  | 4, 0 => 0x869ce004830129c48a9c3804649c40746ca0383480b9088480b93884527040748af1b254524c3864930909c46c4c70748b0078848501b104924c70748b0600e4
  | 4, 1 => 0x4e4c907401160a13850138048b06022480845084850118848b007084930172748b0538748300e0e48b006884807070649309b214629ce004749c40746c383834
  | 4, 2 => 0x929ce0548301393438383804931600e4809c9864804c7004930a0264850602748501f2748084980485013864808c98848300e0c480a8988493090934809c3014
  | 4, 3 => 0x544c40744e1c301480e138848b0139e46cb9387493093a146ca49874827070748a9c40748a944074830098e493011934804c7064829ce07493161a7483010934
  | 4, 4 => 0x80ec98e480a040344e80987480e1b0e46c8c9874930a027426383864804c708484d918748ad87074829c98744a704074808498844e4c3864849c38644e4c3804
  | 4, 5 => 0x804c8884804c5884929ce0242638407470d93874424c40744e4c4074929c9864930d3934
  | 5, 0 => 0x8b0602738a9ce080e0d403626383a498f01393580fdb2702b0139c0e0162c1809c42c06684e085669ce070cb09b27381d539c2c1c32c0569ce0856c9ce180eb160344e2161406c849ac78501b275
  | 5, 1 => 0x6ca8e160eb01b324e215b21384c3ac04e5c98850115e364e8d939f261d61407ed93ac780d909356c9c9880eb1a2b64e7161406c4c728080a8e084929ce130eae5b27261d6036324c72c06c70b8e5
  | 5, 2 => 0x7ed909c0ea02036262d0041809ce2404e4c7085010139c0c8d8e131c1d62c380d93aa7427040758cd939c0eb01b27381560c04e703a806c9c3834809d09310b1a0364e4d539c2e203ac06cc90885
  | 5, 3 => 0x6c9ce0706b25b27261d60272a4c42808b0128848b060364ead93880e0d60314e7042c580b138856ca93930ea9ce0e101d62bc6c9ce2c480d93935010602138926033427140406c4c8a45809c4075
  | 5, 4 => 0x11600e109017a726216036384c8ac07ed9383580d8e1316b01b212e4d64c04e849ac56c9cb0759101b2738a9ce080e1164c04e5c9ab64e5098758501b2742a020c038390045808442008b013884
  | 5, 5 => 0x80d8b931cb160273e2160365a9c9ac06ca8e08593013931cacd39c101d62c07ad93ac26c9c9875830139c34a020365c8520272c4c42b64e64987580d982738a020365c9d1b27385c3ac280d938e5
  | 5, 6 => 0x1013930c90162138215b27381c2ac06c9c989580d972138b0139c101d62c0383842804e703804809c9870cb01b354e4d40498b013a476c9c987501013930080151c101d24c3809ce2c58084e085
  | 5, 7 => 0x8b01b2510b262c04e7d40414e703a49669ce075929ce160eb0139c2601404280d91a008b01b0e4930139b26b00e0e101d40404270420080f9093401060272680203e4e4d20c06c84e2808094e084
  | 5, 8 => 0x4e7ce070cb06027384d62c06c3842c07ad939c5830139310b0139c261962c04e64428080d9193401153880e901a2726214040383842364e4c38358301b1c1cb16036422160c04e70cac06cd0e0e5
  | 5, 9 => 0x8301b2726a022b64e1d20364e4c32c06cd1393501261a738901b2e424d602726203aa73a7040758701b2726b01b1c1c1d5b2a38203ac06ccd383580ddb2726b01b26384d6027386842c070d9a275
  | 5, 10 => 0x8084e1310b160274a21404985013a406c9ce025010098e108020386c9d1b272c4c3a804270407480d9a131ca0139c101d0040424c42004e4c38640101393108b139c101d603e6c849ac580d93985
  | 5, 11 => 0x8501b2746b01cb62639402726203a36689c987500d8e0e0e901cb6424d64c04e7c9ac06c84e1858501b273eb0139c2c1940364e703a36669c3835807098e10b0139c2c014040769c9a4580fdb255
  | 5, 12 => 0x101b21385d62406c9ce2c7809c9885
  | 6, 0 => 0x101b334271603f6c9ce19600020c04e71004980cd39c58f01b27384d8049809ce16500fdb27381d60364e70708680d99a7381da0364e70b07680d93a1382180364e709875011e0364e4d64c06c9ce13601019a7382140404e70b085
  | 6, 1 => 0x9301b2738598040589ce0850101b344e7140008b01b274010139c101d40406cc539c5010e0364e7140406c9c98e50116027382140406c9d093580d939c2c2180406c9cb93501060273821603f6c9ce1360101a27382140008b013884
  | 6, 2 => 0x101b2138214049809cf9c50101b344e4d400080d8e0e480d939c101d800080d909c400020364e7100406c9ce075000201c1c2100364e70b07501160364e2140406c9cb135000202138210000809ce08401060364e7164c06ccd39c6
  | 6, 3 => 0x406c9ce17580d939c2621a0364e7ce1960101cb64e4d40406c9ce1850001b27381d00404e70988580d9a27384d80406c707085000139c101d0000809c9884
  | 7, 0 => 0x406c9ce0850101b273880202738212036669ce2c06c9ce165
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3300770033003300330022003300030033000000110055000f00ff000f000f000000ff000000f0000000ee000000cc000000aa00000077000000550000000f00
  | 1 => 0xc000c000af000f00aa00ff00aa00aa00aa00a000aa000a00aa000000a800a800a000a000880088005f005f005500ff00550055005000f0003300ff003300bb00
  | 2 => 0xdd00dd00dd005500d000d000cf00cf00cf000000cc00ff00cc00fc00cc00ee00cc00cc00cc00c000cc008800cc005500cc004400cc000c00cc000000c000f000
  | 3 => 0xfc00fc00fc00f000fc00a800fc000000fa00f000fa00aa00f500f500f5005500f5000000f000f000f000c000f0000000ee00ee00ee00aa00ee000000ea00c000
  | 4 => 0xff00f000ff00e000ff00cc00ff00c000ff00aa00ff00a000ff008800ff005500ff000f00ff000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1040b0025c9f02bf00401002481f02bc004000024810029000001000000f002c00000000000000001000b000148f002fb17df15affffcbff9039f01897ef816f3144b1427c9f4abf2144014268104a903144a1427c904a933104a140348048032144014268104a901040b0025c9f02bf1000b000148f002f1000b000148f002f
  | 1 => 0x6f860fe520007c009e39fab897ef916fbf5cbbfa7cdfdaffaf5c0bfa6850dad0af5c0bfa6850dad08e180ab8004090408e180ab800409040af5c0bfa6850dad02f440be268105a90af1c0bf82040d840d0bbf41d97efa56f71e7f547ffbf6fbf50a3f40597af252f61c6054768106e903144b1427c9f4abf21441142681f4abc
  | 2 => 0xffbffffdb7effd6fdebbfebd97efb56f6f860fe520007c00ffbffffdb7effd6fcebb4ebd8360b540ffffffffffffffffffffeffffff0ffd3ffffeffffff0ffd3ffbfeffdb7e0fd43efbf4ffda360fd40efbf4ffda360fd40debbfebd97efb56fdebbeebd97e0b543debbeebd97e0b543cebb4ebd8360b5406fc60fe768107e90
  | 3 => 0xffffeffffff0ffd3efff4fffeb70ffd0efff4fffeb70ffd0cebb4ebd8360b540efde0fff6850fed0efde0fff6850fed07fe7ffe7ffbf7fbf5ea3fea597af352f4ea34ea5832035006fc60fe768107e906f860fe520007c004e820ea500003400ffffeffffff0ffd3efff4fffeb70ffd0cebb4ebd8360b540ef9e0ffd2040fc40
  | 4 => 0xefff4fffeb70ffd0efff4fffeb70ffd0ffbfeffdb7e0fd43efbf4ffda360fd40efff4fffeb70ffd0efff4fffeb70ffd0efbf4ffda360fd40debbfebd97efb56fdebbfebd97efb56fcebb4ebd8360b540
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xff7fff7dfdfdf7bdff77fd7df4f597bc7d57fd39e4f597387d57fd39e4f597383556fc29e4759518a7782e4c5d2c658deeef87fe9f9bebef6cc785ba86938b6acaa903d61b8a6ae78228024419086085488903920b8a6a63008802820b0a68434881019202820a62ca290354198862a582280244190860854881019202820a62
  | 1 => 0x80200090860017cc7d5bba6d39b7adaafd3f7bbdbfaf75887d1b3a2d39a721006d021a05190105887d1b3a2d39a721006d021a0519010108050832242185210005001204010100080008202020842efffaffedfbfefefeff92fde5fae6fefa7782e4c5d2c658d83382a44592c6485fffffffffffffffffff7fdfff6f79ffe
  | 2 => 0xa7f82ece5f2e6dcfa7782e4c5d2c658d83382a44592c64856ccf87ba8f9beb6b2446842884118108caa903d61b8a6ae782a802c61b0a68c7488903920b8a6a63008802820b0a68430008020009086001008000820202084282280244190860850008020009086001008000820202084200000000000000008228024419086085
  | 3 => 0x93b87ac77b6e7cd793387a45796c74951190788362661c521110780160641410933efa65f97df4955997f9b3e2f79e72b7787e4d7d6c759db7787e4d7d6c759d35507c096464151893387a45796c749511187a01696c74111110780160641410588fd3b3abdbfa735887d1b3a2d39a721006d021a0519010100ed221a959f011
  | 4 => 0xb77efe6dfd7df59d355efe29ed7df51935defeabef7ffd5b355efe29ed7df5197dd7fdbbe6f79f7a3556fc29e475951835d6fcabe6779d5ab77efe6dfd7df59d7dd7fdbbe6f79f7a3556fc29e4759518
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x308180018408000c202000210600010828000840c00042040002101000000380000018000000a000000400000018000000800000020000000
  | 1 => 0x2488080120414001c20e000d107000508380028418001420a000a103000508100028404001220a0009103000488100020404000c20e0006105
  | 2 => 0x92049018013041c00922060049102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 74 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 74 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 74 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 74 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 74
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
  | 3 => 8
  | 4 => 187
  | 5 => 417
  | 6 => 72
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xfd1ae24a9aedc53c989a38658f15f1025ae56ed444385c3f3ec805561e9a5946
  | 4, 0 => 0x2dba85692c78f7852b8197bf2b741103293bf8022936781027c5b7f325a58e58254a7cc624e631ac2487ffb524338dab23df80ff23173f9823150f29218a638e20f10adf1fe532111fb9410b1eb97d0a1e3ce7221e37146f1dd4a0261d48bced1d401e1d1b00927518e8ef8018e0701f184452ac18174ad717f4221f17755c40170f4d9c16a0852816049c231338038f1248c82c120a02701166e10c11046cc3108ea0841016b0ee0d7ede130cfc66cf0cbae2d00c0679150b9f2d620b741f490a5542d309f2084b08dad92108d58b5b080c6a750637f66a063610c905aacee005a6ca78059c843a0424586a03f877d603e71b6403bff7af0287b7b901eed52c
  | 4, 1 => 0x6960d29768b6aab7651e593e6463b50063a458546185702e608612ec600d244d5faf31875f2cd4c85e9348395e1915ee5dda38745d9b1cd25d5bb2455cc225b65b9a11db5ade5954575b704855cd7444552a25d1550e136d53fa5493533cf0ea52ebd47952c3f1e7522895ee5193b5ee5180a4c44fc2936b4f3f90c24d6e6e3f4b9d9bfc4b141b104af1154e4a5d540a484ef3954786f12e46ca911d448f73db43f1983042fe3ec0422075ad40e21f664045bf16403e92af3d4fe2b53b7ec0323a2e0e163857d5053781600a3737427636a3456b34b3f46433dc20f5338908143288ca1b3244b22f323095c73121f3f130dd2d9c2fd013332ee8e4112dfef0b0
  | 4, 2 => 0xec6e15c7ea785168e907914be7206d32da319800d38aa184ce280c8accc48e10c97d2839c3d07528c328fbaac2490404c157d927bfd92165b9d52449b9aacfb6b6c018c9b6b3c3a8b536d963b4cebd9bb087ebf6ab995d2faadba8a3a81fd6cda5eaf7a3a42598d8a2547655a11828099fdc97c39deafb709c19d8ed9b03edaa9a583883976b60929598aa5a93e84c7991fb17928f69e5e28d001d908c2c94e7889a45e3862cc972846ad50282e318ee8299b27f7f2b51897c81bb447c0e095d7af1cdb37a4dd6e377669628739401746f9b54446eaeb3ab6e8e39db6bcbae706a3237ab6a2be5a869925919
  | 5, 0 => 0x1548fd331538d274153509a4131c871412bc62f7127f78af121e84f811cb42db11046cc311021af61038946b0ff19e770f6f678e0f534c000ee0dc860e6bd0050e5d1f210e21469b0e207bf40d338ef40d1cca800d0eb1090cd929a40cc47b810cb0f6040b741f490b4d326f0b34e1310b0245c20af1cddb0a94a70f0a31301e0852c3f0065ad5da064f01cf06035e67056cd53a0551f1540550a633054e519505432900050d365904c21b2b047056ae045540c50438c26b0416de9a0401ba9903ca5bf003bff7af039bbebb03686108032235bb029f342b026b820402347e1401eed52c011ebecb0116e6250094b0a50084edea00807f2400635b910045dd59
  | 5, 1 => 0x2b7411032b1f8d332aff0b2a2a8ff18e2a81293a2a614b6a29f4823529ea20cc29ab59ab29ab57b529a6a408290365fe28d9bef528a6614227dd3465277a1b2d2755001626ea5c762674c33d265cbf0525fc691d25ca536925a58e582583dd93253a0dce25107caa24c16ee323dfd43d234cc00c23393d0122d7de9722d256af220eb1ba216f39b4210eb2cb2100cbd82065427e1fe80b9a1fd1284e1fb55ae81eac46d51e5cc3ef1e3d93d91d9992c31cdb24521c6bc49f1bf0c2891bd1a2271ba0b7091b5ec7ef1af0af5719ecfde319e20c57195a8b3118b39554186f112e183d34fc178968ae1718a325170f4d9c1706c56e16f23eae15d47c6815a80307
  | 5, 2 => 0x4830f4e8481056e946bf6e80464d841645c2d46a452c242443fabece43f1b1e743ea470f4399843242f1a46242bc3d9b4280f1ca41e05c63411c2b41405eb01c401991ec3f2182393edb1c843e2c3c233d780f553d31e4083d0001783b2694723b15e4d23a7309de3a62060139ef3b1d38c18e8638bd2b2d388565a3375c853236fb299e36cbed3536bdfd203643340a355d6272354f132b352f9eb13529978534facab234c0dfb93462aba033e5a0ce338908143304d96a32da4054325410f63200f0983198dc883192d3d331091dd130fb79fd30dd2d9c2fa811fa2fa28a122edee51d2eb417e82e56610f2e3f6d172dd5bbb22ca9e11e2c7e2e982b98d614
  | 5, 3 => 0x63167d92630901c16133aef15fb6c1885dfb2b675d6b8d005d5bb2455d4f5b5a5d39582e5d327d475d2cd8ed5ce78ce45b994afa5b1e61185b0839105a9b62ac5a1cee9759e0d69b5923a10858dd975058d8d27058a032ff584d42265818408e57f8bf8857e035df575b7048573f948e56ead29f567f7b9e56471e0b55a36c1a550e136d54e08a4c54cce00154ac663153f1baa4533cf0ea5313bbec52adc9ef529a5c33527ebf7b522eaff0511953b4511673bb5115efb250789b604f51252d4ee957ef4dde86704d2c35614cdf6d434cdea29c4b70fc2f4a8fb1f54a4e7ce44a02176b49e1796c49900afc49764a844963ffc44962fa4d48bc8253488ac046
  | 5, 4 => 0x82200536815c58ba80d74b347f8b36377e5acc1e7da9327f7d5712317cb868dd7b85efae7a8cb47579ea666b791f4add781943e87796347477683d17770fafc57620a66e76193dde75d0ee5c75bfd6ea75a7b7cf75744813748f25677471b44e73eeb467736b8e7072a3c776727b7379716c337f71672e536f9b54446f8642f26ebd16156da76bdc6d6e2a7b6c4f177a6c109ee56bfd6eba6baabc446b1a9c986b00d4a46aa8a6ef6a56fcbc6a3f7c6269cff30c694e183669497a1569490a7b6913dc5668d7846c686c7d9067e67c67669b5b0d662fee736585443364b06942649c001c648732126470f9b76442043b6418740c63d7583c63bf6d3563be0535
  | 5, 5 => 0xc397e9c5c328fbaabf1264eebecb6b35be58568fba0195a8b9e38a9bb7ef09d7b5fb4eacb3f0ce1fb180ce0caf948e55ad85ceccad05f414abdc8d51abc899c2aa2b71bca7b71a29a795ab14a45cef11a3b05a9ea1b2392ba1743637a0deb83b9e5d4b179e0b75409c88c7089be3b6809afdd724992cb4a197e1c7b0979dd24c96b3284b958cb00894e205c894487939940ca8d193114f6c92e56c16926a05ad9227eedb916bf097913e546e91370c5590f48e2990e4a5a08f69e5e28f1bb4158e5e43458e4858428df0a9178c20160d8b2902018b1808648a568e1b8956744689547b7c8748e6ee86ce7d91858c9a88849afa79846ad502829a6e938299b27f
  | 5, 6 => 0xfeed4660fcae4ed3f785b3ebf70d764ef6ebcbb0f16eb9faf0aa6634ee6f2683ee52b4fdebecbad0ea83ee9bea785168ea1b984de907914be1c9704edeb3b2e4d995ba0dd7eadb49d6f2403ad65fa209d591c8c3d3c57426d30d1c33d2a147b7d180bfc6d13d8422d0f29775d0ee3e4ad084f8c2cdd1a9c5cd518d3ecd067eeacbfe4705
  | 6, 0 => 0xb6ee3d4f992cb4a194e205c88f5f1a338f13831d88bdc1cf7fda0fe47850a31178509e1977877634752e1f626e38a7286a3f7c6269ba0a1f68f0dd4268d7846c6339964862b60f8f5cc5af60579c6def560b7a7e546177d5505d8d6d4f32826f4a32f8da481056e9460771ce45a6cf774219248c41092c8e3e16b7bc3d4d8adf39c5da1c357694a534ad67c8335e7c2e33247cc0302fce152b98d6142a8ff18e29ae56e828a6614227dd34652583dd9324356b74242b469a23919d15227a41a821de27cf1cdb24521bbf584918928c3514db92a813579d2b12abaeda121ea54d0ef6a21c0ee4332f0e21469b0e207bf40e1b0652064f01cf032235bb00635b91
  | 6, 1 => 0xf150e5d3ea1b984ddce29061d30d1c33cde9e328c1c6c742b881c63bb84f4fa6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x8c130c30c686
  | 4, 0 => 0x80a34241762001a24220a14629310c79440c69a39220668c05830619f50525a3561823c15de05632039f2494da352681
  | 4, 1 => 0x38431968000830e24f3006c930d05631221c24d39a31919f10b7da24630e08c0832c624936031838a5922853960da64d
  | 4, 2 => 0x90828cd1977cc11701d04d51618630b3105403007de69904c34431646018e5a20c734a30a7c229855a017389
  | 5, 0 => 0x4634354b3d81563ce38310004238828d0532c12c104d29880e08200d4cf64804e0ce1930c264d08e19205a08b5a004f
  | 5, 1 => 0x8d14165f3410101405810540c61464a014104e7e014d7cf8180410410e179f04414500564438a09251f10104100b098
  | 5, 2 => 0x24338338a08e78d0453d73490160203492098010ce7ce10259e04615608416004509768348f38520384f8052583417c2
  | 5, 3 => 0x11f05508114438d05f64138518a14205704614f0442c114118315a24104215f48000614f40229764d0822430867c0185
  | 5, 4 => 0x28e64e10d39f38218e18e14800e04e20108a39764529318824d24e4820520925c14d604d0415cd5d354f2927d8102049
  | 5, 5 => 0x48604610010010404354d04d08d5a051058408535008264578214b80e0413174c30de09614658500b3c00596010822c7
  | 5, 6 => 0xd0425c800005848b0810ca78e5d30054c21421410c3641181
  | 6, 0 => 0xc21411430410810420410010811430450411430851420820430820c10810810830c10820c5082041144141085042081
  | 6, 1 => 0x81143041042
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_136 roots_136 4 s ws hint
  | 1 => checkCutEntry dom_297 roots_297 5 s ws hint
  | 2 => checkCutEntry dom_379 roots_379 5 s ws hint
  | 3 => checkCutEntry dom_463 roots_463 5 s ws hint
  | 4 => checkCutEntry dom_502 roots_502 4 s ws hint
  | 5 => checkCutEntry dom_539 roots_539 5 s ws hint
  | 6 => checkCutEntry dom_575 roots_575 4 s ws hint
  | 7 => checkCutEntry dom_585 roots_585 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_586 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_136 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_297 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_379 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_463 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_502 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_539 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_575 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_585 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_586 == dom_586) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_586 goalM u ys) : RunD dom_586 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_586 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 89 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 89 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 195 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 195 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 59 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 59 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
def RootG (s : Nat) := ((roots_586.map (· &&& dom_586)).sublists.all
  (rootCheck dom_586 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_586 roots_586 goal_586 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_586

theorem low_586 : Lower dom_586 roots_586 goal_586 8 := S_586.noCircuit

def dom_587 : Nat := 0xff00ff00ff00ff00
def goal_587 : Nat := 0x33006a0033005a00
def roots_587 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_587 : Lower dom_587 roots_587 goal_587 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000, 12, 44)] (by decide +kernel) (by decide +kernel) low_586

def dom_589 : Nat := 0xff00ff0000000000
def goal_589 : Nat := 0x33006a0000000000
def roots_589 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_589 : Lower dom_589 roots_589 goal_589 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa0000000000, 40, 41)] (by decide +kernel) (by decide +kernel) low_139

def dom_590 : Nat := 0xff00ff0000000000
def goal_590 : Nat := 0x33006a0000000000
def roots_590 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_590
def pairsG : List (Nat × Nat) := [(44, 60), (42, 46), (44, 45), (44, 46), (42, 43), (40, 56), (40, 41), (47, 43), (63, 61), (58, 56), (47, 46), (59, 57), (47, 45), (59, 43), (62, 46), (62, 60), (40, 43), (40, 57), (40, 60), (44, 61), (40, 45), (40, 46), (62, 61), (47, 61), (44, 56), (42, 41), (58, 46), (58, 60), (42, 56), (44, 41), (58, 43), (59, 61), (58, 57), (59, 41), (63, 57), (63, 43), (59, 56), (47, 41), (63, 46), (63, 45), (62, 56), (63, 60), (40, 61), (42, 45), (42, 60), (58, 61), (42, 57), (44, 43), (44, 57), (47, 57), (62, 43), (59, 46), (59, 45), (58, 41), (62, 57), (59, 60), (62, 45), (47, 60), (63, 41), (63, 56), (42, 61), (58, 45), (62, 41), (47, 56)]
def r1sG : List Nat := [0x2c, 0x2a, 0x2c, 0x2c, 0x2a, 0x28, 0x28, 0x2f, 0x3f, 0x3a, 0x2f, 0x3b, 0x2f, 0x3b, 0x3e, 0x3e, 0x28, 0x28, 0x28, 0x2c, 0x28, 0x28, 0x3e, 0x2f, 0x2c, 0x2a, 0x3a, 0x3a, 0x2a, 0x2c, 0x3a, 0x3b, 0x3a, 0x3b, 0x3f, 0x3f, 0x3b, 0x2f, 0x3f, 0x3f, 0x3e, 0x3f, 0x28, 0x2a, 0x2a, 0x3a, 0x2a, 0x2c, 0x2c, 0x2f, 0x3e, 0x3b, 0x3b, 0x3a, 0x3e, 0x3b, 0x3e, 0x2f, 0x3f, 0x3f, 0x2a, 0x3a, 0x3e, 0x2f]
def r2sG : List Nat := [0x3c, 0x2e, 0x2d, 0x2e, 0x2b, 0x38, 0x29, 0x2b, 0x3d, 0x38, 0x2e, 0x39, 0x2d, 0x2b, 0x2e, 0x3c, 0x2b, 0x39, 0x3c, 0x3d, 0x2d, 0x2e, 0x3d, 0x3d, 0x38, 0x29, 0x2e, 0x3c, 0x38, 0x29, 0x2b, 0x3d, 0x39, 0x29, 0x39, 0x2b, 0x38, 0x29, 0x2e, 0x2d, 0x38, 0x3c, 0x3d, 0x2d, 0x3c, 0x3d, 0x39, 0x2b, 0x39, 0x39, 0x2b, 0x2e, 0x2d, 0x29, 0x39, 0x3c, 0x2d, 0x3c, 0x29, 0x38, 0x3d, 0x2d, 0x29, 0x38]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x2f2f2f292929, 0x3b3b3b292929, 0x3f3f3f292929]
def goalM : Nat := goal_590 &&& dom_590
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 21
  | 5 => 11
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8c265e42
  | 3, 0 => 0xe0a811f1c3e2b728868732b07ed0914e50e0a61d2d5bd52d2b9895ed08f1f687
  | 4, 0 => 0xd2221cdec04209c0b84278b7b68cea34abe8c88f9bd80522801a499c7b556a9c7309a90d5c438217503eee554ef2f167498dbf692e1d09e922178fa11e42c8f91b6660b518646ad7170ebc0214b1b25b02218cff
  | 5, 0 => 0xff3a541fe9a04a12ca8d4bb6b9c2f26eb311c3826c8a91bb65d962cf108fa4b00ab50bda09de75c405eb830b
  | 6, 0 => 0x5f9d9d5d0435f488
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
  | 3, 0 => 0x910260814a0b51c581382ca70600dc729c60a3
  | 4, 0 => 0x731674938e4473481461c624839494730e649418a483986473061471c8348b987483883404a043624e247b9874039673
  | 4, 1 => 0x73121469c8248c18940460c38c1ac4
  | 5, 0 => 0x41cd62560e6b14a0939874039a722020e69100e61c680839834039893a01ac38901073128e6b1275
  | 6, 0 => 0x735884735874
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff000f0000000000ff00000000000000f000f00000000000cc00cc0000000000cc00c00000000000cc00880000000000c000c00000000000aa00aa000000000055005500000000003f003f000000000033003f000000000033003300000000000f000f00000000000000ff0000000000000055000000000000003f0000000000
  | 1 => 0xff00f00000000000ff00c00000000000ff00aa0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7dfc7fdfde77eb726dfc23dfcc40eb00cf4783ec21c8d58dfffe7bffdec0ff92effe23ffccc0ff80effe23ffccc0ff80cf4603ec00c0d5808e9a02fe80803d807165fd017f7fc27f30b9fc13ff3f2a7f1001dc00333f007f00018400213f006d30b87c13de372a729203dc2033bf14ff1001dc00333f007f1001dc00333f007f
  | 1 => 0xefffa3ffedc8ff8deffe23ffccc0ff80effe23ffccc0ff80
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdee7f73ffbcfabf19ac3771599ce8b2133983ec08cfcd50f000c80484421649a000800400420440a0004800840012090000800400420440a7577ecafe2db39d48a8813501d24c62bfff7ffbffbdfbbf5fff7ffbffbdfbbf5fff37fb7bbde9b65cc67c13f73032af0653c88ea663174de000800400420440a653488aa621130d4
  | 1 => 0xbbdb7fd59dfedf2f9acb77559deecf2bfff7ffbffbdfbbf5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1220400000244040000030820000006103000000c20000000104000000010820000002103000000420400000084040000010800000000004000000000600000000080000000008000000000
  | 1 => 0x4681a408005023481000920490080120022030007090406000e0248080018249000002406202000011a20800001244000000240820000048103000001c2080000034410000005082000000a103
  | 2 => 0x542340d304
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 19 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 19 0 = true)
def wireS (i : Nat) := if i < 19 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 19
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
  | 2 => 2
  | 3 => 18
  | 4 => 44
  | 5 => 46
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x9a6bae3a62af5554
  | 3, 0 => 0xe711d761cb773071c36228f7a9d461069c213cbd9a6bae3a909e94f18fc78c958bc7e6cc70bec4ba6c19e81a62d76cf15d8935d4540b8de63422265d16d3191808a0a45102218cff
  | 4, 0 => 0xfd84c59cf37dc591eccc96a5d1d040a8d10c6308cfb39be9cc478408c7f23a90c7de203ac61ca296c581886bbf6b73aabdd4c288bb02a3cdb990dad4b45174e1b21ae2faaf7d961899cbb97d8bcde7ae8bc7e6cc81794bfa8123c5277b038e6679691ab06c587a216bf74d85661cb4af648cfb745f9d9d5d444c481d3d9b19312dcb2db325f4f48b257e5eef22e7a5991924aec717919a0d152a9b43105d8d160e00836f0dc049320cd3caef0435f488
  | 5, 0 => 0xfd84c59cdc423661d9957eb1d8a39b08d29af562c7f23a90c7216488c5769080bfe92a11bd4e18ebba9e29cdb9e1af15b81dfce5b3ecfae1aee113669fe1defb99e987d880da8d8c7a295ea073bc8b8e6d0b5ca26bf74d856bb9bbb3661cb4af64301e9d61e6701661532be05f9d9d5d5b35412a53796a914cc83ba54a2aeec33e81df03381f954e34791228344f23d732f384d125f4f48b1b50d2e61924aec716498d951605d2a2152a9b4308c875c80435f488021746dc
  | 6, 0 => 0xd29af562b9e1af1573bc8b8e344f23d732f384d1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x81a
  | 3, 0 => 0x65b6543cf74f39875f79c75d719
  | 4, 0 => 0x49c50a21d21138620e1c730f7567565105053105533c418e2d73873943544183c9
  | 5, 0 => 0xc10000020c01c218000e0400880c00012030470443c638020038000208300104600e
  | 6, 0 => 0x2000040
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 39 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_139 roots_139 5 s ws hint
  | 1 => checkCutEntry dom_466 roots_466 5 s ws hint
  | 2 => checkCutEntry dom_541 roots_541 5 s ws hint
  | 3 => checkCutEntry dom_579 roots_579 5 s ws hint
  | 4 => checkCutEntry dom_589 roots_589 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_590 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_139 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_466 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_541 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_579 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_589 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_590 goalM u ys) : RunD dom_590 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_590 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
def RootG (s : Nat) := ((roots_590.map (· &&& dom_590)).sublists.all
  (rootCheck dom_590 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_590 roots_590 goal_590 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_590

theorem low_590 : Lower dom_590 roots_590 goal_590 7 := S_590.noCircuit

def dom_591 : Nat := 0xff00ff00ff00ff00
def goal_591 : Nat := 0x33006a0033005a00
def roots_591 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_591
def pairsG : List (Nat × Nat) := [(44, 60), (10, 14), (42, 46), (10, 11), (44, 45), (8, 12), (44, 46), (42, 43), (13, 45), (8, 24), (40, 56), (13, 29), (8, 9), (40, 41), (47, 43), (63, 61), (27, 11), (13, 12), (26, 24), (58, 56), (47, 46), (13, 9), (59, 57), (30, 28), (15, 11), (31, 29), (47, 45), (59, 43), (30, 14), (62, 46), (15, 14), (27, 25), (62, 60), (44, 12), (13, 61), (10, 46), (40, 43), (8, 25), (40, 57), (8, 56), (40, 60), (8, 11), (10, 43), (44, 61), (8, 28), (8, 41), (40, 45), (8, 14), (40, 46), (13, 25), (42, 14), (62, 61), (26, 28), (47, 61), (44, 56), (27, 29), (10, 9), (42, 41), (26, 14), (58, 46), (15, 43), (44, 14), (31, 61), (26, 11), (58, 60), (26, 56), (42, 11), (44, 28), (10, 24), (42, 56), (40, 12), (44, 41), (40, 24), (13, 14), (58, 43), (10, 12), (30, 46), (15, 29), (13, 28), (59, 61), (13, 41), (26, 25), (58, 57), (15, 45), (27, 43), (30, 29), (40, 9), (13, 11), (15, 46), (27, 57), (30, 60), (59, 41), (30, 12), (63, 57), (27, 24), (63, 43), (27, 9), (31, 25), (59, 11), (59, 56), (58, 24), (15, 12), (47, 41), (62, 14), (63, 46), (63, 45), (47, 14), (31, 11), (59, 25), (62, 28), (47, 11), (15, 9), (63, 29), (31, 14), (30, 24), (62, 56), (31, 28), (63, 60), (8, 57), (40, 61), (8, 43), (8, 29), (8, 60), (8, 46), (8, 45), (13, 43), (10, 28), (42, 45)]
def r1sG : List Nat := [0x2c, 0xa, 0x2a, 0xa, 0x2c, 0x8, 0x2c, 0x2a, 0xd, 0x8, 0x28, 0xd, 0x8, 0x28, 0x2f, 0x3f, 0x1b, 0xd, 0x1a, 0x3a, 0x2f, 0xd, 0x3b, 0x1e, 0xf, 0x1f, 0x2f, 0x3b, 0x1e, 0x3e, 0xf, 0x1b, 0x3e, 0x2c, 0xd, 0xa, 0x28, 0x8, 0x28, 0x8, 0x28, 0x8, 0xa, 0x2c, 0x8, 0x8, 0x28, 0x8, 0x28, 0xd, 0x2a, 0x3e, 0x1a, 0x2f, 0x2c, 0x1b, 0xa, 0x2a, 0x1a, 0x3a, 0xf, 0x2c, 0x1f, 0x1a, 0x3a, 0x1a, 0x2a, 0x2c, 0xa, 0x2a, 0x28, 0x2c, 0x28, 0xd, 0x3a, 0xa, 0x1e, 0xf, 0xd, 0x3b, 0xd, 0x1a, 0x3a, 0xf, 0x1b, 0x1e, 0x28, 0xd, 0xf, 0x1b, 0x1e, 0x3b, 0x1e, 0x3f, 0x1b, 0x3f, 0x1b, 0x1f, 0x3b, 0x3b, 0x3a, 0xf, 0x2f, 0x3e, 0x3f, 0x3f, 0x2f, 0x1f, 0x3b, 0x3e, 0x2f, 0xf, 0x3f, 0x1f, 0x1e, 0x3e, 0x1f, 0x3f, 0x8, 0x28, 0x8, 0x8, 0x8, 0x8, 0x8, 0xd, 0xa, 0x2a]
def r2sG : List Nat := [0x3c, 0xe, 0x2e, 0xb, 0x2d, 0xc, 0x2e, 0x2b, 0x2d, 0x18, 0x38, 0x1d, 0x9, 0x29, 0x2b, 0x3d, 0xb, 0xc, 0x18, 0x38, 0x2e, 0x9, 0x39, 0x1c, 0xb, 0x1d, 0x2d, 0x2b, 0xe, 0x2e, 0xe, 0x19, 0x3c, 0xc, 0x3d, 0x2e, 0x2b, 0x19, 0x39, 0x38, 0x3c, 0xb, 0x2b, 0x3d, 0x1c, 0x29, 0x2d, 0xe, 0x2e, 0x19, 0xe, 0x3d, 0x1c, 0x3d, 0x38, 0x1d, 0x9, 0x29, 0xe, 0x2e, 0x2b, 0xe, 0x3d, 0xb, 0x3c, 0x38, 0xb, 0x1c, 0x18, 0x38, 0xc, 0x29, 0x18, 0xe, 0x2b, 0xc, 0x2e, 0x1d, 0x1c, 0x3d, 0x29, 0x19, 0x39, 0x2d, 0x2b, 0x1d, 0x9, 0xb, 0x2e, 0x39, 0x3c, 0x29, 0xc, 0x39, 0x18, 0x2b, 0x9, 0x19, 0xb, 0x38, 0x18, 0xc, 0x29, 0xe, 0x2e, 0x2d, 0xe, 0xb, 0x19, 0x1c, 0xb, 0x9, 0x1d, 0xe, 0x18, 0x38, 0x1c, 0x3c, 0x39, 0x3d, 0x2b, 0x1d, 0x3c, 0x2e, 0x2d, 0x2b, 0x1c, 0x2d]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xd0d0d090909, 0xf0f0f090909, 0x1b1b1b090909]
def goalM : Nat := goal_591 &&& dom_591
def NN : Nat → Nat
  | 4 => 4
  | 5 => 32
  | 6 => 62
  | 7 => 37
  | 8 => 11
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd3453d2f56584e94474417433600cab9
  | 5, 0 => 0xffa96efff539f1e0ed9b4f90df0bab28d9129671d498a14cc599461bc272324fbc6c9624bad38fffb80fa140946fb57889139940888807bc70e78e1869e5f7c063bfb82a57d7d851530301e74f9ebd114dd3187f48eaad6c35d114eb2badad242583d37224655c73242e79ee2396cc56203b42561ae00a9e1989431409e32167
  | 6, 0 => 0xfd96c328f900e66ef7c8ff43f6aa8844f5dbf827f2806e27ef1c2951e9dbbe64e60f8310e459449ae108c22ee05f0f45d9129671c6ecaa38c3e2c8b3c3259ef4b7740c43a4c73edda4222554a01b40719583ba2294da073994b75e208eb1c1f582fcb3207c7b16a27b67a22c78c300b8781e5fc577a096e874160d8c714743ab6f8626236d9ea31d686b259566b4e149662711bd6524447f5f4e4ae95bea0264594236d1565e33165613c1164ed2863b458b057c432cb9e93e2bbab93c2b23913777ab1433ed21b8334d675e2d3df8ac292a3d0121e3e8e22006a3031d2104de1b2fd93d199f3c73081640bc081406c007ea17960623903b
  | 7, 0 => 0xff83247ddda926f9da2f4367d868bc0cceec0cedc1615522b579a7e09627f4848875e92a836704e180862e6e7fdc7b857a1e88bf770c6aae69f49fd4674ffe6066ab5d6d666a167862a30b345c71ab055541def14b082c894444ab1d438c6f7c3d5f83e32e2f2e352b8762a2227a1f6021da65062117b20c1bcaf65418406cf81070e68a0d7d884109bcd6e506324d8904a1b0bf
  | 8, 0 => 0xf4bf4b31ee102225ea8598c9afee52ca6e69792d54f714204afea8ad39952a311689d6ee0fa4afb406cd6aa0
  | 9, 0 => 0xd9129671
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
  | 4, 0 => 0x9db443489b441480e2c5486040c4
  | 5, 0 => 0x81b6510d5b4501c45b61810356c80e34558a0345016a44e14450206ce2d2880e34059e06d139606da38d59e26d9455b6513845b61811395b60e344502040b151b38d1005
  | 5, 1 => 0x80e34501606d0346540d144016789b4505a606d4456980d143502789b45206d13865a6180e355138510058a06d11d6938d1445aa04450d606d14015aa181139606d13875
  | 6, 0 => 0x2c81b38d50206d1407502a6d1384502944e1445b20551405602a8113855a5b4d1404602c8103455a6281b4496ae06d7450602a4501445aa06d6450600081b40b481b69545060206d944e5a606d13826
  | 6, 1 => 0x298111435a606d744e68a06d9450681d6da4506a606d140f602940d144581c6d94506a606d640d6a65860450602986044e502aa2044e59e06d9450602281b6515a648113856a606d1408602a8604505
  | 6, 2 => 0x206da44e502981b3435a638604506029a2038d5a606d14096a618154506aa281b5916aa281140560206d1406502986040d50296ce3445a6681b450602a8a0445502980e3455a55450144602a81b4435
  | 6, 3 => 0xa6281e6d16a606d140a602781b45050206da40d501b651404502d860450502c8113855a60450142681f6da4506b206d34506a6281b58d6a628103456a606d245060298a03455
  | 7, 0 => 0xa6040d1540029a2044e502981b5d14180a6481b44e6000a61811414002aa204505000a5b44e1140b206d54506029920450158002a81b44e5000a6044e154002c81b40d502981b4d1418002a6d14045000a514051140a606d64506
  | 7, 1 => 0xb2045015400298a06cd500081b6914140a68815450602a8a06d14180a6281b59160298a045015a99206d74507000a68810354002a8a06d15000a606ce3540a5b5514046000a62811154002981b443502981545015800296d03445
  | 7, 2 => 0x2a8114055000b206d139400206d9450502981b4500980a6281b40d6
  | 8, 0 => 0x296d1404502a81b4505029811405502c81b4505a6281b45060298a06d15a606d5450602981b40d5029a204505a6481b450602981b44e5
  | 9, 0 => 0x2981b4505
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0008000a000800055005500550055003300330033003300330033003300030033003300330000001f001f001f001f000f005f000f005f000f003f000f003f000f000f003f003f000f000f000f00ff000f000f000f000f000000ff000000ff000000550000005500000033000000330000000f0000003f0000000000ff00ff00
  | 1 => 0xfc00fc00fc00cc00fc00ec00fc00ec00fa00fa00fa00aa00fa00fa00ea00ea00f000f000f000f000f000f000f0000000f000f000c000c000f000f00000000000f000c000f000c000f000a000f000a000ee00ee00ee00ee00ea00aa00ea00aa00e000e000e000e000e0000000e0000000cc00cc00cc00cc00aa00aa00aa00aa00
  | 2 => 0xff00ff00ff000f00ff00ff00ff000000ff00ff00f000c000ff00ff00cc00cc00ff00ff0000000000ff00f000ff00f000ff00f000ff00c000ff00e000ff00e000ff00cf00ff00cf00ff00cc00ff00cc00ff00af00ff00af00ff00aa00ff00aa00ff000f00ff000f00ff000000ff000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x33cf62a1082000502000004710c000dfcc209014661dffaf5dfffb308c36ff3fc0000000c143c82043fbf600223f711fc00000004001c82041fbf20000367100800000004001c82041495200002451dfc0101d4a568dffafd5fffa884d36ffdfc0101d4a568dffafd5fffa884d36ffffc0101d4ad7cfffafd7fffe886f3fffffc0101d4ad7cf778f97f7fc886f3faeffc0903d4bdfef779f97f7fcc96f3faedfc0101d4a568d778f95f7f8884d36aeffc0c46001c96bfc3367fffe45327fffdfc00000004009fc2345fffa000036ff3fc0000000c143c82043fbf600223f71ffc0000000c14b740307f7fc00223fae7f56882357bb7a12d592b6acd3a71b2a
  | 1 => 0xc03fffffff3ebcbffffc0c0bffddc0dfe03fffffffbffe37dfbe040dffffc98e203fffefffb9f28870ea0807fff3c951203fffefffb9f28870ea0807fff3c951203fefe2b5a97288706a080777b2c951003f6fc2b4201088606808033690c051003fefe2b5283088706808037790c051002967c0a0000088206808032410c051003fefe2b5283000502800017790c000203fefe2b5a97200502a000577b2c900e03fffffffbffe37dfbe040dffffc98e203fffefffb9f20050aa0005fff3c900203fefe2b5a97200502a000577b2c900003f2b82b42010004008000132808000c03fffffff3ebc37dfbc0409ffddc08e2033df6feb99e20050a20004cf73c900
  | 2 => 0xdfff7fdffe769dffeffdfffbbeddf6ff80bf7fdffe7695efeefd4953bedde4d580bffffebd6cb5ed7a6d49537fd8e4d5c0bfffffff7ebdfffffd4d5bffdde4df80a977dca84485ed2a6d49532c58e4d5203fffffffbff68bfcfa0807ffffc951003fffffff3eb48bfcf80803ffddc051203fffffffbff603dcba0005ffffc900dfffffffff7ebd77dfbdf7f9ffddf6aec03fffffff3ebc37dfbc0409ffddc08effffffffffffff77dfbff7fdffffffae203fffffffbff603dcba0005ffffc900dfff3b9ffe769d77cf9df7f9bacdb6ae003f3b9ffe369403cc980001bacd8000
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x28100000020a00040a80804020088004c3e25b855005b7b2c55918b709e0667d6fdb27b7e6fe9fb43fa79e786eebf31d6fdb25b6e6fe1bb43fa79e586ecbf11d6fd325a6e2fe1bb42fa79e586ccaf11657cf87ffed74dff935237f389ef76a9294eddfffbd71ff6bf47a6faf97f76eeb14cda7ffadf0df6934266f28d6f77b8635df87ffaf76dfe93d236f28bef7ea8214edcfffad70ff6b746a6f2d96f76aa214cd85fead705b6934226f0896d7688b902cfe599d91ec4bf05e61a7d3371fe080205a011001a402c05800a7012006690008261184908c003006002042231302100c86598d10cc493002612092370a84217fcb750e26b5ca5969222d3a71a2a
  | 1 => 0xffb36f8485b8f60dfcbddf1d7f91c9dfffb36f8485b8f60dfcbddf1d7f91c9dffff1fb47affff48ddbbb7f7daff1f9ddbfe3dfc7afffb685ffafef7dff71f9dfdeb327a01528fa496cbdd90f76928977deb123000528f00948b9590d269089559ca20780050892016c2dc90d741081579ca00300050890014829490d241081554eb325800520f2096cbd990d72908847d6b122000428e00940b8590506808911bbc3dfc7abffb684ffafee7cff71f9deb3c1da47aaffa484d3aa6e748f61f9989a8307800128b2006cadc80c76108956028100000020a00040a808040200880029024d8481901604bc058618791140ceb3c1da47aaffa484d3aa6e748f61f998
  | 2 => 0xfffdfb5feffff5bfdbfb7ffdaffdffddfffd335aef3ff5bb5afb7dfdaedcefd5fffb27c8af3df6ab7efdfddd7ed8edd7bdea4fccaf9d96a7fe6defdd7d59e5dfbde80348af1d94a35a696ddd2c58e5d5deff37ba772efb7b6cffd9eff6de8f77deff379a672ef33b6cffd9edf6dc8f57deff379a672ef33b6cffd9edf6dc8f576ffffddfeff7f7bfffffbffdfbfdfecf6fff7d9ee7b6f73ffcff9ffdfbddcecff7fdfa5feeffe5bfd3fa7ff58fedff99f7fdfa5feeffe5bfd3fa7ff58fedff9967fdf85feef7e5bfd3fa3ff58bedfe8946fd301a6626e13b40fa19e582cc8e01
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1083000000084140000004206000000210200000010808000000840000000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x308300000018414000000c2060000006102000000308080000018400000000a2120000005108000000288380000014418000000a20a000000410200000020800000000842400000042100000002107
  | 2 => 0x508480000028420000001420e000000a1060000005082800000284080000014202000000a10000000048828000002440800000122000000008108000000408300000018424000000c2100000006107
  | 3 => 0x24881000001244040000092200000004810800000240838000012041800000902040000048100000000708480000038420000001c20e000000d10900000068840000003441c000001a202000000d100
  | 4 => 0x4688380000234414000011a204000008d101000004688000000230420000011820e000008c106000002888400000134424000009a210000004d10700000268830000013441400000982040000049105
  | 5 => 0x14011030000a00881400050044040002802200000120310280009018808000300441200018022080000c0110380006008818000300440a00018022020000c0110000000344420000011a212000008d108
  | 6 => 0x1a051038000d028800000680c41000034062070001a031000000a018824000500c410000280620700014031030000a018814000500c404000280620000014029038000a00882400050044100002802207
  | 7 => 0x24069048001203481c000901240a00048092020001c051048000e028820000701440e00038062080001c031038000e01481c000700441200038022080001c011038000d1248000006814412000340a208
  | 8 => 0x9a011038004d008818002680440a001300a20200098049010004c008808002480440400124022000002c0690400015230820000a890410000488d20500024461030001213481c000909a40a000484c202
  | 9 => 0xaa0710400055020820002a11a410001448d208000a2071040005103881c002881a410001440a208000a20110400050234808002811a400001400d2000009a051038004d028818002681440a0013409205
  | 10 => 0x11a031038008d018814004680c40400234062000011a029038008d008824004680441000234022070011a011028008d0088080046804400002300d20800118031030008c008818002a920410001548c208
  | 11 => 0x1a203104000d1008820006800c40e0034006206001286890400094144820004a01c410002500d208001222610100091018808004880c400002404d20700120269030009003481c004800a40e0023406208
  | 12 => 0x2a81c011838648c144c20324600c610160340a3070b01a03183800d5240820006a890410003540a208001aa04104000d5018820006a8044100034449205001a205104800d1028820006881440e003440a206
  | 13 => 0x6a00c0518335006008c19308a89a610981448d3084c02c6898426016144c2130070a261098038063084c01c011842544c024c08b24801c610592400d3082c9200118416416344c20b20b120610550380a307
  | 14 => 0xac92026984560d1018c222a4680c60514234063058a11a0118036494010c21b24800c610d9240023086c82c4818436402144c21b201014610d9008063086c0920698435449024c15aa0500c60ed502802307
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 46 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 14 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 46 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 46 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 46 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 46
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
  | 4 => 17
  | 5 => 230
  | 6 => 853
  | 7 => 342
  | 8 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xedd89f3dd70c4873cf6f6f1cb6be02f5b3279d45b28b5cd5956dc0c38f6539e2734855686e4e99cf66f0676a5d32d880517dc9ab3535f7d4261bd9db081640bc03108698
  | 5, 0 => 0x48393321464f7a3745ac94d5458d8139456158134444ab1d4274c89a42622b3740679c7a3df862063d909da235403fc034415ac83421c8c133a72d5732c5bebd302970b82fdf77ee2e2f2e352b8762a22814bc792799ae35242f1e4c23c2f57c230e2a9822898a36227a1f60200858651f9ea81a1e1b51491db041241c19880f1bcaf6541a4a75d4195d19ee19034df818d4c8fc18406cf817a683e41689d6ee16069d0a1598303c1375b40312573d04109bdbcf10999c591070e68a0f596c7b0e2d22e70c62bf280ba221b50ac8de110a9a2eaf0a963fa409bcd6e5093c019b081d8a9c074efa7f0747f75e06324d890538ac340301ed89015a0930009cdf71
  | 5, 1 => 0x869c645a8549bebe83fabe6b83476fb2807cb1217e531a387d0242287bb26cfd7ba2fb367b3694e279a2640e7796b724770c6aae76a93f9d7683c41b75cc773474eeeb9174c7a24c7403c2ec73ad7cf2728f05f37253b85c71c075d670c021976e64ebd66bd9eaa46a8defe46a25582169f49fd4686cab566786c36e674ffe60666a167865bb7d90658d7e4e646a7cb3644cd09a6312507362a30b345ed96ea95c3e3b745b467a715b08f67259d86f795984a55d587fd075584b9303565e8be75541def154487b3850bdf1dc50892c9f503ff1a34feeff2e4f4379f84e2c9f444ddd864a4d9e25e94d9016414b082c894af1c9e54a0c0d3b49371e3148f90bb6
  | 5, 2 => 0xd0ff0296ce47e093ca8194fec615a093c5d5e462c194f30ac1615522c073f39dbf113798bea0c9d8b9c4ca91b8b79964b7bfa2f8b69654d6b579a7e0b517d765b4f08e20b2a0a27fb22c5e5ab1d0cd40b140859cb06412e0b0477784ab8a0446aa5e76b5a89b50c8a7908fdea6cb827da62a6078a5e10742a55c8967a4ae0360a43620b9a3fb372ea3af4da9a2de8a38a2880240a1b49aed9fcd83449ec523169dc866919d6d23789cadb7519c8b25979a015b4d9983430597fa3ed497598a09971456ec96922e099627f4849582706f94bc263d947923b794678748938b0193934d4ba8926b90a891bfbbb590b218738fc2c24c8dc08c6c8d07f36e89032ec6
  | 5, 3 => 0xff83247dff5708ecfc604d97fc3b2a48fafc7bd3f93c724ff68feccef602239ef5ba395ef44b1f1af42058d4f0330b6cefbb28c5ed6c9b54e5fdafcde33edd79e30f3715e2d070abe2995ef8e23cffabe0620002df8f7d73ded253b4ddd1dcc8dda926f9dd44c3c1dc91aceadc8fb46ddbea35ecda2f4367d9129671d8da6224d8232aa8d555cb0bd4c60ddad22e9e9dd1d72c53d124c97d
  | 6, 0 => 0x177361f016f34be01689d6ee167e57b9165182d71626abdd1614b31715dffc8914c91820147b2de2143b403c13ede848128e2359120c723311c9759c11aea5eb114f427e10c15caa103d8dd7101fb2b00fa4afb40f9eb8850f5c57710e3439f80e109ee40e0596b40dbae78f0d0e36470cf779a40c929a890c634d6a0c142f290bf94ad10bc366c60b5756e40b13f5f00acb015a0aa2c6a90a19b92409c497a6096cf04808f2c0e308a6fdb2089814d2088e8e5e07b6f5a2076c9cb506d9148406cd6aa006c2e9cc063f8e2605f077f3050aea8e04f8263304bd1de9049577e304666158045a66d9036a9018035615c8026e9c8901c1bfe4015eeb7100208e9b
  | 6, 1 => 0x2c63f6cb2c5f5b292c1d9b4a2be444e12bcb77012b7ed7402afecb7a2a65a94c2971fa8d28be6bcf28a3a041288e2adb285fa246270dc17526f1827326cc63ef25f0529125257ebe25003ee624eecf8924c9bbf123f5525e23f18ca923e72b3f22ce5870227b13f5226f9feb2265c93522342aff21df01cf2190263d218a509a2180bec3216b1239215c7ca3210d60aa204e657f1fa918ec1f72b8441f15b7961ef08a991eadc3681e5bd6291e059ce11c4d49991ba4b57d1b61cead1b45bc341b2067761b120e611aa634411aa0f7fb1a6d05091a682bd51a3e919d19f5616b198103f4191d72e01894a60818812f43186985ec17ff1f5117d5fdbb17a683e4
  | 6, 2 => 0x46b05db94648eebd46241271462369b344ccefe34498e42d441739fe43c77c5642b305994218f13c4115f9c340cd5645402ac3ee3f4aef843ec10a623ead9b0c3d8719c63d45d2d13cd31bb53cc466cc3c6a83f23c6016273bec846d3bd6b2843b385c703afbe9c23ab1d72739e712f239dd879639cf0ef839a0d41539952a31397ec78d38eb4fcc38547193383a1dbc37eb1a023777b2f036e47fda36990d9136153dc035c91e1335bce16335a266a7353d5b6134dc77df344cc0b63439927d3406ca6333b58b6b32bfa0373274df91325c84ee3217dd4b31b2d2053110e9f730a921373099b6083038e6f7302b020f2f6721ad2da644ba2c855fae2c82040c
  | 6, 3 => 0x54ff71d454f714205498048c544d39bb54487b38543b1c8a52c41261529528655269c518525d0f97525350e55241dcf1517582f95153b18450ea102150e6c77250bdf1dc508a28cd5073f3584ff8f5044feb69644f9bf9c14f9539354f8e58654f36ac6a4f1b44d34e852e474e5faf224dfe97dd4de827074dc37aed4d6df3d24d5f86c54d5cff5e4d02a3834cfa0fc64c94b02e4c6c49124c1b55a34c16aa584bdd62d04baef3844b32280c4afea8ad4af4c8be4ac90b9c4abcd1054a9fa1df4a9dbd4c49dbe2f549adf30f49963c9b4946a1c248ecd0b548c48ce548be1cfc489cc6c64818755e4811a3054786aa3747341762470cce1d4702e97647020058
  | 6, 4 => 0x6789d93366cf646b65e1c5bb65d34d1d6529918d64c1477863e2c917632cce906318931162f8ca6e62e301226283716b625e4a9f624d7fd2623b8f9762197be56203ea3d61aa193060ed1b4b60d4c6716054987c6005b83d5ff15fdd5fe8e01b5fd84f6b5fa43bba5fa241e05f691d905f51a5835f4f2a535f4d1f3f5f39243c5db7102a5d53e5195d3786f15cc365475cabdcbb5c7da5845be746f15b6b5fd25b23c09159b9420459acfd95591aed8c590c38a358e1902b58bee0af5889fb30587c81b05863994e5813cd6a57fee98f57ee4126579e1fc65761eac75748f5745704d79f56db0f5256b837de569a6e0355eabc0f55e09f2255dd023355d27b34
  | 6, 5 => 0x7f3a93777eec91087ede69e97e4fbff47cc230017c87a3447c4d8a147bea13b77ba8e9217b6eec917ad6c4607a896c6c7a602a277a48da4d79f881df79d6639179d5bbaf79798db379451cd178fcdb8b78a8601a7898ee53782a5a44781ae87d774b0b8676f32f3176894bc675f0e88675dd08c775b8e48f755c6771753aedff7529620274a104eb73d7d5bd73ca76d773786ded734ca97672d163bb72b49bde72773d21716f36b97152fc7370b69dbb704c138a6fd2c5e46e69792d6e001c016dde6a5b6db614b46d6409db6d11591e6bcbc89e6b35b9c66aa3d3676a3f6aa5699eb5da68d759da68cfddc168a88d72687b18b0686b259568520ab86793c9e8
  | 6, 6 => 0x9112fbf590e7a2bf90b6f7c0908b94738fe22bfa8fb077ac8f73a96e8f3895058f33de0e8f1935928ef6b10e8e95c2b38e8d550e8e3225828d8872998d35d3618d18bbd08d0f59138d010b178c57a29e8c5564398c09f6628b93f5ec8b881f068b7e0d718b6d3ec08b2240b98b0ab8998ab67f898a3879b38a2c7f3489fde68b896205f088ed18fe88a3bfab86874458861bdc8285e687b185b13bba85a8799285a15494855ce7f68554170484e5ce5084180b8f83611be28306215f82c9b91c828ca355825cf8c68216ff508216cb3881e1405881b24579819a45cc815a43848103aff980c2636d80a7aaeb80862e6e805112637fd1c8c27facb1dc7f5c6fbf
  | 6, 7 => 0xa3f02efea27f59c9a2211f32a15bf1e9a104d07da0edce0ea0b600f3a0a540c6a086b917a01a4bb19fe8c5ac9fcd83449f26db3f9f13b9a19ed5a1e09ed4752c9e491a6d9de217a39dbee2b59db5c53b9d7374de9d1b7c379cfc2fbb9cf1de599c85083d9c78866c9c6f182d9c32e32e9ba441969b8930459b75b4749b33b2b19ac057649abe59ae9abbb4769a4ba29299d89d04994fdd1f9935247799159743982caccf97eb2b1897284e7096f74e6a9624a9eb95b7bfd9956ac4cf9544ebbf9544ad6295446b019526a6fa951fc6fc94fc083494f031f194cba9ce9466319c9463f688939dc514939d2a1192b91f6e926ef19a923565c591f930c691cac9d0
  | 6, 8 => 0xb2256b1db1f6e51bb1e866deb1d4a944b1d01295b1acb7b7b19a3d48b16e78d1b1585529b121d910b0ffe03fb0d7ddccb0a0a057b09ab37db0170899afee52caafd3c2b0afc7bf89af6e7559af454310af447865aed6d8bbaed4e03eade3ef75ad974fb4ad5e81a9ad355925ad102a21ac5ad19aac0cdc62ac0039b6abbb7b45ab60ade4ab2943c6ab1f8df5aae2a80eaad76aceaad5863baa3bafc4aa13abe4a97da538a9608da7a8b8a817a8aafa12a802ad90a7fe2053a7b3f989a79af6dca76be051a76a1290a7528a70a744970ca6b12668a5c7c946a59c4114a560dfbfa5495af6a504b8d2a4ec59f0a4a2e97ea48554faa4408a4fa4229deaa40f033c
  | 6, 9 => 0xc3af6250c3a7bb0dc38610f1c364977fc3530b82c3404d2cc2e76725c278373dc207e762c1585d4ec12ae51fc0de455ec0b7a883c0b6fc19bff807b2bfb1c725bf70ed2bbf371f43bf19d2b4be68f109be39a3eabdfd6eebbdcdd3f2bd359fe5bd2dad64bcf43ec5bcc5a61cbc309783bb933541bac7af53ba8ec38fba87b596ba5d76deb983d707b95aa00fb905493cb8f6a99eb89b662bb86aa9a8b8123f44b7d10dbcb7824b96b71eaae6b70ef6beb6e0e68bb6d236f2b6c58d28b6babdaeb6937469b65a1708b63cb7d8b630bd59b5cb90a1b5be947cb584094ab5159c7cb4e0204cb454834ab4546948b4468460b4358ed7b318d1f4b2af62c2b2a72bd3
  | 6, 10 => 0xd56dd793d566dc3bd547195ad542db61d53eb3fbd5191dc5d3edb038d3e1b5b9d39f3501d3667cbdd35e4d75d328b862d2c3f2ced2a1e8dfd1ee9ad0d1b8d978d19c34bdd18ac562d1808a70d14ab3a6d1265ca0d1108e93d08e5637d073deffcfdbf361ce805619ce7abbe3ce255d57cd799eabccba0dc7cb819e20cb57a2bccb2b1964cabb7c77caa4ed89ca773394ca72ddc3ca5785c3ca17c5bec9e3158cc970d1abc9441014c9249b0dc889d3a7c854ae39c7e5a658c79228b9c76ec651c72df12dc6904aebc64fe0b7c604f278c59270bec57d89ebc57cf930c548c0bdc5317c14c4c875f7c446463fc445f22ac41a9206c3ef693dc3d2b0b2c3bd896f
  | 6, 11 => 0xe8db889ae8a08443e886540de8731424e7dce55de79f7493e775a0cae6fabc80e6b097d6e6a371f7e69301b4e5cab49ee58be1ebe588152ce44fa344e3e998a1e3bd3274e358194ce32b1bf1e322e90be305b339e2ad567ce26c6648e24dc954e201588fe17e8302e0e45e71e0df73dadee0a140ddfb2340dd552dc0dd42df12dd0e09e2dcff7a5adcfda536dcc5708fdcbf6c33dc980401dc8230a9dc3bffccdc284d38dc109c7fdbe0b210dba1ca09db88b969db7d6d18db6fc6fada31d221da15a5c9d9e82d9ad91c04a0d9129671d8e02909d8622333d85628b4d8147fb7d8111a87d7b35113d78f0ca0d782d475d70abf7ed5f0ad7ed5bd81bfd5917b44
  | 6, 12 => 0xfa8662b2fa69720afa59e84af97ddcd0f955dbb9f8600788f8468db1f8370be9f7f9edf0f7f36e65f7f3580ef7f019ccf78541c2f75be0e1f71b8c06f65c72daf62af15bf5fcdcbff5e78050f5c0b7d0f57c33f0f566d414f5535669f5484e39f528d932f4bf4b31f416d4f8f41570ccf4060a5bf400075af2f0e85df06b8351f0272a6ff019f4e9eff56cf5efc5925befb178faefaef486ef2e79fdee5eb3e0ee366ca7ee102225ed91cbb4ed7f6b64ed7cc5cfed6647c0ed5084bfed25366fed21053decaaf8b3ec8f6b8dec4bce40ebcbbedbeba245bfeb6f23cbeb3b5d68ead9fed5ea98c1adea9142adea8598c9e9cdeb16e989797be9394516e8f87cea
  | 6, 13 => 0xfff7e0a6ffe006bcffc573a6ffa0867cff982251ff9583cbff3355defec830f3fe8eb4ebfdf2d8f5fd1f4554fd14ccb8fca6e11cfc9f621cfc598357fc1fbb89fc0d98f5fbe03186fbad3f9dfaf37d65fa94737c
  | 7, 0 => 0x3f4aef843dc686ad3d1e363c3d122bef3bec846d3b21add63aedb9433a3920b639560944382a64c4376ebd5e3613a7df35a2162b353d5b6135282cf334b0675b3449160e33ef45013389f7aa333d02b232368bae31b2d2052f5d9dd12ef2ed1f2ef1088c2bd2d0792b60195d2b51647429203b23286a853e285c0ca02604ff962604b09824da543624d1834424a23b6822b91f2920a4daf3203fcfad1fb02f271f4f35021ed9dbff1eb7ffb71e5bd6291df41f551d7753dd1aec58d116922ca314bf9444116c52fd10f2c6dd0efad54f0ce1761b0c929a8908db3ab1081ff1500721a3b0068c1cf9064cd0ab05008e0f040cfbaa035615c8029a2f1601adee49
  | 7, 1 => 0x753aedff74c4859a7435773a73e114ac7349fc4e716c07107119a0fd70aaedde70a95f8d70a3c8e0702743746fe7412c6de96d676cf70aeb67d21a79678a17906789d93367355dc264faf62b6445e23763c55788632cce9062fc23916264d36561f5a37d615e616360daee845ffc34615db7102a5cfbab5a5c7da5845c43125c5b9e56c65a0c2fcf582bb38256d1e8f056ca886155a647b3551e853952c86e5152963e3450d5c16950877aae4e92b5e54e2f3f884d1bf0314ca555f84b8a48a24ade1a244aa6b0064a60144e4a52f27b49f09a2f4839fb3d48361457478019d0476e8dd346a0cb124591d547454535864469ffdb43f8f2ea405a87083f7715a5
  | 7, 2 => 0x95d9df1a95ca04c9953e241094de89dd926e549d922be1e9921621d690ae1cda90787e328fe8ef918f7acbb68f72d9358f42fe9b8e75c3548db3d8e78ca2a2af8c0744c98be173a78b892d638a576b158a162ded894b575688ffe97f88d8a03a8881e3a9881df0838803c04d867828c086106df4854a93288490b120843c10ec83b3a4a2826f7c13822ac2bc821ac2458190c1f080fbef4280c2636d80291b467f699a7d7f52ebe37f2b46ba7f0effb67ecc14807e1233137e00a7167c1570417bd738727bc2d1097bb96c0c7ba5b9787b8e08bf7ae4a0467a77f52b7a0b0b1979f9255a79af3e61799836ff7997b64179437d3178b97cdc778e86c77730bd53
  | 7, 3 => 0xbfeaaa19bef02484be68f109bdc9750cbd74bb3ebc069c53ba853fb3ba260d79b9e4a064b96c2c0cb88cdd4eb7d10dbcb7b198b5b6561217b5fbc3f9b596b269b4468460b3e34eb2b094e50ab0404f11af4c4427af44a62bae812b9dadc41cebac5ad19aac2d596bac035886abe0b9aaab813c6daa2032e9aa167138a95b27d7a91bc137a8b563a8a810d4afa802ad90a7880732a5aba88ea56de433a5483231a4fb9270a4e714b0a36d1df4a2e924d0a2d38208a2bdbc63a2211f32a13f2c24a083e2c39eb0c21e9d7045359caf2c039c9cb1949c70ed1d9c244d5c9b9d27c99a99da0a9a70e9a59a11dfbc99f8937b99d7548a98fb49109702ae02968b1dfb
  | 7, 4 => 0xecda6b9eeb2c5fc4ea9a969dea3a3d45ea1b298ce83b893ce6806c0de68055b6e5706a31e4b520d0e3f3d1bce3557a99e2e2002be134458ce0df8bbee0a22b2ae055cab5e0558b69e04ac285e0001360dffd92c2de431dc9de3e76a2ddf01033dd90ddf9dcd6fc8cdc09c377dbdd8267db792df3db1c6935da30ee49d9fc2173d9659b4bd91e4055d9129671d7688642d406ebb5d23d0c77d1e516f4d17881afd123fdc2d08e5637d03882d6cf6e2906cee48dedce255d57cd701acfccd99f4dcb9b078aca7c37baca074a17c9e3158cc8b69a9dc7c1e07fc76d26b1c740361dc6e3265cc68b2db5c60ce4f9c47dab26c41e78ecc364977fc150f076c07b9878
  | 7, 5 => 0xfeca8b7ffc2948fbfae8cc12faa4ce17faa12cd1f936ae44f7f9edf0f733fb5af71b8c06f568284ff54fe774f48ece42f403a4d8f3a35356f0f2ef39f0daeb4ff0d11dc4ef68d5a4eead8c43ee6d0464ed659347eceb6012
  | 8, 0 => 0xd9129671ce6e74ccbd718b95a2d3820890ae1cda738457f572c90e9470f5edef6eb618ee6c570b8d5ff904b85f37eb865e4c709a5b8408934dfe97dd4bdd62d04b88a90248992d77478019d03a17464a203fcfad1e8c6bf619f5616b135e80ec0d66d9a7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xd6e2cf0dd01ddfd6deeb9adfdedfd6eee2
  | 5, 0 => 0x36264bc8da9d4eb945f67c47bae2d5f8abdc89c55ac04bc890374b7078c558d97e78d7deb61dc5066e1b3a383e9bfaec02f665fc0679bc4ae91c37ab355a756
  | 5, 1 => 0x6222bcb3e18bbc6556ea815fb0a5ec8e8e5dd7b3a3aab367c05b5459998a9058706b6780efb38792c3d9cb569265b78c78e6e575db10eb006a81ec695fcb6eeb
  | 5, 2 => 0x8ec39194bdb7c25692c4895a5f8b6d8ecb8ee3dd538362ed67928dd884d1c38ece41b69decd2e40667bc809256035d629289bb915c71b5908eda727f5f545603
  | 5, 3 => 0x98599555cc0d962f90d36756cda6ec5e6ae067d512a256e8be88a78d5aba085e7ca79284bcad
  | 6, 0 => 0x3f2a506c2a4b271f67940f4dc1484d57344179b44530ab910e0f0e1a316d1f1a731527494e6c288e1b961c79ac0cb273116f01222c9f6c4e901630784155156f
  | 6, 1 => 0xf601f3d9648221f4e34a8280c5b5e152a3b6c0c270a2b5b371403650730268232af940223421f1615a8c25a95404e060f94604e433a7c24433d2f27b21a7342
  | 6, 2 => 0x6bb91a1c915173b14227001fb2c5775d162c682c226c744e13644105606b77210f2a7e4d6c6f0a731c43142a97126b28c143af3f382c6156274e262c684e73ad
  | 6, 3 => 0x40332a1f3030720f4b0c4b3fafa56e4b1a9ea6c15b2b4b0a91421c0f4a1f9668646c283b603f41a73c570e18156fa56e772c0207421c056c421643ac4377207e
  | 6, 4 => 0xbf6ca872892c797a96b5a7c10176193f0e0e8542941c0f486c421c411682773aa94b2627579806af0a661b570f2f2a390ba8637e43a52309ad8d2c2aae262c6c
  | 6, 5 => 0x1fa5ae0f3d2a0c0c2a570f3f124b42b442c660ad79a891a7374326602579b56112426f274ea61c722b1c6576824133144b790a2f39a01c2a2faf6f0cb5023742
  | 6, 6 => 0x315e8e306e0f1d86c10c2a0c4b011b2f79011a641f3f6eb21a422c2f608d1a730157796c3f12166b431f5343ab5434252f4d392c06031c6b40582bb80e530768
  | 6, 7 => 0xb3a869ac0c2d1ac1260f790a60433f12880c16c13f422c26b2345c23572c301a046f66686cb60f514c1a437e5c28095da6371c271c731e28b12c4b1f2f532741
  | 6, 8 => 0x946003483f72420c8830054dc16eca52279590041f4e42541a721f647868300daf1e2bae306c432c1273688669935e4e430f126c2c1f07b1a890303477301639
  | 6, 9 => 0x667e2c7043b36c1f5a2a3f43ad6c2a4d3a2d2858882765100e1c77736f27684373534d3d267c30a79b3d1c512f261ca857938d3d27732bc11ab5267a011e2809
  | 6, 10 => 0x7c2baf8f827e43164e0c28121b8f682a225a4d7e1f7d7495541e27b06848032fa82a4926b40e4da435921a3457c10e6f2aa1af40261e284bc777b28f6f3db65c
  | 6, 11 => 0x6f1e77b17d12050aab3dafb68e8826264b634e3f191f4d285f223d2743a895262ca62943260b0056770a264e9023b41f5d8926086f901b05af770f34956f551b
  | 6, 12 => 0x7e001eaf0f2c7c12872c2d2c0a43be0aac137e1f34683f433d36282a4d151fa5c9301e0a7927264257477640922a6f77380f1a4230421c4fae1f792e6c7e463f
  | 6, 13 => 0xa81a7d772607573e76af1e7d0a607e5c5a89ac5b57
  | 7, 0 => 0x3d25022810022b32063f4b28304e0205054201061a1730200620064210302632061a024d0611171a2d064e2005104016012a030026273209003244261f0232
  | 7, 1 => 0xe4f300a022d091a44060230202d102a4d350535322b4332060202023d2d4235092d0925051c4032053d25020206092d4f054e3225012d2e09174d0606441732
  | 7, 2 => 0x25060206004421004b0705003510350e00064e06324f20420535004f00062d0202064402090a1c0117441e0340030132090f3500280a002b060c0910004f35
  | 7, 3 => 0x16060c021720170109151743001632002c00264f004d1f072a3f17060232404420000a1e440209020644004436321c0e10104f3d050c002820271001054f0044
  | 7, 4 => 0x3210264b35320607151720061726320205000605271735320127433244002702063508321e4f1720000f02322d3f172006092606152632020127443201270120
  | 7, 5 => 0x35104f02002b01024b4e320044274f324b273200062d
  | 8, 0 => 0x8070706020507070207070005070602070705070005000007
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_298 roots_298 6 s ws hint
  | 2 => checkCutEntry dom_375 roots_375 7 s ws hint
  | 3 => checkCutEntry dom_460 roots_460 5 s ws hint
  | 4 => checkCutEntry dom_506 roots_506 4 s ws hint
  | 5 => checkCutEntry dom_525 roots_525 7 s ws hint
  | 6 => checkCutEntry dom_572 roots_572 7 s ws hint
  | 7 => checkCutEntry dom_586 roots_586 8 s ws hint
  | 8 => checkCutEntry dom_587 roots_587 9 s ws hint
  | 9 => checkCutEntry dom_590 roots_590 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_591 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_298 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_375 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_460 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_506 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_525 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_572 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_586 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_587 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_590 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_591 goalM u ys) : RunD dom_591 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_591 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 62 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 62 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 37 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 37 → Z 7 i = true := (range_split z7_0 z7_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 11 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 0 = true)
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
def RootG (s : Nat) := ((roots_591.map (· &&& dom_591)).sublists.all
  (rootCheck dom_591 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_591 roots_591 goal_591 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_591

theorem low_591 : Lower dom_591 roots_591 goal_591 10 := S_591.noCircuit

def dom_592 : Nat := 0xffffffffffffffff
def goal_592 : Nat := 0x33ff6aaa33ff5aaa
def roots_592 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_592 : Lower dom_592 roots_592 goal_592 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 4, 12)] (by decide +kernel) (by decide +kernel) low_591

def target (x : Fin 6 → Bool) : Bool := (3746830694244899498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_592.testBit r.val = true →
    roots_592.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_592.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_592, Avail mask256 roots_592 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_592 hfan 0 roots_592 roots_592 rfl hsup0
  set out := (execN C.gates roots_592).getD C.output 0
  have hout : out &&& dom_592 = goal_592 &&& dom_592 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_592.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_592 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_592 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_592).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_592)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_592).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_592 &&& mask256 = dom_592 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_592 = goal_592 &&& dom_592 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_592, hd63, hout]
  have hncT : ¬ IsConst dom_592 goal_592 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_592 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_592 roots_592 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_592, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_592 roots_592 0 roots_592 from rfl) hwsD
  have hL := low_592 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126925__k11_aux

theorem PEqualNP.Outside.V_meta_126925__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746830694244899498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746830694244899498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126925__k11_aux.upper, PEqualNP.Outside.V_meta_126925__k11_aux.lower⟩
