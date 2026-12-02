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
namespace PEqualNP.Outside.V_meta_126555__k11_aux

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

def dom_57 : Nat := 0x40004000400040
def goal_57 : Nat := 0x40000000000040
def roots_57 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_57
def pairsG : List (Nat × Nat) := [(38, 54), (22, 54), (38, 6), (22, 6)]
def r1sG : List Nat := [0x26, 0x16, 0x26, 0x16]
def r2sG : List Nat := [0x36, 0x36, 0x6, 0x6]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x161616060606, 0x262626060606]
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb3db1ffe4441d91b21ffa8d8
  | 3, 0 => 0xb3db1ffeabd2bb2c4441d91b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe2e4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000800000000100000001000000000200000002000000000400040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_57.map (· &&& dom_57)).sublists.all
  (rootCheck dom_57 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_57 roots_57 goal_57 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 4 := S_57.noCircuit

def dom_69 : Nat := 0x44004400440044
def goal_69 : Nat := 0x40000000000044
def roots_69 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_69 : Lower dom_69 roots_69 goal_69 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40004000400040, 50, 54)] (by decide +kernel) (by decide +kernel) low_57

def dom_115 : Nat := 0x50005000500050
def goal_115 : Nat := 0x40001000000050
def roots_115 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_115 : Lower dom_115 roots_115 goal_115 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40004000400040, 36, 38)] (by decide +kernel) (by decide +kernel) low_57

def dom_123 : Nat := 0x50005000000000
def goal_123 : Nat := 0x40001000000000
def roots_123 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_123
def pairsG : List (Nat × Nat) := [(52, 54), (38, 54), (52, 36), (38, 36)]
def r1sG : List Nat := [0x34, 0x26, 0x34, 0x26]
def r2sG : List Nat := [0x36, 0x36, 0x24, 0x24]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x262626242424, 0x343434242424]
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb6bce3ddb407756719a061ac
  | 3, 0 => 0xb6bce3dd36bbf0fc19a061ac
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
  | 0 => 0xa000000000000100010000000000800080000000000005000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_123.map (· &&& dom_123)).sublists.all
  (rootCheck dom_123 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_123 roots_123 goal_123 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 4 := S_123.noCircuit

def dom_142 : Nat := 0x55005500550055
def goal_142 : Nat := 0x40001100000055
def roots_142 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_142 : Lower dom_142 roots_142 goal_142 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 32, 34)] (by decide +kernel) (by decide +kernel) low_69

def dom_153 : Nat := 0x55005500000000
def goal_153 : Nat := 0x40001100000000
def roots_153 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_153 : Lower dom_153 roots_153 goal_153 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000000000, 50, 54)] (by decide +kernel) (by decide +kernel) low_123

def dom_270 : Nat := 0xa000a000a000a
def goal_270 : Nat := 0x2000a0000000a
def roots_270 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_270
def pairsG : List (Nat × Nat) := [(17, 49), (17, 1), (51, 49), (19, 3), (51, 35), (17, 33), (19, 35), (17, 3), (19, 49), (19, 1), (51, 33), (51, 3), (17, 35), (19, 33), (51, 1)]
def r1sG : List Nat := [0x11, 0x11, 0x33, 0x13, 0x33, 0x11, 0x13, 0x11, 0x13, 0x13, 0x33, 0x33, 0x11, 0x13, 0x33]
def r2sG : List Nat := [0x31, 0x1, 0x31, 0x3, 0x23, 0x21, 0x23, 0x3, 0x31, 0x1, 0x21, 0x3, 0x23, 0x21, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x111111010101, 0x131313010101, 0x333333010101]
def goalM : Nat := goal_270 &&& dom_270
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
  | 0 => 0x13053fffef5c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd5d408298d8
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_270 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_270 goalM u ys) : RunD dom_270 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_270 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_270.map (· &&& dom_270)).sublists.all
  (rootCheck dom_270 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_270 roots_270 goal_270 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_270

theorem low_270 : Lower dom_270 roots_270 goal_270 4 := S_270.noCircuit

def dom_308 : Nat := 0xaa00aa00aa00aa
def goal_308 : Nat := 0xa200aa000000aa
def roots_308 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_308 : Lower dom_308 roots_308 goal_308 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 51, 55)] (by decide +kernel) (by decide +kernel) low_270

def dom_431 : Nat := 0xc000c000c000c
def goal_431 : Nat := 0x80000000c
def roots_431 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_431
def pairsG : List (Nat × Nat) := [(34, 35), (18, 2), (34, 2), (19, 3), (51, 35), (18, 3), (19, 35), (34, 3), (50, 35), (19, 2), (50, 2), (51, 3), (18, 35), (50, 3), (51, 2)]
def r1sG : List Nat := [0x22, 0x12, 0x22, 0x13, 0x33, 0x12, 0x13, 0x22, 0x32, 0x13, 0x32, 0x33, 0x12, 0x32, 0x33]
def r2sG : List Nat := [0x23, 0x2, 0x2, 0x3, 0x23, 0x3, 0x23, 0x3, 0x23, 0x2, 0x2, 0x3, 0x23, 0x3, 0x2]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x121212020202, 0x131313020202, 0x222222020202]
def goalM : Nat := goal_431 &&& dom_431
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc40555c9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c00000000c0000000c00008000800080008
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1b657fbd4a58
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x454400039f9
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_431 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_431 goalM u ys) : RunD dom_431 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_431 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_431.map (· &&& dom_431)).sublists.all
  (rootCheck dom_431 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_431 roots_431 goal_431 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_431

theorem low_431 : Lower dom_431 roots_431 goal_431 4 := S_431.noCircuit

def dom_446 : Nat := 0xc000c000c000c0
def goal_446 : Nat := 0xc00080000000c0
def roots_446 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_446 : Lower dom_446 roots_446 goal_446 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80008000800080, 38, 39)] (by decide +kernel) (by decide +kernel) low_57

def dom_460 : Nat := 0xcc00cc00cc00cc
def goal_460 : Nat := 0xc00088000000cc
def roots_460 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_460 : Lower dom_460 roots_460 goal_460 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 34, 35)] (by decide +kernel) (by decide +kernel) low_69

def dom_468 : Nat := 0xcc00cc00000000
def goal_468 : Nat := 0xc0008800000000
def roots_468 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_468
def pairsG : List (Nat × Nat) := [(50, 54), (51, 55), (38, 39), (38, 54), (34, 35), (51, 35), (34, 54), (50, 55), (38, 55), (34, 39), (51, 54), (38, 35), (51, 39), (50, 35), (34, 55), (50, 39)]
def r1sG : List Nat := [0x32, 0x33, 0x26, 0x26, 0x22, 0x33, 0x22, 0x32, 0x26, 0x22, 0x33, 0x26, 0x33, 0x32, 0x22, 0x32]
def r2sG : List Nat := [0x36, 0x37, 0x27, 0x36, 0x23, 0x23, 0x36, 0x37, 0x37, 0x27, 0x36, 0x23, 0x27, 0x23, 0x37, 0x27]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x333333232323]
def goalM : Nat := goal_468 &&& dom_468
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
  | 0 => 0xb4a3090c1422ebdd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x45cbd7cffbb60449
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_468 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_468 goalM u ys) : RunD dom_468 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_468 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_468.map (· &&& dom_468)).sublists.all
  (rootCheck dom_468 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_468 roots_468 goal_468 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_468

theorem low_468 : Lower dom_468 roots_468 goal_468 4 := S_468.noCircuit

def dom_469 : Nat := 0xcc00cc00cc00cc
def goal_469 : Nat := 0xc00088000000cc
def roots_469 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_469
def pairsG : List (Nat × Nat) := [(50, 54), (51, 55), (38, 39), (38, 54), (22, 54), (34, 35), (23, 55), (23, 7), (18, 2), (34, 2), (38, 6), (19, 3), (51, 35), (22, 6), (34, 54), (18, 54), (50, 55), (19, 55), (22, 55), (38, 55), (34, 39), (38, 7), (22, 7), (51, 54), (34, 6), (38, 35), (23, 39), (18, 6), (51, 39), (18, 3), (19, 35), (34, 3), (19, 7), (50, 35), (23, 54), (19, 2), (23, 3), (50, 2), (51, 3), (23, 6), (22, 2), (38, 2), (18, 55), (34, 55), (22, 39), (19, 54), (34, 7), (18, 7), (50, 39), (19, 39), (18, 35), (22, 3), (23, 35), (19, 6), (38, 3), (50, 6), (51, 7), (50, 3), (51, 2), (23, 2), (18, 39), (22, 35), (50, 7), (51, 6)]
def r1sG : List Nat := [0x32, 0x33, 0x26, 0x26, 0x16, 0x22, 0x17, 0x17, 0x12, 0x22, 0x26, 0x13, 0x33, 0x16, 0x22, 0x12, 0x32, 0x13, 0x16, 0x26, 0x22, 0x26, 0x16, 0x33, 0x22, 0x26, 0x17, 0x12, 0x33, 0x12, 0x13, 0x22, 0x13, 0x32, 0x17, 0x13, 0x17, 0x32, 0x33, 0x17, 0x16, 0x26, 0x12, 0x22, 0x16, 0x13, 0x22, 0x12, 0x32, 0x13, 0x12, 0x16, 0x17, 0x13, 0x26, 0x32, 0x33, 0x32, 0x33, 0x17, 0x12, 0x16, 0x32, 0x33]
def r2sG : List Nat := [0x36, 0x37, 0x27, 0x36, 0x36, 0x23, 0x37, 0x7, 0x2, 0x2, 0x6, 0x3, 0x23, 0x6, 0x36, 0x36, 0x37, 0x37, 0x37, 0x37, 0x27, 0x7, 0x7, 0x36, 0x6, 0x23, 0x27, 0x6, 0x27, 0x3, 0x23, 0x3, 0x7, 0x23, 0x36, 0x2, 0x3, 0x2, 0x3, 0x6, 0x2, 0x2, 0x37, 0x37, 0x27, 0x36, 0x7, 0x7, 0x27, 0x27, 0x23, 0x3, 0x23, 0x6, 0x3, 0x6, 0x7, 0x3, 0x2, 0x2, 0x27, 0x23, 0x7, 0x6]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x121212020202, 0x131313020202, 0x161616020202]
def goalM : Nat := goal_469 &&& dom_469
def NN : Nat → Nat
  | 4 => 12
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb4886c9da79ae70be59c01ab7d7cb9e9fc63ad49944465897dd237a83d6a7c35c557fa928545bce1ee9b8df0da591b3
  | 5, 0 => 0xf1abf7cbbdf3db0ea63e698887aae4424abc1d93443a29171039053c
  | 6, 0 => 0x32a0c701
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x73204dc954dc724d4324c970494304db974d6324dc944dc964da974d9714
  | 5, 0 => 0xd97325d987350d73240973040dc9740d94340d9634
  | 6, 0 => 0xd9734
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00cc00000000cc008800cc0088cc008800880088cc008800000000cc000000cc0000cc000000000000c000c000c000c0c000c000000000c0008000c00080c0000000c00000880088008800880000cc000000cc0000440000004400000000cc00cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc7c14a6293b9562fffbfb5ff7cc7b9d3cfb320ff548318c3c781006210811003ffbfb5ff7cc7b9d3c78100621081100328581394066c24dc004002000228040c28181194044420d028181194044420d08d3220dd548218c200404a008338462c00404a008338462c383eb59d6c46a9d0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x30173c06569fd07f735ffc57f6ffd8ff735ffc57f6ffd8ff30173c06569fd07f00002c04008fc05b00002c04008fc05bd1a3fc851dffe4df10033c04149fc05f5103fc0514ffc0df00002c04008fc05b735fdc53f67f18e6ffffd3fbff703fa48ca003a809002700cfe8c3f9a9602f80
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa102a1008100610261005102410000040003000200010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 14 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 14 0 = true)
def wireS (i : Nat) := if i < 14 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 14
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
  | 4 => 25
  | 5 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xec9a07f4d95870acbebc56efb972f4a3a438f6aca028d1a9922a384090559ab080751ade77da31527754303b74eb4d8171c2156a6543227d5cb8167e4c039dc843530c603e2e77bb3d201aff34d34ebb32a0c701309b542528b6f2a3188881800cd77857
  | 5, 0 => 0xfe7852c1c4b11d54c2e6f103c02f9debb7c0ca06ac555ecc9d2eec669b0ebcbc9341c96990aff97965bace254e5537164b1eb4684801a39638103c1235d0b83d32a0c7012df969af26288d391dbbc9d01cb7f829135d4ff212fab91d0ce90884
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x17718a487b59b454914632910
  | 5, 0 => 0x20000200202002030402004
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 16 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_69 roots_69 5 s ws hint
  | 1 => checkCutEntry dom_431 roots_431 4 s ws hint
  | 2 => checkCutEntry dom_446 roots_446 5 s ws hint
  | 3 => checkCutEntry dom_460 roots_460 6 s ws hint
  | 4 => checkCutEntry dom_468 roots_468 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_469 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_69 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_431 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_446 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_460 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_468 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_469 goalM u ys) : RunD dom_469 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_469 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
def RootG (s : Nat) := ((roots_469.map (· &&& dom_469)).sublists.all
  (rootCheck dom_469 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_469 roots_469 goal_469 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_469

theorem low_469 : Lower dom_469 roots_469 goal_469 7 := S_469.noCircuit

def dom_507 : Nat := 0xf000f00000000
def goal_507 : Nat := 0x2000b00000000
def roots_507 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_507
def pairsG : List (Nat × Nat) := [(48, 49), (34, 35), (34, 32), (51, 49), (51, 35), (48, 32), (34, 33), (48, 33), (50, 35), (50, 49), (50, 32), (51, 33), (48, 35), (34, 49), (50, 33), (51, 32)]
def r1sG : List Nat := [0x30, 0x22, 0x22, 0x33, 0x33, 0x30, 0x22, 0x30, 0x32, 0x32, 0x32, 0x33, 0x30, 0x22, 0x32, 0x33]
def r2sG : List Nat := [0x31, 0x23, 0x20, 0x31, 0x23, 0x20, 0x21, 0x21, 0x23, 0x31, 0x20, 0x21, 0x23, 0x31, 0x21, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x222222202020, 0x303030202020, 0x323232202020]
def goalM : Nat := goal_507 &&& dom_507
def NN : Nat → Nat
  | 2 => 1
  | 3 => 9
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5aea6ea4
  | 3, 0 => 0xd89e6c11b1d06f24a91324e26e8b09b35aea6ea430aac0922ae55c3e22ae90f804175f51
  | 4, 0 => 0xd89e6c11d223bd6cc7bc584bb1d06f2456cc34b520867d7410ea3e5504175f5100b1e9f4
  | 5, 0 => 0xb1d06f24
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x5103
  | 3, 0 => 0x972309753951040b6530510309743092130987309513
  | 4, 0 => 0x9723b9754975240975397504a9754976540951397534
  | 5, 0 => 0x9753
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000c00000000f000a00000000f000000000000e000a00000000c000c00000000c000000000000a000a00000000a0008000000008000800000000500050000000030003000000000000f00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffdfb9dfb9cf18ef5ecf1888188818881877e710a12046
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x331b7bdb22097bdb111200007bdb331b11128424eeedddf6
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_507 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_507 == dom_507) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_507 goalM u ys) : RunD dom_507 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_507 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
def RootG (s : Nat) := ((roots_507.map (· &&& dom_507)).sublists.all
  (rootCheck dom_507 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_507 roots_507 goal_507 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_507

theorem low_507 : Lower dom_507 roots_507 goal_507 6 := S_507.noCircuit

def dom_508 : Nat := 0xf000f000f000f
def goal_508 : Nat := 0x2000b0000000f
def roots_508 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_508 : Lower dom_508 roots_508 goal_508 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000, 2, 34)] (by decide +kernel) (by decide +kernel) low_507

def dom_509 : Nat := 0xf000f000f000f
def goal_509 : Nat := 0x2000b0000000f
def roots_509 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_509
def pairsG : List (Nat × Nat) := [(48, 49), (34, 35), (17, 49), (17, 1), (34, 32), (18, 2), (34, 2), (51, 49), (19, 3), (51, 35), (16, 0), (48, 32), (16, 49), (34, 33), (17, 33), (16, 2), (18, 3), (19, 35), (48, 33), (17, 3), (19, 49), (34, 3), (50, 35), (16, 1), (16, 32), (50, 49), (17, 0), (34, 0), (18, 0), (50, 32), (19, 2), (19, 1), (51, 33), (50, 2), (51, 3), (48, 0), (48, 35), (16, 3), (16, 33), (17, 35), (18, 49), (18, 35), (34, 49), (18, 32), (19, 33), (18, 1), (34, 1), (17, 32), (50, 33), (17, 2), (48, 2), (50, 3), (48, 1), (51, 32), (50, 0), (51, 1), (19, 0), (51, 2), (16, 35), (18, 33), (48, 3), (50, 1), (19, 32), (51, 0)]
def r1sG : List Nat := [0x30, 0x22, 0x11, 0x11, 0x22, 0x12, 0x22, 0x33, 0x13, 0x33, 0x10, 0x30, 0x10, 0x22, 0x11, 0x10, 0x12, 0x13, 0x30, 0x11, 0x13, 0x22, 0x32, 0x10, 0x10, 0x32, 0x11, 0x22, 0x12, 0x32, 0x13, 0x13, 0x33, 0x32, 0x33, 0x30, 0x30, 0x10, 0x10, 0x11, 0x12, 0x12, 0x22, 0x12, 0x13, 0x12, 0x22, 0x11, 0x32, 0x11, 0x30, 0x32, 0x30, 0x33, 0x32, 0x33, 0x13, 0x33, 0x10, 0x12, 0x30, 0x32, 0x13, 0x33]
def r2sG : List Nat := [0x31, 0x23, 0x31, 0x1, 0x20, 0x2, 0x2, 0x31, 0x3, 0x23, 0x0, 0x20, 0x31, 0x21, 0x21, 0x2, 0x3, 0x23, 0x21, 0x3, 0x31, 0x3, 0x23, 0x1, 0x20, 0x31, 0x0, 0x0, 0x0, 0x20, 0x2, 0x1, 0x21, 0x2, 0x3, 0x0, 0x23, 0x3, 0x21, 0x23, 0x31, 0x23, 0x31, 0x20, 0x21, 0x1, 0x1, 0x20, 0x21, 0x2, 0x2, 0x3, 0x1, 0x20, 0x0, 0x1, 0x0, 0x2, 0x23, 0x21, 0x3, 0x1, 0x20, 0x0]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x101010000000, 0x111111000000, 0x121212000000]
def goalM : Nat := goal_509 &&& dom_509
def NN : Nat → Nat
  | 3 => 29
  | 4 => 253
  | 5 => 362
  | 6 => 69
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfcbcbe19f895af70f08022e0ebee1054e6375338e2fc6ecedb2b0a0fc93ab4f4c816b5f7c74bc48cb887c785b56970dfb2886a35b07e110b9c7b322697fab924912396fb871b4a27839df1386f89050f6f33f1126c814761596e93364e54e44e4bef74282d05fea5221bf61f0bab0fec04950f09
  | 4, 0 => 0x4cbe93674c0d05e94ba47cab4ad5d1a64a595b0a470177b246610aa045473c5844b803f542f79964350472b4339318ee3372b1603355ed983319d5863180b1cb30adeb292fe3454c2dc9b9052d80539f2d1528992acf533c27a4d5a526539b4225fd27802596b9f8255d8eab2484913024088376236b2dd422956c8b2103dcf01f9f9eb91f0005e41eba9a6d1e8c61bb1e8bd4481d0da50d1c1a67091bdfa1291b5c7eeb1aa6542919b4ccdc182ed8f4165034dc15318a1b14a187ea12bdc6ec12a847421274b8b311a32614113eb56310ada9fc0ea37c8f0cb7d8f10b459d4d090e806907bbc6da06b202b504bfa1de046b6b040447c17b02b0f7a200204199
  | 4, 1 => 0x895b31de8749bb6e85165bcf84ef0c2b8415f455831c1f1a82fda91782c73f42828eb810803b8aae7fd413f77facb5f57f1e3dbb7f16fe7f7eb8d3087e94fd4e7d8e83227d0ca5557bcff3087b85af5c79b07d527730fa5b76af1c8e743c5c287075d4557031852a6f4370646ef015cd6eb253196c40f8286bd6811b6aebfe8c6a40b4e16a184b8e69d3fc636721a3e06688f1b6648a897164894d6e62301fbb613e3e7860f6255c5f7c9d035f106a045eeabdcf5d93df4f5d04b0785cd58e7e599692a8592c3baf591f143c588d35085736568857284fbc56d11521544e508c53affeaa5300f74952ceb2e85267d6c150b6e3d14f572caf4e3033994da0c9d8
  | 4, 2 => 0xbe235d5fbdb23703bd45ff19bd0578f3bb19f8a0ba833894b72b188db6a7f02cb6a14b96b678b3ecb674c190b66a4e95b62173a3b5144f14b16ff80bb1690bdab0d721bcb089d339b02ed43cb01738c9afd10177aeff6ff4ad30d235ac6ea74eabdcd627aae1a43fa8dc4334a8b5795da7e74b54a7bbcbf1a4586315a39a9821a27f4c1aa23b5c08a0ff62eba0c85f5d9d3d0f5a98059c4d97f8be06974399ee96f7cd9e96ccb81696436d7295dc865195c9493e95483c39950a374493fa1c8c93da58d693472c2b92ed84a490c846a28fa2eb528f6bc0778eeab3728e398d908e266fdf8d7cd00f8d6523a48d124bd58bf6db298b7104368b4c94f28a6abddb
  | 4, 3 => 0xff133c28fe935b19fd8081aafc64b796fc234e5afbc76f9efbb0ec56fa683385f9c2b8d2f7c64b1df58480cdf35d0cbdf1b5450fef937307ef875c71eed7cb72ee095dceed673436eb60133ceb57bc48eb270c62eaff35f4ea7bce3ae8d7f94ae8c032a8e7f6adaee46ebaeae3be379ae262a9e1e1a86014e1350089e047ac41df146188dedc5203de938e1dd87ec93cd839a436d8360556d7151d97d7122039d5537c22d06e9581cef5f35bce8b806ccc260c0acb0fdd5cca8da015ca2c6d54ca110cbac8c6a1a0c822433fc6c31b45c68dc2f0c56898c2c40fbfcac0303a29bfc57927bfa97e4dbf13c534bf0c76c2bed64da5
  | 5, 0 => 0x31de17f131b9c0d0318817e3311d0a0f30f0d0132f2ce4c72e77519e2d7eeb8f2ad412cc29d48988299344c229553fcd2819c8d727939e58272162c8265718ae241dd647238780b22335bbfb22e687f522a13ab6217581652150945821361591209c83ea2074fbe51ff98fe71fd8e2411f9e99441ecc6ba61e6ddaeb1dc04d801d29f7eb1b17f89e1a2f5e22193c8760186ee2df16dee19816cbff4913d1d55b13a9657c1369464412ae339412705c5f110e1328110a4051108aeeef0f885b460d0f8b7c0cc59cb60ab08a610a07eb5d0920a4cd0894eeb206bce00e06b202b50589fc7a0505720804b37722046daf2a03921db90322c19302c9f56f0020dfb0
  | 5, 1 => 0x570ae54656a45ac755d5ed2355941e74554176a4549d841a547a45c9544698cd53f2f4f95378fe2a51c67f9851a20fb9515552cd51508ce1511ddf4850d0dc9950a4889f4f3695ad4ef2245d4ee3eddd4e3ffb534c3b4a3f4b84845d4ac056814a7353d24a066d534975ccb8496f37a3493cd41a48fc12c4483f51ca46a8e15845cceebe45b1cdd945a5aee044f67d1643bb71ab429e89fd41488f79404b58913f6f65f73f412cd33e846e373e8311f23ddc35b33dab70bc3bb626923b9e5b7f3b61fb7b3b181b803ab2f41a3903092b385401ca3826e5703817499737e5a0aa377a92d6377932b3373c8de13709298035e2306a354b01ba33833e1a31f8fca9
  | 5, 2 => 0x8b4c94f28a62448a89ed58d989dedcd088c0a66188a84b90887fcd9487d236878759bc4485ddecf8855514438544d0b78507592884ef0c2b8403cfc083290e408281f29482631d9a8223b521822244cd801c20157faabad77d8e83227c6e173f7c45457a7a8a56417a74d697786b6a717863cdea75d86cb075814eac7323010772499e3372248a2071d8bdd07072a3327000dec36e95b5e86c37fa596bc7f1266a40b4e16a151a6b69a355fc66d7cb5b6680790f665fea6e63d22e3863a2090c638661e86234c2da6022f0485f84b5225f0c8ce35e4240145e1b597c5d686e0d5d4480455cd05c305b50fa145affedf45ad7ce9059d686f158856f7357ff9880
  | 5, 3 => 0xbbb138c4bb7c8dffba97f218ba726241ba612f91ba593820b9ca29bdb95605a8b723bc04b6e75c00b6a7f02cb5d25c25b5c47e8ab5ac3b0eb48869b0b48541f8b4201f38b414d97ab3710c00b2e1dba6b17835bbb089d339b03ff33eafd44010ae3fbfc1ae2ae0e9ae27b931abd6b4deabc8d743a9113757a7e236faa5d55a30a541197fa4efc3bda4d2448ba2529836a0cdd0c3a07055cf9fd885019df9c63b9cd102099bf50f6f9b2ac5559a7047fc99f4b566983bd00a95dcddba94cd3c8e94ac8ee8946b4a2294639c0194310c3e93972c9f921e31b390bd5862901278278f05d4578e0dc15b8e06133a8db7fbda8c7d99db8bcf0e948ba2597e8b64e1ef
  | 5, 4 => 0xdf034cfddefd89b0de658806de3d56c9de2d4aa2dd369f56dce78d33db3210d9da104136d95c86f2d8a5c436d807ff3fd7dfce02d7395942d70fffb9d6d9168fd697d1c9d656168bd51f281ad507a5b6d4d48812d3aa1820d242ad52d22dcb0bd0b23a56d089f61bd03a4902d01bdb6acff60f9fcfd39a9bceee3335ceaa3398ceaa1cefcc86883bca747972ca746339ca54b18fca51619dca05954dc99886d8c863e8f4c85603e8c800de81c7be7703c707e43bc6f6c7cfc68e4ed4c628ff74c4c7c328c454df67c416da72c2500651c20ec18bc1f87b21c0beb858c030c60dc027b284bfeba107bf04a2d8bec71a68bd7f42a1bd262380bd0578f3bc220751
  | 5, 5 => 0xfe99476bfe4dcc65fda915a6fd3a3503fc4dab01fc01deb1fa6fc3bdf76f7aa7f6b38b35f69f299bf67a5edef5f2ff34f4dedb2af49835d0f47b7e3ef3cc76ddf2218ce3f100ec3cf056026ef01e6e07f01cd617eefbb32dee3aad09ea6b02b4ea38e03ce995750de8e3c66fe81ca887e7a0a34ce76da126e6648648e607d4f3e55b1277e337ec46e2dec926e29cdd76e2863da8e1b850e3e0b1ec23e06dc9fddfe85121df7847ee
  | 6, 0 => 0xd5eca9dacff8645bc5df4773c3998ea4c10e83c3bde43e61ba593820b226600aac06dc38abc8d743a5c47456a32e8ad0a2e4aad5a20b34f1a0cf98809ed5b8d59e9958d19e7bf3cf9c3a6681983bd00a97f1f00f95dcddba9129212b81a6b237816d06fd7b4929707190d9a1623c53125e6bb8f05c480d9359d686f1598abaa157b2db94515552cd4fe937dc4e89c82c4b5405dd459eb59a44f67d16448259014213af593fb195513f412cd33bb6269239540c8a385685702e5ade292d7eeb8f2d63caaa2a6be8d127fd5562272162c826366b08236823631fd8e2411f979d7b1d78ca63193a14b416dee1981695019d147fef4812860f9d09277e3602c9f56f
  | 6, 1 => 0xf1b9e82ef033eb2fe55b1277dda4fc05dc4a32a1
  | 7, 0 => 0xa20b34f129c5ac2a23682363
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 44
  | 6 => 52
  | 7 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x673e3630067604e3653617094006d67523006737113006737313006744313007e774c3007e674a3006740363006760103007e6b543007e774e3006749373362317094006737273
  | 3, 1 => 0x603717094002215093006744273006a6756300673e3230075674e30067604130067503630073603c3006b43363006751363006759443007c3c363
  | 4, 0 => 0x6760372b40067544336400443837094006d676544400756743234006743361b400674e4400400443823094007e3730094007e773c23400756744234007e674523400746760434007e67654e4007e3023094006d6737164
  | 4, 1 => 0x7e674023400754423094007e6752364006d674137400674437014007e4523094007e6744104007c603c374006760362d4007e673f234006765442f4006d6741234007b6744364006743322340073676044400746044094
  | 4, 2 => 0x7e674b444007e73653c4006765372f4007e6741364006e674323400676537194006744220a4007e674f444007e6740374007467440c40075443709400756756234007e671c0e4007e4537094006d6744224007e673f374
  | 4, 3 => 0x6a6744374007e672116400706760444006744221540067522300400676622164006a6744234007e773b234007e67471c4007e676541400676023164007e6c67564006e6743374007e706752400675e44234006d6744324
  | 4, 4 => 0x7e231709400674437064006741230040067232215400672a231640080674e44400664323094007e6741224006037160940023160900400674423064006766231740067523700400604436094007e2216094006f6744364
  | 4, 5 => 0x7e674e444007e6723184007e672923400676044424006737160c4006d67441d47e653717095006744360c40067561c004007e674d4440067413700400726743234006737221540067372a164006743361c4007b673c374
  | 4, 6 => 0x67603c374007e673e374007e67230f400756723164006744210040067603c234007e673e234007e674e434007e6737184007e6737294007467601640067653d374006765442a4007e5d440940077664323400706743364
  | 4, 7 => 0x674437034007e6743204007e6751374006d674423400654336094007e674837400674423034006765372a4007e4e4409400676444224006760432e400676536174006d6744334007e7c3c374007e6751234007e7158444
  | 4, 8 => 0x7e6b43374007e67541b4007e674425400674437194006760372c4007e6750234006d6743234007e673c2140060442e094007e6b432340067442f234006760371a4007d674336400443622094006d674437400674423194
  | 4, 9 => 0x7e67371240060372e0940067442e0c4006760432d4006d4423094007e67531c4007e231509400675843364006743360b4006760442d4007e67411d400603c37094007e6750374006d6743374006d6756444006743230a4
  | 4, 10 => 0x7e6741334007e231609400796744234006744231e4007b674337400676044244007e675a444007e674c44400676036164006760372d40067443222400673c370c40067605c4440067605d3c400756744224006d4437094
  | 4, 11 => 0x7b44370940075673c234007e6740224007e67413740067603b3740075674421400674323154007e674123400726760444007e6744284006744371e4007e674c434007e67651040067372e0c4007467603c4007e6723144
  | 4, 12 => 0x672317154007e6737284006760432340075672e234007e675d164007e4435094007e6756414007e5237094007567441f40075673c374007e52230940067633c37400672216154006743361d4006f664422400675344364
  | 4, 13 => 0x7e67541c4007e674321400006722153007e674e16400604437094006d673e374006044230947e372317095006d673e234007e561c094006761442e4007e4137094007567372e4007e41230940067443d234007e675b444
  | 4, 14 => 0x675643364007e4421094007167604440067603c3640067574337400726765434006744230c4006761372e4007667442240066442209400604337094006744372a40067362216400676037174006765432440067442a234
  | 4, 15 => 0x7c6744364006760442b4007e674e41400756744344007e78674e4006d6744364006743370c4006760362e4006d672316400433623094007e674e1c400673623174006744370c4
  | 5, 0 => 0x7567443747e6743231657e6733231657e65372e0957e6758442e57e6765432d57e7067441d5007567442347e7d673c3757e676243235746765440057f67442e2356d674437235787567442357e6744231657e674644235
  | 5, 1 => 0x7e4439230957e4423160957e6f67443757e7467653c57e4644230957e6737231657e6765442457e6f67442357e6765361657e6744331c57e6765372d57e6752442357e6737331657e6744230e57e673c370b57e67655d3c5
  | 5, 2 => 0x6744371d0057e4439370957e6743231c57e67653b3757e6756443657e4437160957e7067443357e6744412357e6756231657e6757443757e6967442357e7867442357e6764442357e4644370957e7267654456744231d005
  | 5, 3 => 0x8067443c2357e6747442357e44231c0957e7067432357e67442e1d57e3723160957e6744373557e7067443757e4436230957e7867432357e6743371c57e6756441c57e6744352357e6744413757e7067442357e696744375
  | 5, 4 => 0x676037164676044433750067231600467604437335674433230057e7844230957e6747443757e44371c0957e7067433757e7467604457e70675644500676044364007e67221647e6741372357e6744332257e676543235
  | 5, 5 => 0x7e704437095007e4323094676537160057e67443c2357e7567442357e674442235007e67231747e6544230957e7044230957e6744230957e784437095006766432347e78443c2357e786756235007e442309467656044365
  | 5, 6 => 0x7e6543370957e673a231657e67433c2357e672b23165675644230057e6765371757e6744332e57e7467231656766442322567444336235676665433757e6756442257e6743230957e6744423757e6744322357e654437095
  | 5, 7 => 0x7e67442c2357e7167654457e67653c3657e673a371657e67372b165675644370057e6744231a57e776744235007e675d4447e6758442357e6755442257e4423220957e67442e2357e6744370d57e74673716567664437225
  | 5, 8 => 0x7e6743370b57e6765362e57e6e67442357e675f442357e6723161557e776743235674337362357e6744372c57e443c23095443723090057e67432e2357e6744231357e6744371a57e6758443757e7d67433757e443722095
  | 5, 9 => 0x7e67442d2357e5844370957e44370b0957e6744370557e44372e0957e6744230257e74676543500676543364007e674e4447e6744230557e442e230957e7d44370957e6e67443757e6765442b57e6758433757e443c37095
  | 5, 10 => 0x7e67443b2357e4423090556765603c3757e6744262356765442e005007e67231540067603c3747e7367654457e67432d2357e7465440957e6765372b57e67603716574674423005006760442e47e675d443c500674436224
  | 5, 11 => 0x6d67443747e766744235006760372e47e6644230957e443709055706d67442357e67443726567653c370057e6736231657e6723160e5756744372357e6743231d57e675344235006d67442347e675d584457e6765362d5
  | 5, 12 => 0x7e7867231657e67371c1657e6c67443756765372e0057e44231d0957e7267442357f6765442e57e6744361c5706d67443757e67231c1657e6c67442357e7467584457e67433b2357e674e443c57e6743371d57e675344375
  | 5, 13 => 0x674423160057e7a67442357f6765372e57e7067371657e4437260957e6744221657e6743332357e7067443657e6765231657e7067231657e6967371657e4426230957e44371d095007e67231647e6744332357e696723165
  | 5, 14 => 0x7e6755442357e6723160957e7067654457e6760442e57e6f6744225007e23160947e444323095007e6744354007e67523747e4433230957e6723221657e6744231757e67564423567664443235007e6752234007b6744374
  | 5, 15 => 0x6744231c0057e6537160957e67603c3757e6737160957e7067412357e4437230957e673c23165673723160057e654436095007e3716094007e67412347e6743231757e675643235676044373657e4437330957e673722165
  | 5, 16 => 0x7e7067442257e4337230957e564423095786744230056744371c0057e6d67442357e706741375006760442347e673c371657e6737231757e7d6744365007e67561c47e78674422567664337235007e67413747e675643375
  | 5, 17 => 0x7e6754442357e67372e165676544230057e5644370957e7167442357e6758443657e6744360b5706744230057e6744230857e6d67443757e6723160b57e6867443757e6744230a57e6760372e5006760443747e672e23165
  | 5, 18 => 0x7e673c371c567654443365676560433757e6754443757e6743231b57e7867442158067653c375006766442247e716744375006760433747e673c231c57e746744335706744370057e6723161357e6765444257e675837165
  | 5, 19 => 0x7e6754433757e67653c2357e6744370757e443709045004423090047e78673c3757e6744220957e6743371b57e67442b235007e44220947e6754432357e6744230757e442309045007e67442147e7467651657e78673c235
  | 5, 20 => 0x7e674e443756760443c3757e6765432e567443c230057e6766231657e7467564457e67653c3757e78672e2357e7b67443757e67443c2257e674e44235674423090057e4423090857e6744372b57e74674323500674336234
  | 5, 21 => 0x7e67371d1657e65442e0957e6765371a57e744437095676044372e567442e230057e6744361d57d6744370057e4423090757e7367442357e67231d1657e67442e2257e744423095676543373657e6744231557e7867372e5
  | 5, 22 => 0x7e6765442d57e6737231557e653c370957e676044235675844370056744370b005007467604447e6765372c57e44370907567605844375
  | 6, 0 => 0x7e67432347e67564437236007e676544235007e706744235007e78674437500007e6744234007e786744235007e6744371c57e67654437366007e6744231c5007e6737231657e674443372367e67443733236007e674436235007e674437165007e674423165
  | 6, 1 => 0x7e6744372e5007e67442e2357e6765443c376007e7d6744375007e67443c375007e674437095007e67443c235006744372300500007e4437094007e674437225007e67442309500007e4423094007e674423225007e676543375007e676544375007e706744375
  | 6, 2 => 0x7e67371647e78674437236007e67443733500007e6723164007e674443235007e6744332357e67443736236007e6744371d57e67443723166007e6744231d5007e676644235007e7467654457e676558443767e676544372e6007e675844375007e6744370b5
  | 6, 3 => 0x7e7467442357e6744372e23600006744230047e67443c3723600007e67442247e67443723096007e443723095007e675644375007e674337235007e6756442357e70674437236007e6765371657e67654443376007e6744372357e67654437336007e676544365
  | 6, 4 => 0x7e6765372e57e67664437236007e67653c375007e6765442e5007e746744375
  | 7, 0 => 0x7e674437235007e6744374007e6744234
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x200030002000320002000200021000f0001000f10001000f000f10001000100010000f000f000f0000f0000000f0000f000000000000c0000000c0000a000f000f0000a0000000a000050000000500003000f000f000030000000300001000f000f00000000f000f
  | 1 => 0x500040000000050000000f000f5000000050000400040004000440004000000003000f0003000f3000f000000003000b0003000b30003000f000f30003000300033000300000000300010003000130000000300002000e0002000e2000e000000002000a0002000a
  | 2 => 0x80008000f000f800080008000880008000000008000000080000700070007000770007000000007000300070003600060006000660006000000005000f0005000f500070005000750005000f000f5000500050005500050000000050004000500045000400050000
  | 3 => 0xc000400040004c000400000000c0000000f000fc0000000c0000c000000000000b000b000b000ba000f000a000fa000f00000000a000a000a000aa000a00000000a0008000a0008a000800000000a0000000a0000a00000000000090009000f000f8000c0008000c
  | 4 => 0xd0008000d0008d0005000d0005d0005000c0000d000500050005d000500000000d0004000d0004d0001000f000fd0001000d0001d0000000d0000c000f000c000fc000e000c000ec000c000c000cc000c00000000c0008000c0008c0004000c0004c0004000c0000
  | 5 => 0xe000c000e000ce000c00000000e000a000e000ae000a00000000e0008000e0008e0004000e0004e000400000000e0000000e0000e000000000000d000d000d000dd000d000c000cd000d00050005d000d00000000d000c000d000cd000c00050000d000c00000000
  | 6 => 0xf0005000f0000f000500050005f000500000000f0004000f0004f0004000f0000f000400000000f0003000f0003f0001000f0001f0000000f0000f000000000000e000e000e000ee000e000c000ce000e000c0000e000e000a000ae000e00080008e000e00000000
  | 7 => 0xf000f00080008f000f00000000f000e000f000ef000e000f0000f000e00000000f000d000f000df000d00000000f000c000f000cf000c000f0000f000c000c000cf000c00000000f000a000f000af000a000f0000f000a00000000f0008000f0008f0005000f0005
  | 8 => 0xf000f000c0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x280800408400c000280800408400c1414447809a4bc535d16bbf8d59fdd2d1414007801849c014d02ffe0ddbbf57e0000440008202052000044000820205200004400082020524d02bbe0d59bd52c000000000000000000004400082020524d02bbe0d59bd52c00000000000000004d02bbe0d59bd52c4d02bbe0d59bd52c
  | 1 => 0x305d441a2a6428537d5fbbfaf7dfdd2d3c5d2b7a33c59c2128496f023a612072204944022a6020521416c4f80dacfc5f1014441808242853141680f8058cdc0d5d16bbf8d59fdd2d141680f8058cdc0d1014001800040801141680f8058cdc0d141680f8058cdc0d0002c4800c28605e0000440008202052000280800408400c
  | 2 => 0xcfa2bbe5d59bd7acc3a01005c012038082a0000500000280c3a01005c01203803c5feffa3fedfc7f305d441a2a6428533c5fabfa37cddc2d284bef823e69607e204944022a6020523c5d6f7a3be5bc733c5d6f7a3be5bc737d5ffffafffffd7f3c5d6f7a3be5bc73305d441a2a6428533c5d6f7a3be5bc733c5d6f7a3be5bc73
  | 3 => 0xaae96f073a6122f2a2e944072a6022d2efebbbe7f7dbd7acebe93b07f25303a0a2e9000722400280d7b690fdc59edf8dc3a2d485cc3a63de82a04405082022d2c3a29085c41a438c82a0000500000280c3a29085c41a438c82a0000500000280c3a29085c41a438c82a0000500000280dfb6bbfdd59fdfadc3a05405c83223d2
  | 4 => 0xfffd3b7ff3d79fa1fffd7f7ffbf7bff3fbfd7f1ffa772bf3befd6f7f3be5bef3b2fd441f2a642ad3fffd7f7ffbf7bff3ffffbbfff7dfdfadfffd3b7ff3d79fa1fffd3b7ff3d79fa1ebe97f07fa7323f2ebe97f07fa7323f2ebe97f07fa7323f2a2e944072a6022d2ebe93b07f25303a0ebe97f07fa7323f2ebe97f07fa7323f2
  | 5 => 0xebebff87fe7b63fea2e944072a6022d2ebebbb87f65b43aca2e9000722400280ebebbb87f65b43acebebff87fe7b63fea2e944072a6022d2ebebbb87f65b43aca2e9000722400280fffd7f7ffbf7bff3fbfd7f1ffa772bf3befd6f7f3be5bef3b2fd441f2a642ad3fffd7f7ffbf7bff3befd6f7f3be5bef3b2fd441f2a642ad3
  | 6 => 0xffffffffffffffffbefd6f7f3be5bef3b2fd441f2a642ad3ffffffffffffffffffffffffffffffffb2fd441f2a642ad3ffffbbfff7dfdfadffffbbfff7dfdfadffffbbfff7dfdfadb2fd001f22440a81ebebff87fe7b63feebe97f07fa7323f2ebe97f07fa7323f2e3ebd487ee7a63dee3e95407ea7223d2a2e944072a6022d2
  | 7 => 0xf3fd541fea762bd3b2fd441f2a642ad3ffffffffffffffffffffffffffffffffb2fd441f2a642ad3ffffffffffffffffb2fd441f2a642ad3fffffffffffffffffffffffffffffffffbfd7f1ffa772bf3b2fd441f2a642ad3ffffbbfff7dfdfadffffbbfff7dfdfadb2fd001f22440a81ffffbbfff7dfdfadffffffffffffffff
  | 8 => 0xfbfd7f1ffa772bf3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe9f1fd49bf947c9d289175418294708dfffffafffdefef7af3fee82efda98d78c16088083d000c10fffffafffdefef7afffffafffdefef7a4c219ad121466a12160e02b6406b8362bfdf72ffdcefe76a3c9972f580ef630ac366880a7d008c70fbfff86ffdaded78e9f1f849bd846c18f3fee82efda98d78b3de602edca98568
  | 1 => 0xb3de602edca98568000000000000000002060002400080600000000000000000ffffffffffffffff4c219fd123567a97fdf9fffdbfff7f9ffbfffd6fffbdfdfde9f1fd49bf947c9d48219d4123147895c1608d083f101c9500000500021010853e9f77f7c2fff3ef0c0117d1025672873c9977f582ff738f
  | 2 => 0xb7de62bedceb876a140802b4006b030204000290004202020000000000000000ebf7fd4bff94fcfd48219d4123147895e9f1fd49bf947c9d2a977543c294f0ed0801154102147085fffffafffdefef7aebf7f84bfd84ec78f3fee82efda98d78c366880a7d008c70402088002100081002060002400080600000000000000000
  | 3 => 0x2060002400080600000000000000000b3de602edca9856800000000000000000000000000000000fdf9fffdbfff7f9fffffffffffffffff4c219fd123567a973c9977f582ff738f0c0117d102567287140807b4027b1387040007900252128700000500021010850000050002101085f7feeabefdeb8f7a160e02b6406b8362
  | 4 => 0x140802b4006b0302c366880a7d008c704020880021000810c366880a7d008c7040208800210008100206000240008060f3fee82efda98d78c16088083d000c100000000000000000fffffafffdefef7a3e9f72f7c0efe36a160e02b6406b83620400029000420202140802b4006b030202060002400080600000000000000000
  | 5 => 0x160e07b6427b93e704000790025212873c9977f582ff738f0c0117d102567287140807b4027b138702060502421090e5000005000210108500000500021010850000050002101085d76e8abe7d6b8f72562e8ab6616b8b72c7668a9a7d428e7244208a9021420a12160e02b6406b836204000290004202020400029000420202
  | 6 => 0x40208d0023101895c3668d0a7f109cf540208d002310189502060502421090e500000500021010850000050002101085e9f1fd49bf947c9dc1608d083f101c95000005000210108500000500021010853e9f77f7c2fff3ef1e0f17f7427ff3e70c0117d1025672873c9977f582ff738f1c0917f5027f73870c0117d102567287
  | 7 => 0x5c299ff5237f7b974c219fd123567a973e9f77f7c2fff3ef0c0117d1025672870c0117d102567287d76e8fbe7f7b9ff744208f9023521a97160e07b6427b93e70400079002521287160e07b6427b93e704000790025212873c9977f582ff738f0c0117d1025672870c0117d102567287140807b4027b1387c3668d0a7f109cf5
  | 8 => 0x4c219fd123567a97
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1220600000244080000040818000008102000000c20600000184080000028818000005102000000820600000104080000010818000002102000000000600000000080000000008000000000
  | 1 => 0x3018406000602880c000c0110180018022020001098406000023040c00002608180000491030000092204000012040c000024081000000e103000001a206000003040c000005081800000a102
  | 2 => 0x6800a40600d000880c011826101801300c2030009098406001112080c002024901800380a2030007004406000d120808001824901000284c203000500c404000a00880c001401101000180e203
  | 3 => 0x2a11a06181961300c3032c26014606580c130c0c01a0249018034006203
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
  | 2 => 2
  | 3 => 12
  | 4 => 188
  | 5 => 332
  | 6 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x936587254b8789a0
  | 3, 0 => 0xe60d1095df29059bd810e0fbce299d55b1591d38a1220dc99811632e7f80c2567b1783f66732bf275ff41b6f33398671
  | 4, 0 => 0x49a2465d47a6184045b1cdd94588975a44e09ab94299d1604213af5941107ce14104d0c740da8fd43ed9fb883dbd2e973be65de73bb626923b61fb7b3ab2f41a3a29c7de388b3a733709298035e2306a33cc3f1733c1537132dd00552efb4a342d63caaa2d5354432c4e61222ae219f72a38de8b29c5ac2a29819e01289dc16d27c8025d276236ac256e9f84251fa53b24a7ecb723db043223985ab82368236322d0e6482221dee71f07de9e1d511b371b05eb171aa906d7191ad84418aa55d71862abca170b32c31271b00312052303104fbe3e0f14337d0d0f8b7c0cbb02e60b81530d0b1ea8aa0b1d2aa50a104fe208c544d9065d7a1f04a7d54803b2c71b
  | 4, 1 => 0x9e5646cd9c76e7419b994c909a9863479a4086d6983bd00a97bac07f9667ef06963720859397f40091dcabc490b811f08eb35b248b80f3ac89ed58d98967e33988d40a9a8608439e85236ae584221fe6838fd012830a5a72822d7bcf81e338237fefeeba7faabad77dc4971f7d4e14277d29f7767bd3ab0278bd2e7476cc6eaf75d86cb074e855427426e02073b9af907214d82a708f83477065e67f706205bc6e8acc7b6bd41cb76bc7f1266a047cf5693464356732bf27657693f063bf776d5e426eb15dee9c405dd7266d5d89dd9d5bb36cd9595e8010579999bc576e8e625727feb753f2f4f9524b642051b1b52e50bc2bce50033dcb4c0f56a04b542c67
  | 4, 2 => 0xfbc3a010fa6fc3bdf66a1909f52c0bb6f50be7bdf2bb231df0bb97a3f093fffeefe24c60ef5bfaaeeece82efeb19477beaac1957e828f1e9e5d5d0b5e53157c8e48ad369e414e4b6e3bfb389e3582e39e22134aae21eb970deeeefd9de2d4aa2de035488d95c86f2d859547ad7395942d6807fc0d1c0e48cd089f61bcf911700ced6f590ccfbf489c71e625dc68e4ed4c614db37c5df4773c10e83c3c030c60dbec71a68ba44d886b9cfe757b9310dc8b7c694a1b74313d1b6e75c00b5db9a26b3e74fbfb3ada82fb184f7d3afd44010af7e115faf1804f2ae3fbfc1adf61e9ea7e236faa1f6d5579f77d1699e9958d1
  | 5, 0 => 0x2ebd0aca2eb1dd072e5ade292d63caaa2cf37a212a9615452a15c19929ec471a29c5ac2a27fd556226fa0cb126366b0823a32dd4236823632194425f203d37441f979d7b1d45a50d1ce9c4a61c81b6e41ba424e01b4279041b36b9981a3c5e1e19e7777d193a14b418ef89d018e3986418cde5261767c91816e4944716ad47051627f86115e9190515bd67d41407fdb114005df31389eeb61323257d12860f9d11e8d23111a87d99104fbe3e0f373a010f14337d0d9365110ce45db00cb5412d0c84fabc0b4af4d20b397d830acb37f109804a5a09277e3608d4d87d08d00727067e687706777b70062771f50620c5ce04dbf4bc0397bdca02e8b6690014a89b
  | 5, 1 => 0x55a59637554fad245523914e53b6b5fb532d31da5310b6c552bc3f8e5278a8ac519825e1500245bb4f9a5ce14f7ee2094e9cda914e89c82c4e81f6364e7e00484d592d344cc50d4d4c2d6ca44c0f56a04be1740b4b5405dd4b33e6b74a18fa7249d849ad49ad3c98482c3f6545cfe3dd459eb59a457f77b244d65df044864eef448259014439be7a4408f983437ac0e6434fb3d14213af59414cdce541107ce13ff72d7a3fc8ca953fb195513f767e913ed9fb883ed3d79b3eb18a913d6a2bf63d1e17913b9141d33a69141f396b41ce39540c8a3918f5ca38568570383ba0b8370ca32f36c08eca3598506f3533b90c33c15371335102e831319b933032124f
  | 5, 2 => 0x8c3b75bf8a9d759d8a7c561189a0df4988df7b5b867c2a408608439e85bfa21282ea756b827d3f488223584581d4eb5b81a6b23780a6d72c7edf20c87ec156b17e19ebd77be36a7e7b8c80e87b7762947b4929707b0f9cb27a6d9eaf79a258e27912d54b78a726fa788198017833f4f877ee626877bc6310775d491c7551ae5d74f33eaf7412987673930a3a71d66c3171d6616c7190d9a16f05525e6ef425966c4d749f687f412b65e23de9656a15aa642e5ad26385a7d36331dae5623c531261ae82db61707de6615d76bb5dd0d20b5dc175435d46a63a5d03ab2e5cd4521e5cc92392598abaa1596e3f8c588826f857f5aea857b2db9456a6226755dc6ad0
  | 5, 3 => 0xc8ad8f18c82db640c5ef539ac5df4773c5a3b5c2c4c5f80cc35d74d3c2ff0db2c2c4c4b5c10e83c3bfb7845dbf91cad3bd7d0d16bbcee089ba7da7ffb959fb96b71f844fb6e07514b69d7c05b6199046b5882720b4fd33adb4adf15ab28e8a05b226600ab16ed5b2b02c6ffdac44feeeac06dc38ab9ea246ab4d4c84a8d1601ca8501355a7898e70a6360dc8a5f020e0a589bdeca32e8ad0a20b34f1a1f6d557a08f16c99ff51d9e9ed5b8d59e9958d19e4f78d69e2ff6329c3a66819b994c909b0a17af987bba7a97f1f00f972d23f796b145b492a36f8191e26eb690cf9b30903c65978f23feec8ef2cfcc8ec227988e828ad88db7450b8d6c2f8a8c45e6ba
  | 5, 4 => 0xf1c61295f1b9e82ef1178445f0966903f090664dedcb29eded5544a8ed52a035ecc20f0fecb63afceb6889ceeb5c5f67ea32dd86e95dff93e838b165e815d9aae70f74eae6f5176ee658b235e645d9e8e48ad369e30076cce2f6a780e23db5fde22caf4fe228b961e1733a86e0c071cde0689804df00444dde9bb5ccde3d0a1edda4fc05dcde0887dc991eb9dc786bc5dc4a32a1dbe02d36dbcb309adb863ee5dacda980da62e906da0b0f3dd9020779d8a2bb86d6807fc0d6312362d61ae2fed5eca9dad5049d06d2a47eb2d2960687d1366992d0d20239cfdaeebacec171bbcea7143fce5e6748cc3cd03acc387dc0cb2380d3cb0a2b0acad8e0cbca997632
  | 5, 5 => 0xffc33d07ff04f5bcfce89614fb648355fb09cac1fa29ffa4f9b71fd4f8d591faf69acc33f68b0d4df3b2cd6ff3334fde
  | 6, 0 => 0xf9ec3afef724a98fe92fc4e4e49a92e5e0df64a0de3d0a1ed5049d06cea7143fcc3cd03ac329607db7f71e18a6a066f09e4f78d69a4086d697dd2642837452c7818bc7f77edf20c87881980177ee62685e1feca05ce01bac548fbb68531efa2b4d4a25cd4ae3d7b644864eef33c153712acb9d0729c5ac2a18e39864163daf9811a87d990dbcb03509463f3002e8b669
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x8e3
  | 3, 0 => 0x9729a3123d50d2ccca
  | 4, 0 => 0x6b840b4046022610086205c09021c1191106c440108372122300204010505c09c1019444170a111fc42866042204004
  | 4, 1 => 0x8c010049d72328198270a0022b071000404101c8400a100404a10110200270220402c11c12600102300486a94a10191c
  | 4, 2 => 0x980990000004000844061b01a0072100072102170012c22112102f0a7b8001094204478a85c0a970000400200b
  | 5, 0 => 0x1002441041040c005808540200400408884408001204100210410408428400210428810c08400604b040040100008102
  | 5, 1 => 0x11510201c04100040030010410e01001601728400044200410105c11120a042102100300082104104215004104644417
  | 5, 2 => 0x4110454a2822040800004ce28410000004a00610269c01004800410412110004a0844001810441020a1000280007100
  | 5, 3 => 0x5c600400004104428011505c10041000411004110110a04800430100114210220b64034404e1105c202140410000a004
  | 5, 4 => 0x10a01571028200000011042110e4000001042000820040420003c010120010a104040002700008110101500004000
  | 5, 5 => 0x401006100121284
  | 6, 0 => 0x4202004084084000082008102102004000102102043088081084
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 39 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_270 roots_270 4 s ws hint
  | 1 => checkCutEntry dom_431 roots_431 4 s ws hint
  | 2 => checkCutEntry dom_507 roots_507 6 s ws hint
  | 3 => checkCutEntry dom_508 roots_508 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_509 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_270 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_431 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_507 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_508 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_509 goalM u ys) : RunD dom_509 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_509 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 29 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 29 → Z 3 i = true := (range_split z3_0 z3_24)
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
private theorem z4_216 : ∀ i, 216 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 253 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 240 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 253 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96))) (range_split (range_split z4_120 (range_split z4_144 z4_168)) (range_split z4_192 (range_split z4_216 z4_240))))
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
private theorem z5_360 : ∀ i, 360 ≤ i → i < 362 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 360 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 362 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168))) (range_split (range_split (range_split z5_192 z5_216) (range_split z5_240 z5_264)) (range_split (range_split z5_288 z5_312) (range_split z5_336 z5_360))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 69 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 21 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 69 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
def RootG (s : Nat) := ((roots_509.map (· &&& dom_509)).sublists.all
  (rootCheck dom_509 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_509 roots_509 goal_509 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_509

theorem low_509 : Lower dom_509 roots_509 goal_509 8 := S_509.noCircuit

def dom_545 : Nat := 0xf000f000f000f0
def goal_545 : Nat := 0xe000b0000000f0
def roots_545 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_545 : Lower dom_545 roots_545 goal_545 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 38, 39)] (by decide +kernel) (by decide +kernel) low_115

def dom_555 : Nat := 0xf000f000000000
def goal_555 : Nat := 0xe000b000000000
def roots_555 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_555 : Lower dom_555 roots_555 goal_555 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000000000, 38, 39)] (by decide +kernel) (by decide +kernel) low_123

def dom_556 : Nat := 0xf000f000f000f0
def goal_556 : Nat := 0xe000b0000000f0
def roots_556 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_556
def pairsG : List (Nat × Nat) := [(38, 39), (21, 53), (52, 54), (52, 53), (38, 54), (22, 54), (23, 55), (23, 7), (52, 36), (20, 4), (21, 5), (38, 36), (38, 6), (22, 6), (20, 54), (52, 55), (22, 55), (20, 53), (38, 55), (21, 55), (21, 7), (23, 53), (38, 7), (22, 7), (20, 6), (23, 39), (20, 36), (20, 5), (52, 37), (38, 37), (21, 37), (23, 54), (22, 4), (21, 4), (38, 4), (23, 6), (52, 4), (23, 5), (20, 55), (22, 39), (21, 39), (20, 37), (38, 53), (22, 53), (21, 54), (20, 7), (52, 39), (52, 6), (52, 5), (38, 5), (21, 36), (22, 36), (22, 5), (21, 6), (23, 37), (23, 4), (20, 39), (22, 37), (52, 7), (23, 36)]
def r1sG : List Nat := [0x26, 0x15, 0x34, 0x34, 0x26, 0x16, 0x17, 0x17, 0x34, 0x14, 0x15, 0x26, 0x26, 0x16, 0x14, 0x34, 0x16, 0x14, 0x26, 0x15, 0x15, 0x17, 0x26, 0x16, 0x14, 0x17, 0x14, 0x14, 0x34, 0x26, 0x15, 0x17, 0x16, 0x15, 0x26, 0x17, 0x34, 0x17, 0x14, 0x16, 0x15, 0x14, 0x26, 0x16, 0x15, 0x14, 0x34, 0x34, 0x34, 0x26, 0x15, 0x16, 0x16, 0x15, 0x17, 0x17, 0x14, 0x16, 0x34, 0x17]
def r2sG : List Nat := [0x27, 0x35, 0x36, 0x35, 0x36, 0x36, 0x37, 0x7, 0x24, 0x4, 0x5, 0x24, 0x6, 0x6, 0x36, 0x37, 0x37, 0x35, 0x37, 0x37, 0x7, 0x35, 0x7, 0x7, 0x6, 0x27, 0x24, 0x5, 0x25, 0x25, 0x25, 0x36, 0x4, 0x4, 0x4, 0x6, 0x4, 0x5, 0x37, 0x27, 0x27, 0x25, 0x35, 0x35, 0x36, 0x7, 0x27, 0x6, 0x5, 0x5, 0x24, 0x24, 0x5, 0x6, 0x25, 0x4, 0x27, 0x25, 0x7, 0x24]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x141414040404, 0x151515040404, 0x161616040404]
def goalM : Nat := goal_556 &&& dom_556
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 11
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3e54155
  | 4, 0 => 0xd74c5860d7433a83993ec859933b4b7d7c0ce32a753ed3e7475e9b27373a61bd200bf96a1d908b78
  | 5, 0 => 0xfc266a3ae31b42d9be21f810a6f38fbda524b4c8a47821cb806a49407a9ae8725b6ba7d54273bb2f276a83fa
  | 6, 0 => 0xc95b51820751df93
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xed23
  | 4, 0 => 0xfd654d7304fd634dcb64dca74b7104fd744fb614fa714f7314
  | 5, 0 => 0xdb704fdb8150fdb640fda74fdb7150fd7340fb814fdcb75fdb9750fb714fdba75
  | 6, 0 => 0xfdb74fdb84
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000f000000000f000a000f000a0f0000000f00000f0000000000000c000c000c000c0c000c000000000c0000000c00000a000a000a000a050005000500050500050000000004000400000000030003000f000f03000300030003010001000f000f00000f0000000f000000000f000f0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x403c4143044991dffdfbfbdfbbe7eeffdfbfbdfbbe7ee401c0101000810cada0cada2e538f1002040420441811ad808a982a120e08e4112ac23804c271beed53dc7fb3d403c4143044991d002040420441811ffdfbfbdfbbe7ee525f3525d1ac70effdfbfbdfbbe7ee002040420441811bfc3bebcfbb66e2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb4c5fc0f62fc97f7537fe0faffc4ff0001c40802fc07e0001c40802fc07e520f1c883ddf0f510051c0820dc0750001040800dc0747536fe07aff84cb8ac901f85007b3480c100084004934000100080004034effae3f7df23f8aadf0e377c220f0acbfa03f0dd03f80fffe3bf7fd03f814b3a03f09d03680
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x14206284085080081000c2041840430800510104206084081080821000000600008000080000
  | 1 => 0x260810e102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
  | 4 => 28
  | 5 => 36
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8c0d6b1f0ed10c8f0e99ac0e4ea1dcee285b1d2e26eafdcdce62061d9bea875d9596a56c95b5182b33561f89fbb02659bba364b96f0c98b95f9e4a7946569b389d5089e806a49405e02877b5b871989594ccf5658f2b2314273bb2f3a1cf84b363e081529e9b068233371560751df93
  | 5, 0 => 0xffa78dbaf8773c7bea4185d2e4ea1dcee26eafdce03465a9d84cadbdd4542435c95b5182c82f1839c7ac1b3ec1b0ffa9b8917683aa1b07a9a23dd798996235e68c71e2987fa86d047ae1fff67282a6dd714f09cc6561120b62e5a41961ef45ce60ab59e65bcba4743a1cf84b3a004db334cc0d5d33587bbb2a91fbe624ef16081dd5166316433bce115effbc0751df93
  | 6, 0 => 0x115effbc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x49c7162da7219e53b508039ea49d3062122
  | 5, 0 => 0x8003080e0000051800100000184200046001c0528c02
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 5 s ws hint
  | 1 => checkCutEntry dom_446 roots_446 5 s ws hint
  | 2 => checkCutEntry dom_545 roots_545 6 s ws hint
  | 3 => checkCutEntry dom_555 roots_555 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_556 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_446 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_555 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_556 goalM u ys) : RunD dom_556 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_556 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
def RootG (s : Nat) := ((roots_556.map (· &&& dom_556)).sublists.all
  (rootCheck dom_556 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_556 roots_556 goal_556 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_556

theorem low_556 : Lower dom_556 roots_556 goal_556 7 := S_556.noCircuit

def dom_583 : Nat := 0xff00ff00ff00ff
def goal_583 : Nat := 0xe200bb000000ff
def roots_583 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_583 : Lower dom_583 roots_583 goal_583 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 50, 54)] (by decide +kernel) (by decide +kernel) low_509

def dom_594 : Nat := 0xff000000000000
def goal_594 : Nat := 0xe2000000000000
def roots_594 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_594
def pairsG : List (Nat × Nat) := [(50, 54), (51, 55), (48, 49), (52, 54), (52, 53), (51, 49), (48, 53), (50, 55), (52, 55), (48, 54), (51, 54), (52, 49), (51, 53), (50, 49), (48, 55), (50, 53)]
def r1sG : List Nat := [0x32, 0x33, 0x30, 0x34, 0x34, 0x33, 0x30, 0x32, 0x34, 0x30, 0x33, 0x34, 0x33, 0x32, 0x30, 0x32]
def r2sG : List Nat := [0x36, 0x37, 0x31, 0x36, 0x35, 0x31, 0x35, 0x37, 0x37, 0x36, 0x36, 0x31, 0x35, 0x31, 0x37, 0x35]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x333333313131]
def goalM : Nat := goal_594 &&& dom_594
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x55072f5e302e61fc
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000000cc000000000000aa00000000000055000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x918b4a31422ebdd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7db478bf9f60609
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_594 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_594 goalM u ys) : RunD dom_594 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_594 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_594.map (· &&& dom_594)).sublists.all
  (rootCheck dom_594 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_594 roots_594 goal_594 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_594

theorem low_594 : Lower dom_594 roots_594 goal_594 4 := S_594.noCircuit

def dom_595 : Nat := 0xff000000ff0000
def goal_595 : Nat := 0xe2000000000000
def roots_595 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_595 : Lower dom_595 roots_595 goal_595 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_594

def dom_599 : Nat := 0xff00ff00000000
def goal_599 : Nat := 0xe200bb00000000
def roots_599 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_599 : Lower dom_599 roots_599 goal_599 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000000000, 50, 54)] (by decide +kernel) (by decide +kernel) low_507

def dom_600 : Nat := 0xff00ff00000000
def goal_600 : Nat := 0xe200bb00000000
def roots_600 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_600
def pairsG : List (Nat × Nat) := [(50, 54), (51, 55), (38, 39), (48, 49), (52, 54), (52, 53), (38, 54), (34, 35), (34, 32), (52, 36), (38, 36), (51, 49), (51, 35), (48, 32), (34, 54), (48, 53), (50, 55), (52, 55), (38, 55), (34, 39), (48, 54), (34, 36), (51, 54), (34, 33), (38, 35), (52, 37), (51, 39), (48, 33), (52, 49), (38, 37), (50, 35), (48, 36), (51, 53), (50, 49), (50, 32), (52, 32), (51, 33), (38, 32), (34, 55), (48, 55), (48, 35), (34, 37), (38, 53), (50, 39), (50, 53), (52, 39), (48, 37), (34, 49), (50, 36), (51, 37), (52, 33), (50, 33), (38, 33), (51, 32), (48, 39), (34, 53), (50, 37), (38, 49), (52, 35), (51, 36)]
def r1sG : List Nat := [0x32, 0x33, 0x26, 0x30, 0x34, 0x34, 0x26, 0x22, 0x22, 0x34, 0x26, 0x33, 0x33, 0x30, 0x22, 0x30, 0x32, 0x34, 0x26, 0x22, 0x30, 0x22, 0x33, 0x22, 0x26, 0x34, 0x33, 0x30, 0x34, 0x26, 0x32, 0x30, 0x33, 0x32, 0x32, 0x34, 0x33, 0x26, 0x22, 0x30, 0x30, 0x22, 0x26, 0x32, 0x32, 0x34, 0x30, 0x22, 0x32, 0x33, 0x34, 0x32, 0x26, 0x33, 0x30, 0x22, 0x32, 0x26, 0x34, 0x33]
def r2sG : List Nat := [0x36, 0x37, 0x27, 0x31, 0x36, 0x35, 0x36, 0x23, 0x20, 0x24, 0x24, 0x31, 0x23, 0x20, 0x36, 0x35, 0x37, 0x37, 0x37, 0x27, 0x36, 0x24, 0x36, 0x21, 0x23, 0x25, 0x27, 0x21, 0x31, 0x25, 0x23, 0x24, 0x35, 0x31, 0x20, 0x20, 0x21, 0x20, 0x37, 0x37, 0x23, 0x25, 0x35, 0x27, 0x35, 0x27, 0x25, 0x31, 0x24, 0x25, 0x21, 0x21, 0x21, 0x20, 0x27, 0x35, 0x25, 0x31, 0x23, 0x24]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x222222202020, 0x262626202020, 0x303030202020]
def goalM : Nat := goal_600 &&& dom_600
def NN : Nat → Nat
  | 3 => 3
  | 4 => 34
  | 5 => 58
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x92728769168a4204145b765e
  | 4, 0 => 0xe6367351e0ccaaf2d80945b6d6aa3a70b9e839bca4f533c49db9893390be6c24855347de8309dc9b6969c4dc59dbff085389388f50ba74274c257b20455a29e843bde6093e2d9ae53bd128b138fe5c7e383ad11331d3ab612f3acde52c568ae22be5dfae243db2a321f5664a1ef9137a13209f6212a75b190a9cdb32099e9a53073c36d305016e78
  | 5, 0 => 0xfe1fecc3f3146629ed308010d961d65ace525942c4e91263c1a5beb1b8341e77ac577529a8978f0c940318fc8c06a6ce8b9105b48637e6c3855347de820ff42c7e677a367830267a6f196f0564173db45fa243cc56c24aa956b080385389388f52db79b94f6b43d14d6f96b74ca2e0364b7449b64b5726633c73e4d33a3a13223a1d0d6c3849b4cc37a5a000351b3a8a32128d8531fc738d2ffe11062faf7c122dce361d2d18297923d0f0d5239e83f82354c54c21468b5f20f1ad1d208d9d231e8eef5f198d17140f53668f0dd9cc320a162b68087003d30574d098034d53330277c3580189ab7a
  | 6, 0 => 0xb3345e957e37fcfc7a51f06461dd6c034b7449b648e9e4403a3a132236f6bf7031b984491178283b003df1a7
  | 7, 0 => 0x27e14a88
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1d58e375a242401650e3
  | 4, 0 => 0x265d439009dc5d040268d019009a2409402875b59005d5402402340909009a0449402975a590099024440268174100a56510401d58d31009a34d14014409090099d3894
  | 4, 1 => 0x1740d111d591242502675739009a1409401e5d03500a5d590401d409090079124240267571d009a15d040268d025009dd5904029751290099024340267d0250099d6894
  | 4, 2 => 0x1024509008d74024
  | 5, 0 => 0x1d5d024250267174025026757401502575740250267502485026717409502675b59150009a344940007174024000990245401d6d744250009a35d0401d5d0080502999d409501d61744250267574d15
  | 5, 1 => 0x265d0305502675344950267574095000751242401d6174025000757402402999751050267564095026750309502695d40c502675734c502675749050267595d150268dd409502675740f50267574005
  | 5, 2 => 0x2695d409502675a5d1501d5d644250267974025000750242400099c409402675a5d6502799d5d050265d651050267585d050267512425000a5d591402899d6d750009a3409402691d5d0502671740d5
  | 5, 3 => 0x99d5d1242600099d6974026757590502675640c502675740b501d5d0302502671740c502999d5d050265d0245502675744a5
  | 6, 0 => 0x267575915a66757456675740d5026757412675740959a575741407574024026717412675b5d1599d5d125407574424
  | 7, 0 => 0x99d5d14
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x55005000000000550044000000005500000000000044004400000000440000000000003300ff00000000330033000000003300000000000011005500000000110011000000000f000f000000000f0000000000000c000c000000000000ff000000000000cc0000000000005500000000
  | 1 => 0xf100f100000000f000ff00000000f000f000000000f0000000000000ee00ee00000000ee00aa00000000ee000000000000cc00ff00000000cc00cc00000000cc000000000000c000cc00000000c000c000000000bb00bb00000000aa00ff00000000aa00aa0000000055005500000000
  | 2 => 0xff00cc00000000ff00aa00000000ff004400000000ff000000000000fc00fc00000000fc000000000000f300f300000000f300f000000000f3003300000000f3000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x75d7daefb17a67d7ddffeefbbfe7fd54d798eda13a2393999e6661ad45c51091806400100016d4e7e8bbbee7fc44461889a12a23844461889a12a2386d4e7e8bbbee7fc44461889a12a2389ebdbd7ccf9f98b96b5997cc51b80b9ab9a5744e95983290866021ac45c4290866021ac45c4290866021ac45c4
  | 1 => 0x65465a8bb16a67c694a66833ae47f4614242833060674404200812020230bbb9e7765ed5dc792b18174441180392b181744411803bbb9e7765ed5dc7bbb9e7765ed5dc792b181744411803290866021ac45c4210042021040444c6661999e52ba3aab2867125ec5dc68220011044018027ddffeefbbfe7fd
  | 2 => 0xfffffffffffffffd6f799fde53ba3bfffffffffffffffd6f799fde53ba3bfbfbe7f77ef5ff7d2f381f56431a3365465a8bb16a67c65465a8bb16a67c44461889a12a23844461889a12a238
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x801000080704651000000000504051000000000504051000000000504051000000000504051fffff3fffa8bfacbbfd63fbaa0af28280940310008828821002c80202700821002c8020270063c813e59803988200800210000808400010041001080d7f6b3cefa83784440290045081084821002c80202700
  | 1 => 0x9e37eeda67fe777dff7ffdeffff7f79c37ec1a67fc67708014c10057c0737deffd37fdfd8ff7deffd37fdfd8ff28094c31057c87bd7f6bfcefff77d744029c0455f50d700000c00057405344029c0455f50d704028c0045f4057fffffffffafbfaefffffffffafbfae7deffd37f8f98ae821002c80706751
  | 2 => 0x6c0bdc3555fd8ff7deffd37fdfd8ff28094c31057c87b28094c31057c87bdc37fc1e77fd6f708014c10057c073bfffeffbeffef7fbc3fec3b67fce7fbbfd6ffbaf7ef7b28094c31057c87b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840000091020001841400061020001440800041000000841400021030000840800021000000001400000040000000c0000002000000040000000
  | 1 => 0xe01881438022050d12080828062020a008814280220206008808004d10500124414004910200120414004810200120400000e1050002840c000a102
  | 2 => 0x9103881644062058c03881630062058c008815244820211130814380a205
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
  | 3 => 2
  | 4 => 59
  | 5 => 112
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x767a04bf0860065c
  | 4, 0 => 0xf6c530eaf3146629ddea945ad5574514d3dfdebed13bdea3cd5b6b4fc2c09776beee22c7bb20303bb7a5761cb5857178ac3a51d6a8b0a5f4a6d08977a07282449d7ff68a98856c168d6a4abc8d004a5f820ff42c81e5290577e9650374fd551e70e213356bb3b25168b3122b655cf17e61dd6c0361211d1a5fd3834f5f9400c05d97713853f7919c4b5726634813d2b13cd9b3e73a3a132236f6bf7036849bc235f4185731b790d62fd5b8af2b60d0032903c91627f3437627e14a88207079d01e37448519f3ef20198d171418977d080f53668f0dd9cc320b5e086d087003d3070163ad060706e0003df1a7
  | 5, 0 => 0x61211d1a60b132ba6033ae095f9400c05e894a9b5e3637af5d9771385bfba3e05a06f781596e6de9586cc5115694a41b54124ec0530428e44c3bc5484c2d3f0249c9f9ed48e9e4404813d2b146adb28f45e8e1644169a1734073fd764055cee93e3fe14f3d47609d3bba44433af4fec53aaf8e1e390dd9d9376cabd336f6bf7036cb97cd359a3304351d4d8a3354baef30c96c302f2a6c672cbb25a02a1b1c3927e14a8826a1c7af243a163422e2ebdf1fc6a8971e0337ad1795668114178a081416eb62131d02f31178283b0f8b6bb20f283eec0f2173b10eedc2c50c358bae0be4eb3a0b05d337087b6dc106d9319406d2d7b603cd45df003df1a70020ebf1
  | 5, 1 => 0xfacfaca8f8b190f6f4d11da2f31c07feed391347ea80fe48e384adc4e04885fedf1b286fdecf4c0bde573cf1d5574514cc7c31c5cad2d335c2c09776c1b54af0b4dffd0fb3a2733eb33cf1ccb17d8897ae2aa3c9a9ca397d9ee6daf99e7a6b2e9bdc56e69671fe05936117309268e68c8e947e008d004a5f89cb13f67ef8fb537e37fcfc7cd2b9057cb89b9d7a51f0647a0a77e77743821876c7243575b665be7485540c7348f4b0725b53ae6e5321f26b0d68126aba761d6696364361dd6c03
  | 6, 0 => 0xfeb0c531facfaca8ea80fe48e83b8633a9ca397d88c475fb85f07d0064eab97e60b132ba36cb97cd27e14a881b7d0187131d02f30eedc2c5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x701
  | 4, 0 => 0x8409470416dc32221c6512021e21d988775a65d68980a9c775f90a7a369a30140600571d06609a64c2070d2
  | 5, 0 => 0x4072030991c73000841c210230730e1810001d040009a00700650c4022c11473020071944073463c05cc4d91c82d9496
  | 5, 1 => 0x2410442070005945100071c458b5901d51c00503070071c76011c03da4c800b30610e189
  | 6, 0 => 0x800020820821c01401c2
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_153 roots_153 5 s ws hint
  | 1 => checkCutEntry dom_468 roots_468 4 s ws hint
  | 2 => checkCutEntry dom_507 roots_507 6 s ws hint
  | 3 => checkCutEntry dom_555 roots_555 5 s ws hint
  | 4 => checkCutEntry dom_594 roots_594 4 s ws hint
  | 5 => checkCutEntry dom_599 roots_599 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_600 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_468 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_507 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_555 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_594 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_599 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_600 == dom_600) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_600 goalM u ys) : RunD dom_600 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_600 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 58 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 58 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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
def RootG (s : Nat) := ((roots_600.map (· &&& dom_600)).sublists.all
  (rootCheck dom_600 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_600 roots_600 goal_600 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_600

theorem low_600 : Lower dom_600 roots_600 goal_600 8 := S_600.noCircuit

def dom_601 : Nat := 0xff00ff00ff00ff
def goal_601 : Nat := 0xe200bb000000ff
def roots_601 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_601
def pairsG : List (Nat × Nat) := [(50, 54), (51, 55), (38, 39), (48, 49), (21, 53), (52, 54), (52, 53), (38, 54), (22, 54), (34, 35), (17, 49), (23, 55), (17, 1), (34, 32), (23, 7), (52, 36), (18, 2), (34, 2), (20, 4), (21, 5), (38, 36), (51, 49), (38, 6), (19, 3), (51, 35), (16, 0), (48, 32), (22, 6), (34, 54), (16, 49), (48, 53), (18, 54), (50, 55), (20, 54), (19, 55), (52, 55), (22, 55), (20, 53), (38, 55), (34, 39), (21, 55), (17, 53), (48, 54), (21, 7), (23, 53), (17, 5), (16, 4), (38, 7), (34, 36), (22, 7), (51, 54), (20, 6), (34, 33), (34, 6), (38, 35), (17, 33), (21, 49), (23, 39), (20, 36), (20, 5), (52, 37), (18, 6), (16, 2), (51, 39), (18, 3), (19, 35), (48, 33), (17, 3), (19, 49), (52, 49), (38, 37), (34, 3), (21, 37), (19, 7), (50, 35), (16, 1), (23, 54), (16, 32), (48, 36), (51, 53), (50, 49), (17, 0), (34, 0), (18, 0), (50, 32), (19, 2), (22, 4), (23, 3), (20, 0), (52, 32), (21, 4), (19, 1), (51, 33), (50, 2), (38, 4), (51, 3), (23, 6), (52, 4), (21, 1), (38, 32), (48, 0), (23, 5), (22, 2), (38, 2), (18, 55), (34, 55), (17, 55), (16, 53), (20, 55), (48, 55), (16, 54), (22, 39), (48, 35), (34, 37), (21, 39), (17, 37), (19, 54), (20, 37), (38, 53), (16, 3), (22, 53), (17, 7), (19, 53), (20, 49), (21, 54), (34, 7), (18, 7), (50, 39)]
def r1sG : List Nat := [0x32, 0x33, 0x26, 0x30, 0x15, 0x34, 0x34, 0x26, 0x16, 0x22, 0x11, 0x17, 0x11, 0x22, 0x17, 0x34, 0x12, 0x22, 0x14, 0x15, 0x26, 0x33, 0x26, 0x13, 0x33, 0x10, 0x30, 0x16, 0x22, 0x10, 0x30, 0x12, 0x32, 0x14, 0x13, 0x34, 0x16, 0x14, 0x26, 0x22, 0x15, 0x11, 0x30, 0x15, 0x17, 0x11, 0x10, 0x26, 0x22, 0x16, 0x33, 0x14, 0x22, 0x22, 0x26, 0x11, 0x15, 0x17, 0x14, 0x14, 0x34, 0x12, 0x10, 0x33, 0x12, 0x13, 0x30, 0x11, 0x13, 0x34, 0x26, 0x22, 0x15, 0x13, 0x32, 0x10, 0x17, 0x10, 0x30, 0x33, 0x32, 0x11, 0x22, 0x12, 0x32, 0x13, 0x16, 0x17, 0x14, 0x34, 0x15, 0x13, 0x33, 0x32, 0x26, 0x33, 0x17, 0x34, 0x15, 0x26, 0x30, 0x17, 0x16, 0x26, 0x12, 0x22, 0x11, 0x10, 0x14, 0x30, 0x10, 0x16, 0x30, 0x22, 0x15, 0x11, 0x13, 0x14, 0x26, 0x10, 0x16, 0x11, 0x13, 0x14, 0x15, 0x22, 0x12, 0x32]
def r2sG : List Nat := [0x36, 0x37, 0x27, 0x31, 0x35, 0x36, 0x35, 0x36, 0x36, 0x23, 0x31, 0x37, 0x1, 0x20, 0x7, 0x24, 0x2, 0x2, 0x4, 0x5, 0x24, 0x31, 0x6, 0x3, 0x23, 0x0, 0x20, 0x6, 0x36, 0x31, 0x35, 0x36, 0x37, 0x36, 0x37, 0x37, 0x37, 0x35, 0x37, 0x27, 0x37, 0x35, 0x36, 0x7, 0x35, 0x5, 0x4, 0x7, 0x24, 0x7, 0x36, 0x6, 0x21, 0x6, 0x23, 0x21, 0x31, 0x27, 0x24, 0x5, 0x25, 0x6, 0x2, 0x27, 0x3, 0x23, 0x21, 0x3, 0x31, 0x31, 0x25, 0x3, 0x25, 0x7, 0x23, 0x1, 0x36, 0x20, 0x24, 0x35, 0x31, 0x0, 0x0, 0x0, 0x20, 0x2, 0x4, 0x3, 0x0, 0x20, 0x4, 0x1, 0x21, 0x2, 0x4, 0x3, 0x6, 0x4, 0x1, 0x20, 0x0, 0x5, 0x2, 0x2, 0x37, 0x37, 0x37, 0x35, 0x37, 0x37, 0x36, 0x27, 0x23, 0x25, 0x27, 0x25, 0x36, 0x25, 0x35, 0x3, 0x35, 0x7, 0x35, 0x31, 0x36, 0x7, 0x7, 0x27]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x101010000000, 0x111111000000, 0x121212000000]
def goalM : Nat := goal_601 &&& dom_601
def NN : Nat → Nat
  | 4 => 2
  | 5 => 17
  | 6 => 64
  | 7 => 46
  | 8 => 9
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xac1be67286a4d37c
  | 5, 0 => 0xe4b07126df6dece7d777da9bd53d6157c36d6b8bba4ca9e29eb6639f9df65895854e55a967564619639dcd73630b6fa6629cdfa061fd5e234eb2ab4142e69fb0349d2912
  | 6, 0 => 0xfec31a72fbaad590fb8d36f2fa758d6bf7f48bd0f64dcaadf5001cf7f4a0eaa6f0dbb992ec84af94eb3cb926e95bb484e679e1e4e5812b16e54499bfe3d44b0fde360838dcbb78d1dc76acc0dac4321fd68a8424d477fa28d42ac0d8d0890f6dc53f25e3c4977e0dc26a4363bb6cb77fba6c999da57557f396ff92188f07643c8db0d221893e051882f5e3bb815309877e6c312f7e3ac4a578fd47dd680dc66d5a8e20915a3824c95a07c9b059e6bdab5184cb5650a68fec43034f5e3dd076d53c2396ce38dcc86a3142d1e92ecfb5df2cc745e72952666e2571b4e21dc684f1115f303e10eb39670c7775270b7ebe5908c12b67040f80c703ace9f200989ed8
  | 7, 0 => 0xf5878d51eb919360e25e28a0e096023fdd1e0fa6da886272c5933e73c06065eabeb385e3b9c2216caa19ff0e9fcf2ae38ffb421a8f028b4c8ec5f9f58c44f85a869f6fdc863cd90781969f307ef2112c7df95a5e7dac210e7b3bc76c7a847ae579d197a07824b7996f149ea96ec086196beba3996adaf0ae68c866b268111a2b671b86ab66643a2464ee17b55db7552b5a4275b256da9a8256baafed4ba99e6647cf14f8462234f112bc9db9128b312f0bcdf42d0a211426
  | 8, 0 => 0xfc6186b5fab4a6aef150752e6e2182752352f7d61249c6e811927a610ed4e76f003c1023
  | 9, 0 => 0xa5e2e6eb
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
  | 4, 0 => 0x9637074aa56474
  | 5, 0 => 0xa99592116a85c1845a9f40811658dc58b5aa279c116a8562845aa56562d6a7194045850204016a84f2045a90205116a6995845aa2408116a8102045aa591c1d6a7163045
  | 5, 1 => 0x269617105
  | 6, 0 => 0xaa179c5846aa17101036aa5850388602a7195845aa585e7046aa585e7156aa58562016aa57195846aa585d71a6aa585a40d6aa2718584602a8962045aa27165446aa17163446aa171b5846aa585c40b6
  | 6, 1 => 0xaa17101016aa179c6846aa79617106aa585c5936aa15881026aa58585886aa17165046aa27164846aa17103446aa591c58b602a9617065aa17184846aa58562c36aa585e7116aa1710384602a85e7045
  | 6, 2 => 0xaa585c6876aa585c6d06aa585c6126aa58563886aa99615486aa58502046aa985c4046aa585c5896aa171a4046aa585e70b6aa99614086aa585c4036aa585a58d6aa585c6866aa585c2c76aa589c6166
  | 6, 3 => 0xaa17164c46aa16162046aa585c5946aa58962046aa1595204602a89c4045aa17175846aa27164046aa585c6d56aa17163846aa271a5846aa98562046aa1718404602a8502045aa589c4046aa15902046
  | 7, 0 => 0x2a961710118002a9614085aa585c59011c0aa5856408602a9617160daa96171a5847aa585c69655c0aa8961716602aa6585c41aaa6585c696702a96171a41aa96171a590702a85c5840980aa585c616602a96179c69aa96179c6967
  | 7, 1 => 0x2a9627161180aa1716544602a9617163580aa585c6d66aa585c69645ea961718584702a9615881180aa985c5846aa585c59511c0aa58565486000aa17101140aa1716404602a9617163980aa171a584602aa658562180aa99617156
  | 7, 2 => 0xaa585c6962dc0aa1716484602a85c5840daaa6585c6d6702a96171035aa961716484702a961710398002a96179c502a96179c5980aa585c581602a9617162d8002a89c584502a85c616118002a8562045
  | 8, 0 => 0x2a9617105aa585c5906aa585c6966aa585c592602a85c5845aa585c584602a9615885aa585c5956aa99617166
  | 9, 0 => 0x2a9617165
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5500550000000055000000550000440044004400443f0033003f00333300ff003300ff3300bb003300bb33007700330077330033003300332200aa002200aa110055001100550f000f000f000f0000ff000000ff0000cc000000cc0000aa000000aa0000550000005500000000ff00ff
  | 1 => 0xf0000000f00000ee00aa00ee00aadd005500dd0055cc00cc00cc00cccc008800cc0088cc000000cc0000c000cc00c000ccaa00ff00aa00ffaa00ee00aa00eeaa00aa00aa00aaaa000000aa00008800ff008800ff8800cc008800cc880088008800888800000088000055005500550055
  | 2 => 0xff00ff00000000ff00aa00ff00aaff008800ff0088ff004400ff0044ff004400000000ff000000ff0000f300ff00f300fff300ff00000000f000ff00f000fff000f000f000f0f000f000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa043229a621544e4107184c95452a2edc9a1f95223596c257c0a443bee058169e14283c8605d04c1207380d198532385debd7d16bf3bef3ffd8c6f2fe7ad947b3aef7e9e470669ec5df9efea765eb6fc1aad7c160702692c5d886f2a660c94783aef7e9e470669ec5df9efea765eb6fc1aad7c160702692c5d886f2a660c9478120c04040402010801802b000008141028e37a9a430468e45c79c4ea7656a2ece69b6f10b83fee9fe0b56685f7a3360b20420288400400c0007180c01052228420420288400400c0007180c0105222840000000000000000000000000000000020420288400400c0007180c0105222845fbcdd650dea3b1b6f8a7b36aa8d5d10
  | 1 => 0x1924906707c011201f0a193a080cc970d71c8565bcfb971ba3863b1589a95d13edf3fbfbfbfdfef7fe7fd4fffff7ebefe55283e9f8fd96d3a27790d599f36b87c5108161b8f99613a206101589a14903c5108161b8f99613a206101589a14903214282e940c410c0027390d018526b84365e06addca693da83f5bbc411fa7e96365e06addca693da83f5bbc411fa7e96161c04259ca2931a83843b0401a85c12161c04259ca2931a83843b0401a85c12245202a9d8a492d2827590c411f26a86245202a9d8a492d2827590c411f26a860410002198a092128204100401a048020410002198a092128204100401a04802e9e3fbda635d6ce57c7bc4fbfe57a3ed
  | 2 => 0xa043229af215c4e4907584c95572a2efdfbdfd77bffbff3fff8e7f3fefaddd7bdfbdfd77bffbff3fff8e7f3fefaddd7bffffffffffffffffffffffffffffffffa043229af215c4e4907584c95572a2efdfbdfd77bffbff3fff8e7f3fefaddd7b3beffeff47c679ec5ffbfffa7e5efffc2043229a420440e4107184c85452a2ec396692ef47c411e01f7b99fa185eebf4196490ef47c011601f4a997a085cc9f40040008a4200006010408048005080e4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1010400802107000040504029410a1a1101040000000100000040402900001a1101040c120201000602c0402984301a10d6a083e5f5fe9741d917220663cb458efef88ffffffeffffffbfaa06ffff65cefef883edfdfefff9fd3faa067bcf65c0d6a08ff7f7fe9747db972206e7fb4580d6a083e5f5fe9741d917220663cb458efef882498818fff9bd2baa061a8565c000000db677e6000642940000e57a000088100dcbbbf2cbf41d0000027a33608e2af80fffffe6fcffefbe8800fdff204e28580c1a0a0068be26a888009c34204e2af802498800fcf9ad2a88001885204000000db677e6000642940000e57a000628000f7edee0a89682ae8000acf5000
  | 1 => 0x15507f00000090000004177fd00009f3ffffff2498819fff9bd6bffff1a85fff101077db677e7000642d455f9e57a9a3f295f7c1a0a0168be26e8ddf99c34ba7f295f7008080168b82468ddf91804ba710107700000010000004055f900009a3f295f7c1a0a0168be26e8ddf99c34ba7efefbfffffffeffffffbfbfd6ffffe5eefefbfe5b8a18ffffbfabbfd69eb5e5eefefbf2498818fff9bd2bbfd61a85e5e0d403f00000180300100137d60200c5ae2afb7fffffe6fcffefbe9dd0fdffa06e285b7c1a0a0068be26a89dd09c34a06e285b7008080068b824289dd01804a0600003700000000000000015d00000802101040db677e7000642d44029e57a1a1
  | 2 => 0x9d7fff081211f57697d517fff530afffffffff2498819fff9bd6bffff1a85fffffd5ff00808196bb83469ffff1a04fff1d507fc120219030612c177ff8630dfb1d507f00000190300104177ff0200dfb1d507f00000190300104177ff0200dfbffffffffffffffffffffffffffffffff9d7fff081211f57697d517fff530affff7fffffffffeffcffeffffffdfdffbf7f77eff234440d340be2fffffd85cc9f7957eff000000d140960517ffd01089f7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x20820000001040c000000420e000000210500000010820000000840c00000042040000002100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x50820000002840c0000014204000000a1000000004881800000244080000010208000000810300000040810000001841c000000c20a0000006104000000308180000014414000000820e0000004105
  | 2 => 0xc01101800051308140001090406000080e205000040310280000134414000009820e000004c10500000240820000012040c000001c20e000000e105000000688380000034414000001820e000000c105
  | 3 => 0x14049018000a0248080005010406000280620400014021018000a0088100005004406000280220200012041018000900880c000301c40a000180a2030000c049018000602080c000300440e0001802204
  | 4 => 0x20071038001002880c0008014404000388c2050001c061028000e01881c000700840e00038022070001a071038000d03081c000680c40e000340220700018071038000c01881c00050904060002848202
  | 5 => 0x2c0610280015130814000a81c40a0005406205000282690280014038814000909840e000484820300024069038001202480c0009012404000444c20700022241020001112080c000881c40e000440a203
  | 6 => 0xaa0710280054038814002a01a40a001500c205000a80110280051028808002801c40e001400d207000a0051018005002480c00280104060014002207000a0011018004c03881c002600440e000580d205
  | 7 => 0xb022241818544c038c1c2a240146061404848303001aa03102800d5010814006a80440a0035006205001a802902800d4008814006880840e00340022070012a071028009103881c00488084060024002203
  | 8 => 0xac80426182d604d008c162a01090606d81200e3054c81c03182a640e008c152a0700c60e95038023072c1aa0118296095038c14a84881c60e540440a3030d02a261828644c038c14300b09860a160444c307
  | 9 => 0x15903848305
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 43 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 11 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 43 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 43 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 43 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 43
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
  | 5 => 88
  | 6 => 722
  | 7 => 346
  | 8 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb5acfa54b1e40cf0b15fa4f4b0a4d0e2ac92e6c2ac7fac70a9800a4ba701f700a61ddf05a5e2e6eb9fcf2ae39eae84809a7f495599a1487798ed2a9b981ac08c92c879f58f028b4c8e0ead6e8d53d95c8c8b561489253423882ab3a485af0c28846e90dd820a81eb7ebec18d7ea0efc17d2b0f2279d197a079235cab78ddb9c27822e5b07734d5ea76ab2e2f746a6d0a71c5a414707e8ba5698dcde168111a2b6789fa9563640c13617a3a835cec09d05a07c9b057ee1f125780ccb84fb9bd0e4bc810d14b52a7ba49c3fff14361b2e6426e8ad1419c20c23f20b1073dd076d53cdc98f72fe6c1af2d8cad161feb96651f98ce351ab5ce03144fce3d0a67da89
  | 5, 1 => 0xf4a4e6d5ecec8eade5f3fb28e50d34f6e48d4d38e0e50e25de75b208dbdce4b3da7e0e27d7920e40d4f0dda3cc2b602cc96ed68bc71065c1c5f1a1fbc5b75d26c4adbb4ac33949dbc092b998c06065eabfd304d0bfcf4203bfa591d8bb5abb65
  | 6, 0 => 0x128b312f127f0dbb1249c6e81208526111d48a6611d05d1d11c8bfdb11927a6110d7a64f109b14f81040c1360f4f573f0f06de800ed4e76f0ecf6e900e1a135d0e0315ab0de35a070d8586aa0d7cb4510d1a1d7c0cb0f0eb0c8ccfdc0c087ab00bcdf42d0bb523380b0410e40afb9ab90a9320ff0a89d50e0a08433109fa3b3c09cf3cea09b3bf550962b23b095fa6c508748adf086414240811f40a07ccfd6307ab7183078317c50736097a0719914f068ac445052e3160048965830429b46c03c71d9703c16d5503a1b71902b7d7490280247c024767700205fd29016f7f48010370c601035ad000fc204400c943e900aee6f400aedc15005a6992003c1023
  | 6, 1 => 0x29a1abf82991e61529651aa128174bb727f4cbf127e5060e27a4439e278a0ff92730c64726e4190626cbd99226ac6f5826992b6f26809eda2485c23024804aeb246101f7237c9ac92352f7d6231f22db23115f8322f3a197226896ed225f19f821a445e6213e908820dbf9b3203ece9e200d62141f57a31e1eab9a841e40ac441e2af1b21da0351b1c4a52831c46cc271bed3e241b9f9a8a1b7d19b01ac361be1ab98f2219d039a91950251218987b0a184f4097184b41ba17face1417ea053416eeaed516d8868f162b526115c9928415a33e6a153225ad15239b9114d6c0b414d60b16147854be134b7f3913223ccf130f2e1712fe080012c3d84512bc9db9
  | 6, 2 => 0x4590ca5844b91fba44849bb644375dae43b05de243afe0d04322a8ad431d8303430a9f2742aea5704287af7d426e8ad1423580ed4210332a40d75a27409f65e14088a0e640509edc3f94f95e3edb76553e6352d03e4cd3da3deaaa7a3c3dca733bbf7f773b973c6f3aff7c4b3a6e4b8f399e8c8039001a3a38c16b88379323e6378b4b39374c65fc373da6e437323257368cef773640c860362910ed33cba9e633bd52de33b8d4e932fef10a32798afa316559e330f7438330ee27fb30a0eeab3091e62c2f22d5d72ec4be9e2ebe6e842e4440712df07a6a2d6017ff2c7743f12c0ff9602bef1a112ba428fd2ae987282a9a62c62a63195929ff020229aa82a9
  | 6, 3 => 0x5d203dc35ba7d9da5b3ab2035aa854365a9726ef5a6a7453596afc1b5952a68f5890221358849cf358649411585ae9a957cd506c57b8a3295769955f574126d65722b17b56feecf056da9a82569d0a84563073eb56207065560c8b8a56010ca655f7db23559afae65558d2bb555145dd5544a3e85535b19254c3138b54aa4df6546142185394467c528393915270bc3d51a7f7de517e07a150f073234fe572994fa815ec4f45e3c44ecb40f34e0dbc164d2f26af4cbff9c04c7082e84c6993d84bb379f74b8fa8cb4aa5547e49e47ad249a054d649264d2748cda31c485833cb47f374cf4791d34747685976473daa5f4696d0c34676e62e464f8fd1459eca23
  | 6, 4 => 0x72c56bf1728e10427270489a726ed7d5721e3a5471723e4e711da4617112412d70d5ebf3704b57ba703950f36f7c7dc26f149ea96ebff4bb6e913a6e6e2182756de57bea6dcf9dbb6dcca83b6db5909f6d66ae636cb204806c2fe09c6b28cecf6acbee926a509f886a40b1266a2511866a14145f698dcde169428e05693b6d15693b3d83691bd7f06909d0f968c866b2688542c067e0edda675a403466eaa7f366795c2866643a246554c3f164ee17b56491ca6f6476d770645ccb67643ce0d2643343a363fb541b63a4733161bd12ba610874d8607bccb65fe86d305ef32aa95ede0ee15eda5bad5ed0d4ea5ec941a75e7cbc5a5e2a114d5d9831195d90b729
  | 6, 5 => 0x87b49ac2876a4c278753c885871085f6869f6fdc8661dfde863cd9078630b40c85ff490985a6e87e858ba0cb8564bdf5840d32a983ff6e5d83deb7c98332bbc3831070d0824e4dc181efde7c817ab7b0811fdb768111c8047fb7785b7fb17ead7f8193347f5605327ebec18d7e7381b17e3954d47df95a5e7df05e117dea2e3e7d6e91107d5b7e447cfd494c7c96cf8e7c5c37947c42b6fe7c012e9b7bee1de47bbcb15a7baa4fd47a90641a78e6e9d878ddb9c278c5279a789968ff785d21937824b79977e7279b77db2f4377900c0c777d87a37730d9bb765ba61d764a9797763754e57601ee7575f90f4875dd2f2874ff7458746442a07357073072d868a8
  | 6, 6 => 0xa35a3124a34da8b5a2e009d1a217992fa16e9ae9a151b45ba102bb4ea0ba58069f797d319de4bade9d7d72ff9d7bd1e59c86a96d9c1d69ed9ae95b6099d6354f99c7293f9999e22e996875a498bb4176966deee3954c8cce950de31994d0ee45949841769491b8bc94604c329421a0c193bf09ec93a8602a938761fc93819df6933de6cb9339a36f92e058eb92c879f592ab38a2911b99ee909304c0908f2a879046e249901575bf8ffb421a8fad12ff8f38d0c68ec5f9f58e7f9cbc8e71dd088e1cb5098e0ead6e8ddc19148da30f308cbf682a8ca7b0b78c8662a18c76ef6b8c44f85a8b511a7c8b2e51f38a7f48b8895838bd889f0174887f506488523ee1
  | 6, 7 => 0xc07ab012c06065eac01b3262c00c1aadbfec3018bf98b147beb385e3be75f5e5be576b4cbda8a482bc95182ebb106a39ba4ac349ba2312fbb9c2216cb9853ea7b984f53fb984916eb8d0b775b79c2ff3b6a7278bb69099a2b6176c05b5634e29b54f74b4b43c02efb41a484cb3e93abfb3dc500eb3a8249eb39edd8db39921d8b37ea86eb36f9c8bb35159b3b3456234b32dfd4bb1232236b1009523b0df6dd2b0b3dfd0b01c9c2bb014c865aea60be3ae6fbc24adff1cf5ade83529ad5bbe65ad593a4cad2a51dbace8a31eac2f64e8ab9bb8c1a97e57ada872fadba86c28d1a8114c97a6a2efcea69a8b65a5f706b1a5f3b462a5e2e6eba5bbe7a6a3f876e6
  | 6, 8 => 0xd7063986d51d23c4d4d8fa58d4d7524ad4ab8353d464df12d44aadc3d44aab6dd444f47dd40c70d9d3156f58d2e63661d28d29e2d2328954d206bed9d1f9e6ddd1429a56d1031aafd0d5cbf4d09dab2bd04d39c8cfa92bd1cf95ba4fcf7bb6f5cec9d765ceac596dce6b040ace57ffe6ce1f97e0cde296cfccda45e7ccc216ebccab1fdfcc35b6c8cc286e7ccbd81b37cb45bc1ccb1aa7e8cac213c4c9a42ffbc9359209c8f5cffec8be71d0c8b80dbfc8853e40c8511717c81b3d70c7445251c5f1a1fbc5ebb755c5c844b6c5933e73c5595988c550e95cc5179e92c4808260c444c1f4c4372e39c3a4deb1c38e0ceec28a2df8c1d545dac1d4a358c1797b0d
  | 6, 9 => 0xeb1531d5eaa0408bea9db582ea9d81b5ea964fd2e9e6352ee975e829e943ee56e90fd01be9094b3de865353ee84b0199e8395527e72ada89e6e5090fe6dda139e6c332b8e652ab42e62dbc88e5e6d50be59b5ebbe4ca511fe480dc81e4404019e40a2998e3ee7eb4e3b5fb10e33bf0cfe30317cbe2c39824e2785c45e271411ae25e28a0e16a4ac2e15637c4e13c346ae114841ce0cb60a0e076afc8e020a63edf7bf8e5ddcf18deddb7def7dd9898acdd97f462dd1e0fa6dc829139db4dc9a1dacdc12fda70198fda6f8831da48923eda163046d98f109ad96f2735d8f91811d8afb585d88fcaf0d8461ed4d82ae9fbd7f20644d7e8c1d0d7c5a0a7d71166d1
  | 6, 10 => 0xfa28541bf9f9d29cf93b1d44f92cc245f913c445f8340b77f80ebf75f7ee39fdf7815b18f75bdc30f6f431b5f6dcf505f6b086e5f64159f6f5f21234f5f1e31ef5eaf40ef5aefc29f59dca8ef584a729f5767885f5497107f416b040f3b5a580f3a23042f3777168f371ff60f34d4013f319df9df24f0352f2431fa6f1ec6c7df1b83523f1b384e5f179bb2ef167fb2af150752ef1485273f1434f5ff13e5067f113337df0e9b9acf095a11cefe05985efd0f007efc40f75efa5ab27ef6e5932ee05fbecedc0be9ced5bdda7ecb00bb1ec9ee339ec4acaa9ec4ab5f0ec425a7dec3005a6ec014b59ebd27d1aebcb5c2aebcb2c98eb71f381eb540362eb4f8e0f
  | 6, 11 => 0xffeb6d59ffce7561ff8f2db9ff8d3861ff813c11ff01fc0efe3a3ee9fdf90c4dfd218f98fc6186b5fc5995e8fba6b2a3fb8a2a6efb839eeefb76d8edfb36659efab4a6aefa488bdd
  | 7, 0 => 0x2aa13bac2932dee3288ab1cb284bd6bb27e3a8ba269ef6b42694e45125dd97ca246780ac232004d8225f19f821c2b7f9216887d11fcbf7cd1f19360c1dfa6d7e1d3ac5341c5718541c0f707819f1da7f19986204194ad16e18fdddf81760dd5a161751111570480014872d8c146a710a141b4aa413d1ffbe13c367f913a671bc130f2e1712c3ee3b1249c6e810aca41e106c0829105f56e30ffabc5e0effc4170dbe41080cea776a0c9f2b6c0b063f8a0a5f367909e3b79a08c0a3210836d7930713c31a066ea6de05c2aad8059b929704c1c6d702c8ced0029d40ce02709e6e021182490205fd2901e5f44701babd4d01b36ccb014eb0a200804d26007a1d53
  | 7, 1 => 0x63e626d963cc237f63bdeb6463a6a73263a4733163069edd62ed09bc60490beb602887c15f12804e5ea08a5d5e74fc5b5dddb8b65d7bdf545d65a0475d5db0445d0008a45ad9765e5a81f5595a4d752259a155e65996289b57f475df56d895a9566a0354551d18f7550dcfe65496adee54016ec753206d3251b0349f5159c67a4f3d47dc4e90445f4dd5ab314c28cb2a4ae1062c4a47c5f8483fbe5d4560d266446534ef42c499aa42b854e841ebf2ed3e3416ee3d08c2323c61b9213abf37753954236837f33d3e379e153f362910ed33531ba13135faf830d528bb300f6a4c2f7892332dcbb22c2c2660292bff91442b5888332b16e8f72b02e9f02afc17e6
  | 7, 2 => 0x8a3b609887d74cd1873043c0871954988603f16f8555411e838c081b8360cb81833ecb2a826c9fde82112b2681ac4a318191eb2380b304608092c7077fb17ead7e36a1b87e049ea67dc654b37cd87af27ca3893b7c89c1b17ba3b35a7b7b47137b2b9aeb7ac3fa8c7a7e29127a37419579ebcb4578d1490b783eeb3e782db9a37806679a77d9601c75a9ceb274fac08174c71c5274a06d26744373fa73a322927325903171c7696b7185e1086f8996196edab9be6ed249926ebff4bb6eb4ab5c6e98fec86e01e2966de3f2776ddf7d246d263ee76ca2f0206c3712706c329d1d6c14b6a06b56a610697a2523696d904e692e10a76718dd22659306e065538739
  | 7, 3 => 0xbc45387bba81b0f9b98f10b8b8d0b775b62530afb3d306b0b33e5d05b14e5d99b0c76fdfb014fb2caff00714ad529066ace8e794ac3a71beac319b0dab3c078daa8d91b7aa84bb06aa303c4ba974081ba9108defa8cb3e87a7c72814a6a2efcea5e2e6eba52812d9a3c9ec13a13b8999a1388df3a1296037a0dd3c669f1b11719eda41989eb9b91a9adf2fac9adb30cf9a0bd27b997e9dea99324fa5992e50c899270b5d970843d395b22be49599bee09553dd509553c75a954c8cce941ee1eb93a6e7539367956492c0bb25928aab739224df6790aa02728fd40b788fce1e258f4bdbac8f1cbef18d8b89ce8c8478018c5f2bff8bf2a1508bef95da8a42b5d3
  | 7, 4 => 0xee9876b2ee700a6bee132a2eedb8bde4ece08e9decb5009bec1dbcf6ec090fb3ebabc705eb33ae96eb082094eafb2af2ea70dcefe7e4b306e540dfade1cf7d16e1a3ef14e114841ce10cab6fe0ba0062df0d205bdc6253a6dbfaeb30db712f9fdaffdec5d9d115ebd8c06300d887ca38d7c5a0a7d75302a0d71382f9d6daea31d437aebfd3806238d32be2dfd154f7b2d0d27c0ed0c2cf46d00b532ecf4fe8d5cda308cecd76b8b1cb6151a6ca21c25cc8b8b8ddc87aabadc874e255c53e9485c4fe79e6c4a0223fc3e65e6cc391b47ec2f34238c229f7fac224e873c222b1f1c1d0a0cdc16b656abf95a6f1beadd278be4f6e8cbe254cb7bdf21882bca28e85
  | 7, 5 => 0xfffe8025fffa4457ff793b59ff53ef57ff286155ff1c5b1cfef18b70fed2a613fe911db0fe67ac77fe51a01efb295814fab4a6aefa7716b0f8ca36a9f8c743faf4fec6eaf47e1c32f365db08f341857af1717a6df0bb180bf08f8a09eff84664eff69d78ef660529
  | 8, 0 => 0xf7570b67ede69525d8f9f269d1cd36f1bf98b147bef1a836ba2e0454b36517d0a5e2e6eba3f876e69661eed3963660d1959f1d2c82092a6e67d0cec255bbd1f444608fe2408207973ed527902cc02b602932dee327b801ee2659db28236d2b7b0f1467160893e0840322b61c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x857c86851e0b3e7d8905733c6a0a398781358b891a7e3a0401803485882c7f8a888434888953392b7f90397d833a6a2f387d7f1c8c876a8253897d1434881a39
  | 5, 1 => 0x8438908d30800a800b7f6a4a857d8f557e7f1e5e8e407e7d
  | 6, 0 => 0x5d4d2425545106154a72010072201743501a5064685b34755e545b1e4f09547b3d7434626452680925066a0345424763665406131e504c1f3431080200481d22
  | 6, 1 => 0x4a5272014a52581d56437072592554080666246a52561c737264684e501b491f1a521c0217130a001a0a524a48471d314351061d72014200741e58434c1c485a
  | 6, 2 => 0x5459012f1a740370061c481e541c525754031d4a3672525248573172000072382d5600061a1c6c1a1c1d1f091e5908006403701d09181e061a590252511a3148
  | 6, 3 => 0x733646337681d542f392f012f4a031d540a7a1a1c2f09043939252d651d3b675733375231014a4f72361e1d634874315467020952010900523874547136635c
  | 6, 4 => 0x90967492f32571e1d7854097679011066092734491a133434393239033939691c3b012c7239692d482b3f6e0733713669646f72092567645406700241480a6a
  | 6, 5 => 0x611d39646b096d491a391d1d7204393d2f5417092f06502b343434341d351e253e1c697031413d4e504a261d0b1f4a372c3852011a0b63393f51660352671a01
  | 6, 6 => 0x1e4a1e032703021a006a501b520963583d4f51061d5a5239074f5163661c3852091d39005400501d4e505d1d0673250a481441541c001c724b193f1f521a1d1a
  | 6, 7 => 0x65e0271362a5e1a741a520d440960316a555f580d16031e7004721e2d720d1c091a1a03721a2d5252522f6252520a4f0051481d09561e1d343571074e053912
  | 6, 8 => 0x34331d4454710206363770721d451d392f08001d701a2f453b614631675263023152091648012f615858771a0125015600611c762d2f0d3100722f541a396600
  | 6, 9 => 0x72630f4834313307004837063134483f693931082f69314a0a2f321a391c672f6e0639476f424a6a52527525446b393b411d08161a2f52267544700a41072e39
  | 6, 10 => 0x64813503b3432480939670763480274163962463d4a071a0354511e1d091a1a46347563287172001d746267631c486601451346704152341c063969004a1d39
  | 6, 11 => 0x4a0d6947484a07380c42485234023f0c39
  | 7, 0 => 0x1315170a180a2516292104001d1e00112618021a0e1b020a090a2309011e0a1e1e1e240d261d250d1b171102260a110a110a18290a1e1e21131e131e06130307
  | 7, 1 => 0xa23250002161b21070a0e0e0e1b0a26021b261e0a130a1825020002261b230e1e260d0d070e1b250a290a211e1d1e182603250023291e110d0d1b1d1e170302
  | 7, 2 => 0x7020e231e1a1a260d1123030d1b1e090d091b0a290d0e1e0a130d000a0d0a291816021e250213022926181e261300180716020a1306020a181e111b00000a00
  | 7, 3 => 0x252302000e21290225230321250d16250d1625210726211d05251e1111291e0000230d230e210d232503211d1e0d00250d161e2517211e291813031e18132929
  | 7, 4 => 0xe1e1e130a0a0a250e0a0a180a1b2526261d260d0d1b02002502000a020e000a251625060e211d0d0d260e09110009000300000000230225251611210d23250d
  | 7, 5 => 0x1a181e18181e252618001a160c09091b1129020e021b1b1b1102
  | 8, 0 => 0x70307030203070305020303030307070707070702070303030303
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_142 roots_142 6 s ws hint
  | 1 => checkCutEntry dom_308 roots_308 5 s ws hint
  | 2 => checkCutEntry dom_469 roots_469 7 s ws hint
  | 3 => checkCutEntry dom_509 roots_509 8 s ws hint
  | 4 => checkCutEntry dom_556 roots_556 7 s ws hint
  | 5 => checkCutEntry dom_583 roots_583 9 s ws hint
  | 6 => checkCutEntry dom_595 roots_595 5 s ws hint
  | 7 => checkCutEntry dom_600 roots_600 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_601 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_142 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_308 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_469 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_509 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_556 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_583 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_595 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_600 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_601 goalM u ys) : RunD dom_601 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_601 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 46 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 22 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 46 → Z 7 i = true := (range_split z7_0 z7_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 9 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 0 = true)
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
def RootG (s : Nat) := ((roots_601.map (· &&& dom_601)).sublists.all
  (rootCheck dom_601 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_601 roots_601 goal_601 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_601

theorem low_601 : Lower dom_601 roots_601 goal_601 10 := S_601.noCircuit

def dom_602 : Nat := 0xffffffffffffffff
def goal_602 : Nat := 0xe2e2e2bb000000ff
def roots_602 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_602 : Lower dom_602 roots_602 goal_602 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_601

def target (x : Fin 6 → Bool) : Bool := (16348878890095083775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_602.testBit r.val = true →
    roots_602.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_602.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_602, Avail mask256 roots_602 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_602 hfan 0 roots_602 roots_602 rfl hsup0
  set out := (execN C.gates roots_602).getD C.output 0
  have hout : out &&& dom_602 = goal_602 &&& dom_602 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_602.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_602 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_602 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_602).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_602)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_602).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_602 &&& mask256 = dom_602 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_602 = goal_602 &&& dom_602 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_602, hd63, hout]
  have hncT : ¬ IsConst dom_602 goal_602 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_602 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_602 roots_602 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_602, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_602 roots_602 0 roots_602 from rfl) hwsD
  have hL := low_602 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126555__k11_aux

theorem PEqualNP.Outside.V_meta_126555__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16348878890095083775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16348878890095083775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126555__k11_aux.upper, PEqualNP.Outside.V_meta_126555__k11_aux.lower⟩
