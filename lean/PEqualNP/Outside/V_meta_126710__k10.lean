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
namespace PEqualNP.Outside.V_meta_126710__k10_aux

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

def dom_203 : Nat := 0x808080808080808
def goal_203 : Nat := 0x80808000800
def roots_203 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_203
def pairsG : List (Nat × Nat) := [(3, 11), (19, 27), (3, 35), (59, 27), (59, 43), (51, 35), (3, 27), (3, 43), (51, 27), (19, 11), (19, 35), (51, 43), (59, 11), (59, 35), (19, 43), (51, 11)]
def r1sG : List Nat := [0x3, 0x13, 0x3, 0x3b, 0x3b, 0x33, 0x3, 0x3, 0x33, 0x13, 0x13, 0x33, 0x3b, 0x3b, 0x13, 0x33]
def r2sG : List Nat := [0xb, 0x1b, 0x23, 0x1b, 0x2b, 0x23, 0x1b, 0x2b, 0x1b, 0xb, 0x23, 0x2b, 0xb, 0x23, 0x2b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3b3b3b0b0b0b, 0x3b3b3b1b1b1b, 0x333333232323]
def goalM : Nat := goal_203 &&& dom_203
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9edf8e44045bcbd0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080800000000808000008080000800080008000800008000800080008
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb938ff3a3018cfe7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6cb4014adbdb2424
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_203 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_203 goalM u ys) : RunD dom_203 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_203 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_203.map (· &&& dom_203)).sublists.all
  (rootCheck dom_203 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_203 roots_203 goal_203 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_203

theorem low_203 : Lower dom_203 roots_203 goal_203 4 := S_203.noCircuit

def dom_227 : Nat := 0x8800880088008800
def goal_227 : Nat := 0x880008000800
def roots_227 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_227
def pairsG : List (Nat × Nat) := [(15, 47), (59, 27), (15, 11), (59, 43), (31, 27), (63, 47), (15, 43), (59, 47), (31, 47), (15, 27), (63, 43), (59, 11), (63, 27), (31, 11), (31, 43), (63, 11)]
def r1sG : List Nat := [0xf, 0x3b, 0xf, 0x3b, 0x1f, 0x3f, 0xf, 0x3b, 0x1f, 0xf, 0x3f, 0x3b, 0x3f, 0x1f, 0x1f, 0x3f]
def r2sG : List Nat := [0x2f, 0x1b, 0xb, 0x2b, 0x1b, 0x2f, 0x2b, 0x2f, 0x2f, 0x1b, 0x2b, 0xb, 0x1b, 0xb, 0x2b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xf0f0f0b0b0b, 0x1f1f1f0b0b0b, 0x3b3b3b0b0b0b]
def goalM : Nat := goal_227 &&& dom_227
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb61e11c0a437044c9b912ca06b1ea192574cd5ec269ad39b
  | 4, 0 => 0x6b1ea192
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2b07aa3fa9eacf467993
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88008800800080008800880000000000880000008800000088000000000000008000800080008000080008000800080000008800000088000000000088008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffff9caafdba9caaf775088a02456355
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x45e945e91212000001a1fe5eededba16
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_227 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_227 goalM u ys) : RunD dom_227 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_227 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_227.map (· &&& dom_227)).sublists.all
  (rootCheck dom_227 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_227 roots_227 goal_227 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_227

theorem low_227 : Lower dom_227 roots_227 goal_227 5 := S_227.noCircuit

def dom_228 : Nat := 0x8888888888888888
def goal_228 : Nat := 0x888808000800
def roots_228 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_228 : Lower dom_228 roots_228 goal_228 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 3, 11)] (by decide +kernel) (by decide +kernel) low_227

def dom_241 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_241 : Nat := 0xa8a80a000800
def roots_241 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_241 : Lower dom_241 roots_241 goal_241 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 9, 11)] (by decide +kernel) (by decide +kernel) low_228

def dom_244 : Nat := 0xa0a0a0a0a0a0a0a
def goal_244 : Nat := 0x8080a000800
def roots_244 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_244 : Lower dom_244 roots_244 goal_244 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 9, 11)] (by decide +kernel) (by decide +kernel) low_203

def dom_256 : Nat := 0xa000a000a000a00
def goal_256 : Nat := 0x8000a000800
def roots_256 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_256
def pairsG : List (Nat × Nat) := [(9, 11), (41, 43), (9, 25), (59, 27), (57, 25), (59, 43), (9, 27), (9, 43), (41, 25), (57, 43), (41, 11), (57, 27), (59, 11), (59, 25), (41, 27), (57, 11)]
def r1sG : List Nat := [0x9, 0x29, 0x9, 0x3b, 0x39, 0x3b, 0x9, 0x9, 0x29, 0x39, 0x29, 0x39, 0x3b, 0x3b, 0x29, 0x39]
def r2sG : List Nat := [0xb, 0x2b, 0x19, 0x1b, 0x19, 0x2b, 0x1b, 0x2b, 0x19, 0x2b, 0xb, 0x1b, 0xb, 0x19, 0x1b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3b3b3b0b0b0b, 0x393939191919, 0x3b3b3b191919]
def goalM : Nat := goal_256 &&& dom_256
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x70a31e432494040d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a0000000000a0000000a000000800080008000800200020002000200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3aba383028cfd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2a2695cdeeb2114
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_256 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_256 goalM u ys) : RunD dom_256 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_256 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_256.map (· &&& dom_256)).sublists.all
  (rootCheck dom_256 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_256 roots_256 goal_256 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_256

theorem low_256 : Lower dom_256 roots_256 goal_256 4 := S_256.noCircuit

def dom_266 : Nat := 0xa0a0a0a0a0a0a0a
def goal_266 : Nat := 0x8080a000800
def roots_266 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_266
def pairsG : List (Nat × Nat) := [(3, 11), (33, 35), (19, 27), (9, 11), (41, 43), (9, 25), (3, 35), (17, 25), (59, 27), (57, 25), (59, 43), (51, 35), (17, 27), (9, 27), (3, 27), (1, 11), (33, 43), (9, 43), (1, 25), (3, 43), (1, 35), (49, 35), (51, 27), (41, 35), (19, 11), (41, 25), (57, 43), (49, 25), (41, 11), (19, 35), (51, 43), (19, 25), (57, 27), (59, 11), (59, 25), (59, 35), (1, 27), (1, 43), (33, 25), (17, 11), (49, 43), (33, 11), (17, 35), (3, 25), (9, 35), (19, 43), (49, 27), (41, 27), (57, 35), (51, 11), (57, 11), (51, 25), (17, 43), (33, 27), (49, 11)]
def r1sG : List Nat := [0x3, 0x21, 0x13, 0x9, 0x29, 0x9, 0x3, 0x11, 0x3b, 0x39, 0x3b, 0x33, 0x11, 0x9, 0x3, 0x1, 0x21, 0x9, 0x1, 0x3, 0x1, 0x31, 0x33, 0x29, 0x13, 0x29, 0x39, 0x31, 0x29, 0x13, 0x33, 0x13, 0x39, 0x3b, 0x3b, 0x3b, 0x1, 0x1, 0x21, 0x11, 0x31, 0x21, 0x11, 0x3, 0x9, 0x13, 0x31, 0x29, 0x39, 0x33, 0x39, 0x33, 0x11, 0x21, 0x31]
def r2sG : List Nat := [0xb, 0x23, 0x1b, 0xb, 0x2b, 0x19, 0x23, 0x19, 0x1b, 0x19, 0x2b, 0x23, 0x1b, 0x1b, 0x1b, 0xb, 0x2b, 0x2b, 0x19, 0x2b, 0x23, 0x23, 0x1b, 0x23, 0xb, 0x19, 0x2b, 0x19, 0xb, 0x23, 0x2b, 0x19, 0x1b, 0xb, 0x19, 0x23, 0x1b, 0x2b, 0x19, 0xb, 0x2b, 0xb, 0x23, 0x19, 0x23, 0x2b, 0x1b, 0x1b, 0x23, 0xb, 0xb, 0x19, 0x2b, 0x1b, 0xb]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x3b3b3b0b0b0b, 0x393939191919, 0x3b3b3b191919]
def goalM : Nat := goal_266 &&& dom_266
def NN : Nat → Nat
  | 4 => 8
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf57807b5ed3db8c8c13225828f00f2d46dd94b5f3993692c157f0deb0397911c
  | 5, 0 => 0xf373f1a7a36443732b02ffc9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x76504a7324a6514a876476304a6314a9724ba734
  | 5, 0 => 0xa765450a76340a7654
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a0a0a000a00a0a0a0a00000000a0a08080a0a0808a0a02020a0a0202a0a00000a0a0000a000a000a000a0080808080808080880008000800080020202020202020200a000a000a000a0000a0a00000a0a00000000a0a0a0a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xdfa69ebdc65e75bf0d3d7b843c4afb6c7f6b42fe2fff7fffff7bfbebecb1fdac03f0816403c5a089ce05140770a426a280000e00000500ebafe23d6f6575e9bfc3a5f7631d04d38094ff03d903cb0a11ef0ed
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffffffffffffe44d4a192ec314bfffffffffffffa8c8558a4473a45190ab1488e749fbafdf7d3fdef7bfbddbafdfeaff6e3b3554bf51d1010891408054004502082c0210ab9bd53addc62deecad79b44f3ad
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcba59896bf1ee30aa36443738b364d7274dc751e2b02ffc9
  | 5, 0 => 0x50c5ef86184535cf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x29
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_203 roots_203 4 s ws hint
  | 1 => checkCutEntry dom_244 roots_244 5 s ws hint
  | 2 => checkCutEntry dom_256 roots_256 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_266 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_203 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_244 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_256 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_266 goalM u ys) : RunD dom_266 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_266 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
def RootG (s : Nat) := ((roots_266.map (· &&& dom_266)).sublists.all
  (rootCheck dom_266 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_266 roots_266 goal_266 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_266

theorem low_266 : Lower dom_266 roots_266 goal_266 6 := S_266.noCircuit

def dom_285 : Nat := 0xaa00aa00aa00aa00
def goal_285 : Nat := 0xa8000a000800
def roots_285 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_285 : Lower dom_285 roots_285 goal_285 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 9, 11)] (by decide +kernel) (by decide +kernel) low_227

def dom_292 : Nat := 0xaa000000aa00
def goal_292 : Nat := 0xa80000000800
def roots_292 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_292
def pairsG : List (Nat × Nat) := [(9, 11), (41, 43), (13, 45), (15, 47), (41, 45), (15, 11), (9, 45), (41, 47), (9, 43), (13, 47), (15, 43), (41, 11), (15, 45), (13, 11), (9, 47), (13, 43)]
def r1sG : List Nat := [0x9, 0x29, 0xd, 0xf, 0x29, 0xf, 0x9, 0x29, 0x9, 0xd, 0xf, 0x29, 0xf, 0xd, 0x9, 0xd]
def r2sG : List Nat := [0xb, 0x2b, 0x2d, 0x2f, 0x2d, 0xb, 0x2d, 0x2f, 0x2b, 0x2f, 0x2b, 0xb, 0x2d, 0xb, 0x2f, 0x2b]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xf0f0f0b0b0b]
def goalM : Nat := goal_292 &&& dom_292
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
  | 0 => 0x892b62c1428ebd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7de52dcefab1054
  | _ => 0
def HintB : Nat → Nat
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_292 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_292 goalM u ys) : RunD dom_292 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_292 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_292.map (· &&& dom_292)).sublists.all
  (rootCheck dom_292 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_292 roots_292 goal_292 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_292

theorem low_292 : Lower dom_292 roots_292 goal_292 4 := S_292.noCircuit

def dom_303 : Nat := 0xaaaa0000aaaa
def goal_303 : Nat := 0xa8a800000800
def roots_303 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_303 : Lower dom_303 roots_303 goal_303 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa00, 3, 11)] (by decide +kernel) (by decide +kernel) low_292

def dom_315 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_315 : Nat := 0xa8a80a000800
def roots_315 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_315
def pairsG : List (Nat × Nat) := [(3, 11), (33, 35), (19, 27), (9, 11), (41, 43), (7, 39), (9, 25), (3, 35), (13, 45), (17, 25), (5, 37), (15, 47), (33, 37), (41, 45), (55, 39), (29, 25), (59, 27), (53, 37), (61, 45), (57, 25), (15, 11), (59, 43), (31, 27), (63, 47), (51, 35), (17, 27), (9, 45), (9, 27), (1, 37), (5, 39), (33, 39), (3, 27), (1, 11), (33, 43), (41, 47), (9, 43), (1, 25), (5, 45), (7, 47), (3, 43), (1, 35), (13, 47), (3, 39), (33, 45), (13, 25), (7, 35), (61, 47), (21, 25), (49, 35), (51, 27), (41, 35), (19, 11), (15, 43), (59, 47), (23, 39), (41, 25), (53, 45), (57, 43), (15, 39), (49, 25), (29, 27), (51, 39), (41, 11), (19, 35), (29, 45), (7, 11), (13, 37), (21, 37), (31, 47), (51, 43), (53, 39), (23, 27), (41, 37), (15, 27), (49, 37), (15, 45), (19, 25), (55, 47), (13, 11), (57, 45), (7, 37), (57, 27), (63, 39), (63, 43), (31, 25), (59, 11), (61, 37), (55, 35), (55, 37), (63, 27), (63, 45), (31, 11), (59, 25), (59, 35), (61, 25), (1, 45), (1, 27), (3, 47), (9, 47), (33, 47), (1, 43), (1, 39), (5, 47), (13, 43), (5, 25), (53, 47), (21, 39), (9, 37), (17, 37), (13, 39), (49, 39), (7, 43), (5, 35), (41, 39), (51, 47), (3, 37), (33, 25), (17, 11), (49, 43), (21, 27), (33, 11), (21, 45), (13, 27), (57, 47), (23, 47), (17, 35), (3, 25), (7, 27)]
def r1sG : List Nat := [0x3, 0x21, 0x13, 0x9, 0x29, 0x7, 0x9, 0x3, 0xd, 0x11, 0x5, 0xf, 0x21, 0x29, 0x37, 0x1d, 0x3b, 0x35, 0x3d, 0x39, 0xf, 0x3b, 0x1f, 0x3f, 0x33, 0x11, 0x9, 0x9, 0x1, 0x5, 0x21, 0x3, 0x1, 0x21, 0x29, 0x9, 0x1, 0x5, 0x7, 0x3, 0x1, 0xd, 0x3, 0x21, 0xd, 0x7, 0x3d, 0x15, 0x31, 0x33, 0x29, 0x13, 0xf, 0x3b, 0x17, 0x29, 0x35, 0x39, 0xf, 0x31, 0x1d, 0x33, 0x29, 0x13, 0x1d, 0x7, 0xd, 0x15, 0x1f, 0x33, 0x35, 0x17, 0x29, 0xf, 0x31, 0xf, 0x13, 0x37, 0xd, 0x39, 0x7, 0x39, 0x3f, 0x3f, 0x1f, 0x3b, 0x3d, 0x37, 0x37, 0x3f, 0x3f, 0x1f, 0x3b, 0x3b, 0x3d, 0x1, 0x1, 0x3, 0x9, 0x21, 0x1, 0x1, 0x5, 0xd, 0x5, 0x35, 0x15, 0x9, 0x11, 0xd, 0x31, 0x7, 0x5, 0x29, 0x33, 0x3, 0x21, 0x11, 0x31, 0x15, 0x21, 0x15, 0xd, 0x39, 0x17, 0x11, 0x3, 0x7]
def r2sG : List Nat := [0xb, 0x23, 0x1b, 0xb, 0x2b, 0x27, 0x19, 0x23, 0x2d, 0x19, 0x25, 0x2f, 0x25, 0x2d, 0x27, 0x19, 0x1b, 0x25, 0x2d, 0x19, 0xb, 0x2b, 0x1b, 0x2f, 0x23, 0x1b, 0x2d, 0x1b, 0x25, 0x27, 0x27, 0x1b, 0xb, 0x2b, 0x2f, 0x2b, 0x19, 0x2d, 0x2f, 0x2b, 0x23, 0x2f, 0x27, 0x2d, 0x19, 0x23, 0x2f, 0x19, 0x23, 0x1b, 0x23, 0xb, 0x2b, 0x2f, 0x27, 0x19, 0x2d, 0x2b, 0x27, 0x19, 0x1b, 0x27, 0xb, 0x23, 0x2d, 0xb, 0x25, 0x25, 0x2f, 0x2b, 0x27, 0x1b, 0x25, 0x1b, 0x25, 0x2d, 0x19, 0x2f, 0xb, 0x2d, 0x25, 0x1b, 0x27, 0x2b, 0x19, 0xb, 0x25, 0x23, 0x25, 0x1b, 0x2d, 0xb, 0x19, 0x23, 0x19, 0x2d, 0x1b, 0x2f, 0x2f, 0x2f, 0x2b, 0x27, 0x2f, 0x2b, 0x19, 0x2f, 0x27, 0x25, 0x25, 0x27, 0x27, 0x2b, 0x23, 0x27, 0x2f, 0x25, 0x19, 0xb, 0x2b, 0x1b, 0xb, 0x2d, 0x1b, 0x2f, 0x2f, 0x23, 0x19, 0x1b]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xf0f0f0b0b0b, 0x1f1f1f0b0b0b, 0x3b3b3b0b0b0b]
def goalM : Nat := goal_315 &&& dom_315
def NN : Nat → Nat
  | 4 => 34
  | 5 => 394
  | 6 => 447
  | 7 => 46
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa0c0090e1d6fa2ad53b7967d4ff09ffcb98c3bacb239a31c4dff24aa0c1271a99f9db3d93ab0b7792ca9ed2910ea1818cb534138b91716589659d74857562486d24d63b6a4e336d654daf0457b96ed653890127518bc7664f5ff37542c6fb043f6a79d93e46b72b24de6498228633a11fda1c011bdca4290dab0c720a6eb49c0893697c04410d2c
  | 5, 0 => 0x2689d59e266a0a6a24b5345624b368142328623820d3876520713a482059faa6200986061fb8561a1f3c73511f267ab91e8a99e71d0d38801cceb7e61cc2b41c1c2ccbdb1bff40901b5ee8ac1acd0d4b1ac4ed731ab1920b1aad333d1a43fc841994ff8b192394f218b8572118b3cb12188dfbab186946ae184005a617d35e6d170cb49d16a646f31687f72116205930161f17d612513f6d124c31e8112021bc110e217410df311d0fe909470f7acf580e8abf540e1dd4120df2c47a0dbca4ca0d68b4020cc6b44e0cabdbf00bc6f0890b9839e40a9ae05d0a862087088fb9b607e4d88606b94416063e20bd0472cab603fff768029a427301893ddd0129a547
  | 5, 1 => 0x4f11434b4ed3f8174e75af644c4e9bb44b73837e4b297ae54afc268c4a98f42749d14db5493af2d94860411847d3866247bdeb504759f9a345934a284509f48842db4d4a42c74d7542a5d61a425ee7a941cd0c4841a6865340f11f9c3eef7bea3e9ad2893d485c233cef2f153c97b22e3c0188073895c1a73815912a380e207137e4cf8237df301a37bef23b374834ff36f0e8463669edb635c6ce2f34f2c37734bca3c73442da06342fa96b33e336f133b4b30333783476314c608531365c7530c418cf3019fc5e2f15eef22e44fe092dd18df72cf2f3172c5f95162c4982572c20ca312b7c98b92b1b9d422a9a146c294327da288f567d27a80861268ec765
  | 5, 2 => 0x7b03fd4d7afe8d247a850065780e321276b4ca9b7611424875d3f71475cf65c8759778877589ee6b751b5bb374f8130a73b4c4a471fe224e71cab22c71b7d4da7188f0b3713e0b1970d9f70970bf0c3a70aaad186f1237286f1176606ebeaeaf6e849cb16ddd96806d66398e6b3927336b0a36dc6ab84b696a32235369fe8b8a69eafed768e173e5681dca3968108e5367e7aa8966dfb9c565d8b5e56589955864a577b263ace1f46397b12b5f7489195e745c1f5e605c4a5d7e2cbd5b7f05165a888abf5a7833735a5f49b759f5e87059b2480158b34a8c56ff1b4c561ec6055544fd0654faf0c35403fe5053f2f214532d658550da816450a18355504326d7
  | 5, 3 => 0xa652b434a5fe27fca5f2a2bfa59719bca4e2db9ca4d8dbbba4d12e4aa28fb740a25b8dbca13dac4e9f0c4dab9d11e7129cb6cbe69c559b049b3016219ad1534b99d8b2e79944dbb998fe214b983e0a16972a451d96c2b7ed9594b61e9579c61b954259f695353cf194c4f1ef94a4b3dd947f74f293ab0b7792de0462927e387b90eeafb3902607848fbc7c6e8ef1408d8dfa33938da33a358d1b6a9d8cd719ee8bcced508b8400c48b630f008a435f1c8976a5558949ccc788ff4863887003c8871df8d685e8d57f85979a5f856de905836e2d99826ec8b98213c75681613b22808bfba77f1e836f7ec042637eb6f63f7e971abf7d41dda57d03fcdb7c60a92c
  | 5, 4 => 0xcb9488a3cb6910d8cb1e8c74ca8c97dfca88a433c9c1fa63c978f5d3c8e0f46bc8a2c2a3c7cfba9fc61200f3c5af5bc2c5293232c3c3673ac39476e3c35bfc82c2e232c1c18bb194bf81be28bf7bfa14bf69f9ccbf0a6136bebfbb1bbe51d24abd3b8c42bd3b664dbd30cfa5bc5cf162bb2850baba4e87bbb9de035fb9d72ac9b8fc7cc9b8df633cb8851fd7b84c3bc1b7fec920b7eea9d9b3f2ce53b34b17f4b2808cbbb2630dfdb0ddf2c0b06c886caffb79ceaf857d9faf441a4cae2f040fae1f38d4ae174750addfe6fead7e2bcfad4e1ba4ad1d7084ac638458ac4a7354ac131afeabec2766abbf1659a93c490aa8fefdd6a7c2edada757e761a6fd023b
  | 5, 5 => 0xf9e243f6f8d6608cf8577c49f6870344f623e8a9f4d1a435f150184ff149ccf6efff2b0feff7c204efdaa877efa647f6ef564418ef4cf7f4ee8691bcee0b6b77edf1b2a0ed090a21ecf6aae1ecd43dc9eb140d73eacad6f0ea01d494e9e231bee87c13f5e87ad05be669f8c9e58e14bfe588c450e35cf05fe0ecb619e0ca9edede3969edde31de7fdcefd7a3dbf86da0db1accfddaf2cd50daedf46fdaa3700bda58c9f0da1d2280d936cc85d8c2207ed8a4f124d6c15f8fd600e7bdd5babe02d4ea9fbdd4787211d468b310d388cd2bd31319fbd2ed82e7d2454b95cee6054dced47824ceb48656ce142e72cdb0b576cd6d5b5ecc29280dcbcaa853cbacb147
  | 5, 6 => 0xfd4c6296fd4794cbfcd037d9fc790905fbf66edafb223876faa463e8fa874a5bfa6f9607fa457dbf
  | 6, 0 => 0x284268af27a80861275889f0261e40fd2614827422e3e63022c1ea3c21952956206719e32058adfe1ebe8e0c1dff137b1d5a9f821d0d38801ce027611c6979181c4e4c001c4118391c22ad2b1bf3a06f1b0a423d18ed8f3c18e0a3a018cd654918b3cb12186946ae17da021317c93fbd16b9f9d816a4a1be1687f721159d6bcc157a80e61488f89113c30d1f131791a8128f602912606fd212209ca5113299d710f789ec10c3549b0fb66e8d0fa848cf0e828a870e35f2bb0e08c0c60cabdbf00c0a1eca0a57e2d309eefeb00904735b057b4093055f36cd053e38e2050176d204376fdc035496cb032a18eb01893ddd0121d32500e1cd8e00a809640079d32e
  | 6, 1 => 0x52fe752e5222b5b75213cd7451940d9a50bd84005012088b500e1cc34fdbe8db4fb2d71f4ee5f85f4ed3f8174cc2fe3c4ca564984c4b3f214bf86c0b4aaefdc74a4bf882488853ff47b3ff534768c76b46fb374243e0d4be42c74d7541ad9149418ad45e4128a10e3f4d614d3ec93eba3e7cf5053e5af9113e18f0e33af3f3df3a1a2ae039cb130b3996cfdf38c81fee38a64755380287ed37e75ad5370370a3367f9d8d3535f1b8344cd9e734334d0133e778493374ad6c33624e923226301f31dbabbb31c58c07312bbfee31138fbb306785232ffa5c2e2fdb58a82f94181a2f15eef22e7431cc2e0684432db9ab7a2c097cc02a9a146c2a58eb3a296dbfe4
  | 6, 2 => 0x71d0b4b07177cf43713e0b197064421a702ea06a702487f56f9ece846f54d76b6f2ee1c56f1237286e02cc796dfb363f6df7c23e6de5b2ec6dbbc48c6d9bdcca6d06e2256c5e01f96c5312286b626beb6b0c16146a7a3ab36a03fd34688ad35b6860f87a6324a6ca62f2cb7662793eb761f3f2dc6169d40861122f1b61015e8160f1c1e95f79e3935eb871035e605c4a5e1e84a15d7e2cbd5cec515c5cc1afe35c9609085c6c52da5c34af795bfc0a7b5ae670225ad30f235a888abf5a624d8f5a3b2bc259f2a27e59e883ce592bf8ae56c8d40e568d02b45637a5db55dec06e55853d055576c91c5559af8f551bb314550e6c9d5395d2f053361d50532d6585
  | 6, 3 => 0x921bc0c89130875c90f33c2890211cad9006956a8f465c218e735b488e20a53b8dd9f0198d8d54518d1a9dfe8d002ab38cff7acd8cd719ee8c4787578c2a6dca8bc7af3f89c1608e897ec1c187f710ce87e3d06785a9a3c0859d0c09830b8f138284375982189910821366fc81f7ffeb811d624180ba169a801859747fae8ee67fa8f1d87fa07e897eb6f63f7ea29c0a7dd42c587d88dd2a7d6086087d1337f07cab3df07c9a6d567c8d98ac7c8ad0be7c60a92c7bbeec067ab505b87a82afae7a517fd87a34d53b796259fd77e61240779519507790e9ae75d43a9775d3f71475977887749f631674880dd8747de07673faefcc733babe27287966671f4457c
  | 6, 4 => 0xb41d665fb3d718ebb35d4f2ab24de47bb242da40b1cda2ccb1b06f23b023cbebafc3f8f1afbb599bacfc0ee1abdde186aae83006aabd7a27aa0c6a1da9a6305fa8fefdd6a89889a2a87d5c8aa8147281a7f7f9f6a7c37c9fa782e816a726afa5a6bfdabca55a6f63a54cc2f1a539fa98a482ac12a37cdf3ca2beeb03a292e4d3a2666d4ea24fb1a9a1263d01a0fda6b7a0e08d2aa03e3f5aa006c42b9fca990a9eb4b9399e85cc679e6725e49c81c4319bb5da1d9a3baadf9a2c7ba79a0db87699c1e11e9921ebff983e0a1697f9b80197e1e485972e9f6796c2e2059623426195d30e39951ef99e9464ae46945f431794224ac693a73a4892ccc8b692c0c766
  | 6, 5 => 0xd8a61db4d8950f5fd7466a06d6c3f7eed5e9f1c5d5a12396d5607754d4fd4873d39c2793d331b349d2454b95d1d60722d110849ed10c691ad0986b8ed0929f59d0496dadd042ea23cfd324c8cf42ba25cef65dffcdfd2147cd825311cd66b1a1cc4cc1eecc0dd694cbe97cb5cb6910d8cb3f26a3cb0fb3b6ca7e8583ca59a629ca51d533ca2979a5c9bda8c4c8951db6c7e08c27c6cf4f5bc6813edbc622081ec5687a43c31bf6ebc2e232c1c2bfbe7ac27162e3c1c89ab0c10ad4dac0eb3881c0d3096dc0b65ed0bf9cc6bfbe7fed3dbe58b073bdb229e7bdaefc54bd6ec87bbd0d0edfbc8c49d2bc799bffbc5cf162b902e0bab8a46e02b5d408b5b5735a45
  | 6, 6 => 0xff77c8b0fefb295dfe98e010fe7c3573fe6ff1cefdc271cefd548067fd4794cbfd09fc03fd0681f5fccf556cfbbd1073fb9ab4c4fb0b92e9fae8021df9b07d08f9875974f8cbd7b8f84a5918f642b922f6121264f4401a24f2e97bb2f21408f0f1cd664cf16ec0b2f028f988ee325f0fedde5a6aeda939a5ed88f994ed6c3902ed155344ecb1bb1aec3f0664ebdbf8f8ebb7b0a2eba63305eb576e4ceae97f53e9e231bee9a52a0de91c464ce8c899ade8ac4704e89e6107e7edcfd1e7828b8ae7021fade6179458e5c2887ae588c450e548beb9e4db75e5e4c72df3e4aefb51e3799afce35cf05fe2ffd13bdf4ef348de7b4196dd9ce3dadcb14a43
  | 7, 0 => 0xffce4065fe98e010fe7c3573f1e33d02ec2bae2ee76c0702e485b15fe2ffd13bdc2cfc87da18fc12d7f2524ad0929f59cef65dffcde6f350be7fed3dbdde3017b55aeff3b35d4f2ab24de47b98ac46c590f33c28891a7b5383aa186f7d1337f0766c1df8758192a3744574305e605c4a5ad30f2359e883ce505536cc4341173642c74d75411a6d6e33ecaa5d2fa83da52f34975529a1cf9b27a80861209a85a71c4118391161fe360e08c0c6050176d203e7dec100e1cd8e
  | 8, 0 => 0x5e605c4a
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xbdb28d6248d231f0949d8f470648d2d28094b28d5b284b29d8d284b29b47174b2482d174b28d620248d6250094b23a28174b2998d484b28d470e4b2231f174b2928d234b22d28174
  | 4, 1 => 0xb26250174b6b28d1f4b28c2d284b29b88474b28d28214b28d5c484b2a98d474b28d2d284b28d2c284b29b8d2949b8d470948d482d094b28d5b484b28d262348d3a28094b28d281e4
  | 4, 2 => 0xb28d281f4b2998d284
  | 5, 0 => 0xb28d6c470a5c28d472d095b2998d82475b2896c5b475b28d473a075c2b28d5b4758d81472d09582473a17095b2a68d6c475b26c5547175c0b29d88475b26c47140d5b2998d47015b2b1a08d3a5b2996c47175b28d2d29065
  | 5, 1 => 0x8d7d472d095b28d613a1b5c0b28d5b475c38d473a065b2998d7e475c0b2472d165b2896c2d295c2b28d2d295998d6c290958d6c5347095b28d6c6a625b2948d471b5b2997a6c475c0b247170d5896c472d095a08d6c3a095
  | 5, 2 => 0xc0b28d2c2958d472d23095a78d6c470958d6c470f095b28d83824758f8d473a0658d6c472d045b28d6c62035c0b29947175b2a08d2d1b5b2978c6c475c08d472d095b2472d1a1758d473a090658d65473a095c08d472c095
  | 5, 3 => 0xb28d6c2d245b2472d170156e6c472d175b29d6c29175b26f472d175bc8d6c62095b2998d504759d6c4717095b2ac8d5b475b2a78d6c295b2998d6c465b28d6c290f5c3bc8d6c625c0b28d2d295b28d6c3a0c5b28d3a29065
  | 5, 4 => 0xc0b2978c475b28d79613a5b282472d1756c624717095b26c4c471756c5b4717095b28b6c5b475bb8d472d1b5b28d6c471259d8d8247095b28d6c32295b2948d6c4758d6c291f095b26c3f2d175b28d4e472d5b2ac8d2d295
  | 5, 5 => 0xb294896c475b28d53471b5b2998d6c445c0b2998d465b28d473e3a5b28c6c5b4758d6c402d095b289472d1b5b2a08d3a1b5b2a08d6c2d5b26c472d195bba28d6c2d5998d471b0956c2d2917095b26c5b29175b28d855b475
  | 5, 6 => 0xb250472d175b28d6c52475c0b2948d475b2a78d471b5b28d471b0f5b26c462d175b28d746c295b28d472d0658d822d29095b28d806c625b28c6c2d2958d746c47095b29d8f6c4758c6c472d0958d825b47095b2998d291b5
  | 5, 7 => 0x6c3a2917095998d6c47095c0b28c5b475c0b2a08d2d5b5b2998d475b28d736c475998d4709065b2a28d2d235c0b28d613a5b28247170f5c0b28d5a475bcb28d621b5b28d756c475b29d471b175b26c5747175b28d7b6c2d5
  | 5, 8 => 0xb28d473a065b22d291b175b28d65473a5c0b28d59465c0b2462d175b28d6c58475b28d6c29265472d1b17095b262471b175c0b28c2d2958d6c5547095b25b471b175b2998d6c295b26c472d155c08c472d095b28d291f1b5
  | 5, 9 => 0xb29d8882475b28d6c47325c0b289472d5b28d473b3a5c0b2a08d3a5c0998d470958d472d1a095b2a38d6c47500b28d62504b28d5b471a5b28d74471b5c0bb8d472d5b250473a175b28d6c5d475b2a78d6c475b6b28d2d295
  | 5, 10 => 0xb28d5b470156c472d17095b29d6c47145c0b28d58475b28b6c472d5b26c5b47175c2bcb28d6258d49473a095b2998d29235b5b2472d175472d1709065c0b2998d295c0b28d53475b28d846c475b28d2d291a5b2908d472d5
  | 5, 11 => 0xb28d55471b5c0bcb28d625c0b29d47175b28d2d29015c1bb8d472d5b23a291b175b2998d471b58e6c473a095b26c2d29175c0b2a78d475b2a48d6c475c0b28d470f58d472d090159d8d6c29095b28247170d5473a1b17095
  | 5, 12 => 0xc0b25b47175b4b28d472d5b2908d473a5b2af998d475c0b28d291f5b2a0998d6c5b2a58d6c475b29d8d50475b28d2d29285b26c472d185b28d6c47115b28d746c4758d6c5b29095b2998247175c0b2988d4758d82472d095
  | 5, 13 => 0xb22d29231758d50472d095b26c29170f58d6c462d095b28d5b50475c0b22d29175b2998d470656c473a17095c08d472d065b28d4f472d56c47170f095b299827a475b5b2473a175c0472d17095473a1709065c0b26247175
  | 5, 14 => 0xb28d231f4b6b28d472d5b29d8d291b5b2472d1b175c0b2472d185c0b28d74475bb998d6c475b26c4b47175b2968d6c475b2a8a08d6c5b28d6c472659d8d471b095b28d502d29500b28d2d2848d6c5747095b28d472d025
  | 5, 15 => 0xb2948d82475b28d712d295c09f8d472d5b28d5b291b5c0473a17095b2a06c2d175c0b28d5b4658d62471b095b26c613a1758d5b471b095b28d836c475c2b2998d475b26c4717125b28e6c472d5b2946c47175b2998d81475
  | 5, 16 => 0xb28d2d27235b28d473a0258d472d09075b28d82613a5c0b2968d475b28d6c2d285b5b29d8d475b2998d472359d886c470959d8d47090658d50473a095c0b23a29175c0b2998d4758d2d291b095b2998d7d475c08d462d095
  | 5, 17 => 0xb5b28d5b475c3b58d472d58d5b4709065b26c29170d5bb6c472d175b28e6c473a56c47170d095b28d6c231f5b2ac998d475b2471b170f5b28d49473a5b29d886c295b2a08d822d5b2472d1706500b28d3a284c0b28d55475
  | 5, 18 => 0x8d6c2d29095c09f8d473a5b5b28d2d295c2b2472d175996c47170958d2d2909065b2a28d502d5b28d472d285b28d6c4c475b281472d175b26d472d1758d6c5b47095b58d472d095b5b28d62475b28d57471b58d624709065
  | 5, 19 => 0xb2a08d823a5c0b2472d175b2473a17065998d8247095c0b2472c175b27d472d1758d473a09075b2998c6c475b28d822d235c09d8d47095b2998d6c4058d6c47422d5c0b28d2d285b2996c29175b26c53471758d3a291b095
  | 5, 20 => 0xb2ac472d175c3b58d473a5c08d5b47095bcb26c62175b29d88471b5bdb28d472d5b28d50472d5b2998d8229500b29b8d474b2472d23175b2a76c4717500b28d482d4b2958d6c475c0b29d8d295b28982472d5c0b28d59475
  | 5, 21 => 0x8d2d2923095b29d8247175b28d6c61345b26c291f175b5b28d3a295b2471b170d5c08d2d290958d3a2909065b2a28d503a5b2928d6c295b2a78d82475c0b28d5b295b28d82470f5b58d473a095b28d87613a5c08d6247095
  | 5, 22 => 0xb28d50452d5c0b28d5747582472d17095b2948d6c295c0b28d2d2a5b2825b47175b26c472f175b28d2d291b5b26c402d175948d6c47095b299471b175c0b247170f58d472d1b095b28d5b471b5c0b2998c475b2978d6c475
  | 5, 23 => 0x9d8f6c47095c0b2978d475b28d48472d5c08d3a29095b2998d471a58d473e3a095b2822d29175b2a08d6c625b28d472d075b2a08d6c5b5c3a08d6c2d58d6c613a095b26c4717115b2746c47175bdb28d473a5b29d8d47065
  | 5, 24 => 0xb28d6c5e3a5b5b28d472d58d472d09065b28d473a2b5b28d6247065b28d6c3a205b28d5b47065c38d472d065b28d8274475b26c472d165
  | 6, 0 => 0xb2998d6c5b476b2886c472d17600c0b29d8d475b2a29d8d6c47600b28d3a291b5b28d64473a346b28d6c473a13600b28d6c2d295c0bcb28d473a6b28d6c2d291b6b28f8d6c473a600b2996c47175008d473a1b095b28d6c473a096008d6c472d095b2998d6c68476
  | 6, 1 => 0xb28d8882472d6b28d472d291b6c0b28d47462d6b2998d6c47436b2998d6c2d296b28d6c53472d6c5b28d6c472d6b7b2896c472d6b28d6c472d256b28d6c5b56476b28d79473a376b28d726c472d6b28d473a1b176998d6c472d096b28d6c472d17600b2998d82475
  | 6, 2 => 0xb28d6c472d0f6008d6c473a095b2a28d6c2d296c0b7b28d472d6b28d7a6c472d6c0b28d473a09600b5b28d473a5b28d47412d1b600c08d472d095008d473a0906500c0b28d62475a28d6c472d096b5b28d6c472d6c3c0b28d473a600c0b28d5b475b2a28d6c5b476
  | 6, 3 => 0xb28d6c473a36600b28d472d1b5b28d6c473a386b2998d826c476c0b28d472d176b26c68472d176b28d6c6b472d6b28d6c472d1d6b2a28d6c412d600b28d2d29235bcb2998d6c476c4b2998d6c4768d6c473a0905600c0b28d2d295b2a78d6c472d6b28d6c472d146
  | 6, 4 => 0x8d6c473a0906600b28d6c613a5c3b2998d6c476b28d8882473a6b9b28d6c473a6c0b28d6c5b476b28d6c473a2e6b28d6c473a39600b282472d175b26c5b472d176b28d8268472d6c5b28d6c473a6bbb28d6c472d600b2948d6c475b2ae998d6c476c0b28d473a376
  | 6, 5 => 0xb28d6c6462476b28d6c2d29236b28d825b472d6b28d6c645b47600c0b28d3a295b28d6c473a146b28d6c473a0f6b28d47312d1b6c0b28d6c2d296b2998d472d1b600c08d473a095b28d6c4a473a6b28d6c66472d6b2998d6c47096a28d6c473a096c08d6c472d096
  | 6, 6 => 0xb28d8a6c472d6b2826c472d176c0b28d472d29600bb8d6c472d58d6c47452d096b28d6c472d056b28d6c473c2d6c0b28d473a1768d6c473d2d096bcb26c472d176b28d6c642d296b2a28d472d1b6b26c68473a176b28d6c6b473a6b28d746c472d68d6c64472d096
  | 6, 7 => 0xb28d6c53475b28d6c47312d6b7b2998d6c476b28d766c472d6b28d6c47170d600b2896c472d5b28d7864472d600b2a08d6c3a5b2aaa28d6c47600c2b28d472d500998d6c47095b2ae6c472d17600b28d81472d5bcb28d82472d6c0b28d47412d600b282473a175
  | 6, 8 => 0xb26c472d1713600c0b28d472c5b2a28d6c472d600b28d7d472d5b28d886c624768d6c64473a096b2a2886c472d6b26c472d17096b28d6c55472d6b28d886c5b476c38d886c472d6b26c473a34176b28d6c56472d6c3b26c472d176b26c472d1710600b2998d6c295
  | 6, 9 => 0xb28d6c472d1c6b28d6c473a056c3b28d82472d6b28d6c473c3a600b28d472d23500b2a78d6c47500b28d6c470f5bcb26c473a176b28d776c472d6b28d6c61473a6b2998d6c47176b28d886c2d296b28d6c643a29600c0b28d472d500b28d473a065b2a28d473a1b6
  | 6, 10 => 0xb28d6c4d472d6bfb28d6c472d6b3b26c472d17600b28d6c291f5b2a7998d6c476b2998d6c470f6b28d6c67472d6b28d473d2d1b6c0b2998d472d6b28d82473a35600bcb28d6c62500b29d6c47175b28d64472d1b6b29d8d6c68476b2ad8d6c472d6b28d82472d096
  | 6, 11 => 0xb2a2886c473a6b26c473a17096006c472d1709500b26c62471758d6c68472d096b2a28d6c3d2d6b28d7f6c472d6b28d6c6862476c3b26c473a17600b26c5b47175b28d6c685b476b28d47452d1b6beb28d6c5b476c38d6c68472d6b28d6c473a31600b29d8d82475
  | 6, 12 => 0xc3b28d82473a600b28d825b475b2886c64472d600b28d6c402d5b28d886c3a296b28d6c472d236b26c473a1713600b2998d471b500b26c2d29175b2a7a28d6c476b28d6c682d296b7b26c472d176b28d6c473a0668d886c473a096b29f8d6c472d6c0b2a28d472d6
  | 6, 13 => 0xb28d6c2d29276b7b28d82472d600b28d746c475b28d88472d1b6b2998d6c47296b28d6c6a472d6b2998d786c476b28d6c64472d6b2ad8d6c473a6b28d82473a096b2a18d6c472d6b28d6c473a1c6008d82472d0958d6c5b472d09600b28c6c472d5b2a08d6c473a6
  | 6, 14 => 0x8d6c68473a096b28d82472d176c38d6c68473a6bfb28d6c473a6b28d6c472d036bab28d6c472d6b28d6c67473a6b28d6c63472d6b28d6c5b54476b2998d6c47416b2998d6c66476b26c473a37176b28d6c5b5147600b28d822d295b28d6c5b2d296bcb29d8d6c476
  | 6, 15 => 0xc3b29d8d6c47600b26c3a2917500b2998d6c475b28d6c683a296b2ab8d6c472d6b2998d6c471b6bc8d6c472d096b29f8d6c473a6b28d6c47302d6c0b2a28d473a6b28d82473a3768d6c473a09086b26c472d17146006c473a17095bcb28d6c5b476c3bc8d6c472d6
  | 6, 16 => 0xb28d886c472d6b28d6c6a473a600b2472d1b175008d82473a095b2ae8d6c5b476b28d68472d1b6b28d827a472d600b28d6c554758d826c472d096c0b28d64472d6b29d8d6c47096b28d6c57472d6b28d7c6c472d6b28d826c5b476bcb28d6c2d29600c0b28c472d5
  | 6, 17 => 0x8d6c473a34096b28d6c6247096c0b28d47452d6b28d6c5b47096c38d6c472d096b26c472d29176c3b28d6c62476b2786c472d176c3b28d6c5b476b2938d6c472d6b2ae8d6c2d296b28d866c5b476c0b28d473d2d6b28d88473a1b6b28d826c2d296ae8d6c472d096
  | 6, 18 => 0xc0b2998d475b26c473a17146b26c473a170f6b2a2998d6c47600b28d472d1a5c3bc8d6c473a6b28d6c2d29096b28d6c472d0b6b28d6c3a34296b28d82473a1768d6c473a35096c3b28d6c2d296b26c47412d176b28d6c473a036b28d5b472d1b6b2918d472d1b6
  | 6, 19 => 0xb29d8d6c29500b2473a1b17500b26c472d175b28d6c68472d6beb28d6c472d6c0b28d88472d6b26c472d1b176b8b28d6c473a6009d8d6c47095b28d7c6c473a6b28d6c472d006b28d6c5b47226b28d806c472d6b28d896c472d6bc8d6c473a096b28d6c3a35296
  | 6, 20 => 0xc3b28d6c3a29600b28d6c5b295b7b28d6c5b47600b28d82472d5b29e8d6c472d6b2918d6c472d6008d6c6247095b28d6c472d276bcb2a28d6c2d6b28d6c4737346c38d6c473a096008d6c5b47095b28d746c64476b28d6c473a33600b28d472d015bcb28d472d1b6
  | 6, 21 => 0xb2706c472d176b28d472d1b096b28d6c5b47176b28d6c473a006c3b28d472d1b6b28d6c54472d6b28d806c473a6b7b28d6c2d296b28d6c51472d6b28d6c3a29096008d6c2d29095b28d6c473a0b6c0b2998d6c476b78d6c472d0968f8d6c473a096b2996c472d176
  | 6, 22 => 0xb29a8d6c473a6b28d6c2d29176c4b28d6c472d68d6c473a3709600b26c473a175b28d6c69472d600b26c47170f5c0b28d88473a6b28d473a351b6b2998d82472d68d6c472d1709600c0b2472d175b2998d6c64476b28d6c6247176b2a26c472d176c0b28d68472d6
  | 6, 23 => 0xbcb2a28d6c3a6b2a78d6c5b476b2998d6c4745600b29d8d471b5c0b28d5b472d6b2a28d82472d6b28d8c6c472d600b28d6c57475b28d6c3a37296b28d6c2d2925600b28d50472d5b2998d6c473d600b28d6c462d5bcb28d473a1b6b28d50472d1b6bcb28d6c472d6
  | 6, 24 => 0x8d6c473a1709600c0b2473a175b2a26c473a176b28d473a1b096008d472d1b095b28d6c472d096c0b26c472d176b28d6c613a37600b28d62471b5c3b28d473a1b600b28d5b471b5c3b28d6c472d6c3b2886c472d6008d6c3a29095b26c4d472d176c2bcb28d472d6
  | 6, 25 => 0xc0b28d8c472d68d786c472d096b299938d6c476bcb28d6c452d6b28d6c3a29176b28d6c50472d6b28d6c5f473a6b28d827f472d6b28d786c5b47600b28d2d291b5b28d6c472d13600c0b28d462d5b7b28d472d1b6b28d6c60473a6c0bcb28d472d6b2998d886c476
  | 6, 26 => 0xb26c47452d176b2b0998d6c476b28d8264472d6c2bcb28d473a6b28d473a371b600b26c47170d5b26c473d2d176b28d472d1b1768d6c4a473a0968d6c47412d096b28d786c2d296b28d6c472d22600b29d886c47500b28d50473a5b26c64472d1768d6c472d29096
  | 6, 27 => 0xc0b28d473a3568d6c472d1b096c3b28d6c473a600b28d6c5b475b26c47302d176b29c8d6c473a6c0b28d472d09600b5b28d472d5b28d473a09066b2ae8d64472d6b28d6c5b471b6b3b28d6c472d6b5b28d472d1b6c3c0b28d472d6c3b2886c473a6
  | 7, 0 => 0xb2998d6c472d600b28d473a1b500b28d6c472d5b28d6c472d1b6b28d6c47412d6b28d6c472d296b28d786c472d6b28d6c473a17600b28d472d1b500b28d6c3a295008d6c473a095b28d6c473a376b28d6c472d17600b28d6c2d295b7b28d6c472d6b28d6c473a096
  | 7, 1 => 0xb28d82472d5b28d6c5b472d6b28d886c473a600b26c472d175b28d6c68472d6b28d6c64473a600b2998d6c475b28d6c47452d6b28d6c473d2d6b28d6c64472d600c0b28d473a5b2a28d6c473a6c0b28d6c472d600b28d6c473a500c0b28d472d5b2a28d6c472d6
  | 7, 2 => 0xb28d6c62475c3b28d6c473a600b28d6c5b47500b29d8d6c475bcb28d6c473a6b28d6c473a356b28d6c473a346c3b28d6c472d6b2ae8d6c472d600b28d82473a5b28d826c472d6bcb28d6c472d600b26c473a175b28d6c68473a6
  | 8, 0 => 0xb28d6c473a5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000088880000222200aa22aa000022220000222200000a0a0a0a0a0a00000a0a00000a0a000008080000080800000000aaaaaaaa00000000aaaa000000000000aaa0aaa000000000aa00aa000000000088888888000000000a0aaaaa000000000a0a0a0a000000000a000a000000000000aa00aa000000000000aaaa
  | 1 => 0x202020202020202020202020200020000aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa000a000a000a000a0000aaaa8888aaaa0000aaaa00aaaaaa0000aaaa0000aaaa0000aaaa0000aa000000aaaa000022220000aaaa000000000000aa000000aa000000a8a80000a8a80000a2a20000a2a20000a0a00000a0a0
  | 2 => 0x2222a2a22222a2a222222222aaaaaaaa2222222222222222222222222200220022002200aa00aa000a0a0a0a0aaa0aaa0a0a0a0a0a0a0a0a0a0a0a0a0a000a000a0a0a0a000000000a0a02020a0a02020a0a00000a0a00000a020a020a020a020a000a000a000a0008080808080808080808080808000800020202020a0a0a0a
  | 3 => 0xa000a0a0a000a0a0a000a000aa00aa00a000a000a000a000a0000000a000000088aa88aa00aa00aa888888888888888888888888888800008888888880808080888888880000000088888080888880808888000088880000880088008800880088008800000000002a2a22222a2a222222aa22aa22aa22aa2222aaaa2222aaaa
  | 4 => 0xa0aaa0aa00aa00aaa0aa00aaa0aa00aaa0a0aaaaa0a0aaaaa0a0a8a8a0a0a8a8a0a0a2a2a0a0a2a2a0a0a0a0aaaaaaaaa0a0a0a0aaa0aaa0a0a0a0a0a0aaa0aaa0a0a0a0a0a0a0a0a0a0a0a0a000a000a0a0a0a000000000a0a0a020a0a0a020a0a02020a0a02020a0a00000aaaaaaaaa0a00000a0a00000a020a020a020a020
  | 5 => 0xa8a0a8a0a8a0a8a0a8a0a8a0a0a0a0a0a8888888a8888888a2a2a2a2a2aaa2aaa2a2a2a2a2a2a2a2a2a2a2a2a2a0a2a0a2a2a2a2a222a222a2a2a2a2a200a200a2a2a2a222222222a2a2a2a200000000a2a22222a2a22222a2a20000a2a20000a222a222a222a222a2222222a2222222a200a200a200a200a0aaa0aaa0aaa0aa
  | 6 => 0xaa00aaaaaa00aa00aa00aaaa00000000aa00aaa0aa00aaa0aa00aa00aa00aa00aa00aa00aa000000aa00aa00a000a000aa00aa0022002200aa00aa0000000000aa00a000aa00a000aa002200aa002200aa000000aa00aa00aa000000aa000000aa00000000000000a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a8a8a0a0a8a8a0a0
  | 7 => 0xaaa0aaa000000000aaa0aa20aaa0aa20aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aaa0a0a0a0a0a0a0aaa00000aaa00000aa88aa88aa00aa00aa22aa22aa22aa22aa22aa2222222222aa22aa2200000000aa22a222aa22a222aa222222aa222222aa22222222222222aa220000aa220000aa0aaa0aaa00aa00aa00aaaaaa00aaaa
  | 8 => 0xaaaa0000aaaaaaaaaaaa0000aaaa8888aaaa0000aaaa0000aaaa0000aa000000aaaa0000a2a20000aaaa0000a0a00000aaaa000022220000aaaa000000000000aaa8aaa8aaa0aaa0aaa2aaa2aaa2aaa2aaa2aaa2aa00aa00aaa2a2a2aaa2a2a2aaa22222aaa22222aaa0aaa0aaa0aaa0aaa0aaa0aa00aa00aaa0aaa0a0a0a0a0
  | 9 => 0xaaaaa0a000000000aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000aaaa8888aa008800aaaa8800aaaa8800aaaa2222aaaa2222aaaa2222aaaa2200aaaa2222aa222222aaaa2222aa002200aaaa2222a2a22222aaaa222222222222aaaa222200000000aaaa0202aaaa0202aaaa00aaaaaa00aaaaaa00aa00aa00aa
  | 10 => 0xaaaaaa22aa00aa00aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaaa0000000000aaaaa8a8aaaaa8a8aaaaa8a8aaa0a8a0aaaaa8a8a8a8a8a8aaaaa2a2aaaaa2a2aaaaa2a2aaaa2222aaaaa2a2a2a2a2a2aaaaa2a222222222aaaaa222aaaaa222aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0
  | 11 => 0xaaaaaaaaaa000000aaaaaaaaa2a2a2a2aaaaaaaaa0aaa0aaaaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaaa000a000aaaaaaaa88880000aaaaaaaa88008800aaaaaaaa22222222aaaaaaaa0a000a00aaaaaaaa00aa00aaaaaaaaaa000a000aaaaaaaaa0000aaaaaaaaaaaa00000000aaaaaaa0aaa0aaa0aaaaaa22aaaaaa22
  | 12 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaa2222aaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaaa0aa00aaaaaaaaaa00aa00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc008800200010a02041024c0801008a1f7bbbdff8001518ec0ccbffffe0037ff051329fd8000410440841b3f7c00355a613a183f80001100c08c0d9fde0032df411a083f8000010040840d9fdc0030db40080002000000000000048080000081f6a9bdf788115a9f9458b7f9be508fed32a014000810109990488000024082049681adc408114a9f1450b2682c508d680400288408104a15141012080c508948d008800208111a92845824c0805008a5e429b9f780015a06841837f9be100fed6028183780001000800805999e0002cd0000080400000000000000080c000048f2a995738001108a8048a5f1b20006a5c409a9f780014a06041037f9bc100de9
  | 1 => 0x2972583d800285004a85091f5e08325a0952480c000285004a85080e4c08305af7ffffff81817feeeddfbfffff127ffff7fdffff89917effbd5bbffbff52dfeff3fdd77b818134eaa94badf3f30256a7617c503b80001420a80b0d93d3001287d51ba9ff88115b96c4dc3ffffc503dfff7bbbdff80015b8ec4dcbffffe103fffc51ba9ff80014b0644943ffffc103dfb0512288c00004b0444941a0e4c10395a051329fd8000410440841b3f7c00355a011200080000010040840806400030120402288400004b044494120c0c102958c409a1c200014a06041036e0a0100da18513a9fd80014b0644943b7f7c103d7a8401a1c000014a060410326020100d20
  | 2 => 0xaff3fffdc043cf4f5f95fb7f7e1ebf7afffbffffc853dfdfdfddfffffe5ebfff2ff37ffdc042c54d5b85db3f7e0eb75a0d526a8c4042c5455b855a0e4c0eb15a0c0228844852cb155694520c0c5ca958fbffdd7fb02395aaeaefadffff2936ff697e583fb0229520eaaf0d9fdf2932df0956480c302285206aa7080e4d29305a09564008302285206aa70806412930122976583db0229520eaaf091f5f29325e2864500030229420aa2b0000032902042972583db02285004aa5091f5e29325a080208043022810042a4000c0c292058400c000230201020a02a04808121008500040000302000202022000001210000697a583f80029500ca8d0d9fde0832df
  | 3 => 0x8401a1c04e5d4a171410726020d48d20040028844e5c4a15141052080cd48948040020804e5c4a151410520000d48900000000004e5c00111000400000c48000f3fdd77bb7ad34eaa96badf3f3a356a7d00c80023fbd3ab2a47a24c081f148a5100400003fbc30b0a06a000001e14004900480003fbd2ab22472204001f148200004000037ac20202022000001a14000900480003fbd3ab2a47a204001f14824100400003fbc30b0a06a000001e14004000000003e3c0a100430000000f1080000000000362c00000020000000a100002ff77ffdf062d56dfbafdb3f7f2fb75effffffffc1c3f5effbcfffffff0ef7ffeffbffffc043cf4f5f95fffffe1ebffb
  | 4 => 0xf3fdd77bc7cd34eaa94bedf3f38656a7f3fdd77bcfdd34fbb94bedf3f3c6d6a7d79bafffcfdd6bdf55d4fffffcd6fdfbd689a7c24fdd6adf1550f6e0a0d6cda19793affdcfdd6bdf55d4fb7f7cd6fd7af6a9bff7cfdd7adf9558f7f9bed6cfed9681afc44fdd6adf1550f2682cd6cd68f6a9b7f3cfdd7adf9558f7f1b2d6cfa59681a7c04fdd6adf1550f26020d6cd20040022804fdc6a551510520000d6c9000000020047cc20400100400000864000168127c04fdc6add1550d22020d6cd00168127c04fdc60dd1140d22020c6c500f6a9bff7cfdd7adf9558f7f9bed6cfed128006004fdc20d91140c00000c6c000068127c04e5c4a5d1510d22020d68d00
  | 5 => 0x9681a7c07ffd6adf1570f26020f7cd209681a7c07ffd6adf1570f26020f7cd20d00c80027ffd3ab3b47a64c081f5c8a5fffbffffcfdfffdfdfddfffffedeffffbff3fffdcfdfefdf5fd5fb7f7edeff7a9fd3efcc4fdfefdf5fd5fa6e6cdefd7a2ff37ffdcfdeef5d5f95db3f7edeff5a0d526a8c4fdeef555f955a0e4cdef95a2ff37ffdc7cee54d5b85db3f7e8ef75a0952420847cea5404b854806408e70123ff37ffdcfdee5dd5bc5db3f7ecef75a3ae056004fdea4d91b41c00002cec2002ff37ffdce5ecf5d5f95db3f7edebf5a2ff37ffdce5ec55d5b85db3f7eceb75a0c0228844e5ecb155694520c0cdca958f7fdf7fbcfdd7effbd5bfff3f3d6dfa7
  | 6 => 0xd12288c7e7ecb1556b45a0e4cfdb95a09120008766e810042a4480640ad30128c03a9c47e7fcb1756b4726c2cfdad780c0228847e7ecb1556b4520c0cfda958080200007e7e811152a4400400eda0100c0220807e7ecb1556b4520400fda9100c022884766ec10552a4520c0cada15808020000766e810042a4400400ad20100c0020807e7eca151630520000fd89000c0228847e7ec11552a4520c0ceda1580c0028847e7eca15163052080cfd8948080000007e7e80111220400000ed800008000000766e80000220400000ad0000d68da7c27ffd7affb57af6e0a1f7cda59685a7c07ffd6aff3572f26021f7cd209685a7c07ffd7affb57af26021f7cd24
  | 7 => 0x802020077eea14043a4400400af60101e832fc47ffeebdd57f4d22c2cffed581e822e847ffeebdd57f4d20c0cffe9589e81a7c07fffeadf1770f26020ffcd209e81a7c07fffeadf1770f26020ffcd201a8006007ffea0d91360c00000efc0000c0628847ffeeb3576b6520c0dfde9582ff37ffdfe7ecf5d5fb5db3f7effbf5a2ff37ffdf66ec54d5ba5db3f7eafb75a09524208766e85404ba5480640af30122ff37ffdfe7ecf5d5fb5db3f7effbf5a2ff37ffdfe7ec55d5ba5db3f7eefb75a2ff37ffdf66ec54d5ba5db3f7eafb75a2ae056007e7e84591b21c00002ef82000d56688c7e7ecf357eb75a0e4dfdb95acd1ba9fffe7fcb1756b47ffffcfdbdfb
  | 8 => 0xfeedfff7fffffeffbf7bf7f9bfffcfedfaecd6027fffbefbbf7be4c083ffcaa53ae456007ffeb4f9bb6bc00003efc204084442007ffea4713b23400001efc0003ae456007ffea4f93b63c00003efc2001ac446007ffea4f93b63c00001efc0002ae4560077eea4693b23c00003afc2000844420077eea4602b23400001af40009e87afc47fffebff77f6f26c2dffed78bff3fffdffffefdf5ff5fb7f7effff7a0d526a8c7ffeef555fb55a0e4cfff95abff3fffdffffefdf5ff5fb7f7effff7a3ff37ffdfffee5dd5be5db3f7eeff75a9e83afc47fffebdf57f4f26c2cffed780c022a847ffeeb5557b4520c0cffe9589e83a7c07fffebdf57f4f26420ffed30
  | 9 => 0x844420077eea4602b23400001af40003ee476807ffefefdbf7bd20003ffcb04faecd6027fffbefbbf7be4c083ffcaa53ae456007ffeb4f9bb6bc00003efc204084442007ffeae713f33400001ffc8003ae456007ffebef9bf7bc00003ffca043ff77ffdfffef5fdfbefdb3f7feff75e3ff67e8c7ffef5fdfbefda0e4feff35e2ff77ffdfffee57d7ba7db3f7feff75a0d566a8c7ffee5757ba75a0e4deff15a3ff77ffdfffee5fd7be7db3f7feff75a2ff77ffdf7eee56d7ba7db3f7faff75a0956420877eea5606ba7480641af70123bf65e3dfffeb5f9fbefc91f5feff25efbfdd77bffffb4fbbb6bedf3f3efd6a7fbfdd77bf7efb4eaab6bedf3f3af56a7
  | 10 => 0xd566a8c7ffeef757fb75a0e4dfff95a3ee67e847ffefffdffffd20c0fffeb5c3ae656007ffeb5f9fbefc00403efe2140c466a847ffeef757fb7520c0dffe9580846420077eea5606ba7400401af6010feedf7c27ffffeffbf7bf6e0a3ffcfa59ec5e7c07fffeeff3f73f26021ffcd20decde7c27ffffeffbf7bf6e0a1ffcda5bff7fffdfffffffffffffb7f7fffff7e3ff77ffdfffef5fdfbefdb3f7feff75ebff7fffdffffefff7ff7fb7f7fffff7a2ff77ffdf7eee56d7ba7db3f7faff75a3ff77ffdfffefffdffffdb3f7fffff5ebee5f7c07ffffeffbf7bf26023ffcf243ae456007ffeb4f9bb6bc00003efc2049ec5e7c07fffeeff3f73f26021ffcd20
  | 11 => 0x95642087ffea5717ba7480641eff012bff7fffdffffefff7ff7fb7f7fffff7afffff7fbfffffffffffffff7f3ffffb79fd7e7c87fffefff7ff7fa6661fffd321bd646087ffea5f97be7c80641eff0120d5662887ffeef757fb75a0641fff912195642087ffeb5f0ebef480641ef7016095642087ffeaf706fb7480641ff78122ff77ffdf7eee56d7ba7db3f7faff75a09564a0c77eea5606ba7480e4daf705afbffd77bf7efb5eaebefedf7f3af76b7697e523bf7eeb560ebaf4d97d3af7297cd5febfff7efef666fb77ffffdbf7dfb0956420877eea5606ba7480641af70129ec7efc47fffefff7ff7f26c2dffed783ff77ffdfffefffdffffdb3f7fffff5e
  | 12 => 0xbff7f7c87ffffffffffffa6663ffff363ff77ffdfffef5fdfbefdb3f7feff75e3bf656087ffeb5f9fbefc80643eff2169fd7efcc7fffefff7ff7fa6e6dfffd7a1fd66e8c7ffeeffd7ff7da0e4dfff95a0d566a8c7ffeef757fb75a0e4dfff95a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3967e6fe28ac6072e67d67cf61b048bb0208180085418d0d01000820140635000208180085418d0d0100082014063500e5f181917aba52a2da9fb19b8b7982df2161809028a84022c21d218b0130009b2161809028a84022c21d218b0130009bc5b001015a325282588a90118a59824dc490010152121280188290108a498244c5b001015a325282588a90118a59824dc5b001015a325282588a90118a59824d85a000010a224282500a00018a51000dc5b001015a325282588a90118a59824dc5b001015a325282588a90118a59824dc5b001015a325282588a90118a59824d0000000000000000000000000000000001200000082040024008000100100009
  | 1 => 0x40100100501010000880901000088240401001005010100008809010000882403b6ffefeadeded7fe77d6fef75b67dbbe5bb7d217bf757cefccfb511fb5bd6ef200b7c2021c5054ca4452500710254a220010000208000008005210001000082bfeffeffafefeffff77f6feffff77dbf3b6ffefeadeded7fe77d6fef75b67dbb3b6ffefeadeded7fe77d6fef75b67dbb3b6ffefeadeded7fe77d6fef75b67dbb3a4ffefea5cdad7da7756fee75a67db23a4ffefea5cdad7da7756fee75a67db21b6482de8c28e83343384aef04b429193b6ffefeadeded7fe77d6fef75b67dbb1a0e7e6e8545ad5d25604e6474867d201a0e7e6e8545ad5d25604e6474867d20
  | 2 => 0x5a1e7f6ed555bd5d2de0de74748eff60c7b81901df73df8f598a98319e5fb74d42181900d5519d0d09809830140eb74042181900d5519d0d09809830140eb740c7b00101de32da83598a98318e5da34de5f181917aba52a2da9fb19b8b7982dfe5f181917aba52a2da9fb19b8b7982dfe5f181917aba52a2da9fb19b8b7982df20418090208800208215218a01200092c490010152121280188290108a498244c490010152121280188290108a498244c5f081915a3a52a25a9a909b8a79825dc5f081915a3a52a25a9a909b8a79825da5e180912aaa42a2d21f218b8b71009fa5e180912aaa42a2d21f218b8b71009fc5b001015a325282588a90118a59824d
  | 3 => 0x1a0e7e6e8545ad5d25604e6474867d20dfb4034fde32fa9359aada758eddab4d1a04024e8400a81101204a640484290000000000000000000000000000000000384ffefe21cd257ca67567ce71a25cb2bde7e6ff2aae62f2f67f67cfebf148bfbcc7e6ff228e22f0b67767ceebe148b63847e6fe208c2070a67567ce61a048b23847e6fe208c2070a67567ce61a048b29c86666f020622d034624644eac148248480000102020280100200008a4100049de482df0a2a62b2523a42cf8af1081d184482de00082030023042ce00a00810c6981901d7539f8d198298309e4fb744621b7d20f5d59d4dadc5bd30750ef7e27b7ffffefdfdfd7feffdffff75befffb
  | 4 => 0x3a0f7e6ea5c5ad5da5656f6475867da2200b7c2021c5054ca4452500710254a23b6ffefeadeded7fe77d6fef75b67dbb3b6ffefeadeded7fe77d6fef75b67dbb1a0e7e6e8545ad5d25604e6474867d20dfbe7f6fdf77ffdf7deade75fedfff6ddfbe7f6fdf77ffdf7deade75fedfff6d1a0e7e6e8545ad5d25604e6474867d201a0e7e6e8545ad5d25604e6474867d201a0e7e6e8545ad5d25604e6474867d201a0e7e6e8545ad5d25604e6474867d201a0c1a4e8541ad1d01204a6414863d000208180085418d0d0100082014063500c5b001015a325282588a90118a59824d000000000000000000000000000000001a0c1a4e8541ad1d01204a6414863d00
  | 5 => 0x9feefeff8f6fefff777a4eeffef77d3d1a4efefe854dad7d27704eee74a67d30bde7e6ff2aae62f2f67f67cfebf148bf5a1e7f6ed555bd5d2de0de74748eff605a1e7f6ed555bd5d2de0de74748eff605a1e7f6ed555bd5d2de0de74748eff605a1e7f6ed555bd5d2de0de74748eff605a1e7f6ed555bd5d2de0de74748eff605a1e7f6ed555bd5d2de0de74748eff601a0e7e6e8545ad5d25604e6474867d2042181900d5519d0d09809830140eb740401001005010100008809010000882405a1c1b4ed551bd1d09a0da74148ebf4042181900d5519d0d09809830140eb7405a14034ed410b81109a0da74048cab403a0f7e6ea5c5ad5da5656f6475867da2
  | 6 => 0xffffffffffffffffffffffffffffffff3a4ffefea5cdad7da7756fee75a67db2dffeffffdf7fffff7ffadefffeffff7ddff483dfde3afab35bbadaff8efdab5dded483dfd61abab11bb2dafe8eedab541a4482de8408a83103304aee04a429105a5483ded418b8310bb0dafe04acab501a4482de8408a83103304aee04a42910de94034fd612ba9119a2da748ecdab44c6900101d6129a81198298308e4da344c5b001015a325282588a90118a59824dc490010152121280188290108a49824400000000000000000000000000000000bfeffeffafefeffff77f6feffff77dbf3a4ffefea5cdad7da7756fee75a67db29e8e7e6f8747afdd35624e64fec77d24
  | 7 => 0x1a4efefe854dad7d27704eee74a67d30dffc9bdfdf7bffbf5bbadaff9effbf5ddff483dfde3afab35bbadaff8efdab5dde9e7f6fd757bfdd3de2de74fecfff641a0e7e6e8545ad5d25604e6474867d20c490010152121280188290108a498244fff7e7fffebefaf3ffffffffeffdebffdffc9bdfdf7bffbf5bbadaff9effbf5d5a5c9bded559bd3d0bb0dafe14aebf501a4c9ade8549ad3d03304aee14a63d10de9c1b4fd753bf9d19a2da749ecfbf44c6981901d7539f8d198298309e4fb74442181900d5519d0d09809830140eb740c490010152121280188290108a498244fff583dffebafab3dbbffbff8ffdabdfffffffffffffffffffffffffffffffff
  | 8 => 0xc5b001015a325282588a90118a59824dc5b001015a325282588a90118a59824dc490010152121280188290108a498244c490010152121280188290108a49824440100100501010000880901000088240000000000000000000000000000000004010010050101000088090100008824000000000000000000000000000000000ffffffffffffffffffffffffffffffffdffeffffdf7fffff7ffadefffeffff7ddffeffffdf7fffff7ffadefffeffff7dde9e7f6fd757bfdd3de2de74fecfff64c6981901d7539f8d198298309e4fb744dffeffffdf7fffff7ffadefffeffff7ddffeffffdf7fffff7ffadefffeffff7d1a4efefe854dad7d27704eee74a67d30
  | 9 => 0x1a0e7e6e8545ad5d25604e6474867d20de94034fd612ba9119a2da748ecdab44fdf7e7ff7abe72f2fefff7dfebf9cafffcd7e7ff729e32f0bef7f7deebe9caf6fdf7e7ff7abe72f2fefff7dfebf9caffddf483df5a3a72b25abad2df8af98a5dc6981901d7539f8d198298309e4fb744c6981901d7539f8d198298309e4fb744c6981901d7539f8d198298309e4fb744c6981901d7539f8d198298309e4fb74442181900d5519d0d09809830140eb74042181900d5519d0d09809830140eb7400208180085418d0d0100082014063500c490010152121280188290108a498244e49b7d2173d717ccbcc7b510fb4bd6e6200b7c2021c5054ca4452500710254a2
  | 10 => 0xdffc9bdfdf7bffbf5bbadaff9effbf5ddff483dfde3afab35bbadaff8efdab5dded483dfd61abab11bb2dafe8eedab54dff483dfde3afab35bbadaff8efdab5d1a4482de8408a83103304aee04a42910ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfeffeffafefeffff77f6feffff77dbfde9e7f6fd757bfdd3de2de74fecfff64de9e7f6fd757bfdd3de2de74fecfff645a1e7f6ed555bd5d2de0de74748eff605a1e7f6ed555bd5d2de0de74748eff60de9c1b4fd753bf9d19a2da749ecfbf44de9e7f6fd757bfdd3de2de74fecfff64de9e7f6fd757bfdd3de2de74fecfff641a0e7e6e8545ad5d25604e6474867d20
  | 11 => 0xfedffffff7dfbffdbff7fffeffeffff67a5ffffef5ddbd7daff5fffe75aefff23a4ffefea5cdad7da7756fee75a67db23a4ffefea5cdad7da7756fee75a67db23a4ffefea5cdad7da7756fee75a67db23a4ffefea5cdad7da7756fee75a67db2becffeffa7cfaffdb7776feeffe77db6bfeffeffafefeffff77f6feffff77dbf7a5ffffef5ddbd7daff5fffe75aefff2ffffffffffffffffffffffffffffffff3a4ffefea5cdad7da7756fee75a67db23a4ffefea5cdad7da7756fee75a67db23b6ffefeadeded7fe77d6fef75b67dbb3a4ffefea5cdad7da7756fee75a67db2dffeffffdf7fffff7ffadefffeffff7ddffc9bdfdf7bffbf5bbadaff9effbf5d
  | 12 => 0xfedffffff7dfbffdbff7fffeffeffff6fedffffff7dfbffdbff7fffeffeffff6fedffffff7dfbffdbff7fffeffeffff6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x308100018404000c2000005103000288080014400000820000021030001081000084040004200000000400000018000000800000020000000
  | 1 => 0x26880001244040024202000e103000708100038404001c200000d10100068800002840c0014204000a10100050800002440c00122040006103
  | 2 => 0x140022002203100002444040118200004d102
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 160 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_160 : ∀ i, 160 ≤ i → i < 192 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_192 : ∀ i, 192 ≤ i → i < 198 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 6 192 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 198 → wireOK i = true := (range_split (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64)) (range_split (range_split wireChecked_96 wireChecked_128) (range_split wireChecked_160 wireChecked_192)))
def wireS (i : Nat) := if i < 198 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 198 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 198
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
  | 4 => 7
  | 5 => 304
  | 6 => 426
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf07eb0bee949c44bcdb0b576af441a4c9d68d8130dff79db06c23067
  | 5, 0 => 0x31fd60e531c58c0730c6fee42fd606272f79de742dea4e422c0a00242a003e9028d6751a285fc32327a80861268a49862641965026300624215b90f82109fe8f209a85a72058adfe1eeef5fe1d725bb21d52fa081d0b6ec51cfb9be21c4118391b66220b1a95889019d36c9f19be444318e0a3a0162c7d3215a7b9d01539e90e15389e8b14e0e0ac142c90b811dbe229111eb5e20fbfafa20edf8df50d5b05780ce927240c4ccd9f0c01589a0beceb4f0b73b74c0b0ce9ef09a2f0c8098ac175085cfbde085a4c96057b4093050176d204b555210489d4f704210a2d031daf69029bb8000239808a0134b07701263df80121d32500cdc92100a8096400529edf
  | 5, 1 => 0x5f7050e05e605c4a5e1e84a15cec515c5cc6cd2c5ad30f235a33e15e5a2fd5c359f2a27e593aad8b592bf8ae585d6bbe5713e9835679dd7152fe752e514ea16f50b5e83b509d6274503e5c344fdbe8db4fc7ba564fb463864ee5f85f4e058bba4dafea8b4ca564984aaefdc74a25063148d2c09247b63a0c47a30ef94768c76b441d3fde435ccc9e434117364317215542c74d754227d63a4203193f41ea26c241dcb6f33fa0812b3f5376953ec1710d3dce68cc3d9201ee3d5262553cc989973c6efe983bf1bcd33ae4994d3acef27139679c1c38a647553891a0c6385e886a3741fa5236d955383675850334e0c2d3344cd9e734270a8033d34be2329e6b77
  | 5, 2 => 0x96234261959a5f7f93a740e793a3c10e937f211592c0c76691e05ac19130875c90f33c288ff1d3ee8f4dd3798f4c3e858e08fd7a8de0bed28cc56c9c8c2836d48a3a612789a4e433886386aa881d39f986d3b0a286b9a31786a0464185cb3228857c10af81cb32bc8171c4ba812cedb280ba169a7ffdfd8f7fe925b17fe525a77de6a2f77ab505b87a34d53b79caebac79b7937678b09beb77e6124076806032766c1df875817477754b56d674c5078372dafba572677dc5721350a570bec9f17093ff987064421a6c3a922a6bab17606b626beb6a7f07346a5ccb9b683e736d6708fe7d64eff84264549e08639729f66301d64062f897ab62793eb75f95c0a4
  | 5, 3 => 0xd110849ecf749d8bcef65dffceb714f6ce2b6f58cd825311cd4ace56cc7e0a82c82487dac5486cbfc3cb1a6cc39108cbc353390dc3216733c2961110c20869c2c1675f30c134043cc0b65ed0c071ea90be7fed3dbdaefc54bc34c188b5f13f8ab5d408b5b5421e4ab50c7462b4f39c10b44a408eb3d718ebb35d4f2ab29a527db2926083b27ce285b1147888b0e1e430b01883c7afc3f8f1ae59d63bacbb0b1aac87be88ac7f9eaca928428ea927a27ba7f7f9f6a765fc25a6e924aea623393ca525ffc3a4c5b4bda3b9b060a15d0099a09bb2b39ebc76739d87d25d9c53256f9c42564b9c250a7c9bb62bd79a0ed131983835d997f9b801973771d0964e148d
  | 5, 4 => 0xffce4065ffc79cbffe7c3573fe52fbd0fe01e7ecf9d278c2f9985e5df89381e3f6725cb5f66da580f6121264f585a70df3012841f1e33d02f1c2ef67eff54844eea7bad3edde5a6aedc1c0f8ed51c24deca99373ec1ce1e2eae08878e91c464ce83bd9a7e71b0bb3e7021fade3c3fe9fe35ec993e0c24107e0bbf636dfadeba0de7b4196dc0d95fcdb1508e9daee9bc1da18fc12da142b70d7e1e32dd7b9a390d70fb3f4d6ce8d7dd4fd4873d3eb007bd3337022d3084bc5d27af353d16d178a
  | 6, 0 => 0x282dc4ad25f0f1a82591302224cfb17b2433fd1f236163bd21d8f9a820ebf32c20c7d962209a85a7206c29f0201ab7fe1f80ed961f5cc38a1eeda5a01ed342371dc256ee1d54652b1beddcf01b5076511ac464b61a9438321979e5c519549d2218faf7bd189f90ca17561f481733c39916ef76be161d34e9160a448c15498bdd1464e68d1415524113d9649e138caa3f1161fe3610cb3edd0fd928f90d6675210cc24bc30c59556a0bfb7def0b7fb2c00b05e8ff095d6f2c0942487a09220869090547d708bc17b4080ef65007d8153906f07d210644876a05ea5e7d04d31b1b04b5552103e7dec102eb3e4502a311da028eab590148db7400cad8d0007484ba
  | 6, 1 => 0x4c942bfe4b9ac9714b5f4b934b54a4b04b414c7a4aff74d14acda62a4ab365e34a515596499f931848ddd0ab4896e643480d7c4a480946de4740590346216e4345e441cc44de0b5344cf63514341173642c74d7541e6e0d0411a6d6e40b10b5f3fcd0bf43f5f006d3dedd4ef3d7448303d2e382b3d22fecb3c0028b83bf1bcd33ba6ad933891a0c6388e245338366ae037bbbc0036ea204135ce189c3466741e33ecaa5d32c607fc324517e23230f35831b643be31ad943a314c672030c6fee4302207663001ba9c2fa83da52f5c1bf42f3497552ec5adc42cfb97bb2c7038092c2f277d2c1118162be5264c2bd8573a2bc7822e2ac4668f2a1568c529a1cf9b
  | 6, 2 => 0x766c1df8762731ae758192a37554e25374457430737d21507365078b729e5dbb7199228570f2be646fabb69b6ecf2c256e13f8346cf7dff16bee45a16b32a6f76a7f07346a6081b9688a3d32685c0d1168585d6c6845982367e44df667917ae06617c9a565e5075764535c206449806d642162d463a68b1f634d0e2862944617626f66856205535160f2864860e10749603e51275e605c4a5d23e3335ce14e245cb4cca15cb37c435c857bfb5bea25265b1a3bce59bbd37e59262f1c58bc0da0581a2b56580208b757e59c4f5681e9a6556421e053acd3d3538fd28d5218ac6251beb01150c47ff9505536cc4f85b9324dfa34c64dde26b74dbf3ef44d85b6df
  | 6, 3 => 0x9ea49de89ca719cb9c53256f9bfd2def9bb9e4259b4200ad9a396f67997af6b6996011ea9933ef7798ac46c598aa05cd9623b2df960932be94fb68d294f9453a93e1402892f89276909a08e58fde83058f9204668f186fd88e5858a38d9992498bbd96ca8b48ec148b44c5708acafbaf8abf026a8a4c136789944514891a7b5388d9eb1d889ff0fa8811f53287ec20fd876ed5f487489f49870e41d786c50aa88651ec0b85f3957a857c10af8515f8148474b77c846f6653843ddcc683f16c4183aa186f80641f1a7fedacdd7e9431bc7d8d01b17d6ba9d67cb5191f7b86e02d7aeee7ba79c2e361795219697894c9147808921776fdefaf76e668777679c44c
  | 6, 4 => 0xc7cd2bd6c6f9ec42c69cd3a3c6096948c4eba2f5c39108cbc20869c2c16a5f03c10db773c09a4906c01bbae7bfaa04cabe2bf3a8bdde3017bd24b053bcd30d36bcbf4bd6bc6a417cbbd74e2fbbcd7566bb775de6bb318079ba7d9c8aba0034b9b840fed6b786e240b752f2fab5e17f13b5a6c74bb5740d08b55aeff3b4fa8e5ab2e0b38fb2cfe251b2c7ae3cb25bf0dab1bf0167b16c1d0eb142f7f3b0b80873b0b79841afa54a25ae65d78bae59d63bad856eb5ac332c73ac3317baabb94df9ab60dd6dab5b6ac1aaed371da972feeea928428ea70f8af7a6d67c84a4e4deeea4b38a28a28cd913a1f3d3d0a0353d28a0123b659f567f7a9f4327449f096a4b
  | 6, 5 => 0xec2bae2eeb5d25a3e76c0702e7522f70e64b6bcde5f2b4fee5eae408e526fe23e4ea0829e485b15fe410fd34e30899eae2a01b9be128ae5ce0ccdc33e0c2b027dffc804bdfe25d00dec42d32de4e472fde36469bdc3357dbdc2cfc87dbb98e1adba312dddac949deda18fc12d97fbac8d9773eecd8dee14ed8676479d8035051d7f2524ad766843bd71d044bd7106cbbd6e84086d6138dfbd33d4227d16d178acf8e4c9ccf466dc2cf1f6ec4ce4c22becdfc31bacde6f350cd497df8ccde467bcc50a716cbd56690cbd2f82dcbc5236dcbb03d83cb3e58facaf64111cad5706fc9d558a4c9666c4bc94eb9a1c92d6888c8eca28ac8e44eb9c89d119ac893b62e
  | 6, 6 => 0xffce4065ffaa0c09ff6ee6a6ff62b837ff2b55e1fe91d148fe392a70fe21605efde0d6f0fcb2a623fc91730dfbb74b71fb3e7f97fa30181ff935f2aff934700af8ba1f8af7c60b5cf626d3baf5c8ef61f438be35f3f9fae0f3a755b6f38b611ff3012841f2d50b8cf1e33d02f13a326bf0f39d4df0626f1af0365cfbeffe13f8efa1925beef39afaeeda4f2beecac21eee612bdbee2e5671edb8eb6eed9cd2a0ecaf3095ec317a63
  | 7, 0 => 0xf7c60b5cf38b611fe128ae5cdac949deccde467bbb318079b142f7f3a4b38a28a0353d289f4327448fde83055cb37c435b1a3bce4f85b9324b414c7a1dc256ee13d9649e08bc17b4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x240c88238d2
  | 5, 0 => 0x4d70916561c421c34820230838740d08801d1dc1d30d73c71c70870c41c35576601201cf7c73c58241470e1297700652
  | 5, 1 => 0x5811c421f6c87e41c748d1c81df0043022082075488050872195081905874a321670d7c81c24c56e0000202661716155
  | 5, 2 => 0x1db41124821500870f3401ca25f30720754f0217001c06c20081c70a325388858230021341372116034265221508c4c8
  | 5, 3 => 0x1d16870c459715764f1c770501f1c42990c82071c82964c421341b3d90dc54201321c3e02000152047c22205c849b1c3
  | 5, 4 => 0x2d900049b0076484c80984d36cf20a0951c82075881102046c75877a03c21031db5c7203
  | 6, 0 => 0x1040001d24c27c208800041b0052870dc09f6431030870950c800001355b1c008320011b0c02020c00070c00cd200116
  | 6, 1 => 0x34c70870001c310a2032021c01c30002020875d31080821c01d108a7cf1d11c80803023c81e00002881007c04c5244
  | 6, 2 => 0xc308320520800421500000d0c70162000a020420058381b14008d0c16c20c320000820370420a08001054a002002700
  | 6, 3 => 0x1130831c20ca0cc0d93471021c72032854c20923c76423c700428414749900000d2930031c80c30c50020044c0017000
  | 6, 4 => 0x264f1c308820854d0c01088075481c01d07c00877131001000c335c0032070830c80c81c820400010008700034709b
  | 6, 5 => 0x870080035877c02111c02001444400032086400870000022030021057c30081000835800df0004c21400c37e1000004
  | 6, 6 => 0x300720008c1c70c70071203431c02001c209f0020874881c00c200808d083
  | 7, 0 => 0xc30800000020020c3002080000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_228 roots_228 6 s ws hint
  | 1 => checkCutEntry dom_241 roots_241 7 s ws hint
  | 2 => checkCutEntry dom_266 roots_266 6 s ws hint
  | 3 => checkCutEntry dom_285 roots_285 6 s ws hint
  | 4 => checkCutEntry dom_303 roots_303 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_315 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_241 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_266 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_285 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_303 _ hc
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 394 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 394 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168))) (range_split (range_split (range_split z5_192 z5_216) (range_split z5_240 z5_264)) (range_split (range_split z5_288 z5_312) (range_split z5_336 (range_split z5_360 z5_384)))))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_408 : ∀ i, 408 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 447 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 432 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 447 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192)))) (range_split (range_split (range_split z6_216 z6_240) (range_split z6_264 (range_split z6_288 z6_312))) (range_split (range_split z6_336 z6_360) (range_split z6_384 (range_split z6_408 z6_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 46 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 22 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 46 → Z 7 i = true := (range_split z7_0 z7_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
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
def RootG (s : Nat) := ((roots_315.map (· &&& dom_315)).sublists.all
  (rootCheck dom_315 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_315 roots_315 goal_315 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_315

theorem low_315 : Lower dom_315 roots_315 goal_315 9 := S_315.noCircuit

def dom_316 : Nat := 0xffffffffffffffff
def goal_316 : Nat := 0xecec5f004c00
def roots_316 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_316 : Lower dom_316 roots_316 goal_316 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 14, 15)] (by decide +kernel) (by decide +kernel) low_315

def target (x : Fin 6 → Bool) : Bool := (260499950291968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [13, 14]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_316.testBit r.val = true →
    roots_316.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_316.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_316, Avail mask256 roots_316 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_316 hfan 0 roots_316 roots_316 rfl hsup0
  set out := (execN C.gates roots_316).getD C.output 0
  have hout : out &&& dom_316 = goal_316 &&& dom_316 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_316.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_316 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_316 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_316).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_316)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_316).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_316 &&& mask256 = dom_316 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_316 = goal_316 &&& dom_316 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_316, hd63, hout]
  have hncT : ¬ IsConst dom_316 goal_316 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_316 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_316 roots_316 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_316, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_316 roots_316 0 roots_316 from rfl) hwsD
  have hL := low_316 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126710__k10_aux

theorem PEqualNP.Outside.V_meta_126710__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (260499950291968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (260499950291968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126710__k10_aux.upper, PEqualNP.Outside.V_meta_126710__k10_aux.lower⟩
