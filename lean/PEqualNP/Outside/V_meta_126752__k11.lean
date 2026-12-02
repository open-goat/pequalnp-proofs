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
namespace PEqualNP.Outside.V_meta_126752__k11_aux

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

def dom_30 : Nat := 0x1010101010101010
def goal_30 : Nat := 0x1010100010
def roots_30 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_30
def pairsG : List (Nat × Nat) := [(12, 28), (52, 20), (52, 36), (44, 36), (60, 28), (12, 4), (12, 20), (44, 28), (12, 36), (52, 28), (60, 20), (60, 36), (52, 4), (44, 4), (44, 20), (60, 4)]
def r1sG : List Nat := [0xc, 0x34, 0x34, 0x2c, 0x3c, 0xc, 0xc, 0x2c, 0xc, 0x34, 0x3c, 0x3c, 0x34, 0x2c, 0x2c, 0x3c]
def r2sG : List Nat := [0x1c, 0x14, 0x24, 0x24, 0x1c, 0x4, 0x14, 0x1c, 0x24, 0x1c, 0x14, 0x24, 0x4, 0x4, 0x14, 0x4]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c040404, 0x2c2c2c040404, 0x343434040404]
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf1751c9a7e996a5a7e2c93af431eb778371a178a285c0e9d
  | 4, 0 => 0x7e996a5a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3ea7eb3f51d60fb27633
  | 4, 0 => 0x1eb3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80808080000000040404000404040020200000202000010100000000000008000800080008000040004000400040000202000002020000000010101010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfe9effff9e169e16edf9120661e90161
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x90c46d346d300000291fd6eb92cf6f3
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_30.map (· &&& dom_30)).sublists.all
  (rootCheck dom_30 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_30 roots_30 goal_30 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

def dom_31 : Nat := 0x1111111111111111
def goal_31 : Nat := 0x101001111110011
def roots_31 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 48, 52)] (by decide +kernel) (by decide +kernel) low_30

def dom_56 : Nat := 0x1111111100000000
def goal_56 : Nat := 0x101001100000000
def roots_56 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_56
def pairsG : List (Nat × Nat) := [(40, 56), (60, 56), (52, 36), (44, 36), (40, 32), (52, 48), (44, 56), (52, 56), (40, 48), (40, 36), (60, 36), (52, 32), (44, 32), (60, 48), (44, 48), (60, 32)]
def r1sG : List Nat := [0x28, 0x3c, 0x34, 0x2c, 0x28, 0x34, 0x2c, 0x34, 0x28, 0x28, 0x3c, 0x34, 0x2c, 0x3c, 0x2c, 0x3c]
def r2sG : List Nat := [0x38, 0x38, 0x24, 0x24, 0x20, 0x30, 0x38, 0x38, 0x30, 0x24, 0x24, 0x20, 0x20, 0x30, 0x30, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x282828202020, 0x2c2c2c202020, 0x343434202020]
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xedf895a4ebb99c7dcaa087409b772c7292f8ecff41f6f83a
  | 4, 0 => 0x41f6f83a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3e87ab3b01ea8f427ac3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88888800000000044440000000000022002200000000010101010000000008080000000000000404040400000000022002200000000000111100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffaca6f75bfceeaca6031108a45359
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61e361e300c3060c0000f9f3ff3c9e1c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_56.map (· &&& dom_56)).sublists.all
  (rootCheck dom_56 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_56 roots_56 goal_56 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 5 := S_56.noCircuit

def dom_211 : Nat := 0x2200220022002200
def goal_211 : Nat := 0x2200200002000000
def roots_211 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_211
def pairsG : List (Nat × Nat) := [(29, 61), (41, 57), (9, 25), (13, 45), (41, 45), (29, 25), (13, 61), (9, 45), (41, 61), (9, 57), (13, 25), (29, 57), (41, 25), (29, 45), (9, 61), (13, 57)]
def r1sG : List Nat := [0x1d, 0x29, 0x9, 0xd, 0x29, 0x1d, 0xd, 0x9, 0x29, 0x9, 0xd, 0x1d, 0x29, 0x1d, 0x9, 0xd]
def r2sG : List Nat := [0x3d, 0x39, 0x19, 0x2d, 0x2d, 0x19, 0x3d, 0x2d, 0x3d, 0x39, 0x19, 0x39, 0x19, 0x2d, 0x3d, 0x39]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d191919]
def goalM : Nat := goal_211 &&& dom_211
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
  | 0 => 0x11122821ac695396
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xebdbdf6761d99e26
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_211 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_211 goalM u ys) : RunD dom_211 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_211 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_211.map (· &&& dom_211)).sublists.all
  (rootCheck dom_211 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_211 roots_211 goal_211 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_211

theorem low_211 : Lower dom_211 roots_211 goal_211 4 := S_211.noCircuit

def dom_224 : Nat := 0x22222222
def goal_224 : Nat := 0x2020022
def roots_224 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_224
def pairsG : List (Nat × Nat) := [(9, 25), (29, 25), (9, 1), (21, 17), (13, 5), (21, 5), (13, 25), (9, 5), (21, 25), (9, 17), (29, 17), (29, 5), (13, 1), (21, 1), (13, 17), (29, 1)]
def r1sG : List Nat := [0x9, 0x1d, 0x9, 0x15, 0xd, 0x15, 0xd, 0x9, 0x15, 0x9, 0x1d, 0x1d, 0xd, 0x15, 0xd, 0x1d]
def r2sG : List Nat := [0x19, 0x19, 0x1, 0x11, 0x5, 0x5, 0x19, 0x5, 0x19, 0x11, 0x11, 0x5, 0x1, 0x1, 0x11, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909010101, 0xd0d0d010101, 0x151515010101]
def goalM : Nat := goal_224 &&& dom_224
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcfe06cd8883034e962a11d6f2d3ac02e2ab5d302109c70e2
  | 4, 0 => 0x109c70e2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3547f43b01eacf427ac3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888888022220000880088020202020808000002020202008800880002222
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffad2aded7fd7aad2a0285212852d5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x474b474b014308b00000f74ffebcb8b4
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_224 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_224 goalM u ys) : RunD dom_224 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_224 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_224.map (· &&& dom_224)).sublists.all
  (rootCheck dom_224 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_224 roots_224 goal_224 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_224

theorem low_224 : Lower dom_224 roots_224 goal_224 5 := S_224.noCircuit

def dom_225 : Nat := 0x2222222222222222
def goal_225 : Nat := 0x2222202202020022
def roots_225 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_225 : Lower dom_225 roots_225 goal_225 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 13, 45)] (by decide +kernel) (by decide +kernel) low_224

def dom_228 : Nat := 0x2222222222222222
def goal_228 : Nat := 0x2222202202020022
def roots_228 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_228
def pairsG : List (Nat × Nat) := [(29, 61), (21, 53), (41, 57), (9, 25), (13, 45), (41, 45), (29, 25), (9, 1), (21, 17), (13, 5), (21, 5), (41, 33), (13, 61), (9, 45), (21, 61), (41, 61), (9, 57), (13, 25), (9, 5), (21, 25), (41, 49), (29, 57), (9, 33), (29, 53), (21, 49), (41, 25), (29, 45), (13, 37), (21, 37), (41, 37), (9, 17), (29, 17), (29, 5), (13, 1), (21, 1), (41, 1), (9, 61), (13, 57), (9, 37), (21, 57), (41, 53), (13, 53), (21, 45), (9, 49), (41, 17), (13, 17), (29, 49), (29, 37), (13, 33), (21, 33), (41, 5), (29, 1), (9, 53), (13, 49), (29, 33)]
def r1sG : List Nat := [0x1d, 0x15, 0x29, 0x9, 0xd, 0x29, 0x1d, 0x9, 0x15, 0xd, 0x15, 0x29, 0xd, 0x9, 0x15, 0x29, 0x9, 0xd, 0x9, 0x15, 0x29, 0x1d, 0x9, 0x1d, 0x15, 0x29, 0x1d, 0xd, 0x15, 0x29, 0x9, 0x1d, 0x1d, 0xd, 0x15, 0x29, 0x9, 0xd, 0x9, 0x15, 0x29, 0xd, 0x15, 0x9, 0x29, 0xd, 0x1d, 0x1d, 0xd, 0x15, 0x29, 0x1d, 0x9, 0xd, 0x1d]
def r2sG : List Nat := [0x3d, 0x35, 0x39, 0x19, 0x2d, 0x2d, 0x19, 0x1, 0x11, 0x5, 0x5, 0x21, 0x3d, 0x2d, 0x3d, 0x3d, 0x39, 0x19, 0x5, 0x19, 0x31, 0x39, 0x21, 0x35, 0x31, 0x19, 0x2d, 0x25, 0x25, 0x25, 0x11, 0x11, 0x5, 0x1, 0x1, 0x1, 0x3d, 0x39, 0x25, 0x39, 0x35, 0x35, 0x2d, 0x31, 0x11, 0x11, 0x31, 0x25, 0x21, 0x21, 0x5, 0x1, 0x35, 0x31, 0x21]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x90909010101, 0xd0d0d010101, 0x151515010101]
def goalM : Nat := goal_228 &&& dom_228
def NN : Nat → Nat
  | 4 => 37
  | 5 => 28
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf6f53e04f4409b62f3c347ccda927323d90ccbf7d20dbe71c8d23be4c8411579c4a2184cb66c88dfb0d2a677ad47fea5a69e78e7a244657096c1a6688f3009e589d0650386ab04a88170d6997dc27989742163506276e92a594552fe51eda0534b5f3d2a45c7e2843f25b10a3d53a0f93c0d42ce31fa2c1431bfe41126be97051cf1ee0d1cdd98b21ca5ce550b1d617305837f0b
  | 5, 0 => 0xfe76ee23f76e4864f3c347ccf224dfecefec8117eccd16ceea74d876d1306831c1b2b250ada15b889f126f389e63ba569d1d5c2b9bb5aa69981c3e3a8170d6997e96c9066c2d7ad06a16bcf262f16ebe5327c6b73f25b10a3b28d41b2cbffe0529e5f07228984af1177ca23c05837f0b
  | 6, 0 => 0x6a16bcf21565e45e
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xe524f4cc9424cb48347a8814cca0a4cc9454ce2cd4ce1474dc9ed4cd5ed4d49ea4cc9434e624a493d404ce1444e49ea4
  | 4, 1 => 0xd49ed4ca8a44cc9a34ce2484ce1a44e49ed4cc9e84ca8834cce4d4928a14e3d444c5e4a4dc9ea4ce24a4cc9e94cb4a44
  | 4, 2 => 0xcce4a4e49e64cbd444e49454c49414
  | 5, 0 => 0xcc9ea3ae6517a973493daa0ce24a4cc9ea32e64f51141993d49ccc9ea5cc9ee5283325153327b54a0ce24d4cc9ed32f7327a97327b48a0e49ea4
  | 5, 1 => 0xcc9ee6ae64f6b14197a889ecc9ea5ce24f52e6927a9419934a9993dab5049ea0a664f5154197b4899b49ed5
  | 6, 0 => 0xcc9ea4cc9ed4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88008800880088022000000220000008080808080808082020000020200000800080008000800020202020202020208080808080800002020200020202000808000008080000200020002000200008800880088008800022220000222200008800000088000000022000000220000000088888888000000020202020
  | 1 => 0x222222222222000088888888880088022222222020202028888888808080002222222202000200888888880000000222222002222220088888800000000022222020222220208888800088888002222020222220202888800888888008a222000022220000880888088808880a202220022022200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfbf6f7ddef75fb230006128001075f353ced52ba9cac48595a84543d3c447194424a25065618956a2b020884110844121419586255a8ac000000000000005065618956a2b01024208842281353b7a6a57babc6a76f4d4af757800000000000003df77beef7bbedebe6a79daa5753
  | 1 => 0x13b5636dee3359fefdbdf77bdd7e9419586255a8ac082210442110485065618956a2b020884110844127fffffffffffff08221044211049af9a9e76a95d4f5f353ced52ba9deddddf7fdedef95890b2b508a872b121656a1150fefdbdf77bdd7efdfb7beef7bafd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9600c57e0fa0002c008af4134a43a89e427b199003100080d0030008200801e063ade2bb0dec27331bc5061bd84a62078a0c33b014c40f1418676029800028008ac0133ffda7fcea07c14f844f3c442eb0000800080040613e013ce1103a0061807e10703e404000100040600
  | 1 => 0x1cfffc3ffefe5ff9e7f81ffdfc3ffbfffefffbf9ffe7ffe1fff7f2ffcf3fc0ffefe1ff9e7f81ef8fc1bb07fb0c7bbf17f609f600b63e06ed3ffc7feffddfd83fd863ddf8bffb7bbec3fbd9cffff7fff7ffbf9ec1eec30eef453f5be5f63bdfcfea07cb0c73bf17d
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x49102922023840850810a10110202184083080821020420200008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  | 4 => 23
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6ae6496f11709f0ea74d876e03794b0ddd13aa9d9d3c7e6c1b2b2509f126f389dec6f21845bf3637f249e937e5fe0c172764b5c6d01d9bc6a16bcf2528a05e34210cdd4351f8c6f2cbffe0524bd3a3b1d8e539d1565e45e04947a6a
  | 5, 0 => 0xffb6d3f6def7ec53d3e7725dca6fc96fc8dd7b09c27bf9cdab05fb62a0eab9a79d7407589b3ba8836d01d9bc58f082f44704d1d5264b6abc1f20a203172cd2611565e45e0c65e7b8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x806b07395b303a485bc1320
  | 5, 0 => 0x301111111010013323
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_211 roots_211 4 s ws hint
  | 1 => checkCutEntry dom_224 roots_224 5 s ws hint
  | 2 => checkCutEntry dom_225 roots_225 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_228 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_211 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_225 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_228 goalM u ys) : RunD dom_228 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_228 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 37 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 37 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_228.map (· &&& dom_228)).sublists.all
  (rootCheck dom_228 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_228 roots_228 goal_228 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_228

theorem low_228 : Lower dom_228 roots_228 goal_228 7 := S_228.noCircuit

def dom_357 : Nat := 0x3030303030303030
def goal_357 : Nat := 0x2020203010100030
def roots_357 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_357 : Lower dom_357 roots_357 goal_357 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020, 20, 21)] (by decide +kernel) (by decide +kernel) low_30

def dom_363 : Nat := 0x30000000300000
def goal_363 : Nat := 0x20000000100000
def roots_363 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_363
def pairsG : List (Nat × Nat) := [(21, 53), (52, 53), (52, 20), (21, 20)]
def r1sG : List Nat := [0x15, 0x34, 0x34, 0x15]
def r2sG : List Nat := [0x35, 0x35, 0x14, 0x14]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x151515141414, 0x343434141414]
def goalM : Nat := goal_363 &&& dom_363
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa3f37c7b714a25f24751f3ef
  | 3, 0 => 0x714a25f24751f3ef295a57f5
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
  | 0 => 0xc00000000000020000000200000400000004000000000000300000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_363 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_363 == dom_363) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_363 goalM u ys) : RunD dom_363 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_363 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_363.map (· &&& dom_363)).sublists.all
  (rootCheck dom_363 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_363 roots_363 goal_363 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_363

theorem low_363 : Lower dom_363 roots_363 goal_363 4 := S_363.noCircuit

def dom_364 : Nat := 0x30003000300030
def goal_364 : Nat := 0x20003000100030
def roots_364 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_364 : Lower dom_364 roots_364 goal_364 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30000000300000, 5, 21)] (by decide +kernel) (by decide +kernel) low_363

def dom_375 : Nat := 0x3000000030000000
def goal_375 : Nat := 0x2000000010000000
def roots_375 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_375
def pairsG : List (Nat × Nat) := [(29, 61), (60, 61), (60, 28), (29, 28)]
def r1sG : List Nat := [0x1d, 0x3c, 0x3c, 0x1d]
def r2sG : List Nat := [0x3d, 0x3d, 0x1c, 0x1c]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1d1d1d1c1c1c, 0x3c3c3c1c1c1c]
def goalM : Nat := goal_375 &&& dom_375
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe91109c5e0436ad65dfd0b31
  | 3, 0 => 0xe91109c55dfd0b315468732f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe234b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000000020000000200000004000000040000000000000030000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_375 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_375 == dom_375) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_375 goalM u ys) : RunD dom_375 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_375 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_376 : Nat := 0x3000300030003000
def goal_376 : Nat := 0x2000200010000000
def roots_376 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_376 : Lower dom_376 roots_376 goal_376 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000000030000000, 12, 28)] (by decide +kernel) (by decide +kernel) low_375

def dom_388 : Nat := 0x3030000030300000
def goal_388 : Nat := 0x2020000010100000
def roots_388 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_388
def pairsG : List (Nat × Nat) := [(29, 61), (21, 53), (52, 53), (60, 61), (52, 20), (60, 28), (29, 28), (21, 20), (21, 61), (52, 61), (29, 53), (52, 28), (60, 53), (21, 28), (60, 20), (29, 20)]
def r1sG : List Nat := [0x1d, 0x15, 0x34, 0x3c, 0x34, 0x3c, 0x1d, 0x15, 0x15, 0x34, 0x1d, 0x34, 0x3c, 0x15, 0x3c, 0x1d]
def r2sG : List Nat := [0x3d, 0x35, 0x35, 0x3d, 0x14, 0x1c, 0x1c, 0x14, 0x3d, 0x3d, 0x35, 0x1c, 0x35, 0x1c, 0x14, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x151515141414, 0x1d1d1d141414, 0x343434141414]
def goalM : Nat := goal_388 &&& dom_388
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdbb6cab6
  | 3, 0 => 0x9f866b4d288f4e03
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
  | 0 => 0xc0c00000000000020200000202000004040000040400000000000030300000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a3ca5c35a3ca5c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x170f170fe8f0e8f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x6b1146bc
  | 3, 0 => 0xdffd48286b1146bc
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
  | 0 => checkCutEntry dom_363 roots_363 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_388 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_363 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_388 == dom_388) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_388 goalM u ys) : RunD dom_388 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_388 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_388.map (· &&& dom_388)).sublists.all
  (rootCheck dom_388 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_388 roots_388 goal_388 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_388

theorem low_388 : Lower dom_388 roots_388 goal_388 4 := S_388.noCircuit

def dom_391 : Nat := 0x30303030
def goal_391 : Nat := 0x10100030
def roots_391 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_391
def pairsG : List (Nat × Nat) := [(12, 28), (13, 5), (12, 4), (21, 5), (29, 28), (21, 20), (12, 20), (12, 5), (13, 28), (21, 28), (21, 4), (13, 4), (29, 5), (29, 20), (13, 20), (29, 4)]
def r1sG : List Nat := [0xc, 0xd, 0xc, 0x15, 0x1d, 0x15, 0xc, 0xc, 0xd, 0x15, 0x15, 0xd, 0x1d, 0x1d, 0xd, 0x1d]
def r2sG : List Nat := [0x1c, 0x5, 0x4, 0x5, 0x1c, 0x14, 0x14, 0x5, 0x1c, 0x1c, 0x4, 0x4, 0x5, 0x14, 0x14, 0x4]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c040404, 0xd0d0d040404, 0x151515040404]
def goalM : Nat := goal_391 &&& dom_391
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe44c8971ad89682878a72735685398a85765a5df00ead8bd
  | 4, 0 => 0xe44c8971
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3587603d09ea8fe87ab3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0030300000c000c002020202080800001010101000c000c00003030
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb638f9d7ff3ab63800c5062849c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x637163710311108a0000ef75fcee9c8e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_391 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_391 goalM u ys) : RunD dom_391 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_391 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_391.map (· &&& dom_391)).sublists.all
  (rootCheck dom_391 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_391 roots_391 goal_391 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_391

theorem low_391 : Lower dom_391 roots_391 goal_391 5 := S_391.noCircuit

def dom_394 : Nat := 0x3030303030303030
def goal_394 : Nat := 0x2020203010100030
def roots_394 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_394
def pairsG : List (Nat × Nat) := [(29, 61), (21, 53), (12, 28), (44, 45), (52, 53), (13, 45), (60, 61), (52, 20), (52, 36), (44, 36), (60, 28), (13, 5), (12, 4), (21, 5), (29, 28), (21, 20), (13, 61), (21, 61), (12, 45), (44, 61), (52, 61), (12, 20), (60, 45), (29, 53), (44, 28), (12, 5), (44, 37), (12, 36), (52, 28), (52, 37), (29, 45), (60, 53), (13, 37), (13, 28), (21, 37), (21, 28), (60, 20), (60, 36), (21, 4), (13, 4), (29, 5), (52, 4), (44, 4), (29, 20), (12, 61), (12, 37), (52, 45), (13, 53), (21, 45), (44, 53), (44, 20), (44, 5), (52, 5), (60, 37), (21, 36), (13, 36), (29, 37), (13, 20), (29, 4), (60, 4), (12, 53), (60, 5), (29, 36)]
def r1sG : List Nat := [0x1d, 0x15, 0xc, 0x2c, 0x34, 0xd, 0x3c, 0x34, 0x34, 0x2c, 0x3c, 0xd, 0xc, 0x15, 0x1d, 0x15, 0xd, 0x15, 0xc, 0x2c, 0x34, 0xc, 0x3c, 0x1d, 0x2c, 0xc, 0x2c, 0xc, 0x34, 0x34, 0x1d, 0x3c, 0xd, 0xd, 0x15, 0x15, 0x3c, 0x3c, 0x15, 0xd, 0x1d, 0x34, 0x2c, 0x1d, 0xc, 0xc, 0x34, 0xd, 0x15, 0x2c, 0x2c, 0x2c, 0x34, 0x3c, 0x15, 0xd, 0x1d, 0xd, 0x1d, 0x3c, 0xc, 0x3c, 0x1d]
def r2sG : List Nat := [0x3d, 0x35, 0x1c, 0x2d, 0x35, 0x2d, 0x3d, 0x14, 0x24, 0x24, 0x1c, 0x5, 0x4, 0x5, 0x1c, 0x14, 0x3d, 0x3d, 0x2d, 0x3d, 0x3d, 0x14, 0x2d, 0x35, 0x1c, 0x5, 0x25, 0x24, 0x1c, 0x25, 0x2d, 0x35, 0x25, 0x1c, 0x25, 0x1c, 0x14, 0x24, 0x4, 0x4, 0x5, 0x4, 0x4, 0x14, 0x3d, 0x25, 0x2d, 0x35, 0x2d, 0x35, 0x14, 0x5, 0x5, 0x25, 0x24, 0x24, 0x25, 0x14, 0x4, 0x4, 0x35, 0x5, 0x24]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xc0c0c040404, 0xd0d0d040404, 0x151515040404]
def goalM : Nat := goal_394 &&& dom_394
def NN : Nat → Nat
  | 3 => 3
  | 4 => 62
  | 5 => 200
  | 6 => 81
  | 7 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8f39d71b3754a4112931a964
  | 4, 0 => 0xd77704aad48a026bd2c91e3ccf2d4007cb491e40b9126334aeee02aca925ff39a7bd3dda9ef5956f9b1a50c293d8c2228c3a476b885e942b84aa45c883e37ff082298203819b20aa7ee1714f78e5780e77ebbf0c6de03b6e6aa1ba3269b160a765ddae2c644eb9c66093d6bc5cafb4f55cab8a475b19fce9577aa59b53d109c45168bb604d5645134948d49b4839bd8d4705710c45e99c6b3cc68f8b35478ef434d1dbb83101120b2fd191702aa289d22a8ac931288c464c2780937a26be680b2537fb2822ccd89621e6389f21aada46213d40571a5c95d51928f635174dba750baf6a200b4f375b0525dad2046d7b19023b47ab006b99a8
  | 5, 0 => 0x35944378348f406e31be2b8c30c4fda02e7aedfd2d9b14132c88a6be2bfd5f7c2b2b734d281fc179276c43612751649d266c3e05265742d0246b5faf2456f34f243b9fb224228f4c23f19a0d2389278922f60d7621a3f713210320841dd95a871dbfe2f51d9dfc2e1d4c9cfa1c937d0c1c046f5c1bbb60061b8f4ae41b53ec8b1a5d7c3919375cf91820d8f117d73e3f1769d01e173daa8d153f821d1459f2391433779b142d984d129bf4b00fcb55670fb5c3620f91d15a0f4ede4a0e6556990d49100a0d0d85090bb76c6d0b3e1a58099120f807dc93320733d72d06b77e6f064fb2a505e9da7105a452aa0525dad20205b8aa01a21f75011bddd500963022
  | 5, 1 => 0x6b5261b76ae0d64a6a87db396a496b506895eee865be769c656f2e6e648be4b162cf6c89612e67095ea93e0e5e245b2b5af099da59e4eb9d59ae3a9f58fcb95c58baa8c257f9f6fe565a2c385624154d556cbb2b548baead542b691a53f6d6505305c84952f45dc951fd0a2750a78ce64f578e0c4efdc10f4ee756504dfd7a7b4dce40744d55b2b34d066a974cd5bc684caa1e384c3c9cd74b5cf7334b33a7cb48c5fc7148587b10480045f547967eb446dff0f345c3f032441c242e42acbbf441d86abd41cfbd5a40620be840555ccb402b6d6f3ed0684b3b0c49d93af89a673ac3f5ed39f51bf4397178343937822c38ccd7a7370bec1e3621c00435ceed79
  | 5, 2 => 0xd0e06694d0bee3a4cf71bc9fcf2d4007cde01902cc98b529cb491e40c8b49362c4c90dedc4c0608ac38fa24ec1289e43bc28255cb9173482b7d2d4a0b53312bbb30078f9af3019deae3397ceaa9593ceaa736322aa4f7607a7d0615da5b0ff0ca59c1994a48ff04aa1f27dbd9f97cfae9ef2302b9e448fbb9e1149669dc308019d9f954b9b5358729acf3fc59599a651945d174592bbf897924edeed922699e89206d0c09155f9c98efbc3eb8e0825ac8e006b6d8c58c2268c3a476b8a2403e587aafd0684c2b5f683c6db3f82e4bf27823537a281733b4680de942f7efdb7947940614478e5780e75a2077374bf49937096a6906d0b81fb6c7078156b9ae81e
  | 5, 3 => 0xfe43e6b4f64d43c0f4713387e7b11702dd4ce4e8d620e4ddd48a026bd14bf33d
  | 6, 0 => 0x95b72b0291694f0989b77f1288168fed8803fb9e867a4c7b7eb33c597d531d9f7cb989ed724b9d5570b9f9b86cd5d7f169a70fd468156c37671a8f4f5f6b5df94f3d51ce4dce40744d33d2dc4c3c9cd749a811f94948d49b48587b10473db8bd45c3f0323f3af1253eb63e2c3d99718d36dd3d2636c7d29d348156f5324effdc3247469d30c4fda0300fd5c92e3072c22de57bd727556c0c25c3c86f250c114d237a6db022c05bdc202bd0fe2002453a1ee0579d1d4eb4001cf152141aaef21b1a7231bf196a9239181a673d14752cb01459f239122bd1f1106468be0fcb55670ee894620c0b20bb0a4c293809681ef607ef544f06d3941806c6dbe201d714c9
  | 6, 1 => 0xf3d27305e942ba9fe7b11702e3ccf53bda7a361fc706ec07b778e987b76c8ab8b70478c4b6236c46b45a1b57b2de4a49add45a70ab3fcf92a998038ea6b95b789c905800
  | 7, 0 => 0xadd45a70ab3fcf927ee671994948d49b2b5138a1199fb4d00513586e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x413228e79d1273d5043
  | 4, 0 => 0x827460b4829cb094a13989e49ea938b49e9458749e9c507482c8e8b4a0c4c9449b1a2a749e74a0b49f04e8e49e9c58944e58a0b49f2ce8b4a3053964a1018a64
  | 4, 1 => 0x3a5090b48504e8b4749ca0b462a0a0b4a0c539f496c938b49f04c8b4a54279d48f058984629c88b49e7458749e9cc0b4a13d3a24629ca09482c4e0b48e9cb144
  | 4, 2 => 0x8cc53884a70589a482c4e8a4a7427a744e3058749f04e8b498c4e944a13cc174629d10b43a58a0b482c53884a53d38b46298a0b48298b0b4a09cc0c4649ca0b4
  | 4, 3 => 0xa0bce944a084e944013d38936274a0b48274b0b4827490b482c540b496c538a49e9c3844a13d28748f0519649ec5389482c53894a13d3894
  | 5, 0 => 0xa1360a728b058a94e2d40509a9ca2507c9cb145b3420b138b5284f829d68414e7492c14e58a0b5a105c3146b418a73051684982c53a804e58a0b4a1053982cb420b14e6d6c4162745a808f058a34
  | 5, 1 => 0xb3420bc4cb660be4e596841629c12d08274d165b3427b13ab2e3c14e5965b14e2c3a809f0538b4a105cb14eb427c13a6140509e74c259a10589d5a1220b146b628416299684b4e58a2d09ec53875
  | 5, 2 => 0x829cb0b0eb660b14c2d68417cc52ad097058985a0c4e941ea027cc8275294162b93a8082c528b4a5058a716a020b14e2928d082c53ad8a0c4e945b5420b13ab4189d3451684f82945ad09f0538a5
  | 5, 3 => 0x97058a720b420b13a01684f82b8ea8082c4e8b4a13e09d16b420bf629d6ac1629c5a80a1058a849f0538b0aac5394161d6cd09e9cead082c4c175629d01416b4a84b629d6cd082f13acf829c5845
  | 5, 4 => 0xa10589d02b420b14e25684166c53ad8a09ca125a0d189d28a02833629d29d082c53ad8629ca0b501420b53a93e0b13a2d60b14e2c32d2a0c5394501418a71a93e0a74a2d4050827492599ec538b5
  | 5, 5 => 0xa10589d28a0284f4e1d2841629ccac162ad38b5629d19416a028313a51284e629d1ac782c53965829d19616a028413a592ad0629ca2c162745855a13e4414eb668414e596ad0829cb2d482c538b5
  | 5, 6 => 0xa13e5ae4eb420b6629d4059a13cea41629c58a5a13d89d28b5a8314e51404782c4ea509cc53a45a0c55a028b058a716016d50829cb2d6a1053965a1360a746b0589d302d684f829c3ad8a104e975
  | 5, 7 => 0xa10589d0eb427c1587568414e5802cb82c518b5a105d2716a027c14e29284f4e74a2c782c56275ad427c13ab058a70e116cd6a13d3ad4a0c53945af420b13ab420b86275684162c132d082d4e985
  | 5, 8 => 0xa0c53a228b4189d282d68414e58a280a1398a440141396288c5394161568413a585ad09f05f1d5a1058a72aa027c13a2d28414e746280b33d38b4a1060313ab4224162756cd080c53ad09eb93945
  | 5, 9 => 0xad0589d16b6684b6275695082c53ad06274a125014279d289660b13a2d684b629c3ad082fd89d5b3420ba4eb3d8a7161d60c0629c5a808ec53944b341fb14eb0589d2c2d4041629c4a008f053964
  | 5, 10 => 0x105d2716942541629d6cd06274a2cc82c539d5a1018a728b668413a5968313a58a2c162b0e8b5a09ce9424a028413a312842829cead3a10589d5a1398a73ab3e0a71629684382c4ead2a0c4e945
  | 5, 11 => 0x1421413a90589d282d684e82c4ea806274a0b401427313a9658a7282d40413a585a59829cb0b582c4e8b02b058a71625683e6ec53ad062b0e945a4c539416b5a8313a5168273a58a2d6a104e965
  | 5, 12 => 0xad427c14eb420b14e0d68416a9cc280a0c53944a1058a702b4189d284d40503a509259a12d3965
  | 6, 0 => 0x1427c17c9d4050829ce965b35a841629da84b82f58a7600027c14e2d284b82c57276a105f3d629d8059a10589d5a12e0b14e2d805083018a750105eb14e2d405082c4e965a105f314e75acd082c5396601420b14e1d4041629ce8b5
  | 6, 1 => 0x1420bb629d400082c4e8b40002841749d005982c538b5a105f314e59a8417ac539460141eb14e51684162b9394601418ae4e51405082c561d5b3420b1589d805082c538f5a1058a73a518050629ce945000284f969d0056a10589d5
  | 6, 2 => 0xb1420b14e75805082c4e94501427c14e814000a0c4e94401668314e514000a1058a7400028413a5928417cc5627601668414e594000a1058a6401420b13a5d6841629d00b601420be62754059a12d8a75a13e0b14e8da84b8f058a76
  | 6, 3 => 0xa12e0b15a9d8000a13e0a7401058a7161d684f82c539d601058a7402d6c56a1058a7601660be629d405082c4e9a5012e3c1629d68417cc539460141f314e51405082f939650142341629d4000a1198a74a1058ae4e8da84b82f98a76
  | 6, 4 => 0x1420b14e514000a0c5394400028414e592841629ce96601427c14e75405aa1058a75a1058a73a2d80509f0589d5015a841629d68417cc53a36016684f629d4000a10589d40166841629d4055a1058a75b1425c1629d805882c538b5
  | 6, 5 => 0x284162b139d6
  | 7, 0 => 0x284162752cd082c53ad082c539d501420b14e9420b14e8d6c5082c53ad082c53a05
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x404000004040000003030303030000000c00000c0c000000300000003000000000c0c0c0c000000003030300000000000c0c0808000000003030200000000000c0c0000000000003020302000000000c000c0000000000202020200000000040c040c00000000101030300000000040404040000000000003030
  | 1 => 0x40c0000040c0000101010301010303040404040404040410101010101000004040404040004001010101000000000404040004040400101000001010000040004000400040000300030003000300040c0c00040c0c00003030000030300000c0c000000000000300000003000000040c0000040c0000101030303030
  | 2 => 0xc000c0000000c003000300000000000c0008000c00080030000000300000008080c0c08080c0c202020203030202080808080c080c0820202020202030308080808080808082020202020200000808080008080800202020002020000080800000808000020003030200030308000c0008000c002000200020002000
  | 3 => 0xc0c0000080800003030000000000000c080c080c080c083020302030203000c080c08080808083020300030203000c080c00080800003020202030202020c0800000c0800003020000020200000c040c000c040c003000303030003030c000c0c00000c0c3000300030303000c000c000c000c003000300030000000
  | 4 => 0xc0c0c000c0c0c003030300030300000c0c0c000c000c003030300000000000c0c08080c0c08083030202030202020c0c08080c0008003030202020202020c0c0808000000003030200030302000c0c0800000000003030101030300000c0c04000c0c04003030003030300030c0c00000c0c00003030000030000000
  | 5 => 0x3030303030302020c0c0c0c0c0c00003030303030003000c0c0c0c0c0000003030303020202020c0c0c0c080800003030303020002000c0c0c0c040400003030303000003030c0c0c0c000004043030303000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x201c68001e5824195f06e73d2a9fe09c940584185128c120000000000000000af83739e954ff04f5f06e73d2a9fe09e3e0c4e7a041f411c7c189cf4083e8238a8212988105c0075f06e73d2a9fe09ebc05cc1a552ac12c7c189cf4083e82320826098144d600c4a02c20c289460908001800051208021280b0830a251824
  | 1 => 0x50e284f960a54ba4eafbdacefdf47ff1c1f3b185fbe0bee283e4630b55807d8707cec617ef82fb8a0f918c2d5601f61c1f3b185fbe0bee28304230b05005d0705c68611ed82c9801450930c04a864894f7b419f9e8dde128eb4830f2d1a2c001c08000a1004104a3ad20c3cb468b08071a000796090657cfbdcf4faffa2f
  | 2 => 0x755d69671eda3cd8a0b810c2152019237d044d9e060a630ed200930c0c04441af9f7b9e9f5ff45f1f06273d020fa08ebe0dce7a553fc13d7c1b9cf4aa7f8278f83139e8107d04715042531020b800e3e0c4e7a041f411c541094c4082e0038a8212988105c0075e3af60d3eb568b6bc75ec1a7d6ad16c780898340814821
  | 3 => 0xdae296f9e1a5cba6a0c108c2c1401743ff7deffe7f7ff37ffefbdffcfeffe6fdfdf1bff8b97dcd7ffbef7ff3fbff9bf6b786be62e57325efe189ffc0c3ec63dac212f98185c887b58425f3030b910ffdf7fd9fffeaffeffaebdb3cfed5e6d755d69671eda3cd9ffbef7ff3fbff9bffd75ed9e7f6af36ed2e0d30c5c84649
  | 4 => 0xffffffffffffffffb5fd3df3d76b9f6ffdf7fd9fffeaffea83e4630b55807d8dfe397ffe1a7dbe7bfc72fffc34fb7cf7d865d9f868a6f8eff1cbfff0d3edf35060846160a00ba1bfc72fffc34fb7cd4182118582802e86d7f4f7cf5dae7dbfafefef9fffdefbfb5c52df3c34b974f6b8a5be786972e9ed304b30f0d045d1
  | 5 => 0x1bfff3fffd76fbfef6bfa7be7aed73edffbeffb3fffd5ffdda7c9e61ebb08fb3bfff3fffd76fbfef6bfa7be7aed73edefbecfb3f5d94ff9507c8c616ab00fb0eafbdacefdf47ff1c1f3b185fbe0bee283e4630b55807d8
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x99800dc010002601bff0bffcfc83fe136fc13f297001d806df827e52e003b005c381fb42641f908081020684483121110e048d099076420204081a1120c4840408103422418908806004284c01b01000000050880220220180100020028005c381fb42641f908b8703f684c83f210702076d08906a422c1807c002003800
  | 1 => 0x240d10352341892dbff0bffcfc83fe12762077d0c906bc242c4083a1920c7848180005432008e090300008020000c00102040d089062420204081a1120c4840000001422008809fffabfd6ba82ee4b7feb7fab7325dd46df967e56e443b2883c2c04ad888065000050001011000a36fc13f297001d806edc0ffa1b20ff84
  | 2 => 0x2a00080be00d200054001017c01a4000a80528afa2368000100a111b4445fbf7efcbddbe76f6ccffe47fdfffb3fd89df887fbefb63fbd3bf7c5e6df387b6277e20bcdbe50f6448fc017937c01ec801e800606f803d9003d000c0df007b20052001013600a7b7e5df95b97ceda4000a800202f803480015000405f0069
  | 3 => 0x20052001013600a6400a4002026c014d89df887fbefb63f9123f00ff5df447f6277e20bcdbe50f6400f402b477d11fc801e800606f803db13bf10ff7df6c7f20052015233688ae400a4002026c014c102ac0d28bfe276edf977ef7f5f7f6ddbf2efcadcbe76d20815606945ff13b4000a80528afa2368001500a515f446d
  | 4 => 0x240fb035a3ff89fe481f606b47ff13fc801e80568efa23f9003d000c0df007b667ff23fefffd9fec4efc43fdf7db1fc891f807faefa23fb13bf105e6df287b2247e00bc9be00f6481f606b47ff13fc801e800606f803dd2c6983a99bbc7d7240d3035237789affffafffefeefff5c9034c0d48dde26b9002900a919b4457
  | 5 => 0x1cfffe4ffffffbffe9f3fc1ffeffe3ffd1e3f02ffddf477fa3c7e05ffbbe8effc7efc497bb7cadee8f1f812f66f81bdd1e3f025ecdf037ba7cff07ffbff8ffff7efdf97bb7cedeeef1fb72f66f89bdd1e3f025ecdf037b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc2001440c2880041020420a0841010818210204202084000002800040000600008000080000
  | 1 => 0x9220b2440e4880c8102902002841450820a10314204284045080081050c20a1840c308106101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 91 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 27 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 91 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 91 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 91 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 91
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
  | 3 => 7
  | 4 => 186
  | 5 => 521
  | 6 => 94
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd2c91e3cac6c84fd8355665c816439a8728c364d19d81f0712d183b1
  | 4, 0 => 0x33039e05324007353232c24630e45a7a30c4fda0300fd5c92fd191702f59f94b2ceb37ae2c0c71132bfd5f7c290c0fed2824ded027d3e6932765b232247a25362381906b235a64ff21a3f7132017faec1dd95a871d9dfc2e1d68dfc71cf152141bff0a9a1a9f44d61826ccf3178bfece17044bea16e271991692916a1678740e16558b4016009370151889cd14c16c7a1494f0611459f239145992081409e30513a638b012abef69129bf4b0109161601073f009102fdbb00eb5e3b50e6c7ae10d0622a50cf668740bb76c6d0abd23260a4c0ec308e3eeeb061f697205d562570545886804f547a404a05bb50462175c0426b90302f980dd022d421a00963022
  | 4, 1 => 0x7225ae516ffe7c966f48a8fb6c54e0bf6b0ac5c26a17fe5a686439a268156c3768091cee678ade2e66bd986b65be769c62d900956293462d61e119385e8d15035be210f75bbef7fe5b73b22b5929134858e2802956cec3a9565a2c38542b691a5414b050501ff7c9501b945b4f9cd0e74f91953c4d55b2b34cdb0c644c3c9cd74948d49b48f9b9d048b6aa9048587b1046e2df3746c2838646a44869465b7730439e4d7642febd7042f832b141afb5a54061658c40046a753f94aad23f6420573f3af1253dd2f06c3dc03abb3d9253203d431b383ca5f2233b5724723ac3f5ed39c11752390ec24337c05db3373ef68d36b4b357369dc7723621c004339bda33
  | 4, 2 => 0xfe07c058e7b11702e3ccf53bdec9a7f3de6cacdcdae5862cd9f47bf3d48a026bd45ac1d9d1963a2fd0e06694cde01902cca0f20cbd18713ebb97d8d4b970e9adb8668142b7d90d59b75e5958b30078f9af1a76c9add45a70ad2bfa1ea8a5c322a48ff04aa069c1cf9efe72899cd3e0139aeaf10b9983349a9961467d949b5b9e945d174591694f098e0825ac8b3b8fbd8a2403e58881dffa8719fcb7823537a282094e6d803833c27f38d7917cb252c87c231a497bf677427b1e173f79ac134e7904d4e8788c244d77ced7c276af335b74f7f6d074a0b27f742864c9741dd9ea74079d45728c364d
  | 5, 0 => 0x12cd61a612a3aa56121839cf1200850911e9b74311d9f57611b6e1f611737cb510b845c1108af76d107c3519106b5700104d9021104d084e103bff111013ac9a0fa8eb9c0ef6a8b30e89aaec0e2389630d5f90dd0c41efdd0c0b20bb0a4c293809e2ea7209c0df0909a96fb0098cea3d09681ef6089d845a080f523b080720aa07a8cab1073ed57306da5b3c06c6dbe20610f34905a8c876059ab08e0513586e0507092504e813fd04ca436f04aaff90047e2d0504672169045f1b64042b30740422fee30318a6f802b42cc102998cd7028a8f9f0224607c01ec076a01d714c900e621a8008569a3007905a30066b5fe004939490043c0cf003ee5d7002871a5
  | 5, 1 => 0x2825fc6427c9dcf827ab3dc627a0bff1276a1bf62715c1e2270978db26d0cfdf26ce1a822649bdd825c3c86f253d8043251f170024c8484e24c57a742454eb1e24479e9923dff00a237a6db022df646322c05bdc22881c3e224b32c522467ede223f3e54220cce7b2143552b207ea85c2002453a1fc2ac6e1f7e59511ed288731e82f5b11dbcecaf1d7dc8981d4eb4001d1b7ec01d142d571cffb3471cf152141bff0a9a1b505f101b21cc541b0c29331aaef21b1a7231bf199fb4d01993d13719936587196a923918c797ca18af5b4518a6cec31824350717024ac116ad11621692916a159d18951596814515258cd41480a048144f78c713a99b72136c0892
  | 5, 2 => 0x3a5e7b4439c9dedc39c1175239ab7362393ff41d386c4c6c3828676037e4a23537c05db337b8a2763752a0183745e449371478a036dd3d2636c7d29d36a3052535200699350b04be3407864b33eb17be33d5fcd4339273fb32e4347032b70eab3279e9f83260c6263259de603247469d31731ea63163350d310e207c30f8921730c1847730b56f7c3090b6803065a264300fd5c92fe157d02fd191702fa0d8b62f79428e2e95c8312e5ecdec2e4500dd2e3456202e3072c22e1ff7722d97fd112ceb66ec2ceb37ae2cb9ef272cb90a442c742b1a2bc900692badfebf2b6939f32b5138a12a8d6cbf2a60df162a5ed6932a54bf8229f79eb02919add928a92b35
  | 5, 3 => 0x502348e74fbd6bfb4ecbd18d4eb3d2924ead9aa44e93c22a4e5d44c54e3682954d626ae94d43bbae4c5c28644bdd419b4aa842f54a992b514a1dd03d49a811f94950a1494948d49b493d7fb6493488c9486b0f794869b3b747f85873472b529b46b82d1b469926cb462153f445f17e4645cc95214508cbcf448dbfd5439d9b9b436e891f4344db8842b4c93f41cef27e41c53d8a41aa83fe40f55c2740bda7d44061658c40046a753fb979d43fa34bf93f9753ed3f60b9c13f3af1253f1481663eb63e2c3e98149d3e7097aa3e59a3913e4967813e05b0503dffbb753dd0be0c3da60a3b3d37a5333cbf264b3c9779593bcba37f3bafe6483ac51f3f3a68b63b
  | 5, 4 => 0x6d290a2f6cd5d7f16c8e544e6c54e0bf6c2eed176c12147b6c006a786bf4afd468156c3767fcb40467e326dc67ba250a66ccd76966baa7cf65ad72c7659f9430652ef57f62e5e1ee62d900956216ec51617965b560f8cb3c60e81238601a55af5ffebb4f5fb1049a5f22c52f5e9fb3485e2a1fb95dcff8315d2223355d1b5b875c9d186e5c7a7af05b8bbda45b0403815ae392915ac424c45a9f1ce55a6a39d65a4e82135a4039645a2e5af95a1503a35a0f86f45a049206593e016e5900794857ebcfd5568d84bb55e12bee5460ec6a542b9b2952d26fac528c17d75278f2ef526ca3a6523a04b4521aa45c521791ab5206e09c51b1a6fd51889964515d5c4c
  | 5, 5 => 0x8af2c41989b77f128951004988a88e1f8848a6a28803fb9e85dbcbd284c46c58847662c4845804a4844e324383ec1ded82ec3ec581afb8858033e20a7f5de8977f174f087ee671997eb33c597dc15e687d8f197f7d531d9f7d4da2927cf11b5d7cb989ed7c9185d17bf3d7847bcdc1237b0447d37ad789197a99bef97a7a58ce7a2d73197976252878faf29578ddd6ad78ad640a789bcf7c7892fabe78898c61782624137650ed3075e7366075e424fd75c2422e74f7f6d074aed8f774a558e37442024c74101cdf730eb72773035a6472ade72d7218191e719f07487190203371458a8b70b9f9b86ffe7c966e6bfd006e4d671f6e21022b6d360e5f6d30eee8
  | 5, 6 => 0xaddc271eadd45a70adc00e9ead7e0fefad74ff34acf1ed53ab43b2f0ab3fcf92a999e023a998038ea6a08968a68f415ba5fa34caa4fbd735a4ebeecfa4dc9921a321a4faa2b991c4a2586083a24ed567a1c32b08a069c1cfa05729549f8a20189f2f20309ed3b5989db309359d9cfc8d9d62d4ef9cea6d749c70280a9c6132ba9bb83afa98fa487b97aea1a6974813fe9747568e96e56435969558ff95fb552695eebae29503b56294c04f23949b5b9e9411a791935bfa30933e335192a5de15922d4d9591f00a7a91694f09914490199058d6348f99c9498f87bc168f39a4fc8f18f2948ec732978e8324858da42eac8d45bc588d1e619e8ba39a4f8b8e278a
  | 5, 7 => 0xdeec5718dd1d6336dd016da3dbc05c03db9fe79ada33e5e6d9bde1acd7818be7d70fa42fd64fc41fd61ba608d56636c6d4f003e2d2ba5e74d1f5778dd1d6c0b8d1963a2fd0c220c7ce4bdbb6ce3295a9ccddff00cca0f20ccc8839d9cb4b8e24cb1f56f8caed86ddca0c672ec994719dc94a9790c85fe117c843d3dbc7e8a545c706ec07c6e5eaacc5f5d723c4da045bc47bbf50c3a930bdc34860bebf55509cbf17643ebe6b4c11be34d607be2aeed5bd447c7cbd297c71bd18713ebb97d8d4ba46cd0eb8668142b778e987b72fda31b70478c4b62ba611b6236c46b5a02b61b4a03e05b471e7b2b3b261f5b34bb86ab2de4a49b1c78a42b08dc5ebb035e6a5
  | 5, 8 => 0xff9963f5fe07c058f8969d60f55965c8f4b27b99f0e13556e942ba9fe7b8e3b0e3ccf53b
  | 6, 0 => 0x6e109d4b6963ea0e61c02f3e60a71cf4601a55af5b38a03a5a2e5af95848c58d57b2663d55425a815278f2ef5225cdef4f26dc204ecbd18d4e6534c84b39b5964950a149432609db40dcaf1c3f4cf5013f2c4efc3c36beff3bcba37f3ab0f56c39da9e263859763a3448b24832ff5a0132b70eab3259de6031fab5902e5ecdec2da1c7c02b5138a12a853b2e29f79eb0257193a723dff00a22cfd32421dfa6a8212b4e391fdde8b61fc2ac6e1f964be91e82f5b11dd4078519a7817e199fb4d0196fe47e18c797ca17d093191609a54b15f8decc121839cf104d084e0fc855550e4376c20e1b0dff0c0018410c0002b60ad7d070089d845a0802ce790513586e
  | 6, 1 => 0xebc10944d9bde1acc324dcb6beb9e0cebe34d607bc2555f0b767b0a2b46fede6b3b261f5b1b08d0ead74ff34a7b4bf18a4dc992196a2c2579411a791922cff168fcbf7f78e8bb63c8d45bc5887c8593b84c4791e821665f57ee671997a2b14a279ff59da7734d62e75e73660753379567213f2b271edf019
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x672ac914a
  | 4, 0 => 0x7acc5a824f0449732b4a9e52fae18d05475f3c892286dc630d291b52513b59251ca49422ab9c833b
  | 4, 1 => 0xdc542a2900ad6f80288300c781bd5baabcaafe2f0a486d6f0924d4a00f4407d04256ad1a3f3a7904
  | 4, 2 => 0x9683e4632b22420030501bc55e757d3e226b92015dd266d4c5522272d547fe1b79259124
  | 5, 0 => 0xa8000c1040282221805c100801107812d0f4088f02da5018a0a8249f1502317e22c4151ede31ac12
  | 5, 1 => 0x298a412f0cc7e5b100040022345c5ad900f214632388f214440448007c4cc18096931323ef824464
  | 5, 2 => 0x254621890622c68c2c95049200140593442c1224200550788e20c6fa941f78082445e500cc8f8074
  | 5, 3 => 0xf880218c86f004fd94041840320c02003e2ae9ba245634540900e6d2880506c854962018c1e02064
  | 5, 4 => 0x44d62a11a403fee0100913805f03e220f05691f78948e5b484c0817d90c955c8319242c01e320926
  | 5, 5 => 0x2940f1d7e62116d480b5600b8b8000268a3a7e22280049962496440f8c441e0621b48416884008b5
  | 5, 6 => 0x4812501005f00a320f42114ad490004b41ef80d22d4036a0a5517401df02da0690124b5800207877
  | 5, 7 => 0x84093c632994d0088314480101e5224801be8268c843088d2005a400609809a4d01513c13f10c4
  | 5, 8 => 0x423c4691242
  | 6, 0 => 0x100621140519465000041804528000190a028883280a000063200a220063214600000011400288a0
  | 6, 1 => 0x3100452900200c43180020140000c4010840
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 1 => checkCutEntry dom_357 roots_357 6 s ws hint
  | 2 => checkCutEntry dom_364 roots_364 5 s ws hint
  | 3 => checkCutEntry dom_376 roots_376 5 s ws hint
  | 4 => checkCutEntry dom_388 roots_388 4 s ws hint
  | 5 => checkCutEntry dom_391 roots_391 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_394 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_357 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_364 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_376 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_388 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_391 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_394 == dom_394) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_394 goalM u ys) : RunD dom_394 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_394 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 62 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 62 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 200 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192))))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 81 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 81 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 7 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 0 = true)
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
def RootG (s : Nat) := ((roots_394.map (· &&& dom_394)).sublists.all
  (rootCheck dom_394 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_394 roots_394 goal_394 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_394

theorem low_394 : Lower dom_394 roots_394 goal_394 8 := S_394.noCircuit

def dom_395 : Nat := 0x3333333333333333
def goal_395 : Nat := 0x2323203313130033
def roots_395 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_395 : Lower dom_395 roots_395 goal_395 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 17, 21)] (by decide +kernel) (by decide +kernel) low_394

def dom_398 : Nat := 0x33003300330033
def goal_398 : Nat := 0x23003300130033
def roots_398 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_398 : Lower dom_398 roots_398 goal_398 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30003000300030, 17, 21)] (by decide +kernel) (by decide +kernel) low_364

def dom_413 : Nat := 0x3300330033003300
def goal_413 : Nat := 0x2300200013000000
def roots_413 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_413 : Lower dom_413 roots_413 goal_413 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000, 25, 29)] (by decide +kernel) (by decide +kernel) low_376

def dom_419 : Nat := 0x3300000033000000
def goal_419 : Nat := 0x2300000013000000
def roots_419 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_419 : Lower dom_419 roots_419 goal_419 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000000030000000, 25, 29)] (by decide +kernel) (by decide +kernel) low_375

def dom_428 : Nat := 0x3300330000000000
def goal_428 : Nat := 0x2300200000000000
def roots_428 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_428
def pairsG : List (Nat × Nat) := [(41, 57), (44, 45), (40, 56), (60, 61), (41, 45), (60, 56), (41, 61), (40, 57), (44, 61), (40, 45), (44, 56), (60, 45), (41, 56), (60, 57), (40, 61), (44, 57)]
def r1sG : List Nat := [0x29, 0x2c, 0x28, 0x3c, 0x29, 0x3c, 0x29, 0x28, 0x2c, 0x28, 0x2c, 0x3c, 0x29, 0x3c, 0x28, 0x2c]
def r2sG : List Nat := [0x39, 0x2d, 0x38, 0x3d, 0x2d, 0x38, 0x3d, 0x39, 0x3d, 0x2d, 0x38, 0x2d, 0x38, 0x39, 0x3d, 0x39]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3c3c3c383838]
def goalM : Nat := goal_428 &&& dom_428
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe580895fcd26f3cd
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000030003000000000008800880000000001100110000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2828ad2a1051efae
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf5ed4b5aebdb1424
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_428 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_428 goalM u ys) : RunD dom_428 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_428 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_428.map (· &&& dom_428)).sublists.all
  (rootCheck dom_428 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_428 roots_428 goal_428 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_428

theorem low_428 : Lower dom_428 roots_428 goal_428 4 := S_428.noCircuit

def dom_429 : Nat := 0x3300330033003300
def goal_429 : Nat := 0x2300200013000000
def roots_429 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_429
def pairsG : List (Nat × Nat) := [(29, 61), (41, 57), (12, 28), (44, 45), (9, 25), (13, 45), (8, 24), (40, 56), (60, 61), (41, 45), (29, 25), (60, 56), (60, 28), (29, 28), (13, 61), (9, 45), (41, 61), (8, 25), (40, 57), (12, 45), (8, 56), (9, 57), (44, 61), (8, 28), (40, 45), (13, 25), (12, 24), (44, 56), (29, 57), (60, 45), (9, 24), (41, 25), (44, 28), (40, 24), (29, 45), (41, 56), (13, 28), (60, 57), (60, 24), (29, 24), (8, 57), (40, 61), (9, 61), (12, 61), (8, 45), (12, 56), (13, 57), (9, 28), (40, 25), (9, 56), (40, 28), (12, 25), (44, 57), (44, 24), (41, 24), (13, 24), (60, 25), (29, 56), (8, 61), (12, 57), (44, 25), (41, 28), (13, 56)]
def r1sG : List Nat := [0x1d, 0x29, 0xc, 0x2c, 0x9, 0xd, 0x8, 0x28, 0x3c, 0x29, 0x1d, 0x3c, 0x3c, 0x1d, 0xd, 0x9, 0x29, 0x8, 0x28, 0xc, 0x8, 0x9, 0x2c, 0x8, 0x28, 0xd, 0xc, 0x2c, 0x1d, 0x3c, 0x9, 0x29, 0x2c, 0x28, 0x1d, 0x29, 0xd, 0x3c, 0x3c, 0x1d, 0x8, 0x28, 0x9, 0xc, 0x8, 0xc, 0xd, 0x9, 0x28, 0x9, 0x28, 0xc, 0x2c, 0x2c, 0x29, 0xd, 0x3c, 0x1d, 0x8, 0xc, 0x2c, 0x29, 0xd]
def r2sG : List Nat := [0x3d, 0x39, 0x1c, 0x2d, 0x19, 0x2d, 0x18, 0x38, 0x3d, 0x2d, 0x19, 0x38, 0x1c, 0x1c, 0x3d, 0x2d, 0x3d, 0x19, 0x39, 0x2d, 0x38, 0x39, 0x3d, 0x1c, 0x2d, 0x19, 0x18, 0x38, 0x39, 0x2d, 0x18, 0x19, 0x1c, 0x18, 0x2d, 0x38, 0x1c, 0x39, 0x18, 0x18, 0x39, 0x3d, 0x3d, 0x3d, 0x2d, 0x38, 0x39, 0x1c, 0x19, 0x38, 0x1c, 0x19, 0x39, 0x18, 0x18, 0x18, 0x19, 0x38, 0x3d, 0x39, 0x19, 0x1c, 0x38]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x1d1d1d181818, 0x3c3c3c181818, 0x1d1d1d191919]
def goalM : Nat := goal_429 &&& dom_429
def NN : Nat → Nat
  | 4 => 11
  | 5 => 18
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe58300fec0bce9517bbb6776683eba8e5c9ec93945b2f513434d3fe0342bb7a207b7e170079b6bb8054252f0
  | 5, 0 => 0xba69081babe23f427b5c3649787c30b66e2606aa6bc051775c9ec9395c2401d457c81b1e4b0ef5433c3812a33471c6d3205aab261ea5706017ba8d690ce08bcb09ac7e24096bb4eb
  | 6, 0 => 0xa697fb9f321f8fbb205aab26
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x818614835864838c448b8e14838c1472840450c41471841471c414834e64838a14
  | 5, 0 => 0x839aa32c1ca485410728080828614041c60a4a0e69960e6282b072d415941ca4aca0f719412838c90735415941461a820e69924e5082b2839065
  | 5, 1 => 0xe508292838c15
  | 6, 0 => 0x2507292507282a0941c64
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00000000000003000300030003000c000c0000000000300000003000000088008800cc00cc022002200220022008800880000000002200000022000000800080008000800110011001100110040004000400040003000300330033000c000c000c000c0000033000000330000000000cc00cc00000000030003000
  | 1 => 0x3300330000000000cc008000cc008003300000033000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x20000c0400032016ee1a3d4f921f4b4898003094200c84030000e430003d01dd95fb39ad77ccef8b0b1273488798cd0200004400081010200008410002401850081282400c84274f4ed8cb7786730c9c143096240c866ecfff9ed7bfe6f7488f2e15836f05a5f3fffc6f3fff0bfa7457eca2b5d723aca88689416086425
  | 1 => 0xc5d409aea5146e2a1c0207a19003e90830000e430003d01
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9c24de5030ea9306901278548727ccb42000f0210a4e194a4048e1100c171057bfbbfefefdfeefe74657c92cdbf1cec6082f9218b6e1959d194f209267451308003c08429386538b9a836d3240e3110024008804018027bffe1fbdeb63cd6b7f6c3d5bc6c19a400004010842208a18f6c069e3411a2a2004801100803004
  | 1 => 0x13849fcb0e5f72eaffffffffffffffffffffeffbdef77dd7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x4c102142062840850808610204206084081080800040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
  | 4 => 21
  | 5 => 33
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc3b914caba69081bb5841582a697fb9fa106c1f895c4c390931ddc447e24ea086e2606aa6bc05177586e72ad51e26ca22f7c3364205aab261f0dacce1aefe1391ac9717f1644c7ca139de07e0ce08bcb0c8ef88d
  | 5, 0 => 0xf08bd74ac8015937b5a76d73b13c8ee2a697fb9fa5ee213a9b19ea3d9333e253931ddc448fa905648aceb9028370d4647e24ea086bc0f5d762627f725dd4c64456efc44052e49acf495eae4f472cb6513779df5b321f8fbb2f7c33642f6a1cfa2ccff55d24cc935823de7d112190a83121573ab61fb0d0c11b83fd0b0ecad73003efcef7
  | 6, 0 => 0x2190a831
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb5215ca9975860b55155
  | 5, 0 => 0x1410237913443919103004159b0137107
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_211 roots_211 4 s ws hint
  | 1 => checkCutEntry dom_376 roots_376 5 s ws hint
  | 2 => checkCutEntry dom_413 roots_413 6 s ws hint
  | 3 => checkCutEntry dom_419 roots_419 5 s ws hint
  | 4 => checkCutEntry dom_428 roots_428 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_429 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_211 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_376 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_413 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_419 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_428 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_429 == dom_429) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_429 goalM u ys) : RunD dom_429 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_429 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 0 = true)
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
def RootG (s : Nat) := ((roots_429.map (· &&& dom_429)).sublists.all
  (rootCheck dom_429 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_429 roots_429 goal_429 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_429

theorem low_429 : Lower dom_429 roots_429 goal_429 7 := S_429.noCircuit

def dom_439 : Nat := 0x3333000033330000
def goal_439 : Nat := 0x2323000013130000
def roots_439 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_439 : Lower dom_439 roots_439 goal_439 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 17, 21)] (by decide +kernel) (by decide +kernel) low_388

def dom_446 : Nat := 0x33333333
def goal_446 : Nat := 0x13130033
def roots_446 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_446 : Lower dom_446 roots_446 goal_446 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 20, 21)] (by decide +kernel) (by decide +kernel) low_224

def dom_448 : Nat := 0x3333333300000000
def goal_448 : Nat := 0x2323203300000000
def roots_448 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_448 : Lower dom_448 roots_448 goal_448 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 44, 45)] (by decide +kernel) (by decide +kernel) low_56

def dom_449 : Nat := 0x3333333300000000
def goal_449 : Nat := 0x2323203300000000
def roots_449 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_449
def pairsG : List (Nat × Nat) := [(41, 57), (44, 45), (52, 53), (40, 56), (60, 61), (41, 45), (60, 56), (52, 36), (44, 36), (41, 33), (40, 32), (52, 48), (41, 61), (40, 57), (44, 61), (52, 61), (40, 45), (41, 49), (44, 56), (52, 56), (60, 45), (40, 48), (44, 37), (52, 37), (40, 33), (60, 53), (41, 56), (52, 49), (41, 37), (40, 36), (60, 57), (60, 36), (52, 32), (44, 32), (41, 32), (60, 48), (40, 61), (40, 49), (41, 53), (52, 45), (44, 53), (40, 37), (44, 57), (52, 57), (44, 33), (52, 33), (41, 48), (60, 37), (60, 49), (44, 48), (41, 36), (60, 32), (40, 53), (44, 49), (60, 33)]
def r1sG : List Nat := [0x29, 0x2c, 0x34, 0x28, 0x3c, 0x29, 0x3c, 0x34, 0x2c, 0x29, 0x28, 0x34, 0x29, 0x28, 0x2c, 0x34, 0x28, 0x29, 0x2c, 0x34, 0x3c, 0x28, 0x2c, 0x34, 0x28, 0x3c, 0x29, 0x34, 0x29, 0x28, 0x3c, 0x3c, 0x34, 0x2c, 0x29, 0x3c, 0x28, 0x28, 0x29, 0x34, 0x2c, 0x28, 0x2c, 0x34, 0x2c, 0x34, 0x29, 0x3c, 0x3c, 0x2c, 0x29, 0x3c, 0x28, 0x2c, 0x3c]
def r2sG : List Nat := [0x39, 0x2d, 0x35, 0x38, 0x3d, 0x2d, 0x38, 0x24, 0x24, 0x21, 0x20, 0x30, 0x3d, 0x39, 0x3d, 0x3d, 0x2d, 0x31, 0x38, 0x38, 0x2d, 0x30, 0x25, 0x25, 0x21, 0x35, 0x38, 0x31, 0x25, 0x24, 0x39, 0x24, 0x20, 0x20, 0x20, 0x30, 0x3d, 0x31, 0x35, 0x2d, 0x35, 0x25, 0x39, 0x39, 0x21, 0x21, 0x30, 0x25, 0x31, 0x30, 0x24, 0x20, 0x35, 0x31, 0x21]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x282828202020, 0x292929202020, 0x2c2c2c202020]
def goalM : Nat := goal_449 &&& dom_449
def NN : Nat → Nat
  | 3 => 2
  | 4 => 39
  | 5 => 34
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x261eb0d512829630
  | 4, 0 => 0xfe9c48faf8b57495f745ff0fec065128ea881ff8e0c70ca9e00e82dcde9051accd2af204cb1d6866c4410660c3c3bcfab8493814a9098ee09d7ca3629d11c0949943e97997a5dbc68d7cce5d8bae0d7a7377d48869a353486780063c63f29ee060068a4d5dab84fc5643724f560738a34cb3718a4b35405a4b2323cf4a0f6a573ccf83003893ea9f30d7b4b4243bec80190a720c18441e340c29658d
  | 5, 0 => 0xf33e3018f33c4673daa29e0ed9246cded3b2cde0ceaacfc2cd2c9e92c958191abd604aceb26009e08eb9e2cd82c214817e6c18ce7c188d127020bec66eb777a3694e2dcb5c8f147f5824ff365466521151b2e97e50974633486e83c545bb1b32311d19942fbb44372e97a5272b6bcfe623c375eb2184add11f74019a1dee45cb075bcd5e05dd9c2e
  | 6, 0 => 0x6d0865b4404f366434576818
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3dc31eea63
  | 4, 0 => 0xcd5854cd5ea4f720a4cde0a4dd60b4cc0c34cd4c54f65ea4dd60a4f41624cd5a64f41424d660b4e66a64d660a4cd6094
  | 4, 1 => 0xaa8a24dd66b4cd60c4f65654ac0c24f6545482c414f66064828414cd6084cc1614b560a4cc1414caca34f720b4ca8a34
  | 4, 2 => 0xcc1404cd6074f6609482c624aaca24f726b4828624
  | 5, 0 => 0xf66705ae6b482d41582c49ccd60a5cd6905282b05093b9ac16b9ac1625cd6305a83d982d3358284b9aca0b507b305266b050d73382c6b9acd655
  | 5, 1 => 0x660b1a0335595399acd6a0cc1434066aa2a66b072d7358394a0cd6064cd60b2ae6b05156b382c4b9ac1ab5cd60d52fb3582973582c8bccd60b5
  | 5, 2 => 0x338ac14b9acdab5
  | 6, 0 => 0x66b382d419ac1680cd60a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c00000000003030000000000000c000c000000000023232323000000008888888800000001111111100000000444444000000000111110100000000044404440000000010101010000000000c0c0c0c0000000010101010000000000cc00cc000000000003333000000000000cc0000000000000003300000000
  | 1 => 0x3333330000000000ccccc8c800000003333303000000000ccccc00000000003333003300000000cccc000000000003330333000000000ccc0cc0000000003330000000000000cc00cc0000000003300000000000000c8c8c8c800000003232000000000000c800c80000000003030303000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd77b1795b993ad26a2272a6223535ca85612a20a91442743523362908808828042443eefeefaff7b77bddfddf5fef6ef6bbd8bcadcc9d6f77f77d7fbdbbdaef62f2b732758a213a1a919b149002302121240800510211111108d95dd8d59ddcadb2bbb1ab3bb9580000000000000
  | 1 => 0x1ffffffffffffff7fee7ef6f6dfbebbd8bcadcc9d6d77b1795b993ad26a2272a6223524d444e54c446a7fffffffffffffffffffffffffff26a2272a622353febbf7bbbbbbdc98008c2100050dffb9fbdbdb7ef26a2272a6223537eaa76b2b29b9ebbd8bcadcc9d6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2003a00423a06c40054008034050000480008e8197bffff5ffffe7fe37fe0b7a7e46e39003e90b037201200402160424064008a42c09c808000148180390100002800006035be17a69717248a400f042c0c48ffe6df77c41f0932ca1ec7441e8800040000880114cb207b1c00780
  | 1 => 0xcd37e138ffe1ffbfffc7ffffdffb7cff8fefff9ff669bf09c7ff0fffffdffffbbff759a6bc27177c2e948fd0f6ddf1ff201ba08c3be0fe4035411833c17400648220ef83d800c10440cf059eb7fe1f7a7e76ec435c1280bc054006482008f8199483d0b2d1d1b6
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8d102491000e1020a1020a100081000610206100041020210202100000020000100000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  | 4 => 27
  | 5 => 31
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf7f871a6f63d2fcbf3c6cd0fe46754aedee36691daa29e0ed9246cdeceaacfc2cd2c9e92c73a39d6c6ca45a290cda8208e1a34b98c9c0389623b409b571af21b51b2e97e4fa68c4145bb1b32404f36643457681833cb5e502b6bcfe6266d78d51f74019a0a941746052a8029
  | 5, 0 => 0xff35fe64f7f871a6f635ced1f4efd8f8f3c6cd0fed654bd3e6499bf3d5ef4d68c8587623be3f5e8eb19de98a91c557cb7f92a2817aaf45ef76c901876dd4d8936d0865b46110976854d15c405134bcc244334f01404f36643457681829e6141729891bb122047d5c21b2cea2207ffc5f1698ed9108ddf80403d62b47
  | 6, 0 => 0x91c557cb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x51ca7638036311b0924cd3c19
  | 5, 0 => 0x1010000000000100000002010000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 1 => checkCutEntry dom_428 roots_428 4 s ws hint
  | 2 => checkCutEntry dom_448 roots_448 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_449 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_428 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_448 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_449 goalM u ys) : RunD dom_449 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_449 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 39 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 39 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 34 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 34 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_449.map (· &&& dom_449)).sublists.all
  (rootCheck dom_449 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_449 roots_449 goal_449 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_449

theorem low_449 : Lower dom_449 roots_449 goal_449 7 := S_449.noCircuit

def dom_450 : Nat := 0x3333333333333333
def goal_450 : Nat := 0x2323203313130033
def roots_450 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_450
def pairsG : List (Nat × Nat) := [(29, 61), (21, 53), (41, 57), (12, 28), (44, 45), (52, 53), (9, 25), (13, 45), (8, 24), (40, 56), (60, 61), (41, 45), (29, 25), (9, 1), (52, 20), (60, 56), (21, 17), (52, 36), (44, 36), (60, 28), (13, 5), (12, 4), (21, 5), (41, 33), (29, 28), (8, 0), (40, 32), (52, 48), (21, 20), (13, 61), (9, 45), (21, 61), (41, 61), (8, 25), (40, 57), (12, 45), (8, 56), (9, 57), (44, 61), (8, 28), (52, 61), (40, 45), (12, 20), (13, 25), (9, 5), (21, 25), (8, 4), (41, 49), (12, 24), (44, 56), (29, 57), (52, 56), (60, 45), (9, 33), (29, 53), (9, 24), (21, 49), (41, 25), (8, 16), (40, 48), (44, 28), (12, 5), (44, 37), (12, 36), (52, 28), (52, 37), (40, 24), (40, 33), (29, 45), (60, 53), (41, 56), (52, 49), (13, 37), (13, 28), (21, 37), (21, 28), (8, 1), (41, 37), (8, 32), (40, 36), (9, 17), (60, 57), (9, 0), (21, 16), (60, 24), (60, 20), (60, 36), (29, 17), (52, 32), (21, 4), (12, 0), (44, 32), (13, 4), (29, 5), (52, 4), (13, 1), (44, 4), (21, 1), (41, 1), (41, 32), (40, 0), (29, 24), (52, 16), (60, 48), (29, 20), (8, 57), (40, 61), (9, 61), (12, 61), (8, 45), (12, 56), (13, 57), (9, 37), (9, 28), (8, 17), (40, 49), (21, 57), (41, 53), (8, 48), (12, 37), (40, 25), (52, 45), (13, 53), (9, 56), (8, 20), (21, 45), (44, 53), (8, 33)]
def r1sG : List Nat := [0x1d, 0x15, 0x29, 0xc, 0x2c, 0x34, 0x9, 0xd, 0x8, 0x28, 0x3c, 0x29, 0x1d, 0x9, 0x34, 0x3c, 0x15, 0x34, 0x2c, 0x3c, 0xd, 0xc, 0x15, 0x29, 0x1d, 0x8, 0x28, 0x34, 0x15, 0xd, 0x9, 0x15, 0x29, 0x8, 0x28, 0xc, 0x8, 0x9, 0x2c, 0x8, 0x34, 0x28, 0xc, 0xd, 0x9, 0x15, 0x8, 0x29, 0xc, 0x2c, 0x1d, 0x34, 0x3c, 0x9, 0x1d, 0x9, 0x15, 0x29, 0x8, 0x28, 0x2c, 0xc, 0x2c, 0xc, 0x34, 0x34, 0x28, 0x28, 0x1d, 0x3c, 0x29, 0x34, 0xd, 0xd, 0x15, 0x15, 0x8, 0x29, 0x8, 0x28, 0x9, 0x3c, 0x9, 0x15, 0x3c, 0x3c, 0x3c, 0x1d, 0x34, 0x15, 0xc, 0x2c, 0xd, 0x1d, 0x34, 0xd, 0x2c, 0x15, 0x29, 0x29, 0x28, 0x1d, 0x34, 0x3c, 0x1d, 0x8, 0x28, 0x9, 0xc, 0x8, 0xc, 0xd, 0x9, 0x9, 0x8, 0x28, 0x15, 0x29, 0x8, 0xc, 0x28, 0x34, 0xd, 0x9, 0x8, 0x15, 0x2c, 0x8]
def r2sG : List Nat := [0x3d, 0x35, 0x39, 0x1c, 0x2d, 0x35, 0x19, 0x2d, 0x18, 0x38, 0x3d, 0x2d, 0x19, 0x1, 0x14, 0x38, 0x11, 0x24, 0x24, 0x1c, 0x5, 0x4, 0x5, 0x21, 0x1c, 0x0, 0x20, 0x30, 0x14, 0x3d, 0x2d, 0x3d, 0x3d, 0x19, 0x39, 0x2d, 0x38, 0x39, 0x3d, 0x1c, 0x3d, 0x2d, 0x14, 0x19, 0x5, 0x19, 0x4, 0x31, 0x18, 0x38, 0x39, 0x38, 0x2d, 0x21, 0x35, 0x18, 0x31, 0x19, 0x10, 0x30, 0x1c, 0x5, 0x25, 0x24, 0x1c, 0x25, 0x18, 0x21, 0x2d, 0x35, 0x38, 0x31, 0x25, 0x1c, 0x25, 0x1c, 0x1, 0x25, 0x20, 0x24, 0x11, 0x39, 0x0, 0x10, 0x18, 0x14, 0x24, 0x11, 0x20, 0x4, 0x0, 0x20, 0x4, 0x5, 0x4, 0x1, 0x4, 0x1, 0x1, 0x20, 0x0, 0x18, 0x10, 0x30, 0x14, 0x39, 0x3d, 0x3d, 0x3d, 0x2d, 0x38, 0x39, 0x25, 0x1c, 0x11, 0x31, 0x39, 0x35, 0x30, 0x25, 0x19, 0x2d, 0x35, 0x38, 0x14, 0x2d, 0x35, 0x21]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x80808000000, 0x90909000000, 0xc0c0c000000]
def goalM : Nat := goal_450 &&& dom_450
def NN : Nat → Nat
  | 5 => 20
  | 6 => 36
  | 7 => 34
  | 8 => 9
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5c4cd63d08de461c07025bdab1512b2a364c3588f68e059880fb7cf55c7646f553b5110550ad3b351cafb0640cc3f69406d8eb13e7460593c0e069e2b127ba627c31cda27301a7f054cafb601bfacd8
  | 6, 0 => 0xfaa4ff3ad5403d63c26e32b6a1af63c78d9baa588d7ea37a8adb1215753f09b55f9562395eee99cc5b5376bd57395e095421a0ce516a65464c3ec78c47ce016f46c6b10e465be7e842cf7a7a4270c9c240cb06213ed3111133ad81e72b7c76642249cecd21b1fad31ee1a9111e82f8591db5916a10dd70ff0d813a860a5ef6bd0a105bd409bee77804d972d203ef1f7e
  | 7, 0 => 0xfde5870af6b9c127ea6d8ebdd5faf238d21a5b9ec7d0788ec68f959ec4440b20c1ca31ebc047a1b7bba8f595b8651bf4acf1070aa05639b790eadd1d8e58c91a8b84ec7a7c198fe077e3282067f9105856955d3e472a00a44441741443e2c35c3e0a75e934d6177a33054d3b2f78dfcd2ce410e52957a3770ef334200e5b60260b8b0e640569d20e
  | 8, 0 => 0xc2a4578bb479dde1b0ed70738cff9f0a788d0285782e51cd6921a5eb433ec29130ead967
  | 9, 0 => 0x653667d8
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | 9 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0x8943ce095d71424055c91840161509100584e1840162717489550910201622461445709185015c509080589755139544c9144589c6913962717387589c5ce216271748a5
  | 5, 1 => 0x5091440162711385585c24601615132445
  | 6, 0 => 0x89c5d438b602250910258943851036022714242589b50e14468a150e34468975542446717554240689438d102601d71438058a171b509689c50e3426017509100589f714385602271744e55d438c1006
  | 6, 1 => 0x5d4384040689c6d424565d4384080689f5d550e689750f38468a0717509689d71438d6014385100589750e2c4689c61750e689c5d43ce6714385100689c65750e6897594244602285424450217142405
  | 6, 2 => 0x717509100602271740e501c509140589438d1446
  | 7, 0 => 0x225d4384098089750e10360226d750e11a271b5d43847000894385114001c50e14050227dc5d4398089c50e1446022717594258002285c509589c5d650e31c08a171438c602271b50e15808a171438d602271755425a271755438c7
  | 7, 1 => 0x89c5d550e35c089750e344602279c5d43980897594384689c5d438d11c0022854384502271b5d4258002250e102589c6d750e31e2717594384700089c50e0940897554384689c5d550e11c089c50e34560005d4384014071750e1006
  | 7, 2 => 0x89d714394001c5d42405
  | 8, 0 => 0x89c5d438d689c5d650e602285c50e589c5d550e60225d4384501c5d4380589c5d4384689c6d750e60227143855
  | 9, 0 => 0x2271750e5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888cccc0000ccce22222222222222288888888000000022220000222200008800cccc8800ccce02020002020000044444444444444443031333030313330c0c4c4c0c0ccccc30303030303030300cc00cc00cc00cc0003333000033330000cccc000000000003300000033000000888800008888000000033333333
  | 1 => 0xcccc8888cccc0003333220033332200cccc00cccccc00cf333000033330000cccc000000000003330332033303300cc88cc0088880003322222233000000cc00cc00cc00cc03300330000000000cc000000cc000003030303030303030c0c0c0c000000003030300030300000c0c08080c0c00003030200030302000
  | 2 => 0x3333333300000000cccccc00cccccc03333330033330000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xddeffe1d9c05f34cfea3deff66b42bdc2c33892eb28d2f5003e4b821f1d138c70020000c0000204002008001008008042010012222880c100144200091411003ddefff3dbc85f35cfee7deff67b43bdd2010012222880c100144200091411003d3cc76d14d72d0affc1b47de0e2ec738d9ef7e1d0c05f04cfea3d6ff46a42b5cddeffe1d9c05f34cfea3deff66b42bdc996f2e1c0005f04c0ea0d2b746802b442210004243080c830108210098434022ddeffe1d9c05f34cfea3deff66b42bdc4128041d0800a04c5a02824504840a14ddeffe1d9c05f34cfea3deff66b42bdc0c23880c9005234002a09821609028c4bcd7fb22b68d5f10a5e57cbaf37131cb
  | 1 => 0x223001ee63fa2cf3035ca10199cbdc272e3389eef3ff2ff303fcb921f9dbfce7221001e263fa0cb3015c2100994bd423221001e263fa0cb3015c2100994bd423020000c0417200a300180100080ac420ffffffffffffffffffffffffffffffff613805bf2afaac7c5b56a24595cd9e17002001ac20f220700254800101889c05ddefffbdbcf7f37cfef7deff67bcbfdd4128049d0872a06c5a128245048c8e14000001a020f2003000540000010894016690d1e3fffa0fb3f15f2d48b97fd4bb420000c1497200a3501a0140080ec430621001e36bfa0cb3515e2140994fd433221001e263fa0cb3015c2100994bd423261081e2f3fa0fb3015c2900b95bd4a3
  | 2 => 0x432804dd4972a0ef5a1a83450c8ece34ffffffffffffffffffffffffffffffff633805ff6bfaacff5b5ea3459dcfde37
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe6b9be1fff46f5bae174d36de6f62cb7e7bdbe06a08335ba6374bb6fe0d13cf7e6b9be00000225ba4174836de0800cb7453c9e00008300a00344a967a0011467a391be1fff46f51ae2347b6fe6f63cd566203c000000003000500349e0000cb3184241f95f7cca459c8b44901f2ec30889ddc2ffffdff5ceefaff8360ef7b344895cc2ffffdfd0ccafaff8360ef7b344895cc2fe8d9f50cc0fafa8360e81b344d4ed01dfffedf5aaed60d4001ef76022a281201fff44f51ae030520846f62890a28120080940e51ac03002084486089022002000000000100010020840000890a2812006a000351a6030120840d0289011060177f6bd1a0536817c8213797148
  | 1 => 0xffffffe000bb2fff5fffaffff989dfff7f7effe000bb0af51fdfaffff909dfffddffdfffffffffefffeffdf7bffff76f5d7edfe000bb0ae51fcfadf7b909d76f4c78de80000200e0094e8175a80086277fb3ff2000322f7752df2ffff108dfff6f3cfe00008300f0035eab7fe0019ef7efbbfe2000122fff53ffabffe1889fff2b12fe2000120a55129f2bffe1089fdd2a10fe0000020050001e037de0008e950912de2000120a45128f29f7a108974d76a33d017260af33f05057c9f17e4cbb66a13c000040a532c0500349e0060cb376223d0000200a31105007c9f1084cbb76a33d0000202f33505007c9f1084cbb76223d0000200a31105007c9f1084cbb
  | 2 => 0xeef9fe880942e5fac97e837dec868eb77f7effe000bb0af51fdfaffff909dfff7f7effe000bb0af51fdfaffff909dfff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x10840000000841c000000420c000000210500000010820000000840c00000042040000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x5083800000284140000014208000000a1030000005081000000284040000014200000000910500000040840000002041400000102040000008100000000308100000018404000000c2000000004102
  | 2 => 0x808180000038420000001c20e000000e106000000708280000038410000001c206000000e102000000708080000038400000001a210000000d1030000006084000000304140000018204000000a108
  | 3 => 0x4688180000230420000011820a000008c1030000046081000002304040000118200000004c1070000026081000001304040000092204000004910100000248800000012040800000902020000012103
  | 4 => 0x14011028000a00880c0005004404000188c2020000c06101000060208080003004404000088c202000042610100002124808000109040400000d0103000004808180000234420000011a20e000008d105
  | 5 => 0x1c011028000e00880c0007004404000304920200014461010000a1308080005092404000284920100014241010000a03880c0005018404000280820200014031010000a01880400050084040002802208
  | 6 => 0x24051018001200880c0008092402000400a2020001c469018000e124808000709240200038482020001c051040000e0288140007014404000380a2010001c041010000e01880800070084040003802208
  | 7 => 0x1220210100090038820004680441000234022030011824901000500348200028014404001400a201000a00490280049020808000b11a406000540e20300028689018001423480c000911a406000480e203
  | 8 => 0x22806101800d502880c006a1224060035011203001a804101800d1028820006801440400340082000012a071018009503080c004a1a2406002500e203001222610100091030808004880c4040024406201
  | 9 => 0x460d5020c0e3006814606d9028123034c22a07181a6015038c0d3007004606950180e3024a80c011811500a038c08a8050046041a234023030c11a091818011423480c008a01c406004500d203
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 35 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 35 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 35 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 35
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
  | 4 => 2
  | 5 => 74
  | 6 => 490
  | 7 => 251
  | 8 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xacf3ee9e0d84ce36
  | 5, 0 => 0xb14314fcacf1070aa718a949a0f4aef29dec7a4f9b4c82689aac84299591efd4953071b593c20e9c8edcccfa8b84ec7a742129647075b1096f4e339d6737e15b66c0dd24653667d86060dc3860022b8053cbacbd513ee7a750df79e850907b6d490bfad24736ea7745a0ae9d4441741443e2c35c437394f23ed311113ea21b4e3e3a62023de84cfa3c79769b3a7fad7a38903ca436efdd42368344113017adbb2fdfac4e2f78dfcd2f77af7c2eb3b4fe2e5504462b7c766424a81cff24340bac232ca964228d8d8421da713621bfc93920f745fe1b5d1a511aaf1b3518300d7f17d15cc712a75a5810dd70ff0c7babe10c74d12f02b00dc8025fb02501c08ed4
  | 5, 1 => 0xfde5870af6b9c127e896d810e624f1b5c90e91dec5122875c4440b20c047a1b7b9e4b2ddb1bb8dc8
  | 6, 0 => 0x122c2687119aa4a31147a3e5113c21b71135381f1116768010e8f32d1092cfb31092475210341efb0fdacc880fbe106d0f95a38f0f8b17c00f4114950eefe14a0ee287410ed4e4720ea9e4e30e692e8c0e4b342b0e2d19890d38ceb60cf527270ce438740cbbd2de0c9b95ca0c650ced0c5825150bd083430b6453460b0a0d470ac05f1b0a0a9cd009a4ab3109844875094eef6a08b32f4d089bd1ef08777f390847f236073833cd06b69e3f06a3336405ad69bd056dd09e050f1fe604e53d51049cbf2104868c9903fc830603fa3441033b41640307d4e802a7520e02714a8b0248a1560231751e01d2c46601d0c51d0195e53b0177414f00ec6a28005b5bd0
  | 6, 1 => 0x272912cd25bbc8ca25ac5da425a317f4256c3388255b3a0e251240ee250d82d02406f0ab23b0263c232ff032231235b122bd782c21eb1e1521534a1b2096ae6e208f69632056e73a20555e162021a2ef2020f11d200b7cab1ff5542b1f8b2de01f271df01f11461c1eafa9551e5595b21e48fa021df6e4fa1dd164391dcf86501d61377d1d1fc3c61cd01c321cc1130e1c912b2d1c8911a11c880e9b1c782fed1c2114cf1bce19e61ba8d07b1b6cb1881b5d1a51182837d1181a09cd17bbe0f9170c809616de645816baee901667d54b162990ae15dbf44f15538b3d153bddfb15369f4214f4da85145922a113f1d0111387812912f5fb5812f33d6d124c7d47
  | 6, 2 => 0x4150840c40f1f83f408ed18b3fc98de63f03a1523e46fdb23e408a703e0dd7ab3dce3e8c3cb983e73cae3e243c64e1a83bd2f1083b801f053b07bffc3a5ff3d639f65329390efd9138c4e09438b1d4bb38a8fe213868db9b368095103621e4583608cbf435b560253545f85d34edaf9d34d6177a3457865833abf8c333783d9c33641de032b9f94f326104e63115b32f310a836a30ead9673068c067301cfa45301610c62f67b4772eff6b282de2902e2dd851c72dbd67fb2d75a4bc2cb60edd2c89a3582c575e252c3948b32be0e5702bac26b72baa31592b7ed27e2b7e2d3c2af063052ab5803b296ca59d288d39ef28656f4e27b4535027afbd4e27546866
  | 6, 3 => 0x59efeb3c595dcf5f593ccdc158f7494a58add89e588d557b5888f59057a51019577cf5a65760398b57465f61574216ff573df85156e33db356b74a1256848cfb55f1909955ddadd454a275ab54a05678548661925457e1535441a5c053fa4e33538b2275526bc14f516110965123367651025fde50df79e850a5caf85019b7994ff2ad7d4fba926e4fa482f14f6591ec4f4e453b4e47719d4e0a97704d0a418b4c9490604b9eac244ae8de084a19cf4549bb1e8d49a811d3498becb048cb8ba948a8c2aa482b45f946eedbc4468633ff46311eac45fd373045d317b145cfd489457466f944099ede439799af433ec2914243671b4224312941e4b66341d05fc5
  | 6, 4 => 0x7738cc58764fba0e75dd17a674b91d227456111d73d0a69c72e4caff72aac89a729535bd72368505715e81e971254e82711ba7746f23f42b6ef691846ee102fe6ed843656dec2ca96d69e5cf6cb46a0c6c0aab466be3f0286babfa8e6b2c38376adfe9d76a69113f698d47336921a5eb6888f6dc673718cc6711cf2a66e1bd2266b36f3a65ac714065941c5d654da2a1653667d865167ccb64c593d564a95846648c8d73643df12463c33ded62867cf9625967fb619e0c4a6192fcea6186961a613f5b9260ff767060984d98604187bb5f5e0a175f3174415e3f78b55e0385e25dcca1765db052de5d5391525cd9a9d95c9703a35c5649a85b3371f95a36b5d3
  | 6, 5 => 0x9c8e94219b9d3f729b4ae5739b0e97c098c55f94988e251f97be780595c536a294f7719194e424a6948c19af942d68f793dda44c9384ea1d922c566e91ca25c8919d3baf8fdd63948ed77b7e8d1690178cff9f0a8c5abc218c53dce88b8efbde8b3d7a7e8af7ab898ab7d4a18a047f3289c17e8489a5ce7a899344a5897288e3876d61f28594a3118425085e83ff1a12836a0b7983053ddc826e9bf58241554382335c1d822ede1282042b4a8157459d813cb4987fed9fb27d5789437c8fd8bb7c68dc7b7c1c521d7c198fe07c05fd007be4e3057af0fa4d7a450fab7a09b91f79d9810f79a92cdd78f2e4c978ef3f79788d028578527a86782e51cd77847768
  | 6, 6 => 0xd4ba3e3cd102cb96d0e4bf6bd0db2249cef8129acec2f2ebce2d033ecd7bc5d5cd742974c9a57ac7c8d7a820c39a30bbc2a4578bc240d00fc1ea0bffc1d2f6d1c047a1b7bfaef2a8be0b409fbdee0741bdc36daebc09d1e4b97a64ebb86b72a7b7c9650db67a6c83b626c2e9b5b7f731b52dd880b4d8ae86b479dde1b46f093eb3b018f3b37afcf9b37ad4a8b3059859b2d57375b25e6ddab1f3f670b0ed7073b0dc451db043960eb02845a4afb3af8aae82aaa7ae716b64ae5807fcad409e57acf1070aaba98faba4e5e5c5a40c3fe8a26b46eea1edb521a0bce90aa02f7e99a008e59f9fd5389a9fb234ab9f9677639f13dd289dcecd2d9cd1aaf79ccd8526
  | 6, 7 => 0xff772aa7ff343c92fde5870afd3baca5fcc1f08dfbdcfa7dfa9f241afa3f9aaafa0c502bf84fe37af84b64c4f724934ef64e1084f62c0a96f5e2841bf5d06147f297ccc9f122b776ee9b6360ed7903f1ec0d4252ebdda1e5e810d8e9e5f86c53e570f64be46fae44e43b5a18e430bd3fe2d56fe9e23bf65ce2013714de420fc1de00eed6dddf9d47ddad80e3dd4fc351dcf6714cdb44c8b3dae6c016da45a658d5a9b448d4cf29a7
  | 7, 0 => 0x2fa6a07b2f9824cb2eeccc6e2e2278742d3836de2c9b71eb2ae9efc32a3149d12a0c73222962e93a28384c9b2581a054256e45e7251a2e0024fe151c2329fa6322f5885f226f235f2100ebab202c3c241eb71bda1d3015511cbf76191be1f9781b8e04da1a81b71a195f74301957d9d6193308ab1886e88918558c0a172a91d01717584a16efb456145db8a31450d9ba1444a9b5124c7d47121598db1201c27a11e7cd94119f7c541135381f10b83c47104f97020d9783eb0bf45c850afefb0509c92919091b8bef09001826086f3c19081de5f407b25e6a0573aab805304ddc04c36f20044e667703b5e5e90205d3ff01fcf09001eba0760091c1890030e67c
  | 7, 1 => 0x58bee1c658b41099588db3be58446e8f575860645755de3e5636ac8654a275ab535cd48d523d81b0506ca3404fc4bec34e47719d4e2ffb6d4e0f42f04d41b2eb4c65983e4c1c455a4c076f6a4b29f2c94a751f1f4a19f4e549445596494068f647dcd74c4779459b473ecbde4691519545f44f8345e6331445a0ae9d45325ae34508b67344d0662e444e756c44265af944099ede438ca30642e5c3df429af5ec429514f9428713274149bbcb412fc6e5410e0e7040a3b3863de862883d6b66b03cfa3ba43bf7aa8e3be43ee63b287f753b0e8a8f3ab95878399ca66b393df5b33848117737c9d5d936c334983627e8cb33f9da02337a6745327c7d04327939dc
  | 7, 2 => 0x9fbd8aa89eafbb8f9dfc9f419cd1aaf79b78659c9852f4fe97c4fcd69775679497204d55928b072691af0a4290b5a53b90522e0e8f7c96298e9142a78cd8e3ec8c7e9ded8ab6b04b8a3d1f0a858bf50a856ec4e783b3fb71831faa8c81357f02802e4f707f346c797bdf91897b80e0d17ad1c2707a1ea62279bff56a7839cd7a776139f476b2c6f176ade485761bee367610a8cf758981c76fba6cfa6ed843656de619eb6cb46a0c6c7434ef6ab349886a0f53d06a00ee9669393e0e6921a5eb68c5b77068884d476877cb866711cf2a6682e662653667d864fbdfd9648c8d7361c1332d60f092d460d834c35f542ded5f3e9b105d490d725b9ff6d7595dcf5f
  | 7, 3 => 0xff343c92fdf10938fbdcfa7dfb534a36fad67edcf68c5e80f256cf10f18ea2a4f0f81934efc8dff8ecca6adeec719de3ebdda1e5ea8783a3e8865fd0e72101e6e4f948cde3cdf8a1dff51e1cdf41321cdc431513da226944d8b6a7a5d857ce59d614e71ed389dde9d1191397d0da2292d089c182caed0908c9f928a4c99fd69fc8ec71bfc7902569c6a98a84c5f6e68fc435fb28bfa8fee2bcc31c1bbb5360b3ba1d8ec7b7cc6ce5b67a6c83b60b817eb4d8ae86b4a21b1eb27f1410b0dc451daeea3562aeb2b205ab845ac9a7305970a70f0fe9a6e0c42ea5b49906a3a04b14a323d1d6a1944aaca02439fb
  | 8, 0 => 0xe8865fd0e335c3d3cc9e836fc50133acc2be4c71a323d1d6938a298176e6845d6888f6dc66c80b75653667d8390efd912f8f293226460bbe1acbddc71944d73e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x688
  | 5, 0 => 0x1d849577045f50380695987097779638820358696d969e06520186566f1d99934f969558147f95664f7c674f5f990b2c9598984f6d947d067a9a9c1477809b64
  | 5, 1 => 0x8e6e060658786b849d78
  | 6, 0 => 0x664a1a06714d271e1d2b1150811d491a81661e0c2b197e7b127934394b040b491a0f796518065701161225651b1a271b2e28500f45345489635869065b7e122e
  | 6, 1 => 0x460f2b194d06125d016a00051e2042367e1f0005085c02471d1f0c570c683479601e6a2b330c4523621a00040c6552492e49221620055316796279791e814a8f
  | 6, 2 => 0x7f2e2e486a795535341a06578090767f7b242e0646521b283e1202125651191e0d342b04461c1b045a0d19731e69494d595d812e5972652579473d791366794a
  | 6, 3 => 0x3474541e451e2d1b1960280c274d085d5364914d1a655d55048a06202507347f4d825d1a518b2e346560131e2b341e85830c1e530c0f535a626e1e4459066a4b
  | 6, 4 => 0x4c06795d7845201e53620842072754354e1a05741e1e2b0b1a0c2e293f224e1d2d4d1a8103468c61845965794619055226781e794d0f53334681080e65791a63
  | 6, 5 => 0x110847272e18467e6a051e2b1e1e2831763366653c5c6c3940341e53066279552b7f1f7d06127e0f165234792d8a1a1a6219703d812e265f598908422958302a
  | 6, 6 => 0x42653085d07000559121e1e2f53795c841e1379068248585d5e0834826b437806811e12532b803f841e1e06791b22828453055369421e1e4b53269241187562
  | 6, 7 => 0x81878e0427561e225f525d5979797904592079571e871d890665531a798d8159110c061a1e791e792722
  | 7, 0 => 0x437351b081a211b2101173d08222202052110211b1a373701050932351b35083a052b3b3700093708014235053a1532051b083e323a421b123b081013320105
  | 7, 1 => 0x150506003107080707012821001232051a010909080400280105153d22150507153b02000f091a1332270901312123151a100415013b1b280f050505171a1337
  | 7, 2 => 0x53232050013081b361b01130510320413001b3708211b0505021e2b1b1b28210501132104370012071a1e1b370101290036060c3503340409163105131a1501
  | 7, 3 => 0x1e011e05001b0202211e321e05321c1b12351b350532051b1b2128001b3101051b051b222115003235051a370604350613153b081a1b3d370a0005
  | 8, 0 => 0x5020202020102020502030101020201
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_228 roots_228 7 s ws hint
  | 2 => checkCutEntry dom_394 roots_394 8 s ws hint
  | 3 => checkCutEntry dom_395 roots_395 9 s ws hint
  | 4 => checkCutEntry dom_398 roots_398 6 s ws hint
  | 5 => checkCutEntry dom_429 roots_429 7 s ws hint
  | 6 => checkCutEntry dom_439 roots_439 5 s ws hint
  | 7 => checkCutEntry dom_446 roots_446 6 s ws hint
  | 8 => checkCutEntry dom_449 roots_449 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_450 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_394 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_395 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_398 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_429 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_439 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_446 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_449 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_450 == dom_450) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_450 goalM u ys) : RunD dom_450 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_450 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 36 → Z 6 i = true := (range_split z6_0 z6_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 34 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 34 → Z 7 i = true := (range_split z7_0 z7_24)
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
def RootG (s : Nat) := ((roots_450.map (· &&& dom_450)).sublists.all
  (rootCheck dom_450 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_450 roots_450 goal_450 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_450

theorem low_450 : Lower dom_450 roots_450 goal_450 10 := S_450.noCircuit

def dom_451 : Nat := 0xffffffffffffffff
def goal_451 : Nat := 0xafafa0b35f5f0033
def roots_451 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_451 : Lower dom_451 roots_451 goal_451 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_450

def target (x : Fin 6 → Bool) : Bool := (12659513769821405235 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [12, 4]⟩, ⟨.not, [13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_451.testBit r.val = true →
    roots_451.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_451.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_451, Avail mask256 roots_451 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_451 hfan 0 roots_451 roots_451 rfl hsup0
  set out := (execN C.gates roots_451).getD C.output 0
  have hout : out &&& dom_451 = goal_451 &&& dom_451 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_451.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_451 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_451 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_451).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_451)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_451).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_451 &&& mask256 = dom_451 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_451 = goal_451 &&& dom_451 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_451, hd63, hout]
  have hncT : ¬ IsConst dom_451 goal_451 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_451 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_451 roots_451 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_451, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_451 roots_451 0 roots_451 from rfl) hwsD
  have hL := low_451 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126752__k11_aux

theorem PEqualNP.Outside.V_meta_126752__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659513769821405235 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659513769821405235 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126752__k11_aux.upper, PEqualNP.Outside.V_meta_126752__k11_aux.lower⟩
