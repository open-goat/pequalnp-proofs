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
namespace PEqualNP.Outside.V_meta_126942__k11_aux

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

def dom_12 : Nat := 0x101010101010101
def goal_12 : Nat := 0x100010001010000
def roots_12 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_12
def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (0, 16), (8, 24), (48, 56), (48, 16), (0, 24), (8, 56), (32, 56), (0, 40), (48, 40), (8, 16), (32, 16), (48, 24), (0, 56), (32, 24)]
def r1sG : List Nat := [0x20, 0x8, 0x0, 0x8, 0x30, 0x30, 0x0, 0x8, 0x20, 0x0, 0x30, 0x8, 0x20, 0x30, 0x0, 0x20]
def r2sG : List Nat := [0x28, 0x28, 0x10, 0x18, 0x38, 0x10, 0x18, 0x38, 0x38, 0x28, 0x28, 0x10, 0x10, 0x18, 0x38, 0x18]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x303030101010]
def goalM : Nat := goal_12 &&& dom_12
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x90edfe5c6b68f5ef
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808080800000004040000040400020002000200020001000100010001
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb5312430088af775
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4793f9fce7db1824
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 57 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_12 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_12 goalM u ys) : RunD dom_12 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_12 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_12.map (· &&& dom_12)).sublists.all
  (rootCheck dom_12 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_12 roots_12 goal_12 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_12

theorem low_12 : Lower dom_12 roots_12 goal_12 4 := S_12.noCircuit

def dom_13 : Nat := 0x1111111111111111
def goal_13 : Nat := 0x1100110011011000
def roots_13 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_13 : Lower dom_13 roots_13 goal_13 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 8, 12)] (by decide +kernel) (by decide +kernel) low_12

def dom_34 : Nat := 0x11111111
def goal_34 : Nat := 0x11011000
def roots_34 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_34
def pairsG : List (Nat × Nat) := [(20, 28), (8, 12), (0, 16), (8, 24), (4, 12), (20, 16), (4, 28), (0, 24), (0, 12), (8, 28), (20, 24), (8, 16), (20, 12), (4, 16), (0, 28), (4, 24)]
def r1sG : List Nat := [0x14, 0x8, 0x0, 0x8, 0x4, 0x14, 0x4, 0x0, 0x0, 0x8, 0x14, 0x8, 0x14, 0x4, 0x0, 0x4]
def r2sG : List Nat := [0x1c, 0xc, 0x10, 0x18, 0xc, 0x10, 0x1c, 0x18, 0xc, 0x1c, 0x18, 0x10, 0xc, 0x10, 0x1c, 0x18]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x141414101010]
def goalM : Nat := goal_34 &&& dom_34
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x63f010e44947a2ab
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880004400440202020201010101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x14210a0ab4714b8e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xeeedd7db5353acac
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 29 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_34 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_34 goalM u ys) : RunD dom_34 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_34 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_34.map (· &&& dom_34)).sublists.all
  (rootCheck dom_34 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_34 roots_34 goal_34 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_34

theorem low_34 : Lower dom_34 roots_34 goal_34 4 := S_34.noCircuit

def dom_37 : Nat := 0x505050505050505
def goal_37 : Nat := 0x504010005050000
def roots_37 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_37 : Lower dom_37 roots_37 goal_37 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 40, 42)] (by decide +kernel) (by decide +kernel) low_12

def dom_62 : Nat := 0x505050500000000
def goal_62 : Nat := 0x504010000000000
def roots_62 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_62
def pairsG : List (Nat × Nat) := [(32, 40), (34, 50), (48, 56), (48, 50), (42, 58), (42, 40), (48, 58), (32, 56), (32, 50), (34, 58), (42, 50), (48, 40), (42, 56), (34, 40), (32, 58), (34, 56)]
def r1sG : List Nat := [0x20, 0x22, 0x30, 0x30, 0x2a, 0x2a, 0x30, 0x20, 0x20, 0x22, 0x2a, 0x30, 0x2a, 0x22, 0x20, 0x22]
def r2sG : List Nat := [0x28, 0x32, 0x38, 0x32, 0x3a, 0x28, 0x3a, 0x38, 0x32, 0x3a, 0x32, 0x28, 0x38, 0x28, 0x3a, 0x38]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2a2a2a282828]
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x825c4635406823ea
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000000000140014000000000202020200000000101010100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x84c1430b63249cd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7defaf5475ab8a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_62.map (· &&& dom_62)).sublists.all
  (rootCheck dom_62 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_62 roots_62 goal_62 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 4 := S_62.noCircuit

def dom_63 : Nat := 0x505050505050505
def goal_63 : Nat := 0x504010005050000
def roots_63 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_63
def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (2, 18), (34, 50), (0, 16), (8, 24), (48, 56), (48, 50), (10, 26), (42, 58), (48, 16), (42, 40), (0, 18), (2, 50), (8, 26), (48, 58), (0, 24), (8, 56), (32, 56), (32, 50), (10, 58), (0, 40), (2, 26), (34, 58), (34, 18), (10, 18), (42, 50), (48, 40), (8, 16), (10, 24), (42, 56), (32, 16), (48, 24), (2, 16), (48, 18), (42, 26), (10, 40), (34, 40), (32, 58), (8, 58), (0, 50), (0, 56), (0, 26), (2, 58), (10, 50), (48, 26), (10, 56), (2, 24), (34, 56), (32, 24), (34, 26), (2, 40), (32, 18), (8, 18), (42, 18), (42, 24), (34, 16), (10, 16), (0, 58), (32, 26), (2, 56), (8, 50), (34, 24), (42, 16)]
def r1sG : List Nat := [0x20, 0x8, 0x2, 0x22, 0x0, 0x8, 0x30, 0x30, 0xa, 0x2a, 0x30, 0x2a, 0x0, 0x2, 0x8, 0x30, 0x0, 0x8, 0x20, 0x20, 0xa, 0x0, 0x2, 0x22, 0x22, 0xa, 0x2a, 0x30, 0x8, 0xa, 0x2a, 0x20, 0x30, 0x2, 0x30, 0x2a, 0xa, 0x22, 0x20, 0x8, 0x0, 0x0, 0x0, 0x2, 0xa, 0x30, 0xa, 0x2, 0x22, 0x20, 0x22, 0x2, 0x20, 0x8, 0x2a, 0x2a, 0x22, 0xa, 0x0, 0x20, 0x2, 0x8, 0x22, 0x2a]
def r2sG : List Nat := [0x28, 0x28, 0x12, 0x32, 0x10, 0x18, 0x38, 0x32, 0x1a, 0x3a, 0x10, 0x28, 0x12, 0x32, 0x1a, 0x3a, 0x18, 0x38, 0x38, 0x32, 0x3a, 0x28, 0x1a, 0x3a, 0x12, 0x12, 0x32, 0x28, 0x10, 0x18, 0x38, 0x10, 0x18, 0x10, 0x12, 0x1a, 0x28, 0x28, 0x3a, 0x3a, 0x32, 0x38, 0x1a, 0x3a, 0x32, 0x1a, 0x38, 0x18, 0x38, 0x18, 0x1a, 0x28, 0x12, 0x12, 0x12, 0x18, 0x10, 0x10, 0x3a, 0x1a, 0x38, 0x32, 0x18, 0x10]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x303030101010, 0x2a2a2a282828]
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1d5f388d0d863f3a
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xb114ad04
  | 5, 0 => 0xb1a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x282828280000000505000005050000a000a000a000a0101010101010101002800280028002800050500000505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc9d7206dcd8c8ec900002005080084c0a2e0509876124b22d3cdd83a67d02b0c5d1faf6789edb4ddffffdffaf7ff7b3f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x34095bf04cbeaacbfff7ffcff7dff7fc5c8feef968f7cb632c743dcc07d8f38ca37011069708349c0008003008200803
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 6 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 6 0 = true)
def wireS (i : Nat) := if i < 6 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 6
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
  | 3 => 1
  | 4 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb0ca83e9
  | 4, 0 => 0xedc8c534e2f4c90bd800ff35d2fd553fa2d69ab987ff5445645bb4d61bd657a3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2
  | 4, 0 => 0x8102
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_12 roots_12 4 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 5 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
def RootG (s : Nat) := ((roots_63.map (· &&& dom_63)).sublists.all
  (rootCheck dom_63 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_63 roots_63 goal_63 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 6 := S_63.noCircuit

def dom_64 : Nat := 0x5555555555555555
def goal_64 : Nat := 0x5544110055451000
def roots_64 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_64 : Lower dom_64 roots_64 goal_64 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 8, 12)] (by decide +kernel) (by decide +kernel) low_63

def dom_92 : Nat := 0x50505050
def goal_92 : Nat := 0x50401000
def roots_92 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_92
def pairsG : List (Nat × Nat) := [(14, 30), (20, 28), (6, 22), (20, 22), (4, 12), (14, 12), (6, 30), (4, 28), (4, 22), (20, 30), (6, 12), (14, 22), (14, 28), (20, 12), (4, 30), (6, 28)]
def r1sG : List Nat := [0xe, 0x14, 0x6, 0x14, 0x4, 0xe, 0x6, 0x4, 0x4, 0x14, 0x6, 0xe, 0xe, 0x14, 0x4, 0x6]
def r2sG : List Nat := [0x1e, 0x1c, 0x16, 0x16, 0xc, 0xc, 0x1e, 0x1c, 0x16, 0x1e, 0xc, 0x16, 0x1c, 0xc, 0x1e, 0x1c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e0c0c0c]
def goalM : Nat := goal_92 &&& dom_92
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xafb3870c70442728
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000140014002020202010101010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x220a18219c65639a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbcff6f34b4db4b2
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_92 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_92 goalM u ys) : RunD dom_92 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_92 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_92.map (· &&& dom_92)).sublists.all
  (rootCheck dom_92 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_92 roots_92 goal_92 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_92

theorem low_92 : Lower dom_92 roots_92 goal_92 4 := S_92.noCircuit

def dom_96 : Nat := 0x5050505000000000
def goal_96 : Nat := 0x5040100000000000
def roots_96 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_96
def pairsG : List (Nat × Nat) := [(52, 60), (52, 54), (46, 62), (36, 44), (38, 54), (46, 44), (36, 60), (38, 62), (36, 54), (52, 62), (38, 44), (52, 44), (46, 54), (46, 60), (36, 62), (38, 60)]
def r1sG : List Nat := [0x34, 0x34, 0x2e, 0x24, 0x26, 0x2e, 0x24, 0x26, 0x24, 0x34, 0x26, 0x34, 0x2e, 0x2e, 0x24, 0x26]
def r2sG : List Nat := [0x3c, 0x36, 0x3e, 0x2c, 0x36, 0x2c, 0x3c, 0x3e, 0x36, 0x3e, 0x2c, 0x2c, 0x36, 0x3c, 0x3e, 0x3c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2e2e2e2c2c2c]
def goalM : Nat := goal_96 &&& dom_96
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xde67150fbecb5e9c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000000140014000000000020202020000000001010101000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa033024b4b44b4b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3d7eeed5396ac69
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_96 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_96 goalM u ys) : RunD dom_96 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_96 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_96.map (· &&& dom_96)).sublists.all
  (rootCheck dom_96 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_96 roots_96 goal_96 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_96

theorem low_96 : Lower dom_96 roots_96 goal_96 4 := S_96.noCircuit

def dom_97 : Nat := 0x5050505050505050
def goal_97 : Nat := 0x5040100050401000
def roots_97 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_97
def pairsG : List (Nat × Nat) := [(52, 60), (14, 30), (52, 54), (20, 28), (6, 22), (46, 62), (20, 22), (36, 44), (38, 54), (4, 12), (14, 12), (46, 44), (36, 60), (6, 30), (20, 60), (4, 28), (38, 62), (36, 54), (20, 54), (14, 62), (52, 62), (4, 22), (4, 44), (6, 54), (20, 30), (6, 12), (46, 30), (14, 22), (38, 44), (52, 28), (38, 22), (14, 44), (52, 44), (14, 28), (46, 54), (52, 22), (20, 12), (46, 60), (36, 12), (46, 12), (4, 60), (6, 62), (4, 54), (36, 62), (20, 62), (4, 30), (38, 30), (36, 28), (6, 44), (6, 28), (20, 44), (14, 54), (36, 22), (38, 60), (52, 30), (14, 60), (38, 12), (46, 22), (46, 28), (52, 12), (4, 62), (6, 60), (36, 30), (38, 28)]
def r1sG : List Nat := [0x34, 0xe, 0x34, 0x14, 0x6, 0x2e, 0x14, 0x24, 0x26, 0x4, 0xe, 0x2e, 0x24, 0x6, 0x14, 0x4, 0x26, 0x24, 0x14, 0xe, 0x34, 0x4, 0x4, 0x6, 0x14, 0x6, 0x2e, 0xe, 0x26, 0x34, 0x26, 0xe, 0x34, 0xe, 0x2e, 0x34, 0x14, 0x2e, 0x24, 0x2e, 0x4, 0x6, 0x4, 0x24, 0x14, 0x4, 0x26, 0x24, 0x6, 0x6, 0x14, 0xe, 0x24, 0x26, 0x34, 0xe, 0x26, 0x2e, 0x2e, 0x34, 0x4, 0x6, 0x24, 0x26]
def r2sG : List Nat := [0x3c, 0x1e, 0x36, 0x1c, 0x16, 0x3e, 0x16, 0x2c, 0x36, 0xc, 0xc, 0x2c, 0x3c, 0x1e, 0x3c, 0x1c, 0x3e, 0x36, 0x36, 0x3e, 0x3e, 0x16, 0x2c, 0x36, 0x1e, 0xc, 0x1e, 0x16, 0x2c, 0x1c, 0x16, 0x2c, 0x2c, 0x1c, 0x36, 0x16, 0xc, 0x3c, 0xc, 0xc, 0x3c, 0x3e, 0x36, 0x3e, 0x3e, 0x1e, 0x1e, 0x1c, 0x2c, 0x1c, 0x2c, 0x36, 0x16, 0x3c, 0x1e, 0x3c, 0xc, 0x16, 0x1c, 0xc, 0x3e, 0x3c, 0x1e, 0x1c]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0x2e2e2e0c0c0c, 0x2e2e2e2c2c2c]
def goalM : Nat := goal_97 &&& dom_97
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x18837159
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141400001414000028002800280028001010101010101010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x84410192114404d068800a68c080c225854bd592176d2cd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf6faff2e6dbff17ffde7fbf3b759feabada781f3b240de89
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
  | 3, 0 => 0xffa4b518
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_92 roots_92 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_97 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_97 goalM u ys) : RunD dom_97 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_97 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_97.map (· &&& dom_97)).sublists.all
  (rootCheck dom_97 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_97 roots_97 goal_97 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_97

theorem low_97 : Lower dom_97 roots_97 goal_97 4 := S_97.noCircuit

def dom_135 : Nat := 0x55555555
def goal_135 : Nat := 0x55451000
def roots_135 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_135 : Lower dom_135 roots_135 goal_135 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 12, 14)] (by decide +kernel) (by decide +kernel) low_34

def dom_136 : Nat := 0x55555555
def goal_136 : Nat := 0x55451000
def roots_136 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_136
def pairsG : List (Nat × Nat) := [(14, 30), (2, 18), (20, 28), (8, 12), (6, 22), (20, 22), (0, 16), (8, 24), (4, 12), (10, 26), (14, 12), (20, 16), (0, 18), (6, 30), (8, 26), (4, 28), (0, 24), (10, 30), (4, 22), (0, 12), (20, 30), (8, 28), (2, 22), (2, 26), (6, 12), (10, 18), (20, 24), (14, 22), (8, 16), (10, 24), (20, 18), (14, 26), (14, 28), (10, 12), (2, 16), (6, 18), (20, 12), (4, 16), (0, 28), (8, 30), (2, 30), (0, 26), (4, 30), (0, 22), (10, 28), (4, 24), (2, 24), (6, 26), (4, 18), (6, 28), (2, 12), (20, 26), (10, 22), (8, 18), (6, 16), (10, 16), (14, 18), (14, 24), (0, 30), (2, 28), (8, 22), (4, 26), (6, 24), (14, 16)]
def r1sG : List Nat := [0xe, 0x2, 0x14, 0x8, 0x6, 0x14, 0x0, 0x8, 0x4, 0xa, 0xe, 0x14, 0x0, 0x6, 0x8, 0x4, 0x0, 0xa, 0x4, 0x0, 0x14, 0x8, 0x2, 0x2, 0x6, 0xa, 0x14, 0xe, 0x8, 0xa, 0x14, 0xe, 0xe, 0xa, 0x2, 0x6, 0x14, 0x4, 0x0, 0x8, 0x2, 0x0, 0x4, 0x0, 0xa, 0x4, 0x2, 0x6, 0x4, 0x6, 0x2, 0x14, 0xa, 0x8, 0x6, 0xa, 0xe, 0xe, 0x0, 0x2, 0x8, 0x4, 0x6, 0xe]
def r2sG : List Nat := [0x1e, 0x12, 0x1c, 0xc, 0x16, 0x16, 0x10, 0x18, 0xc, 0x1a, 0xc, 0x10, 0x12, 0x1e, 0x1a, 0x1c, 0x18, 0x1e, 0x16, 0xc, 0x1e, 0x1c, 0x16, 0x1a, 0xc, 0x12, 0x18, 0x16, 0x10, 0x18, 0x12, 0x1a, 0x1c, 0xc, 0x10, 0x12, 0xc, 0x10, 0x1c, 0x1e, 0x1e, 0x1a, 0x1e, 0x16, 0x1c, 0x18, 0x18, 0x1a, 0x12, 0x1c, 0xc, 0x1a, 0x16, 0x12, 0x10, 0x10, 0x12, 0x18, 0x1e, 0x1c, 0x16, 0x1a, 0x18, 0x10]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0x141414101010]
def goalM : Nat := goal_136 &&& dom_136
def NN : Nat → Nat
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xecbe947658637236
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xad148d04
  | 5, 0 => 0xb1a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2aaa800055005500a0a0a0a11111111002a802a80005555
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x800104410082493b01083ba224689e34ba439cd14ad35cbd6d10fabc226136c4fef7c45ddb976fff7ffefbbeff7db
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffbffedfef7faf76e0ef7d3a5bbe78d1c161dd3097ea53d35398f88cad6723391f1082c5a4418720004001201080508
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 6 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 6 0 = true)
def wireS (i : Nat) := if i < 6 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 6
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
  | 3 => 1
  | 4 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf71bec77
  | 4, 0 => 0xe17a4c91c84f0f71ad69f77987bfdd213f66265816db90740b530cbf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0x2110
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_34 roots_34 4 s ws hint
  | 1 => checkCutEntry dom_92 roots_92 4 s ws hint
  | 2 => checkCutEntry dom_135 roots_135 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_136 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_135 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_136 goalM u ys) : RunD dom_136 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_136 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
def RootG (s : Nat) := ((roots_136.map (· &&& dom_136)).sublists.all
  (rootCheck dom_136 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_136 roots_136 goal_136 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_136

theorem low_136 : Lower dom_136 roots_136 goal_136 6 := S_136.noCircuit

def dom_169 : Nat := 0x2200220022002200
def goal_169 : Nat := 0x200220000002000
def roots_169 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_169
def pairsG : List (Nat × Nat) := [(9, 41), (25, 57), (9, 13), (29, 13), (61, 45), (61, 57), (9, 45), (9, 57), (25, 41), (29, 57), (29, 45), (25, 13), (61, 41), (61, 13), (25, 45), (29, 41)]
def r1sG : List Nat := [0x9, 0x19, 0x9, 0x1d, 0x3d, 0x3d, 0x9, 0x9, 0x19, 0x1d, 0x1d, 0x19, 0x3d, 0x3d, 0x19, 0x1d]
def r2sG : List Nat := [0x29, 0x39, 0xd, 0xd, 0x2d, 0x39, 0x2d, 0x39, 0x29, 0x39, 0x2d, 0xd, 0x29, 0xd, 0x2d, 0x29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d0d0d0d, 0x3d3d3d0d0d0d, 0x3d3d3d292929]
def goalM : Nat := goal_169 &&& dom_169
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
  | 0 => 0x3030ff3ab63849c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7f302a26c5c93a3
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_169 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_169 goalM u ys) : RunD dom_169 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_169 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_169.map (· &&& dom_169)).sublists.all
  (rootCheck dom_169 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_169 roots_169 goal_169 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_169

theorem low_169 : Lower dom_169 roots_169 goal_169 4 := S_169.noCircuit

def dom_170 : Nat := 0x2222222222222222
def goal_170 : Nat := 0x200220000002000
def roots_170 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_170 : Lower dom_170 roots_170 goal_170 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220022002200, 5, 13)] (by decide +kernel) (by decide +kernel) low_169

def dom_183 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_183 : Nat := 0x200220000002000
def roots_183 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_183 : Lower dom_183 roots_183 goal_183 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 13, 15)] (by decide +kernel) (by decide +kernel) low_170

def dom_264 : Nat := 0x303030303030303
def goal_264 : Nat := 0x300030001010000
def roots_264 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_264 : Lower dom_264 roots_264 goal_264 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 16, 17)] (by decide +kernel) (by decide +kernel) low_12

def dom_284 : Nat := 0x303000003030000
def goal_284 : Nat := 0x300000001010000
def roots_284 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_284
def pairsG : List (Nat × Nat) := [(49, 57), (48, 56), (25, 57), (48, 16), (25, 24), (17, 16), (48, 57), (17, 57), (17, 24), (25, 56), (48, 24), (49, 56), (49, 16), (25, 16), (17, 56), (49, 24)]
def r1sG : List Nat := [0x31, 0x30, 0x19, 0x30, 0x19, 0x11, 0x30, 0x11, 0x11, 0x19, 0x30, 0x31, 0x31, 0x19, 0x11, 0x31]
def r2sG : List Nat := [0x39, 0x38, 0x39, 0x10, 0x18, 0x10, 0x39, 0x39, 0x18, 0x38, 0x18, 0x38, 0x10, 0x10, 0x38, 0x18]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x111111101010, 0x191919101010, 0x303030101010]
def goalM : Nat := goal_284 &&& dom_284
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6327208010f18c3
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000000030000000300000080800000808000101000001010000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9c4b2214fbb5044a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4ac7cfd700c5ff3a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_284 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_284 goalM u ys) : RunD dom_284 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_284 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_284.map (· &&& dom_284)).sublists.all
  (rootCheck dom_284 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_284 roots_284 goal_284 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_284

theorem low_284 : Lower dom_284 roots_284 goal_284 4 := S_284.noCircuit

def dom_318 : Nat := 0x3300330033003300
def goal_318 : Nat := 0x1300330011003000
def roots_318 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_318 : Lower dom_318 roots_318 goal_318 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220022002200, 24, 25)] (by decide +kernel) (by decide +kernel) low_169

def dom_325 : Nat := 0x3300000033000000
def goal_325 : Nat := 0x1300000011000000
def roots_325 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_325
def pairsG : List (Nat × Nat) := [(25, 57), (61, 60), (25, 24), (29, 28), (61, 57), (29, 57), (25, 28), (25, 56), (29, 60), (61, 56), (61, 28), (29, 24), (25, 60), (29, 56), (61, 24)]
def r1sG : List Nat := [0x19, 0x3d, 0x19, 0x1d, 0x3d, 0x1d, 0x19, 0x19, 0x1d, 0x3d, 0x3d, 0x1d, 0x19, 0x1d, 0x3d]
def r2sG : List Nat := [0x39, 0x3c, 0x18, 0x1c, 0x39, 0x39, 0x1c, 0x38, 0x3c, 0x38, 0x1c, 0x18, 0x3c, 0x38, 0x18]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x191919181818, 0x1d1d1d181818, 0x3d3d3d181818]
def goalM : Nat := goal_325 &&& dom_325
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x721426de
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3300000000000000c0000000c0000002200000022000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1184b79d7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xceccaa50031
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_325 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_325 goalM u ys) : RunD dom_325 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_325 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_325.map (· &&& dom_325)).sublists.all
  (rootCheck dom_325 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_325 roots_325 goal_325 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_325

theorem low_325 : Lower dom_325 roots_325 goal_325 4 := S_325.noCircuit

def dom_329 : Nat := 0x33003300
def goal_329 : Nat := 0x11003000
def roots_329 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_329
def pairsG : List (Nat × Nat) := [(8, 12), (8, 24), (9, 13), (25, 24), (29, 13), (29, 28), (8, 13), (8, 28), (25, 28), (9, 24), (9, 12), (25, 13), (29, 12), (29, 24), (9, 28), (25, 12)]
def r1sG : List Nat := [0x8, 0x8, 0x9, 0x19, 0x1d, 0x1d, 0x8, 0x8, 0x19, 0x9, 0x9, 0x19, 0x1d, 0x1d, 0x9, 0x19]
def r2sG : List Nat := [0xc, 0x18, 0xd, 0x18, 0xd, 0x1c, 0xd, 0x1c, 0x1c, 0x18, 0xc, 0xd, 0xc, 0x18, 0x1c, 0xc]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d0c0c0c, 0x1d1d1d0d0d0d, 0x191919181818]
def goalM : Nat := goal_329 &&& dom_329
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa3e95fe9295bd9d5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc0000030003000880088011001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb9383030ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x63aaddf50854f7ab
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_329 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_329 goalM u ys) : RunD dom_329 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_329 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_329.map (· &&& dom_329)).sublists.all
  (rootCheck dom_329 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_329 roots_329 goal_329 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_329

theorem low_329 : Lower dom_329 roots_329 goal_329 4 := S_329.noCircuit

def dom_332 : Nat := 0x3300330033003300
def goal_332 : Nat := 0x1300330011003000
def roots_332 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_332
def pairsG : List (Nat × Nat) := [(8, 40), (9, 41), (8, 12), (8, 24), (25, 57), (9, 13), (61, 60), (25, 24), (29, 13), (61, 45), (29, 28), (61, 57), (9, 45), (8, 13), (8, 44), (8, 56), (9, 57), (8, 28), (8, 41), (25, 41), (29, 57), (25, 28), (9, 24), (25, 56), (29, 45), (9, 12), (29, 60), (25, 13), (9, 40), (61, 56), (29, 12), (61, 41), (61, 28), (61, 13), (61, 44), (29, 24), (8, 57), (8, 60), (8, 45), (25, 45), (9, 28), (25, 60), (9, 56), (9, 44), (29, 44), (29, 41), (25, 12), (25, 40), (29, 56), (61, 24), (61, 40), (61, 12), (9, 60), (25, 44), (29, 40)]
def r1sG : List Nat := [0x8, 0x9, 0x8, 0x8, 0x19, 0x9, 0x3d, 0x19, 0x1d, 0x3d, 0x1d, 0x3d, 0x9, 0x8, 0x8, 0x8, 0x9, 0x8, 0x8, 0x19, 0x1d, 0x19, 0x9, 0x19, 0x1d, 0x9, 0x1d, 0x19, 0x9, 0x3d, 0x1d, 0x3d, 0x3d, 0x3d, 0x3d, 0x1d, 0x8, 0x8, 0x8, 0x19, 0x9, 0x19, 0x9, 0x9, 0x1d, 0x1d, 0x19, 0x19, 0x1d, 0x3d, 0x3d, 0x3d, 0x9, 0x19, 0x1d]
def r2sG : List Nat := [0x28, 0x29, 0xc, 0x18, 0x39, 0xd, 0x3c, 0x18, 0xd, 0x2d, 0x1c, 0x39, 0x2d, 0xd, 0x2c, 0x38, 0x39, 0x1c, 0x29, 0x29, 0x39, 0x1c, 0x18, 0x38, 0x2d, 0xc, 0x3c, 0xd, 0x28, 0x38, 0xc, 0x29, 0x1c, 0xd, 0x2c, 0x18, 0x39, 0x3c, 0x2d, 0x2d, 0x1c, 0x3c, 0x38, 0x2c, 0x2c, 0x29, 0xc, 0x28, 0x38, 0x18, 0x28, 0xc, 0x3c, 0x2c, 0x28]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x1d1d1d0c0c0c, 0x3d3d3d0c0c0c, 0x1d1d1d0d0d0d]
def goalM : Nat := goal_332 &&& dom_332
def NN : Nat → Nat
  | 3 => 1
  | 4 => 24
  | 5 => 14
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d6fd55a
  | 4, 0 => 0xf7e7998ff02b8535e03961bbdaf441a8ba69081bb7c65024aa1192aba93ee2eba5049219a4de1324a48c94ea9415bf416d4d28166bc05177691d998067e4f6f65d7178f95c9ec9395acec10259fc11423d187cc12f7c33641ccb2a00070921cd
  | 5, 0 => 0xf08bd74aef5334c0e2dc19b2e03961bbc3215dd6a697fb9f8fa905647e24ea0862627f722f7cd7c42f7c3364212d5ae6205aab261b83fd0b
  | 6, 0 => 0xa697fb9f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x51a63
  | 4, 0 => 0x93d8a48b58649bd8a4a3d6a48bca447a8814a3d444a3dc647b12147b0c14a3d894a3d8647a88348bd4447b14048a8824
  | 4, 1 => 0x8b0c248bd874a3d8a4a3d484628414a314248bd2448bcc44
  | 5, 0 => 0x22f6288b17b986503d8a0a028f6292307b0ca08bd8a48bd8a4a822c50922f6290b48bd8a5045ea22022f6250117b0c917b16a5
  | 6, 0 => 0x8bd8a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000cc000003100310031003100c4000000c4000003000300030003000c0000000c000000220022002200220088000000880000020002000200020004400cc004400cc0110011001100110044000000440000003000300030003000c000c000000000000033000000330000000000cc00cc00000000003000300
  | 1 => 0x3300330030003000cc00cc00c0000003300330020002000cc00cc0000000003300110033001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xdfe51fdb701fa13cc1ff945bbd3679807f28807a04f300fe5100f409e601fca201e81fffe3fffe47fcb7f947f6dc07e84f300fe5100f40201ae0248fe05e0001c0001b8034000000000000030cff01aeff0bf000000000000004035c0491fc0bf8fffc2ffffadfb0cff01aeff0bf
  | 1 => 0x4f300fe5100f409e601fca201e813cc03f94403d0070003d00005206ff2ffedbeefdd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x260e7249e719b1ff7fbdff8bdfb49839492714264385be74f2277642006420844088000834a2474ecc800008000884080000c209003320ffffdfffddefdfff7cb5db8b1334983949271426447a418b0dd889b8b4821613b1027b3e31b6c31cc9c52085a53112d602000800400088
  | 1 => 0x7dfff7ffbfff77eb7feb6b7fbca7d6fbdaf677edcfadf7a5aceed29ffdf3d76f3ccdd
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
private theorem wireChecked : ∀ i, 0 ≤ i → i < 21 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 21 0 = true)
def wireS (i : Nat) := if i < 21 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 21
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
  | 4 => 15
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8ba494fe6828215e468f051e2dc19b2dcf94785b43444fca697fb9f89d22f5d7e24ea08615f1dc6212d5ae6205aab2609b5df630873958807ac4e37
  | 5, 0 => 0xe261524dbaaf174cb5a76d73b13c8ee2a5ee213a8ed655a48a2d1f70472cb6513c3812a3321f8fbb2190a83121573ab6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20ed2a0b
  | 5, 0 => 0xf888f0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_169 roots_169 4 s ws hint
  | 1 => checkCutEntry dom_318 roots_318 5 s ws hint
  | 2 => checkCutEntry dom_325 roots_325 4 s ws hint
  | 3 => checkCutEntry dom_329 roots_329 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_332 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_169 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_318 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_325 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_329 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_332 goalM u ys) : RunD dom_332 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_332 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
def RootG (s : Nat) := ((roots_332.map (· &&& dom_332)).sublists.all
  (rootCheck dom_332 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_332 roots_332 goal_332 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_332

theorem low_332 : Lower dom_332 roots_332 goal_332 7 := S_332.noCircuit

def dom_333 : Nat := 0x3333333333333333
def goal_333 : Nat := 0x1300330011013000
def roots_333 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_333 : Lower dom_333 roots_333 goal_333 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3300330033003300, 4, 12)] (by decide +kernel) (by decide +kernel) low_332

def dom_339 : Nat := 0x3333000033330000
def goal_339 : Nat := 0x1300000011010000
def roots_339 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_339 : Lower dom_339 roots_339 goal_339 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 16, 20)] (by decide +kernel) (by decide +kernel) low_284

def dom_342 : Nat := 0x33330000
def goal_342 : Nat := 0x11010000
def roots_342 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_342
def pairsG : List (Nat × Nat) := [(20, 28), (25, 24), (17, 16), (29, 28), (20, 16), (20, 24), (25, 28), (17, 24), (21, 28), (21, 16), (25, 16), (29, 24), (17, 28), (21, 24), (29, 16)]
def r1sG : List Nat := [0x14, 0x19, 0x11, 0x1d, 0x14, 0x14, 0x19, 0x11, 0x15, 0x15, 0x19, 0x1d, 0x11, 0x15, 0x1d]
def r2sG : List Nat := [0x1c, 0x18, 0x10, 0x1c, 0x10, 0x18, 0x1c, 0x18, 0x1c, 0x10, 0x10, 0x18, 0x1c, 0x18, 0x10]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x111111101010, 0x141414101010, 0x151515101010]
def goalM : Nat := goal_342 &&& dom_342
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfb501748
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x33000000c0c000022220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1312b59cffce
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7ac8a48000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_342 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_342 goalM u ys) : RunD dom_342 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_342 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_345 : Nat := 0x3333000033330000
def goal_345 : Nat := 0x1300000011010000
def roots_345 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_345
def pairsG : List (Nat × Nat) := [(52, 60), (20, 28), (49, 57), (48, 56), (25, 57), (61, 60), (48, 16), (25, 24), (17, 16), (29, 28), (61, 57), (20, 16), (20, 60), (48, 57), (48, 60), (17, 57), (29, 57), (20, 24), (52, 56), (53, 60), (25, 28), (17, 24), (52, 28), (25, 56), (48, 24), (49, 56), (21, 28), (53, 57), (29, 60), (21, 16), (61, 56), (61, 28), (49, 16), (25, 16), (29, 24), (52, 16), (20, 56), (17, 28), (21, 57), (25, 60), (17, 56), (49, 60), (21, 60), (48, 28), (52, 57), (53, 56), (52, 24), (53, 28), (49, 24), (21, 24), (29, 56), (29, 16), (61, 24), (53, 16), (17, 60), (20, 57), (49, 28), (21, 56), (53, 24), (61, 16)]
def r1sG : List Nat := [0x34, 0x14, 0x31, 0x30, 0x19, 0x3d, 0x30, 0x19, 0x11, 0x1d, 0x3d, 0x14, 0x14, 0x30, 0x30, 0x11, 0x1d, 0x14, 0x34, 0x35, 0x19, 0x11, 0x34, 0x19, 0x30, 0x31, 0x15, 0x35, 0x1d, 0x15, 0x3d, 0x3d, 0x31, 0x19, 0x1d, 0x34, 0x14, 0x11, 0x15, 0x19, 0x11, 0x31, 0x15, 0x30, 0x34, 0x35, 0x34, 0x35, 0x31, 0x15, 0x1d, 0x1d, 0x3d, 0x35, 0x11, 0x14, 0x31, 0x15, 0x35, 0x3d]
def r2sG : List Nat := [0x3c, 0x1c, 0x39, 0x38, 0x39, 0x3c, 0x10, 0x18, 0x10, 0x1c, 0x39, 0x10, 0x3c, 0x39, 0x3c, 0x39, 0x39, 0x18, 0x38, 0x3c, 0x1c, 0x18, 0x1c, 0x38, 0x18, 0x38, 0x1c, 0x39, 0x3c, 0x10, 0x38, 0x1c, 0x10, 0x10, 0x18, 0x10, 0x38, 0x1c, 0x39, 0x3c, 0x38, 0x3c, 0x3c, 0x1c, 0x39, 0x38, 0x18, 0x1c, 0x18, 0x18, 0x38, 0x10, 0x18, 0x10, 0x3c, 0x39, 0x1c, 0x38, 0x18, 0x10]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x111111101010, 0x141414101010, 0x151515101010]
def goalM : Nat := goal_345 &&& dom_345
def NN : Nat → Nat
  | 3 => 7
  | 4 => 84
  | 5 => 126
  | 6 => 13
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd0dca065a9623c82a338d37793f149ff7909091930d69cbb10c5b2ad
  | 4, 0 => 0xc70f1783c564405ac48f0f2eb41de423b40b2e3fadf47b18ad4388a7a70d7f96a36c9b13a12d18499ddf2f399d2e3cc89c5591049c42db209abda9609a0cb6ef962c27f9919b1390906ac2bd8cbba2988c0ed6388aa85d8189f76b108616dc1a860a930b85b1b4197d33f105795d89e47953620f78a26f9e727ae2616de960fa68d013006125e6ef57fd2ed651a4ba8a5191109a4d7e2487416892383e59beb23a8d59dc3a4752cf39dc676b38cb619635b5d16830bca1b53070081b2eb46dd52e4472d32e1fb87d2e0ee58028960b34274b6edc2739717c226ca2291c369918179289161257564a10cdb8150f67475a0f35d0710b4315b80aa44f0a05ce6bad
  | 4, 1 => 0xffa502a2ff208492fb33ac8dfa8f032bf2ce16b3eefbd9f3ee86a366ee0d5269edcb8920ed5c5ff8e18801eddf9744fbdd2c9379dc7ba108db05c394d753d60fd60cfa15d51f9dcbcf605ef7ce424989
  | 5, 0 => 0x830e820e80a2b4d97fcd688c7f9050767f5c94897c31638d72f9362f706371a06fb81cad6f4748aa69a41e5268de72515954c0c858c92672502edd164ff85e984e6a4f3f4dc07766490013bd403a17e93e5be0b43ce3ff4d3c1efd793a8d59dc3a208d7c39dc676b2f3d2c3c2e3737cf2d700b952c1a07bc2a1ca867299c6e812939789228dd127926e9bbc425adbbab23f18259226ca22921fbce261f6c5d281ebb6ab71e0722f21cce321c1a075c881895b49517e4c2241257564a11e4d72b117eaa86116bf4a21159b23d0e965afd0b7dabee0b799b570b55417b0ae46d780aa44f0a0a9368d00a337b0707abe1ae0475062f046c193c0137efba00ecb3a9
  | 5, 1 => 0xffd602a3ff208492fd4fe403fb3ff59cfa8f032bfa6774f6f52bf741f4664b40f3b558cff0036b4aef87053fef744f5becacb310e8fac58be3127a7ce1074e73d9485055d8975de4d881241bd7d031aad5bdb24ad50cbfd9d4708a45d249d21bcf82b798ccbbe204cbe0b1c6c11ad535b86b56eab7f7610ab7ba6479b77005d4b6f0ee3ab5a48156b56b557db4f38ee5b2d407c5b2469a6fb193e780af861eb5af0580edae94aceaadf47b18ad4388a7aadeeaeaa75ab9f5a4b610949e6292149d7706369c89d8779bd8e6069ac37f2898168ab297bdcb969758a395962c27f993ad31c0910de4f388e745a3885acfff87a9dd8e85f6d197
  | 6, 0 => 0xf4b969f8830e820e7fcd688c7f5c948968de725161d5cc924cf94b2c2ce37dfb2a1ca8671101ff880ce6e5180b55417b0aa44f0a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 39
  | 6 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1058143643c68c470c878d400c8f1b300c8d95370c890a40100d963
  | 4, 0 => 0x1018a236801bb2466d003864849200446c606400e191f2480202236150038446cb20070b911b401019272480202236190032444862008301914400e18223680192c466d003864889200647068c4
  | 4, 1 => 0x1058223680191d36010040646c5a00446c304400dd91b18801fa2361900336488920070c511b400c8d8d08801fb0446d0032444822007048686400fd92224801f30446d0035446c220064b0d8c4
  | 4, 2 => 0xe19121a802024361900223618020080c939b400e1aa224802030363500406088920080c890d400e19252480201d36190030446c020074c9112400c8d8d00801922240100406074da0080c8e924
  | 4, 3 => 0xc911b028019121a110038649892003634606400f111b0c801c1b1a1900384448320070b9112470c890d08a0203236250040363432008088906400c890d18801e3244490038606c6a0070c11124
  | 4, 4 => 0x100d940c802032486d003a6488da00648cd8d400c911b00801923444900396488920080c0d944006c686088011120c1100406450920080f99144010111b0e801922360d00405a74da00646ca004
  | 4, 5 => 0xe191c1a802030446d00386494da0080c91124
  | 5, 0 => 0xc8d8d18801e32446d1c325688dab8646c90d57088d970caedc3244494038646c6a3e70c8d8d500e1922248e192c36515f38648892b86488d8257088d940cb0e032446d40386a88da406cc911b5
  | 5, 1 => 0x70c93a224ae1922243960326088dab8446c90656488e9b08a01c2236191f38446c32b864b4d8d570c96a224b0192236696032446ccac064b111b570c8d8d08ae192224114040446c323864a911b5
  | 5, 2 => 0x7cc911b32b01c32446d5c325088dab66488d84570c8d8d12b01bb2446d592236342280646c684480c911b0ca0192224111c325288dac070c8d94570dd91b28ae192236415c325888dab868c91125
  | 5, 3 => 0x70c911b24aedc32446d40386488da386488e9257ce192236add92236116032446c92b86488d935010192236901f32446d5c32446c5ab86488d97564b111b08b01922365d4040646ca23864bd11b5
  | 5, 4 => 0x70c911b30ae1927446d5c325874dab86cc8d8d570d992224ae192c445d5922365c22b8648890d57088e9b0ca01c3224351c32448092b2446ca0457ee192236b09c3236356138648892806488d8c4
  | 5, 5 => 0x70c911924b05c32446d5c32444882b864b0d8d57cc96a236ae192c44495c32446c4ab2446c904570c962036ae111b1a194032446c223e6488d84500e0d8d0c801c222419003f6488da4180c911b5
  | 5, 6 => 0x10191d368e16a23a6d6038646c6ac070c9112570dd91b1aae1bb244495c32363432b86488906570dd92036ae1b22365d5c22366432b85888d86584c911b32b01c323a6d5c3236646ab86488d885
  | 5, 7 => 0x1c3244488a8080c111b470d96a236a02032363500406488923d70c911b570c8d8d16ae191b2e355c32445c92be70c9117570c8d8d18af1c32446d5c32445092be70c91145
  | 6, 0 => 0x386488e9b570c911b24a01c32446d1f386488dab86488d97570c911b28ae1bb2446d5c32446ccab864b111b570d992236ae192236354038646c6a0070c91124
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x40400000444400010100000101000000c0c00000c0c00003030000000000000c0000000c000000202000003030000080800000808000010100000101000000cc00000ccc000003300000033000000cc000000c00000000000033330000000000004c4c0000000000011110000000000000ccc0000000000003030000
  | 1 => 0xc0400000c0400003000000033030000c0000000c0000002323000022220000888800008888000222200002020000088880000000000022200000222000008800000088000002033000020330000808000008c8c000202000002020000044cc000044cc00011110000111100004444000000000001100000011000000
  | 2 => 0xcc00000088000003300000011000000cc00000000000003232000032320000c8c80000c0c00003230000032300000c8880000c8880003200000032000000c4c40000c4c40003131000030300000c4c00000c4c00003033000030330000c0c00000cccc0003030000030300000c0c0000040400003030000000000000
  | 3 => 0xcccc0000c0000003333000022220000cccc000088000003333000020200000cccc000044440003333000011000000cccc000040400003333000000000000ccc00000ccc00003322000033220000cc800000cc800003311000033110000cc44000000000003300000033000000cc000000c8000003300000030000000
  | 4 => 0xcccc0000ccc00003333000033000000cccc0000c8c80003333000030300000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x805018004618030805018004618031410ba303b0e1dc1010a010300604c00000820090009014103a302b0819414103a302b081940000800010060487e3fffb2ffef9df7e3ff792f6ef94f7a3fe592f4e784f2ce05f634b39b920c001b200b299920800010000218022c205f224b2999204001a200b08190
  | 1 => 0x89c501cd0471e2385c01a6d0b187b081c0004d0010620f7fafe7ffb9e7fcf7fa7e7feb987b4f3fa645fe090624d31a201ca080424e3ea4c6fc9906b081c0086d09106b0fffff7dff6fff6fe7ea5e6fcb987b0e3ea444fc0906207e3ff792f6ef94f08058180146784b000580801446049000000000000000
  | 2 => 0x81c0086d09106b08100000c00004208100000c0000420ffff7fffeff9fb7fbff65dfe4f1e27ebef4defcdf1eb3f7fa7e7feb987b481c0086d09106b0ebefc5cfd4f7e6bebefc5cfd4f7e6bebef45cfc4f1e23fffff7dff6fff6fefef5fefcff9fb3ebef45cfc4f1e23cb0f018c84e1c23c30f008c84c0421
  | 3 => 0xd3dfa0ddb4d666df7fffeffffde7fdd3dfa8fdbdd66fdf3ffe4dff4d666ddb1fa19cb4e7c6fd31fa09cb4c646ddb1fa19cb4e7c6fd31fa09cb4c646debef4defcdf1eb3f7fa7e7feb987b4e3ea4c6fc9906b089c589ed1d77efb8105808c144646981c0086d09106b081c0086d09106b081c0004d0010620
  | 4 => 0xfbffedfffdf7effd3dfa8fdbdd66fdffffffffffffffffbffe5dff4f7e6f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7bceafb57a5be31408ea094585223ebf715f6ba7addc28431504a85a41c69771544ba7a49ccbb504f2923add408010400801a414e3f611f63a609c8c3b400f212209c0828000b20000940000000000000000d3bc82fa5720bc2d3bc82fa5720bc2d3bc82fa5720bc2c3b400f212209c0c3b400f212209c0
  | 1 => 0x1408ea094585223d7bceafb57a5be31408ea09458522328431504a85a41c08010400801a41408010400801a41408010400801a41408010400801a41408010400801a414828000b20000940c3b400f212209c0000000000000000f7fefbff7fe5bebf7fefbff7fe5beb2442790528c5029757efb4d7fe52ab
  | 2 => 0x2c437d05a8df43d7d7fff4dffff6bf2c437d05a8df43d1c09ee09c59f6371c09ee09c59f6371c09ee09c59f6371c09ee09c59f6371c09ee09c59f637f7fefbff7fe5beb344afb0d6dc522b757efb4d7fe52ab9688eabb4585b63d7bceafb57a5be31408ea0945852231408ea094585223040068010085021
  | 3 => 0x3c4bff0deddf63f2c437d05a8df43d2c437d05a8df43d2c437d05a8df43dfffffffffffffff7d7fff4dffff6bf3c4bff0deddf63f2c437d05a8df43d7d7fff4dffff6bf7d7fff4dffff6bf7d7fff4dffff6bffffffffffffffff2c437d05a8df43d7d7fff4dffff6bf3c4bff0deddf63f3c4bff0deddf63f
  | 4 => 0x7d7fff4dffff6bf7d7fff4dffff6bf3c4bff0deddf63f3c4bff0deddf63f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 68 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 68 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 68 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 68 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 68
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 4 => 32
  | 5 => 59
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb3ff59cf122a3dbe3127a7cd1996444d11fb7f2af0580eda337ff029cf3cd9196d0e3978cbfc8a985f6d197841176338213e9ed7fcd688c7a4692be71c435b96fb81cad6e2679106285797a60f607aa5278b88852583cd45217b73a502edd163666c3d9226ca22918044c23117eaa86116bf4a20b55417b09df518c0137efba
  | 5, 0 => 0xfcd2f710fcd19939f4b969f8f37458a8ef9884c9ed5da581e8c403f2e4a41e19e34053c0de0265d7d1ce5847cc87f284c053a8fbb8ab24b6b765331db6fb298ab664aaf6b40876f4b3a139259ec588039e062bfb9a1c1566991b2dce95b865af945e243193e4843993bad96990cf650d8d0ddba68c7e3cc283a713a981a8d649804142e77fcd688c74ff1c25729cf7267250377068de7251641fa80463ff2c5063bea6b661d5cc926102dff95c1b965c580fcb7351c080b34cf94b2c4a35d95b2ce37dfb290126ec24a306bd1fcaec561ec3f2c81481651b13104e231101ff880ce6e51808d64b4205478c1e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x30c02f0c301400
  | 5, 0 => 0x1013051ddd400c3d4300c3c1741440
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_284 roots_284 4 s ws hint
  | 1 => checkCutEntry dom_325 roots_325 4 s ws hint
  | 2 => checkCutEntry dom_339 roots_339 5 s ws hint
  | 3 => checkCutEntry dom_342 roots_342 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_345 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_284 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_325 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_339 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_342 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_345 goalM u ys) : RunD dom_345 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_345 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 84 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 84 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 126 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 126 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_345.map (· &&& dom_345)).sublists.all
  (rootCheck dom_345 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_345 roots_345 goal_345 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_345

theorem low_345 : Lower dom_345 roots_345 goal_345 7 := S_345.noCircuit

def dom_347 : Nat := 0x33333333
def goal_347 : Nat := 0x11013000
def roots_347 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_347 : Lower dom_347 roots_347 goal_347 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 16, 17)] (by decide +kernel) (by decide +kernel) low_34

def dom_348 : Nat := 0x33333333
def goal_348 : Nat := 0x11013000
def roots_348 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_348
def pairsG : List (Nat × Nat) := [(20, 28), (8, 12), (5, 13), (0, 16), (8, 24), (4, 12), (9, 13), (25, 24), (29, 13), (17, 16), (29, 28), (20, 16), (8, 13), (4, 28), (0, 24), (4, 13), (0, 12), (8, 28), (1, 13), (20, 24), (5, 12), (25, 28), (9, 24), (17, 24), (8, 16), (21, 13), (1, 16), (21, 28), (9, 12), (20, 12), (25, 13), (4, 16), (21, 16), (29, 12), (25, 16), (29, 24), (0, 28), (0, 13), (4, 24), (9, 28), (17, 28), (1, 24), (20, 13), (5, 28), (1, 12), (17, 13), (5, 16), (21, 12), (9, 16), (25, 12), (21, 24), (29, 16), (1, 28), (17, 12), (5, 24)]
def r1sG : List Nat := [0x14, 0x8, 0x5, 0x0, 0x8, 0x4, 0x9, 0x19, 0x1d, 0x11, 0x1d, 0x14, 0x8, 0x4, 0x0, 0x4, 0x0, 0x8, 0x1, 0x14, 0x5, 0x19, 0x9, 0x11, 0x8, 0x15, 0x1, 0x15, 0x9, 0x14, 0x19, 0x4, 0x15, 0x1d, 0x19, 0x1d, 0x0, 0x0, 0x4, 0x9, 0x11, 0x1, 0x14, 0x5, 0x1, 0x11, 0x5, 0x15, 0x9, 0x19, 0x15, 0x1d, 0x1, 0x11, 0x5]
def r2sG : List Nat := [0x1c, 0xc, 0xd, 0x10, 0x18, 0xc, 0xd, 0x18, 0xd, 0x10, 0x1c, 0x10, 0xd, 0x1c, 0x18, 0xd, 0xc, 0x1c, 0xd, 0x18, 0xc, 0x1c, 0x18, 0x18, 0x10, 0xd, 0x10, 0x1c, 0xc, 0xc, 0xd, 0x10, 0x10, 0xc, 0x10, 0x18, 0x1c, 0xd, 0x18, 0x1c, 0x1c, 0x18, 0xd, 0x1c, 0xc, 0xd, 0x10, 0xc, 0x10, 0xc, 0x18, 0x10, 0x1c, 0xc, 0x18]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x1d1d1d0c0c0c, 0x1d1d1d0d0d0d, 0x111111101010]
def goalM : Nat := goal_348 &&& dom_348
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 68
  | 5 => 76
  | 6 => 8
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb23ecefb
  | 3, 0 => 0x5f7afb225c2e017d3da8f859
  | 4, 0 => 0xeae52480ea4cc150e7982adbe476866fe2ea7789e2b40b1fdc30d138db306673da8a0e89d9eee153d59cc55ed1a2c1fec7bdc879c2bd6baebe1e33e1b8a1f663b5efa0dab544ddc9b443842db3fc904aaf6e9fa3ade290bdabd293b4a89ed4e6a73d4364a7015b52a4e6fa87a2d6fd7e9fa33eb09699e08693cf846f87c857c58656f68a823bd35f803cf6fd7e2cf9f470ebc3db6d1fe98c6b8d553b62a03cb36291bf055b4434df592c99774ea4f45b4167a9a0408175583ea0fc3a3da7272433e8c1de33b25574311165e22d9855e72b8858de2aed2ba82a751ea228bad41e2179886c1fed798618bc12ce16fe677013bbb60311a1f25e096a2da406edeb2f
  | 4, 1 => 0xfee0db12f6fada77f5e544dcf247dfc6
  | 5, 0 => 0xe2a23af8e0ee819bdc9a0b92db6c08b7da8a0e89d82957cfd7564fbbd57c7185d2707281d038b5aec5ba8a7bc43a9397bc7b8f40b99491aeb91fea03b5df4800b3bd1ea2adc66ef7a89ed4e69fa33eb09d29867a956d708494d457029013e0948ff03746872b0d7a86580566848caae282d8f1857edeee256e3b9f3b6b7d44eb6b5a6008679d8ba76611a2a562a03cb36138bc715f34c8dd5ea1f5715da8b9f75b21cde1592c9977583d263b57a08a91571f37c454ad23c14ea4f45b47875a4e45ce58e743d60cad350483ec339322b12f77ff862d9855e729faf0d1219ef3741b3a243e1a5c15b317aa21c411a1f25e0e367e880a84585105ccc9c804bb68f7
  | 5, 1 => 0xff9329e1f69793abf39005cff15ccdc4ee27d0cfedbda17fec970ca8eae3534be6e1bdbce6323d72e4224069e2b40b1f
  | 6, 0 => 0xd7564fbb9655067c8ff037468c6034cc865805667f3a6b592e4aa4b60a23838c
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x142863
  | 3, 0 => 0x859286401650a3a143464
  | 4, 0 => 0x1950d0100a1d50d40217992900a1934240286993500a14345402164a0100a2160d402884a150085314040289613500a1c513402864d1d00a1951340216562900a223454
  | 4, 1 => 0x287544900a9651340286520900a1a65240213450100a144c8402164e0100a1950d402884e1500a2075340288592900a214c540288593100a1b51340288993500a1d5104
  | 4, 2 => 0x288931500a19512402985935007544c0402864a0900653080401a653010085934040287543d00a194c440284c50900a1a4c5402884d1500a1651340287531d00a144c34
  | 4, 3 => 0xa2164d1940a2164b40285943500a1950a40195130100a1d513402b85d4900a2064d40286994d00a144c540287544500a1751340289614d00a194c7402850d2100a278534
  | 4, 4 => 0x193420100a1934140283450900a214854
  | 5, 0 => 0xae885d4d688595935a216530d6885d6525aa16564d40a19342402885949286544d05a1d6544d688594c85a195133540a195134a21653296aa195135a217d94d688593495
  | 5, 1 => 0xa2164d21616534005a216994d40a1950d485d653016885934a5a214d015616533405a248593540a2164a4a2175315408594c04aa17994d688533455028853152aa214c55
  | 5, 2 => 0xa216532568921652502164d0100a213454a216544d689195135a2165635688e16535a217594d688594c550288594d286534425a2175945688595d35a217544d6885e6535
  | 5, 3 => 0xa194cd096885d64d502865309248594c050286994d288593455028859352aa194c25a24853156aa2164d5ae8859356885c6535a2179935686544d15a2164d09688593405
  | 5, 4 => 0x8594d101688534455a216554d6ca2164d5a21654356885b6535a194d0096885d6505a2685935687594c25a1d6994d40a1d5134
  | 6, 0 => 0x2885935288594d05a217594d688594cd50288594d2aa216535a2165345689216535
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000800111133334444444511111004444404111100004400440101010100ccc0ccc30333330c0c0c0c133013304040404033003300c000c00003333
  | 1 => 0xcc0088033000000c8c8c8cb2320000c8c0c8c32003200c0c0c0c30303000c0c080830300000c080c08300030008888888a2220000880088020202020
  | 2 => 0x33333300ccccc0c33332222cccc40433330000ccc8c0c33303330ccc0c0c33223322cc8800033033303cc00cc033003000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x10001400000a01457bc2d57fe1fc002385085fc1d800400210a181300088140115042001000802020040000000810809000440a008a821efffebfffff5ffcdefd357dfcbf9999da2af3a96d74ff71af9ffa3f0000600206a035d3fdc6ba77a8b626620d50c5412d15af09557f07e
  | 1 => 0x16011ca0c00b8028003900801603fffe7ff7e57f2aea50f6aa80f819f999ff4f15bca2c02394180170266625d50c56928c840b2a080d0199981654301a0a32102ca8203406664058508028208000a00000500fff71ebde80f88ba843d2a801e0058047283002e04cc80b0a100504
  | 2 => 0x2fa58f7bea1fd3ddda9fd5715f4bfffe3dfbf03f15752a7f55457d0aea50f6aa80f81ddda9fd5715f4b3f333fedeaf7de76627f51c56d2fffb8f5ff617d65d421e95400f00eccef9579d5f685804728b10ae90a000e40200580
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x484084092289fffffffffffffffedefdefdb75dffdbdfbdfb6ebbffb7bf7bf6dd77752f7637a9ba67b4ded1c7db259b29992383324239a849b0b909531bfd9bfdf776ffa6a126c2e4254c4d424d85c84a989a849b0b90953025001614002820000000000000022b42272159166
  | 1 => 0xa85ff095ddebab502f6023a9924595ed93d1bdab390099008222401657b64f46f6acecaf6c9e8ded59d95ed93d1bdab3b2bdb27a37b567205b60944d6a8a4026402088900595ed93d1bdab3b2bdb27a37b567004840840922880000000000000001210210248a200242042049144
  | 2 => 0x7fffffffffffffffffffffffffff75bff73fbbff77fedefdefdb75ddd4bdd8dea6e99ed7ff4f5ffebefdaffe9ebffd7dfb5ffd3d7ffafbf6bffa7afff5f7a817b011d4c923ffffffffffffffb5ffd3d7ffafbf6bffa7afff5f7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 45 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 13 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 45 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 45 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 45 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 45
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
  | 4 => 23
  | 5 => 43
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb4375fceda2b1e5dc9a0b92d7564fbbd4b9a7e8cede3868bf82ab95b137a21fa5fc9022a498f6d99a44d01086580566785c9353634539d857a08a913fe6d47239ba17a03096bb4729faf0d11bdfc02a14e2d6180b1eb8770b029ccb
  | 5, 0 => 0xffeb22bcfd0c3dcbf8541508efed94ade75350d1e0519974e0008ae3dfdf90eedf04d5e2d1ed9021caa6c8bbb2f355c8a755cab3a05e836f98a26d799655067c95e373678c6034cc87d8698e7fd233f27fb1869d7f48ef0b7f3a6b5974bc40266c285cea68d7b50368219fae67671f3d64e0fdab6464707c606589b85082f08440ebdf0239f7f1e730fed538300320372e4aa4b6268e8ec022dd56c41774b8fe0e722b900e3afd620a23838c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x250450ca200a
  | 5, 0 => 0x408400512428925800291
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_34 roots_34 4 s ws hint
  | 1 => checkCutEntry dom_329 roots_329 4 s ws hint
  | 2 => checkCutEntry dom_342 roots_342 4 s ws hint
  | 3 => checkCutEntry dom_347 roots_347 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_348 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_329 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_342 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_347 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_348 goalM u ys) : RunD dom_348 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_348 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 68 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 20 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 68 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 76 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 76 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_348.map (· &&& dom_348)).sublists.all
  (rootCheck dom_348 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_348 roots_348 goal_348 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_348

theorem low_348 : Lower dom_348 roots_348 goal_348 7 := S_348.noCircuit

def dom_351 : Nat := 0x3333333333333333
def goal_351 : Nat := 0x1300330011013000
def roots_351 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_351
def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (52, 60), (9, 41), (20, 28), (8, 12), (49, 57), (5, 13), (37, 45), (0, 16), (36, 44), (8, 24), (48, 56), (25, 57), (4, 12), (33, 41), (9, 13), (61, 60), (48, 16), (25, 24), (29, 13), (61, 45), (17, 16), (29, 28), (61, 57), (20, 16), (36, 60), (9, 45), (8, 13), (32, 44), (20, 60), (8, 44), (1, 41), (4, 28), (33, 57), (0, 24), (36, 45), (48, 57), (8, 56), (48, 60), (32, 56), (4, 13), (5, 45), (9, 57), (0, 12), (4, 44), (17, 57), (32, 41), (8, 28), (8, 41), (0, 40), (1, 13), (33, 45), (33, 40), (25, 41), (29, 57), (20, 24), (52, 56), (5, 12), (53, 60), (48, 40), (25, 28), (9, 24), (17, 24), (37, 41), (8, 16), (21, 13), (53, 45), (32, 16), (52, 28), (25, 56), (52, 44), (29, 45), (48, 24), (1, 16), (49, 56), (37, 13), (36, 40), (21, 28), (37, 44), (9, 12), (20, 12), (49, 41), (53, 57), (29, 60), (25, 13), (4, 16), (36, 12), (9, 40), (21, 16), (61, 56), (29, 12), (61, 41), (61, 28), (49, 16), (61, 13), (25, 16), (61, 44), (29, 24), (52, 16), (1, 45), (4, 60), (0, 41), (0, 28), (8, 57), (32, 57), (0, 56), (4, 45), (8, 60), (1, 57), (32, 60), (0, 44), (0, 13), (32, 45), (8, 45), (25, 45), (20, 56), (33, 13), (48, 44), (4, 24), (36, 56), (37, 60), (9, 28), (17, 41), (17, 28), (33, 44), (21, 57), (1, 24)]
def r1sG : List Nat := [0x20, 0x8, 0x34, 0x9, 0x14, 0x8, 0x31, 0x5, 0x25, 0x0, 0x24, 0x8, 0x30, 0x19, 0x4, 0x21, 0x9, 0x3d, 0x30, 0x19, 0x1d, 0x3d, 0x11, 0x1d, 0x3d, 0x14, 0x24, 0x9, 0x8, 0x20, 0x14, 0x8, 0x1, 0x4, 0x21, 0x0, 0x24, 0x30, 0x8, 0x30, 0x20, 0x4, 0x5, 0x9, 0x0, 0x4, 0x11, 0x20, 0x8, 0x8, 0x0, 0x1, 0x21, 0x21, 0x19, 0x1d, 0x14, 0x34, 0x5, 0x35, 0x30, 0x19, 0x9, 0x11, 0x25, 0x8, 0x15, 0x35, 0x20, 0x34, 0x19, 0x34, 0x1d, 0x30, 0x1, 0x31, 0x25, 0x24, 0x15, 0x25, 0x9, 0x14, 0x31, 0x35, 0x1d, 0x19, 0x4, 0x24, 0x9, 0x15, 0x3d, 0x1d, 0x3d, 0x3d, 0x31, 0x3d, 0x19, 0x3d, 0x1d, 0x34, 0x1, 0x4, 0x0, 0x0, 0x8, 0x20, 0x0, 0x4, 0x8, 0x1, 0x20, 0x0, 0x0, 0x20, 0x8, 0x19, 0x14, 0x21, 0x30, 0x4, 0x24, 0x25, 0x9, 0x11, 0x11, 0x21, 0x15, 0x1]
def r2sG : List Nat := [0x28, 0x28, 0x3c, 0x29, 0x1c, 0xc, 0x39, 0xd, 0x2d, 0x10, 0x2c, 0x18, 0x38, 0x39, 0xc, 0x29, 0xd, 0x3c, 0x10, 0x18, 0xd, 0x2d, 0x10, 0x1c, 0x39, 0x10, 0x3c, 0x2d, 0xd, 0x2c, 0x3c, 0x2c, 0x29, 0x1c, 0x39, 0x18, 0x2d, 0x39, 0x38, 0x3c, 0x38, 0xd, 0x2d, 0x39, 0xc, 0x2c, 0x39, 0x29, 0x1c, 0x29, 0x28, 0xd, 0x2d, 0x28, 0x29, 0x39, 0x18, 0x38, 0xc, 0x3c, 0x28, 0x1c, 0x18, 0x18, 0x29, 0x10, 0xd, 0x2d, 0x10, 0x1c, 0x38, 0x2c, 0x2d, 0x18, 0x10, 0x38, 0xd, 0x28, 0x1c, 0x2c, 0xc, 0xc, 0x29, 0x39, 0x3c, 0xd, 0x10, 0xc, 0x28, 0x10, 0x38, 0xc, 0x29, 0x1c, 0x10, 0xd, 0x10, 0x2c, 0x18, 0x10, 0x2d, 0x3c, 0x29, 0x1c, 0x39, 0x39, 0x38, 0x2d, 0x3c, 0x39, 0x3c, 0x2c, 0xd, 0x2d, 0x2d, 0x2d, 0x38, 0xd, 0x2c, 0x18, 0x38, 0x3c, 0x1c, 0x29, 0x1c, 0x2c, 0x39, 0x18]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x1d1d1d0c0c0c, 0x3d3d3d0c0c0c, 0x1d1d1d0d0d0d]
def goalM : Nat := goal_351 &&& dom_351
def NN : Nat → Nat
  | 3 => 2
  | 4 => 39
  | 5 => 252
  | 6 => 465
  | 7 => 102
  | 8 => 6
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x211c75ac1359e079
  | 4, 0 => 0xf938153af706e3e3f5bbfdaef51fb4dbef8ad0aedb0776fbce441be8c8af37bbbd414b9cb73b3b879f40ed509e8e25209c2dd7509aaeb1999730bcee9665b2a98b378a73822e33fc7aeb878f7900885e77308e547683e3a975eff71d6d70263f6b928aeb5a214d90532caccf50a628044ccf8b42473aa71540d9e50a3758e5512fa4e45125d7258d156f8e9214f122031229af0b0a6d6a2f00749ac4
  | 5, 0 => 0x392625d33811e2e83721a6be35ae5e1134aceafb3422cd96330a88e9324c9d2b31ee613a3111e65e30ead9672e934ee92e90736e2e23b8722d6ce4bc2d11f9352bda9b342b99da2d2a5de54f29dbd39c289dec90282fb163277d1508268ace5526011e9b24c9012224ba4749242fb05a23ef71e023d65f1f21ebedf7219536e42156504e206c3a6e2060a8bd1e54f1771dc8de181c7e38fe1bee489e1bc9be9d1acbc4901a88afb11a0b7863184cf9d716df969a1663f54315c306cd15445d8a1392274512f9bb55113649f5102e22a00d6cb6220ccdc8fd0c0ebcf80ae9f0620ac0996c0972905406f0e5a506486add05d070c5052bb53f0445794603ac4e0d
  | 5, 1 => 0x84ac479c83b2fde6824bf9cc7f71389f7f17636f7ec6fbf27e3ae8937cb7159f7bd9710d7b8635867a5edc72786639e777b386bb76fff52876329c8c72726dc77155acef71263cd66f9746026f1f3e266c1ad8ec6b8eaf646b7df3ac6957301e692598a5688e574b680e638c66e297a9660221b164a15e5162f9731e61c3c91d606d3d84605d35dd5eeb5f895e5ef3df5e49767d5c98b1135c0e199958ecdb8b58d1ba7d57d04bbe4db0fcae4d22c6c94ccdde5d4c57ff1d4b0354344a9985174a6d908d4a4aa3e349564618478de29c4511722043e3004942d310dc41f9c20a412d209140cc3f69406d8eb13f9212413b8bf0213a0ccca639bbb429397743b0
  | 5, 2 => 0xc3c77905c3959cd9c271b0d0c106a2e7bc134d5bbacdaa1abac13ccbba60470fb943c4f8b802b30ab61edddfb3201ccaaeee6bc8aeea724fad4f2bdaad1ebe43aa9b9c3caa00ce40a86742f6a84874e6a80f66a2a8003fc7a7ff5efba7f71eb3a77a67bca775af41a7295beaa62ed7efa5e1a1b7a5af18d2a309c78aa1e0cb14a166eb59a10db885a0e23a9ea08c300a9fc9821d9e9def1a9e1b5e8a9df2c9a49c4824579a79b7f898b11a2197798b0f9745018f96d37ecd94771a5291338fa38fc1b94f8f56db158f300bba8ee236258d430bb18bf8257c8b5938578b378a738af99c6a8967980c880fb7cf87c1e23a8768339b8673f22a85c6f87c855f0fcc
  | 5, 3 => 0xff08b8e6fcfac62cfc9f87e3fa625862f9b83f19f6a6b359f58b6482f5338ff6f3420477f2c95440f29fa60af27f7c10f040136befe11c49ef1c00edeea121ebee22b55ced8f6992ed0ac1ddea4c381cea02e7f1e982f432e94b72aae8823f7ee7b107ffe6b28bf5e4e53d2de3eb7611e33859c3e32ccdabe27a057be1c8f59ae039888ce0235f64dfdea906dee8a537de7467a8dde49d8edd76cee3dce5214eda9f2bf0d8f58376d887682ad7e0a032d7160cd8d5c4cd63d42ac4cdd3e902cecf236acece97576fcd77ab2ccd0a70e2cacdc525c9148fcbc8d6133dc861c79bc85343c5c6692510c5dd11b1c5c3aa2c
  | 6, 0 => 0x1b2a9e1d1a58471818efccdf18b9923517913134175c431d16de645816d7b5f51657cfe415cfa29315ad606d15538b3d14f4da851468faea140a4a3213ff664313df43af138a2e151357ca82133433a81330678d12f33d6d124c541f121598db11c25d541130afbf107da24d0f962cb10f377bf90e95534a0e794da50defae890dc3874f0d6dba970cfad03c0b6453460b282ada0ad37b010ab9a6b10a105bd40a03bde30968f54108f8b39008ae95950791d4bd075c861606a5e4c406a33364067cfa3d055b65f4050c2e8d04fcb53c04f83b8204c60c94046687a70407d6ef025700ba024c86cf0248a1560120eae3011b2e9400b2cf970062681a003b8c98
  | 6, 1 => 0x3f078e253e8608d13e4b8e703beb40a03b3b6bb13adf31203a7d70c3397743b0381cf2e23749e053371e626c363933fe34edaf9d34da16e834871b093479c87e34578658342ef172342bf2e9341b17c633f8d5a03377b21032d34a5630eb165430939fb72eed41ef2e8ced922e6913092db5b2dd2d75a4bc2cb60edd2c575e252c2dd6bb2a948fab2a1ab2682a087c4c299de59328f1335827e07bc5277d0ddf2714e2b125a34c44256c3388256071e0250d82d024f932fb248203b623e1b792237c373c23678f5e22d0d713227d91a8223dfc8321aa129d2156504e2135c43821232dd12040e5eb1ffa66ee1e97c68d1e82f8591e3784801c7348851c152e70
  | 6, 2 => 0x660bb42565941c5d653667d865356ba5651158b1650808fe65024caf64a9584663b7578e6384b8276352d6ca62dc01df61c1332d613f5b9260e9710e60cb5c8a6084115f606cabd25f6ed96f5f3174415eea93f75eba83c45e808d765e66b34c5e540abd5e2e70655d722c325c9703a35c50523b5be531015bc8a3795a36b5d359148f9358add89e57a5101957465f61572568c256a6fc3355cc70ec550f2d7654fc0b7154b7c8df5430a3cd541ac69953dc3d3652e456a652cc3d03509c6edd5097fb744f1753014d8b6a4f4bcbbea74baa2a914b06bf5c49ff8d3247ddb5b6465de313459640de450d31a34479b111435ae61142f3e65f4229186e408d1013
  | 6, 3 => 0x828fbf3a8237278c822ede1281d02d5a80885fea804c01418021adcc7ffc4c8b7fbf1c007f606b487ded2fcd7ceeb3c37c8fd8bb7c1c521d7bd9710d7bbda1657b6f6b4f7b2164fb7a3eedff7a279ddf79f424bf7974819178f85bfc786c489d77e7bb757675b05a764448167517cdda74d7e0ad74c9f84574b91d22746d2792725235547236b8c971d8081171aaa56a7196cd267155acef714bf4b27126184270e5847a70db994670db53be70b76d15701a11fe6f9b5c546f23f42b6f1449516ea62e056dff660d6d50135c6ca6b3576c55bf906be7a4446be58edd6bc9ac316bc0c8c26ac8544a6a252a9c68f34ca868ad2aaf685faf7d678cffbd66887665
  | 6, 4 => 0xb047a031afa561f3ae2a9f83adcbeecbac778967ac54d117abb50ed8ab5941deab26e145aa18255aa9869c7ca9188130a8f44fbea6d28896a66a4a6ea6646d4aa4fb6812a42e01d8a3f9b541a3ebe13aa2c4f949a2664891a207a696a1b569bda0df5f47a00c57339fc9821d9fb234ab9fac15269cd905209c6730b89bef36a09a643f2199374cca975ed02b9745018f9544e0b4952d936d94b8cbf594a8c44e93d7d91f9336edfa92e61e9591c98ec88e8565728e11170d8d8503ae8c966ed88ac4c3dd898a6a5f895eea5b88f189aa88f08145878422ea87353cb386c7216786bef1378680bf3384b94e4f845691e483cb91608388523583517bee82ddf550
  | 6, 5 => 0xceec2c3bcdf74deeccc6d1cccc46cd98cbcd23eccbb6425ecb741dd8c98e86a1c9725678c9294ec4c82a8908c7f40393c7d58e65c7cbd850c79e75a9c73fc4f1c68fc747c6215e31c4cf76b7c32dc496c2d9e4c6c2cce36ec26e32b6c24dd167bffa9977bf5fbafebf13a5f2bf010a46bee9b8f8bea58aa6be9f578dbdb93cd6bd3c0fb6bcace81bbc6a1305bc0d70abbb0528f0ba1286edb938f644b9225982b910a679b82815c5b812636ab7c9650db792781cb6a8623cb69d99cfb6624043b547ca64b50b2ceeb4fca918b3752502b362f1e0b3128a63b2e6745bb2ba60ccb2b76243b2867704b1e88478b1b4e60cb19e047eb107ec5eb102a410b0c4d77f
  | 6, 6 => 0xf8ca5d59f84b64c4f7fff0ebf7b5cfe7f74dd677f6a96552f60eb907f385af17f326fe5ff2d73ca8f25a1520f23a5ff6eedaafb9ee0c738cedadc2d4ed8f5369ed5a1f83ed195fd4ecd79f60ea67dd4ee9cba95ee953c3a4e8958a6fe7389a09e6c5136be676dd55e6186f17e513e5bfe497237fe494df46e351032fe2c98a02e2a423ade276c4f8e1f8a205e1e710cde0b84af2e04a1a82dff9a956dfd07442df56cbe4def81b2cddca0a6adcdf7a17dc5aecefdbced990dbb521c5db3a1942da2d3028da2b6631d814a194d769485fd740a434d62c5985d5b0d81cd4dd4ea7d487f5c1d243aa3dd1aab5fcd14da3c1d092aa63d03cddabcf624da1cf236ace
  | 6, 7 => 0xffd654bbff6bb8afff61c073fead1d26fe5281c7fe4a8b5afe046961fdebdaa2fdda1512fd56adccfd4e01b3fba38222fa6ceca2fa47524afa45a6f4fa0096f8f9fadaa9
  | 7, 0 => 0xaf7648c1ac092051a91586b6a5e25b97a4d17b18a4b57573a323d1d6a16452a8a00c57339db09a989ad404d6995ce72297d04698938a29818f6e5e9c8cba4ab68aa3ee9d87c081bc81d6f8c07f4ea5b86ed843656c68815369393e0e68c5b7706877815a643375bc61c1332d5ee01e1c5e540abd5e11b6335dcf7d955c2c0a365b4d5b5458bee1c652e90fe9523d81b051b16e515060bce14ed059404e47719d4d74c1dd4b29f2c9499f19ae494068f647bcca59473ecbde444e756c3b1a2ded36487f0134871b092af4f3c321232dd12100ebab195f7430121598db0f85a7b30ea8706b0b8b0e640a8bed6d081de5f4059932320205d3ff01fcf0900112603d
  | 7, 1 => 0xfdda1512fc3f9204fa6ceca2f71871dff6b9c127f3ab496ff34c98b7f204cb47f10fecfaef50b761edca5036ed5c34eaeaf3f0adeaadceb4ea56ee67e708ad03e702f0b4e6a9fc4be5537acfe3c1d732e335c3d3e1e6525fe054aec2e02f146adab5d8dfd543b5f3d177937fcc4b2813cc003137caed0908c85e8718bd3c0fb6b67a6c83b61bbbcbb4d3ee5bb447dafcb2ca1feab166c5eb
  | 8, 0 => 0xe3c1d732e054aec2d3b21256a323d1d6653667d836487f01
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 52
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x593d3037b5c2f3
  | 4, 0 => 0x7b5c211c4795c422146968593248068593245c3d300247b59482347b48230d47b5c4821468593d3448168592b47b5c482047b5c482245c482302468593d2946559452147b685c334
  | 4, 1 => 0x7b483d0d45c42210247b5c3d3048168320f48159320c48168592e47b683d3547b5c402145c483d0248168593246867593246a5c453647b685c2a47b5c3d174685c3d3148168592d4
  | 4, 2 => 0x6859320047b5c493b47b5c231747b59422147b42210d46a59422147b59483d4
  | 5, 0 => 0x73453d0d0c56a6859543256a5c483d1b57b683d2b0d56a5c453d1757b665c453d5817b685c2d579685c4521568593d320256a5c48451e56a685b3d1b56a685942235736859453d5683d320d0257e6859453d56a5c45211c5
  | 5, 1 => 0x817b685c3257b684a230d57b685942235685c4523075685c3d1b0757b685c462357b685a453d5776859452357b6842230d57b685c3d2757b685c4a2157b68675c32579685945235685c453d3457b68593d2b5685c231b025
  | 5, 2 => 0x7b5c4845235685d3d320257b68593b325816859453d5685c453d0a5685c211b1a57b6854320d56d5c45230c57b68594a2357b683b320d55c4845230b5685c3d2d0256d685c41235007b5c422147b5c41230c57b685b45235
  | 5, 3 => 0x7b77685c2b56a5c42211b5685c3d3432568655945235817b5c320c57a685c412356a6859231b5817b685c2e57b5c32230c573685c231b56a68453d3557b685c493d568231b1a0d577685c320256a5c45402157b685954325
  | 5, 4 => 0x685c3d2e0257b6a5c483d5685c32020157b68231b0d5817b685b3255c453b210b581685c593256a685b453b57b685c211b56a231b0d0c568231b0d0b56859452322581685945325685c211b0b5685c453d085685c3d32025
  | 5, 5 => 0x7b7768320d56d68453d0d56a48453d0d5685c45230456a5c55211b5685c45210257b68593d2d5795c45230c5685c453b0757b5c3d2b0c56d685c453b57b6859231b55c3d320c025776859453a57b5c453b2158168593d325
  | 5, 6 => 0x7b68593d3257b6a5c42215685c4a3d0257b5c54320c57b685c4823573685c3b1b568453d0d0756a5c49422157b685c473d5685945230257b5c4a230c5685c3d340257b7768593257b68453d0f56845230d0257b5c4223215
  | 5, 7 => 0x7b593d320c56a68453d0e57b68593d2e57b77685c2d57b3d320d0c5736845230d573683d1b0d57b683d2e0d57b685c231b5007b5c482346a68594521573685c452157b685c321156a5c453d1f55c231b1a0c57b685c49215
  | 5, 8 => 0x6a5c48231b57b685c320057b5c231b0c57b6845210d56a5c49453b56a5c45231757b665c45235008168593247b685c51325685d45230255c231b0c0b56845210d0b57b685f593256a655c452156a4542210d57b683d320f5
  | 5, 9 => 0x7a685c231b57b685c231d57b76685c3257b655c45215685c453d0757b685c533257b5c3d2d0c57b685c463d56a5b453d0c57b685a452357b685c231c57b685c23185685c452302579685c422357b6859452156d685c231b5
  | 5, 10 => 0x5c45230c025685c4523035816859452357b685c3d2957b775c320c5685c41230256d5c453d0c56a685c45375685c453d0957b68594a3d5685c45230a55c48453d0b57268453d0d57b77685c2e57b685b453d57b684a3d0d5
  | 5, 11 => 0x7b685b3d32579685c231b57b685c402356859453d2256a5c48452056f6a5c453b581685c320257b685c442357368453b0d5685c32230257b685f5c3255c453d0c075776859453256a5c3b211b57b5c48453d57b685c49235
  | 5, 12 => 0x6a5c484521545230d0c0b57b5c45422157b685c412157b6859452357b68593d1b57b685c3d3455c4542210b56a5c42412156a6845230f57b6a5c482356a5945230c5715c453d0c5735c45230c5735c3d1b0c5817b685c2b5
  | 5, 13 => 0x7b5c423d2157b6845230f57b5945230c5756859453d57b68645c3256a5c45211057b6859412356d6845230d578685c45235685c3d2b0256a4845230d57b45230d0c57b685c23195816859453a5816a68593256865593d325
  | 5, 14 => 0x7b69685c3257b6859322357a6845230d57b685c4a225685c4a230257b685c483d5817b68320d57b6832230d56859453d0257b5c4a3d0c5807b685c325685c42230257b685c472357b685c320557b685c3d2857b685c32215
  | 5, 15 => 0x7b685c4a205007b5c483d46a453b210d57b5c55452157a5c45422156a5c3e231b56a5c45231f5685c54320255c5545210b56a68211b0d5817b6859325685c3b32025
  | 6, 0 => 0x6a685c453b2066a5c5445320c67b685c4a45236685c5445320b679685c453d2367b70685c453d66a5c54413d0c6685c54413d0b66a685c4845236716a685c453d6685c453b320b67b5c453d3a0c67b685c45232167b6a5c3d320c6736a685c45236007368453d0d5
  | 6, 1 => 0x7b5c54453d0c66a685c543a1b66a685c413d1166a685c45231067b685c54413d67b685c453d3c66a685c3b3a1b6005c45230c0b56a685c54453867b685c453b3266a685c3d1b1666a685c49452166a6859453d3266a685c52453a679685c45412365c54453d0c0b6
  | 6, 2 => 0x6a68645c453a6706a685c452067a685c453d3a6006d685c45235685c45231b1a66a68453d2e0d66a68605c3d3266a685c45231b6006a5c4845235007b5c45230c57b6a685c452166a5c453d110c6685c453d110b6007b685c412357b685c423d2366a685c4532116
  | 6, 3 => 0x7b685c543d3266a685c453a056735c453d320c600685c453d0256a685c453a2166a685c543b1b67b6a6845230d6756a685c453b67b685c453d116776a685c231b6776a685c452d66a453d320d0c668453d320d0b66a5c543d320c6685c543d320b67b685c453d396
  | 6, 4 => 0x7b6a685c4a3d6007a685c452356a685c41231b6685c51453d0b6685c3d231b1a67b6859453d32600817b685c3256a685c51453266a685c3d231b66a685c51413d67a685c54453d6007b685c32235685c5545230b66a5c5545232167b6a6859452367b68453d320d6
  | 6, 5 => 0x7b685c45231b66a685445230d66a685c41231e66a68543d1b0d67b685c51453d67b685c593d3266a68453b230d6726a685c453d6006a685c211b57b685c55452366a5c45231b0c67c7b685c453d6685c45231b0b67a685c45422366a685c5445266816a685c3d1b6
  | 6, 6 => 0x6a5c453d2d0c66a685c46453d66a68453d210d6685c3d231b0b6685c453d2d0b67b685c45231e66a685c32231b6006a5c453b2156a685c453d1466a685c45231c6706a685c452166a685c4b453d66a685c4523186006a68231b0d56a5c45231e0c6685c45231e0b6
  | 6, 7 => 0x7b685c423d3a6817b685c45236776a5c45320c6776a685c452e67b685c3d231b6736a685c453b66a685c453d13600685c3d320256a684a453d0d66a685c45231d6766a685c453266f6a685c45216706a6845230d66a685c53453260073685c453d56a5c3d231b0c6
  | 6, 8 => 0x7b6859453d5007b685c42235736a68453d0d66a685c4f453d67b685c54423d66a685c453d0666a685c23201b600735c453d0c5776a685c3a1b60079685c452357b77685c45326007b685c3d2b56a685c4945236776a685c4538679685c54453d66a685c5b453d6
  | 6, 9 => 0x7b685c3b3256a685c45402366a5c50453d0c6685c50453d0b67b685c453d226685c453d230266a685c453d2566a685c4e453d6816a685c453a6007b685c4a2357f6a685c453d67b77685c3d3266a685c453b1e679685c54413d6685c3d3a1b1a66a685c4544236
  | 6, 10 => 0x6d6a685c45236685c453d200b6685c543d1b1a6826a685c45236816a685c453b66a685c4c452367b6a5c45230c67b685c50453d66a685c543d1b66a685c4c3d1b6776a685c452665c453d320c0b673685c55453d67b6a685c41236007b685c54325685c453d2e0b6
  | 6, 11 => 0x6a68615c453d66a5c453a230c66a685c453d2c6685c453a230b66a6854453b0d66a5c3d3a1b0c66a685c23211b6685c3d3a1b0b67b5c453d320c6776a6845230d66a685c42231b600685c231b1a5006a685c231b5685c453d380b6706a685c451e66a5c453d200c6
  | 6, 12 => 0x817b6a685c3267b68655c3d3266a685c3b321b66a685c59452367b685c453a2367b6a685c322366a685c56452367b685c3d3a1b6007b683d320d56e6a685c453d66a685c45412166a685c4a231b6706a685c3d1b67b685c453d3867b685c453d2066a68453d1e0d6
  | 6, 13 => 0x6a685c453d1266a5c5445230c6685c5445230b66a5c543d1b0c6816a68453d0d6007b68593d325685c543d1b0b6756a5c453d0c66f6a685c45236685c453d320766a685c45231967a6a685c452366a68605c452366a685c5441236685c453b230b6817b685c453a6
  | 6, 14 => 0x685c453d210b66a685c453d2866a685c3d1b1166a685c45322166a685c543d1866a5c45423d2167b685c54452367b685c543d1b67b75685c453d66a68645c453267b685c453b236006a5c231b0c56c6a685c45236006a6845210d500685c231b0b56a6859453d236
  | 6, 15 => 0x7b685c453d21673685c57453d66a453d230d0c668453d230d0b66a684532230d67e6a685c453d67b685c453d0266a683d321b0d66a5c4a453d0c6685c4a453d0b66a685c47452366a685c4532056706a5c45230c66a5c453d260c6007b685c231b5685c453d260b6
  | 6, 16 => 0x7b685c3d2d56a685c55231b67b685c453c236006a685b453d57b68453d230d66a685c231b166685c453d3a0266a685c3d320267b685c59452367b685c4a453d66a685c45432366a685c58452366a685c48453d66a685c543d1d67b70685c452367b685c453d266
  | 6, 17 => 0x7e7b685c453d66a685c4c453b66a685c231e1b600685c45230256a685c4a45206736a5c453d0c6007b77685c325006d685c453d5685c54453d026006a5c48453d5796a685c452367b6a685c3d2b67b6859453d2366a685c51452366a685c513d1b66a685c5445246
  | 6, 18 => 0x6a6859453d3a67368625c453d6766a685c452367c7b685c452366a5c54453a0c6685c54453a0b67b6a685c4a2366a685c53452367b685c3d32026007b685c3d32500685c453d075685c453b3a0b66a5c55453d2166a68675c453d67b6a685c422367b73685c453d6
  | 6, 19 => 0x6a685c4a4521673685c54453d66a5c453d1e0c6685c453d1e0b66a685c54453c6685c54453b0b66a685c231b1866a685c453a116776a5c45230c66a685c54413b67b685c54453a67b6a685c54326776a685c321b67b685c453b3a66a68453d2b0d67b6a685c3b326
  | 6, 20 => 0x6a685c453b116006a6859452350071685c453d57b685c54453b6007b5c3d320c50073685c452356a685c57453d66a685c46452366a684523210d60073685c3d1b57b77685c452366a68655c452366a685954453d66a684542230d6007b685c3d2e56a685c453d276
  | 6, 21 => 0x7b685c453d2367b73685c3d32673685c453d07600685c45210b56a68453b320d6006a5c4542215816a5c453d0c66a685e5c453d67b6a683d320d66a5c4541230c66a685c3a1b166685c4541230b6816a685c453266a684a45230d6816a685c413d6706a68453d0d6
  | 6, 22 => 0x7b685c54453c67b6854453d0d66a685c49453d6007b685c452156a685c5045236006a45230d0c5006845230d0b56a685c503d1b6817b685c453d66a54453d0d0c67b6859453d3a66854453d0d0b67b685c45412367b6a68593d3266a685c51453a66a685445320d6
  | 6, 23 => 0x7b685c45322367b685c413d2366a68543d320d66a685c3d381b67b68655c452367b685954453d66a685c3d201b6007b6845230d55c453d230c0b67b6a685c231b66a5c4532230c66a68453d110d67b685c553d326685c4532230b66a5c3d321b0c6685c3d321b0b6
  | 6, 24 => 0x72685c453d56a685c3b231b67b6a685c3d2d66a685c45211b66a685c2b231b6007b685c4a3d57b685c45232266a68625c453d6766a685c453a66a685c53453a6817b685c453267368453d320d67b5c453d230c66a685c3a231b6776a685c452b6007b685945235
  | 6, 25 => 0x6a685c4a451e67b77685c453a66d6a685c453d6746a685c453d6817b685c3d326006a5c55452157d6a685c453d66a68635c453d66a5c4523200c6685c4523200b66a6845231b0d66a685c54231b6756a685c45236756a685c3d1b6776a5c453a0c66a6851453d0d6
  | 6, 26 => 0x6a685c56453d66a685c453d0766a683d231b0d66a685c4a3d1b6685c453d320266e6a685c452367773685c453d6706a685c231b66a685c3d261b66a685c3d211b67b685c45232066a6845231e0d66a68615c452366a685c45230266a68645c452367a685c453d236
  | 6, 27 => 0x6a685c231b116685c4542230b66a5c4542232166a685c3d1b1566a685c4d453d6776a6845320d66a685c42412366a5c4c453d0c6685c4c453d0b66c6a685c231b66f6a685c453d66b6a685c453d66a685c231b1966a5c453d2b0c6685c453d2b0b60073685c453b5
  | 6, 28 => 0x7b685c45422366a685c47453d67b685c45230267b6a685c3d2e66a5c4a45230c6706a5c453d0c6685c4a45230b6007b685c452356a685c50453b6007b685c3d1b56a685c3f231b67b685c54453d67b685c4c453d67773685c453265c453d3a0c0b6685c4523210b6
  | 6, 29 => 0x736a685c3d1b6
  | 7, 0 => 0x6a685c453d326000073685c453d500776a685c45326006a685c3d231b6006a685c453d2d6006a685c45231e6006a685c45231b6006a685c51453d66a685c54453d1b7006a685c55452367b6a685c453d2376a685c5554453d70073685c453d3266a685c453d3a1b7006a68453d320d6006a685c543d326
  | 7, 1 => 0x6a685c544c453d76a685c54453d3b7736a685c453d327006a685c453a236006a685c3d3a1b6007b685c453d3266a685c54453d3a7006a685c453d386006a685c453d206007b6a685c45236006a5c453d320c600685c453d320b67b6a685c54453d7006a685c453d2e6006a685c50453d67b6a685c453d3a7
  | 7, 2 => 0x6a685c5451453d7776a685c453d3a700736a685c453d600007b685c453d5006a68453d230d6006a685c4a453d600706a685c45236006a685c453d266006a685c453d2166a685c45413d23700006a685c231b5006a685c5445236006a685c543d1b66a685c55453d32700756a685c453d6006a685c453b236
  | 7, 3 => 0x6a6845230d5006a6854453d0d600006a685c4521500816a685c453d6006a685c45412366a685c45423d237006a685c453d2366a685c5445413d700007b685c3d3257b6a685c453d327006a685c453d1e6006a685c54453b600776a685c45236006a685c453d1b6006a685c54453a6006a685c453b3a6
  | 7, 4 => 0x6a685c54453d6006a685c4c453d6006a685c453d2b66a685c45423d3a76a685c453d231b7756a685c453d3a7006a685c45232066a685c55453d23700776a685c453a6007b685c453d236006a5c453d230c600685c453d230b6006a685c4532236006a685c3d321b66a685c50453d3a76a685c54453d327
  | 7, 5 => 0x685c54453d0b6006a685c5445326006a685c54413d6006a685c453b326007b685c453d3a6007b6a685c3d326006a685c4a4523600706a685c453d6776a685c453d327006a5c453d3a0c6006a685c452321600685c453d3a0b6006a685c454223600006a685c4523500006a685c3d1b56a685c5445423d7
  | 7, 6 => 0x7b685c45235006a685c453d116007b685c54453d600006a5c45230c50000685c45230b5006a5c54453d0c6
  | 8, 0 => 0x6a685c452356a685c54453d66a685c453d3a66a685c453d236006a685c453d56a685c453d326
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00cc0ccc0ccc03300330133013300cc00cc00cc00cc00033330000333300000000cccccccc000000023232323000000004ccc4ccc000000013133333000000004c4c4c4c0000000113311330000000044444444000000003330333000000000c0ccccc0000000030303030000000008080808000000001010101
  | 1 => 0x4040cccc4040cccd0101010101010100ccc0ccc0ccc0ccc3033333030333330c0c0c0c0c0c0c0c3030303000000000c0c00000c0c00003000300030003000808cccc0808cccc2020202020202020800080008000800133013301330133040c040c040c040c1013333010133330404040404040404033333300333333
  | 2 => 0x808000008484000202000002020000080008000800080020000000200000004c4c4c4c4c4c4c4d3131313121212124c4c4c4c404040413130000131300004c004c004c004c0113311331133113344cc000044cc000111133331111333344444444444444451111111101010104444000044440001100110011001100
  | 3 => 0x8c8c8c8c8c8c8c8e323000023230000888888888888888a22222222020202088880000888800022002200220022008800880080008002200000022000000848484848484848612100002121000080cc00cc80cc00ce0202020232323238080808084848486020202020202020808000008c8c0c0e020000023230000
  | 4 => 0xc8c0c0c0c8c0c0c3230220032302200c8c00000c8c00003200320032003200c8000000c8000003131313131313131c4c4c0c0c4c4c0c3131000031310000c4c0c4c0c4c0c4c3100310031003100c0c0c0c0c0c0c0c3030303020202020c0c0c0c040404043030000030300000c000c000c000c003000000030000000
  | 5 => 0xcc88cc88c888c88b320202033202020cc00cc00cc0ccc0f300330033003300cc00cc00c800c803300330031003100cc00cc00c000c003300330022002200cc00cc0080008003300330011001100cc000000cc000003232323232323232c8c8c0c0c8c8c0c3232222232322222c8c80000c8c80003230323032303230
  | 6 => 0xcccccccc44440003333333311001100cccccccc40404043333333303030303cccccccc04040407333333300000000cccc8888c8c8888b333000033330000cccc0000c8c80003333000031310000cccc0000c0c00003333000022220000cccc000088000003333000020200000cccc000044440003330303033303030
  | 7 => 0xccccccccc8c80003333333332303230ccccccccc800c803333333331313131ccccccccc0c0c0c3333333330300000ccccccccc000c003333333330000000cccccccc8888888b333333322220000cccccccc88008803333333322000000cccccccc80808083333333320200000cccccccc80008003333333311111111
  | 8 => 0x3333333333000000ccccccccc8c8c8cb333333332323030
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffff943effeffff7ffffffe4dfffffbf7fff842cefebf9f3ff7fff644dff7fbf3eef842cefebd9f3cf7bf6644d7d5a7a7fff001c1b413443fbf5fbc01cfabdc9dbdf50b734546e5cf7e4bdad96abadc0db5d50b314546e4cf5c4998d92aaadc9dbdf103634446e54f7e4bda496aba9c9dbdf101630442e54f7e4bda496aba9c9dbdf101630442e14f7a4bda496a3ad895bdf002424406850f764bd2404ab200959de0004200020107324ad2004a32dc9dbdf103634446e54f7e4bda496aba9c8dbdf101610442e44f7e4b98496aaa9c0db5d101210442e04f584998492a2a9c08201101210440e048480108492008000595c0000000020007104890000a22
  | 1 => 0xa7b7fff801c3b4b3473fbf5ffe01cfbf0190082800c220a00300221246004414fffffff943effeffff7ffffffe4dffffbfeffff141e5be53f47fffffbc4dffebbc6ff7d141250e52f07fd9edb84dba6b2062420040040a10103081a4200490411848000140240a40b04040a0004c3040040c110101210042604308409809282abfaffff141e5bc53e47fff5fbc49efebbc28201141250c40e07848050849a04804080001012100406040080008092008fbf7fff842cefebf9f3ff7fff644dff7b867f7d040040e12903fd1edb0449a63a7e7fff001c1b613543fbfffbc05dfab0047d7c000000212100791e8b0041a23fff7fff843cffebfdf3ffffffe45dfff
  | 2 => 0x40000006be18410c0880000001b2000040000006be18410c0880000001b2000000000006bc1001000080000001b2000000000006bc1001000080000001b20000bdfffff941e72ef2f37ffbfffe4dfe7fbdfa6a3941e72ef0f378ebb76e4df45d21f24a2840c62ab01330a3b66604d4551858000940260ae0b34040a0424c3054040c110101210042604308409809282afbf7fff842cefebf9f3ff7fff644dff758500008420e4aac9b0040a042441054a7f7fff801c3b6b3573fbffffe05dfbf01d7dfe800c222b21307b3faf6045e3701d24a2800c222b01300a3b26604541500500008000202a0130000a04204101400041100000000020003004090000822
  | 3 => 0xfe6ff7d7ff3ddf5ffcffddedb9ffbbeb58480007fe3c4b4cb8c040a001fe3040fe282017ff3ddd4decf84c0509fba1c862200006fe1cd90d0cb0040401b281c058080007fe3c494ca8c0400001fa204004080007bd31014060c0080009bb200800000006bc1001000080000001b2000000080007bc30014020c0000001ba20004247d7c6be18d31f1c8795e8b1b61ba340400006be18430c188000a001b61000fbf3eefefedeffbd9fbcf7bf67f6d7d5de0db5d7bf39d54feccf5c4999fb2baa420595c6be18d10f0c87144891b20ba242000006be18d10d0c80040001b20180dc0db5d7bf39454ee8cf584999fb2a2a58080007be38414ca8c0400001fa2000
  | 4 => 0x4398082fbefaf1ed2fc0261247ba65944418000fbf3b41ec6bc008004bbb201c4018000fbe3a41ec2bc0000043ba201404080007bd31014060c0080009bb200800080007bc30014020c0000001ba200043d7dfeebedaf3bf1f87b7faf7b65fb743d0082ebedaf3ad1f8026b247b655944050000ebe1a43ac1b8000a043b610144394192ebedaf1af0f832652d7b24db600041106bc1001020083004091b208224390082ebedaf1ad0f80261247b245944300000ebe98f1ad0e80041005b205840390082ab4cab0a90b002212472245144010000ebe1a41ac0b80000043b2001400000006bc1001000080000001b2000000000006bc1001000080000001b20000
  | 5 => 0xfe282017ff3ddd4decf84c0509fba1c842080007be38d14d2cc0040001ba21809c0db5d7bd310542e0cf584999fb2a2a040c1107bd31014260c3084099bb282a04080007bd31014060c0080009bb200800041106bc1001020083004091b2082200000006bc1001000080000001b2000004080007bd31014060c0080009bb200800000006bc1001000080000001b2000000041102b4000002000300409122082200080007bc30014020c0000001ba2000ffb8283ffffffdedeff86e174ffbe5dc5b98082ffefef9edafc0661247fa65d4fe38201fff3fddedeff84c054bfba1dc5818000ffe3e49ecabc0400043fa20544798082fbffbf1ed6fc02e124fbb659c
  | 6 => 0x2372420af48ebab91b3081b4672695552366530af48cbabb1a3381f4b5269d6723f24a2af4cebab91b30a3b66726d555bf6ff7dbf5adbefbfa7fd9fdbd6fbf6f2367d7caf48cbabb1a3791fcb5269f672362420af48cbab91a3081b425269545fe78201fff3fdfedfff84ca54bffb1dc5858000ffe3e4becbbc040a043fe30545858000ffe3e4becbbc040a043fe30544050000efe1e4bac1b8000a043b610544050000efe1e4bac1b8000a043b610545848000ffe3c4becbac040a001fe30440048000ffc3c0be83ac000a001be30444040000efe1c4bac1a8000a001b610440050000af40e0aa81b0000a0432610544398082fbefaf1ed2fc0261247ba6594
  | 7 => 0x7b7a420ffebefbfdbbf0c1b467feb55567fa4a2ffffffbfd7ff0afb66fbff5dd276a420ffdbdbbf97af089b42dbfb54d63f7dfeefedefbbf1fb7b7fef7b6dff763f24a2efedefbbd1fb0a7b667b6d5d56372420efe9efbbd1bb081b467b695552362420efc9cbbb91ab081b425b695452362420efc9cbbb91ab081b425b69545ff6a621fffbdfffdfef8cdb52dffb5cd7b6a420ffebcfbfdbaf0c1b425feb545276a420ffdbdbbf97af089b42dbfb54d236a420ffcbcbbf93af081b425beb5456362420efe9cfbbd1eb085b425b695c56362420efe9cfbbd1ab081b425b695452362420efc9cbbb91ab081b425b6954523f7dfeaf4cebabb1b37b3fef726df77
  | 8 => 0x236a420ffcbcbbf93af081b425beb545fffa6a3ffffffffdfff8efb76ffff5dd7bfa4a2ffefefbfdbff0e7b667fef5d5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8080000d42400612c1000008024c0a008080000d42400612c1000008024c0a0000000009424004120000000002440200286f885299a7b18d147eb611b831c5ab94a1008deae35636e509120a12dd4ab080a1000dc2601616c1080208125d0a809480008d6ac34632e501100a02cc4a3094a1008deae35636e509120a12dd4ab09480008d6ac34632e501100a02cc4a309480008d6ac34632e501100a02cc4a309480008d6ac34632e501100a02cc4a308080000d42400612c1000008024c0a0080a1000dcae31616c5081208125d4aa08080000d42400612c1000008024c0a00000000000000000000000000000000008080000d42400612c1000008024c0a00
  | 1 => 0x3e6fd8f2b9b7f1ad3c7fb693fcb3c5bf3640d0a22893c0a02c013082e4824434c990274d574c2e53d3e6c96d034cba4be9ffaf5fdfefbfdfd7feff7dbb7dffebc990274d574c2e53d3e6c96d034cba4b49102740150c284112e6c9650100b04bc190270d46480e52c380496c034c3a40c9902744150c2a41d3e6c96d0108b84b686fab5299afb18d14fefe35b931e5eb48002340100c000100c2c8250100a04848002340100c000100c2c8250100a0488190040d47402e52d3240148024c1a038190040d47402e52d3240148024c1a03a9ff8c5fdfe7bfdfd77eb759ba7ddfab8190040d47402e52d3240148024c1a03286f885bdbe7b59f147eb611ba75c7ab
  | 2 => 0x8080000d42400612c1000008024c0a0000000000000000000000000000000000002f08108020110c001806101831018000000000000000000000000000000000ffd0f7ef7fdfeef3ffe7f9efe7cefe7f7f50f7e23d9fe8e13ee7f9e7e582f47f7f50f7e23d9fe8e13ee7f9e7e582f47fd79077ad66584e72eb8149ee47ce3a54ffd0f7e63d9feae1ffe7f9efe58afc7fb7d0d4af6fd3eef2ff2531cae6ce5e37979054ad66504e72eb0101ca46ce1a14bfffdcfffff7ffffff7fb7dbfeffdfbfb7d0d4af6fd3eef2ff2531cae6ce5e373750d4a22d93e8e03e2531c2e4825437979054ad66504e72eb0101ca46ce1a14b7d0d4a62d93eae0ff2531cae48a5c37
  | 3 => 0xc9bf2f5dd76c3f5fd3fecf7d1b7dbbcbc190270d46480e52c380496c034c3a40482f2b50902c110d00dace351931a1c8482f2b50902c110d00dace351931a1c840002300000800000080482401002040482f2b50902c110d00dace351931a1c8482f2b50902c110d00dace351931a1c84000230000080000008048240100204081bf0c1dc7603f5ed33c07581a7d1b838190040d46400e52c3000148024c1a000000000942400412000000000244020080af081dc260171ec11806181a7d0b8080af081dc260171ec11806181a7d0b80002f08108020110c00180610183101808080000d42400612c1000008024c0a008080000d42400612c1000008024c0a00
  | 4 => 0x766ffbb2a8bbd1ac2c997eb6fdb365f45e2f7bf0b03c512d28dbceb75db3a1dc560073a020184020288148a6458220547e6ffbf2b8bfd1ad2cdbfeb7fdb3e5fc560073a020184020288148a645822054b7ffdcbfeff3fffeff3d37dafeff5fb7b7ffdcbfeef3dffeef1937dafeff5fb4979054ad66504e72eb0101ca46ce1a14b7ffdcb6adb3fbecff3d37dafcbb5db7b7ffdcb6adb3fbecff3d37dafcbb5db7366fd8b2a8b3d1ac2c193692fcb345b4226fd8328030918c08182690fc330584364ed8b22893c1a82c113492eca24534160050a0201040202801008244820014366fd8b2a8b3d1ac2c193692fcb345b4160050a0201040202801008244820014
  | 5 => 0x7f7ffff2bdbff9ed3efffff7fdb3f5ffd7bf7fb4a4385b6ceb994ffe5dbb39d4fffffffffffffffffffffffffffffffffffffff6bdbffbedfffffffffdbbfdff7f7ffff2bdbff9ed3efffff7fdb3f5fffffffff6bdbffbedfffffffffdbbfdff7f7ffff2bdbff9ed3efffff7fdb3f5ff6b7fff72953cb9cd1afeeff5fd33b5cf6b7fff72953cb9cd1afeeff5fd33b5cfffdefff63d9febe9fff7fdffedaafd7fd79077a424184a60eb8149ee458a38547e6ffbf2b8bfd1ad2cdbfeb7fdb3e5fc766ffbb2a8bbd1ac2c997eb6fdb365f45e2f7bf0b03c512d28dbceb75db3a1dc560073a020184020288148a6458220547e6ffbf2b8bfd1ad2cdbfeb7fdb3e5fc
  | 6 => 0xffdeffff775ceffbfbf7edffefeebf5fffdefff63d9febe9fff7fdffedaafd7f7f5efff23d9fe9e93ef7fdf7eda2f57febdeff7f575cafdbdbf6edfdef6ebf4febdeff7f575cafdbdbf6edfdef6ebf4f6b5eff72151ca9c91af6edf5ed22b54f5f3f7ff0b43c596d2adbcff75db3b1dcd79077ad66584e72eb8149ee47ce3a54571077a0241848602a8149e645823054d79077ad66584e72eb8149ee47ce3a54571077a0241848602a8149e64582305443107720041808400a8049e44502304443107720041808400a8049e44502304443107720041808400a8049e445023044d79077ad66584e72eb8149ee47ce3a54f7ffffb6acbbdbecef997ffefdbb7df4
  | 7 => 0x7f5efff2351ce9e93af7edf7eda2b55f7f7ffff2bdbff9ed3efffff7fdb3f5ff7f7ffff2bdbff9ed3efffff7fdb3f5ffffffffffffffffffffffffffffffffff7f7ffff2bdbff9ed3efffff7fdb3f5ff7f5efff2351ce9e93af7edf7eda2b55f7f7ffff2bdbff9ed3efffff7fdb3f5ff7f5efff2351ce9e93af7edf7eda2b55f6b7fff72953cb9cd1afeeff5fd33b5cf6b5eff72151ca9c91af6edf5ed22b54f6b7fff72953cb9cd1afeeff5fd33b5cf6b5eff72151ca9c91af6edf5ed22b54f6b7fff72953cb9cd1afeeff5fd33b5cf6b5eff72151ca9c91af6edf5ed22b54f6b7fff72953cb9cd1afeeff5fd33b5cfffdeffff7fdfeffbfff7fdffefeeff7f
  | 8 => 0xffdefff6351cebe9fbf7edffedaabd5f7f7ffff2bdbff9ed3efffff7fdb3f5ff7f7ffff2bdbff9ed3efffff7fdb3f5ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa20600010418000208280004104000082060000841800010828000210400004206000000180000002800000040000000600000008000000080000000
  | 1 => 0x1420c0002841400050820000a103000122080002041800040828000810400010206000184180003082800061040000c20600014418000288280005104
  | 2 => 0x9820800124410002408300048104000242080004441000080820000e1060001c20a0003841000070818000d1040001a2060003440000060830000c104
  | 3 => 0x30a2408060488100c071020180c20403014408060088180c01102818022040300440605120818042410300091104001182080014441000268828004d103
  | 4 => 0x901c40812030810240510204802204088144061012480c1c0110303802205070044080e00880c14071020280c2040500440c0a008814140110202802203
  | 5 => 0x2889040851038810a2061021440a20428808408510088109a03102934062032680840a4d01080c9a01102934022030b0a24081434481024269028484d203
  | 6 => 0x22a26102454482048a80840914018811a8011023440420568808406d000881928289022404d2054800a40c9000880caa091021444c204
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
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 131 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 131 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 131 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 131 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 131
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
  | 4 => 16
  | 5 => 300
  | 6 => 814
  | 7 => 151
  | 8 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfcfac62cef198924c91da0d1b602fe8cad58d227ac1476067b8635866e297fd46da4f87e68350a1023d65f1f1fa12f8e14bcad240eaae2b1044d1f88019ff68d
  | 5, 0 => 0x34871b093485f4e83419f51b3388187232fc0513325b455431368a2d2f8e136a2e7f491f2de2902e2d8041c52d75a4bc2c26fcc62c102ce22988806b2974d06d27e501d4278b5b1c275efd342714e2b125c70bcf24249e0a23678f5e21d1645921aa29d81fe8829a1e97c68d1e86d9e01e4005e61e3ea0381d64ec73197ac39718ee1bb518b9923517fb30b6176685f514f43aef146b0285133433a8131ad2a012a820491225534311c25d54114ab26d1130afbf111a6f3910e1e29d10a49c600f09fd550e95534a0adc28b209a033d409503337077cf90405851e54042cdfa703f026fd03c3be5902dee15602b355f200f5abb800e5ee16003b8c980035fd57
  | 5, 1 => 0x65b0464a653667d863ee962162dc01df62d0232b626dedae61c1332d615339ac5efd2c115cfd568c5cc57bd75c13bc965bc8a3795a129a4059148f9358b89f82582c8c235679356c55c511a55572b6a654b7c8df54404c4c534ae08b52b6687e5180ea485097fb744f1753014e61a3284cdb34074c4e17494c3f265a4b03174748ea810c47ddb5b64681102345c3a9f045c26f39459640de456d84334479b1114441741443e2c35c43ccfc3d4394f9f542509dd441ca2d2141773b1440544fc33fdb5dab3f448b5b3ee7007b3ea21b4e3c9d8fd83c385c983bd4d7b53aa601443a6b7d5e394b79093856de1837c6ac90373f247536be2a0b368d606a367fbd94
  | 5, 2 => 0xa5640286a4e70a7fa4dc2004a3d6dfa1a384cf45a2ce1e96a24f342aa1d53963a191ed15a00c57339ed5cb0d9c3dfc339bf05bcd9be9739f9a89475696b8ee3094b8cbf594a8c44e944696639399e3e99336edfa9335688892a54065922eedb09009e3f08fa5de938f3491e58e3d3bef8b84ec7a8ac4c3dd88f189aa882092f286bc28b78546095f85384eff84108dae82b84f01826df7fb80b11aa77f4ea5b87ca322997ada4eb279d669267517cdda74b91d22736a752c73489f2171713c3570d14beb6e04e1786d6934ed6d5c17406cbf849d6cbef0566c6b2a406bc0c8c26b20111f6a11e7756a0adc7069f6d02469a832876621c36b660178ca65d3f550
  | 5, 3 => 0xd811f63bd77902c7d6845f43d62c5985d5e46dafd47ffa7ad254c07bd1c1ca95d14a3c86d1306887d08be3a7d0230d8fcf640b58cefa400ac9ffce11c98e86a1c9027342c84ab801c80316e3c70ad184c4593ebdc32dc496c305206bc14fee51be4d7b6fbd062672bb17ea3bbb112cd4b931709eb8100f4db722eeb7b65fca56b6563a13b5dd575cb56675c9b50b2ceeb4fca918b4b06ac9b414129bb362f1e0b3128a63b3116442b308e9e0b2a56475b2867704b102a410b0f27b2db0911773afeb599baf7648c1aef4d26baeea3562acf3beb0acd19f27abfe8c11aaf8d4f2aadaa62aaab26c20aa305568a9a98d54a91586b6a8643990a670712ea63d42ea
  | 5, 4 => 0xfdda1512fd81e971fd4e01b3fcad772bfc5237cffa86b4bbf9163871f8b226a5f8334091f71871dff6b9c127f68c5e80f62dadc8f4bd2fc7f254fb3df1f5e486f083342aeffcab8fef5cbb45ef3935cbed8f5369ed83cad5eb4af3f7eae4366eeac13e1be9f311c7e9ab8079e8bb3ee2e8285ec3e7dc760ae4dca5e4e46e03c4e4509285e4116affe3c1d732e3a97d35e37a4c1ee335c3d3e0c8db1fdd16b8f9da49c4d9da2d3028d89e099ad887e32c
  | 6, 0 => 0x10aec065109d7f541082ca66107b06821002e6fb0feef3230fbe106d0f85a7b30f4114950eefe14a0eede66e0e8801b10e2d19890d14f4620ce438740c6f0cf00c1d09270b8b5d2b0b8b0e640b4bba370b4834000b0a0d470afefb050aa5153e09ec47b3099fbfb70999bde00984c6ef095d4e6209310e2309099b1608e0528a08b7a6f208930f90085fb0c2083381dd07af7895074fa9fd069d6b4f06837669062ddef505cb228a05993232046e9c000454e5f204341b5703fc830603fa344102fb182402c0097f02a7520e029e9db002822da801fcf09001fa9aa101c55325012ca4160112603d0106f93800ec6a2800878b2700541edf0047043e00006513
  | 6, 1 => 0x2a82be312a60e2bc29ddfa7a29dca44d2983ef24292b96652870b65226c5a0d126460bbe2570b9b324cec29b246dcaf12433cda023b7f5d7235c4f2b2329fa6322dc426021cdefd0217fb9ba2100ebab2020f11d1ff5542b1fd668481f8b2de01ef0ebb21ee1a9111e48fa021e3ea0381df1f33f1d65dfe01d61377d1cfd437f1bce19e61b9bbe8b1b82312d1aa8d0151a404ce91a15326519fbe32c195f74301944d73e1929336c18f476cf18d360d118837a6c18768a37185ad8a4180947181756a91c170a22ce168f7f0f167cc2c3158bc83a14eebcbc149b978f1419c38313e2e65e1320f15a128f75c211c1d73911830708116326811116768010e8f32d
  | 6, 2 => 0x4116cdf840bda86c40a3b386405e499e4004f0533fc98de63ee853633ee689ae3ea37e6d3df4d4423decddb83d0d2ae23c796ab83bfb07063bd7cf943b19298b3a1d25ab3a13076f39412be7390efd9138d45f0e3872591c386dd23e3856de183848117737d9aa0d37bbfe183732628f3692d14136487f013618bea63599c8e63537f8993511f2db34b52b0734abe53a347a28ff33dea2d533720f1b33054d3b32e5fbbc327939dc322c839b31a0703c318b63f031430c2d30ead9672f8f29322f3fda462f2426962ed2432c2ec86fcd2e3fde392d2fa41f2d299f7e2cfdb5162ce88c152c657eae2c19f4872baa31592b912c7c2b5891d92b24b1692af4f3c3
  | 6, 3 => 0x537ed69b53424e40534194a053273b71531d45d153098ed552e37d1c52604f57523d81b05204fa0351b16e51516c606351072e9d50a5caf8506b030a5060bce15019b7994fd6fd164fc493914fa482f14f6591ec4f5036794ef2f0fb4d74c1dd4d41b4924d1d8b1b4c9261e14b5b4a0d4b29f2c94b1a0b6d4b0317474af7cf884abdd9484a9ddf6a49a76712499f19ae494d8c10494511ae494068f648d1d0a6488e9346488497fe473ecbde466bdf45465be7e84637ada746311eac45ab9a48456ca1674530fa39444e756c44460e5c440ee24e44099ede43b9fafd438ca306437d8b7f43008fa74221369f41e3631441d05fc54177c5c14149bbcb412fc6e5
  | 6, 4 => 0x646ea94264004f9b62dadcb262bc2c99620abc30619e0c4a6195108b615709be611bfb19610858a46091ceba60728b37604feb87603bf5df5fff102f5fc315e75f3e9b105ee01e1c5eaafca55e86dfcf5e5e4c3c5e21dcbe5da4e0e65da408b75d23f61c5ca835075c7cb1c25c2c0a365bd6db065b9ff6d75b61f9ab5b4804c55b22d02b5a95668b5a6ae4cd5a681b715a129a40598e4854595dcf5f59414839593e385358b534da586ebc45586b88935842d63c57b936bc579ca9095774eda05760398b574216ff573df851571e44ee5690511c56848cfb561344e655c338d155a1cd22556225e65509b3a454a056785489a33d548661925441a5c05421a0ce
  | 6, 5 => 0x7a4d92cd7a09b91f79deb99079b673ec7961ee3678d5dad778c0305778bcd549788d02857843c5ea782e51cd77d7040a779422d476d0f661761bee3674e8e1f874d44edc74a3baee744bcd4e73e4ecec73bc7e2673773e92736e48107352e0c7732f9ad27298d9a3728a107c7274850770c7678a70c72ceb7085eca7704f405f703d27fd70235e05700427426fb4c19f6f82a4e36f7ca5436f766de26f52cb3c6f46ac7b6ed880526ed843656deed8216ded8f916d5f81be6d24917b6ccab9e86c6881536ac862f86a65188d69393e0e68afc54b6877815a6762090f6711cf2a66c80b756685bbcb6651368a65ac7140653667d86513c231650c26e7650bbeb0
  | 6, 6 => 0x8cff9f0a8ba063bc8b2293fe8b14505d8af957958a3b9be589d3a35a897288e3890d554e88b9c3c388b7dc9a882b52e3871de16f861b729a85a8abfd850286618424a18c83ca911283988e2d836f2b47834ede7a8339e3cb831b47fa82e0554c82a134bc827b89de8260face824155438214bb3981d6f8c081c683ad8161533d812a0d0a81205e3c80e049557ff3d26c7f9dcf977f6599de7f4ea5b87ec2d7627ebbd0217e8bd46d7e881a727e6486917e3681337e189dd87e14b1ec7dffc10e7dbfabec7da426277d1812c87cf6abe67cee1c6f7cc1f5777ca0d9757c6a98877c3128037bf065337bce1c077bc7a4607b82f2617acb015e7ac136d27a6869d7
  | 6, 7 => 0xa35ee637a323d1d6a302c587a27d261da19dfad0a161b2b4a0299cd4a010e5639f8c5b059f0047a69e473a4f9d6060569d3cee3d9c3dfc339ae47cc19ad404d69a6907759a272de59a25dbd799fbd4bb99e3de1e99c77e8e99c3deea997dd7be99688b0c995ce72299574d219918bd15990d267498cbbc4398cb39c297d0469897b4a2c697443339971257e396fcf17e96722525961028359508321d94cee2b594c9e0f594a4f8339451e6dd9412f8a793be113f938a29819322696b92e927fd92a54065925d83d3920effa291f50abc91ef972891ac60b49153e0bb90d7eca1906471f090342c16900e76629009e3f08f8079988f6e5e9c8e355f3f8d7ea37a
  | 6, 8 => 0xb562a9aeb4ec42b6b4e69fc1b4d3ee5bb447dafcb3deb73cb3b539e9b3a11441b36f8b01b36186d4b3409a61b3375494b3059859b2bd1e92b25e6ddab239087cb104a936b0f1dd91b02c1017b02bdf96af7648c1af2a4383aeea3562aebeb5e9ae40ee6aae1a988cada26761ad8e852dad00c4c9acf14e0daccb4d93acb381cfacade7ceac6815baac55e4e0ac092051ac07d508abe385f9abc3a638ab8f430eab58fe01ab3062bdaac8308daaa72a53aa068c10a91586b6a8c1066ea7d5f3e9a757f1d1a73c7630a717dceaa6e0c42ea6821376a61fb6e2a5e25b97a57fba1ba54631d5a5462523a4d17b18a44567b9a43ea088a414645da3f79546a3b60714
  | 6, 9 => 0xc9a57ac7c99d7d69c8976d22c88de013c85e8718c83d3a6ec832d66cc7de89b6c7ac3e4dc74e4a25c6a00d12c5ca3b38c5ba9f02c5a1ddf9c56afaadc53e27d9c43709a2c3bc6993c344b8bcc2be4c71c2a4578bc29a51a8c2456a57c208fad9c1ca31ebc18bff01c17980f9c1713339c1557e78c13e1e8cc1128281c05b1a54c01da115c00bf052bf4917c6bf2f22e0bea16a92bdc782eabd7d9a0bbcc45e89bc9f4f35bc6c2163bc35942ebb989a3cbb91b651bb4c81d4bad50313ba867660ba5a61ecb9fa6301b97ec1c5b8da458cb7d71301b79a6cebb77aab1db77374ecb70e598cb6ac893fb67a6c83b674f44cb6476d72b61bbbcbb6006d93b5bdd1e9
  | 6, 10 => 0xe37f4cd6e335c3d3e3175bd5e2ecdce2e28a3f17e27ce94ae208a9ace16f7d74e054aec2e02f146adfd2dce2df4cf669df19718cdefdfa91deb323b4ddf9c131dda09adcdcd68a51dcbd37f1dc51e6b8dbe26fcbdba9ac01db56710ddab5d8dfda09240bd91139afd8f38acbd8b288f7d87c9914d7e93eb9d73f7ff3d6ce4596d6bfe655d5a9b448d580b329d4cce108d3b21256d210ff83d1b2aacbd1721c67d16eec76d0debde8d0c4c71fd08be3a7d063136ecff7cfbdcf929df7cefedda1ce626c70ce6018dcce2d033ecdbbefbdccd2e0f7cccfdab3ccc98838ccbb6ac7cc9e836fcc003137cb6232a4cac21cb6ca9256e0ca521f6aca46614cca0323ec
  | 6, 11 => 0xf596beeff53953dff5033f66f4ce16bff4a75d90f4929178f41b4a31f3ab496ff34c98b7f300e757f2ec4f5bf2c99a06f256cf10f24fe464f204cb47f1ff73b9f1a0c301f10fecfaf0ebcd70f0bb3d21f0abe195f0519edcf04d10f8ef82f39eef5cbb45ef50b761ef4fcd3cef28010ceecf00b7eeaecd5fee96fe63ee22ba00edca5036ed8d8c2eed787629ed5c34eaecee5b62ecb55d3aec32997eebef92d5ebcacce7eb3fd966eb014306eaf3f0adeaadceb4ea1c90f8e9ca0698e7ad1545e75126cae72101e6e7146636e702f0b4e68852d7e6847fb2e561650ae5537acfe5124593e5112b25e4dca5e4e4c76770e4a5c732e4509285e430bd3fe3c1d732
  | 6, 12 => 0xffe45a55ffd72307ffc0ee5cff18b6cdfedfdc63fe858e6efe6b3c8cfdf10938fda5b8a9fd9bc0fbfd943bccfd7a46e6fd64f5d9fd4e7e01fcefe43efcc1f08dfc8b3068fc5deb39fc3f9204fbf07324faa4ff3afa8ba81dfa598b61fa0c502bf9ea6636f9e72863f9c5e7f4f967373cf9406e5bf92f2fbdf8d89f87f8c116ecf8aa157cf858fcbff7f8eda3f7d8f2dff7b8d8bcf74b9fb1f71871dff6b9c127f68c5e80f66e977af64c7153f62dadc8f6184b94f5bed4ff
  | 7, 0 => 0x66c80b75653667d8649c40aa63a4a6ba58b947c55732413c57020a4e4c1c455a472e055f4637ada744460e5c44099ede438ca306433ec29142ca85374149bbcb412fc6e5409c766e4096061c401f7a963ddc935b3dc29e753bfb07063a33bd14399b0e05390efd913848117737da229e3627e8cb3537f89934dae90733f9da02337cde2a33054d3b3139f6ef3120020930ead9673004e6ab2f9824cb2f8f2932289b38b228384c9b2673c9ce26460bbe22f5885f2100a2811e4218c01e3ea0381b8e04da1acbddc71944d73e1850e3071450d9ba119f7c540d0dde120d0d1e2f0a2114ba0599a84b03a80900036b998202ee9daa00abb66f00a1405b0091c189
  | 7, 1 => 0xd3b21256d21a5b9ecf7d53b5cc9e836fc7ac3e4dc5ba9f02c57e2f84c50133acc2be4c71c2a4578bc1ca31ebbe5d097bbd5303dcbcc31c1bb9bca21db99876f9b79a6cebb6ac893fb4e69fc1b479dde1b42d447bb1ba6d0faeb2b205ae1a988cabc7f008aaad701caa55eb51a78aa80fa70f0fe9a67660daa664eb58a4c4297f9f6683e59e0ad3b099574d2198be5576969046ad96134ad595ea24b194c1b63c94631e2893d0639a93b66eb491ef97288f7c96298cff9f0a8b622bdb8aceb94689478845858bf50a812c2c8f7f6599de788d0285782e51cd775dd8ee76fc678f761bee367435e8ff70235e056d7c93306952295a6921a5eb6888f6dc6711cf2a
  | 7, 2 => 0xfe6b3c8cfdf10938fb7b4988fad67edcf7aa0c1bf75822e7f499f33df26747dff21302d4ebddf4f0eb41a4efe8865fd0e7ad1545e7146636e66f4d47e43fecd5e3a73dc6dea8d90cdda09adcd8c16ed4d79d5069d74161eed704a15a
  | 8, 0 => 0x390efd912f8f2932
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x44b512244891226a1aaa26289116
  | 5, 0 => 0xd689880055672201491373d45d500c883b93e26a850c151310080305b14caa7af540a1041c054aa55d59455286444042a212285496da3382
  | 5, 1 => 0x961323a0355c30a8e7459041ab800559d13455c48ad196a89628805c63a013561501228b35100009ea28755eaa50f8872d721eec80756be5
  | 5, 2 => 0x4036a204e5164016d13c158c0161c06b8301a2f56bee51029f5b1c2448830944573b2d154ab9749d130c20143a0c0abd60c8abd1ae89281
  | 5, 3 => 0x2d8aaa20f88551732f01e908ab54b15daecaf55116ab5c3436a07222b201135cf998d7008aad5055c043450513b4e57105450b313d228535
  | 5, 4 => 0xb489fbaaf2aa9f931e63d7c8aac88550568d1a05310d10555ae88550d4184564450022a9a0501
  | 6, 0 => 0x342428a1e5a19184242a2500e18605883e8001c9831edf100cc04c8906474303c5f166048c005001e10a04086b0ac2c0d5a8003c36038685
  | 6, 1 => 0x1a2488746148e85800481020eb11220048b341408a0c243a00e4c48132140020c3cb81541c0026088155740800044180a202c471c02944c8
  | 6, 2 => 0x4cb3002e8707ce247016a14f020002b2405a02b1139ca800e3013914003160f5c387264c516321ce9b148428306189861d89b83440470e
  | 6, 3 => 0xc341b1020c3550e1c9800a245022a1400a12293876228ad414798210e5980d00247019204686921c3931c007870a289892c5408e3e3c38a
  | 6, 4 => 0x260c1090e643020428505a82c023260730da82aa9f024c3094456a0a1e341860d002802e08b87221a005921e30603218801c047c01326319
  | 6, 5 => 0xd1838014581854c3d5e3135c3070604b570e471000a4400034003950014121122408300003973428b8a001ab0a06241075e4c33908dc043
  | 6, 6 => 0x661c29300c4028d029b0e123c183003810184c5380600cf8a4438900a8158800015917222640d14007158004107122889314e44870e044c0
  | 6, 7 => 0xac200000408799000b301125400100241850a0053100445050e28b0a0e584e7040400e125b4230050346629f38e0d5408a0a180b0023c343
  | 6, 8 => 0x4081800484886150853a0e71299743803a0e4c98a061c1131200391938818f0c3c5020c3450900241920a158152c689005000393145eb80
  | 6, 9 => 0x84044914672a256804080060c2826e004ae5225bba12e47c004563031201bba0000c8fc42400100040890c55812ce242972a1848d7228900
  | 6, 10 => 0x6502830018712203d81a62240a240c011a1408d0000705253424381022869a303aa8e142433100004b0120836700c0687641c480908c0a8
  | 6, 11 => 0x41c282155cb11241c7910c5411c4a3c28e320000614347001224395615810e0e2d892002428014385090e5438926241094edc5150c58488
  | 6, 12 => 0x6d70e073b00624509ac38a910029c800266466131830038951090ac04e60a298871228a892c58081
  | 7, 0 => 0xa1010f14041801c1c38a12147871448c911e4828d1614482062889a322819a063c9030064383060408500183001c0090d1a1c38a121c58a
  | 7, 1 => 0x614586060c3050618512120028b12181832268007003c019121c080060c50b1c34903022c706000c08d34385050a180890c002873414187
  | 7, 2 => 0xc4830c2410a14007110624383223c1850264003
  | 8, 0 => 0x283
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 31 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 1 => checkCutEntry dom_170 roots_170 5 s ws hint
  | 2 => checkCutEntry dom_264 roots_264 5 s ws hint
  | 3 => checkCutEntry dom_332 roots_332 7 s ws hint
  | 4 => checkCutEntry dom_333 roots_333 8 s ws hint
  | 5 => checkCutEntry dom_345 roots_345 7 s ws hint
  | 6 => checkCutEntry dom_348 roots_348 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_351 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_170 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_264 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_332 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_333 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_345 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_348 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_351 goalM u ys) : RunD dom_351 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_351 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 252 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 252 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 (range_split z5_144 z5_168)) (range_split z5_192 (range_split z5_216 z5_240))))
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
private theorem z6_432 : ∀ i, 432 ≤ i → i < 456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_456 : ∀ i, 456 ≤ i → i < 465 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 456 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 465 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96))) (range_split (range_split z6_120 z6_144) (range_split z6_168 (range_split z6_192 z6_216)))) (range_split (range_split (range_split z6_240 z6_264) (range_split z6_288 (range_split z6_312 z6_336))) (range_split (range_split z6_360 z6_384) (range_split z6_408 (range_split z6_432 z6_456)))))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 102 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 102 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 (range_split z7_72 z7_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 6 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 0 = true)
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
def RootG (s : Nat) := ((roots_351.map (· &&& dom_351)).sublists.all
  (rootCheck dom_351 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_351 roots_351 goal_351 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_351

theorem low_351 : Lower dom_351 roots_351 goal_351 9 := S_351.noCircuit

def dom_352 : Nat := 0xffffffffffffffff
def goal_352 : Nat := 0x5744330055453000
def roots_352 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_352 : Lower dom_352 roots_352 goal_352 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 12, 14)] (by decide +kernel) (by decide +kernel) low_351

def dom_435 : Nat := 0xf0f0f0f0f0f0f0f
def goal_435 : Nat := 0x704030005050000
def roots_435 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_435 : Lower dom_435 roots_435 goal_435 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 16, 17)] (by decide +kernel) (by decide +kernel) low_63

def dom_443 : Nat := 0xf0000000f0000
def goal_443 : Nat := 0x4000000050000
def roots_443 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_443
def pairsG : List (Nat × Nat) := [(48, 50), (51, 50), (48, 16), (19, 18), (17, 16), (17, 18), (19, 50), (49, 50), (48, 18), (51, 18), (49, 16), (19, 16), (17, 50), (49, 18), (51, 16)]
def r1sG : List Nat := [0x30, 0x33, 0x30, 0x13, 0x11, 0x11, 0x13, 0x31, 0x30, 0x33, 0x31, 0x13, 0x11, 0x31, 0x33]
def r2sG : List Nat := [0x32, 0x32, 0x10, 0x12, 0x10, 0x12, 0x32, 0x32, 0x12, 0x12, 0x10, 0x10, 0x32, 0x12, 0x10]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x111111101010, 0x131313101010, 0x303030101010]
def goalM : Nat := goal_443 &&& dom_443
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe22bca48
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000000000c0000000c0000a0000000a0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x19e1e5257efa
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x430d9f58000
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_443 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_443 goalM u ys) : RunD dom_443 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_443 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_443.map (· &&& dom_443)).sublists.all
  (rootCheck dom_443 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_443 roots_443 goal_443 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_443

theorem low_443 : Lower dom_443 roots_443 goal_443 4 := S_443.noCircuit

def dom_444 : Nat := 0xf000f000f000f
def goal_444 : Nat := 0x4000000050000
def roots_444 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_444 : Lower dom_444 roots_444 goal_444 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0000, 0, 16)] (by decide +kernel) (by decide +kernel) low_443

def dom_513 : Nat := 0xf000f000
def goal_513 : Nat := 0x50003000
def roots_513 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_513
def pairsG : List (Nat × Nat) := [(14, 30), (14, 12), (15, 13), (29, 13), (31, 30), (29, 28), (29, 30), (14, 13), (15, 30), (14, 28), (31, 13), (29, 12), (15, 12), (31, 28), (15, 28), (31, 12)]
def r1sG : List Nat := [0xe, 0xe, 0xf, 0x1d, 0x1f, 0x1d, 0x1d, 0xe, 0xf, 0xe, 0x1f, 0x1d, 0xf, 0x1f, 0xf, 0x1f]
def r2sG : List Nat := [0x1e, 0xc, 0xd, 0xd, 0x1e, 0x1c, 0x1e, 0xd, 0x1e, 0x1c, 0xd, 0xc, 0xc, 0x1c, 0x1c, 0xc]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0xf0f0f0c0c0c, 0x1d1d1d0c0c0c]
def goalM : Nat := goal_513 &&& dom_513
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xefda83cde003b56596b3dd9c649388f4642ad4dd63325e5a
  | 4, 0 => 0x63325e5a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3567f43d51e84ec07ac3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000c000f0000000c000c000a000a000a000000050005000300030000000f000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffac78f797fd7cac78028308685387
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x637163710151048c0000fb73feae9c8e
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_513 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_513 goalM u ys) : RunD dom_513 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_513 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_513.map (· &&& dom_513)).sublists.all
  (rootCheck dom_513 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_513 roots_513 goal_513 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_513

theorem low_513 : Lower dom_513 roots_513 goal_513 5 := S_513.noCircuit

def dom_516 : Nat := 0xf000f00000000000
def goal_516 : Nat := 0x5000300000000000
def roots_516 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_516
def pairsG : List (Nat × Nat) := [(46, 62), (61, 60), (46, 44), (61, 45), (63, 62), (47, 45), (47, 62), (46, 45), (61, 62), (46, 60), (47, 44), (63, 45), (61, 44), (63, 60), (47, 60), (63, 44)]
def r1sG : List Nat := [0x2e, 0x3d, 0x2e, 0x3d, 0x3f, 0x2f, 0x2f, 0x2e, 0x3d, 0x2e, 0x2f, 0x3f, 0x3d, 0x3f, 0x2f, 0x3f]
def r2sG : List Nat := [0x3e, 0x3c, 0x2c, 0x2d, 0x3e, 0x2d, 0x3e, 0x2d, 0x3e, 0x3c, 0x2c, 0x2d, 0x2c, 0x3c, 0x3c, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2e2e2e2c2c2c, 0x2f2f2f2c2c2c, 0x3d3d3d2c2c2c]
def goalM : Nat := goal_516 &&& dom_516
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8533d0e37e2578196feb19c4496b289d474afa0f0f576072
  | 4, 0 => 0xf576072
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2c07f43d51e84f567ac3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000c00000000000f000000000000000c000c00000000000a000a00000000000a000000000000000500050000000000030003000000000000000f00000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb91aeef5fd7ab91a0285110a46e5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x63536353015108a80000f757feae9cac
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_516 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_516 goalM u ys) : RunD dom_516 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_516 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_516.map (· &&& dom_516)).sublists.all
  (rootCheck dom_516 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_516 roots_516 goal_516 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_516

theorem low_516 : Lower dom_516 roots_516 goal_516 5 := S_516.noCircuit

def dom_517 : Nat := 0xf000f000f000f000
def goal_517 : Nat := 0x5000300050003000
def roots_517 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_517
def pairsG : List (Nat × Nat) := [(14, 30), (46, 62), (14, 12), (15, 13), (61, 60), (46, 44), (29, 13), (61, 45), (31, 30), (63, 62), (47, 45), (29, 28), (14, 62), (31, 62), (29, 30), (46, 30), (14, 13), (14, 44), (15, 30), (47, 62), (29, 45), (14, 28), (46, 45), (61, 62), (46, 60), (15, 45), (29, 60), (63, 30), (31, 13), (29, 12), (46, 12), (47, 13), (61, 28), (15, 12), (47, 44), (61, 13), (63, 45), (61, 44), (31, 28), (63, 60), (15, 62), (29, 62), (14, 45), (14, 60), (15, 44), (47, 30), (29, 44), (46, 13), (31, 60), (46, 28), (31, 45), (61, 30), (15, 28), (47, 60), (47, 12), (63, 13), (31, 12), (63, 44), (63, 28), (61, 12), (15, 60), (31, 44), (47, 28), (63, 12)]
def r1sG : List Nat := [0xe, 0x2e, 0xe, 0xf, 0x3d, 0x2e, 0x1d, 0x3d, 0x1f, 0x3f, 0x2f, 0x1d, 0xe, 0x1f, 0x1d, 0x2e, 0xe, 0xe, 0xf, 0x2f, 0x1d, 0xe, 0x2e, 0x3d, 0x2e, 0xf, 0x1d, 0x3f, 0x1f, 0x1d, 0x2e, 0x2f, 0x3d, 0xf, 0x2f, 0x3d, 0x3f, 0x3d, 0x1f, 0x3f, 0xf, 0x1d, 0xe, 0xe, 0xf, 0x2f, 0x1d, 0x2e, 0x1f, 0x2e, 0x1f, 0x3d, 0xf, 0x2f, 0x2f, 0x3f, 0x1f, 0x3f, 0x3f, 0x3d, 0xf, 0x1f, 0x2f, 0x3f]
def r2sG : List Nat := [0x1e, 0x3e, 0xc, 0xd, 0x3c, 0x2c, 0xd, 0x2d, 0x1e, 0x3e, 0x2d, 0x1c, 0x3e, 0x3e, 0x1e, 0x1e, 0xd, 0x2c, 0x1e, 0x3e, 0x2d, 0x1c, 0x2d, 0x3e, 0x3c, 0x2d, 0x3c, 0x1e, 0xd, 0xc, 0xc, 0xd, 0x1c, 0xc, 0x2c, 0xd, 0x2d, 0x2c, 0x1c, 0x3c, 0x3e, 0x3e, 0x2d, 0x3c, 0x2c, 0x1e, 0x2c, 0xd, 0x3c, 0x1c, 0x2d, 0x1e, 0x1c, 0x3c, 0xc, 0xd, 0xc, 0x2c, 0x1c, 0xc, 0x3c, 0x2c, 0x1c, 0xc]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0xf0f0f0c0c0c, 0x1d1d1d0c0c0c]
def goalM : Nat := goal_517 &&& dom_517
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
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
  | 3, 0 => 0x289998c5
  | 4, 0 => 0x289998c51df57720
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
  | 0 => checkCutEntry dom_513 roots_513 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_517 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_513 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_517 goalM u ys) : RunD dom_517 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_517 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_517.map (· &&& dom_517)).sublists.all
  (rootCheck dom_517 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_517 roots_517 goal_517 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_517

theorem low_517 : Lower dom_517 roots_517 goal_517 5 := S_517.noCircuit

def dom_536 : Nat := 0xf0f0f0f0
def goal_536 : Nat := 0x50403000
def roots_536 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_536 : Lower dom_536 roots_536 goal_536 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000, 4, 12)] (by decide +kernel) (by decide +kernel) low_513

def dom_537 : Nat := 0xf0f0f0f0
def goal_537 : Nat := 0x50403000
def roots_537 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_537
def pairsG : List (Nat × Nat) := [(14, 30), (20, 28), (6, 22), (5, 13), (20, 22), (4, 12), (14, 12), (23, 22), (15, 13), (29, 13), (31, 30), (29, 28), (6, 30), (4, 28), (4, 13), (4, 22), (20, 30), (6, 12), (29, 30), (5, 12), (7, 13), (7, 22), (14, 22), (14, 13), (23, 30), (21, 22), (21, 13), (15, 30), (14, 28), (21, 28), (20, 12), (31, 13), (31, 22), (29, 12), (15, 12), (31, 28), (4, 30), (21, 30), (6, 13), (7, 30), (5, 22), (6, 28), (20, 13), (5, 28), (21, 12), (23, 13), (15, 22), (29, 22), (7, 12), (15, 28), (23, 28), (31, 12), (5, 30), (7, 28), (23, 12)]
def r1sG : List Nat := [0xe, 0x14, 0x6, 0x5, 0x14, 0x4, 0xe, 0x17, 0xf, 0x1d, 0x1f, 0x1d, 0x6, 0x4, 0x4, 0x4, 0x14, 0x6, 0x1d, 0x5, 0x7, 0x7, 0xe, 0xe, 0x17, 0x15, 0x15, 0xf, 0xe, 0x15, 0x14, 0x1f, 0x1f, 0x1d, 0xf, 0x1f, 0x4, 0x15, 0x6, 0x7, 0x5, 0x6, 0x14, 0x5, 0x15, 0x17, 0xf, 0x1d, 0x7, 0xf, 0x17, 0x1f, 0x5, 0x7, 0x17]
def r2sG : List Nat := [0x1e, 0x1c, 0x16, 0xd, 0x16, 0xc, 0xc, 0x16, 0xd, 0xd, 0x1e, 0x1c, 0x1e, 0x1c, 0xd, 0x16, 0x1e, 0xc, 0x1e, 0xc, 0xd, 0x16, 0x16, 0xd, 0x1e, 0x16, 0xd, 0x1e, 0x1c, 0x1c, 0xc, 0xd, 0x16, 0xc, 0xc, 0x1c, 0x1e, 0x1e, 0xd, 0x1e, 0x16, 0x1c, 0xd, 0x1c, 0xc, 0xd, 0x16, 0x16, 0xc, 0x1c, 0x1c, 0xc, 0x1e, 0x1c, 0xc]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0xf0f0f0c0c0c, 0x1d1d1d0c0c0c]
def goalM : Nat := goal_537 &&& dom_537
def NN : Nat → Nat
  | 4 => 13
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xac6ef723a17894089ceaa7938b310f7581818a08442c9d6e34a84dde33e1962431eec2f8153c906e0fca55100dbd8da20bc7b52b
  | 5, 0 => 0xf581f7e1e8f927d0dabc7596c63e0f6bb0719708a0ed47789e33bc9279484d27618688cf4e83630e35f162dd23f55f72
  | 6, 0 => 0xa2365c77
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x72ce047b8a2472cc047316847ad0147b8e247b8c2472d4747204047a04147b96947b965472d204
  | 5, 0 => 0x7b9661abdcb5215ee5a04af73568503dcb3a01ee59900e5a00907b96857b96802bdcb31140f7204917b9685
  | 6, 0 => 0x7b9684
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f00000f000f000e0e0e0e0e0e00000c0c0c0c0c0c00000a0a0f0f0a0a0a0a0a0a000005050505050500000500050004040404030303030300030000000f0f0
  | 1 => 0xf0f0c0c0f0f0a0a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x996857ce0a1d242b003e63103d07ffdf7dfff0fe6ccb02ba7040e80dec59b33e42b8b30802604001203ffdffdfff7ff6fff9afaf3c0f889960574e081d00001941430fc1dc002002000800900000010c000410004802184208a4274c99837a8e80400100020500334bd418faf16d
  | 1 => 0x37fb77fffb8febfffdafef3d0f9a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6d977276cb792ffcfbfbf67dfdac872f8c7faebce90c1b10b65949521836216cb292a4306c42d96525649a23624d21b40024408490430800000000000001ff6efdedbef3ddb65dc9db2de4bff1abe790f3c6321836216cb292bbcf93bd269adab79f277a4d35b5493446c49a4368
  | 1 => 0x1b65dc9db2de4bb6eff9bff5ff9f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x92202284044080861010420200008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 18 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 18 0 = true)
def wireS (i : Nat) := if i < 18 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 18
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
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf378576df35aa53fc97417abc934c104aa3f6d91a2365c77a2250f3599326ed387dc9fc0790fbdfa78585030759ec54a24bfa1bc153b522c1281c7460d5c6b95
  | 5, 0 => 0xb7a6b2f1b303c106b127b8b2a37f7176a2365c779db82cf78c2f8d8279a1652f75e3c8034e0abaae42d251543974abdb206c18691c4af8cb1684672b13d3dbb5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xe0189da1eaf4
  | 5, 0 => 0x2084c9240248
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_92 roots_92 4 s ws hint
  | 1 => checkCutEntry dom_513 roots_513 5 s ws hint
  | 2 => checkCutEntry dom_536 roots_536 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_537 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_92 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_513 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_536 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_537 goalM u ys) : RunD dom_537 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_537 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
def RootG (s : Nat) := ((roots_537.map (· &&& dom_537)).sublists.all
  (rootCheck dom_537 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_537 roots_537 goal_537 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_537

theorem low_537 : Lower dom_537 roots_537 goal_537 7 := S_537.noCircuit

def dom_540 : Nat := 0xf0f0f0f000000000
def goal_540 : Nat := 0x5040300000000000
def roots_540 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_540 : Lower dom_540 roots_540 goal_540 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00000000000, 36, 44)] (by decide +kernel) (by decide +kernel) low_516

def dom_541 : Nat := 0xf0f0f0f000000000
def goal_541 : Nat := 0x5040300000000000
def roots_541 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_541
def pairsG : List (Nat × Nat) := [(52, 60), (52, 54), (46, 62), (37, 45), (36, 44), (38, 54), (61, 60), (46, 44), (61, 45), (63, 62), (55, 54), (47, 45), (36, 60), (38, 62), (36, 45), (36, 54), (52, 62), (53, 60), (38, 44), (55, 62), (53, 54), (53, 45), (47, 62), (52, 44), (46, 54), (46, 45), (61, 62), (37, 44), (39, 45), (39, 54), (46, 60), (47, 44), (63, 45), (63, 54), (61, 44), (63, 60), (36, 62), (37, 60), (52, 45), (39, 62), (37, 54), (38, 45), (53, 62), (38, 60), (61, 54), (39, 44), (53, 44), (55, 45), (47, 54), (47, 60), (55, 60), (63, 44), (37, 62), (39, 60), (55, 44)]
def r1sG : List Nat := [0x34, 0x34, 0x2e, 0x25, 0x24, 0x26, 0x3d, 0x2e, 0x3d, 0x3f, 0x37, 0x2f, 0x24, 0x26, 0x24, 0x24, 0x34, 0x35, 0x26, 0x37, 0x35, 0x35, 0x2f, 0x34, 0x2e, 0x2e, 0x3d, 0x25, 0x27, 0x27, 0x2e, 0x2f, 0x3f, 0x3f, 0x3d, 0x3f, 0x24, 0x25, 0x34, 0x27, 0x25, 0x26, 0x35, 0x26, 0x3d, 0x27, 0x35, 0x37, 0x2f, 0x2f, 0x37, 0x3f, 0x25, 0x27, 0x37]
def r2sG : List Nat := [0x3c, 0x36, 0x3e, 0x2d, 0x2c, 0x36, 0x3c, 0x2c, 0x2d, 0x3e, 0x36, 0x2d, 0x3c, 0x3e, 0x2d, 0x36, 0x3e, 0x3c, 0x2c, 0x3e, 0x36, 0x2d, 0x3e, 0x2c, 0x36, 0x2d, 0x3e, 0x2c, 0x2d, 0x36, 0x3c, 0x2c, 0x2d, 0x36, 0x2c, 0x3c, 0x3e, 0x3c, 0x2d, 0x3e, 0x36, 0x2d, 0x3e, 0x3c, 0x36, 0x2c, 0x2c, 0x2d, 0x36, 0x3c, 0x3c, 0x2c, 0x3e, 0x3c, 0x2c]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x2e2e2e2c2c2c, 0x2f2f2f2c2c2c, 0x3d3d3d2c2c2c]
def goalM : Nat := goal_541 &&& dom_541
def NN : Nat → Nat
  | 4 => 13
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf5a62dcbf422cc1ce253f1f0cfe98319c4ef72217639148e697ea21d57f4ce7443c1f76b3ad1078a1bc660d2132d7d0a09b6c38b
  | 5, 0 => 0xe70f22e1d49a5d6fc3494b38b89a0e2eb0dedc619d8ca0866f91699658a0f17934176fbd24b750b315e0fb0b0f4861c3
  | 6, 0 => 0x7e81f9ce
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x7b8e2473168472040472ce047ad01472d4747b8c247b8a2472cc0472d2047b96947b96547a0414
  | 5, 0 => 0x8bdcb42bdcb30d40f7204907b968503dcb3a01cb4011ee5a00af72cc457b9681281ee5991ee5a90af735685
  | 6, 0 => 0x7b9684
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0000000000000f000f00000000000e0e0e0e000000000e0e0000000000000c0c0c0c000000000c0c0000000000000a0a0f0f000000000a0a0a0a000000000a0a00000000000005050505000000000505000000000000050005000000000004040404000000000303030300000000030003000000000000000f0f000000000
  | 1 => 0xf0f0c0c000000000f0f0a0a000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x99a89e09760e862c403f1d002f13fffd7ffbf17f64cd40f043a0740df5517e6985d4932002c00201803fffdfffbf7ffe7ff5afbc7a0f4899a81e08740e800029410e17c2dc000200040800180000043000084001400860841484155d032cf456c00802020000a0332bb0fb44f8bc
  | 1 => 0x37ff67fbff97f3fff5efbcfb0f4b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6e3b74cab76ccffbbbf77bbdef748cbe99bbcf7971115922559a626222b244ab34c4c4456489566989a47122cd5224cc0082411220490800000000000001fdf6fbb77edbddb8edd32addb33fe6cbccccf32d5222b244ab34c4dbba9b76a99676777536ed532cecc8e2459aa44998
  | 1 => 0x1b8edd32addb33b79ffb777bff6f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x92202284044080861010420200008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 18 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 18 0 = true)
def wireS (i : Nat) := if i < 18 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 18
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
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf1ff0b88dc231913cb88a6ddcab3695ec474b1fcaa13b060a182ae7b97a94189845705ae7e81f9ce7929bbb53c5f9754302a213217bbb63a0b81b5db05514763
  | 5, 0 => 0xf7320a3fd2f464d0c850432bb8cde449aa6db0eb803788517e81f9ce6b0a7e91654c5ef65caba0975aa83d5153cc0bef51d7e1424e870b4a2b11f7541cd261c1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc4711dc98b1d
  | 5, 0 => 0x4905024b240
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_96 roots_96 4 s ws hint
  | 1 => checkCutEntry dom_516 roots_516 5 s ws hint
  | 2 => checkCutEntry dom_540 roots_540 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_541 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_96 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_516 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_540 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_541 goalM u ys) : RunD dom_541 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_541 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
def RootG (s : Nat) := ((roots_541.map (· &&& dom_541)).sublists.all
  (rootCheck dom_541 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_541 roots_541 goal_541 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_541

theorem low_541 : Lower dom_541 roots_541 goal_541 7 := S_541.noCircuit

def dom_542 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_542 : Nat := 0x5040300050403000
def roots_542 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_542
def pairsG : List (Nat × Nat) := [(52, 60), (14, 30), (52, 54), (20, 28), (6, 22), (46, 62), (5, 13), (37, 45), (20, 22), (36, 44), (38, 54), (4, 12), (14, 12), (23, 22), (15, 13), (61, 60), (46, 44), (29, 13), (61, 45), (31, 30), (63, 62), (55, 54), (47, 45), (29, 28), (36, 60), (6, 30), (20, 60), (4, 28), (38, 62), (36, 45), (36, 54), (20, 54), (14, 62), (52, 62), (4, 13), (4, 22), (5, 45), (4, 44), (6, 54), (20, 30), (31, 62), (6, 12), (29, 30), (5, 12), (53, 60), (7, 13), (46, 30), (7, 22), (14, 22), (38, 44), (14, 13), (23, 30), (55, 62), (21, 22), (53, 54), (21, 13), (53, 45), (52, 28), (38, 22), (14, 44), (15, 30), (47, 62), (52, 44), (29, 45), (14, 28), (46, 54), (46, 45), (37, 13), (52, 22), (61, 62), (21, 28), (37, 44), (39, 45), (39, 54), (20, 12), (46, 60), (23, 54), (15, 45), (29, 60), (36, 12), (63, 30), (31, 13), (31, 22), (29, 12), (46, 12), (55, 22), (47, 13), (61, 28), (15, 12), (47, 44), (61, 13), (63, 45), (63, 54), (61, 44), (31, 28), (63, 60), (4, 60), (6, 62), (4, 45), (4, 54), (36, 62), (20, 62), (4, 30), (23, 62), (15, 62), (21, 30), (37, 60), (38, 30), (52, 45), (29, 62), (5, 44), (6, 13), (36, 28), (6, 44), (7, 30), (39, 62), (5, 22), (37, 54), (6, 28), (20, 13), (21, 54), (21, 45), (38, 45), (20, 44), (53, 62), (5, 28), (14, 54), (14, 45)]
def r1sG : List Nat := [0x34, 0xe, 0x34, 0x14, 0x6, 0x2e, 0x5, 0x25, 0x14, 0x24, 0x26, 0x4, 0xe, 0x17, 0xf, 0x3d, 0x2e, 0x1d, 0x3d, 0x1f, 0x3f, 0x37, 0x2f, 0x1d, 0x24, 0x6, 0x14, 0x4, 0x26, 0x24, 0x24, 0x14, 0xe, 0x34, 0x4, 0x4, 0x5, 0x4, 0x6, 0x14, 0x1f, 0x6, 0x1d, 0x5, 0x35, 0x7, 0x2e, 0x7, 0xe, 0x26, 0xe, 0x17, 0x37, 0x15, 0x35, 0x15, 0x35, 0x34, 0x26, 0xe, 0xf, 0x2f, 0x34, 0x1d, 0xe, 0x2e, 0x2e, 0x25, 0x34, 0x3d, 0x15, 0x25, 0x27, 0x27, 0x14, 0x2e, 0x17, 0xf, 0x1d, 0x24, 0x3f, 0x1f, 0x1f, 0x1d, 0x2e, 0x37, 0x2f, 0x3d, 0xf, 0x2f, 0x3d, 0x3f, 0x3f, 0x3d, 0x1f, 0x3f, 0x4, 0x6, 0x4, 0x4, 0x24, 0x14, 0x4, 0x17, 0xf, 0x15, 0x25, 0x26, 0x34, 0x1d, 0x5, 0x6, 0x24, 0x6, 0x7, 0x27, 0x5, 0x25, 0x6, 0x14, 0x15, 0x15, 0x26, 0x14, 0x35, 0x5, 0xe, 0xe]
def r2sG : List Nat := [0x3c, 0x1e, 0x36, 0x1c, 0x16, 0x3e, 0xd, 0x2d, 0x16, 0x2c, 0x36, 0xc, 0xc, 0x16, 0xd, 0x3c, 0x2c, 0xd, 0x2d, 0x1e, 0x3e, 0x36, 0x2d, 0x1c, 0x3c, 0x1e, 0x3c, 0x1c, 0x3e, 0x2d, 0x36, 0x36, 0x3e, 0x3e, 0xd, 0x16, 0x2d, 0x2c, 0x36, 0x1e, 0x3e, 0xc, 0x1e, 0xc, 0x3c, 0xd, 0x1e, 0x16, 0x16, 0x2c, 0xd, 0x1e, 0x3e, 0x16, 0x36, 0xd, 0x2d, 0x1c, 0x16, 0x2c, 0x1e, 0x3e, 0x2c, 0x2d, 0x1c, 0x36, 0x2d, 0xd, 0x16, 0x3e, 0x1c, 0x2c, 0x2d, 0x36, 0xc, 0x3c, 0x36, 0x2d, 0x3c, 0xc, 0x1e, 0xd, 0x16, 0xc, 0xc, 0x16, 0xd, 0x1c, 0xc, 0x2c, 0xd, 0x2d, 0x36, 0x2c, 0x1c, 0x3c, 0x3c, 0x3e, 0x2d, 0x36, 0x3e, 0x3e, 0x1e, 0x3e, 0x3e, 0x1e, 0x3c, 0x1e, 0x2d, 0x3e, 0x2c, 0xd, 0x1c, 0x2c, 0x1e, 0x3e, 0x16, 0x36, 0x1c, 0xd, 0x36, 0x2d, 0x2d, 0x2c, 0x3e, 0x1c, 0x36, 0x2d]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0xf0f0f0c0c0c, 0x1d1d1d0c0c0c]
def goalM : Nat := goal_542 &&& dom_542
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1089cbc2
  | 5, 0 => 0x8c4c558875a18046
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xf984
  | 5, 0 => 0x3eb0afd625
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f00000f0f00000f000f000f000f000c0c0c0c0c0c0c0c050505050505050505050000050500000500050005000500040404040404040403030303030303030
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1b8032a0fcaf5470c3f8158284bea10dc0002100ffdf6827b805450100dfd022c44e8982db773b073c1fe34112797432ccc3987f00108c174e0742efff011f3f0880102000000410420000828400010dc0000000001008070805400100011022c4428802001008070c074241120114323bb1767d2488c4f8c3e01cbeed868bcd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x717d2ffbd0a55a733679d5cbdfb8a53fbecffff7efdbededfb9e7fb73fdfdaeb513c2bfa102512323479c5cbd2382536797f6ffbf3bddef37e7bdfebdfb9bf3f717d2ffbd0a55a733679d5cbdfb8a53f384f6ff3e399cce17a1a5fa31f999a2b513c2bfa102512323479c5cbd2382536aec3d405efdaedcdcb863a342dc7dac9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x440e202000420400084040000010000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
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
  | 4 => 3
  | 5 => 6
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd1cbafdbb46ccffa8969c434
  | 5, 0 => 0x9a343b9e8b9134fc8969c4342079dc4d1e70901d0e28c43f
  | 6, 0 => 0x8969c4341e70901d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x111
  | 5, 0 => 0x1820a
  | 6, 0 => 0x9
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 27 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_97 roots_97 4 s ws hint
  | 1 => checkCutEntry dom_517 roots_517 5 s ws hint
  | 2 => checkCutEntry dom_537 roots_537 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_542 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_97 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_517 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_537 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_542 goalM u ys) : RunD dom_542 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_542 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_542.map (· &&& dom_542)).sublists.all
  (rootCheck dom_542 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_542 roots_542 goal_542 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_542

theorem low_542 : Lower dom_542 roots_542 goal_542 7 := S_542.noCircuit

def dom_545 : Nat := 0xff00ff00ff00ff
def goal_545 : Nat := 0x44000000450000
def roots_545 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_545 : Lower dom_545 roots_545 goal_545 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 16, 20)] (by decide +kernel) (by decide +kernel) low_444

def dom_551 : Nat := 0xff0000
def goal_551 : Nat := 0x450000
def roots_551 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_551
def pairsG : List (Nat × Nat) := [(20, 22), (23, 22), (19, 18), (17, 16), (20, 16), (17, 18), (21, 22), (20, 18), (19, 22), (21, 16), (23, 18), (19, 16), (17, 22), (21, 18), (23, 16)]
def r1sG : List Nat := [0x14, 0x17, 0x13, 0x11, 0x14, 0x11, 0x15, 0x14, 0x13, 0x15, 0x17, 0x13, 0x11, 0x15, 0x17]
def r2sG : List Nat := [0x16, 0x16, 0x12, 0x10, 0x10, 0x12, 0x16, 0x12, 0x16, 0x10, 0x12, 0x10, 0x16, 0x12, 0x10]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x111111101010, 0x131313101010, 0x141414101010]
def goalM : Nat := goal_551 &&& dom_551
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1a967a91
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000cc0000aa0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x19b4e6837f6e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x450daf38000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_551 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_551 goalM u ys) : RunD dom_551 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_551 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_551.map (· &&& dom_551)).sublists.all
  (rootCheck dom_551 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_551 roots_551 goal_551 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_551

theorem low_551 : Lower dom_551 roots_551 goal_551 4 := S_551.noCircuit

def dom_556 : Nat := 0xff00ff
def goal_556 : Nat := 0x450000
def roots_556 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_556 : Lower dom_556 roots_556 goal_556 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000, 0, 16)] (by decide +kernel) (by decide +kernel) low_551

def dom_563 : Nat := 0xff00ff00ff00ff00
def goal_563 : Nat := 0x5700330055003000
def roots_563 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_563 : Lower dom_563 roots_563 goal_563 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00, 12, 14)] (by decide +kernel) (by decide +kernel) low_332

def dom_579 : Nat := 0xff00ff00
def goal_579 : Nat := 0x55003000
def roots_579 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_579 : Lower dom_579 roots_579 goal_579 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000, 8, 12)] (by decide +kernel) (by decide +kernel) low_513

def dom_595 : Nat := 0xffff0000ffff0000
def goal_595 : Nat := 0x5744000055450000
def roots_595 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_595 : Lower dom_595 roots_595 goal_595 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 20, 22)] (by decide +kernel) (by decide +kernel) low_345

def dom_598 : Nat := 0xffff0000
def goal_598 : Nat := 0x55450000
def roots_598 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_598 : Lower dom_598 roots_598 goal_598 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000, 20, 22)] (by decide +kernel) (by decide +kernel) low_342

def dom_605 : Nat := 0xffffffff
def goal_605 : Nat := 0x55453000
def roots_605 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_605 : Lower dom_605 roots_605 goal_605 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 12, 14)] (by decide +kernel) (by decide +kernel) low_348

def dom_606 : Nat := 0xffffffff
def goal_606 : Nat := 0x55453000
def roots_606 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_606
def pairsG : List (Nat × Nat) := [(14, 30), (2, 18), (20, 28), (8, 12), (6, 22), (5, 13), (20, 22), (0, 16), (8, 24), (4, 12), (9, 13), (10, 26), (14, 12), (23, 22), (15, 13), (19, 18), (25, 24), (29, 13), (31, 30), (27, 26), (17, 16), (29, 28), (20, 16), (0, 18), (6, 30), (8, 13), (8, 26), (4, 28), (0, 24), (10, 30), (4, 13), (4, 22), (0, 12), (20, 30), (8, 28), (2, 22), (2, 26), (1, 13), (17, 18), (6, 12), (29, 30), (10, 18), (20, 24), (5, 12), (25, 28), (7, 13), (7, 22), (9, 24), (14, 22), (14, 13), (17, 24), (3, 18), (23, 30), (8, 16), (21, 22), (10, 24), (20, 18), (21, 13), (14, 26), (15, 30), (19, 26), (14, 28), (1, 16), (10, 12), (11, 26), (19, 22), (2, 16), (11, 13), (21, 28), (6, 18), (9, 12), (20, 12), (25, 26), (25, 13), (27, 30), (4, 16), (31, 26), (21, 16), (27, 24), (31, 13), (31, 22), (29, 12), (27, 18), (15, 12), (25, 16), (23, 18), (29, 24), (19, 16), (31, 28), (0, 28), (8, 30), (2, 30), (0, 26), (4, 30), (0, 13), (0, 22), (10, 28), (1, 18), (4, 24), (21, 30), (9, 28), (17, 28), (1, 24), (6, 13), (2, 24), (6, 26), (7, 30), (5, 22), (4, 18), (6, 28), (20, 13), (2, 12), (3, 26), (20, 26), (5, 28), (25, 30), (1, 12), (3, 13), (3, 22), (17, 26), (10, 22), (10, 13), (9, 26), (19, 30), (17, 22), (17, 13), (8, 18), (11, 30)]
def r1sG : List Nat := [0xe, 0x2, 0x14, 0x8, 0x6, 0x5, 0x14, 0x0, 0x8, 0x4, 0x9, 0xa, 0xe, 0x17, 0xf, 0x13, 0x19, 0x1d, 0x1f, 0x1b, 0x11, 0x1d, 0x14, 0x0, 0x6, 0x8, 0x8, 0x4, 0x0, 0xa, 0x4, 0x4, 0x0, 0x14, 0x8, 0x2, 0x2, 0x1, 0x11, 0x6, 0x1d, 0xa, 0x14, 0x5, 0x19, 0x7, 0x7, 0x9, 0xe, 0xe, 0x11, 0x3, 0x17, 0x8, 0x15, 0xa, 0x14, 0x15, 0xe, 0xf, 0x13, 0xe, 0x1, 0xa, 0xb, 0x13, 0x2, 0xb, 0x15, 0x6, 0x9, 0x14, 0x19, 0x19, 0x1b, 0x4, 0x1f, 0x15, 0x1b, 0x1f, 0x1f, 0x1d, 0x1b, 0xf, 0x19, 0x17, 0x1d, 0x13, 0x1f, 0x0, 0x8, 0x2, 0x0, 0x4, 0x0, 0x0, 0xa, 0x1, 0x4, 0x15, 0x9, 0x11, 0x1, 0x6, 0x2, 0x6, 0x7, 0x5, 0x4, 0x6, 0x14, 0x2, 0x3, 0x14, 0x5, 0x19, 0x1, 0x3, 0x3, 0x11, 0xa, 0xa, 0x9, 0x13, 0x11, 0x11, 0x8, 0xb]
def r2sG : List Nat := [0x1e, 0x12, 0x1c, 0xc, 0x16, 0xd, 0x16, 0x10, 0x18, 0xc, 0xd, 0x1a, 0xc, 0x16, 0xd, 0x12, 0x18, 0xd, 0x1e, 0x1a, 0x10, 0x1c, 0x10, 0x12, 0x1e, 0xd, 0x1a, 0x1c, 0x18, 0x1e, 0xd, 0x16, 0xc, 0x1e, 0x1c, 0x16, 0x1a, 0xd, 0x12, 0xc, 0x1e, 0x12, 0x18, 0xc, 0x1c, 0xd, 0x16, 0x18, 0x16, 0xd, 0x18, 0x12, 0x1e, 0x10, 0x16, 0x18, 0x12, 0xd, 0x1a, 0x1e, 0x1a, 0x1c, 0x10, 0xc, 0x1a, 0x16, 0x10, 0xd, 0x1c, 0x12, 0xc, 0xc, 0x1a, 0xd, 0x1e, 0x10, 0x1a, 0x10, 0x18, 0xd, 0x16, 0xc, 0x12, 0xc, 0x10, 0x12, 0x18, 0x10, 0x1c, 0x1c, 0x1e, 0x1e, 0x1a, 0x1e, 0xd, 0x16, 0x1c, 0x12, 0x18, 0x1e, 0x1c, 0x1c, 0x18, 0xd, 0x18, 0x1a, 0x1e, 0x16, 0x12, 0x1c, 0xd, 0xc, 0x1a, 0x1a, 0x1c, 0x1e, 0xc, 0xd, 0x16, 0x1a, 0x16, 0xd, 0x1a, 0x1e, 0x16, 0xd, 0x12, 0x1e]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0xf0f0f0c0c0c, 0x1d1d1d0c0c0c]
def goalM : Nat := goal_606 &&& dom_606
def NN : Nat → Nat
  | 2 => 2
  | 3 => 7
  | 4 => 28
  | 5 => 62
  | 6 => 56
  | 7 => 9
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x86e857b7268997b3
  | 3, 0 => 0xfe49c1329ee6ea6f9ee5746d8cfbe4e6880917a77ddbf32145a31198
  | 4, 0 => 0xf6c4cf18f63945ddede7aedfea5bdbc1e9bc15acde61f931d2197fa9cd249b1fcc7470a9947c31b0903b367281b3249379d4036473895ca0726516d36f8664036e1b3dba53033b27518b63bd4bb69ec7486ebfb244fa02411bb47f7b17bdad721742c7291698154d14573542088dcdf8
  | 5, 0 => 0xfe708fa8fd3d66c5f68bd7daf5ce7a34f34d8a9aeb52f52ae7deeb8ee773e703e6253158e0ef53d9e03f2963d9718f4fcf877dbbcf106d71c0d1327cc0cc126ebe19dfc8b96245ebb55db919b4ad8ea3b3b74947b2785feaadefa57fa50512799c0be1e99a0178ae8f8079278aa9f09a82edf79c75fdbbee75611ce6718371367151124070a89862696c5a7265561c775e2bef8956bdd5eb55d6da124dd376be4b51256f4a851c88483986cb45a819c03e1c29313e0b47533d13d8133b0f22e739c481b73903aafb34e4ddf72d0026292476f68d241caa0720abe0a31d9607b81d62a01f17e595110d1e60bd02058f2a01b1de6401a6f0bb
  | 6, 0 => 0xf99168d0f5573c97f45e6007ef316505ede85006e29a5e7de1a48a4fe05b7550e00e5946dabf0a27d829a178cba2ea2cc791f98ec2779b01c174aab4bde0572bb8cdcf28b7b31f99b58372c9b3c5dac2b271b81fab303c00a9e72701a6097b51a41544049f1172df97d8addb8a5ce42d89c874a886a2dc178508766b82fada94825980d97f95d5887c7b8a2f767a43a46ca149256add4a64696ae81266aac5d4618630445c01ab2f58c26794526e3f6d51003e493d9291d53841af4734333bdf3005b71f2e71161b2cde557124818a181cacec850fff6ae30be223f90396778c
  | 7, 0 => 0xed53d943ea902df2d5d7a2ceb98e8086b41bdfa3648bc13a62f72036162a946a14e17f6b
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x71328e34c83
  | 3, 0 => 0x3289330258d3385a4c84b5c4cc4ce74c64ce74c840132ca3
  | 4, 0 => 0x32b675d00e334c74032b674d00d1330a4038a274d00ce74c0402d9133100b5330b4b676932140b6b4cc4034b560900c2d9d3402585a4d00cae9d340389d30d00d133054
  | 4, 1 => 0x34cdb4d00ce79534032b6a4d00e2d6d34033a674d00e278d3402d4cc050092369340248533500cf29d340348533100ae26934
  | 5, 0 => 0x34b53312d9d94c15d2d9d33140e339d34d2a69315749d33455ce791a4d73c676935d32b67556d9da4c05e33b674d73ae76935d2d9de5171b676935d2669449616944015
  | 5, 1 => 0x9da50505749d94c55b6ba9a4d74a1a5105b6b9d33574b5440c5d2d89a4d789e169359da5c505676951415d2d6d44974cda4c75d32b67517485a4d05e2d6931d77cad9d65
  | 5, 2 => 0xd27697156d9e56935d2d9d611749da4c55d278da4d749e14cd5d2d512317485a4cf5b6b9d94d739da4c15d2d4cd1d6eae76935b6c9da4d7485d6945b67693056d9e44cd5
  | 5, 3 => 0xb6a693056dae76975b674cd056dae76935d339e04d749da4c35e34ce74d72b675815d2d9de4d748da5105d21510357485a50f5d1a51025789da4c55
  | 6, 0 => 0x34b674cd5d2d9da4cf6d2d9da5016034cad9d65d2d85a5106d2d9da4d26d339da5106d2d9dd6946d276944856d276961416b676975816d2d9df6946d2d9d95126034ce76935e749da5126038b676935
  | 6, 1 => 0xd2dae76956d2d6944876d2d9da5d6602d9da5c15d2d9d440d6d339da5126df49da5856d2d9da50f602d9da54150276961415d2d9da6146d2eb67693603485a5105b6b9da5816034b6a6935d2d9da5d36
  | 6, 2 => 0xd2da9a5126d2d9da5116d2d9d448d6d2dae76946d74b676946d2d9da50e6dedae76966d2d9e069360349da5455d2785a5126d2fb676966d2d9da4d16e34b676936b67694401602d9da5015034b676535
  | 6, 3 => 0xb676944816034b676975d33b676936d2d9da4d06034b676935db4b676946d2769440560349da5055
  | 7, 0 => 0x34b6769550349da5855d2dae76966df4b67696602d9da5815d2d9da5126d2d9da5816d2d9da5106034b676945
  | 8, 0 => 0x34b676965
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5050000050005000333333333030303030300000300030000fff0fff0f0f3f3f0f0f0f0f0303333300ff00ff0033333300330033003030300000ffff00003333
  | 1 => 0xddccddccddccccccdcdcdcdccfcfffffcfcfcfcfccccccccc0c0c0c0aaffaaffaaaaffffaaaaaaaaaaaa00005555555555550000550055005500000050505050
  | 2 => 0xffaaaaaaff55ff00ff00ff00ff00cc00ff000000fcfcfcfcfcfcccccfcccfcccf0f0f0f0f0f0f000f0f0c0c0f0f00000f0c0f0c0f050f000f000f000ddddcccc
  | 3 => 0xffffff00ffffccccffffaaaaffff5500ffff5050ffff0000ffccffccffccccccffcc0000ffc0c0c0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2400000000080010004020040004400000000000000002403000000001001749e587ef6522bd043649d67def307ec0006580c2042289003400d02c86202640002400800422090034005020062004400000000004200000000010000220000fffffffffeb46fffd3fcfeffffd9affefffd9977fe944f4fd0ac9a7dfe998faafff98173de94474fd0ac927d36998d8a749c1876f6100b4040249865de9107a838f7ffeefaa028b6535c6cfbd9d0a2f67496587ef60028d043648c67ded007ec3096586ef200289043440c63d8d002e40006580c2000289003400c02c8400264c775bfd7fe08086decabeabdff805fbb44141856f600084040208825de8007a8
  | 1 => 0xcb61a7810dadd42fbcbb629c270cf91b8b61a78109add42fbc9b6298210cf8138b63f78529addcafbd9b669ae94cfa57fffdbff7ffbddf6ffcbffafdff9dffbbfff9a7f3dfbdd76ffcbff2fd379dfd9b8b61a78109add42fbc9b6298210cf81300002680012990202c13608001047011bcfffffefbffffff5b5cfdfbd9ffe6f6fffdbfffffffff7ffefffbfdffbfffbbbcfd0c7a01fff75b5a5cf960003fe4203888002801f7f71212541140003fa0004302f385fe0008a4a5a3069fffc01bdf000240000000008001000402004000444300000104000000a4a30204260019090000000000000000000000000000000000027284200008a025030482c9401255
  | 2 => 0xbcfd0c7a01fff75b5a5cf960003fe420c70a4011055fd7c9ada39706266f5d4dc7080011055fd749aca39304262f5d0983080001015fd709ac831300202f5801000800000157d70000001100002f00008b67ff8d29effcbfbfdb6f9ae96efa778b63e78909eff4bfbfdb679a216ef8578b61a78109efd42fbc9b6398212ef81300067e8c216bb8b02f536d82c966727500024008016bb0902f5305020066704500026688016bb0b02f53658201667055000240080163b090035005020066204400002680016b90202c1361800126701100024000014b90802d0305020066504500000000014b90002c030100002650018b63e78109add4afbd9b669a214cf857
  | 3 => 0xff8a403905fff7dbbff79746267ffd4dbbebe7a909fff7bfbfdf77da217ff857bcff4c7a01fff7db5b5cfd62007fe4647b8a402905f7f792b7f71746267fb94d388a72ac21f7ffb2375715c2c97fb255388a402801f7f79213541542007fa044cf69a7910dffd76fbcbbf39c272ffd1b8b69a78109ffd72fbc9b7398212ff8130808000001f7d70210101100002fa00000082680017fd7202c137180012f7011
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x994c2c39af0104122851510ea9242055881ca4392f0a04d0a81019872924120d2234e1f543daeadce2a6bca55a7357ac2234e0b1430a82d8a20238a54a22562c000420310300001020001004082000042234e0b1430a82d8a20238a54a22562c55c31b4690f5792755edc65894d9a9d266b3d3c650fefbedd7aeaef156dbdfaa4483134610f4792555ac865014d989822230c1c440daeaccc2a6aca1525357a85140180280b528264169424880d0a0d22230c080409aaaccc22228a1425256a8000000000090280440200000005000802230c080400a82c8820228a1420256282230c080400a82c8820228a1420256282230c080400a82c8820228a142025628
  | 1 => 0xdddfbf7fbf6f55f3bddddfdfbdadbb5fddcf3f7fbf6555333dddd75ebdada957dddfbe3bbf2f15f3bd595bdfadacba5ffffbdfcefcffffefdfffeffbf7dffffbddcb1f4ebcf57d275dfdc75ab5dda9d3ddcb1e0abc2515231d59435aa58ca85399480c08ac0104020851410aa104205173605882c0b5aa2e436b6268c2d2e4f22230c080400a82c8820228a1420256282220408040008208020220204202442000000000000000000000000000000000dddfbf7fbfff7df7fdfddfdfbdfdbbdfddcf3f7fbff57d377dfdd75ebdfda9d78c9fa77d3f4a55d1bc949d973d2d1b0d8c8f277d3f4055113c9495163d2d0905995cac39af0b04d2a851598fa924325d
  | 2 => 0xaeaf67fd7f40d7193e96b5367f2f4d25ffffffffffffffffffffffffffffffffaebfe7fd7f4ad7d9be96bdb77f2f5f2d8c8f277d3f4055113c9495163d2d09058c8f277d3f4055113c9495163d2d0905fffffebbff2f97fbbf5b7bffefaefe7fddcf3e3bbf2515333d59535eadaca857fffffebbff2f97fbbf5b7bffefaefe7fbb7cecb9ef0b86daaa5379afeb26767dbb7cecb9ef0b86daaa5379afeb26767d994c2c39af0104122851510ea9242055994c2c39af0104122851510ea9242055bb7cecb9ef0b86daaa5379afeb26767dbb7cecb9ef0b86daaa5379afeb26767daa3ce4b96f0a86d8aa1239a76b26562dddcf3f7fbff57d377dfdd75ebdfda9d7
  | 3 => 0xffffffffffffffffffffffffffffffffddcf3f7fbff57d377dfdd75ebdfda9d7ffef7ffffff5ff3f7ffff77effffedf7dddfbf7fbfff7df7fdfddfdfbdfdbbdfdddfbf7fbfff7df7fdfddfdfbdfdbbdfddcf3f7fbff57d377dfdd75ebdfda9d7ffffffffff6fd7fbbfdfffffffafff7fddcf3f7fbf6555333dddd75ebdada957ddcf3f7fbf6555333dddd75ebdada9579dcf2f7dbf4155133cd5d51ebd2d2955
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x182040003040400050810000a101000142000000841800010820000210200004202000000180000002800000040000000600000008000000080000000
  | 1 => 0x50044020212481800460810008c1010009a208001204000009083000101060001c20c0003841000070810000e1010001c2000003440800068808000c104
  | 2 => 0x68004402512308089a01103058102060a82440c1103880822071008380c202070184020e0288081c01101038022010501c4020a030808140610082802202
  | 3 => 0x2280110334002202
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 58 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 26 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 58 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 58 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 58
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
  | 4 => 6
  | 5 => 120
  | 6 => 201
  | 7 => 34
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdc1ca0ccd4adb43b4482c4a44072978c3d13d8133903aafb
  | 5, 0 => 0x7e8f2c46773457ca76d601c774855a4a70eefa7370d9d4a36b4d523e696ae81268f51cd5682319a562feffeb6208524c61863044600c1d3b5f0462b75bde0d5c545498e953f9558e487e9af647d8245d478f8b3b427e0f7842044f13410fae653fd770803fa42d243f73e6823bfb8d6d3a7aac2437b700d336f89a48345067343215589e2fdcee3c2c6baf662a0a06c8286e01ab25ad92692569bf0d2001e5131f16380d1de835521de04a9a1d85073f1ae126f517e6405a176e577416003df014fbbb4614e17f6b13521a4211bbf7ff0fff6ae30b05641d09cec841092fded508aecf3c0691b10e0689a40105df7c3905cc285c0396778c025fdbb0022871cf
  | 5, 1 => 0xfdfac46bfddc18e5fd0e8560fb186d94f9c4a22cf930d9b0f5f76117f5573c97f35380cdf333b5c6f20aae76ede85006ed53d943ea902df2e6c9eb73e523537be46cd8a6e08f2cf6deae46badd84428cdd08c850dcddcbf3d7499829d580df38d201ca2dce760c0ecbfe41dec820962ec4e295d2bfeb62cbbcdf327ebbb7a2d7ba8106fbba1b872db73b0e7eb41bdfa3afcc21edad7867e2ac73ff0aa6097b51a5959dcca4709bb6a2a21a409d5b9fbf987ca09b92daf866927d812f92681a0d906417778cf3f1128b8202ef8a5ce42d89f82f5084d7cbee839d4b217f190f98
  | 6, 0 => 0x522a38b651c443dd515a3ada50b0460f4f6731104e94281c4e3017b24d9ba0ef4d0299cc4c6898454c67d2ee4c17dab44ad7f59e49a89f244975830c47d8245d4243f093407b37a23fd137863f1826db3c94afaa3bf16552393824c036f89a48351118923414ebf132d3405c3134c16c2f9e77af2e6782202d5ca2672d2c60c42c4f215328ff012d27d98ae827b9bfe126a2e5b72515df9724daf21d24da2cc6248a348c21c6893b205f4d0c1f16380d1e50a10f1e2ba0b81b578f6c1b184b8119f4ff20162a946a151f25271495c9761463a74f13f52d3d105d54730f6af4200cb5dee5092faa2e0752e6ef07433e02055409fa042f0bce019d2ee6001d64ce
  | 6, 1 => 0x9d2cc44c9d0fb10899c05aac9398e02492b362bf921eebfc91ad2c76906417778f5b40ab8df8ce198d14c11b8a84cfe2894af97988daa304887f5fa987cc21bc863508a8858b4ca8850e3b13839f2b3c82dce6947d2e058d7b72526d7909312678a547bc776eabe0770f4e3f75ff193a75cca94a757e6a6475294717742a373f736c0bfb7308fdf971afabd16ec079dc6d5a53076c9fb0bf6c3d0aee6c0b39fc6b17bd386ad94e7569762fd46951f2c968d6714f6808ddca661b91b66612c5fe65871af3648bc13a63f4caac62f7203662c36fa260f1b98160d41ead6029e0ea5e2e0e305bd38bd65b94dce95b4f406c58e6f25c57f58c9053d11bc953b9c923
  | 6, 2 => 0xf2c3a399eea19148ee9983a6ed2257f0ecfbfdd8ecfb3426ec678715eba9b53beba23326eb523aece9a3dbc4e89ea8cae4063d6fe14a65e5e0ea08dede79b842de666465de17f42adc6c9a6ddba59b63d96ae784d8d3f1efd8344ba8d74b0fead6950074d632fa80d04fcfb4cf3ca80cceef2316ce4bbfb5ce060c30cd02aab6c9b67325c4ba6a74c13b0927bce62531baa62ab4ba91efa4b9ac9224b89736d7b762f0afb6ae09a1b61e7e95b53566ecb331484eb32f8d75b2b1ba1eb1dd415cb0a6a580af59c7e4af19960bade2fa2fa99b710ca575048ea2b1593da25fa3a0a1f2bacda15198b3a096d74e9f9ebb499ee863539e13164a9d7cd1db9d5a4f72
  | 6, 3 => 0xfed8b612fe213dd2fa9d9133f9818a2df7eebdabf7af5776f62828bdf414322bf3c9e944
  | 7, 0 => 0xe4063d6fe39fa026e269044adc6c9a6dd7376358ceef2316c3e14ac6b762f0afaacb8ff0a78f08149dcd98c69a98d019974979bd92b4184b8fd54a877f5dffb975ff193a723d966c6d5a5307599be9b2569c8b90564c9356412d52ea34b0cb8f3414ebf12c356191258c480e21a8620b202fbf561f16380d1e29e5df0d59fc0a09e2bbbd090d6eb4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xab0a69bef
  | 5, 0 => 0x22f21c8693efa5ac24bdabdf89faac7e903020b8059e3b6156a86fc2f92119ba24822a6f00a2eebe9a93bcbba9aafc2f
  | 5, 1 => 0xa679636f09eb8a3c316178f09709aabd34e826f92faafa2fc264d9029a6fba7c2f7c8a487aebeb22fbef
  | 6, 0 => 0x10c708205bce21320830d70000f59c54814744750550001151d3d400d4cf3cd2064c41d438810350774e4831550c4314
  | 6, 1 => 0x402087bce20731c1c700f1c000f5152c40105152c03c81c054d44002f50e50d1c8388c0c38059930e38032f24b501751
  | 6, 2 => 0x75508dbd438c5553082000d454c1d11cc20f514c115c84874c95440941c029555459410e3c030d14e314204241595548
  | 6, 3 => 0x83c135c35248e
  | 7, 0 => 0x2010800440401020410410010020020820401c2042046041102
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 31 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_136 roots_136 6 s ws hint
  | 1 => checkCutEntry dom_348 roots_348 7 s ws hint
  | 2 => checkCutEntry dom_537 roots_537 7 s ws hint
  | 3 => checkCutEntry dom_556 roots_556 5 s ws hint
  | 4 => checkCutEntry dom_579 roots_579 6 s ws hint
  | 5 => checkCutEntry dom_598 roots_598 5 s ws hint
  | 6 => checkCutEntry dom_605 roots_605 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_606 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_136 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_348 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_537 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_556 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_579 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_598 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_605 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_606 goalM u ys) : RunD dom_606 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_606 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 62 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 62 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 56 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 56 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 9 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 0 = true)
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
def RootG (s : Nat) := ((roots_606.map (· &&& dom_606)).sublists.all
  (rootCheck dom_606 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_606 roots_606 goal_606 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_606

theorem low_606 : Lower dom_606 roots_606 goal_606 9 := S_606.noCircuit

def dom_610 : Nat := 0xffffffff00000000
def goal_610 : Nat := 0x5744330000000000
def roots_610 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_610 : Lower dom_610 roots_610 goal_610 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000, 57, 61)] (by decide +kernel) (by decide +kernel) low_541

def dom_611 : Nat := 0xffffffffffffffff
def goal_611 : Nat := 0x5744330055453000
def roots_611 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_611
def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (52, 60), (14, 30), (9, 41), (2, 18), (34, 50), (52, 54), (20, 28), (8, 12), (6, 22), (46, 62), (49, 57), (5, 13), (37, 45), (20, 22), (0, 16), (36, 44), (38, 54), (8, 24), (48, 56), (25, 57), (4, 12), (33, 41), (9, 13), (48, 50), (10, 26), (42, 58), (51, 50), (43, 41), (14, 12), (23, 22), (15, 13), (61, 60), (48, 16), (19, 18), (46, 44), (25, 24), (29, 13), (61, 45), (31, 30), (63, 62), (27, 26), (59, 57), (17, 16), (55, 54), (47, 45), (29, 28), (59, 58), (61, 57), (20, 16), (42, 40), (36, 60), (0, 18), (9, 45), (6, 30), (34, 54), (2, 50), (8, 13), (32, 44), (20, 60), (8, 26), (8, 44), (48, 58), (1, 41), (4, 28), (33, 57), (38, 62), (0, 24), (36, 45), (36, 54), (48, 57), (20, 54), (14, 62), (8, 56), (52, 62), (48, 60), (10, 30), (32, 56), (4, 13), (4, 22), (5, 45), (9, 57), (0, 12), (4, 44), (6, 54), (17, 57), (32, 41), (20, 30), (32, 50), (8, 28), (48, 54), (2, 22), (42, 62), (8, 41), (10, 58), (0, 40), (2, 26), (34, 58), (1, 13), (33, 45), (17, 18), (31, 62), (6, 12), (33, 40), (34, 18), (35, 41), (35, 50), (25, 41), (51, 54), (29, 30), (43, 45), (29, 57), (10, 18), (20, 24), (42, 50), (52, 56), (5, 12), (42, 41), (53, 60), (48, 40), (25, 28), (7, 13), (46, 30), (7, 22), (9, 24), (14, 22), (38, 44)]
def r1sG : List Nat := [0x20, 0x8, 0x34, 0xe, 0x9, 0x2, 0x22, 0x34, 0x14, 0x8, 0x6, 0x2e, 0x31, 0x5, 0x25, 0x14, 0x0, 0x24, 0x26, 0x8, 0x30, 0x19, 0x4, 0x21, 0x9, 0x30, 0xa, 0x2a, 0x33, 0x2b, 0xe, 0x17, 0xf, 0x3d, 0x30, 0x13, 0x2e, 0x19, 0x1d, 0x3d, 0x1f, 0x3f, 0x1b, 0x3b, 0x11, 0x37, 0x2f, 0x1d, 0x3b, 0x3d, 0x14, 0x2a, 0x24, 0x0, 0x9, 0x6, 0x22, 0x2, 0x8, 0x20, 0x14, 0x8, 0x8, 0x30, 0x1, 0x4, 0x21, 0x26, 0x0, 0x24, 0x24, 0x30, 0x14, 0xe, 0x8, 0x34, 0x30, 0xa, 0x20, 0x4, 0x4, 0x5, 0x9, 0x0, 0x4, 0x6, 0x11, 0x20, 0x14, 0x20, 0x8, 0x30, 0x2, 0x2a, 0x8, 0xa, 0x0, 0x2, 0x22, 0x1, 0x21, 0x11, 0x1f, 0x6, 0x21, 0x22, 0x23, 0x23, 0x19, 0x33, 0x1d, 0x2b, 0x1d, 0xa, 0x14, 0x2a, 0x34, 0x5, 0x2a, 0x35, 0x30, 0x19, 0x7, 0x2e, 0x7, 0x9, 0xe, 0x26]
def r2sG : List Nat := [0x28, 0x28, 0x3c, 0x1e, 0x29, 0x12, 0x32, 0x36, 0x1c, 0xc, 0x16, 0x3e, 0x39, 0xd, 0x2d, 0x16, 0x10, 0x2c, 0x36, 0x18, 0x38, 0x39, 0xc, 0x29, 0xd, 0x32, 0x1a, 0x3a, 0x32, 0x29, 0xc, 0x16, 0xd, 0x3c, 0x10, 0x12, 0x2c, 0x18, 0xd, 0x2d, 0x1e, 0x3e, 0x1a, 0x39, 0x10, 0x36, 0x2d, 0x1c, 0x3a, 0x39, 0x10, 0x28, 0x3c, 0x12, 0x2d, 0x1e, 0x36, 0x32, 0xd, 0x2c, 0x3c, 0x1a, 0x2c, 0x3a, 0x29, 0x1c, 0x39, 0x3e, 0x18, 0x2d, 0x36, 0x39, 0x36, 0x3e, 0x38, 0x3e, 0x3c, 0x1e, 0x38, 0xd, 0x16, 0x2d, 0x39, 0xc, 0x2c, 0x36, 0x39, 0x29, 0x1e, 0x32, 0x1c, 0x36, 0x16, 0x3e, 0x29, 0x3a, 0x28, 0x1a, 0x3a, 0xd, 0x2d, 0x12, 0x3e, 0xc, 0x28, 0x12, 0x29, 0x32, 0x29, 0x36, 0x1e, 0x2d, 0x39, 0x12, 0x18, 0x32, 0x38, 0xc, 0x29, 0x3c, 0x28, 0x1c, 0xd, 0x1e, 0x16, 0x18, 0x16, 0x2c]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0xf0f0f0c0c0c, 0x1d1d1d0c0c0c]
def goalM : Nat := goal_611 &&& dom_611
def NN : Nat → Nat
  | 4 => 2
  | 5 => 17
  | 6 => 71
  | 7 => 102
  | 8 => 71
  | 9 => 15
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd5da87f6552a76c
  | 5, 0 => 0xf73b13b9eb8d593ee83f8a57e2dae52fd8ed517fd556db70b231c619a003d5fd95c17780736551425f3012a640941126394f1b2d2e1ab7d91b3208f216f45e4c07aa95a4
  | 6, 0 => 0xe6fffb55e591e677e56ac478e3698546e1543bd1dd2bdee9dcb85069daa72c2ad744ed47d584a2f7d02ccf8dc280cf99bc9374fdba04a7adb58891e4b172093db156f43cae167fd3ac2d654dac0f3153a3d42156a34d2f04a1e865ad9e5b71c59cc568ab96053d6d94cbfea8947c9c0f8a51a20b833bb76a7c2cfebf7aff693375851f4274297a2b6e7a3c296d42bc7c6c6ae0f66a63b38269904ec964d741535f3c4d2a5d3301ae5b918d425b7022045ada0ff24ea6bafc4215edb13f88eb193f6dd6183d6089e83c2d61af38528371351ea9042e0e51102c7253a12bedc5d12944b2c825abcb01250708222235fa1d1b8980d91624abf315bd3f7a00c2f385
  | 6, 1 => 0xf992a896f87a955ef763aa46f652342df524d58eea5b84bfea406fbe
  | 7, 0 => 0xb5227ed9acb40d2eaaf7e2b6a96b3d5ea91b1992a898adeca76b4f4da4492d24a261a1ce9e4ff7719ba5a9de9946751498db402d95c7433b95afff05887b099183cbd3c083afd670829007037e3030dd7e2cecd0771b5901745d9d986addaf2e69904ec96767de4a66484c306439ebd662bc2e5c605cf9925879cfdf5874c9ef57106ce8561a9b1555dd894c51e93d2750b7641f49a68b814922911745f4d7b2373e2dd736727dff358231293457b9423131c399300d79e52e9e6d662b4d040024b4e40c225dc3161f89363b1e6f046d1b67bfdb1ab6872415626a951255565b1182c6e9109959ad103915951002172d07b2b3c604186bdd034c698500ed34bb
  | 7, 1 => 0xfd196846fc30d494faa05ebff768559bf5b4f1e4f288c9d8f1411580f0d31038f0799319f0296f4defd46819efa703a7ee73db6eee36c9a5ed496387ec99ef6de92497e1e910a478e8ff242ae71705cde1f74cd8e054cacfdc045d3fdba270bddb8b2c87d959f241d74d81e1d4596a20ce5414dacd9ff25ccc2a050dcabe2c2bca62ee03c98b03f2c803b939c53b428bbe29aebcbb6bf353
  | 8, 0 => 0xd3d6fe7acad7f953c9ad816cc98e47ffc77d5d96c563420fbc9c95ffb0bd8805af0a244eaab832bfa96bd003a8fc3611a69e95f1a5ef21d79b4c7f4297b7adba97b3be8391869cbe85cf5b43857f377784fccbd184135e9583b8206d83b31a7d824ebd768158eba37663a7c675aa92f964bb1a68644d152061ede05661b0ce8d60c081b76013f4555c8aa9605a910ab5567ab1f453cecfb7537f76e650c1bb7d4f1c75a54f05316f4cd3f7294ac786c9461f18e8424b4c733fd242ec3d9f9c853d0508da3cc117773b4067bb2ee5f83b2136416c20bd10b41c7f660e1c1160c61ae5543519b22bfc11c9fc590f1faec60d359d660cc079fc02fbbdeb0193adbd
  | 8, 1 => 0xedacebacece124ddec663512eb1c83bee7d7a280dae1e332d6363344
  | 9, 0 => 0xf61649e1e92497e1d43a869fc68acfd0c43bc065b03b1c5f9437159c8ff96af68f8b65ae8d2c30e48302b3d63e51fe3b3d084ce7196926bf17a485a0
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
  | 4, 0 => 0xc6c98a4a582864
  | 5, 0 => 0xc6c612296964b1815c69992296e6501825a5138605716122825651182056ea572c65c6960a1d6ea582c65ba95d01971b964d15b992c6096e44e1825b9844609695d11815
  | 5, 1 => 0x31bac98b5
  | 6, 0 => 0xbee5122c26be92c71416c6e64b1c26be748b0816c5948b0816bee4071426c6ea6548b64911420406c6e44e1c26031a5848a5c6e6111c26c5244e0816bd94d22c16c69a1948a6c695d11c16c6961244a6
  | 6, 1 => 0xc6e6523026a522c50406c6c6522c16c6ea582c76be96522836c594d24416beea595516b924050806bd92c70816be9a122856c6c4913816be969848a6c6e6522826c6ea574076c124450816bee4d22c56
  | 6, 2 => 0xbd44910816c594470816c1948b0816c6e6122c26c6ea572c76c6e6534906bee48a1426c699524416c695d22c166522c20406c695924416c6e9924426c2948b1416bee2c71426bd22c50816c2e4901426
  | 6, 3 => 0xc6e6501c26c6e4d244e6c6eb1848b6c6944e1c16c6e6134916c6ea5748c6c6ea6648b6c6e5924426c6ea654906c696122ca6c2e48b1426c6ea5748a6bee48c1426b922c50806bec48b1416bd34911416
  | 6, 4 => 0xbe95122c16c6e65348b6bd96122826c6964b1c16bd11c50816bee4d24056bee5124026
  | 7, 0 => 0xbeea5e65245efba965748c7031ba96122dafbaaa594917beea5244915efa596122ca702fba948a15afb99491282702f6522c205afb9244b1427bd949114205f1ba9a1948b7beea595d229efba969948a7beea645d241c0c6ea574906
  | 7, 1 => 0xbeea6848b15c0c6ea5748b6beea615d245c0bee6523026beea635d241efa5f6524417bee65240509efa5961244a702fb9948a09afba985948b702fb922c509afa5244f1417c6ea574912dc0beea523056beea5c65241efba96d94907
  | 7, 2 => 0xbeea5c6522df1a594912c17beea5f65241efba96522857c6ea5948b29f1baba594917c6e65245009c0be965848a6beea5949135ef65244e0817beea5948b0df1ba961244f7be465244205c0c594910816beea645d22defa5948b1417
  | 7, 3 => 0xc6ea594910defba98194917be991948b05f1ba965244a7c6ea5948b25c0c696522c1602f49114205afba97994907be9a1948b29efb9948b1427bee91949009c0c6e6524026beea5948c15efa5948b2017031a5244e05afba96524447
  | 7, 4 => 0xc6ea5749141efb9948b2027031b9244e09afba26524427031b9849109b1ba96524497031ba965229afa6865244a7be96522c905efa5244b1417be991749105f1b994912c27031a5749105afba948b2857beeae949115efb924501427
  | 7, 5 => 0xbee65848b09efba46522c27beea5244a15efba948b2457beea5d65245c0be948b1416031b9948b09afba16524427c6965244f05ef65244b0817beea5949035efba36524027031ba965231afb9948b2827be965748b05c0bee4901426
  | 7, 6 => 0xc6ea6849139efba94911437c6ea584912defa594912417be971949105c0be9a1948a6
  | 8, 0 => 0x31ba965244b7000bd94910816031ba9a19491702fba94914057beea595d2450802fb99491382702fb99612442702fba46524427000be94911416000c6e652442602fba96522c5702fba9919490702fa595d24417000c6ea59490602fba97d94917beeae9a194918
  | 8, 1 => 0xbee491142602fa594912c1702fba98d9490702fba96522ca7beea594913c58000beea52405602fbaba59491702fb99491402702fba96522c87000c6ea5244e602fba98994917000c6ea58491602fba96574907beea6865244e8beea5961244b8beea689194918
  | 8, 2 => 0xbeea59491405802fba9652443702fba965244a702fba96522c97000be96522c1602fba94912c5702fba9917491702fa59491141702fba9a124457000c6ea574916beea595d244b8000bee652402602fba965848b702fba991948b7000c6ea5948b602fba98594917
  | 8, 3 => 0xc696524416000bee6522c2602fa594913c1702fb994911427beea6865244b8000beea5948c602fba9652405702fba9652449702fba97194917000beea5948a6beea5961244f8000beea522c56031ba965244f702fb994912c2702fba965748b7beeb69a194918
  | 8, 4 => 0x2fba94913c57beea594912c5802fba9a1948b7beea686524458031ba9652450702fa59491381702fa646524417
  | 9, 0 => 0xbee652442602fba96524180beea524456beea595d245efba9652450702fa5949105afba965244e7beea5961245efba99194917031ba965245afba965244f702fba96522dafba96524457beea594912defba9a194917
  | 10, 0 => 0xbeea594916
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa00aa00aa00a0a0a0a0a0a0a0a0a0000000a00000005555ffff5555ffff5555555555555555555500005555000055005500550055005050505050505050333333333333333333333333303030300f0f0f0f0f0f0f0f0505ffff0505ffff00ffffff00ffffff00ff00ff00ff00ff0000ffff0000ffff00000000ffffffff
  | 1 => 0xfaaafaaafaaafaaafaaaf000faaaf000faaa0000faaa0000fa00fa00fa00fa00fa00f000fa00f000f5f5f0f0f5f5f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f000f000f000f000ecececececececececcccccceccccccccfcfcfcfcfcfcfcfccffccffccffccffccccccccccccccccaaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 2 => 0xffffffff00000000ffff0000ffff0000fff0f0f0fff0f0f0ffccffccffccffccffaaaaaaffaaaaaaffa0a0a0ffa0a0a0ff00ff00ff00ff00ff000000ff000000fcfcfcfcfcfcfcfcfcfcccccfcfcccccfcccfcccfcccfcccfafafafafafafafafafaf0f0fafaf0f0fafaaaaafafaaaaafafa0000fafa0000faf0aa00faf0aa00
  | 3 => 0xfffffffff0f0f0f0ffffffffcccccccc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2201d040000400000043cfe32120001014a14040000200000002e3c3800060000001404000000000000283c200000000fd7e8f9fffbffffffffc40156fdfefffc95e0287ffb9fffaffbc00144e5f8fef01140000090019809004000402108184484a0000e4002600640800104c080a0ac814008001318b6a1094001040468d8c23b551394fdfddf7fc7690e603fbf39701b541100b93d9e6981680c602d2f185234abf3ffecc7495ef691c2c3fb91273fd6a8f9ffebff6ffeff840156fdf6e7bfdfeafbffffffffffffc701dffdfffff95b42fbf1bfbd9ff9bb4300c92d7f5e5fc6a8f9ff6bfe67f6ff840116dcf6e7b762750ebd57fa71376e49569c569a73a
  | 1 => 0x7ea1fd78004602050043fffbf1a078184a817060004002000003fffbd020180802817060004000000003bfea902010006a01d040000402000043cff3612008184a015040000002000003cff340200808ddb540c009339bea9096e3d7c256ed8cdcb540c001338b6a1096e3d3c046ed8c00954040010009001006a3c28000818448014040000002000002c3d340000808dcebeec6b0222208038befdbfc046c68dc4beec6b0202208038befdbfc040c68ff4abffffeec769defe97f3dffbd1e7bddfeafffbbfbfbff9bbd7f1dfed7fdeddc4aaec6b020220803896f19fc040c6836a1fd78004600050043ffebb1a0701002817060004000000003bfea90201000
  | 2 => 0x89d8af142a8058ec891b6a963a9658c503957060094019809007bfee92309184deb550c001338b6a1097eff3c066ed8cfe4bfec6f424260867cbeffbfd2c0e7a36a1fd78004600050043ffebb1a0701016a15040000200000003efe3802060006a4bd040e4042600644bcff36d280a1a020150400000000000038fe200200000dcffeec6b133ab6a139fefdbfc46edecdcdfeec6b1202b08138fefdbfc048decdc4beec6b0202208038befdbfc040c68feb5fdf801778b6f10d7fffbf1e6fd9cdeb570e001738b6a1097fffbd066fd8c36b5fd78014609051047ffebb1a0f19402957060014009001007bfea902091842295d040010409001047efe3a1208194
  | 3 => 0xddfdefd42bb3dbee999febd7fad6fdcddddaafd6baa07aec8b9b6f9ffe965ced
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x441941840c680a5044248c121a070100400801800028020044040c10100600000000000000000000000000000000000fffeffffffbbff7bfffdf7ffffdfeffffbbe6be7bf397f5afbbdb73ede5f8fef7a9e6a66bf217f5ab3b5b72e9e1d8decabb441c7a5187e1af89987324c5a0b0fdaa060c03d393b4a5990a312c0468f8ca7f5959944ded4b75c5ed8f761fb731787f1959944ded4a75c5ac8d361f27317215f1f27c2c44495a22f1c2c3eb91073a57e9fbfc29ac431ee6d54fd7fdb6273d56abfb95abb81614f6c70ddf3c7e6f3500a2a201a2101400324300c920584e085609599409a80214c4840d161c262137e2642aa1509a01224a4956dc549a728
  | 1 => 0x8ee1d4d865debaaf5cd2cbd361e27b1c8ea1c0d8255ebaae5cd2cbd341627b0c0a81404025443a8e10928b020020190c8ee1d4d865debaaf5cd2cbd361e27b1c8ea1c0d8255ebaae5cd2cbd341627b0cfebeeafebf3bff7afff5f7ffdf5fefecdea0e0d83d3bbb6a5dd0e3d3c146ef8c5a8060403d213b4a1190a30280048d8c8ea0c0d8251aba2a5cd0c3d341426b0c5c0aea7ebb23ab68a7e167c99f04ece8580a6a66bb212b48a3a127089e048ce8795f7f67fbe56fdda3af3f2cbebd9cfb580a6a66bb212b48a3a5370c9e058ce8580a6a66bb212b48a3a127089e048ce80441941840c680a5044248c121a0701000010000004400840002080000201000
  | 2 => 0x81d9bd55eaf65feddb5b6a923ab658d77a9f6a66bf657fdeb3b7bf2e9e3d9decfeb5e0debd7ffffefdd3eff3cd7eff8cfffffffffffffffffffbeffbfffeffff2ed5d45ee5c6febfb4d3cfe32db8791c2e95c05ea546febeb4d3cfe30d38790caff5d5dfe5defebffcdbcff36dfa7b1f2a954046a5447e9eb0938f220c38190cdeaaeafebf3bbb6afff1e7dbdf46efec5a8a6a66bf213b4ab3b1a70a9e048decdeaaeafebf3bbb6afff1e7dbdf46efecdee1f4d87dffbbef5dd2ebd3e1e6ff9cdea1e0d83d7fbbee5dd2ebd3c166ff8c5ec1f4587de7bbef15d2ebc3a1a4fd9c5a8160403d653bce1192ab0280249d8c5ec1f4587de7bbef15d2ebc3a1a4fd9c
  | 3 => 0xdff9fdddffffffefdfdbebd3fbf6ffdfd9dbff77fbf77fedfbfb6f9abeb6dcff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1083800000084140000004208000000210300000010810000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x48838000002440c0000010214000000810900000040840000002041c000001020a0000008103000000408100000018408000000c200000000510200000020810000000842800000042120000002108
  | 2 => 0x60840000003041c000001820a000000c1040000006081800000304080000014212000000a1080000005083800000284140000014208000000a10300000050810000002840000000122120000009108
  | 3 => 0x80848000004040c000001c214000000e10900000070840000003841c000001c20a000000e104000000708180000038408000001c200000000d10800000068838000003440c0000018214000000c109
  | 4 => 0x46085000002304240000118210000008c10700000460828000023040c000011820400000511020000028880000001304080000090204000001210a00000090848000004840c0000022206000001010a
  | 5 => 0x424101000020488240001024406000080e20900004071018000202482400001a021400000d010900000680818000025440c0000122210000009110700000488830000024042800001202120000090103
  | 6 => 0xc46101000060388080003018404000180a2020000c04101000060088080002890404000140e2020000a0610100005028808000280440400008d0209000044a901800022408240001118412000084c202
  | 7 => 0x14091018000a0408240005020406000280e20900014071018000a0388080005018412000280c20500014061010000a0108080005004412000280220800014011038000a00881400050044060002802202
  | 8 => 0x1c049048000e020828000701041200038082020001c021010000e008828000700441000038022070001c011028000e0088080006090404000300a20700014681048000a14480000050984040002812209
  | 9 => 0x240410500012020824000900441400044d0203000204610500010230824000801c41400040092090001c481048000e144800000709040400038102090001c081018000e028820000701440e000380a205
  | 10 => 0x2c0610380016030814000b01840400054d02090002a4810480015230824000a918404000544c2020002a24101000122308280009118412000480e20a00024071048001203880c00090184120004809209
  | 11 => 0xa2061010005102880800288104040014404202000a2011010001a04080c000d012406000680820300032481018001923080c000c824406000640e2030002c6810480016230808000b0204140005810209
  | 12 => 0x1220610380091020820004881040e00244022080012201103800900388280048004414002300920900118011050008c008808002a8184040015002202000a246101000511308080028890404001440e202
  | 13 => 0x130011018009524080c004a91840600254122030012a081048009504080c004a81c4060025408203001280290100094008824004a004404002448c20800122461038009104080c004881c410002440e207
  | 14 => 0x22801104800d804880c006c0224060036009203001b001101800d4024824006a00a4040035002209001a801103800d4008814006a004408003500220200132081018009903080c004c022406002600d203
  | 15 => 0xe8244818187412038c0c3a090146061c4648c3030d0200718486810028c2434060a26041a0300a3020d0180318106412240c24008c01c406004600d20300230049018011800880c008a012412004500220a
  | 16 => 0x8e0044a981c7002038c0e380101460718254023098c00468184c6002240c2a3001120613180080e3098c00405184b6002230c09b0010a2604d80084c3026c0040518136002018c083a091a06061d04895303
  | 17 => 0x2386c8046071c26402303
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
  | 5 => 13
  | 6 => 263
  | 7 => 1599
  | 8 => 739
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdaddceff73253eff0680bbce07fb20b7436543e742eb04065e951a94d5cde61330e7048245e6a9c1dee59720963094b07d01fba
  | 6, 0 => 0x47980251477b1f0a473a499b4409bdab4144e7c740c4d879404250193d72ef833cc117773c9512c53a02e50839f91ed439433a0538fe4cb0373e2dd736b8aa6b3599efe9349e839733b9eedc31e3828030bf3d6b2fa9f1c02e1cad032ba5ffb52ba4083a295eae5b280cc95c27a1240326ff98652611cae9245e6a9c219e0bb4218fa84c20b631d91f4e0f841df84f771c0d9b1b1bfc29521b30e09c1af56c211ae554351a483e0e19b22bfc1958866018deb52017cbc4ac17a31fb217313fd415626a95154397f614fee2701342e5c210ee821f0fcee0b20f8991300cc079fc0bb8a8570a0a894309ca3c7307e4a9e305884d9203f0acea03eb4c5903a3476d
  | 6, 1 => 0x7f0ec4f07ed66e1b7ec07d7c7e725d257de8fb6d7dc700267dbea3ba7c3cca717a79b1197a1f36da78c7d28f78b8f9af78405475770b405c76b9e0d176b8477b75d46a7d75aa92f97420651a73dfbc946e4d7f436e0c1b7a6db210f36c5ea62e6b347b8c6accfe026a71ae7769904ec96958d6f5673687f3663403d164035654636c94f6631bf0d661ede05660c081b75fc6bce35f0a69ed5efb466b5e0dea5f5c0d382b5beff7175bdd61fb5b1f759f59dbf336597555ca591e1344589f880357dbdf2756e1caf95489b451541a5c1e53cecfb753a95c0052cb872d5280532c50fe79e35083e60f4f05316f4e94ed784e5d29864d0203e74ac786c9497e74ef
  | 6, 2 => 0xb60bfa03b48ff069b428acc5b33ceeaab242d147b20b5324b04cdbf9b032040cb00d08f9aee0b267aebde5ffaeb3f581ad70f268ad2f0939ad11b575abec032cab1b35d6aab832bfa947c278a8fc3611a8d40acfa69a7a0fa65d0880a65626c8a3f2b3b4a3d30b34a209c29ca0db3c5da005cb279fda9dc89fa2c3689efa90e699e4e119998a422798940abd96d9a765965f13919435a3179408e63192f2a53d928ec28e922168eb91ad6bb691890385902d15658e7991498df28d768de547768d732fd38d33683c8bef6abf8bb502af8b050d718927fbe4872cb61a853c1bd2851a43c484fccbd184f7b4188481453e82d7a0438232a1da8158eba3809abfda
  | 6, 3 => 0xf4510e95f10fbf29f1029d72ef6025b2ef09ed80ee98d65eece2db79ecc4f2ccec93db8bea4576f6e92497e1e6b669dfe608e6a1e4d57eaee46f0d3ce2a0962de141b29be0e26909dff142aade47c452db70549adb43f8d2da5d1d45d953f3f2d948efe0d8ef46a9d86803b2d66bb3abd6400822d587e704d41e9489d3d6fe7ad3cdbaf8d273bda9d1e8cc3bcf901052cf686a74ce5414dacc4a718dcb073168cad7f953cab81849caacd43fc9ae63aec88154a6c6cec2f8c696a34bc563420fc2bbe6b8c217f7f3c1013618c04647aac016319cbffa645cbee687b0bbc11bc5bbc0a45bbb679313ba8f2145ba85ad18b968386bb960946db897356fb86a5815
  | 6, 4 => 0xfefe9541f92fc32cf919a8dff78b4829f620701af5ef0822f523d162
  | 7, 0 => 0xa51d1c70a49c2db0a01adfb09d91879099f5786097f4255097d9607090422d808c04d1d08a8fb0e0895d519084c4a9c083a96f1083591010830b99c08028ac807f6a0f707c6446507a1618d0749dc2006e0c14b06d133fa06be7c2e0674bcee0620bd3c05f6b71805d8cb2a059b6dd3058f39b40583d111056f8ba10563a45b0561ace0054815c90503086d047e8d1504670a8d03ba6ecd03a7a7ad039588ff0361e5ad0347639502fbbdeb02e6971702b9da3102a7a996027cdd0e025996190229321f02183250020343d901e3068e01d1256801b19fba01a92f72019f51af015f4010015055d40121f5f800f5391200bd3d0b0092426300252651001528ba
  | 7, 1 => 0x134279a91335f19a131cc85012ca7d2a12b585661205328f11f4ba6d11c9fc591194d57e1158bc8d1149fa7a1148cdc7111de44b111ae5d61105561310d730f710a9150610873aff1056c74b1055315d103e1b850fda3c340f8fbf640f243d870eedf3a90eed89e40ee047db0edc4daa0ed4b88e0ec4bc360eb3ce750ea75f080e8b91c80e86711a0e7fee610e68f5ce0e5684bd0df8e8330ded94520ddee6bb0db338d30daeef0b0d3f58fe0d2ba0550d1a20270cdeecc20cd3e9650cc6f0a90cb2e1170c9f1b370c3de4c00c20b9970c0e0fa50c00a7250bb355150b678fe90b24a2690b19df0c0b0d59c30ab1ebd10ab15ee20a668a080a561c400a53ac4d
  | 7, 2 => 0x1ea89fbe1e85d81f1e62bed11e5db8e11e0c97d61d64beba1cf95bda1cdb8b601cc1c7601ca711891c88066d1c7c34b81c76d1741c4e0fb71c3591581c02e4e51bfb65241bf4b44a1bb5a1481b9f5cc01b8f4bc21b5aa7ce1b23c71b1afbfcb51adb9ef91ac45ac51a939d131a76b50e1a39cc121a347cf11a25ff451a0a201f1a0397ba19d70d6819b45c2419b05df419693037196926bf1961052318917f94182077a418054bf517f0077617bc20f017a485a01769b970176707ad1747ce4016ed244d169ad4dc1637db9c1609134215bf0bfb1583c784151d51991515e26115071ac814fe03e214e6bfac149d60bf149a4ea11445250913fda563135185f9
  | 7, 3 => 0x27cf6e9327a2b1ad27925cca2726dd47271aa6fe2707435d2697a00626861ffe2632df0926181ab626144d3625f5829225f197ff25ee441c25e2d44e25c5d19325c2904225836aef25714c41255eaa50252e6d2424fa450124d0f924248e50e92467abd6242a74e023efb98523c6e0e123b8e5ec2379a87f2305e8be22dbc8ec22cfb36122c998b72299004d226c379d2212b4e321ff0c2e21ea349621bffba72195a69b219084bb217de21421701c682161cccc2119360620ca4b5d20b14afe20a238c7208bba5d2079f9a7207298f2202a01302029d5db200eb3ab1ff874121fd910571fcef5c61fce055d1fc1b3651fa9b9161fa76a351f78d0de1ebdfcf9
  | 7, 4 => 0x3329962933249109331102a833036e7132dfb21b32bb90e1327543783214bfa63152907e313272c43117d85f3107d3ae30f28d1230ecf62730dec58c30d17f813051d11d304cf6a43044b910303247ff301414052fea989c2fd90f922f775b232f6d227a2f3aa9432f2e2fe42f299ce72f2664432ee197fb2ec9d9302e8270162e79a6882e65c3952e5fbd242e4758f72e0b2f292ddbe4da2d7eac952d35760e2d0065ab2cbfb75d2c313b222bdc242a2b3bdd772b351a482b32ee6b2aeff1232ada82fe2ac3caa42abf74ef2a9ca8a52a71985b2a2ea35d2a20277c2a0762db2a003ae829cb7a7329314a1e2920d6ee28e0b011289b69732841265827d27a5a
  | 7, 5 => 0x3c1fe1e43bf311ba3bed95723bece3b13bbb8b303ba453603b901f663b6671ed3b5254473b43119b3b1437703aca73853a92f0d43a7d2b673a55b58f3a36b6f73a1fbb533a1a9e3839f2dbb639f21f0339eff24439bc08b2393738c13928b26a38f267cf38d19d2a38c9538e38c12eb93899b8e138849703386f850c382d8f77380f69e337c08b40376740cf375c328c37505abd36f1a5a3366071743622fc1e35f71da635ef6b4e35d968a535a4da9635a12634359e71ba3591fcdb359128c13575458e3565de743547974b353ffe89353f367834aeaf243451beab340559ee3401e4ed33addc9633903684338c9ad23382f62c33746944337098c033513a60
  | 7, 6 => 0x4562d1234561370c44f4c6ba44f42c9f44b0b53e4489c9a3446609b64458f2cf4430796e43f6d54543dfd7f743c11da543aa95c643a6d475434f229643493064430a153a42e23c0142e11d4e4266f78e41c5b64e41a9c89f415b109441588a444156fa74411f0c834100b1e840e06b1a40bcbb6b40ba3bb340afbfe74099c03b4081e884402a8e57401b48293fc476753fbefea83fbcbaf63fad42e13ed09b7a3e8136503e51fe3b3e4848ff3e4480d63e26d9273e2424c43e19f81b3e098a5f3e0301fa3dccbcab3d82a2f13d5edcee3d4d40833d43831d3d084ce73d0508da3cf4fcd73ce8e9cf3cc27f323cb7623b3c6977bf3c4b2c0a3c2e28d93c2cd2ad
  | 7, 7 => 0x50fc017750f4e59f50ea8c8450e8874550e104eb50b5442c50a59c72503e3f225013ea854fb750c94f5a6fd74f441adf4f1c75a54ebdb7684e6f394b4e2ff7f04e2131124e10be834da171e74d10dd8a4ce720e54cd3f7294ccdf8da4c1de4d44bef9b8c4bd9cfc74bb0e9804b6826694b60c5b44b0d0d604ae809a44ade5a0e4a09a24d49f4ecd249e5b89349b4c2b24999aeaa4994a8ba4926880b4860daab485e2aaa4834c39b48304bb3481d829d4815a6f347a0981e47989971478ccd3c475ea2df475371634747bfe04740003f473a79e0473a6d92470c6477470a306646c7d16746ba48254687337a466cb1ec466217a945d5b36a45b5059c458c1b08
  | 7, 8 => 0x5a7eec075a7a003d5a757c235a6a0df85a64b4d15a5fdbb45a4b484e5a306ec75a0fd8f959d8d2e559b3c6df599470e7595afd9158e7d52758cc699658c7437a58c2ef5958871ddb5813abce57b0a42f57a6a01357921b40577c15f457682afb574734635718f8f75710d06856c33a9c56bb660a569e151f56590b9556337c8455eaa36555ca7c5c55283ab7550f9dbf55073dee5500c4df54faefe554bb755d54b215105488d84254617bf9544daeb95431b23f53ed427d536cf03a536b4792534c3a7b532e921852f39ba152dfc42352df7491528b5c3a528577355281da565270ec6c52368d01520551e451b94a61514047fd513f899f512fe88d5109f326
  | 7, 9 => 0x6511e6c664b7656c64a1620b64818a9364581fd06438e66363d96ca563d4c5626397fc7263965c286390d3ff6374814a63589d11634e7c646336422f632a33a462adb27b6245d47962102443620a527061b0ce8d61a2505e61a039b761727cfb612e0d7f60d35735605c2bfe602ebcf16013f455600de0735ff7d54a5fdec53c5f83829a5f66e6445f6459b65f13a1b05f084a655ef83f6a5e10994d5dba74a65d97f1e35d77cc6b5d4631575d45a2725cd935075cd503df5c7765665c6324015c53f51c5c46243c5bf745775bef64405be538835b60eb4b5b10def85b0631845aef23a75aca5d735ac8756d5abbfee35ab8a9c85aa977295a9cf1fb5a910ab5
  | 7, 10 => 0x70e8ab9670e0d1a870d5ec677099c0fc706fd944704a4f11702f39207029630f6fef05cc6fa45a446f8f93f16eddc44e6ec2e4276e8780f26e7696f56dd70a656da5f5c16d4134c46ceed5706c80242e6c5367486bfb0bf96bb6c94b6ba0ff156b9ca6a46b8144326ac73ba76ac4e77d6aac26a66a697e6b6a55e1356a38ec4f69de091c69cae70769bafb03699d812669904ec96986998d697c5b606954d601691bc38168ff83c268cd9ffa68b27b47689eda76689777d86877967c67cb137d67adb0e367a06a60679b2929676e5419676bb23d674f3f17671b739666cfefe166c5605c66c18c7965f1537665d5f467658297b7655c4e5a655258d665413596
  | 7, 11 => 0x7b103aa87ac94e767a9eb29b7a713cd17a6bf5b27a5ac6337a4f336e7a37ebe47a372d217a32e6c479ef6f1079c9e69c799b7a1478ec302a78de9bf378c7f7e578ba6f2e789de8b6786dfc597860e639785ddb12784fc85f78251edf77dfd53c77c666a777917805777857d8776ab1d276f1fb2d76e3013076ccbe8c76b76865769f1642768ba3d075ec322d75c2e14375a42d477590c5d1758c81967529fb577527fdbd74fb6bb774ee7fdf74ebb28b74d710f474bcc57d7490c7ba7440f1177412504373fdb2f273b7125c73a3b3b1737778e67321729572f8e37072b857c072789a297251af63722f623071fe46de71a437ce715adeae71541dde712455ae
  | 7, 12 => 0x86e3b0dd86bb989c865fd91e86453eb9863b8cb8862c97c6861a5c81861792ec860c2be685f6bca685cf5b4385b33c3885ae3d06857f377785721f6a855a7e30854cb0a884f31695845c63d2845b963e84135e95840206a984013d9683f73f8a83b31a7d835a65e8833c7e9483114e2f83079e27830396188302b3d682ba6682827e243c821e523581fde21281eb355181975c238160c73d81450cb28128f3f380d3e754806943d180458e7c80268b7b801aad267fb14ce97f34c9357f21f4997f1dbf9e7eb39aa37ea0a7df7e75968a7e5eb0787e518dcc7e151cff7daf3cfa7ccc37567c9f7e7c7c2e85b57bac4d1a7b6045637b5ee8917b5eaecb7b1a20cb
  | 7, 13 => 0x905037549032bced8ff96af68fe7fc698f96ee148f912a818f8f0fa98f8b65ae8f81b9038f58e8148ec451bd8eaae5848e902fad8e7492bd8e6f71098e61c71e8e1aba328dff03848de46b678db1fd5d8d9ebf6c8d9ceb668d7869e68d4af77b8d2c30e48cc9e67e8ca6ef548c94a7298c7335da8c6c2dc88c3a62658bfc04118bd22dd88b8ad6f08b67488a8b44d04c8b2008838b1cd1a88aeaa6c08abe8f1b8ab8eb818aa2abe88a7a9db88a0fc32e89de612189a4a62e899828d68952d79488f9edfc88c3af0188bd9cde88808b158869664f88578a108856fc838826a03488013b6787e8f73b87d4677187a82a1f8789fb9f877e346f87299de48710d376
  | 7, 14 => 0x9b972dfd9b8c98c79b7ed9389acb50b09ac5bc769a8d7d6a9a8bcbe09a799d4d9a2a447c99fc2b8699bcd2b799bb987e99b88cb79996391b998bcfd1994a6c0899243b9f99183873990ffb6b98e1b65698b083f698810d0a985061c69811ba83980fa25b980f33cf97fd6b5a97e1baec97b23759979cf6bc976c89139754dd7a9754ba519747c874973b0d54970f84cc96ed6b4b96d72ef996d0132196cd8fb596816d65964c72dd964b013c96305e1095dd264195cc24b495b46faf9553881e9518109c94b0dbf19458a6189437159c93d89f2993b3d8f593a2254a937ec4bf93384e8a928fe50f91e1923691dab36f91b813ea91b5b1629172545f907077f5
  | 7, 15 => 0xa406231da3fa3dfaa3d083eda3ae62ffa39c9fa5a3731f65a33576f6a304b735a2f38e3ea2c93c18a2ac4ab7a2ab898aa26ac316a22151bea214873fa1e07972a1c22db6a18855f8a13bd84ba138fd27a101dc92a0c3716fa0c2a23ca0a58af5a093d74aa05159cca03a73baa0052527a004ef189fbc83de9f67cab99f56ae149f20049d9f1e0d229f1871cb9f0dd7639ee124629e7b41be9e6f30de9e5fc3239e59eb029e45c9dc9e2963479df6a84e9de0fd1e9da65c4f9d9b72049d97ea119d1c0c8f9cf729b79cee2e9c9cd5fbe69cbeb7b09ca0aa3d9c926e6c9c8572a49c80d7bd9c7a4f819c6d66999c6395789c5dfccc9c17c1819c13af269c0945a0
  | 7, 16 => 0xac94aec3ac749abdac4ef3ffac203c81abd91068abcc8859ab7c776eab7b52adab65e7feaaf732baaae7c260aac96360aab832bfaaae7d83aa82d705aa66f2ccaa452991aa442fa1a9ca4d2aa9b63e9ca9b0a30ba9925c3da97724a4a94faecca927f774a8c30515a8bd2881a8923cbda85b9c23a84a90f6a82dc7b3a82101fba7e03bcaa7ba6418a7af40b0a77d7de0a76cd643a74efc98a70c7473a7070867a6b98814a6ae84b7a69d391fa697cd48a65b951ea6375980a61e2418a5ef21d7a5eb0311a5ea9f91a5d302cca59a240ca5999a12a596fabaa5904268a572f865a55d8768a54213c6a53f8738a51841d6a4f8a110a4ba1775a4862226a4232d48
  | 7, 17 => 0xb737b8cab72f4b60b72a0472b6bbff2ab6355c70b60754e6b59bbf22b58ff299b4ab2536b38e79e9b3686ebfb34d471eb33dffa7b3129c5ab2e7db00b2b438ddb2a532c5b2a359d7b28f99edb274a0a9b247c34fb2069b61b1908a5bb177d426b1475694b1406cdcb11cca9ab0c950beb0bd8805b0772feeb061d35ab03b1c5faff5dbc7afec201eafe9653dafd6dd83afb5dacfafa76697afa392a4af9efe90af78aea8af6bc115af6a54ceaf365ea7af0aef8caf0a244eaee12d39aed207f3aea8cd7cae7a07f8ae45eeb5ae44786daddc392fadcd7a96adb930bdadaa5cebad8c73d7ad7a433cad1d08aaacfbcbc5acbf819aacbd3eedacb391a9ac9f17cb
  | 7, 18 => 0xc26e9b1ec23c5316c23bb69dc22b236ac21c3bcac16eae9ec1438dfbc10593c9c0b58cbbc0aa5d7fc0a7fd53c091d8acc091a5a1bfd9b46ebfb38835bee8615dbe7b933dbe652655be4929dbbdfad6fbbddfe1a1bdd8c9eebdad5056bd70375abd53855abd481cb7bd266794bcf879d7bcd3a035bc9c95ffbc9951f2bc7ca571bc55608fbc4e049dbbfcd59abbf2c6b6bbf2c071bbebe30abbebc4febbe6e79bbb82aa29bb67af18bad4b0d3ba90fbf4ba6bf53cba2fc850b9cec865b9c6ad7bb9aee750b95e2b6eb95051cab9238bb6b911a0c1b906d2ffb8f3b578b8d47297b88f46ecb886036bb8565946b8261bbdb7bed18eb77e2effb758a4ccb754d458
  | 7, 19 => 0xcd8357a1cd6e5279ccef4fa8ccc52a17ccbede5fccbc92c1cca526a2cc98182ccc7a28d9cc78d20ecc684041cc5e9a47cc5b0663cc42b60ecc224b71cc198cebcbeb7834cbd552eecb7d8f0bcacb0db8caa18f6cca5bcfe1ca4c27f1ca04774ec9afe55ec990969fc98e47ffc92b194cc92149e9c8f98b0cc8e2cba9c8dd4c28c8375860c8357a45c82649cac81b12f1c7edc099c7eb7b10c7c662d3c7946106c779ab2fc7781b5fc775e74ec75aa013c758fffbc734e136c6a09950c68acfd0c6883aeec661e568c5dbc5b7c5d82793c5ca4838c56636b9c55fe387c53eb494c43bc065c42a97ccc4164caec4085248c3f04a81c364193ac35a0575c2f087e7
  | 7, 20 => 0xd4f48f2ad4f2c122d4deb343d4861306d44c5213d4468e80d43a869fd3ff0dd7d3f580b8d3cd493ed3b5450fd3a2fce4d39eec29d39ec4c8d39a4900d39501efd388e184d3818b95d379eceed338bdb8d3265b1ad3172ba3d313bffed30a59ccd2e08393d2b65212d2a60669d2a51400d2a20839d2754b53d257e8b9d24558f5d2103e12d1f976edd1cd8381d1cce4d6d1c7e360d1a0f434d187ef47d171a6aed16ca0bed1566dadd1231b07d1214eecd0e6e6dcd0b349a4d0b2fbe9d062548ed036f19ed03143f6d02922dad00843b7cfa62661cf73c5f6cf65523ecf41e8d0cf1271e4cef74cf6ce997a87ce8dcdf0ce0efbdece078ca6cdfbffc3cdae86e1
  | 7, 21 => 0xe1a24e89e14517a5e10d1fe4e0c9b74ce0c6e272e07f22d5e04d6edde038781ae01a30f1e00571fedf8148cadf739b43df66fd53df4022ffdf138139df0bc77bdeeb28edded47e93deca2a17de9c937dde80763cde50ece8de49630fde4702eade0bfbe5ddea6151dd4aeceedd22f5f6dcf66048dcda7a6fdcd7dd1cdcd08353dcc898cddc8da6cedc15be7adc0b8b92daaba938da8c7f71d9fde2d5d9ae803cd982c8fbd92ea3f0d892d8add871de4cd851463bd8316a54d824896ad823951fd801ed6ad7bd6d5dd7bcbfb8d7ab8a96d78d448dd76bb5dbd75e8d0fd74112a8d6a543cfd61a4d78d6058811d5d9e0d6d5b41e40d55ef992d5443201d5013d03
  | 7, 22 => 0xebaed3bfeb938e81eb8cd559eb815009eb7e1f2aeb6c59e1eb5e58f4eb406b8feb38b4eae9d791d3e9c71409e93d90ece935373ae92497e1e9060583e8e13f4fe8d59ba0e8cf8ba4e89fb0f7e89f5651e894ba39e8553c97e81fda29e7bb8375e77e958de73ba6c9e7253829e6e489dbe69551c9e6936f92e669c3c7e6334511e626c786e5dd2317e5c458a1e59d0d2be5728106e56e18dee56ad4d1e54b2a26e542f83be504fe09e4e24000e4c28beae4a9c7bfe4a63fcce4966ad9e3c50175e393c85fe38f2d78e38d55f2e3866ba8e36c5287e311d1c1e2f73a11e2af43c4e283c095e2785dd5e27552aee26d9beee249a68be222f463e2128133e2096b8b
  | 7, 23 => 0xf5e05daef5c74da0f5c1b207f57ec026f563e839f53ba919f5325572f52f2ce4f5118c29f4ee35ecf4dc3bf3f4c78678f4bc46d5f4ad3575f49777c3f4581c32f423b802f4211c37f3eb797df3a8a818f3733036f30494acf2a68acdf280ddebf2809105f25261f5f20d0738f1e56bfbf1ce1097f1b2d8fef1a7b5dbf18b6326f16df488f1630055f11de759f1167821f0c49457f0b6b375f0a84d10f0857a5ff07d3df4f05e0487efebc632efbefaafefb9323aef3f8a25ef14a663eeea3911ee985603ee8ca3acee796e1bee769129ee68e027ee459ecdee2a154aedf3b601ed7dc820ed2a2a1aed0f2146ecf958ccec41d777ec32fe97ec2b23eaebcc5e3c
  | 7, 24 => 0xfff63976ffc10572ff9b1b81ff945926ff86098aff65b8ccff478495fef7b384fee73185fede0965febe2d6bfeb63db1fe7dc54dfe770e46fe76d2c8fe554becfde5d6e4fda51dacfda25f83fd44f826fd05efccfcc3aa8ffcb47adbfcaa14ddfc8be407fc8bca0cfc5b6cf1fc24ab7bfbf39ec3fbec75b6fb88fb78fb6f852efb6b201bfb155584fabe92b9faa6bb02fa2d097df9d2155ff9b38880f93a5051f8dbc959f8dbbda0f8b620baf871b900f86ed2d7f848f742f82e5cddf8037aa5f7f54a0af7d8efe4f7b5f41df7b5ac65f798909bf782419cf7717167f73547c4f6b5bc52f68e4a3df644ed0ff644b462f61649e1f6144ec5f5e6a71c
  | 8, 0 => 0x1742223f16ff67ae16ed244d16c885cc169ad4dc167ebc1d159b56a6155b070714f312d4147be17a14755aa7147387c814445611141f8fdd140ddc3213cb5eb413b478a212c7ac7e12a036a6128177ed126ac74e11f546a6111d5c611101c9f510bcd6ce10af5719109989db106602d20ff454690f8db40e0f88aeee0f1c517e0ecd7e060eb2ba8a0e532e160e50224f0db6ae630db3a33c0d2c2e290cda57470c5bdf350c041eab0bedd9ed0b8bbf6b0b15b6280ae68dfb0a5133e10a4a1809092808eb0907828d07852a5a076d9aca07540f0805c078cc0544cdf604e56c62046cf47e04338c780426a54102e9db240296fcee011dc73700f26ece001d03d1
  | 8, 1 => 0x2a9cb8fe2a3604122a339e2929e93d17293de18527a4a97826c74c0625e00859250036df24f1d90e24923197241a19e7240356ad23fc0e4423d4986c23b78f482370825c22f2b3902222d2642209c14921f40ce021b4474221a9023c2075d0ad2070a600200eb3ab1fbe639e1f96edc61f505e561f28e87e1eb180c41eaec2be1dbf2e791dad523a1da3c2791d22f2e51d0c61251cf1298c1ce606691cc9b3b41c8d2d2f1c02e4e51b9b06e31b54b30e1b36540e1af782c81ad3e37a1a6beff41a51558f1a28899f19b15e681983ef5b196926bf194d07b41917953718bc18ae18b98c20189246be1867ad14184d71d418097fbf18035660178028051773f915
  | 8, 2 => 0x42a809fe417604ab412582f040fd5c89409e34a4403d8a8a4038e347401f2b8a3fd89f2f3fc0243e3fbcbaf63f9ad3953f643da43f521ef63eb72f933e7442283e0da1cd3d9cd9ed3d084ce73ce83b323ce7d84a3c79d3023c5cd0913bb15d483b9517d93b76d13c3aefec363a1aa6c23a1a9e3839dbea5039c95bf039559c2f3849566837a8b67b37a1d1e4376a4f6936de1e2236209e1535a8333934bd92e3339b920632db8bcc32c96d1e31c32ec331b30d7c315f0dca313507a63116eaad30ecf62730cd8a4230c2219f30797d6f30452eee300d39e92ff1212a2fcf65772ee1b4002de5fa242d6782ad2c9d909e2b5379482ad2a9b42aa950482aa4095a
  | 8, 3 => 0x59428c4e58bcfd2358652e3d57c46348572b3dcc56713ef9564fc878562852a055fdc57d55e7a0d655daf933556cf3eb555e780a5516b86d5400b90d53fc1e2653d943355310cae8530dbf2152e1023b52652dd552377d0751f0701b51bbbb755164663951529dc450ba5f8b509cfade50429db54f85907a4f01e97c4ef5be6c4ed13bb34d476b1d4d2885244cae6cf64c8d80f44b43cfa04b36c4a04b0d46544ae5bac34a93910d4a258bc548e4421348be36e948a30f48480017ee47e5621747c656fb47c0936847aec13b46f3f1d646cd9c50469d1ebe45d1eda1455fb1d04541e848440fed9243fdcee443ee7c4343cfd022434d74414307780a42ed440f
  | 8, 4 => 0x6a48894c6a314b076a20792e6999900369904ec969415288690b0d3968f8c50e68d753bf68c0f37f688b9111686021f6685bd80f68364bbd68273a5d67af13ba67a3692b679b211f6722ad00664b1a336608c41365870c20655e0be1655be55d652e42d26521bac364ede0156430b85d63ff7f4763e020e463d8096f63716914630363cc628eab4b621b7fc562125aeb620d6f8d61fe3406619f6a456167758561356e346131850560a42f0260965ffb604bbc7e60364b425ff63ef25fecffb25f6ce3e65f40357b5eec2d245ee65ec95eb2b9d25e6214035e4f53365dfdbd4f5bf8a09c5b919bb95b8b47325b8a9b545b1760205ab5abb15a4482815a18a3d9
  | 8, 5 => 0x7ed5e67c7e2b63ca7dc3c7c37cf79aef7c3a52057c1b05047b84bff87b7c8fb07ae964887ac3e1087a98c0657a5ac63379ff8fe979fc07f678e9908978e4f5a278d7caf178c21ab178a93579779b444e770282c076e1ad9c7673e45e76518918761caa9c75a337077547f2db751d0c7d749f06a7749a204b745985b3742c1b037414985b740279ad739f2b397391a15173793d24733d13567278be2072675a3b724ff73c7230429971801e44712a2db9711403f870821968700149d46f9675c96f321f156ee525036ebd78496e3ca8b56da70e656d42739e6cd46e566cb455396c96dad26bfb0bf96bf88c416bf5ec266b58cb236af4746f6aeac5db6a866f27
  | 8, 6 => 0x989ed4679738ceb896f519d9964fc4fc9613053595cb9afe959b5dd2956af0e494ea215094dbd1b494213f909406f9df93a06ffc9353153f928a057691ffdd07913e368f90dec3a290c0e845903af60b8f95124e8f87e3d58f0950aa8ed4acb68dbf9f568d8425078d4f66ca8c90870c8c6c5e0d8c0b847c8b9a7c8c8b3625d88b1d15ca8ac1d3288a1d4ea28911bc2488c8f86088a3b6dc87abe57287a84624877f470c86448212861a5c8185db428985b3ccb1856ebf55855c728484d2c17584d0ab2d842625b584013fe783cf3645836a9b7e82fc9636824f20f681f4635f81d287038128f3f38124f5e7811ec7de81127705805efbd8804dee4d7f2d59fd
  | 8, 7 => 0xb14a7c74b0b06ff8b0316723afe37ca7af99e6ccaf359018af06261eae9fb3e9ae6ff2a8ada97aa9ad48081dacab5189aba7945fab75d046ab2b8525aa7319c3aa6baa8ba9d2705ea99d0106a9536d8da92e1f67a906a98fa8fdcabba8dc75baa7cbc393a7697e48a7420870a6ea9da8a64e8b36a5dd0329a42a80b8a3dc3944a3d3d878a3bebdf8a3ac4ce7a38e18eda304b735a2729855a1f4e361a1ea2ffda1a94993a185d949a184c90da07a6a93a039bc459f9b20929f36c9de9e34edaf9deb9d439dc6e8679ce2885c9c26fc249bed4a379bca85189b67b39d9a8d182a9a80d3c49a1c14dc9a02cdee99d4553f999e3acc98fd6fd798eb512998c8770b
  | 8, 8 => 0xca1e5d15c92fe007c8bac5fac8357a45c7bf284bc7abb727c76b3ee8c74aa3c2c6dc9e7ac66da089c6579413c5742e9cc492f2f4c483f80ec4628c2dc41fa15ac3e57ed0c2d474bfc2157f87c18ac36bc11b76cfc08ae272bfa320febf75efa6be871248be769f18be2c3e52bdf9dc12bd95ab3dbd541193bd4e9e51bbe6ae2bbbaec883bb67486ebb389c78bb32f41dbb06d224bab4727abaa031c9ba84354eba53eca2ba322c81b9fc0058b96ac126b8f04debb8db3bf4b7d2f7b7b7acf0edb7aa7e56b6c9277eb65b2236b5f481dbb5e0fc76b5611d4db523cd87b51da5ecb413c523b3fbed6cb3954d11b32747c9b24f2404b19e29acb1838f47b158ad0f
  | 8, 9 => 0xde139a83dde38353ddb2f137ddae2572dd8613dddd44ebefdcf66048dccedae9dc95c869dc5b1b28dbff73e2db27b5cbdb152e11dae5b725dab6ff36da8a437ada70651bda49f4c9da1f7dc7da1ba67fda067d68da025fd3d99ad6ebd916e5cfd8fc9c9fd7fdd228d7fb8f7bd7c1c93cd7b2eb4bd753c3f4d70ad8e7d6a4388cd58f793dd51a3e9fd519e096d5053b33d4f48f2ad4c65289d4034cd6d3ba0645d35f5289d358ca24d277431ed24ac501d23eabb7d20f18d0d175aa0ed111535ad0bc3a17cedaf033ceca0d03ce16f6e3ce0e84ffcdef810bcdc54d36cd79adfbcd52d7cdcccd458fcca5cfb7cb884e68cb78c448cacb121cca94fea2ca8c625d
  | 8, 10 => 0xf13196a3efb5a3deef2e9b0feee28738eecba126ee18b783eda087bded71f1d3ed6973f8ed5a8c58ed070007ed03ec8becf3ebfdeccf062fec85e6b5ec58a0dbebf3dd49eb7d2b56eb500845eb406b8feb0b7cedeacf38b1eaa4dc92ea5d0618ea36d74aea26b1ebe9f6ba3be9b88a37e9a376e3e9877a69e9430aa7e91e322fe8a202a5e836ca65e7baf5ffe78c552be7311744e7125d9fe6c3db03e6a45857e6918e0be62388c3e5685c65e50d18f3e4ee680be44ff14fe445238de3c453f9e3a3bb46e286305de2760958e23ce90fe2182b15e1f09bdde173acfee0b0bd65e07b3ab3e042b81ddffd34dddf4ab4fcdf1b03fddeae0fc1de7c5035de262b8e
  | 8, 11 => 0xff652815ff33d146fee14d72feceb7ccfe87aae0fe64aba8fe09dc14fdf4a2a0fddc089cfc453af5fba0a51cfb8cf931fb25dc2ffab21684faa3a2ccfa359d84f9dd0963f8ec2452f8037aa5f7d668baf7a272fef77c0b91f7601a9af6b22f67f542c7dcf4ed8e48f4c886ecf46969daf4643038f303e5cdf2dc4118f29f8f19f29bf981f2894adcf1af9c79
  | 9, 0 => 0xfe971ab2f9554771f92dd199ee12c54deab44034e5f2c308c708d5a6c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fa4234630a0e1879590600b5177cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303ba45360358f846f2f71dd06242a74e019570811167ebc1d043aed2d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10a8511e14477291dcb0c23c29ed0c
  | 6, 0 => 0x6a39c1ab081b3a0d05510048ef74539a1cf9002753aa482330c22268bbe08c7492408e82661d204d182b2d48fe3f815b3066a325a82c869c9988763be504da23bf02a22821e1965e
  | 6, 1 => 0x73810010944bdc0a964527512f88842c8e746824d62cc438353e0d662652c030027d98404ec08c67b23b94f1033a3e0028223bc0e4a478345a0993eab9a00e4b27db0ff63c41bc5c
  | 6, 2 => 0x83e8e4553a401040e813e59efa88c191c96003c914716533206f023ac5049d52c15f04783a991282474160e0572b2a089923b953ed067c1998cf23bc120d123976070253445ba9d
  | 6, 3 => 0x4a3259b090739da8d37c11c008a0a91c14cb7cb2da23802c0992d172a69cefb80b9512dc4726e06ca43c3d24902dbdd489669b3e0aba23a0962a63c229cc9b8428d9cf9003960906
  | 6, 4 => 0x9536fd64b35ef05
  | 7, 0 => 0x778edd01d671787a1551950ea6964201de3b610e42a2212a0dd475430357e525d988ee102a9dd7e27161342a7e778a16cbb3a8498280380103e287222c60272f041868314014f46a
  | 7, 1 => 0x2cb195abe5403d7c71400945c19608ecaa3a611f022770fac0a84f260006acc13b55d0bf5d8543e28372ec1454262480aaf0415076c3001e57e5408214e0000a81488074a390da47
  | 7, 2 => 0x1c8ecd26e1d170ded3091c198ad42b09a87b081f0d4d0382481acf14010e8101d2bc40a32f3900a6d0103152703d151607a2b839186c5cb8890b30891c2a6a09311784e43100dc48
  | 7, 3 => 0x5d9d5d275778740881239981e8605b2108386108928753f304dcc05e104d0475f0e06cb02414876c527854c0c000b00128951b354a8802af1c8e461355740b3b184fc4307a18026a
  | 7, 4 => 0x2a95020360a8b4084d5f1b4fc8617a4d28380003c767a4b8281e002a3bcda540590cda5553a0184d40210ceace111f164e43f0a400c0089d8bc602e194d4005e29cda912a22c020f
  | 7, 5 => 0x363507404360c83e6b0d1f8740f28b91c80563370a8e8090289006071b4006a3533cfc7c680008ef45d9c06c6c2f99cf4e4788b48ebf3683576e8149cd1a95658457eea61aed46ee
  | 7, 6 => 0x721f0081539bbc1a25129018429239a9020d610fccc6c58251800f0f9f808390803c2a705f11c4a2877b484c1d1c8302004221b00e7c3a83cc2d75d83c486337aeda63b1e014aa4f
  | 7, 7 => 0x2f280003d56a9cee100409cb8076f84050a15e1f04c3c36adcaa831d39dc8d56a9dc0e86069a960d7349b80886001f0debc00814207629b3d786d609708e943d3595ae7021841038
  | 7, 8 => 0x77afce0b00105928bb349b1340d2703420073abd450c1080b424b23682110e46089c1c3a3a0815a10352b580226233cf4053609ca855368b1281060810202d089b840127509c0477
  | 7, 9 => 0x660e85c3d461b17ebb011d0f4c02a81c003b4897986847991076312f8e10c3a2eab50c5c350d93c27039109a6d1cafc2c39339359a2c608d8122a2a89816bb4a9a0ee08502fce0f2
  | 7, 10 => 0x321a076e4023448ecb13810046a3b810ece9020550abd3ca701e25372f8d8a3362f80e810b198585e01ad44c273b8a06a55370188e3f1d8017c095f1f888221f8401e3a382002047
  | 7, 11 => 0x39b34b8c10437d52280009c762d6083c46bc708010c6c401897a38449dd802d2a1c1c8ef6ab4d880a688a116b03b9d4a8d7170f0887c3d0b878a80811c800d02040f26e2f83cbc4f
  | 7, 12 => 0x43098d4750e934b6e42e06de4e423bad12d3028404c6a388f4106a3fb1450092f11c561236ab4a45502b900a7f041d42c2d721dc00234891c62153511d0c09739b4225e238400004
  | 7, 13 => 0x2a950a0472a821181e0fbbcf8443d0016a840a9a97ecb371d4f4772b134a84767834debd5f9804aad369944abb0a9a8f4b34c1519a3961b6d76e9371ac1a2377838244300aa84ac6
  | 7, 14 => 0x42391845456aa080281a010583a6003d0004090b9000461308546c088d474400701076020120180ef4f1711ecd169d4b0350aafdb6752390010184299d30204434c6c33528b8aa75
  | 7, 15 => 0x1d8fdc8940709840a2142ed60400a88cd4c21d1b420a94ba2d5a6647888e03b202f1001100154aa005e9dc6a47001f9c8042aa9ca8551a80178c45e02086bf659dcd4045f9a0766e
  | 7, 16 => 0x111a9aa74222180aab08338da7e79040dc283d314cecb238ed7cbe1d3bc6a2810390545c4a83c1c3d048e18c752a89410913f1c1785b6812ce07e0010cb2556008d1a3b000b8da05
  | 7, 17 => 0x39971026632080aa6e609acfc7c06804d4065d8e8d860631941a6c3f0b0162c758017e423820020bb1d2ec6a042e295d2c0463b0c2c0111b0bc0f082197e473f100a8770704874e4
  | 7, 18 => 0xa8b408102f8d54638078e900291f900080d56838e02f660b074545f25d58112a9f48e751da184e111c1500010009d8aa541e8541e0d2aafc80a3082edcead27b316404528112400
  | 7, 19 => 0x1e2f5808838055280e08024407a028ecb2c0612c0702a4d154000f721b4f60f2a0a0b8a74a2e0243c18808a8403b91d2855080b5a24a369dc3e86700a02a041f0008e04381dc1e05
  | 7, 20 => 0x6c9b4e03d688ec4827059544e156b2bc086c72210d8d506a54686b36a180a2e5f9f92475609f9786a51815c869372ac0a10170044e0b001f9786f629781ac1608388e0123aed1206
  | 7, 21 => 0x8081b685370e8d42c5f8cd080f3e2c9de5a3e33d782e1f804dcbf29089a87c719b5841c468250c221730916815a040a4c13f0e80aef56004466a6a9e850271408000d7430012867
  | 7, 22 => 0x73905c52141dc005d5f1a98862440f8be653f169422e77a697ebf540882080038200ef1140ec082e0f8548ee73e0100040138a0bc28369cd2ad536aec4412519c0bc3c0eafda0e4
  | 7, 23 => 0x371f00c220739024ef5f390586d3baf808bd6097150703a801788673a012801082ece0bb188406a8639899346c461b0001d092a57c0d078bcda9e6103d5212058942491082b45c10
  | 7, 24 => 0x2bc36d03a200c0b232bb48e0d3b8e1aac81411d54cb779a1aead14154dce900b380275721b0408660250726a1d970aa5572020dc805128c2455581ac0010629a88604370dcb2c3
  | 8, 0 => 0x2284c0a3f02908041315144523a2285042000585c2e0b0b0a88c4e24850380f150200e27138fc0e481190c420b288b842162482022210b8a460041b0440e040402c2e160001c6c23
  | 8, 1 => 0x5000040e03c520728858423c2704c262e0004400460b0fc522a050008c460a05052161b05c8a4d0412046480809c222a1f82810161481016070602c9c020e0202c0a180581011
  | 8, 2 => 0x284036091f8a8163f1b1441006000842849040bc480504080223f048107e142a8a8084504010000b1505800431f800600b148d8080717120a216108005e080982846430b0a02246
  | 8, 3 => 0x1f8a42e00288008a45218248c140b01c540f1501c90291481c0c2f0001c16290e00060490d8a88c3b0789c044e1b02040171f8f014232a8208a16118fc502a21800382e118a8404e
  | 8, 4 => 0x151601613018a40e00171389017248a8900418044161a038fc92460502c28050b0442c0402120b000261443e4d2283c080018070082703950122a2405c1017289380e21038001613
  | 8, 5 => 0x40fc100a2185c00080e000780403820540f0e0a8b027038442e4e1b02c0858039442c21000fc6c4626810781b040a838082702c20130985892081f9444208038200e11231182814
  | 8, 6 => 0x38200e2e040447e0b0810c2c581404c9c0803844463f1496016280b10c26062282c6c361e0585446088500a13149201e2311920000413810522a23050744c0b8a09a040f924100b
  | 8, 7 => 0x1e0ec10090b0585428088009258148109c000585c2c360582c003f0e1249243138f00e00270206c511d86860450d1147e00148a8544c0887c8a5822844a80b148580807150007e49
  | 8, 8 => 0xf8444e002a058b0460a0fc200b040a8142a000447829028248a0b150e82c13038a8004e148c05c2909844083f0b8008a292a0a4082a0211828040b0007e0f059200805248585237
  | 8, 9 => 0x21208c00248500a0415008340824120781c288009c17078845e0905814144c0b07c6c081802000052a01c20171e0445c49040a446230b814340b2702c7e300b0582c131181c124c
  | 8, 10 => 0x20084600058440851041149221020a408020383c26101506c100b0001050070288c0e551502452360491838140408022070982090552c1444e2a1084cb046180500e0b020700816
  | 8, 11 => 0xc004041700008111b114b00215000860402914203a028a0142e0881cb00b0382c920024808601c
  | 9, 0 => 0x90100812020482404080480804090381c04020380c04020482404020101c1202040241002
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_64 roots_64 7 s ws hint
  | 1 => checkCutEntry dom_183 roots_183 6 s ws hint
  | 2 => checkCutEntry dom_351 roots_351 9 s ws hint
  | 3 => checkCutEntry dom_352 roots_352 10 s ws hint
  | 4 => checkCutEntry dom_435 roots_435 7 s ws hint
  | 5 => checkCutEntry dom_542 roots_542 7 s ws hint
  | 6 => checkCutEntry dom_545 roots_545 6 s ws hint
  | 7 => checkCutEntry dom_563 roots_563 8 s ws hint
  | 8 => checkCutEntry dom_595 roots_595 8 s ws hint
  | 9 => checkCutEntry dom_606 roots_606 9 s ws hint
  | 10 => checkCutEntry dom_610 roots_610 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_611 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_183 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_351 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_352 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_435 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_542 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_563 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_595 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_606 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_610 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_611 goalM u ys) : RunD dom_611 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_611 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 71 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 23 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 71 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 102 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 102 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 (range_split z7_72 z7_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 71 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 23 48 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 71 → Z 8 i = true := (range_split z8_0 (range_split z8_24 z8_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 15 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 0 = true)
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
def RootG (s : Nat) := ((roots_611.map (· &&& dom_611)).sublists.all
  (rootCheck dom_611 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_611 roots_611 goal_611 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_611

theorem low_611 : Lower dom_611 roots_611 goal_611 11 := S_611.noCircuit

def target (x : Fin 6 → Bool) : Bool := (6288207056239669248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 11]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_611.testBit r.val = true →
    roots_611.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_611.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_611, Avail mask256 roots_611 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_611 hfan 0 roots_611 roots_611 rfl hsup0
  set out := (execN C.gates roots_611).getD C.output 0
  have hout : out &&& dom_611 = goal_611 &&& dom_611 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_611.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_611 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_611 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_611).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_611)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_611).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_611 &&& mask256 = dom_611 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_611 = goal_611 &&& dom_611 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_611, hd63, hout]
  have hncT : ¬ IsConst dom_611 goal_611 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_611 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_611 roots_611 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_611, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_611 roots_611 0 roots_611 from rfl) hwsD
  have hL := low_611 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126942__k11_aux

theorem PEqualNP.Outside.V_meta_126942__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6288207056239669248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6288207056239669248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126942__k11_aux.upper, PEqualNP.Outside.V_meta_126942__k11_aux.lower⟩
