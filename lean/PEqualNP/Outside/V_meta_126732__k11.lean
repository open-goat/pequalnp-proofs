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
namespace PEqualNP.Outside.V_meta_126732__k11_aux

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

def dom_144 : Nat := 0x5500550000000000
def goal_144 : Nat := 0x510000000000
def roots_144 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_144
def pairsG : List (Nat × Nat) := [(42, 46), (56, 40), (60, 44), (62, 46), (42, 40), (56, 44), (58, 46), (60, 46), (42, 44), (62, 44), (60, 40), (58, 40), (56, 46), (58, 44), (62, 40)]
def r1sG : List Nat := [0x2a, 0x38, 0x3c, 0x3e, 0x2a, 0x38, 0x3a, 0x3c, 0x2a, 0x3e, 0x3c, 0x3a, 0x38, 0x3a, 0x3e]
def r2sG : List Nat := [0x2e, 0x28, 0x2c, 0x2e, 0x28, 0x2c, 0x2e, 0x2e, 0x2c, 0x2c, 0x28, 0x28, 0x2e, 0x2c, 0x28]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x2a2a2a282828, 0x383838282828, 0x3a3a3a282828]
def goalM : Nat := goal_144 &&& dom_144
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4e4c4181
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x154000000000000028002800000000004400440000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fbba3466b59
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x19f690c9
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_144 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_144 goalM u ys) : RunD dom_144 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_144 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_144.map (· &&& dom_144)).sublists.all
  (rootCheck dom_144 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_144 roots_144 goal_144 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_144

theorem low_144 : Lower dom_144 roots_144 goal_144 4 := S_144.noCircuit

def dom_153 : Nat := 0x555500000000
def goal_153 : Nat := 0x514000000000
def roots_153 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_153
def pairsG : List (Nat × Nat) := [(32, 40), (42, 46), (36, 38), (34, 38), (36, 44), (42, 40), (34, 46), (32, 44), (36, 46), (32, 38), (42, 38), (36, 40), (42, 44), (34, 40), (32, 46), (34, 44)]
def r1sG : List Nat := [0x20, 0x2a, 0x24, 0x22, 0x24, 0x2a, 0x22, 0x20, 0x24, 0x20, 0x2a, 0x24, 0x2a, 0x22, 0x20, 0x22]
def r2sG : List Nat := [0x28, 0x2e, 0x26, 0x26, 0x2c, 0x28, 0x2e, 0x2c, 0x2e, 0x26, 0x26, 0x28, 0x2c, 0x28, 0x2e, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2a2a2a282828]
def goalM : Nat := goal_153 &&& dom_153
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xefc1682666820991
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000141400000000222200000000111100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x14220914b46a4b95
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf9f3d7de474eb8b1
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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

def dom_170 : Nat := 0x5555555500000000
def goal_170 : Nat := 0x514000000000
def roots_170 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_170 : Lower dom_170 roots_170 goal_170 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550000000000, 32, 40)] (by decide +kernel) (by decide +kernel) low_144

def dom_171 : Nat := 0x5555555500000000
def goal_171 : Nat := 0x514000000000
def roots_171 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_171
def pairsG : List (Nat × Nat) := [(32, 40), (42, 46), (36, 38), (34, 38), (36, 44), (56, 40), (60, 44), (62, 46), (54, 38), (42, 40), (34, 46), (32, 44), (36, 46), (32, 38), (56, 44), (48, 40), (58, 46), (52, 38), (42, 38), (50, 38), (60, 46), (52, 44), (36, 40), (54, 46), (42, 44), (34, 40), (62, 44), (60, 40), (58, 40), (62, 38), (32, 46), (48, 44), (50, 46), (52, 46), (48, 38), (34, 44), (56, 46), (60, 38), (54, 44), (58, 38), (52, 40), (58, 44), (50, 40), (62, 40), (48, 46), (56, 38), (50, 44), (54, 40)]
def r1sG : List Nat := [0x20, 0x2a, 0x24, 0x22, 0x24, 0x38, 0x3c, 0x3e, 0x36, 0x2a, 0x22, 0x20, 0x24, 0x20, 0x38, 0x30, 0x3a, 0x34, 0x2a, 0x32, 0x3c, 0x34, 0x24, 0x36, 0x2a, 0x22, 0x3e, 0x3c, 0x3a, 0x3e, 0x20, 0x30, 0x32, 0x34, 0x30, 0x22, 0x38, 0x3c, 0x36, 0x3a, 0x34, 0x3a, 0x32, 0x3e, 0x30, 0x38, 0x32, 0x36]
def r2sG : List Nat := [0x28, 0x2e, 0x26, 0x26, 0x2c, 0x28, 0x2c, 0x2e, 0x26, 0x28, 0x2e, 0x2c, 0x2e, 0x26, 0x2c, 0x28, 0x2e, 0x26, 0x26, 0x26, 0x2e, 0x2c, 0x28, 0x2e, 0x2c, 0x28, 0x2c, 0x28, 0x28, 0x26, 0x2e, 0x2c, 0x2e, 0x2e, 0x26, 0x2c, 0x2e, 0x26, 0x2c, 0x26, 0x28, 0x2c, 0x28, 0x28, 0x2e, 0x26, 0x2c, 0x28]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0x363636262626, 0x3e3e3e262626, 0x2a2a2a282828]
def goalM : Nat := goal_171 &&& dom_171
def NN : Nat → Nat
  | 4 => 11
  | 5 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf921af16eb17399ee4d9c2b1be1fc724b9567378ad72b7438ffa1bd54ec98fc427d15495255739e72104646c
  | 5, 0 => 0x8ffa1bd5217f3ab8
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xa7434a9844a9654da744a962497404a9744a7414a9424ba974ca944
  | 5, 0 => 0xa9744a9764
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2aaaaa80000000005555505000000000aaaa2222000000015554000000000002a802a80000000005151515100000000a0a0a0a000000001111111100000000202020200000000011111111000000002200220000000000141414140000000002a802a800000000000555500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfff7bdbfc3e2fff7bcfbd1f4fff7fcfbf9f5fff7bcbbc1e02ab03d1542e2b976ecf2f9f589622cf211d4cec9378d078a8840248001803136c872f875203008104060769dd30dee2bd54fc2eabd1d000843443e1f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdf5bdff1def372ffe5bf7ddecf489f60ca71000000000000df5bdff1def3ffffffffffff72ffe5bf7dde30b7609f358e30b7609f358ecf489f60ca71cf489f60ca718d001a40822120a4200e210cffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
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
  | 4 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe04eaea7b289834f98c9d2dc657d08794fa4e6073ef7d626217f3ab8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x446
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_144 roots_144 4 s ws hint
  | 1 => checkCutEntry dom_153 roots_153 4 s ws hint
  | 2 => checkCutEntry dom_170 roots_170 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_171 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_144 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_170 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_171 goalM u ys) : RunD dom_171 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_171 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_171.map (· &&& dom_171)).sublists.all
  (rootCheck dom_171 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_171 roots_171 goal_171 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_171

theorem low_171 : Lower dom_171 roots_171 goal_171 6 := S_171.noCircuit

def dom_229 : Nat := 0x8888888800000000
def goal_229 : Nat := 0x88808000000000
def roots_229 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_229
def pairsG : List (Nat × Nat) := [(43, 47), (35, 51), (35, 39), (59, 51), (63, 55), (63, 47), (35, 55), (35, 47), (59, 55), (59, 47), (43, 51), (43, 39), (63, 39), (63, 51), (43, 55), (59, 39)]
def r1sG : List Nat := [0x2b, 0x23, 0x23, 0x3b, 0x3f, 0x3f, 0x23, 0x23, 0x3b, 0x3b, 0x2b, 0x2b, 0x3f, 0x3f, 0x2b, 0x3b]
def r2sG : List Nat := [0x2f, 0x33, 0x27, 0x33, 0x37, 0x2f, 0x37, 0x2f, 0x37, 0x2f, 0x33, 0x27, 0x27, 0x33, 0x37, 0x27]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3f3f3f272727, 0x3f3f3f2f2f2f, 0x3b3b3b333333]
def goalM : Nat := goal_229 &&& dom_229
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6c66200b289a455b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000000000000880088000000000080808080000000000808080800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb338ff393030cfcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x655a02a1dbf5240a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_229 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_229 goalM u ys) : RunD dom_229 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_229 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_229.map (· &&& dom_229)).sublists.all
  (rootCheck dom_229 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_229 roots_229 goal_229 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_229

theorem low_229 : Lower dom_229 roots_229 goal_229 4 := S_229.noCircuit

def dom_264 : Nat := 0xa0a0a0a00000000
def goal_264 : Nat := 0x20a020000000000
def roots_264 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_264
def pairsG : List (Nat × Nat) := [(33, 49), (35, 51), (33, 41), (43, 41), (59, 51), (59, 57), (33, 57), (33, 51), (35, 41), (43, 51), (43, 57), (35, 49), (59, 41), (59, 49), (35, 57), (43, 49)]
def r1sG : List Nat := [0x21, 0x23, 0x21, 0x2b, 0x3b, 0x3b, 0x21, 0x21, 0x23, 0x2b, 0x2b, 0x23, 0x3b, 0x3b, 0x23, 0x2b]
def r2sG : List Nat := [0x31, 0x33, 0x29, 0x29, 0x33, 0x39, 0x39, 0x33, 0x29, 0x33, 0x39, 0x31, 0x29, 0x31, 0x39, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2b2b2b292929, 0x3b3b3b292929, 0x3b3b3b313131]
def goalM : Nat := goal_264 &&& dom_264
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe582c53ab2eb2c41
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000000a000a0000000000808080800000000202020200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030b638ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xeef3556c0292fd6d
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_264 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_264 goalM u ys) : RunD dom_264 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_264 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_264.map (· &&& dom_264)).sublists.all
  (rootCheck dom_264 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_264 roots_264 goal_264 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_264

theorem low_264 : Lower dom_264 roots_264 goal_264 4 := S_264.noCircuit

def dom_292 : Nat := 0xa0a0a0a000000000
def goal_292 : Nat := 0x20a0a08000000000
def roots_292 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_292
def pairsG : List (Nat × Nat) := [(37, 45), (37, 53), (37, 39), (63, 61), (63, 55), (63, 47), (37, 47), (37, 55), (37, 61), (63, 39), (63, 53), (63, 45)]
def r1sG : List Nat := [0x25, 0x25, 0x25, 0x3f, 0x3f, 0x3f, 0x25, 0x25, 0x25, 0x3f, 0x3f, 0x3f]
def r2sG : List Nat := [0x2d, 0x35, 0x27, 0x3d, 0x37, 0x2f, 0x2f, 0x37, 0x3d, 0x27, 0x35, 0x2d]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x3f3f3f272727, 0x3f3f3f2d2d2d, 0x3f3f3f2f2f2f]
def goalM : Nat := goal_292 &&& dom_292
def NN : Nat → Nat
  | 3 => 10
  | 4 => 19
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x77f1af024e99ec763450aeee3393bbb7257889bd20980fee1b99d885189e01690a7258fe089e2cbc
  | 4, 0 => 0x86f856d577f1af02703f844a6cb520e76834ff546635009159e36d8759b9751e52cab7da4f6e4d274e99ec764b2ecfd23cdd3e05384beaad3393bbb72d4521d90ef428210e33735b04af98cf
  | 5, 0 => 0x77f1af024e99ec76384beaad
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1ed39b4e037b546d280e2c39946036a4e6f714e2c29a4e33
  | 4, 0 => 0x7b56747b58548bda746b0e047ace34834e047b4a44034e038bda548b4e047b4e34034a0379c62469c6047b4e147b4e64
  | 4, 1 => 0x6a0e0403da737b0e34
  | 5, 0 => 0x3da73034e037b4e34
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000000000000a020a00000000000a000a00000000000a00000000000000080a080a00000000080a080800000000080a00000000000008080a0a000000000808080800000000080800000000000002020202000000000202000000000000000a000a00000000000a000000000000000800080000000000000a0a000000000
  | 1 => 0xa0a0a00000000000a0a0808000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe38e38e38e38fffe38e38fffe38e381c70001c70000001c7
  | 1 => 0xe38e38
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x59ad6b9691086f66f6492af52f4090d0b50a696492294a65
  | 1 => 0xdfb7fe
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_292 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)], [(0xcccc0000cccc, 14)], [(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_292 == dom_292) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_292 goalM u ys) : RunD dom_292 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_292 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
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
def RootG (s : Nat) := ((roots_292.map (· &&& dom_292)).sublists.all
  (rootCheck dom_292 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_292 roots_292 goal_292 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_292

theorem low_292 : Lower dom_292 roots_292 goal_292 6 := S_292.noCircuit

def dom_326 : Nat := 0xaa00aa0000000000
def goal_326 : Nat := 0x2200a20000000000
def roots_326 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_326
def pairsG : List (Nat × Nat) := [(43, 47), (43, 41), (63, 61), (59, 57), (63, 47), (43, 45), (59, 47), (43, 57), (59, 61), (59, 41), (63, 57), (63, 45), (43, 61), (59, 45), (63, 41)]
def r1sG : List Nat := [0x2b, 0x2b, 0x3f, 0x3b, 0x3f, 0x2b, 0x3b, 0x2b, 0x3b, 0x3b, 0x3f, 0x3f, 0x2b, 0x3b, 0x3f]
def r2sG : List Nat := [0x2f, 0x29, 0x3d, 0x39, 0x2f, 0x2d, 0x2f, 0x39, 0x3d, 0x29, 0x39, 0x2d, 0x3d, 0x2d, 0x29]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x2b2b2b292929, 0x3b3b3b292929, 0x3f3f3f292929]
def goalM : Nat := goal_326 &&& dom_326
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6dde3aca
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000000000000a000a000000000008800880000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1bd7260a7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5631cba8051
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_326 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_326 goalM u ys) : RunD dom_326 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_326 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_326.map (· &&& dom_326)).sublists.all
  (rootCheck dom_326 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_326 roots_326 goal_326 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_326

theorem low_326 : Lower dom_326 roots_326 goal_326 4 := S_326.noCircuit

def dom_334 : Nat := 0xaaaa00000000
def goal_334 : Nat := 0xa28000000000
def roots_334 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_334
def pairsG : List (Nat × Nat) := [(43, 47), (37, 45), (35, 39), (37, 39), (33, 41), (43, 41), (37, 47), (35, 47), (33, 39), (33, 45), (35, 41), (43, 45), (37, 41), (43, 39), (33, 47), (35, 45)]
def r1sG : List Nat := [0x2b, 0x25, 0x23, 0x25, 0x21, 0x2b, 0x25, 0x23, 0x21, 0x21, 0x23, 0x2b, 0x25, 0x2b, 0x21, 0x23]
def r2sG : List Nat := [0x2f, 0x2d, 0x27, 0x27, 0x29, 0x29, 0x2f, 0x2f, 0x27, 0x2d, 0x29, 0x2d, 0x29, 0x27, 0x2f, 0x2d]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2b2b2b292929]
def goalM : Nat := goal_334 &&& dom_334
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf9b0ae2f6110bbdd
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000a0a000000000888800000000222200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2821104aaca5535a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdef3ebcf61cd9e32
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_334 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_334 goalM u ys) : RunD dom_334 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_334 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_334.map (· &&& dom_334)).sublists.all
  (rootCheck dom_334 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_334 roots_334 goal_334 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_334

theorem low_334 : Lower dom_334 roots_334 goal_334 4 := S_334.noCircuit

def dom_350 : Nat := 0xaaaaaaaa00000000
def goal_350 : Nat := 0x22aaa28000000000
def roots_350 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_350 : Lower dom_350 roots_350 goal_350 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000, 35, 39)] (by decide +kernel) (by decide +kernel) low_292

def dom_351 : Nat := 0xaaaaaaaa00000000
def goal_351 : Nat := 0x22aaa28000000000
def roots_351 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_351
def pairsG : List (Nat × Nat) := [(33, 49), (43, 47), (35, 51), (37, 45), (35, 39), (37, 53), (37, 39), (33, 41), (43, 41), (63, 61), (59, 51), (59, 57), (63, 55), (63, 47), (35, 55), (37, 47), (33, 53), (37, 55), (35, 47), (33, 57), (33, 39), (33, 51), (37, 61), (33, 45), (59, 55), (35, 41), (43, 45), (59, 47), (37, 41), (43, 51), (43, 57), (37, 49), (43, 39), (59, 61), (35, 49), (59, 41), (63, 39), (63, 57), (63, 53), (63, 45), (59, 49), (63, 51), (33, 61), (33, 47), (33, 55), (43, 55), (37, 51), (35, 45), (35, 57), (43, 61), (37, 57), (35, 53), (59, 45), (59, 39), (43, 49), (59, 53), (63, 49), (63, 41), (35, 61), (43, 53)]
def r1sG : List Nat := [0x21, 0x2b, 0x23, 0x25, 0x23, 0x25, 0x25, 0x21, 0x2b, 0x3f, 0x3b, 0x3b, 0x3f, 0x3f, 0x23, 0x25, 0x21, 0x25, 0x23, 0x21, 0x21, 0x21, 0x25, 0x21, 0x3b, 0x23, 0x2b, 0x3b, 0x25, 0x2b, 0x2b, 0x25, 0x2b, 0x3b, 0x23, 0x3b, 0x3f, 0x3f, 0x3f, 0x3f, 0x3b, 0x3f, 0x21, 0x21, 0x21, 0x2b, 0x25, 0x23, 0x23, 0x2b, 0x25, 0x23, 0x3b, 0x3b, 0x2b, 0x3b, 0x3f, 0x3f, 0x23, 0x2b]
def r2sG : List Nat := [0x31, 0x2f, 0x33, 0x2d, 0x27, 0x35, 0x27, 0x29, 0x29, 0x3d, 0x33, 0x39, 0x37, 0x2f, 0x37, 0x2f, 0x35, 0x37, 0x2f, 0x39, 0x27, 0x33, 0x3d, 0x2d, 0x37, 0x29, 0x2d, 0x2f, 0x29, 0x33, 0x39, 0x31, 0x27, 0x3d, 0x31, 0x29, 0x27, 0x39, 0x35, 0x2d, 0x31, 0x33, 0x3d, 0x2f, 0x37, 0x37, 0x33, 0x2d, 0x39, 0x3d, 0x39, 0x35, 0x2d, 0x27, 0x31, 0x35, 0x31, 0x29, 0x3d, 0x35]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x3f3f3f272727, 0x2b2b2b292929, 0x3b3b3b292929]
def goalM : Nat := goal_351 &&& dom_351
def NN : Nat → Nat
  | 3 => 1
  | 4 => 101
  | 5 => 183
  | 6 => 33
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfc62b0cc
  | 4, 0 => 0xa1d096ad9f1a41f79d4b9a469cb311e69a8deab197b1e81f9659172a8d4052df8898bc3f838c651a8314c3707db018b67a743d8079467b1e7906472e78c4bb72761c9d2374ee5c197347684772456f1f6ed465a6698c1c9363a5c1fe63086e0562736241609522815e79eb9e5731bb73532f29675181c551512cd54f4f01ac6b4d1e57354aa9d701470fafd944fa38783db18a2a38da01bb36a0a6ae35391a4833050a062d54e8b52a69a473281c667d250219af24f607cb24782ea71ff332401f5aa9e01b9843481ab1c237169e12fd165589d90e40f7070d74bbcc0c6ff89f0b17190c0aa3e1910a73b68908e63965076a96c6053dfd4305279f20005b2ff9
  | 4, 1 => 0xffc2a4ecfbaddf28f96dfa32f83deb78f5ef0041f4adf430f246c41ff0ca2819ec315580ea51e833e81dd7f1e7854febe67c413ae5854228e40147a5e3024da2e2497b23e0976030df81fd6ed5c9e5a9d2826979cf6e6776cf588b7ece99f967ccdd3f41c75e7e7abf1fceccbe70c8bcbe1dccf7b63269c1afaa4b0aafa7622baf44921dad5a9456abebb0c5aaad50bba71f419e
  | 5, 0 => 0x5dddff3f588599cf58852b4b56c7b95455ab508754446f1754082d8a536318d151827169514a52984fdad17f4ce993ea4cb0f3844bacaad74b82b27a48a85f2c47dd562d47d9003e46af93cb4502f9af43e473e34385b5d043575e3f4344511642e27abb40c4074e3eda94993e60c45d3c422e1f3a29282f3788d60d36bb302636638a1a357eb1bb3436ac6c303ede4d2ef2c21d2d518ef62d2e21d82cbc0f832a9c83eb2985e5b6294e08e328161bb224dac050213e2d6220c88e501b94796b1970fc89178aa47a165589d915a8ecee1409e11012a385150fd8652d0cacc4c60c5e02500a93278c082137b10799eb76033488e502f707c600e4cd2000c578c2
  | 5, 1 => 0xaf6de245aee54956ae0078ddad63558dad498b3bab627a47ab3f02c0aa8689dea493783da35c48dda2e48c9da27ab204a0eeab48a0cb3e2aa029a96b9feb82269cc1a42b9a96abe899fff5a996b1790a93f3a4f193adf1df936da9bc91f4b87c907a4b428fc0605d8fbcda688f4e37a38bac209e883f3acd8814be9187cc1e8f8749a8de863ea16b85dc20df8375817f8289f73e828007267f10af5b7db397ff7d1b0cf27a6e7289790f08657906472e7838c10b77fdf0a3767a7b28758bc95173476847706b64266d501d826be93c126bdf73706a897aa46703d953659aeaee6599f0ab63d4a940627c2378605008c46026d9c55fa1e3295ea791a45e283fe7
  | 5, 2 => 0xffb29570feb0bcdefe32ee83fdcf6698fbb6a05ffa55145afa272a76f7d2bd20f5ef0041f2adcbadef6c70d1ece9e03aeca1a3f8ebd5dd5de94f7a57e9015bf5e88cde34e7886ab5e7689f1de5b2c556e20ab690e1277dede0ed39d4e0cfd7e1dedad706dda870cadbd253a4db6fd318d9370cfdd8a0b610d656fb4dd4c4c620d3f2337dd0a009dccf287a2fceda2d57cd65a44bc8db1a80c8023f07c600c732c48659f8c2e3cfbbc03fc7aec03ae2c1bcd9535bbc457b7ebbbf6bbbbb592f8cb99a9625b8ddd184b80fd5b1b7819035b43b43ddb3bbf220b1412fb6
  | 6, 0 => 0xffe25f44ece9e03ae941a418e937db76e2f258b1d0bb80d7cea2ba9ec600c732b7819035aa8689dea56e83b89e9695689978261c93adf1df85799fb77b27ce9e790f08656a42484064c10723624076ff58c83b1e53af635343e473e3427d92733d982fb43636398a2c10aa511d43ea2c1a1a0c3117585daf0d15426e033488e5001a3c17
  | 7, 0 => 0xbfd5fa796a424840
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 39
  | 5 => 39
  | 6 => 46
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x14e02b3
  | 4, 0 => 0x789090c8027c04e8d005eb6f4f20080e4d89400e4f1212802b4f807900537ce4f2009f0129e4015a7c0528027c38079004068b44a008098f094013e4c05a8027ad4c49005180784a0080dd6894
  | 4, 1 => 0x15a03d5a800f152425004172b44a009ef9e1e4016e9c05a80201f3c25004f72789a009f1cf154014e01e2a80201e121d005e9ea53a00a6e4f124014deb95a8027c06ea500403c644a0080c8f094
  | 4, 2 => 0x13d4a7248016921219004f807832008500f064013e0b93c802f403c1900395cb49200a6f9cad4016e7be3c8027c03c3d00405a984a0080e4f1c401767be3c8016a72425004f94a53a00b94e02d4
  | 4, 3 => 0x13e01e328020393c15004f80c8f2009e789064013df3c5a8027ad504900405a241a00ad3d6924014e02d2a8023b93c25004f80a53200a6e56924013d7a7248027a73c49004f7ce4f200bd4601e4
  | 4, 4 => 0x14deb93c8020294e25004f7ce56a00b53e02d4013e03944802f405a19004f8098d2009f00f034013e01f3c8027a63c49004f7284f200ad016aa4013df1e2a8028cf3c49004f80783a009edd6924
  | 4, 5 => 0x101cad0a8027ad2419004f728892009f0121e4016e7c73c802dd38079004f80b41200ad0168949f01c9e1aa027cd7c7900559f00f20078789094013e02c4e8027b93c31005b8b00f200809cf094
  | 4, 6 => 0xb678909400f9c9e12802e538079004f72788a0080784864
  | 5, 0 => 0x9f2a02d4eb3e03f72b540393c484a549f01c9d59f01ca03cb3de2d3c4967c078784acf80e551e59ee5a9e24b427b93c496c4072b44acf80e9c9e59f01c9e24b3e4405a55404f8ee4f25b9f00f1d5
  | 5, 1 => 0x80e568910b3e5bd72b567c03c68aacf727890a59f01c9e2cb6e7c03c25603d72784ad89f01ca959f01c9e1cb3deb95a4967b93c68928080b53894a53e0393ca0201e2a2527cc80f4f2d49f01cad5
  | 5, 2 => 0x9ee57ad24b3e02d549d67b95a7892cf9101e1e59f01c9e12b3dcad524967c580e4f2cf8901c9e58501c9e12b3dc9e3a4967c076e4f2cf80b5392580e4f090cb7a0393c2567c03c5492d09f01cad5
  | 5, 3 => 0x9f01c9e20b3e03970796f4072b552de9f21c9e5a73e0393ca029c072b527b93c4872c072b4c0959f01c9e00b220395a25404f809cf24f80784865013e0294e93e01e3a5540405a24325480e4f095
  | 5, 4 => 0x13e01e0c93e3c0727967b93c484a8072b4909480f169e12b3e0393c5167b9627892cf80e4f0b580e5a9e12a02b4f80b52dcf9100f2c072b44845a13dcad24a027bc3c4927c8809cf2cf80e4f085
  | 5, 5 => 0x9ee4f1220a027c04c7920393c484ade9f01e1e580e4f1a12a028cf807927c05a9c4a809f01bad4016e79e2494a7c072b567c880e4f2809ef9c9e49f00f1512b3e039526167c07af0f2cf80e581e5
  | 5, 6 => 0x80e56a912b3e44078b560393c744ac07280f095b73e03d3ca027b93c4927c0728cf2d49f01e1e59f01e293cb5a7c05a9d6f4072b44acf8d01c9e59ee56aa24b7a7bd727967c0727822809f01a2d4
  | 5, 7 => 0xb7527c03cb627b95a4967c072b562cf9100f155b33e0393cb3e039667969cf80e56acf80f5c9e59ee4f1824b01c9e120567c072d8f2cf90e4f125bd6e7c03cb7a03d72796ed49f00f2c072b4f095
  | 5, 8 => 0xa93e0393cb3e039527967b95a484ac072c4f0959f0a0393cb3dca33c496f5480e4f2d79f01cad59f01c9e2eb3e0393c19404078784a5b9f2202d5bd3e0393cb3e4405a9d67c072b442cf9101c9a5
  | 5, 9 => 0x80e4f0910b3e03d3c5567c072b422809f016a6480e569212b7a0396a7967c078a8f280b700f094a93df393cb3deb93c4967bd7278d2cf80f0f125013d6a72497e7c07279404f80b432009e78a924
  | 5, 10 => 0xbd3dcad52a0201e12192f4f80b53ad49ee4f1250101c9e1296e7c03c496f4f8078aadb9f00f1a59f01cad46b3e03e72796a4f80f16acb80e568959f01ead4eb3e7407279684f80e4f2de9ee4f125
  | 5, 11 => 0x13e02d529d405380e4f2549f01c9a580e4f1812b220393c256a4f8078aacf72b4c125
  | 6, 0 => 0x27c07279004f9701cad5013e0395aa9404f80e569250002dcf8079004f80e4f09500020395a25004f80e589e500027c0787927c880e569e6013e0395a79404f80e56a95013e0393c75405e9f01cad5013e0393c49404f80f5cad5
  | 6, 1 => 0x20393c2500009ee56924013e03c5a79404f80e5a9e5013e0395a61404f9101cad501527c07279405e9f01c9e5013e03d727940009f016a7400027c03c55004f80e5689500027b93c4900589f01cad5013e0393c61404f9101c9e5
  | 6, 2 => 0x4f80e4f1a5
  | 7, 0 => 0x9f01cad49f01c9e4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a00000000000a000a0000000000088888800000000008800aa00000000008800880000000000220022000000000000aaaa000000000000aa00000000000000a2a2000000000000a0a000000000000088aa000000000000888800000000000080800000000000002a2a000000000000222200000000000000aa00000000
  | 1 => 0x2222a2a200000000222222220000000022220000000000002200aaaa00000000220022220000000022002200000000002020a0a00000000020202020000000000aaa0aaa000000000a0aaaaa000000000a0a0a0a0000000000aaaaaa0000000000aa88aa0000000000aa00aa0000000000aa00220000000000aa000000000000
  | 2 => 0x88aa88aa0000000088aa0000000000008888888800000000888888000000000088888080000000008888000000000000880088000000000080a080a00000000080808080000000002a2a2a2a000000002a2a0a0a000000002a0a2a0a0000000022aa22aa0000000022aa22220000000022aa00aa000000002222aaaa00000000
  | 3 => 0xaa00880000000000aa00220000000000aa00000000000000a2a2a2a200000000a2a2222200000000a222a22200000000a0a0a0a000000000a0a0a00000000000a0a0808000000000a0a0202000000000a0a0000000000000a080a08000000000a020a02000000000a000a0a000000000a000a00000000000a000000000000000
  | 4 => 0xaaaa000000000000aaa0aa0000000000aaa0a2a000000000aaa0a0a000000000aa88aa8800000000aa80aa8000000000aa80808000000000aa22aa2200000000aa22aa0000000000aa22222200000000aa22000000000000aa20aa2000000000aa0a0a0a00000000aa00aaaa00000000aa00aa8800000000aa00aa0000000000
  | 5 => 0xaaaaaa2200000000aaaaaa0000000000aaaaa2a200000000aaaaa2a000000000aaaaa0a000000000aaaaa08000000000aaaaa00000000000aaaa888800000000aaaa880000000000aaaa808000000000aaaa2a2a00000000aaaa222200000000aaaa220000000000aaaa202000000000aaaa0a0a00000000aaaa00aa00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4400090428068004400090428068c4ba0056604411640ddc0492ffc0fd4098004020440140045c0090fb80e9c4ffc05f6ffc1ff8422001640001020045c0090fb80e9004400090428068c4ffc05f6ffc1ffc4ba00566044116000000000000000c4ffc05f6ffc1ff0045c0090fb80e940ddc0492ffc0fd
  | 1 => 0x45c0090fb80e90045c0090fb80e9000000000000000c4ffc05f6ffc1ff0045c0090fb80e9000000000000000004400090428068004400090428068cfffd0fffffcdffcfffd0fffffcdffcfbbd0f6fbd4d97c4ffc05f6ffc1ffc4ffc05f6ffc1ff40ddc0492ffc0fd0045c0090fb80e9000000000000000
  | 2 => 0xfffffffffffffff3b003fa09003e00ffba3ff6f047f16bf223fb6d003f023b003fa09003e003b003fa09003e00bf223fb6d003f0230442f09042b26830002f000003200cfffd0fffffcdffcfbbd0f6fbd4d97cfbbd0f6fbd4d9740ddc0492ffc0fd0045c0090fb80e940ddc0492ffc0fdc4ffc05f6ffc1ff
  | 3 => 0xbf223fb6d003f023b003fa09003e003b003fa09003e003045ef090fbb2e93045ef090fbb2e93045ef090fbb2e930442f09042b26830002f00000320030002f00000320030442f09042b26830002f00000320030002f00000320030442f09042b26830442f09042b26830002f00000320030002f000003200
  | 4 => 0x3b003fa09003e00bf223fb6d003f023b443fa9942be683b443fa9942be68ffba3ff6f047f16bf223fb6d003f023b003fa09003e00bf67ffbfdfbbfebbf223fb6d003f023b45ffa99fbbee93b003fa09003e00bf663fbfd42bf6affbbfff6fbd7f97fffffffffffffffffba3ff6f047f16bf223fb6d003f02
  | 5 => 0xbf67ffbfdfbbfebbf223fb6d003f023b45ffa99fbbee93b443fa9942be683b443fa9942be683b003fa09003e003b003fa09003e00ffba3ff6f047f16bf223fb6d003f023b003fa09003e00fffffffffffffff3b45ffa99fbbee93b003fa09003e003b443fa9942be68ffbbfff6fbd7f977bddffe9bfffefd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8b8b8d10d97f07a8a83051011350700207a112936f4560207211213254540207211213254549c801448001002123088991e94a1da21088881e84a18a23088991e94a1da03088910c94a05a02008110814a05202008110814a05202008110814a052210808816800188210808816800188020001100100050
  | 1 => 0xfff8dffdeddabfbfdf85eed6c90ba9dcf0566c0490a216378cbb5edcabda61784aa56c80b8861784aa56c80b88cba8cd30cd5a27ac9a84c204c10228bed737df33b5df5375cbbdfebcaddf345432cf2280d85bf8fbddbfb7f5ff9e87b55a937f4779e87355a13354759c87344a12354259c87344a1235425
  | 2 => 0x9e87b55a937f4779c87344a12354250207a112936f4560007a002926f4060207a112936f45600072002122540400008000804a0028a838510917f07202038110916f052fdfc7eef6e90fadfcf476ef2690fa5757c7aef6e80f8dffff7fff7fb5ffdfdff7eef7eb5faddef7777e17b5e75fff8dffdeddabfb
  | 3 => 0x4070c22484caa0261784aa56c80b88407042240480a00fffbdffdfdffbfbfdfb5eed7cb5ba9fdf8deedecdababcbabcd30dd7f27ac9abcc20dc7f22acaa3c530957f272c9ab4c205c35228c8a344201435220432bc930dd6f25ac9a8cc20cc5a22a4328c930cd4a25a4128c820cc4a20a402040200400200
  | 4 => 0xdcf7766e16b5e25e9fbcea5fcffbaaebfbcfb5fdffbfacbfbcf34ddffa7a637febb7ffeffde637bcbb5fdefbda4273c33495efa52fdf8deedecdababfdf8deedecdababfdf85eed6c90ba9dcf0566c0490a21e9f8cea5ecdabaa747472ef2680f856378cbb5edcabda6378cbb5edcabda6178caa5eccab8a
  | 5 => 0xfdfffeeffefffaffdfffeeffefffafffffffffffffffffffffffffffffffdfffff7edfffe7fdfffff7edfffe7fddfffe6edeffe2fdef7f77e97ffe77dcf7f66e96ffe27def7f77e97ffe77fdff7eef7eb5fadfdff7eef7eb5fadfdff7eef7eb5fadddff7e6e5eb5e2dfcf776ef36b5fa5def7777e17b5e75
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2041400081020001841400061020001441400051020001041400041020000841400021020000001400000040000000c0000002000000040000000
  | 1 => 0x8010814180220506008808100220500234414008c10500134414004c10500124408004810500120408000e10500028414000a102000244140009102
  | 2 => 0xd1010815440220550038815340e2054d028815340220512010814404d20510018814380a2050e01881438022050a01881428062020a0088142802202
  | 3 => 0x34406205
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
private theorem wireChecked : ∀ i, 0 ≤ i → i < 96 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 96 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 96 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 96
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
  | 4 => 99
  | 5 => 241
  | 6 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9df6e5fd9a687a6d99fedcb29888438593f67b0393b4898a93adf1df90fd5bc3880cf8d0863ea16b828007267d1b0cf276d1df9b721ea0606dd6d4186cdf9cc16be93c126a42484064ff859463d4a940632be4ac62d5bd255fa1e3295f83a88a5abb515956787f595556572554446f1753af6353510893e14fdad17f4cb0f3844c0d1d8f4b82b27a446b2a79427d92733f9d43e23f01e9c939dcf856396a138638bc48db3895ffdb37c16d683636398a32386c562f0e8e5b2beaad862b5d97e229a1465a281fe5c621d899d7213e2d621d95f1401c7b6d6e1af5de1a1967d645165c2184164e442913b17f300e7183bd09eff65105a8b86904b400f400e4cd20
  | 4, 1 => 0xfeb0bcdef6ced965ece9e03ae941a418e93a5e68e0844cb2dbd30047dbd253a4d813b95fd77032bbd656fb4dd633fbf5d53d48b7d31d8ce7d2aebf2bccd8be6acaa4ae28c8db1a80c8023f07c7d92158c712c273c61b8b1cc46817dfbfd5fa79bd203329bd1255ceba9337cdb8ddd184b5359562b137c82ea943158ca56e83b8a1a0cfc8a03d893a9e969568
  | 5, 0 => 0x3faf687f3ea84a2b3d982fb438e0013238860aea376d98793680ec0d364f5a843636398a3617feeb346e893f322c6d853048a4573000fe132ff604e82fe5ed7e2ecabf362d862f892cb72b392beaad8628cc95df27054ac726d77a90241c82e522f95684216a02c720b4b0e31e71ac8e1d95f1401d43ea2c1caa292b1c1c48f81b66c3bd1a1a0c3119c161491901ed0917585daf1746a5d916e3945e1619252715d379e715ce94fa152d5b3510613da30f2e485e0f2d54ea0e55c3c90e556ce50e01eeda0d15426e0c0376ef0be4df8a098c20fe07be0ac106d334ae06b1053f068a5b49050fcdff040730420387274402dc736b00f62c8000e61c71001a3c17
  | 5, 1 => 0x8940a9fa85dc569082e5412f82c1d411803036247c8967687c6b2cc97b27ce9e76d1df9b765c40897648631c75e52a6a759e289674e27a51742b736a73d85618723ddb6471ec7cdc6f5513826ee6baca6e6949906cec0fe86be5d34c6b76cf616b1228f66a5fc5f76a424840699d934967915b4065f4efdc64c107236494e9b163e9760263e91f1e6221f0a761f1b4895f0b43a95cc517245c66e6e758c83b1e57ac727556b249a15576117d54a8f1a753af6353519837544f7e81d54e6e59594e2e22364c93e4464c1edc594bad92124a733d3e4a599062475f7c3b471bbfe846a84e1b446b2a794373f32243573d3d427d92734235563141698f9640e5c02e
  | 5, 2 => 0xc374d27bc36e3ad0c14fe225c08572eec074a8e3c06dbd1cc01d2cddbff30828bfd5fa79bd250d79bc978b8cbbb80df9bb2e9d27bb2da2e4ba289beab9cdecdfb95de01ab86e3ca1b6540a16b371b178b359f5efb258c95db0f6a910af7c1bc6aee649fbae737e09ae194c08adfae28fac5b6b8daa3ca3e0a99bdfc3a943158ca71623a2a5f51107a5edcb57a3f5dacda27d46239f2888639e9695689b9d0be59a0291319978261c9915544b98eb107898d8034f98762cf4982e49d39719c94f9694c427962dff5d9450d3e2943bfc6493b4898a93a6ac2f932be1ed930421629266a92c91d5e05890a986d48e2cb0c28d1c88468bc9ebc38abe585789c72100
  | 5, 3 => 0xffe25f44ff30ff62fd851ec5fd27822cfc3c95a1fbd9dec8fae919bdf9898d06f80e643df76ccc65f6825d81f65ef063f4bc3a9cf42a47a1f17d68c9f130be1ef08a0891effc2ca6edc1fc0ce9e4861be987572ae941a418e937db76e4e9c346e4e80ef9e49a46c6e34c4ef9e2f258b1e0844cb2ddd2ed06dcdd5b17db214634da6252afd338e3a6d2aebf2bd21d19a1d0e98894d0bb80d7d00fc65dcea2ba9ece1f4c6dcdcc7344cc5f73c4cbd6508ecb31dacfcb1f7b8aca45d90cc8ddfa55c406c5dd
  | 6, 0 => 0xf42a47a1ef96436aecad7b88ebc1b196e4e9c346d21d19a1bfd5fa79a943158c9a0291319719c94f932be1ed8bc9ebc37c8967683a7d757f38860aea2f8b09542e29708a0e01eeda
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x608600686000619d94a75d9871af81d74c480880a8071f82d19418000604176e003b047400a08c0a0c820052740080
  | 4, 1 => 0x1a44e7180a701a004682b000b5d12080315d74280c0d925289e
  | 5, 0 => 0x618060c0c21825411863005c40120061860c000030780010f80c00648c48330648019d2db0c818100608600800119a
  | 5, 1 => 0x1824843060864950031841844864904801860021c480244608c18c18001308600618600828e18e08000618618050c5c6
  | 5, 2 => 0x19d81d1861061523060d21900c60030001861805c00c23190dd1801001801942840c4006386002186588392483302186
  | 5, 3 => 0x8001860060031970c03410000800154c61840c018610301d00c0801800ca486002546010
  | 6, 0 => 0x82082182142186082182086002
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_229 roots_229 4 s ws hint
  | 1 => checkCutEntry dom_264 roots_264 4 s ws hint
  | 2 => checkCutEntry dom_292 roots_292 6 s ws hint
  | 3 => checkCutEntry dom_326 roots_326 4 s ws hint
  | 4 => checkCutEntry dom_334 roots_334 4 s ws hint
  | 5 => checkCutEntry dom_350 roots_350 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_351 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_229 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_264 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_292 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_326 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_334 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_350 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_351 goalM u ys) : RunD dom_351 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_351 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 101 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 101 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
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
private theorem z5_168 : ∀ i, 168 ≤ i → i < 183 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 183 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 z6_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 2 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 0 = true)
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
def RootG (s : Nat) := ((roots_351.map (· &&& dom_351)).sublists.all
  (rootCheck dom_351 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_351 roots_351 goal_351 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_351

theorem low_351 : Lower dom_351 roots_351 goal_351 8 := S_351.noCircuit

def dom_374 : Nat := 0x303030300000000
def goal_374 : Nat := 0x202030000000000
def roots_374 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_374
def pairsG : List (Nat × Nat) := [(32, 40), (33, 49), (48, 49), (56, 57), (33, 41), (56, 40), (32, 49), (33, 57), (48, 57), (32, 41), (33, 40), (56, 49), (48, 40), (56, 41), (32, 57), (48, 41)]
def r1sG : List Nat := [0x20, 0x21, 0x30, 0x38, 0x21, 0x38, 0x20, 0x21, 0x30, 0x20, 0x21, 0x38, 0x30, 0x38, 0x20, 0x30]
def r2sG : List Nat := [0x28, 0x31, 0x31, 0x39, 0x29, 0x28, 0x31, 0x39, 0x39, 0x29, 0x28, 0x31, 0x28, 0x29, 0x39, 0x29]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x383838282828]
def goalM : Nat := goal_374 &&& dom_374
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe360adf06a107a91
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000000030003000000000080808080000000101010100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb92c28280492fb6d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49cef7b9ebde1421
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_374 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_374 goalM u ys) : RunD dom_374 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_374 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_374.map (· &&& dom_374)).sublists.all
  (rootCheck dom_374 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_374 roots_374 goal_374 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_374

theorem low_374 : Lower dom_374 roots_374 goal_374 4 := S_374.noCircuit

def dom_393 : Nat := 0x3030303000000000
def goal_393 : Nat := 0x2020300000000000
def roots_393 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_393
def pairsG : List (Nat × Nat) := [(37, 45), (52, 53), (36, 44), (37, 53), (60, 61), (60, 44), (36, 45), (36, 53), (52, 61), (37, 61), (60, 45), (52, 44), (60, 53), (37, 44), (36, 61), (52, 45)]
def r1sG : List Nat := [0x25, 0x34, 0x24, 0x25, 0x3c, 0x3c, 0x24, 0x24, 0x34, 0x25, 0x3c, 0x34, 0x3c, 0x25, 0x24, 0x34]
def r2sG : List Nat := [0x2d, 0x35, 0x2c, 0x35, 0x3d, 0x2c, 0x2d, 0x35, 0x3d, 0x3d, 0x2d, 0x2c, 0x35, 0x2c, 0x3d, 0x2d]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3c3c3c2c2c2c]
def goalM : Nat := goal_393 &&& dom_393
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd5b7bfc29450fc93
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000000000030003000000000008080808000000001010101000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9d3214302209ddf6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x539aef75d7db2824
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_393 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_393 goalM u ys) : RunD dom_393 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_393 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_393.map (· &&& dom_393)).sublists.all
  (rootCheck dom_393 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_393 roots_393 goal_393 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_393

theorem low_393 : Lower dom_393 roots_393 goal_393 4 := S_393.noCircuit

def dom_410 : Nat := 0x3333333300000000
def goal_410 : Nat := 0x2222330000000000
def roots_410 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_410
def pairsG : List (Nat × Nat) := [(32, 40), (33, 49), (48, 49), (56, 57), (37, 45), (52, 53), (36, 44), (37, 53), (60, 61), (33, 41), (56, 40), (60, 44), (32, 49), (48, 53), (32, 44), (33, 53), (33, 57), (36, 45), (56, 61), (48, 57), (36, 53), (32, 41), (52, 61), (37, 61), (33, 45), (56, 44), (33, 40), (56, 49), (48, 40), (60, 45), (37, 41), (52, 44), (60, 53), (37, 49), (52, 49), (36, 40), (37, 44), (56, 41), (60, 57), (60, 40), (32, 53), (48, 61), (32, 57), (33, 61), (36, 61), (32, 45), (56, 53), (48, 44), (33, 44), (52, 45), (36, 41), (36, 49), (37, 57), (56, 45), (48, 41), (52, 57), (60, 41), (37, 40), (52, 40), (60, 49), (32, 61), (48, 45), (36, 57), (52, 41)]
def r1sG : List Nat := [0x20, 0x21, 0x30, 0x38, 0x25, 0x34, 0x24, 0x25, 0x3c, 0x21, 0x38, 0x3c, 0x20, 0x30, 0x20, 0x21, 0x21, 0x24, 0x38, 0x30, 0x24, 0x20, 0x34, 0x25, 0x21, 0x38, 0x21, 0x38, 0x30, 0x3c, 0x25, 0x34, 0x3c, 0x25, 0x34, 0x24, 0x25, 0x38, 0x3c, 0x3c, 0x20, 0x30, 0x20, 0x21, 0x24, 0x20, 0x38, 0x30, 0x21, 0x34, 0x24, 0x24, 0x25, 0x38, 0x30, 0x34, 0x3c, 0x25, 0x34, 0x3c, 0x20, 0x30, 0x24, 0x34]
def r2sG : List Nat := [0x28, 0x31, 0x31, 0x39, 0x2d, 0x35, 0x2c, 0x35, 0x3d, 0x29, 0x28, 0x2c, 0x31, 0x35, 0x2c, 0x35, 0x39, 0x2d, 0x3d, 0x39, 0x35, 0x29, 0x3d, 0x3d, 0x2d, 0x2c, 0x28, 0x31, 0x28, 0x2d, 0x29, 0x2c, 0x35, 0x31, 0x31, 0x28, 0x2c, 0x29, 0x39, 0x28, 0x35, 0x3d, 0x39, 0x3d, 0x3d, 0x2d, 0x35, 0x2c, 0x2c, 0x2d, 0x29, 0x31, 0x39, 0x2d, 0x29, 0x39, 0x29, 0x28, 0x28, 0x31, 0x3d, 0x2d, 0x39, 0x29]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x383838282828, 0x3c3c3c282828, 0x3c3c3c2c2c2c]
def goalM : Nat := goal_410 &&& dom_410
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7ec1f229
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3333000000000000cc00cc0000000001111111100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xade2c2e5ba4c2d2c092040e12a040d08fdeef7edba7e7d6d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x58985f4708ddb1aef7f7bef8f7ef4f590601809896004c41
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
  | 3, 0 => 0x8ab9c075
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_374 roots_374 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_410 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_374 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_410 goalM u ys) : RunD dom_410 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_410 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_410.map (· &&& dom_410)).sublists.all
  (rootCheck dom_410 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_410 roots_410 goal_410 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_410

theorem low_410 : Lower dom_410 roots_410 goal_410 4 := S_410.noCircuit

def dom_449 : Nat := 0xc0c0c0c000000000
def goal_449 : Nat := 0x80c0c000000000
def roots_449 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_449
def pairsG : List (Nat × Nat) := [(54, 55), (63, 55), (62, 46), (63, 47), (54, 38), (54, 39), (54, 46), (62, 55), (62, 47), (63, 39), (63, 46), (62, 38), (54, 47), (62, 39), (63, 38)]
def r1sG : List Nat := [0x36, 0x3f, 0x3e, 0x3f, 0x36, 0x36, 0x36, 0x3e, 0x3e, 0x3f, 0x3f, 0x3e, 0x36, 0x3e, 0x3f]
def r2sG : List Nat := [0x37, 0x37, 0x2e, 0x2f, 0x26, 0x27, 0x2e, 0x37, 0x2f, 0x27, 0x2e, 0x26, 0x2f, 0x27, 0x26]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x363636262626, 0x3e3e3e262626, 0x3f3f3f262626]
def goalM : Nat := goal_449 &&& dom_449
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc50046dd
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000000000c000c000000000008080808000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ffff7c7460a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x20caa633ab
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_449 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_449 goalM u ys) : RunD dom_449 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_449 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_449.map (· &&& dom_449)).sublists.all
  (rootCheck dom_449 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_449 roots_449 goal_449 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_449

theorem low_449 : Lower dom_449 roots_449 goal_449 4 := S_449.noCircuit

def dom_458 : Nat := 0xcc00cc00000000
def goal_458 : Nat := 0x8800c000000000
def roots_458 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_458
def pairsG : List (Nat × Nat) := [(50, 51), (35, 51), (34, 38), (35, 39), (54, 55), (54, 38), (35, 55), (50, 55), (34, 51), (34, 39), (54, 39), (35, 38), (50, 38), (54, 51), (34, 55), (50, 39)]
def r1sG : List Nat := [0x32, 0x23, 0x22, 0x23, 0x36, 0x36, 0x23, 0x32, 0x22, 0x22, 0x36, 0x23, 0x32, 0x36, 0x22, 0x32]
def r2sG : List Nat := [0x33, 0x33, 0x26, 0x27, 0x37, 0x26, 0x37, 0x37, 0x33, 0x27, 0x27, 0x26, 0x26, 0x33, 0x37, 0x27]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x363636262626]
def goalM : Nat := goal_458 &&& dom_458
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
  | 0 => 0xb4b12430084af7b5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61d3defce7db1824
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_458 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_458 goalM u ys) : RunD dom_458 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_458 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_474 : Nat := 0xcccccccc00000000
def goal_474 : Nat := 0x88c0c000000000
def roots_474 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_474 : Lower dom_474 roots_474 goal_474 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888800000000, 50, 51)] (by decide +kernel) (by decide +kernel) low_229

def dom_475 : Nat := 0xcccccccc00000000
def goal_475 : Nat := 0x88c0c000000000
def roots_475 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_475
def pairsG : List (Nat × Nat) := [(42, 46), (43, 47), (50, 51), (35, 51), (34, 38), (35, 39), (54, 55), (59, 51), (63, 55), (62, 46), (63, 47), (54, 38), (35, 55), (34, 46), (50, 55), (34, 51), (35, 47), (42, 47), (34, 39), (43, 46), (59, 55), (54, 39), (58, 46), (35, 38), (59, 47), (58, 51), (42, 38), (43, 51), (50, 38), (43, 39), (54, 46), (62, 55), (54, 51), (62, 47), (63, 39), (63, 46), (62, 38), (63, 51), (34, 55), (34, 47), (35, 46), (43, 55), (50, 46), (58, 55), (42, 51), (58, 47), (50, 39), (42, 39), (54, 47), (59, 46), (62, 39), (43, 38), (58, 38), (59, 39), (62, 51), (63, 38), (42, 55), (50, 47), (58, 39), (59, 38)]
def r1sG : List Nat := [0x2a, 0x2b, 0x32, 0x23, 0x22, 0x23, 0x36, 0x3b, 0x3f, 0x3e, 0x3f, 0x36, 0x23, 0x22, 0x32, 0x22, 0x23, 0x2a, 0x22, 0x2b, 0x3b, 0x36, 0x3a, 0x23, 0x3b, 0x3a, 0x2a, 0x2b, 0x32, 0x2b, 0x36, 0x3e, 0x36, 0x3e, 0x3f, 0x3f, 0x3e, 0x3f, 0x22, 0x22, 0x23, 0x2b, 0x32, 0x3a, 0x2a, 0x3a, 0x32, 0x2a, 0x36, 0x3b, 0x3e, 0x2b, 0x3a, 0x3b, 0x3e, 0x3f, 0x2a, 0x32, 0x3a, 0x3b]
def r2sG : List Nat := [0x2e, 0x2f, 0x33, 0x33, 0x26, 0x27, 0x37, 0x33, 0x37, 0x2e, 0x2f, 0x26, 0x37, 0x2e, 0x37, 0x33, 0x2f, 0x2f, 0x27, 0x2e, 0x37, 0x27, 0x2e, 0x26, 0x2f, 0x33, 0x26, 0x33, 0x26, 0x27, 0x2e, 0x37, 0x33, 0x2f, 0x27, 0x2e, 0x26, 0x33, 0x37, 0x2f, 0x2e, 0x37, 0x2e, 0x37, 0x33, 0x2f, 0x27, 0x27, 0x2f, 0x2e, 0x27, 0x26, 0x26, 0x27, 0x33, 0x26, 0x37, 0x2f, 0x27, 0x26]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x363636262626, 0x3e3e3e262626, 0x3f3f3f262626]
def goalM : Nat := goal_475 &&& dom_475
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4a6223e9
  | 4, 0 => 0x55a9b59003f3324f
  | 5, 0 => 0x148a57b5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1f13
  | 4, 0 => 0xb184f624
  | 5, 0 => 0xf634
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccc000000000000cc44cc4400000000cc00cc0000000000c0c0c0c000000000888888880000000088880000000000000c0c0c0c000000000000cccc00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xef76c3fd3704fc4ffffeffff7eefd7dfeba3eaf5a07830c5003fc0200f408aa032c299915aa8a2002c01100580f3affc03fdff0bf10893c02c8fb03b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1401a618a10d1cca9b259a55cb2e13203258a414b2603fbfefdef5ff7f73765fae7ab37d5ee1401a618a10d1cc04010210a00808cebfe59e75ef2e33
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
  | 4 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8455454f7787896d517f14a7850ce0f4483f61332bcbddb19518889148a57b5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x610b
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_229 roots_229 4 s ws hint
  | 1 => checkCutEntry dom_449 roots_449 4 s ws hint
  | 2 => checkCutEntry dom_458 roots_458 4 s ws hint
  | 3 => checkCutEntry dom_474 roots_474 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_475 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_229 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_449 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_458 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_474 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_475 goalM u ys) : RunD dom_475 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_475 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
def RootG (s : Nat) := ((roots_475.map (· &&& dom_475)).sublists.all
  (rootCheck dom_475 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_475 roots_475 goal_475 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_475

theorem low_475 : Lower dom_475 roots_475 goal_475 6 := S_475.noCircuit

def dom_498 : Nat := 0xf000f0000000000
def goal_498 : Nat := 0x200030000000000
def roots_498 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_498
def pairsG : List (Nat × Nat) := [(56, 57), (43, 41), (56, 40), (59, 57), (42, 40), (42, 41), (43, 57), (58, 57), (56, 41), (59, 41), (43, 40), (58, 40), (42, 57), (58, 41), (59, 40)]
def r1sG : List Nat := [0x38, 0x2b, 0x38, 0x3b, 0x2a, 0x2a, 0x2b, 0x3a, 0x38, 0x3b, 0x2b, 0x3a, 0x2a, 0x3a, 0x3b]
def r2sG : List Nat := [0x39, 0x29, 0x28, 0x39, 0x28, 0x29, 0x39, 0x39, 0x29, 0x29, 0x28, 0x28, 0x39, 0x29, 0x28]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x2a2a2a282828, 0x2b2b2b282828, 0x383838282828]
def goalM : Nat := goal_498 &&& dom_498
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd5fecd4d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000000c000c0000000000a000a0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ae37f7d464a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x432400033eb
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_498 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_498 goalM u ys) : RunD dom_498 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_498 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_498.map (· &&& dom_498)).sublists.all
  (rootCheck dom_498 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_498 roots_498 goal_498 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_498

theorem low_498 : Lower dom_498 roots_498 goal_498 4 := S_498.noCircuit

def dom_518 : Nat := 0xf0f0f0f00000000
def goal_518 : Nat := 0x20a030000000000
def roots_518 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_518 : Lower dom_518 roots_518 goal_518 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a00000000, 48, 49)] (by decide +kernel) (by decide +kernel) low_264

def dom_519 : Nat := 0xf0f0f0f00000000
def goal_519 : Nat := 0x20a030000000000
def roots_519 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_519
def pairsG : List (Nat × Nat) := [(32, 40), (33, 49), (48, 49), (50, 51), (35, 51), (56, 57), (33, 41), (43, 41), (56, 40), (59, 51), (59, 57), (42, 40), (32, 49), (34, 51), (33, 57), (48, 57), (48, 51), (33, 51), (32, 41), (33, 40), (35, 41), (56, 49), (42, 41), (48, 40), (58, 51), (43, 51), (43, 57), (58, 57), (35, 49), (50, 49), (56, 41), (34, 40), (59, 41), (59, 49), (43, 40), (58, 40), (32, 57), (32, 51), (34, 41), (42, 51), (35, 57), (56, 51), (42, 57), (50, 57), (48, 41), (34, 49), (58, 41), (35, 40), (43, 49), (50, 40), (58, 49), (59, 40), (34, 57), (50, 41), (42, 49)]
def r1sG : List Nat := [0x20, 0x21, 0x30, 0x32, 0x23, 0x38, 0x21, 0x2b, 0x38, 0x3b, 0x3b, 0x2a, 0x20, 0x22, 0x21, 0x30, 0x30, 0x21, 0x20, 0x21, 0x23, 0x38, 0x2a, 0x30, 0x3a, 0x2b, 0x2b, 0x3a, 0x23, 0x32, 0x38, 0x22, 0x3b, 0x3b, 0x2b, 0x3a, 0x20, 0x20, 0x22, 0x2a, 0x23, 0x38, 0x2a, 0x32, 0x30, 0x22, 0x3a, 0x23, 0x2b, 0x32, 0x3a, 0x3b, 0x22, 0x32, 0x2a]
def r2sG : List Nat := [0x28, 0x31, 0x31, 0x33, 0x33, 0x39, 0x29, 0x29, 0x28, 0x33, 0x39, 0x28, 0x31, 0x33, 0x39, 0x39, 0x33, 0x33, 0x29, 0x28, 0x29, 0x31, 0x29, 0x28, 0x33, 0x33, 0x39, 0x39, 0x31, 0x31, 0x29, 0x28, 0x29, 0x31, 0x28, 0x28, 0x39, 0x33, 0x29, 0x33, 0x39, 0x33, 0x39, 0x39, 0x29, 0x31, 0x29, 0x28, 0x31, 0x28, 0x31, 0x28, 0x39, 0x29, 0x31]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x2a2a2a282828, 0x2b2b2b282828, 0x383838282828]
def goalM : Nat := goal_519 &&& dom_519
def NN : Nat → Nat
  | 4 => 23
  | 5 => 15
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa762ae4f8279011f58ee5b9ebd6a33ce5b82e81db95276bcb2f96a4cab498529f267f5a9a69aeda9524454e928b9af67fe116fd758781af700a5fc56bb7e50969f90e5843760fb83d84d8d2376664172ff3a64826b82ab71cddcc3a
  | 5, 0 => 0xee6f4d94ebd6a33cb8a708ccb82c53d8a08823959ecef91196cfe11890b16c5d8dee69f88008f9347628d48055c56c9c4cbb8bc13d84d8d239a439de
  | 6, 0 => 0x96cfe118
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xb45c849c54249c4a349c58848b90049b8a149c5a549a8614ac5ca48b96048b14049c5c849c50349c5c949c48349b9014
  | 4, 1 => 0x9c5c649c58548b8a048b94048a86048c1c84728204
  | 5, 0 => 0x2716290117280938b94759c5ca4282717152718394a09c5ca404e2a1a5a717296728b8aa09b94149c5ca02d2717154138b90938bdc55
  | 6, 0 => 0x9c5ca4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xd0d0d0d00000000c0c0c0c00000000c040c0400000000c000c0000000000a0a0f0f00000000a0a0a0a00000000a0a080800000000a0a000000000000a000a00000000005050f0f0000000050505050000000050500000000000030303030000000030003000000000000f000f000000000000f0f00000000
  | 1 => 0xf0f0c0c00000000f0f0a0000000000f0f050500000000f0f000000000000f050f0500000000f000f0000000000f00000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffffffeb7f7bffb73efd40ba63fb667d7a017444d448f0f400e80b34bef2cbcfda626041c58691b484c0838b0803480800030000060012000e0c000d01dffff3ffffe7ffb3f7c74f2dc96a65a0869a1812c002460815fa2ce0008010080048195cb8584ff82fd1a5f4965e78d3
  | 1 => 0x1ffff3fffc6bef17ad07b7d0c3d67e7efbe9e5bf2d5cb416d3430e59fdfbffbf96feb66a347a7b007d00c420b49200720
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x15055907165632000a800c0c8860000000000000000000000000000ffffffffffffffd5ffcdfddfdbfaa97d91f91fb1f552fb23f23f63e60baa298a989c0ab413703702704540064044048080000000000000fffabff9f9bbceeb757733733786291511991990f2ad04dc0dc09c1
  | 1 => 0x154bec8fc8fd8fbabff9bfbbfb7f5fafbebfabff3faa5f647e47ec7ceb757733733785d6eaee66e66f0900d100c00c420
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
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
  | 4 => 15
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xee6f4d94cdc840fca088239596cfe11890b16c5d7628d4807451452763287cb34d222cd14b02824c497125ae45e287d12cd69f7225ae8f1114f24c34
  | 5, 0 => 0xe9373903e53a8d81d3f9a6acd3d9500eac8b0ad68792f8b14bf396e3452770c042f86eb8407995641b2f9e9b17b8c2a7068772e5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x18d96180
  | 5, 0 => 0x682105
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_264 roots_264 4 s ws hint
  | 1 => checkCutEntry dom_374 roots_374 4 s ws hint
  | 2 => checkCutEntry dom_498 roots_498 4 s ws hint
  | 3 => checkCutEntry dom_518 roots_518 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_519 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_264 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_374 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_498 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_518 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_519 goalM u ys) : RunD dom_519 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_519 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 23 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
def RootG (s : Nat) := ((roots_519.map (· &&& dom_519)).sublists.all
  (rootCheck dom_519 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_519 roots_519 goal_519 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_519

theorem low_519 : Lower dom_519 roots_519 goal_519 7 := S_519.noCircuit

def dom_531 : Nat := 0xf000f000000000
def goal_531 : Nat := 0xa000c000000000
def roots_531 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_531
def pairsG : List (Nat × Nat) := [(36, 38), (52, 53), (54, 55), (37, 53), (37, 39), (54, 38), (37, 55), (52, 55), (36, 53), (36, 39), (37, 38), (54, 39), (52, 38), (54, 53), (36, 55), (52, 39)]
def r1sG : List Nat := [0x24, 0x34, 0x36, 0x25, 0x25, 0x36, 0x25, 0x34, 0x24, 0x24, 0x25, 0x36, 0x34, 0x36, 0x24, 0x34]
def r2sG : List Nat := [0x26, 0x35, 0x37, 0x35, 0x27, 0x26, 0x37, 0x37, 0x35, 0x27, 0x26, 0x27, 0x26, 0x35, 0x37, 0x27]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x363636262626]
def goalM : Nat := goal_531 &&& dom_531
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcfa905130e22901f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000000c000c000000000a000a00000000050005000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb8a628240458fba7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61cedef5ebde1421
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_531 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_531 goalM u ys) : RunD dom_531 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_531 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_531.map (· &&& dom_531)).sublists.all
  (rootCheck dom_531 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_531 roots_531 goal_531 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_531

theorem low_531 : Lower dom_531 roots_531 goal_531 4 := S_531.noCircuit

def dom_545 : Nat := 0xf000f00000000000
def goal_545 : Nat := 0x2000f00000000000
def roots_545 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_545
def pairsG : List (Nat × Nat) := [(60, 61), (63, 61), (60, 44), (62, 46), (63, 47), (62, 61), (60, 45), (60, 46), (62, 47), (62, 44), (63, 46), (63, 45), (60, 47), (62, 45), (63, 44)]
def r1sG : List Nat := [0x3c, 0x3f, 0x3c, 0x3e, 0x3f, 0x3e, 0x3c, 0x3c, 0x3e, 0x3e, 0x3f, 0x3f, 0x3c, 0x3e, 0x3f]
def r2sG : List Nat := [0x3d, 0x3d, 0x2c, 0x2e, 0x2f, 0x3d, 0x2d, 0x2e, 0x2f, 0x2c, 0x2e, 0x2d, 0x2f, 0x2d, 0x2c]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x3c3c3c2c2c2c, 0x3e3e3e2c2c2c, 0x3f3f3f2c2c2c]
def goalM : Nat := goal_545 &&& dom_545
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf576072
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000000000000c000c00000000000a000a00000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ffff79d4c12
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8cacc3973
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_545 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_545 goalM u ys) : RunD dom_545 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_545 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_545.map (· &&& dom_545)).sublists.all
  (rootCheck dom_545 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_545 roots_545 goal_545 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_545

theorem low_545 : Lower dom_545 roots_545 goal_545 4 := S_545.noCircuit

def dom_558 : Nat := 0xf0f0f0f000000000
def goal_558 : Nat := 0x20a0f0c000000000
def roots_558 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_558 : Lower dom_558 roots_558 goal_558 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000, 52, 53)] (by decide +kernel) (by decide +kernel) low_292

def dom_559 : Nat := 0xf0f0f0f000000000
def goal_559 : Nat := 0x20a0f0c000000000
def roots_559 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_559
def pairsG : List (Nat × Nat) := [(36, 38), (37, 45), (52, 53), (36, 44), (54, 55), (37, 53), (60, 61), (37, 39), (63, 61), (60, 44), (63, 55), (62, 46), (63, 47), (54, 38), (37, 47), (37, 55), (36, 45), (36, 46), (52, 55), (36, 53), (52, 61), (37, 61), (36, 39), (37, 38), (62, 61), (54, 39), (52, 38), (60, 45), (54, 53), (60, 46), (52, 44), (60, 53), (54, 46), (37, 44), (62, 55), (62, 47), (63, 39), (62, 44), (63, 53), (63, 46), (63, 45), (62, 38), (36, 47), (36, 55), (36, 61), (54, 61), (60, 47), (37, 46), (52, 45), (52, 46), (60, 55), (52, 39), (54, 47), (62, 39), (60, 38), (54, 44), (62, 53), (62, 45), (63, 44), (63, 38), (52, 47), (54, 45), (60, 39)]
def r1sG : List Nat := [0x24, 0x25, 0x34, 0x24, 0x36, 0x25, 0x3c, 0x25, 0x3f, 0x3c, 0x3f, 0x3e, 0x3f, 0x36, 0x25, 0x25, 0x24, 0x24, 0x34, 0x24, 0x34, 0x25, 0x24, 0x25, 0x3e, 0x36, 0x34, 0x3c, 0x36, 0x3c, 0x34, 0x3c, 0x36, 0x25, 0x3e, 0x3e, 0x3f, 0x3e, 0x3f, 0x3f, 0x3f, 0x3e, 0x24, 0x24, 0x24, 0x36, 0x3c, 0x25, 0x34, 0x34, 0x3c, 0x34, 0x36, 0x3e, 0x3c, 0x36, 0x3e, 0x3e, 0x3f, 0x3f, 0x34, 0x36, 0x3c]
def r2sG : List Nat := [0x26, 0x2d, 0x35, 0x2c, 0x37, 0x35, 0x3d, 0x27, 0x3d, 0x2c, 0x37, 0x2e, 0x2f, 0x26, 0x2f, 0x37, 0x2d, 0x2e, 0x37, 0x35, 0x3d, 0x3d, 0x27, 0x26, 0x3d, 0x27, 0x26, 0x2d, 0x35, 0x2e, 0x2c, 0x35, 0x2e, 0x2c, 0x37, 0x2f, 0x27, 0x2c, 0x35, 0x2e, 0x2d, 0x26, 0x2f, 0x37, 0x3d, 0x3d, 0x2f, 0x2e, 0x2d, 0x2e, 0x37, 0x27, 0x2f, 0x27, 0x26, 0x2c, 0x35, 0x2d, 0x2c, 0x26, 0x2f, 0x2d, 0x27]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x363636262626, 0x3e3e3e262626, 0x3f3f3f262626]
def goalM : Nat := goal_559 &&& dom_559
def NN : Nat → Nat
  | 4 => 21
  | 5 => 51
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xefbf1490dc7092f3c91e5718a7b482669638b16195d68f4c94571bab82e6758676b29d696f53adfd457cc43738b7cb6d36634bf12846aa1e26da7a612329fc7c14b0d48312c7a8501008f9c90da4df89093c0366
  | 5, 0 => 0xfcab6033faad25bee75ae9e3d20bcb30cfe98319c474b1fcbcc14ccbb2946ae4adc03369aa13b060a2e0b718a1ee4c299f422f0997a94189934e5cb48f66fb0d845705ae7a9d6c906990e8536674525063dbcece6080a7615ae0bb725a8e11e5565bcebe554fff3853221675504907454db4fb72483ddd9e45a4e5a03d9cc62e3d24c26d3983b39935d61b2634eba1c32a8c5c9326721d7f2585ff8d20a29c7c1fe83aee1ae1d4e5196c057417f28db30d9fff990d404f4b0d37445e0a50c436095b6a770619c99900dda35a
  | 6, 0 => 0xc850432bb0dedc619d8ca086803788516f916996654c5ef64e870b4a34176fbd15e0fb0b0b81b5db00dd9436
  | 7, 0 => 0x7e81f9ce
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x75540148dc54d489140148d8544420710147153c1455240148dc655470a1c148dc58848d5384470c1c148dc50848dc54948d620448dc2874
  | 4, 1 => 0x85c54c48cc1c4440710148db20748e244c4
  | 5, 0 => 0x7154d0054054810140237153d2381c54c58df7081d5c54810158d540711668dc54c579c55005668dc4d058e2695416355120458dc5d521658dc550599c55005637132075
  | 5, 1 => 0x8dc54c1d408e245048dc54815678d545058dc207056355010158e2548115c5501c15023207111c55004058dc55331637081c458dc54c2d6371530a59e37081d648dc5485
  | 5, 2 => 0x9a37081d407153014023715292354810358dc55131637152065023407112355320458dc54c055c551401502354c11278dc40758e1715414055010149237081d635481025
  | 5, 3 => 0x2355340458e271531627154015
  | 6, 0 => 0x2389c5505023715310071540148dc5514163715401502355011278dc55058dc5501d637154d0502354811237152045
  | 7, 0 => 0x8dc5504
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a00000000000a0a0808000000000a0a0800000000000a0a000000000000080800000000000005050f0f000000000505050f000000000505050500000000030303030000000003030000000000000300030000000000000f000f00000000000f000000000000000c000c0000000000000f0f0000000000000f00000000000
  | 1 => 0xf030f03000000000f000f0f000000000f000f0c000000000f000f00000000000f000300000000000f000000000000000e0a0c00000000000d050d05000000000c0f0c0f000000000c0f0c0c000000000c0c0c0c000000000c0c000c000000000c0c0000000000000c000f00000000000c000c00000000000a0a0a0a000000000
  | 2 => 0xf0f0f00000000000f0f0c0c000000000f0f0c00000000000f0f0303000000000f0f0000000000000f0c0f0c000000000f0c0000000000000f0a0f00000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x180003a000002a00300007400000540060000e800000a800c0001d000001500180003a000002a01cffff8bfffffabff9ffff17fffff57ff3ff7e2dff5f2a5da09fb805d9ff85df413d0003b0500912022200054000120309bbc0356ffe0bf61364002ac28402882408004480080400004e010075e0558000000000000000
  | 1 => 0xbedfbffddbffbfdf3d937ffaa7af7fae7b221fe54800fa04f6443fca9001f409ec887f952003e813d910ff2a4007d0079001fe00800e807fff7ffdff5f3f5d7f777ffeaffffb7efeec8ff55c50f4517d811fe89801e882fb023fd13003d105f6047fa26007a203c800ff00400740079001fe00800e800c0081d200a0d5a2
  | 2 => 0xfffec7fbfe287ea9fffd8ff7fc50fd53fffb1feff8a1faa7ffffffffffffffffffec7fbfe287ea9bfd18ff6ec00fd437fa31fedd801fa84f6443fca9001f40
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x662afa99327baaed44f1f1724df357d088a3e26489e6aba01043844913c85740008100800090821fbef1eedbb0dea2e6754159b36115448cc282a364822a094f0262c5b27206dc0400c10244e005913409891249881a5496c0a5496cca4b5020810892019086921b028501b129247f7de3ddb761bd45b693c5ab68035a0a
  | 1 => 0x6f27ebd7f276b6ddfbefdeedbfcdef2ff7dfbddb7f9bde5b693f5ab69335b4a4d026244926206940000c00004c0050088b7e66d89f6eba1cd2c6ab64827a09b2fd9dbb6d9df96b65fb3b76db3bf2d6c3f674e93637e48c86c0a1406c4a4910008100800090820da4f16ada00d6828809624490012c00733d7d5c9b7dd5f6
  | 2 => 0x6f2ffbdff27fbefd65fbfb76dffbf7d488b7e66d89f6eba27853966d93d877e0208708922790ae9fbfffefdbfdfff6c0021c02009a42a83797fdeff93fdf7e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x28414000a1000002440000081000001841400061000001440000041000000841400021000000001400000040000000c0000002000000040000000
  | 1 => 0x3400220549120814440e2050e02881438022050a01881428062000a008814180220005010800004910500124400004810000038414000c105
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 40 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 8 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 40 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 40 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 40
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
  | 3 => 1
  | 4 => 36
  | 5 => 90
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb88992ee
  | 4, 0 => 0xe3a84101e37f58b4e14585edcd6e9a06c271a833b9d8c46bb2b9d038b0dedc61ae35255caa13b0609d8ca086845705ae84381b397e81f9ce71f8347870e42a916a771e8c654c5ef663dbcece5049074543c1f76b3ebf339c3ad1078a30c64cd42f9d40162a8c5c93219b6cb21bc660d2190288ea13fb4836132d7d0a0d3c82a70b81b5db0a1125b304313efe0290c5fa
  | 5, 0 => 0x812435688083ff877e81f9ce7363985770e287fa6f9169966e859a106cc54b5d6701ed7966f0c627654c5ef6648d6bbf62198eb05f033b2e5cfbc6675aa84c755937ad2957f4ce7451d4e3b9510bf58d4d2206574b6c77d44ae5d279462c1319447d533743c1f76b437605bf3f95bb313edc35793bf95ba93ad1078a3a9671173969a5e638a2466a35a5f42d34176fbd2eaa54ba2e53087b2c8114632bd6744b266cdf362660205925a69aa124b750b3238b176a2275121c1bc660d21961aed9168bf5e61683f948163cb0f715c6c07b11dc5c7c0d1794950cd5d09a0b81b5db0b3fe39b0a557c92086641d4078adc8404121c2c039cc6e900dd94360003fa84
  | 5, 1 => 0xfda13f70ece4ee6be8ac8f96d7a4b4e6d5589eeecdda47b3cbfbfae1ca90dedfc8c2f2f9c850432bc35b916eba4b507cac695b0ea4ecc067a172f2019f6473569d6842e39c7a14199780d33d91bfa5b2913816138d4479c68ccb4bc28a3f54808a152549836dd5c3
  | 6, 0 => 0xffb601cdf7320a3fb89a0e2e7e81f9ce6b0a7e9158a0f17951d7e1422b11f75424b750b31cd261c1132d7d0a0f4861c3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0xb82e00010ae63b114c273fb6d5b957631cc2bc4bd4ca
  | 5, 0 => 0x708aa745331a9e104921199494006033943519ca0282b1ba6240d4700006219ce509ca628424a941
  | 5, 1 => 0x2e1384e0a0d420822328c20014d481c9
  | 6, 0 => 0x50000000000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_292 roots_292 6 s ws hint
  | 1 => checkCutEntry dom_393 roots_393 4 s ws hint
  | 2 => checkCutEntry dom_449 roots_449 4 s ws hint
  | 3 => checkCutEntry dom_531 roots_531 4 s ws hint
  | 4 => checkCutEntry dom_545 roots_545 4 s ws hint
  | 5 => checkCutEntry dom_558 roots_558 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_559 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_292 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_393 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_449 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_531 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_558 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_559 == dom_559) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_559 goalM u ys) : RunD dom_559 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_559 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 51 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 51 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
def RootG (s : Nat) := ((roots_559.map (· &&& dom_559)).sublists.all
  (rootCheck dom_559 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_559 roots_559 goal_559 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_559

theorem low_559 : Lower dom_559 roots_559 goal_559 8 := S_559.noCircuit

def dom_574 : Nat := 0xff00ff00000000
def goal_574 : Nat := 0xaa00c000000000
def roots_574 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_574 : Lower dom_574 roots_574 goal_574 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_458

def dom_594 : Nat := 0xff00ff0000000000
def goal_594 : Nat := 0x2200f30000000000
def roots_594 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_594 : Lower dom_594 roots_594 goal_594 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa0000000000, 56, 57)] (by decide +kernel) (by decide +kernel) low_144

def dom_595 : Nat := 0xff00ff0000000000
def goal_595 : Nat := 0x2200f30000000000
def roots_595 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_595
def pairsG : List (Nat × Nat) := [(42, 46), (43, 47), (56, 57), (60, 61), (43, 41), (56, 40), (63, 61), (60, 44), (59, 57), (62, 46), (63, 47), (42, 40), (56, 61), (42, 47), (56, 44), (43, 46), (62, 61), (43, 45), (42, 41), (58, 46), (60, 45), (59, 47), (60, 46), (43, 57), (59, 61), (58, 57), (42, 44), (56, 41), (60, 57), (62, 47), (59, 41), (63, 57), (62, 44), (63, 46), (63, 45), (60, 40), (43, 40), (58, 40), (42, 45), (60, 47), (58, 47), (58, 61), (43, 61), (42, 57), (56, 45), (56, 46), (59, 46), (59, 45), (58, 41), (62, 57), (60, 41), (62, 45), (58, 44), (43, 44), (62, 40), (63, 44), (63, 41), (59, 40), (42, 61), (56, 47), (58, 45), (62, 41), (59, 44), (63, 40)]
def r1sG : List Nat := [0x2a, 0x2b, 0x38, 0x3c, 0x2b, 0x38, 0x3f, 0x3c, 0x3b, 0x3e, 0x3f, 0x2a, 0x38, 0x2a, 0x38, 0x2b, 0x3e, 0x2b, 0x2a, 0x3a, 0x3c, 0x3b, 0x3c, 0x2b, 0x3b, 0x3a, 0x2a, 0x38, 0x3c, 0x3e, 0x3b, 0x3f, 0x3e, 0x3f, 0x3f, 0x3c, 0x2b, 0x3a, 0x2a, 0x3c, 0x3a, 0x3a, 0x2b, 0x2a, 0x38, 0x38, 0x3b, 0x3b, 0x3a, 0x3e, 0x3c, 0x3e, 0x3a, 0x2b, 0x3e, 0x3f, 0x3f, 0x3b, 0x2a, 0x38, 0x3a, 0x3e, 0x3b, 0x3f]
def r2sG : List Nat := [0x2e, 0x2f, 0x39, 0x3d, 0x29, 0x28, 0x3d, 0x2c, 0x39, 0x2e, 0x2f, 0x28, 0x3d, 0x2f, 0x2c, 0x2e, 0x3d, 0x2d, 0x29, 0x2e, 0x2d, 0x2f, 0x2e, 0x39, 0x3d, 0x39, 0x2c, 0x29, 0x39, 0x2f, 0x29, 0x39, 0x2c, 0x2e, 0x2d, 0x28, 0x28, 0x28, 0x2d, 0x2f, 0x2f, 0x3d, 0x3d, 0x39, 0x2d, 0x2e, 0x2e, 0x2d, 0x29, 0x39, 0x29, 0x2d, 0x2c, 0x2c, 0x28, 0x2c, 0x29, 0x28, 0x3d, 0x2f, 0x2d, 0x29, 0x2c, 0x28]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x2a2a2a282828, 0x2b2b2b282828, 0x383838282828]
def goalM : Nat := goal_595 &&& dom_595
def NN : Nat → Nat
  | 3 => 5
  | 4 => 19
  | 5 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf2e1ff75ec675d2d93d0458d80d4a2091ba9b295
  | 4, 0 => 0xf6b29f23e5e845dbd1223cf9cb47a423ca8d4bb6b9c2f26eade263e998afe5288b1fe3ff7a558ab76c8a91bb661cb4af3cb4f81d36da5f472d1d2a04152a9b4310a6c6bd108fa4b00ab50bda
  | 5, 0 => 0xc4c88cd15f9d9d5d305b47f50435f488
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe873d42040eb73dc204d5204
  | 4, 0 => 0xdc704fe734ed324ed974e7414fec74edc24e7314d7504e7644d7404ec714ed524eda74e7634d7304
  | 4, 1 => 0xfe744ed424ec764
  | 5, 0 => 0xedc74ed754ed744ed734
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00f00000000000ff00000000000000f000f00000000000ee00ee0000000000ee00e00000000000ee00cc0000000000ee00000000000000ea00c00000000000cc00cc0000000000c000c00000000000aa00aa0000000000aa00000000000000550055000000000033003300000000000f000f00000000000000ff0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfbdff3affb7957ecfbdff3affb7957eca1ce008fb05106c8f7fbcf77e7afaf53f3dbc327e3290740f7fbcf77e7afaf53f3dbc327e3290740e3cac007e1210740f7fbcf77e7afaf53a1ca0007a0010640c3a0c416c1a28552c380c006c12005403c5f3be93e5d7aad08043088185050ac5e31ff704faef93704200c500486a813
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5cbaffc7b7fbf7cf04020e009381114c5cb8f7c7257bf6cb3d0fffc6fbffb75f1c0affc6b3fbb74f0c026f82b3e9b74f04020e009381114c0c026f82b3e9b74f080061822068a603080061822068a6033d0f9fc4fbb7355e04020e009381114cc2f0603b0448caa1f7ff9e7ddf9759fca3470838da840934fbfdf1ff6c7eeeb3
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x4688
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 4 => 13
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf5ef9bd0c7f23a90c4c88cd1be3311596d5d87c96bf74d855f9d9d5d360c0092305b47f525f4f48b0e3d91b50435f488022a9f64
  | 5, 0 => 0xd29af562b9e1af159fe1defb73bc8b8e6d0b5ca2344f23d732f384d1
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1441508600
  | 5, 0 => 0x40048
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 3 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_144 roots_144 4 s ws hint
  | 1 => checkCutEntry dom_326 roots_326 4 s ws hint
  | 2 => checkCutEntry dom_498 roots_498 4 s ws hint
  | 3 => checkCutEntry dom_545 roots_545 4 s ws hint
  | 4 => checkCutEntry dom_594 roots_594 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_595 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_144 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_326 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_498 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_594 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_595 goalM u ys) : RunD dom_595 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_595 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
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
def RootG (s : Nat) := ((roots_595.map (· &&& dom_595)).sublists.all
  (rootCheck dom_595 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_595 roots_595 goal_595 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_595

theorem low_595 : Lower dom_595 roots_595 goal_595 6 := S_595.noCircuit

def dom_603 : Nat := 0xffff00000000
def goal_603 : Nat := 0xf3c000000000
def roots_603 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_603
def pairsG : List (Nat × Nat) := [(32, 40), (42, 46), (36, 38), (43, 47), (34, 38), (37, 45), (36, 44), (35, 39), (37, 39), (33, 41), (43, 41), (42, 40), (37, 47), (34, 46), (32, 44), (35, 47), (33, 39), (36, 45), (42, 47), (36, 46), (32, 38), (34, 39), (32, 41), (36, 39), (33, 45), (43, 46), (37, 38), (33, 40), (35, 41), (43, 45), (42, 41), (35, 38), (37, 41), (42, 38), (43, 39), (36, 40), (37, 44), (42, 44), (34, 40), (43, 40), (36, 47), (32, 39), (34, 47), (33, 47), (32, 46), (32, 45), (35, 46), (42, 45), (33, 44), (35, 45), (34, 41), (37, 46), (36, 41), (33, 38), (42, 39), (34, 44), (43, 38), (37, 40), (35, 40), (43, 44), (32, 47), (34, 45), (33, 46), (35, 44)]
def r1sG : List Nat := [0x20, 0x2a, 0x24, 0x2b, 0x22, 0x25, 0x24, 0x23, 0x25, 0x21, 0x2b, 0x2a, 0x25, 0x22, 0x20, 0x23, 0x21, 0x24, 0x2a, 0x24, 0x20, 0x22, 0x20, 0x24, 0x21, 0x2b, 0x25, 0x21, 0x23, 0x2b, 0x2a, 0x23, 0x25, 0x2a, 0x2b, 0x24, 0x25, 0x2a, 0x22, 0x2b, 0x24, 0x20, 0x22, 0x21, 0x20, 0x20, 0x23, 0x2a, 0x21, 0x23, 0x22, 0x25, 0x24, 0x21, 0x2a, 0x22, 0x2b, 0x25, 0x23, 0x2b, 0x20, 0x22, 0x21, 0x23]
def r2sG : List Nat := [0x28, 0x2e, 0x26, 0x2f, 0x26, 0x2d, 0x2c, 0x27, 0x27, 0x29, 0x29, 0x28, 0x2f, 0x2e, 0x2c, 0x2f, 0x27, 0x2d, 0x2f, 0x2e, 0x26, 0x27, 0x29, 0x27, 0x2d, 0x2e, 0x26, 0x28, 0x29, 0x2d, 0x29, 0x26, 0x29, 0x26, 0x27, 0x28, 0x2c, 0x2c, 0x28, 0x28, 0x2f, 0x27, 0x2f, 0x2f, 0x2e, 0x2d, 0x2e, 0x2d, 0x2c, 0x2d, 0x29, 0x2e, 0x29, 0x26, 0x27, 0x2c, 0x26, 0x28, 0x28, 0x2c, 0x2f, 0x2d, 0x2e, 0x2c]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x2a2a2a282828, 0x2b2b2b282828, 0x2b2b2b292929]
def goalM : Nat := goal_603 &&& dom_603
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47ff44c6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff0000000000f0f000000000333300000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x94080a662040c0a02180119048a116452393b190ddb5365
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfe9ffdf97b4efe6bf9ebff36a7bff1feae97a0f979424e61
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
  | 3, 0 => 0xf0b6adef
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_153 roots_153 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_603 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_603 goalM u ys) : RunD dom_603 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_603 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_603.map (· &&& dom_603)).sublists.all
  (rootCheck dom_603 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_603 roots_603 goal_603 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_603

theorem low_603 : Lower dom_603 roots_603 goal_603 4 := S_603.noCircuit

def dom_618 : Nat := 0xffffffff00000000
def goal_618 : Nat := 0x22aaf3c000000000
def roots_618 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_618 : Lower dom_618 roots_618 goal_618 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000, 48, 49)] (by decide +kernel) (by decide +kernel) low_351

def dom_619 : Nat := 0xffffffff00000000
def goal_619 : Nat := 0x22aaf3c000000000
def roots_619 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_619
def pairsG : List (Nat × Nat) := [(32, 40), (33, 49), (42, 46), (36, 38), (48, 49), (43, 47), (50, 51), (35, 51), (34, 38), (56, 57), (37, 45), (52, 53), (36, 44), (35, 39), (54, 55), (37, 53), (60, 61), (37, 39), (33, 41), (43, 41), (56, 40), (63, 61), (59, 51), (60, 44), (59, 57), (63, 55), (62, 46), (63, 47), (54, 38), (42, 40), (35, 55), (32, 49), (37, 47), (48, 53), (34, 46), (32, 44), (50, 55), (33, 53), (37, 55), (34, 51), (35, 47), (33, 57), (33, 39), (36, 45), (56, 61), (42, 47), (48, 57), (36, 46), (52, 55), (48, 51), (36, 53), (32, 38), (33, 51), (34, 39), (32, 41), (52, 61), (37, 61), (36, 39), (33, 45), (56, 44), (43, 46), (37, 38), (33, 40), (62, 61), (59, 55), (35, 41), (56, 49), (54, 39), (43, 45), (42, 41), (48, 40), (58, 46), (52, 38), (60, 45), (54, 53), (35, 38), (59, 47), (37, 41), (58, 51), (42, 38), (43, 51), (50, 38), (60, 46), (52, 44), (43, 57), (60, 53), (37, 49), (43, 39), (52, 49), (59, 61), (36, 40), (54, 46), (37, 44), (58, 57), (62, 55), (54, 51), (35, 49), (42, 44), (50, 49), (56, 41), (60, 57), (62, 47), (34, 40), (59, 41), (63, 39), (63, 57), (62, 44), (63, 53), (63, 46), (63, 45), (60, 40), (59, 49), (43, 40), (58, 40), (62, 38), (63, 51), (34, 55), (36, 47), (32, 53), (48, 61), (32, 39), (32, 57), (36, 55), (34, 47), (33, 61), (33, 47), (32, 51), (33, 55)]
def r1sG : List Nat := [0x20, 0x21, 0x2a, 0x24, 0x30, 0x2b, 0x32, 0x23, 0x22, 0x38, 0x25, 0x34, 0x24, 0x23, 0x36, 0x25, 0x3c, 0x25, 0x21, 0x2b, 0x38, 0x3f, 0x3b, 0x3c, 0x3b, 0x3f, 0x3e, 0x3f, 0x36, 0x2a, 0x23, 0x20, 0x25, 0x30, 0x22, 0x20, 0x32, 0x21, 0x25, 0x22, 0x23, 0x21, 0x21, 0x24, 0x38, 0x2a, 0x30, 0x24, 0x34, 0x30, 0x24, 0x20, 0x21, 0x22, 0x20, 0x34, 0x25, 0x24, 0x21, 0x38, 0x2b, 0x25, 0x21, 0x3e, 0x3b, 0x23, 0x38, 0x36, 0x2b, 0x2a, 0x30, 0x3a, 0x34, 0x3c, 0x36, 0x23, 0x3b, 0x25, 0x3a, 0x2a, 0x2b, 0x32, 0x3c, 0x34, 0x2b, 0x3c, 0x25, 0x2b, 0x34, 0x3b, 0x24, 0x36, 0x25, 0x3a, 0x3e, 0x36, 0x23, 0x2a, 0x32, 0x38, 0x3c, 0x3e, 0x22, 0x3b, 0x3f, 0x3f, 0x3e, 0x3f, 0x3f, 0x3f, 0x3c, 0x3b, 0x2b, 0x3a, 0x3e, 0x3f, 0x22, 0x24, 0x20, 0x30, 0x20, 0x20, 0x24, 0x22, 0x21, 0x21, 0x20, 0x21]
def r2sG : List Nat := [0x28, 0x31, 0x2e, 0x26, 0x31, 0x2f, 0x33, 0x33, 0x26, 0x39, 0x2d, 0x35, 0x2c, 0x27, 0x37, 0x35, 0x3d, 0x27, 0x29, 0x29, 0x28, 0x3d, 0x33, 0x2c, 0x39, 0x37, 0x2e, 0x2f, 0x26, 0x28, 0x37, 0x31, 0x2f, 0x35, 0x2e, 0x2c, 0x37, 0x35, 0x37, 0x33, 0x2f, 0x39, 0x27, 0x2d, 0x3d, 0x2f, 0x39, 0x2e, 0x37, 0x33, 0x35, 0x26, 0x33, 0x27, 0x29, 0x3d, 0x3d, 0x27, 0x2d, 0x2c, 0x2e, 0x26, 0x28, 0x3d, 0x37, 0x29, 0x31, 0x27, 0x2d, 0x29, 0x28, 0x2e, 0x26, 0x2d, 0x35, 0x26, 0x2f, 0x29, 0x33, 0x26, 0x33, 0x26, 0x2e, 0x2c, 0x39, 0x35, 0x31, 0x27, 0x31, 0x3d, 0x28, 0x2e, 0x2c, 0x39, 0x37, 0x33, 0x31, 0x2c, 0x31, 0x29, 0x39, 0x2f, 0x28, 0x29, 0x27, 0x39, 0x2c, 0x35, 0x2e, 0x2d, 0x28, 0x31, 0x28, 0x28, 0x26, 0x33, 0x37, 0x2f, 0x35, 0x3d, 0x27, 0x39, 0x37, 0x2f, 0x3d, 0x2f, 0x33, 0x37]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x363636262626, 0x3e3e3e262626, 0x3f3f3f262626]
def goalM : Nat := goal_619 &&& dom_619
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 156
  | 6 => 290
  | 7 => 106
  | 8 => 14
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x48690d93
  | 4, 0 => 0xaae37a1ba3f2edc388789e4867cd64f6650f618e526d1dbd025090c3
  | 5, 0 => 0x64ba604c64416b5d63acee6b62f7ee3562e0ac7c625b4774622585375ee903225ce5af885c6d94135bc9238d5af041455a774c565982086e56e975c45321b56152d89ea1512678004e32a99f4dae49804cb85c994a16472348ea5e3746494e8b44578a45442e9975428b21064150588d3f49b99f3d8747883ceaa0c73b9a4bb9397f53593706689b331faac332d121903190a02326a5335d22da94092160b9361d8492731ce7ebb21c611fe31bdfb1e019107502189c8a561853c5e01703b386161ebff415eab1c3154781b91536a44013ad4e0f0e89a6d90d6542df0d17b66d0c54a0ed0a35d57709b4965206e135b8066d5a4b04bfdd94039bead603832a9d
  | 5, 1 => 0xe09f59dbde9252c7dd2419f0dc0a6ed0d9b750e7d5f51854d4a67803d3e2d89bd2e06a1ed1a4405bcc8c6fb9c9164b17c8eca333c5e5793cc4c279b5c48ac48ec2ebcb21c129590abf4c81d2ba7a9b4cb921ac1ab83c50f5b4e78a45af33d80aadf6fdedadb08444ab832b7da27474d1a264b527a1e0efd5a0300d309fc861c79f3f390d9f3882879c5cd1869a77e63798dfe90198951123962bfd0696006fdc927cae72922bb85b89bebb05883fdd978821a02987253c1f861284d081de3ac07f8995057ef2af1b7e6b5f277d5b1d187c5a1c717abffab478db2084768530b5758584db75073f8a70bbea8a6e6f19996cbb11ae683d288266910ee065c22317
  | 5, 2 => 0xfdf9cc9cfdafacb7fccf1c4cfc6bc246fa171eb0f9b1f19ef983ce21f899d541f86520aaf85f2509f6c67bf8f2e31f33f2739d44f25ba945f1a6f570f13f7dcdeecfb63aee86f1c4ee478a41ea332062e94c946ae8343edbe60e7efae417598fe4027e78e3b34cb3e28b14a4e2667bbf
  | 6, 0 => 0x2bf3ccb82b373ec92b09a64a2af92cdd29b1bac429385d9a281eb99d26e6ba54263b32cf237156262257d60a2229521721e8541b21de02f921b87ae3216f596c2136a8112107c3b02022d01e2014a4be1fe79bbd1f43da2c1e75ab511ce2aa2a1cd27ca518cb095d184c39c9182541ed171c6d4a171bc69717057c1916bcb7a316a9cacc158012061516bf3315165b0014b346ab14a260911102a78f10716a75105ac93f104d45120ca5baa20964e99b08da380707efe1c906c818a6066ff25e05fad78805c6981c0598ff9d044612000441141702e8a6f002b1d16402ab3409029de56b0279cee80256bd8d025520f5018319f6006b7d2e0060ef23003f99f1
  | 6, 1 => 0x6740a705663024246535717063e90713635d4a40625605ec62369e626221d185617d641160868bca5f8325a05f0d0acd5ecd942a5d8c6b9b5befc73259398ce758213acd57f5a27656bc6cc355c0a0d4553be06554c984005491985f5454211e5447162d530489ab51afcbe9512198e950db381e4eb1aaf74e6cff634b5468b74a8491614a5010f44a07abab45d845e344fd933641463ae13e7860663e405dea3cd9f9b63cd531ba3c8c6d443c293a0b3bed121d3bba66453b583e383a5d01253a23592739ed7f3638cdbe72384eeede37dca7e4371f225f36bb6d4d3613fed3348a66cc31b6561b30d883092fd9a0f82fc884392d7566502d6e83732cdea433
  | 6, 2 => 0x9ea512f79e67294e9d94968f9c2fc8859b0488f19ad399cf9abdd81999d9ef0a99ba71ef98159fae9772f5cb96a1ebcd9599d6669536d9ee94aa284791de008491ab553991782b1c916cf7bc91294c49908e90558fc8bccb8e118f848be24aea8a215221865e2c9b8557b7d08326072482966c38823883a5822f138d81c4653980a346e2808940df801d41f78001caf17e6474397ddaa5f07c2d13707bdf5b997b53a7a679b7bcda786e649e77c0550f76e5fd46760e518074ee227874944d7474266a8673dda610722bcd8871a8a024717491f371413dbd6fc633416f372e3f6ebe70766e457b876d5de0f86c5a16166c0a41566beabc9c6a9c1f4a6955c420
  | 6, 3 => 0xe7b107cce7a7b673e735d373e6ff5bc2e6fa0dc8e5c3e307e5a2085ce2af1c4fe15771f9e0c7d70de046f591de01c7bcdd58c044dd353cbbdce47a48dc74f859dbc34c4fda10c66ed9f53f57d6907fe3d601ec17d2df0ee4d20f10e5d1366f0acfa14d5acea2ebb8cd3eba1eccefdb4bcc9935edcb8f4bcdca0ec5b1ca00091ac8b54f7fc87a8515c479fff3c415b9a4c1e864f7c18eb515c044407cbfcb4b8dbeb13f55bdff12a7bc6fcff4b988dc5fb8c0b082b7daa397b7b62cb6b5e5379bb434f3a0b264150ab21bda3daebca058a9fd5405a9f30607a86004e0a7952d47a6dfcacaa60fa942a5f9e78ca5a02753a590e2f7a47bf661a23b38baa2273b40
  | 6, 4 => 0xff816d1bfee39ce5fe967223fe26f034fe17a28ffce7d610fc189e7afbc60164fac262b7fa880ec8f88b01eef852ad63f8365ef6f77f09ccf7191182f6a715b7f615ab58f437308cf3ba49b1f3726c8ff26081f8f14c10f6f0fff27af00f6b59efd64cf0ee068ea2ec8f24ceec53268cec42fa59e9ea126fe8e4f7fae8d782f2e89662f1e7e7ed75
  | 7, 0 => 0x8c3c93cf886884638795f1a48631239a84bf332e83bbcd047ef232a27de1b63a7bacb04e79f948387640c32974a02f747359d44a6ded173d6c8c87bf6a8a9bf45e95a88957af3f02565b712b5637e451542992974dea62284c57610146907d6e45f12247455c4e62433fe35640180efd3fc1fbe93adc9333398ba7ec353b4ef3350db6743485ec7633b5caee2b3ab83b2879bb7b26d68ccf268dc85925bbc15a22cf1987225049f321207d7420c0c7cd1f8422301f4b03c71d7245271bb7b130153899de10cc28d0103c8de40f6b99520c59311f0be9af300b3803260ab715de09857d4507795454048c1ef2030e6323023a6f200183c7bc011d21ac00ab25e1
  | 7, 1 => 0xfdc518eafdb11b70fc649222fc1e1a49fb0402a4f6fbe5ccf2db931cf1036becefc7f331ee476d15ecb32c79e5c75c79e237ba0bdc6ab97fdc13210fd65481a1cf11bd0fce19c9cecb7e6a78ca4850a6ca328ef0c9cf5bb7c80322d1c673e01ec4ff5326c003472cbafebc6eb401642fb14a8104affdf7b6aef28b73a6c29f14a6712b09a4c1e843a462d94fa0a42a7d9f3aea189e0e265d91fe735391e0ac549196885c8ffb42a1
  | 8, 0 => 0xec3bca35d4369f1ab433ea05b0753b33ae66e97999ff52cb8ec3435863faa34d57ee72523091d8831f3caa08153c13500b87d7e600fff5f6
  | 9, 0 => 0xbe37fa2f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x64b0f094
  | 4, 0 => 0x17d92c402562bc58784acc649100950162940688026242e19005864b0f25b98b10095
  | 5, 0 => 0x13192c4025404c6ac960950182dd868b1405bb131e225016263464a1405bb13121750161e2c1c054045485c7095016ec4c58814058a731617501196171c2540589901a245bf15e2c4025804c64b4b89501321b46425405fb0d19245
  | 5, 1 => 0xf12121c2540588a94b8e5016e63c729d404c8aa8b8950162645784d4058a4d192450131db25825404c8af120850179e241c2540477890709501622bc584140588a98b8e5016ec4c76b1405898c9517501319242e25404578947095
  | 5, 2 => 0x16262c2e05404c68c9689501622b5581d40589315e265016de2c1c25405898d1923501624c57891404c8ab0f8950131e240e1540456ab04875016263c4e05404c8a98b8950161a324839405eb090b8e501623a42e39404d78b04825
  | 5, 3 => 0x131a324825403f64b0709501624c54c5d405e9890b895016294c80f1404c8e90b895016264278c940589315217501622bc5835405bb0f138e50135e325825405bb131a245016ec3f58394058485c90e501622c27839403c48384855
  | 5, 4 => 0x1622b65811404c485c909501626386491405fb761a2c501322c27825405878d960550131e2a12154032585c70950115b2c1211405880f120e500f1b2c1215404c6ac56095016ec2c2e39403c6484709501629cc7891404578a47095
  | 5, 5 => 0x1626345805405898ed92450162645845d404c80f12095017ec346485404c485c48550131aac1215404d8ab0b89501626324881405b98b0b895016ec4c78ad40586484b8e50115e2c3a25405f68c9609501623242e39405b98f13895
  | 5, 6 => 0xd192c1c25405e585c709500f192d1c25405899012175016ec345839405878c918e5017ec325881405898f1201501622bc5879404c6484b89501323242e254045425c7095017ec4368c9405bb131397501626355815405b98f1ca45
  | 5, 7 => 0x161fb24839405b98d1609500b0b921c25404d78b048550131e3758154058991561950161a324239405bb131e23500f19241c25404578b0789501262bc5825405bb0f120e5016263c582d6c4c64b1009601629bc583940589909a325
  | 5, 8 => 0x1622a32e39404d8af1209501622ac2e3d404c78a44855016ec4c78a9405b98f12095016ec4c689d405398f1609501622972a39405898f1214501626bc5815404c78e560159915e244025804c78b0d09501262ac2e2540588af17a45
  | 5, 9 => 0x16de395839405898c919750161e324a39403464b048750131a324225404c5868b89501156971c25404c78c9509501622af485d4058a516234500b0b8e121540586490b8e5
  | 6, 0 => 0x16264578b06300b1222ac2e3980588b11e241cc0274c8ab0b8960161e3464b07300b1322bc5861805fb115a2c2ec000549915e2450002c4c78c95280bf31e2c121580589d15e2c0ec0004c78c92095016263c64b03b00bb31e2c121580589915e2c38c02c4c9115e296
  | 6, 1 => 0x162645586cbb00b5322ac2e2580589915e3a58c02c4c8af160a600022bc6cb04a809915e2c120d8058992192c2ec02fd88af162060182dd898f16300b0f192c1c25804c8ab0d9712c02fd89715e2c60166c45585c730098f16090809805d9915a2c12c02c578af16116
  | 6, 2 => 0x1322b9585c4b0001622bc4a394000b13192c40a02c4c8b09e346016ec4c78d163009115e2c121d804578d160e12c022bc58384846000264578a84a80bf322bc482580599915e2c12c026c578b0484601322bc58444b0001622a42e39405db1322bc54c02ecc8af12096
  | 6, 3 => 0x16ec4c78b04b0099222ac2e25804c8b11e2412c02e4c8af1cac60131e3464b04b00b56264572b1804c78c960908c02c4578b07046000262c2e242a809915e3758258000b1319242ea02c4d8af160460002c4c8a8cba80b5624c578b18058a531e3248d6264578b10097
  | 6, 4 => 0x26456ab04a80b1322bc4639805fb1322a42ec02cd899156176016ac498ab0bb00b1322ac2e4580588af17241cc02a4c8af160960176c4c8ab103009915617121d804c8af19ac12c02c4c8af1824601626c578b04b00b1322bc6eb18000b731e3958a0005898ed92c5
  | 6, 5 => 0x1622ac2e384b009d31e2c1215805899262ac2ec02c4c8ac12176016264578a44b00bb6264576b180588ad16171cc0263c583848560002c4c78b00a800162645545d4000991521712a02c457ef120e6014a64578904b00b1322ac2e1d8051991561712c02c4c78c920e6
  | 6, 6 => 0x1622bc729073008af1a2c121d8000b761e2c1ca02c4c64b0b89601629cc90f163009915e2c1221804c8af120e12c02c4e98f160560172c4578b07300af31e2c1215805898f161b2cc02c4c8b05e246016264566b0bb00b15e645788d80588af12171cc0005899153175
  | 6, 7 => 0x131e3958242b00b1322bc5c918059b115e241cc0264568b0b896016263c72c923009915617121180588ab10171cc02c488af120e60162645586c230000f192c1c25405cb131e3258c02fd88af1a246016264578b0430098f161712158058a5322a42ec02c4c8af11976
  | 6, 8 => 0x16264578a8bb009915e242e25804c8af1b2c12c0264578b1009601322bc6ab04b009921e2c12158000b115e291ca02c4c8af1a2860002c4c68c922800161fb2583940589921e3248c02c4c8ab0b84601322b958242300b56264568b1804c9715e2c12c02bcc8af12096
  | 6, 9 => 0x16ac4c8af13300016192c2e39404c8af560908c0004d8af1609501322bc76b04b00b1322bc72a98000b731e2c12a02d589915e2460131ebc58242b00b9322bc5825805fb76263c58c0263c582438560162bc88af12300b1322b95811805d8af160e12c02c4c8a90b8e6
  | 6, 10 => 0x1626455880bb00bf6264578a580589915e2c00c0005fb0d192c50161e2c1c242b00bf6243c64b1804c8af12090ec0005bb131e27501626457ab02300016264584f1405898f5e2c0ac02ed89915a246000263c48242a80bf31e3258258058a515e3448c02c4c78b03856
  | 6, 11 => 0x176c4572b07300b1322bb585d80589915ca42ec0005bb13161750172c4c8af14300b115e34483980008ab0b8e12a02dd898f160160172c4c8ab0bb00b1322bc481d8058991623448c02d5899153176016ec4c94f1630001322bc52254059b1322bc48c02d5899152176
  | 6, 12 => 0x16ec4c78b07300b131e2c0a11805898f192412c0264568b04846017e44578b04b0098f1a2c1215804c78b048508c02c4c9115217601622bc48384b00b131e346491800098c961712a02c4c8af1a236017eed88ad1630001626407891405fb13192c2ec02c4c68c96096
  | 6, 13 => 0x16264578902300bf61e3464b180588af1b2c12c02ecc8ae560960172c4c68c96300b0f1cb25839804c8af1a2412c022bf78b0709601322bc4824230098f192c1c25805f991561712c02ed8991561b6016264568b02300b13e645585d8058a3322a42ec02fd88af16116
  | 6, 14 => 0x115e3958384b00b5622bc583980589915e3848c000589315e2c5016262c2e242b00b15a2bc66b1804578b0b8e12c02c4578b0d8e6017ec4578cd6300b361e32583980589915e291cc0005868c960e5016264578a84b00b121e325839804e98f192c12c02fd891156176
  | 6, 15 => 0x2c4c78c91a808af16111c25805bb13243c58c0263c72c96096016264b8af123009115e2c1c2580588af1d2c1cc02fc578d160960176c4568b0730000f160e121540589915a242ec02c4c64b0b8e6016264584f12300b76263c72b18000b0f19241ca000588af118e5
  | 6, 16 => 0x176c4c8acd6300b14a64588f1800098d192c12a02ed88af120e6013243c64b04b00b5622ac2e3980457af160e12c02c4c8af122060002c498ab0ba80b1322a42e25804578b07090ec02c4c8ad56096016284c8af16300b315e2c1c258000b76263458a02c457cf160e6
  | 6, 17 => 0x17ec4c78c92300bf62645788d8059b131e3258c02c4c78c961160176c4c8af11b00b115cac2e3980589915e3b48c02bc88af160960002dd898f122809d15e2c121d804c8ab0b8e12c0263c64b0487600022bc48384a809915e2c3625805cb1322bc48c00058a731e2c5
  | 6, 18 => 0x5a9915e2c12c02c5099156176
  | 7, 0 => 0x13244578b04b00bb6264568b1800098f16090ab76c4c9115e2c70002c4c78c922800162645788d404c8af1cac12d62b4c8af1cac7016ac4c8af1635fb1322bc72b1c058af222bc58d62acc9115e2c70162645585c73009915e2c2e258000b115e241ca02c4c8af161b6
  | 7, 1 => 0x16264588f12300b115e2c1c25805898f1a3258c02c4c8ae5617601622bc68b07300016264578a940009915e2412a02c4c8af16076017ec4c8af12300b36264578b180589915e2c22c02ed89915e246016ac4c8ab0bb009915ebc5825ae589915e3458e0264578b04876
  | 7, 2 => 0x162645789073589915e39586dc0589915e2c08d7ec4c8af16097bb6264578b04b809915e345825804c8af160908c0005899152175016294c8af12300b146645585dac4c8af1cac1ce02c549915e2c6016263c64b04b00b1322bc66b1ac4c8af16171ce02c4c91156176
  | 7, 3 => 0x17ec4c78c96300b1322bc76b180589915e3948c0005bb131e2c500022bc58384a80b96264578b1805db115e2c1cc02c4c8af12176016264578b10300b1322ac2e25ac4c9115e3958e02c4c9715e2c60162bcc8af12300b1322b4585dac4c9115e2c2ee0005878c960e5
  | 7, 4 => 0xb1322bc72b04b80bf6244578b1ac4c8af161712e0005898c96175b1322bc72d163d8af322bc5825c05f9915e2c12c000588ab0b8e5017664578b04b5fbb6264578b1c000b1322bc52b6274c8af16097b1322bc58384bd89915e3966b1c05899222bc48c0004c78c96095
  | 7, 5 => 0x17ec4578d16300b115e395839804c8af160e12d76c4c8af160e701622bc585c7300b1322bc4825ac4c8af5e2c12e02ed89915cac6b1322bc58243b80b1322bc68918000991561712a02c457ef160e6016263c64b07300bf62645585dac4c9115e2c12e02c4c78b04856
  | 7, 6 => 0x2fd89915e2c2ef6264578d160970002c4c68c962d89915e2c1211c0589921e3258c02bcc8af160960166c4578b07300b131e3964b180589115e2c1cc0274c8af16096
  | 8, 0 => 0xb1322bc583980589915617501322bc58256fd89915e2c6bb6264578b1805898f192c501622bc58396c4c8af16096b1322bc68b180589915e245b13244578b1ac4c8af1cac6b1322bc585dac579915e2c6
  | 9, 0 => 0x589915e2c5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xffccff0000000000ff00ff0000000000ccffcc0000000000cccccc00000000003f3f3f000000000033ffff000000000000ffff000000000000ffcc000000000000ff00000000000000f3f3000000000000f0f0000000000000cccc000000000000cc00000000000000c0c00000000000003f3f00000000000033ff00000000
  | 1 => 0x33ff33330000000033ff33000000000033ff00ff0000000033ff0000000000003333ffff000000003333f3f3000000003333cccc00000000333333ff0000000033333333000000003030f0f00000000022aa22aa0000000015153f3f00000000115533ff000000000f0f0f0f0000000000ffffff0000000000ffff0000000000
  | 2 => 0xbb00330000000000aaff00ff00000000aaaaffff00000000aaaaaaaa00000000aaaaaa8000000000aaaaaa0000000000aaaa888800000000aaaa880000000000aaaa808000000000aaaa222200000000aaaa00aa00000000aaaa0000000000005555ffff0000000055557f7f00000000555555550000000033ff33ff00000000
  | 3 => 0xccffccff00000000ccff000000000000ccccffff00000000cccccccc00000000cccccc0000000000cccc00cc00000000cccc000000000000cc88cc0000000000cc00ffff00000000cc00ff0000000000cc00cccc00000000cc00cc0000000000cc00000000000000c0c0c0c000000000c000c0c000000000bbbb333300000000
  | 4 => 0xff33000000000000ff00ffff00000000ff00ffcc00000000ff00ff0000000000ff00cc0000000000ff00c00000000000ff00330000000000ff00000000000000fafaf0f000000000f3f3f3f300000000f0f0f0f000000000eeeecccc00000000eeaaeeaa00000000eeaacc0000000000ee00cc0000000000eaeac0c000000000
  | 5 => 0xffffff0000000000fffff0f000000000ffffcccc00000000ffffcc0000000000ffffc0c000000000ffff333300000000ffff00ff00000000ffff000000000000ffccffcc00000000ffccff0000000000ffcccccc00000000ffcc000000000000ffc0c0c000000000ffaaff0000000000ff33ff3300000000ff33333300000000
  | 6 => 0xffffffc000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfff100479ddbad7a77ffeffff00efdfffff000459d4a2d4a67ffcfffd006fddb0811004788938c3a10202194700861e40811004788938c3a10202194700861e4fff1004715dba97277ffefffe00ebdfffff1004315d9a97277ffefefe00ebdbfff71004314d1a832777cafede00eb5af081100430091883210202184600821a400010002009180301000200020080024f760000014402000675c8e698006940b04200000144020002304884100029408081100430091883210202184600821a40001000200918030100020002008002400000000000000000000000000000000ff71004314d1a832777cafede00eb5afff70004114402802677c8fedc006b58b
  | 1 => 0xf7e0401c9d6e274c6fdfde7b9097de5b0080401c892e074c0883501210914a50fff0405d9d6e2f4e6fffdfffd097ffdb0080401c892e074c0883501210914a50fff1405b15fdab767fffffefe09fbfbff7e04018156c23446fdfde6b80979e1b0891405b01bd8b7618a3718660992bb4fff04059156c2b466fffdfefc097bf9bf7e04018156c23446fdfde6b80979e1b04204010156c23002385884100839c08b000000110402802651007614006a482fff3405f35ffebf67fffffffe09fbffffff0405d9d6e2f4e6fffdfffd097ffdbfbd380cf2293d8f75c7a77bee15c23f7fff100479ddbad7a77ffeffff00efdff00810006899b85781083601230084874
  | 2 => 0x8fb9802241205080010000bf10200fff8bbc59f4a3d4b67ffcfffdb66fddbff79bbc316d1b833777cafedeb6eb5afb009bb8112d13813751007614b6ea4a20009bb8002911011100000000b6800200009bb8002911011100000000b6800200009bb8102911813100001004b6820a00009bb8002911011100000000b6800200008bb8002001001000000000b600000b008bb8012403001651006610b668402b008bb8112403803651007614b66a4820008bb8002001001000000000b600000fff7447ffdffeffefffffffff49ffffffff7447ffdffeffefffffffff49fffff4ff6447eed2ec7ec8aeff89eb4915b5dfff0405d9d6e2f4e6fffdfffd097ffdb
  | 3 => 0xffffbfe7ffdbfdfbf7ffefffff6efdff008ebfa4eb0a55c9808340121f604850ff7fbfe7fed3fcbbf77caffdff6ef5ef081fbfe7ea93dcbb902021947f6861e4000fbfa6ea93d4b9900020103f684064081ebfe5ea025c8b802001945f6061c0000ebfa4ea025489800000101f604040000fbfa26291d0b1900020002f680024ff7fbfe376d1f8b3f77cafedef6eb5af000fbfa26291d0b1900020002f680024081fbfe36291d8b3902021846f6821a4000fbfa26291d0b1900020002f680024000ebfa062005081800000000f600000000c3f20c8000408800000001e204000000c3f2040000000800000000e200000f7e8fb98176c33456fdfde6b8bf79e1b
  | 4 => 0x8effb8632c53c5888350020ff10a10ff7ffffb76f5fab7ff7cbfedefffb7af081ffffb62b5dab7982031846ff923a4000fffba62b5d2b5980030002ff90224000fffba62b5d2b5980030002ff90224000effb862245285880010000ff10200000effb862245285880010000ff10200000effb862245285880010000ff10200042cffb0df6c3709a38588411fe3dc08f7ec7f38dd6c274cefdfde6b9eb7de1b042c7f30dd6c2708a38588411ea3dc08081fbfe7ea93dcbb902021947f6861e4b00fbfa372d1f8b3f51027616f6ea4a6000fbfa26291d0b1900020002f680024000fbfa26291d0b1900020002f680024000cbfa0ca001409800000001f604000
  | 5 => 0x8fffbeebbfd7fd988370123ff94a7404aeffbcff6e77cdab87d8531ff3de58089fffffebbfdfff98a371967ff96bf4008fffbeebbfd7fd988370123ff94a74008effbceb2e57cd888350121ff14a50f7eeffbcff6e77cdefdfde7b9ff7de5bfffefffdff6e7fcfefffdfffdff7ffdb008effbceb2e57cd888350121ff14a50081fffffeab7debf982031947ff963e4000fffbeeab7d6bd980030103ff94264081fffffeab7debf982031947ff963e4000effbcea26568d880010101ff14240000effb8ea24568d880010001ff14200000fffba62b5d2b5980030002ff90224f7efffba77fdf3f5ffdffe6bafff9e3ff7eeffb8776c73c5efdfde6b8ff79e1b
  | 6 => 0x8fffbeebbfd7fd988370123ff94a74
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xed7c9925c9e7dd8d323fa5f7de42e9fec55c8905c1e3cd0d223f04f2d242e9daed3f75eadc8ffbfb7e7baddd7ede75eded3c1120c887d989323ba5d55e4261ec404beccf956966764c5608aaa0dc9cd32967fdef1deebffe7e6cad2fbc9ebd3f292775ea1c8ebbfa7e68ad0d3c9e352d292775ea1c8ebbfa7e68ad0d3c9e352d282374ea1c0c32f25c40a90d2c9c1425292775ea1c8ebbfa7e68ad0d3c9e352d29243522188e9b983e28ad0d1c82352c29241120088699883228a5051c02212c28201020080410801000a1050c00002429241120088699883228a5051c02212c000364ca140822724c400808209c1401010765ca148aab7a6e680c08309e3509
  | 1 => 0xd6dbeedff7796677cdd75afae3fdded3d6dbeedff7796677cdd75afae3fdded3d7dc8b15e3f3cd0da3bf56f2d363ebdad6d88a15e3714405819752f2c361cad23be7ffff3ffebffeffecff2fbdbfbf3f3be7ffff3ffebffeffecff2fbdbfbf3f3be49b352bf69d8cb3acf7279d23ab3e13c7efdf37faaf7eefec5e2ab1bfbf1b12c3eedf37782676cdc45a2aa1bd9e1339e43d221aae9f98bfacbd2f1ca3bd2cd7d8ab9de3f1663f87f75ef2c36feed2000364ca140822724c400808209c1401010765ca148aab7a6e680c08309e3509420bc2dda551606640524280a15c02d3ed7ffdefddefffff7e7fadfffedefdffec7bfcefdd6d76f75c57a9ffeedcdcf7
  | 2 => 0x128366da36182272cdc05a0821bd1601d7dc8b15e3f3cd0da3bf56f2d363ebdafffffffffffffffffffffffffffffffffff8abbde3f1763f87f77ff3cb6feef2fff8abbde3f1763f87f77ff3cb6feef2fef8aabde371763785d77bf3cb6dcef2fff88b35e3f1540d83b777f3cb63eaf2fef88a35e3715405819773f3cb61caf2fff88b35e3f1540d83b777f3cb63eaf2d6d8aa9de371663785d75af2c36dced2d7d88b15e3f1440d83b756f2c363ead2d6d88a15e3714405819752f2c361cad2292775ea1c8ebbfa7e68ad0d3c9e352d000774ca1c0eabf27c48880c349c150d000754421c0e89c07808800c3490110dd7dfefdff7fbef7fefff5efaf3ffffdb
  | 3 => 0xed7c9925c9e7dd8d323fa5f7de42e9fec4588805c1614405001700f2c240c8d2ed3f75eadc8ffbfb7e7baddd7ede75eded3c1120c887d989323ba5d55e4261ecec381020c80550811013a1d54e4040e4c51c0100c083c909223b04d0524261c8c4180000c0014001001300d0424040c0ec381020c80550811013a1d54e4040e4292775ea1c8ebbfa7e68ad0d3c9e352d282374ea1c0c32f25c40a90d2c9c142529241120088699883228a5051c02212c28201020080410801000a1050c00002400000000000000000000000000000000ad341120488699893229a5555e02612c29241120088699883228a5051c02212cd6dbeedff7796677cdd75afae3fdded3
  | 4 => 0x12c08a15237004048184522281218a123ba777fa3e9ebbfaffe8ff0d3dbf372d3ba777fa3e9ebbfaffe8ff0d3dbf372d3aa376fa3e1c32f2ddc0fb0d2dbd16253aa012302a1410809180f3050d2102243aa012302a1410809180f3050d210224128366da36182272cdc05a0821bd160112800210221000008180520001210200fffcbf37fbffdf9dbfbfffffdfe3fffebff7ffff7ffebfffffedff7fffbfff3fbdf43d225aae9f99bfadbd7f5ea3fd2cfffc9b35ebf7dd8db3bff7f7df63ebfefff8bbbdebf576bf97f7fff7cf6feef6fef89a35eb7554859197f3f7cf61caf63aa012302a1410809180f3050d210224fffc9b35ebf7dd8db3bff7f7df63ebfe
  | 5 => 0xfefbfeffff7d76f7ddd7fbffeffddef7fffcbf37fbffdf9dbfbfffffdfe3fffefffc9b35ebf7dd8db3bff7f7df63ebfefef89a35eb7554859197f3f7cf61caf6fffc9b35ebf7dd8db3bff7f7df63ebfed6dbeedff7796677cdd75afae3fdded3d7dc8b15e3f3cd0da3bf56f2d363ebdad6d88a15e3714405819752f2c361cad2ffbf77fafe9ffbfbfffbffdd7fff77edfebb76fafe1d72f3ddd3fbdd6ffd56e5ffbc1330ea97d989b3bbf7d55f6363ecd6980210e2114001819352d0436142c0bfb413306a969989b3a9f7555f23632cfefbfeffff7d76f7ddd7fbffeffddef73ae3feff3f7c36f6ddc4fb2fadbd9e3712c3eedf37782676cdc45a2aa1bd9e13
  | 6 => 0xffffffffffffffffffffffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3082800000184100000008202000000410000000010808000000840000000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x68800000003041c000001820a000000c104000000608180000030404000001420a000000a10400000050818000002840400000142000000009101000000488000000020404000000c2120000006107
  | 2 => 0x2488200000120424000009020e00000481060000024082800001204100000024212000001010900000070848000003841c000001c20a000000e104000000708180000038404000001c200000000d101
  | 3 => 0x4688080000234400000011820a000008c10400000460818000023040400000a22120000050109000002688480000134414000009a208000004d10300000260848000013041400000982080000049105
  | 4 => 0x18031028000c0188100006008402000300220100014031028000a0188100005008402000280220100010051008000801080400040044020001002201000006888480000340424000011a20a000008d104
  | 5 => 0x1c031020000e0108040007004402000340e2010001a061008000d0288040006810402000304920500018241028000c120810000601c40a000300e20400018071008000c0288140006014408000300a201
  | 6 => 0x202410480010048824000801c412000400e20100020031048000e124814000709041200038482050001c241020000e0288140007014408000380a2010001c049008000e020804000700c4120003806205
  | 7 => 0x242410280012120810000901c412000480c205000240610200012030804000901040200048062090002207102800110388040008814402000408d205000204690200010234804000809a40a000404d204
  | 8 => 0x900310480048018814000b1a241200058d02090002c2890480016140824000b09a412000584c2090002c0810480015048824000a1a24120005051209000244610280012230804000909840a0004848209
  | 9 => 0xa00710280050038804002689840a00134482050009a071028004d038804002681840a001340c2040009a051028004c120824002601c40a001300c20500098051028004c018814002401440a001200a204
  | 10 => 0xa86890480054244824002a0244120015010209000a8071048005123081400288984120014412209000a20810480051038814002881840a001440a205000a20510200050234814002811a4080014012209
  | 11 => 0x11a031028008d0108040046804402002304920500118071028008c038804004601840a002300a20500118051008008c024804004600c40a0023004201001180110080055340824002a824412001540e209
  | 12 => 0x1220710080091030814004880c40a0024402201001202690280090038814004801c402002400d2010011a461028008d230804004689040a00234482040011a071028008d038804004681840a0023408201
  | 13 => 0x1a205100800d1020804006880c40a0034404201001a201100800d0134824006809240a0034048205001a009104800d0024804006801040200254062090012809104800911308140048824412002440e205
  | 14 => 0x2280310480114008824006a8a04120035412209001aa03104800d4144824006a0904120035012209001a808104800d401882400688984120034448205001a224102000d10488240068820412003440a205
  | 15 => 0xa1a20318285091038c04284681c60a14234063050a11a021808504d038c14282681460a004544d2090022a2610480115120824008a81c4120045406209002282690480114130824008a090412004500e209
  | 16 => 0x2a01c011808684c120c243209090612190480e3090c8240318486115130c24308a81c61218454063090b1a2021808580c028c142c0600c60a16020043010a81c051828540e018c142a05008602143440a305
  | 17 => 0x4a0a207182a5011038c04b28a01c61259038483092c1aa09184960d1120c24b04a9a061258254103092c1222618496091048c24b048820612582440e3092c02c4898495091038c14a80711a602540380a301
  | 18 => 0x6a80807180b5404030c05aa02014602d5010083016a80801180b5049030c15320302461299018103094c80c07184a6012040c25300901c61298048063094a8a007182a5410038c05286880c60a9434402301
  | 19 => 0xac02424184c6448040c26320b090613180544c3098c00424184c6002038c26300100c61315230043018a81824182c500e010c05b28a00c612d9150123096c22a03184b6055048c25b003090612d504804301
  | 20 => 0x2b24880c613590404c309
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 97 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 1 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 97 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 97 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 97 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 97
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
  | 4 => 6
  | 5 => 423
  | 6 => 1325
  | 7 => 438
  | 8 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe24bdcebed4342d7960d86b75514d733d531fc01b32425c
  | 5, 0 => 0x2709b70326d68ccf268dc8592602f4d0253b45222510d746249da8c1244b6e5c23fa22ec23da4d972177f6c2203a6e772022d01e1f72ce111f1ce55a1edb3a301eb756d51d91b6221cfeeb711cfdf0371c69e3631b3734f81b12443d19276e3e18f6c1ba18dd960418c14b4118ab9e2218a9d8f41894597c17e443f117e1d4ac15de40d714f47f5b14b346ab13b8a67c132e6dde12faa5bf12f9e00d11edbf4a103c8de4101410b20ee785360ec3edbe0d9ac99f0d607ae30c6d46390c59311f0be9af300aaea25006e6480e066fd27006003fbb05f13a1305e10cf50538900d04deefeb0387de4b0376f07503535dde03045b0902e0794a011d21ac00ca8c22
  | 5, 1 => 0x4853d50c47eadcdc47dec30d477344a146907d6e46786a5d459e5be3451175e044da94e94490966e44276951436d285e43538654433dfd964234352241d9f5df4082eaea4057b3f63fcc79ea3f8dcd153f072a903ebcb3203e7043a43e4dc49f3d2b7ceb3b1ec79c3a23592739f8c7d739294d2938ae533737b692533736ed4a3603c15d35d370be3555c3cc3525202b349540eb32fc952232d5e98c31ddece6303f42f92ffdb79b2f165d0a2ef566a52df1cf872dde5dc12d82f5dc2d72713f2cdea4332c43d3232bffb1332b51b3a22b06e33a2ab1eb962aa5fdaf2920f5842915b0ea28f884f828be0e35287a0e3928719eb927d96cd62795c64c272cd800
  | 5, 2 => 0x75f2cd4075c6d5fe73793cb37351b98372f6519e7209b02771bfe9a870fe328a707a3efc703befc4701fa7797013dfe56fcc6acd6f0283ec6e8de14e6e457b876e4539106c7447766b6ac4c86a8ac68b6a8a9bf4694da95968c87fa2667d7504667b1f72650324c264dd49fe64ad7c456477d13d64558adb644e95f2636e05876340b2ab608eda18602b087c5f38be7c5e7500505e73097b5e07b53e5dee42e55d90e43f5d25c58b5ca793f75ba37e295b85e3075b7297915b2a882a58f534d95845905857198882569c6fe35505ac90548cc8ea538cd41551e2d33751afc94650c04e5d507c7a87507789e74ef9d9604b8d8bdd4b019c664a5bc4204991dd3f
  | 5, 3 => 0x9ff923349faac0b69f3aea189e2360d79dba325e9d0e298a9c366afe99e4ff0a98e94f2f982a32ac9787607d976c8c789631b43295fa9c0c95cd4b089589c7ed9584869294bd13c19476c0d39433244393bbd7af93b622349297421d9201db5c91f13a9c91294c4990df12548ffb42a18fcf1fe28fa7fa938f0539018eea47388dbaaa8e8c9a7c628b93cfcd8a05db1b89ec032d89683af288e850d787b867a9870d24ff865e2c9b8631239a85cb0fb885c4d82c850128d784bf332e83e3b0288304f06482df30ae827cd931822b8dc18001caf17fd3cd0e7f3b73917d7d4cdd7c899afe7c0dc0517bc604d27b24303e7b010d257ae06d6979d07af775fc183f
  | 5, 4 => 0xc9f8ca4cc95091fcc8c46e72c79ee983c6e7afcac51b6763c4aedfd9c2680cc8c15fc671c0b12ca4be37fa2fbd9ad959bce0d968bc67e479bc392013bba25adfbba05cd4bb7d1bd2ba4b26f0b95bb877b76c6320b5fd5121b5873ba7b57db904b433ea05b257d87fb22c7518b1f19008b1480eb8affe224daffdf7b6af91b034af57a84daf2de696aea8f4bcae3bdb64ad6852f6acc9ad8cac7d377bac2d06cbabcbeff3ab357ed9ab2ab41fa957f71ea8e67e64a8d58f42a8008047a7ed7fdea79c346ea78f04f0a75ec6c0a66d4be2a60bff45a4c9c175a4c1e843a3e6653da3d2e2faa2ed5f59a299214da17dae21a1465b5aa136ab7fa07fff80a0048006
  | 5, 5 => 0xed5dc5ceec8f24ceec6a9124ec2a594beb7f5b07eacbe737ea1f8686e936e74be8cbd123e87faa77e87e73c5e7ff157de68c5571e5f35b42e4f719a2e3852936e2264921e1a9c6c0e0d5bfbbdff76f37dfc7e960df700c5adf4bb53bdec7c0f9de728ca5de471c9bde2b4429de030ab6ddcdeab7ddacf7a2dc8b2ebcdc35ba4edba85085db6df7cedb5545cddaf30978da306f83d9f823a4d933ec26d9058275d8a0cc29d82e45f3d7a9800cd79d1bc5d6907fe3d580b61cd551dac8d4a37ed6d3b4127cd3367d32d3292e94d270e82fd231aa24cf518b07cee8134eced567dfceaba9d1ce51124ecd90fd29cd02b264cc637aabcb7ca5f2ca8f9e8fca328ef0
  | 5, 6 => 0xffd022ebfdd06953fd69ed5cfcfc00d4fc649222fc5fb96ffbedcd44fbcc750efb438df7fa5ce9f9fa142583f9d1cbcff9c7dee9f8c548d3f8be962cf8941868f88b01eef79c24b4f7908569f78e44c4f7821ebcf62b5ee6f4f1ca46f445c186f41c507ef3c1b8fbf3b5f167f33b24f0f1c864e4f1ba6cfef0ae1947f09e0fe1f07a9f47f04cffa9efebdf3eeec138a9ee90083eed98148aed893960
  | 6, 0 => 0xcae927d0c98d0c70c7ddf120c42bbaa0c359d8e0c32dd6a0bb1fb420b8997fb0b87d7e60b67dc5c0b3803260a6f8d580a2c848609f10bd809b5114009ac209909857d45093a64740909f5f5090844eb08dd009708da21f508a33afc0861c2990832598a070210d706f88b5f05aa269905a87905059ad44805420fac0537211105166c8d04d336b604a5d1c7048c1ef2041b2eda041835ad03c53c5f03b30205037cdc990377600e034c47700328cf570328c9530315bdb602c2a65602ba9f5c027ea200025ffba9023a6f20022fd7f60202ca4801f3c1d301eedaa601e99d3101e59f060183c7bc017331fa0166238701458d8b00fff5f600ab25e10096e9ff
  | 6, 1 => 0x1633742216258bc31612476f16010c4815eca43015e7978b15cbbd9515900cc815683f15154a1ae61548d6e8153c1350153899de1519de5e15010b3314b2ee06148eaca3147ae0b81463919e14487f4913b8a67c131ead6a12f9e00d12ee9fde12ec6c9912e981171279847d123e685a11f3f1f311abd1a511a1d9b81149ea62113c19fd1107993410d50f1010cc28d010a358261085bcce10800ba510658d211009475910090e9d10044fe50fae36c30f42b7790f3ca0370f3b313b0f0fbda90ed746e00e9a333c0e96aea50e8289950e77fbbd0e4a222a0e0ebfa20d9ffb000d993a4d0d7b70380d6be7690d2cdf810cfded0a0cfa8ab70cbe65fb0cb81c06
  | 6, 2 => 0x212d22992123a6fe21207d7420c0c7cd202c081d2013426f20051c721ffde6561fe251011f9324151f848ebc1f8422301f6bf96c1f4b03c71f3caa081f1be5371ec93d341ea670bb1e7962e61e72c63b1dfd8b2e1db173d31d8c3de01d6766bd1d399d0b1cfdf0371cef36961ccfafe41cc113181c9ff6cf1c7d94a71c326b2a1c2371e01be9a6b41bdf67991bdf47fb1bd179c11bb7b1301bacc2251b8153811a8ac3dd1a6203511a409e0e1a28b6361a16576519f6792119c8c37319802d33197604f91947140d1913cdd319053fd818c220c118bac3781895467e1882c58818225db117f32a9c179d4a77179d3821179039eb1773cc5416a3ebcf167c6b70
  | 6, 3 => 0x2c8cb4022be82f3f2b8c4d102b81eca82b7ed98c2b2bbdc22af79fe32a6862282a06e6ab29aed5ae298ae17b297b296b294f13f12947ea5628f884f828d71a2c28bcdd0828a5f0112850493f282d9e50282151be27ef48ad27a07ea32788a29d275a43de273abee8271832832716a6d227063e1f2702fb9b2701a07f26ebfbdc26777c2e265b428326301832262f927b26224495260cdb1126054ee525dc72ef25bbc15a2559994d249dfbe22498d827242d8f822428f87023f71364236e4de8233cdc25232aa83e22cf198722afae4c22af3af62273102522718ffa2262b0be225049f3220791ae21a1484b2177ba822175e70f2148f8f4213e895f212f23d5
  | 6, 4 => 0x37efb9c337c9d18337c0d51a3792ef0037810077375941863737a9c137273d8e3709557736e312be36bf6cb836b3e1d835e3aab0358203d4356a9e573555c3cc3549a8b23541d4f3351d2fdc34f9c39534e8cd6734d0309634bdcc56348f62a53485ec76345e5a1c340906c033bed375338ef1a5336f8c023339d71232fc952232f1937032f154f3325d25803255302132476706322e35083222c9c731a38417316ba1ee315e5408312dbfde30fbcbe230adaeec3091d883303f42f9303058332ff51e0c2ff0fe362fa2342c2f5da9772f3ad03c2f196e502f1272be2eecc7522ebba0592e99d7322e7ab0d22dfb238e2dc5c1592d725e122d4402622cd05988
  | 6, 5 => 0x45efa32145b684b845732fd0455c4e62452b789d44f133cc44dcf5ec44a0b0f74458b94743ea099343e51d7343e36ce843836383437db4c1433f913a432d5d53431167b842fed79542fce48d42ba42f242b1f00b42932feb424056914230d1ed4223322141f3c9ed4161634a41273c8d41135be340fdb0134073a8224031800840180efd3fc1fbe93fb9fae53f4db8dc3f2c8de93f25d4de3f14b13c3eab9b753db428e83d7a8a603d573fd13cf1ebab3c69cf513c3c892e3c35d6933c2626f53bec5bc93be1fd103ba41acf3b6c67a63b4147113b00b3753adc93333a4934a839b925f639b52459396227a33932c58639294d2938f1623b38d3e835387cfbc2
  | 6, 6 => 0x523c8c0451fd5aaf51a6392c50fcf3bd50c6d1175099acc0507c7a87506788104fd704bb4f212ce64eebd0184ee53c6c4edea5134e4ff1074e071c7b4dc5c3a14da877d34d9e44fd4d6ce1604d420dc04d262aaa4d25f0a84d12eb1a4d0d631d4cf9494a4c9d72bd4c5ca2894c5761014c37f9774c27424b4bebbf1c4b92eb424b0c5b5f4b09df484b01c03d4a8e07904a86fb1449edb34749c65a9849c636aa49bd786049b46fd9498b0e3c497d4b434959c491493a9a7849266b9649116ad848bbcae4489df3b748446e144809105347d3576b47ceabb5478bfe65477898a1475cf8f3474fe6b4472c48be4704f0c246f260c946a71081468fa1fd463067ca
  | 6, 7 => 0x5d6941fb5d5314985d0899d55cf7acb35cf0442b5cc7dcf85cbc750f5cb5a3265ca5b56c5c2c40ee5c22d1af5ba6cfe45b7937655b32886e5af16d675adc90a45ac5be795ab98b3e5aad36f25a7b9a115a575e3259efa45e59a90ed6597c59ac597bdb7d5964877659612523591ef6af58f3cd8c58e032af57ee725257c38a2f579edbb5577408ea57735127575ff73d5711734756e1ee0156c3fc3e56a8a3da569e668b565b712b56258f0b5616b3e855f9f39155c1dbd455a0fee05551bf1954da5cd554c9e24654c096c95466e896544c5752540dfdb953a33941536992865368ab43535f25cb534f046e53326aa752b192fc52788fcc5253cb0352461f25
  | 6, 8 => 0x69592673693ccea668fb677968f40a3068656efb6832491668220331680cab5e67ff92ff67a1789a67907bc56737218d670869066707a5d766d209f766aba42166838fee66837c54667e0c4e6640b95865383a0065355b5e6505551164c6d1af64b68bca645c44f16444e76d642fdcff63faa34d63db916e639705306386bf4b63556c0d632709a462edc85162e442d962d51f9b6249a08261f9b2a061f6a73461ea640761b1459e6148142460fc253860e576b160dbda9560b1edbe60a14b696049bdc46034351d601d066b5ff5228b5fc5ebfe5fb806695f94dbc95f25cb065e95a8895e8e3b395e615ed15e249a375e1df3075e120de35dca03bb5da7496b
  | 6, 9 => 0x74a02f74745cb6db7455e3197436dc377402095873fe8fe673f883e073a17e6e733335dc7305043572c2e1f272b44811729697557294fc73728875a7724138ac72000fc471eb46317166f7b67144b72f713fb32871312d597116853b70d61a217083003f707a85f57019cba56fcc6acd6f65aa226f101a2c6f0283ec6eee852d6e93edaa6e7be1676e60551b6ddfa1986da0fa126d9e29c06d779f7a6d28dfbf6cfbfe5f6cee5f096ccb9e116c5f579e6c5ca3386c402a776c377ce86beb29286bc7cf536bbffc776ba10e776b9df0e26b95a0576adffd526addc2fe6aa55b936a7cc4516a4dcdee6a21169569fdf92e69f473b669c95ff4699e8896699d6e44
  | 6, 10 => 0x7fca606d7fc804df7fc324ea7fbb6f9f7f6ff4347f4bbb927f28801b7ed5b95d7e2f512b7e10f9cf7e02a0107de1b63a7dd120787dd10be67d91e17a7d84d3737d42d50a7d3430dc7ce771467ce3f7d47cc6f21c7cb7d3b57c8dbd547c56cc2c7c5294ae7c2ef6037bacb04e7b9a73747b71db1d7b6b07e07b458d2e7b454de77b0242b47a7da7387a6021e07a1b118979f9483879d78f4379d07af779cd321d79411ce279092b267906941678e2e7c478da3933785a210b77e9367977b1d6af77a190ca7773f84b76fc743276ec2e4d76c6b15376a7f7d876a11ba0769e5bc5766012e4763777c47615701a75cea2f675a3b3f575914bb27557a23a75360c2b
  | 6, 11 => 0x8ba3c38c8b756d378b7269bc8b5a99798aac03a78a9ed45f8a66243e8a4e62df8a4155718a0c58ac8a05db1b89ed6bdc89587935892a629988f6bf4588f09254886884638857641e8845c648881509f987e7867987db3ca887c2903987ba472f87a42daf879278328788e39d87674de18723734986d4bf0c86a8cf5a86a7175385a4e19585a4dbca859831918565c9388535e66585284068852013748501297a849f618b8481b762846482b9843e45e68438fb8183fb985d83c7b0ea83bbcd0483634d06830c273c82ca42fc82ad1235828e96b9827e50d481d833e081afe4f0812a3a0680e82bc680b4a2d3808044ff807d9f51802a31eb7fd54e8c7fd2b320
  | 6, 12 => 0x98c1b302983d3679982f953c9805a32097b1df5997a4b154975becde96ff294796c3a72d96765311965d23d5963a2cd995d3f377958a725294f735e294f0d78d94c31ccb9496c8739458982e93fca65993f3308793df475e93c3935f937a5bc8935870b3934be27e9340f5f492c0cd7a92b413fd92994c6a923c44be91c2e8ce91b0d12491a4e21b91193a509078d1db905a2d889050a3ff901f211b8fdb70fe8fa62ba68f7a55598f69d9628ec343588ebda2d88e7ae0698e58c5f68e4ea6308e3368418e06526f8de7c0528de464db8da0ded58d1037668ca8e8e98c9a7c628c75cfe68c6649798c64fb028c463d978c22a1c78bf0a00b8bda0b878bc0534b
  | 6, 13 => 0xa5cd1a33a596b453a55db393a538fbafa4e09ae1a462d94fa44d372ba4436c20a43bb096a4320d2ca40052cfa3d4ba93a3b8325ca3b6c809a3b0906aa39ff7d8a38c565aa3879e32a36bb57ca218313fa209b34aa1c265cfa1b787cba1a026f8a19f9cb0a0fbea60a0e29906a0dbae8da067dac4a064c929a026fa2ea00afd979ffeac369f9acaa39f8896bc9f3dd8ca9f0d29749e87f1f19e4aa3f89e420d939e3ca7f89dcac7b89dba325e9d006a249ce6ace99c5549c39c4054e89c3758009c1ded089bb4e14e9ba8f2459b4842439b0bb0659a3176749a1dc69e99ff7d6299ff52cb99c5553b99930b499928ae7a991f019699171aec990a509798dcee48
  | 6, 14 => 0xb1f19008b1b38639b1ac584eb1a04498b14981b5b0e613e4b0753b33b05ce29db0535914b049557cb03c9f32b02ec584b016a91ab0088b22af97c590af7cff59af66340eaf1cb9b7aee4ab0baed40554aec3ada5ae6be7b3ae66e979ae4a7034ae27c7c1ae017295add8cabdada40802ada0f19cad64cbd4ad582d26ad5297bbad40c60ead367187acb05830ac7884fbac627893ac197607abc36340ab5b00deab470d0aab3abba9ab2ab41fab1d5709aadfbeb7aaba4405aa5117f4aa274df5aa100838a9e1226aa9bae1e8a9aeec93a98973d0a94eed30a8bf7265a83ae9a9a82df86aa819e1aca7ced7e2a69ae0b3a6712b09a63a7b28a60ea489a5f9dccc
  | 6, 15 => 0xc0375c75c003472cbfc2275fbf8e6d4bbf408ddfbed2b63ebe9e450fbe7f2c93be37fa2fbe12f225bdcd7ccdbc8f6e86bc797934bc5f8a0fbc09c784bbf2c7c5bbe6f9bebbb800e7bb551f99bb41feb8baccd391ba617e3aba216b71b9d94841b99e9cc3b9539c66b90d05acb8ad04e6b87f3b32b8317427b8085835b802094db7da79abb7b67a35b7b4946eb765628cb75ea1f3b73f25b9b706714bb6b4685ab689e0fdb635efbeb5e97888b5c01621b5873ba7b5398f03b5299c07b5216733b4e91ceab4956bacb494ca4bb4530c9bb433ea05b3fb81d8b3f71631b3d49824b3b2fcbdb352fd5ab3118582b271ed51b270d407b25a0c18b221c90cb21df1d6
  | 6, 16 => 0xce301912ce2a7cd6cd5ae23bcd56e857ccdcabfacbbe0264cbaedabecbab21d5cba60143cb9c2f23cb49be96cb2d6934cb2a348dcb12610ccacec63acace5a40cabcf91acaaa7c6eca12bd4dc9fc337bc9d7965bc9cf5bb7c9b1a1a8c90f2dd3c8f91f61c8f844dfc8d6c668c899ce6cc87f076ec825de8bc807ca21c80322d1c7fe27a6c7f0d9c0c7ec7303c7b9e3e4c79ee983c78a9148c7872ef5c75bfc0ac7257505c7059f12c69d95c8c6220edbc5d70d1cc5c7c590c5a66b09c57ba444c56f52e3c5460ee2c4e34ff6c431ca98c422639ec3a2acedc33e2fd0c2c09955c1e5701cc1bc939fc1852f9dc1587479c0de63a2c08d04f2c064e8d0c047f811
  | 6, 17 => 0xdd43652fdd2bb743dd0fdc3cdce3d576dc727e7ddc13210fdc0a7080dbe9aed3dbb9c6d7da9f6af6da6ce520da5efcc1da439469da210889da1132fada05ba32d922e07fd91a638dd8bf3e40d88a2f6cd881f047d828ba45d80a5df8d72d737cd65481a1d632af75d5ec2d9dd5d06686d5bf13a1d580b61cd50b6b2ad4945904d4369f1ad412d5dbd40d1018d3fcca33d3a68e59d396e1ffd3810151d361edfed321eabcd2fc5509d2f16186d2c33e68d2831798d24f15dcd229eeb5d20bda4bd2066056d1e92ba8d185f86fd159c265d0f5dd1dd0e8c8f9d08c73cad0317a99cff4b657cfc1bea1cfb9bf89cf56c4a2cf1f778dcf1cfb6ecf0f817acf0784f6
  | 6, 18 => 0xeacbe737ea9e9f7ce9ee56c3e9deb987e930ed64e9075510e8faf9f4e8f00671e8da4b82e8d76ce0e8bbe42fe881bc83e84dbac7e789e40ae77e61f8e77953dee7635babe75d1382e74f3082e74be95ee73e9ac0e7282a1ae71daffde6f5d64ae6c91b26e6274e72e591019ee58eadaae57207f8e55955f7e555698de54cd5e1e54388b4e519f5cce45285fae43b79ece3cbb0b7e3c9bdc7e3852936e356bcf0e3035f3fe2d92079e2a0c745e248d9a9e237ba0be22cca6fe202e5dfe2001533e1a12befe1636e72e13183a6e09a8f52e053778edfce00a2df7788dddf55eaf2de1dab93de06b961ddee7840dda7edf2dd9af229dd7a51cedd65fe28dd4b2058
  | 6, 19 => 0xf7a37bacf77e8fe9f761d5f8f7506c6bf6f489e5f6ef9419f67a55e9f6790007f66ea14ef667a606f6470a83f63f0339f6357dc1f5fe09cdf5b7baa0f5a22146f58d57b3f5768b94f4db266ff4b8d8abf4a5053af4854abff4782ba3f469c931f44724f7f445ca34f4436483f42396b0f4055e4cf3e2c9b1f3a692ddf35a62b0f2db931cf2c30732f2956642f240b055f1cf18b9f1abc69df0b3d197f09e0fe1f03adca8f0172ad6eff0ee03ef400264eef485d3eec138a9eea1d326ee7fd480ee476d15ed893960ed7df931ed5ef56decfb37f5ecdf610fecd87473ecb32c79ec93816cec8ac7cfec3bca35ec31330bebadd6eaeb727b6aeb229c51eb151621
  | 6, 20 => 0xffe8f2a0ffe20192ff81d9a7ff416dbfff2f924ffef5da70feb28284fe701126fe439a8ffe2060a8fe1a20a5fe023362fdfad619fdee9557fdc5c925fdba0191fd5ba2b1fd3e9449fcedc7aefcd03b8afcc00292fc93dff1fc882069fc25f35dfc235bd1fbbc7becfba662d7fb4b7accfb125c63faa6fa1ffaa29bc2faa1c19dfa922fd4fa12c997f9da5d1af944128ef941e652f91b8476f8db55dff8c548d3f8ba08a4f89809baf8929169f84b7d3ff80e8543
  | 7, 0 => 0x25e3582525020e8a24cbd9b923ba810b237a152321944a1521435fb81ffbd2391f6cf0271f350dfe1ded807f1cfdf0371cf2b0081beed3e71ba5e9e21acb43011a89ccf81a409e0e1913cdd3187c0be71864c30e17ab5c8b16fe9ae116fc453916f4128c169ce0f116511fa2158da825156328711498886313b030c31360bf2c133e749e130e061f12f9e00d12a74b2611a3a0b61179eb0c111707970f8562080d7b70380c640bd30b93fc150b87d7e60b7742240b2e7dae0af0143e0a97f1ab0985e9d108b692ae08742150081ba09a0806438c07fee643076fcedc06d0ed3a068f25a7056b029a05617d220296a193019ea58c0193655d00e3b6410086e79e
  | 7, 1 => 0x4dee19bd4de77d124dca90854d4a50ad4d407a0e4d00f4b74cd999df4c4466bb4ace3f534aac3c5e4a3590324a2bb356481d619c475323d445a82af94504c39f4445c45f43bd3620436637cd43365dde432d5d534317018d41c4e54440cd68e440aba5a63d9ccef03d3de73c3c7356053ba794413b67b10d3afe4ed2373fa00036f76a3c35ff6c5d35314e46328ef81331f358d731d4b28031a48ecd315e54082f5da9772f5b80122f03c5fc2ea20c0c2e1603ae2de4c7fd2d40ec4f2d2eb8682cb34b202c6f884c2c07b1f42b3132c32a26192b2a17529929f33b62294f13f12817c77127b583fd276b76e72747e29426f346c026c523422627820a25edb6de
  | 7, 2 => 0x71ce1a7b71a588c470d61a2170868cfc6fa636df6c36a6f96be7880d6bb140056ae986db6ab5fde869dc92b069d936536989d2fe6929db3068f5c79967358bf166c085396630511865eca82d658fd7e664cf1ebe63faa34d6376dd1f6365354d632306d962e442d9628bf10762826b8f6204a5cf61b331c461a2ebdf61688b6560c80c6860a276b55fa50f0a5f80eba65d7da2035d09eeba5cb5a3265c016ad95bc2613b5b8f412e5b0103e75acb4def59a400d559889483595681a858efe04258040f1757fa899f57a25527572a3ad456fd597456d55afc5660b2b355a449525596fb6c550a131551db05c451d76795510900ec505419f95051f55a4e4fd3ad
  | 7, 3 => 0x92dcdbcb92523cb39249d67291be5759916b5e0b900ace8d8fa8ebf48f6a35a38f69d9628eecf1488ec3410e8e3d0bab8dd615a88ba0f7c58ab9732c8a66243e8a2e421589cc15098928a06187e248f387ca5ac38738410686e807fe8656a4d88638b315860a37d585f2425885d3f73985499d588538b5de852e0ada84c2aa56841f21b383db9f6d835e04a882e00ac482de495d827a04438278c5bc82252d4d81ed46a38100845c807a4caf806bb289803b87ee7f0cd0f27ea0be717e59f3437cad872e7c9aa77f7c55fc6b7b1a95657b0e6eec7ab0d3ee7aa5c5677a7e961f77a239ea76373db175a51ea1740a8eb773cd701e73062f0272ff77a372f81a5a
  | 7, 4 => 0xb5c7736ab52ec449b4be542fb4141862b40197e2b3f6192ab3b2fcbdb23ef9d3b232840ab09ef0ddaf4769f7aee905fbaee4ab0bada40802ac9b148daba3acdaaadfbeb7aa4dd12ba98fc860a9888100a941e8f4a7ced7e2a7ae170fa7614eaaa7047a4ea660e524a63b682aa6070ed5a5eb02a0a5d1198ea54359cda53e5009a3c2c7d4a30e60c1a209b34aa1b5ef83a15ffd08a121ec0fa08b3c129f8e827c9f3d6c219f139a559e41a0309dd2f74c9d54586f9d1cffbb9d12e0979cdd72839ccc8d409c4054e89c06781d9be1430c9bb4e14e9abe3b869ab66e199a5e3db29a54b429995431c598ed880097da25d29745e00b9679e0109452730993504845
  | 7, 5 => 0xdd8ca0f6dcc74e92dbed3bd2dbe4cd89daaef6e2da9f6af6d9d67bcfd9c5cecbd8931c42d86d03b6d834293cd6e0bc24d5af31ffd58f3acdd51ac0c7d5167136d4d26a6ad4c8c7d2d4930b56d3813a53d304bf06d2fc5509d2831798d23e4bf4d19f504ad18b3f1fd129852fd0ae602acf7fb46ecf73630dc9927d75c8bc96d7c8a9a1e5c8620db8c83db53cc7750958c6fa24c0c5eb09e8c4658e64c3a8d7f5c2c09955c2834b5cc2358451c1ba1709c11d4dd5c08df127bfed88b2be8979d2be409345be37fa2fbd1595acbc7242d0bbea86bdbaf536f6baea240eba32d5aeb9c319b6b9810f83b8f3222bb82bd7ebb7a68fd6b75c3d50b61d8631b6046ae4
  | 7, 6 => 0xffa63170ff9167ddfe7c3bcdfe49da5efe1b09e2fdb48328fbb6c730faa2200bfa8717e3f944128ef883e4aaf84b7d3ff7df29f3f79a9562f6ff481ff6c86911f6a9b7c8f69a2bdcf65bd451f4ba1757f466ce78f3f266edf33d36faf2de5bacf2db7d0af1caf9e6f1aca6d2f1417318f12ee540f0f9e674f0cd2b50ed574803eca92110ec3bca35ec04255deb677e9ceac5081aea96d3a9e9deec88e9cc7615e990329fe821bbbde74f3082e740dc60e5bdd701e51b9cb0e2f4e5a6e2c22435e19b6bc8e197a890dfa37c5bdeb8d71fde790b39ddab8145
  | 8, 0 => 0xe9a78c85e4a37b20c5ee96e7c3c729e0be37fa2fb393d88aaa8f4c3ca716f0c195a507ef903cc33f79aa470971399c1b45025efc3bd8c2aa37e8d8272f061eb42dbe913515328dd8048b280d009e3c06
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2230281cd81130
  | 5, 0 => 0x2214dc0b07029421b0e9913c9e8709a450699090a8868f17d200a9080814240d948ba7e1283e6527534850c176986e6c4408040966f43898e22c110982a247f920e20816418da4a
  | 5, 1 => 0x82821850035884052a10c1e3634113f432fe3399403100cbfc9e7407c7e364f948386819059ee112e7dc2c48609238cbd2187858cd398d030ba212888c19226242dff2a0ec100805
  | 5, 2 => 0x217a3c0b30279fe232788a2a529fa78051c3f06d206434974a456050b4142c12caa0b007e44a2efd9e4b49e9e009444a00908908c2632c7c5820168887e5139c24a8230b9703110
  | 5, 3 => 0x685508348e00ccc777f12c7cdc7c990e8362a85a0e016808e6b2102b160a800703e1f197fc985b341a159892204501ec5f0bc3cfb2f079cc2e199a031f91e892789267509f27f01
  | 5, 4 => 0x909266f41028852123021ec12602b28c96fa0fc45fe9e00922503b148edf331061751e5f4f1ecca4f114dc11377e08ccc053f26a422312c6005230a810c32b8f3f89c221d97a2010
  | 5, 5 => 0x134cccc1c05494ce6591092213a3243db90c2a1803b210c1ed89220dc8058086e1782a2a03174a92f0580e021d1300010fa99c28ca510a8785a64339544d1325c504698648863a78
  | 5, 6 => 0x268d82d90a583d38069c0e654960b61a21024f80f3d28959fc25901822c669d978ca2c3008e580c868904d0c
  | 6, 0 => 0x2b98080b65224d446608819403567921545e7a174c62d07afccc7a1580c88556f8f802c201a7c02da23070ae192488d485c0008800b425990c248279181a18111e1844f3e0dd14c1
  | 6, 1 => 0x5c0606c22640413c4b0f07000386b9d000d003acc364825b150c536e888461d0108cba036d8ec36a9039753a00019c4021d018107e264f86c06b53104038462eb9888200708c4a52
  | 6, 2 => 0x2e80d18a71d970021b0289088f420ac4842d4f018964827990926a0f21974194d81c0674111540625113a18e041d85da61b03b6dac5b11b810a03121549e5940a781655323b8041e
  | 6, 3 => 0x2935496050d819782d6f9104a1858818ba820012c8c930d980ba521236c3a811d870ec520d0218a1749878e20674098cc1b0010046c913095c2044a81c0a487a964aa035e8003624
  | 6, 4 => 0x11324c848121f138030c1f0363d0280d7e0011b81be066e064ea1d3eb7c0c0102854460b24930107c2bae0049501bc4a007680a01c476db75b6eb00314202365b408a0364b243a0d
  | 6, 5 => 0x6ea9836eb031183c4b259803c5d2900c20d440a64bc0b493544a16650042a2411990106679a01b003018c4000c240b4feb3269907e0b2783d76460c981e4172e91cd4dc3000c102d
  | 6, 6 => 0x1015524600c01800037006c4891001f04a03032541a743206598cf2a830aaad03329ba950d92c2c4f1500c00220580c0e081230478e470304301d2eb59065e0700d32225e0153249
  | 6, 7 => 0x160045e25030b44aab0799800b552864cca51b05ce21c2580c36030b0a84c630388866485d809700767924cc4629ab426031918cc407038c8105a039b13c4901118449c1305db074
  | 6, 8 => 0xe1d0485532099940f3d0881c9e0d02c42056c86c30310eb047807703280a02149984c8303a6410870b0600c916ea99b017330904a082e92c48170a00d3c6236818c83f651b1be9e
  | 6, 9 => 0x75290d0260d2e8025e078213e101285db849279484c313892cc8e76e180922415b713c0f028159419491902e48278202e4f67061784666b38bc1b49245721e0082c4853111800e5e
  | 6, 10 => 0x119813c9e0bb808a2d0b9d8746b1f80c10c96c17464bb4f9f002c82f12d10d81281ccc3c01b24b0663c17008520c8b13c0a2f05c46105aa944c66259c498031b0908c66228040a22
  | 6, 11 => 0x22065bccd0180da264028580e9e0da709e0157b3844762901d9a2405821926808028b42d131800c236d8a80c520b324a4076190078f73c8982e1703b64545d0b12c1e030008c3666
  | 6, 12 => 0x4f874f8232f1d0aa10119247e0e0d979bc17001c51c055f01c5408009918c193e03c4607120209091331a0e40d038b508274fb742e201e80db8242401daa1c320340c23000183edc
  | 6, 13 => 0x285d2ece11aa09e815fad4065d0e0809e2303054e27f593643c033014836260098000480b0783a554a1797c001888c06225a911de60003a4364b65a4896221716048584c8704c44
  | 6, 14 => 0x1838440500094864b4700406660389836222300df0a20601c722d61250ba8b3a250aa1760020c44839170463b22034cc6c4689490e41100c0a260398096231e3251222710640ee4
  | 6, 15 => 0x334c3060278983a82049fc0652151814a522f31854600088dbc2c118ec20186109406b90ba0c88b92781d96122ea98d0582780cfe6c02a780ccd1483c54b97683cba081d87806c9
  | 6, 16 => 0x302f49e03618b44a25129c4384b69191449b079c4169412ac020b81a0840e1813190d8690da50829e078604c7c3305c16e40b088e25d1118006010380d3c865100c92970801c484f
  | 6, 17 => 0x293703a8e01184d844323458e405a040920003874ba525e88c8c25372391c5b0f0000601088b43cb913098685e292b04a237800c2c6c36174ea591203c064b4f17492dd003643cb7
  | 6, 18 => 0xc010c89e0391c146012b0c8c100185c0e043c8191ed65f12c0e5e4d93d3a7605871ba032301c06495b120c87c6604054743e80c0655389540a241d85ce8181205cf800038981a23
  | 6, 19 => 0x292dc0e970e80006520cb1c0c031033db860331b05a1500a7574c00d9908c2a0ba78141e7a8f0384601818ae605215c0e230e9785abb76058a075122fc9ee50180c4e48079b00648
  | 6, 20 => 0x76e17806100298cc874078acd455602b8324949b7476554f06c9e552409006230316844df1285d60b94f1d01a4d01955d804
  | 7, 0 => 0x2894742201858823f128d840010d0f4161a058100e121f86406221b03c5619030f41a2b0585044191d01c160f0185874111f8882432068502c3a180747e0b0a00c401d008681e07
  | 7, 1 => 0x782c242b038344405180f43207018507a0f0902c6016078942c12190880636190944a41078946c16078881604038ac0e191f8880e05190c0400b1f88056031005860071d0d8021d
  | 7, 2 => 0x1800400141286882220c8142c36110481622028642c3a018a47e070a000060b0381c7a200c868243a090640e1d0b0681e03158f44a040185064160e80c3a0319094160b0081c4403
  | 7, 3 => 0xd03c0204158f41e25018687441110940e250183c16411802c7a0d128c80e360c82c2c1a0c88056030690440060181c823602058282b018141e16058500e0f0b0e81a2007864081d
  | 7, 4 => 0x18640a010a0800e03090044a120180c640f038884a300e80c3222008941e3d0a1044a031b01c060d0e81c440d0b00c24030281c443a1f80c6406020800619158fc7422100582c25
  | 7, 5 => 0x780c16411e8946c0b0b0c01e41028482c161b0940c22180000e3a0901c3232058041e2b0d0643412078340619110fc0a320782c560b0c8241630110880a19110040c3f0d074403f
  | 7, 6 => 0x1e191d058343f0183c44031e81c1622020fc7a25180801616038148216018f4060d1b05064270e8744a030a0500604018c82c41078644419128ac0e22
  | 8, 0 => 0x28140201048140201028140a01028040205008040205
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_171 roots_171 6 s ws hint
  | 1 => checkCutEntry dom_351 roots_351 8 s ws hint
  | 2 => checkCutEntry dom_410 roots_410 4 s ws hint
  | 3 => checkCutEntry dom_475 roots_475 6 s ws hint
  | 4 => checkCutEntry dom_519 roots_519 7 s ws hint
  | 5 => checkCutEntry dom_559 roots_559 8 s ws hint
  | 6 => checkCutEntry dom_574 roots_574 5 s ws hint
  | 7 => checkCutEntry dom_595 roots_595 6 s ws hint
  | 8 => checkCutEntry dom_603 roots_603 4 s ws hint
  | 9 => checkCutEntry dom_618 roots_618 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_619 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_171 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_351 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_410 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_475 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_519 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_559 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_574 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_595 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_603 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_618 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_619 goalM u ys) : RunD dom_619 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_619 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 290 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 290 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120))) (range_split (range_split z6_144 (range_split z6_168 z6_192)) (range_split (range_split z6_216 z6_240) (range_split z6_264 z6_288))))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 106 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 106 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 (range_split z7_72 z7_96)))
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
def RootG (s : Nat) := ((roots_619.map (· &&& dom_619)).sublists.all
  (rootCheck dom_619 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_619 roots_619 goal_619 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_619

theorem low_619 : Lower dom_619 roots_619 goal_619 10 := S_619.noCircuit

def dom_620 : Nat := 0xffffffffffffffff
def goal_620 : Nat := 0x22aaf3c0f3c0f3c0
def roots_620 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_620 : Lower dom_620 roots_620 goal_620 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 17, 49)] (by decide +kernel) (by decide +kernel) low_619

def target (x : Fin 6 → Bool) : Bool := (2498076953379140544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [11, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_620.testBit r.val = true →
    roots_620.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_620.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_620, Avail mask256 roots_620 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_620 hfan 0 roots_620 roots_620 rfl hsup0
  set out := (execN C.gates roots_620).getD C.output 0
  have hout : out &&& dom_620 = goal_620 &&& dom_620 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_620.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_620 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_620 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_620).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_620)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_620).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_620 &&& mask256 = dom_620 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_620 = goal_620 &&& dom_620 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_620, hd63, hout]
  have hncT : ¬ IsConst dom_620 goal_620 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_620 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_620 roots_620 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_620, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_620 roots_620 0 roots_620 from rfl) hwsD
  have hL := low_620 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126732__k11_aux

theorem PEqualNP.Outside.V_meta_126732__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2498076953379140544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2498076953379140544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126732__k11_aux.upper, PEqualNP.Outside.V_meta_126732__k11_aux.lower⟩
