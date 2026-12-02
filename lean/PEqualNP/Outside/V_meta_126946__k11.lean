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
namespace PEqualNP.Outside.V_meta_126946__k11_aux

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
def goal_12 : Nat := 0x101000101000000
def roots_12 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_12
def pairsG : List (Nat × Nat) := [(0, 32), (16, 48), (8, 24), (40, 56), (16, 24), (40, 32), (0, 24), (8, 56), (16, 56), (0, 48), (40, 48), (40, 24), (16, 32), (8, 32), (0, 56), (8, 48)]
def r1sG : List Nat := [0x0, 0x10, 0x8, 0x28, 0x10, 0x28, 0x0, 0x8, 0x10, 0x0, 0x28, 0x28, 0x10, 0x8, 0x0, 0x8]
def r2sG : List Nat := [0x20, 0x30, 0x18, 0x38, 0x18, 0x20, 0x18, 0x38, 0x38, 0x30, 0x30, 0x18, 0x20, 0x20, 0x38, 0x30]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x282828202020]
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
  | 0 => 0xc281112acac5353
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf7abcfde49dcb623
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

def dom_22 : Nat := 0x1010101010101010
def goal_22 : Nat := 0x1010001010000000
def roots_22 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_22
def pairsG : List (Nat × Nat) := [(44, 60), (12, 28), (20, 28), (4, 36), (20, 52), (44, 36), (12, 60), (20, 60), (4, 28), (4, 52), (20, 36), (44, 28), (12, 36), (44, 52), (4, 60), (12, 52)]
def r1sG : List Nat := [0x2c, 0xc, 0x14, 0x4, 0x14, 0x2c, 0xc, 0x14, 0x4, 0x4, 0x14, 0x2c, 0xc, 0x2c, 0x4, 0xc]
def r2sG : List Nat := [0x3c, 0x1c, 0x1c, 0x24, 0x34, 0x24, 0x3c, 0x3c, 0x1c, 0x34, 0x24, 0x1c, 0x24, 0x34, 0x3c, 0x34]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c242424]
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7e996a5a7e2c93af
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808000000004040000040400002000200020002000010001000100010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x28210494b863479c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf6f9ebd749c7b638
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_22.map (· &&& dom_22)).sublists.all
  (rootCheck dom_22 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_22 roots_22 goal_22 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

def dom_31 : Nat := 0x1111111111111111
def goal_31 : Nat := 0x1111001111000000
def roots_31 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_31
def pairsG : List (Nat × Nat) := [(44, 60), (0, 32), (16, 48), (12, 28), (20, 28), (4, 36), (8, 24), (40, 56), (16, 24), (20, 52), (44, 36), (40, 32), (0, 36), (12, 60), (20, 60), (4, 28), (0, 24), (16, 52), (8, 56), (40, 60), (16, 56), (0, 48), (8, 28), (16, 28), (4, 52), (12, 24), (44, 56), (20, 24), (4, 32), (20, 36), (40, 48), (44, 28), (12, 36), (40, 24), (44, 52), (16, 32), (8, 32), (20, 48), (40, 36), (44, 32), (4, 60), (0, 28), (0, 56), (0, 52), (8, 60), (16, 60), (12, 56), (20, 56), (4, 24), (8, 48), (40, 52), (4, 48), (12, 52), (40, 28), (16, 36), (8, 36), (44, 24), (20, 32), (12, 32), (44, 48), (0, 60), (4, 56), (8, 52), (12, 48)]
def r1sG : List Nat := [0x2c, 0x0, 0x10, 0xc, 0x14, 0x4, 0x8, 0x28, 0x10, 0x14, 0x2c, 0x28, 0x0, 0xc, 0x14, 0x4, 0x0, 0x10, 0x8, 0x28, 0x10, 0x0, 0x8, 0x10, 0x4, 0xc, 0x2c, 0x14, 0x4, 0x14, 0x28, 0x2c, 0xc, 0x28, 0x2c, 0x10, 0x8, 0x14, 0x28, 0x2c, 0x4, 0x0, 0x0, 0x0, 0x8, 0x10, 0xc, 0x14, 0x4, 0x8, 0x28, 0x4, 0xc, 0x28, 0x10, 0x8, 0x2c, 0x14, 0xc, 0x2c, 0x0, 0x4, 0x8, 0xc]
def r2sG : List Nat := [0x3c, 0x20, 0x30, 0x1c, 0x1c, 0x24, 0x18, 0x38, 0x18, 0x34, 0x24, 0x20, 0x24, 0x3c, 0x3c, 0x1c, 0x18, 0x34, 0x38, 0x3c, 0x38, 0x30, 0x1c, 0x1c, 0x34, 0x18, 0x38, 0x18, 0x20, 0x24, 0x30, 0x1c, 0x24, 0x18, 0x34, 0x20, 0x20, 0x30, 0x24, 0x20, 0x3c, 0x1c, 0x38, 0x34, 0x3c, 0x3c, 0x38, 0x38, 0x18, 0x30, 0x34, 0x30, 0x34, 0x1c, 0x24, 0x24, 0x18, 0x20, 0x20, 0x30, 0x3c, 0x38, 0x34, 0x30]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x282828202020, 0x2c2c2c202020, 0x2c2c2c242424]
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4277bd6
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4444444400000002222000022220000011001100110011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x92400c6c4080c810240a028289243143249af2839b3d336
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfedefdfd753e7ea7f93fff26cfffe3ddcede08fd71221e26
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
  | 3, 0 => 0x3cf594ee
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_12 roots_12 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_32 : Nat := 0x5555555555555555
def goal_32 : Nat := 0x5555445555444444
def roots_32 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_32 : Lower dom_32 roots_32 goal_32 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 0, 2)] (by decide +kernel) (by decide +kernel) low_31

def dom_100 : Nat := 0x202020202020202
def goal_100 : Nat := 0x202000202000000
def roots_100 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_100
def pairsG : List (Nat × Nat) := [(1, 33), (41, 57), (9, 25), (17, 25), (17, 49), (41, 33), (1, 25), (9, 57), (17, 57), (1, 49), (41, 49), (9, 33), (17, 33), (41, 25), (1, 57), (9, 49)]
def r1sG : List Nat := [0x1, 0x29, 0x9, 0x11, 0x11, 0x29, 0x1, 0x9, 0x11, 0x1, 0x29, 0x9, 0x11, 0x29, 0x1, 0x9]
def r2sG : List Nat := [0x21, 0x39, 0x19, 0x19, 0x31, 0x21, 0x19, 0x39, 0x39, 0x31, 0x31, 0x21, 0x21, 0x19, 0x39, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x292929212121]
def goalM : Nat := goal_100 &&& dom_100
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9d5d613c2f7e6ed
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808000000020200000202000080008000800080002000200020002
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x24221118aca65359
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdfb3e7de61ce9e31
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_100 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_100 goalM u ys) : RunD dom_100 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_100 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_100.map (· &&& dom_100)).sublists.all
  (rootCheck dom_100 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_100 roots_100 goal_100 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_100

theorem low_100 : Lower dom_100 roots_100 goal_100 4 := S_100.noCircuit

def dom_116 : Nat := 0x2020202020202020
def goal_116 : Nat := 0x20202000002000
def roots_116 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_116
def pairsG : List (Nat × Nat) := [(21, 53), (5, 13), (5, 37), (29, 13), (61, 45), (61, 53), (5, 53), (5, 45), (29, 53), (21, 13), (29, 45), (21, 37), (61, 37), (61, 13), (21, 45), (29, 37)]
def r1sG : List Nat := [0x15, 0x5, 0x5, 0x1d, 0x3d, 0x3d, 0x5, 0x5, 0x1d, 0x15, 0x1d, 0x15, 0x3d, 0x3d, 0x15, 0x1d]
def r2sG : List Nat := [0x35, 0xd, 0x25, 0xd, 0x2d, 0x35, 0x35, 0x2d, 0x35, 0xd, 0x2d, 0x25, 0x25, 0xd, 0x2d, 0x25]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d0d0d0d, 0x3d3d3d0d0d0d, 0x3d3d3d252525]
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaeb86e374705975e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80808080000000020200000202000008000800080008000020002000200020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030ff39b5384ac7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xddf50161669a9965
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_116.map (· &&& dom_116)).sublists.all
  (rootCheck dom_116 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_116 roots_116 goal_116 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 4 := S_116.noCircuit

def dom_124 : Nat := 0x22002200
def goal_124 : Nat := 0x2002000
def roots_124 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_124
def pairsG : List (Nat × Nat) := [(9, 25), (9, 13), (29, 25), (29, 13)]
def r1sG : List Nat := [0x9, 0x9, 0x1d, 0x1d]
def r2sG : List Nat := [0x19, 0xd, 0x19, 0xd]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1d1d1d0d0d0d, 0x1d1d1d191919]
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x94eb46ac72ec9e8d6528a801
  | 3, 0 => 0x9c08be6f72ec9e8d6528a801
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0x383388d2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880000020002000080008000002200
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_124.map (· &&& dom_124)).sublists.all
  (rootCheck dom_124 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_124 roots_124 goal_124 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 4 := S_124.noCircuit

def dom_127 : Nat := 0x2200220000000000
def goal_127 : Nat := 0x200200000000000
def roots_127 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_127
def pairsG : List (Nat × Nat) := [(41, 57), (41, 45), (61, 45), (61, 57)]
def r1sG : List Nat := [0x29, 0x29, 0x3d, 0x3d]
def r2sG : List Nat := [0x39, 0x2d, 0x2d, 0x39]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3d3d3d2d2d2d, 0x3d3d3d393939]
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x96e29cf9213de00e1252d03d
  | 3, 0 => 0x96e29cf97b496ba31252d03d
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
  | 0 => 0x88000000000000020002000000000000800080000000000000220000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_127.map (· &&& dom_127)).sublists.all
  (rootCheck dom_127 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_127 roots_127 goal_127 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 4 := S_127.noCircuit

def dom_128 : Nat := 0x2200220022002200
def goal_128 : Nat := 0x200200002002000
def roots_128 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_128
def pairsG : List (Nat × Nat) := [(41, 57), (9, 25), (9, 13), (41, 45), (29, 25), (29, 13), (61, 45), (61, 57), (9, 45), (9, 57), (41, 13), (29, 57), (41, 25), (29, 45), (61, 13), (61, 25)]
def r1sG : List Nat := [0x29, 0x9, 0x9, 0x29, 0x1d, 0x1d, 0x3d, 0x3d, 0x9, 0x9, 0x29, 0x1d, 0x29, 0x1d, 0x3d, 0x3d]
def r2sG : List Nat := [0x39, 0x19, 0xd, 0x2d, 0x19, 0xd, 0x2d, 0x39, 0x2d, 0x39, 0xd, 0x39, 0x19, 0x2d, 0xd, 0x19]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d0d0d0d, 0x3d3d3d0d0d0d, 0x1d1d1d191919]
def goalM : Nat := goal_128 &&& dom_128
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x35d6e7ad
  | 3, 0 => 0xdd215f6cb95b99ac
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
  | 0 => 0x88000000880000020002000200020000800080008000800000220000002200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe8f0e8f0170f170f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9a93656c9a93656c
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
  | 2, 0 => 0xa4db8d98
  | 3, 0 => 0xa4db8d983a7ba49c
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
  | 0 => checkCutEntry dom_124 roots_124 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_128 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_128 == dom_128) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_128 goalM u ys) : RunD dom_128 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_128 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_128.map (· &&& dom_128)).sublists.all
  (rootCheck dom_128 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_128 roots_128 goal_128 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_128

theorem low_128 : Lower dom_128 roots_128 goal_128 4 := S_128.noCircuit

def dom_134 : Nat := 0x222200002222
def goal_134 : Nat := 0x202200002000
def roots_134 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_134
def pairsG : List (Nat × Nat) := [(1, 33), (5, 13), (5, 37), (9, 13), (41, 45), (41, 33), (9, 45), (1, 37), (5, 45), (1, 13), (41, 13), (9, 33), (5, 33), (41, 37), (1, 45), (9, 37)]
def r1sG : List Nat := [0x1, 0x5, 0x5, 0x9, 0x29, 0x29, 0x9, 0x1, 0x5, 0x1, 0x29, 0x9, 0x5, 0x29, 0x1, 0x9]
def r2sG : List Nat := [0x21, 0xd, 0x25, 0xd, 0x2d, 0x21, 0x2d, 0x25, 0x2d, 0xd, 0xd, 0x21, 0x21, 0x25, 0x2d, 0x25]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x292929212121]
def goalM : Nat := goal_134 &&& dom_134
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe244b03d5814e13e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000000022000000220080800000808020200000202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2430ac781106eef9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf9f5475ae7de1821
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_134 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_134 goalM u ys) : RunD dom_134 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_134 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_134.map (· &&& dom_134)).sublists.all
  (rootCheck dom_134 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_134 roots_134 goal_134 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_134

theorem low_134 : Lower dom_134 roots_134 goal_134 4 := S_134.noCircuit

def dom_142 : Nat := 0x2222000022220000
def goal_142 : Nat := 0x222000002000000
def roots_142 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_142
def pairsG : List (Nat × Nat) := [(21, 53), (17, 25), (17, 49), (29, 25), (61, 53), (61, 57), (17, 57), (17, 53), (21, 25), (29, 57), (29, 53), (21, 49), (61, 49), (61, 25), (21, 57), (29, 49)]
def r1sG : List Nat := [0x15, 0x11, 0x11, 0x1d, 0x3d, 0x3d, 0x11, 0x11, 0x15, 0x1d, 0x1d, 0x15, 0x3d, 0x3d, 0x15, 0x1d]
def r2sG : List Nat := [0x35, 0x19, 0x31, 0x19, 0x35, 0x39, 0x39, 0x35, 0x19, 0x39, 0x35, 0x31, 0x31, 0x19, 0x39, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d191919, 0x3d3d3d191919, 0x3d3d3d313131]
def goalM : Nat := goal_142 &&& dom_142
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
  | 0 => 0x3030b638ff3900c6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdef5636a0491fb6e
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_142 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_142 goalM u ys) : RunD dom_142 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_142 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_142.map (· &&& dom_142)).sublists.all
  (rootCheck dom_142 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_142 roots_142 goal_142 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_142

theorem low_142 : Lower dom_142 roots_142 goal_142 4 := S_142.noCircuit

def dom_146 : Nat := 0x22222222
def goal_146 : Nat := 0x2002000
def roots_146 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_146 : Lower dom_146 roots_146 goal_146 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200, 5, 13)] (by decide +kernel) (by decide +kernel) low_124

def dom_150 : Nat := 0x2222222200000000
def goal_150 : Nat := 0x222202200000000
def roots_150 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_150 : Lower dom_150 roots_150 goal_150 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220000000000, 33, 41)] (by decide +kernel) (by decide +kernel) low_127

def dom_151 : Nat := 0x2222222200000000
def goal_151 : Nat := 0x222202200000000
def roots_151 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_151
def pairsG : List (Nat × Nat) := [(41, 57), (41, 45), (61, 45), (41, 33), (61, 53), (61, 57), (41, 49), (41, 37), (61, 37), (61, 49), (41, 53), (61, 33)]
def r1sG : List Nat := [0x29, 0x29, 0x3d, 0x29, 0x3d, 0x3d, 0x29, 0x29, 0x3d, 0x3d, 0x29, 0x3d]
def r2sG : List Nat := [0x39, 0x2d, 0x2d, 0x21, 0x35, 0x39, 0x31, 0x25, 0x25, 0x31, 0x35, 0x21]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x292929212121, 0x3d3d3d212121, 0x3d3d3d252525]
def goalM : Nat := goal_151 &&& dom_151
def NN : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf4e82b78ee61aa6d
  | 4, 0 => 0xc060f8615cf80605461e81b50a0e1b74
  | 5, 0 => 0x539bb2d1
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3447083
  | 4, 0 => 0xd6341183b1a4b184
  | 5, 0 => 0x1633
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2222202000000000888800000000000220022000000000080808080000000020200000000000000808080800000000000222200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb34b34fffb34b344cb4cb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7f7671027596410a6998e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 7 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 0 = true)
def wireS (i : Nat) := if i < 7 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 7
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
def CN : Nat → Nat
  | 3 => 4
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x7f8d3dd779fe813a63e8db6f539bb2d1
  | 4, 0 => 0xf02c9f3f86649e268187b4645a8c883b539bb2d10f7c38c8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xbd
  | 4, 0 => 0x4
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_127 roots_127 4 s ws hint
  | 1 => checkCutEntry dom_150 roots_150 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_151 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_127 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_150 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_151 == dom_151) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_151 goalM u ys) : RunD dom_151 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_151 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
def RootG (s : Nat) := ((roots_151.map (· &&& dom_151)).sublists.all
  (rootCheck dom_151 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_151 roots_151 goal_151 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_151

theorem low_151 : Lower dom_151 roots_151 goal_151 6 := S_151.noCircuit

def dom_152 : Nat := 0x2222222222222222
def goal_152 : Nat := 0x222202202002000
def roots_152 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_152 : Lower dom_152 roots_152 goal_152 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_151

def dom_153 : Nat := 0x2222222222222222
def goal_153 : Nat := 0x222202202002000
def roots_153 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_153
def pairsG : List (Nat × Nat) := [(1, 33), (21, 53), (41, 57), (5, 13), (9, 25), (17, 25), (5, 37), (17, 49), (9, 13), (41, 45), (29, 25), (29, 13), (61, 45), (41, 33), (61, 53), (61, 57), (9, 45), (1, 37), (5, 53), (1, 25), (5, 45), (9, 57), (17, 57), (17, 53), (1, 49), (1, 13), (41, 13), (21, 25), (41, 49), (29, 57), (9, 33), (29, 53), (17, 33), (21, 49), (41, 25), (21, 13), (29, 45), (21, 37), (5, 33), (41, 37), (61, 37), (61, 13), (61, 49), (61, 25), (1, 45), (1, 57), (1, 53), (5, 25), (9, 37), (17, 37), (21, 57), (41, 53), (5, 49), (21, 45), (17, 13), (9, 49), (29, 49), (29, 37), (21, 33), (61, 33), (17, 45), (5, 57), (9, 53), (29, 33)]
def r1sG : List Nat := [0x1, 0x15, 0x29, 0x5, 0x9, 0x11, 0x5, 0x11, 0x9, 0x29, 0x1d, 0x1d, 0x3d, 0x29, 0x3d, 0x3d, 0x9, 0x1, 0x5, 0x1, 0x5, 0x9, 0x11, 0x11, 0x1, 0x1, 0x29, 0x15, 0x29, 0x1d, 0x9, 0x1d, 0x11, 0x15, 0x29, 0x15, 0x1d, 0x15, 0x5, 0x29, 0x3d, 0x3d, 0x3d, 0x3d, 0x1, 0x1, 0x1, 0x5, 0x9, 0x11, 0x15, 0x29, 0x5, 0x15, 0x11, 0x9, 0x1d, 0x1d, 0x15, 0x3d, 0x11, 0x5, 0x9, 0x1d]
def r2sG : List Nat := [0x21, 0x35, 0x39, 0xd, 0x19, 0x19, 0x25, 0x31, 0xd, 0x2d, 0x19, 0xd, 0x2d, 0x21, 0x35, 0x39, 0x2d, 0x25, 0x35, 0x19, 0x2d, 0x39, 0x39, 0x35, 0x31, 0xd, 0xd, 0x19, 0x31, 0x39, 0x21, 0x35, 0x21, 0x31, 0x19, 0xd, 0x2d, 0x25, 0x21, 0x25, 0x25, 0xd, 0x31, 0x19, 0x2d, 0x39, 0x35, 0x19, 0x25, 0x25, 0x39, 0x35, 0x31, 0x2d, 0xd, 0x31, 0x31, 0x25, 0x21, 0x21, 0x2d, 0x39, 0x35, 0x21]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x1d1d1d0d0d0d, 0x3d3d3d0d0d0d, 0x1d1d1d191919]
def goalM : Nat := goal_153 &&& dom_153
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | 4 => 37
  | 5 => 53
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x38709a94
  | 3, 0 => 0xc86f1d06
  | 4, 0 => 0xdf11227bda3e0b04d5d72938c8d23be4c215a996b78f583bb6970b7db0d2c5eda90af99d9db9ab499ba2ed6b86228a1d857ec2bf82356e2a7e19edb57c4f1e856ae3847567c712a95ed9cffa59dfef8056b5875e48dec7514394026f3a1c5981347cd6dc2fae964d2de2cd6126ff256d235ae9291370457e130365870c1c3fe20bfec84707bf07b201f974bb01c081de00a6eefb
  | 5, 0 => 0xf3c347ccf2a85854db8a3325d2576a9ccc7d3c7cada15b88ab21b77ba90af99da63f5c498a72c6c089cadbe287e494e87e127cd87372ae6e70c527c9701b570e6c2d7ad068a4772d6705c71a5b1baf375aea972758d3d94953f2a3f753a5bd1e5327c6b7532170f041e4e30e41d73ef23f25b10a36efd42f2de2cd612cea80a32562354324b3292724338819217ce91d1f662b3f1f5e0c3a18d72c961805402f17044b0015ee82511565e45e130365871037c8330f0a91170c5c812a084353e005e9eeb805c16757052f16ec02350ee601dd2b89
  | 6, 0 => 0xf76e4864ea74d876d13068319e63ba569b3ba8839b0c62f67e96c9066a16bcf258f082f458d3d949177ca23c001e5108
  | 7, 0 => 0x1565e45e
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x2c12
  | 3, 0 => 0x293013
  | 4, 0 => 0xa183814a581c346070c04a5f5474958284495f1c54958501494f143495a6074958281495820349634054958503495f30549581c1460e0404
  | 4, 1 => 0x947143495830349601c549583814a4e0c1402938139d854747c71404958386494e141469828049585904612081494e143499828149622454
  | 4, 2 => 0x7d44c549921414958301494a14349602854
  | 5, 0 => 0x95848f0d6571855256120c1016585f60a501848101257d848d502560a05257d2285596361549656d854a59582870d657de60759617d81d40998481495f60e0d656121415
  | 5, 1 => 0x257d81d25617481595f28715657d854a50257d415257d85475958552394095f28540258d8410095f1c540257d831256d8283502569829257d44855a584830540a584814
  | 5, 2 => 0x95f60a156560e0c1502560e05257d2385595f6d81d40958383495d612054095f61449637d2154095854e49594850d657d8283595d6120d4095f611402555215257d81c35
  | 5, 3 => 0x9582834658483016589f607595f61649657d24055
  | 6, 0 => 0x95f612414095f485495f61239658df61259647d84965658483595f60a1d4095f60a495f612154095f607495f6120d4095f60e4
  | 7, 0 => 0x95f6124
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80008080800080820002000200020008000000080000000222022202220222088808880800080020202020202020208080000080800002000202020002020800080008000800022222200222222008800880088008802022220020222200008888000088880002200222222220000880000008800000000022222222
  | 1 => 0x88880000888800022220000000000008880888088808882220202022202020880888088808880a202000022020000880088888800888a2002200220022008800880000000002200200022002000880000008800000202220222022202280888088000000020202020202020208080800080808002020000020200000
  | 2 => 0x88888888880088022222222200020008888888808000802222222200002200888888880000000222222002222220088888080888880822220202222202028888080088880802222002222220022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xab108f50a014dc488b000f10a000dc008b000f10a000dc0074fff0ef5fff23ff408900845421231450cb708557eb23b51042000100c000a040897084572b2315408900845421231474fff0ef5fff23ff3476f06b0bde00eb64bdf0ee5f3f235f6099f0c4573f235df7fff0ffffff2fff4089008454212314f7f7f07bebff0dfb
  | 1 => 0x9f660f3ba8c0dca208000f000000d000efbd8ffefc35ff5eaf348f7aa814dc4adbcb7f95f7ebffb59b420f11a0c0dca0eb99ffd4f73fff5dcb890f94f421ff1408080f841400f2048b000f10a000dc008b000f10a000dc00bf76ff7babdedceb08000f000000d000af348f7aa814dc4a8f240f3aa800dc028f240f3aa800dc02
  | 2 => 0xcb890f94f421ff148b080f94b400fe0448890f845421f31448890f845421f31408080f841400f204dfef0fbffce1ffb6bf768f7ba8d4dceadfef7fbfffebffb7dfef0fbffce1ffb6bf76ff7babdedceb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x126313b806131b481060121806111b080000000000000000ef9fede7f9eee4f7ef9fede7f9eee4f7ad94ac477968a4b52194ac06396884b4ac04a8456868a4352004a80428688434dffb57fbd7977bcbcf9b45e3d18660c3de6b53f9c6977b4b9e6313f946133b4910609a1c0e191f381060121806111b0800408a0c0e080d38
  | 1 => 0x619cec06b9ecc4b6619c6402b1e4c086726ffbbcaeffdf7e726ffbbcaeffdf7ebdf4be5f7f79bfbd2194ac06396884b4be67bbfd6e7bbf7d3064ba1c2e799f3c30243010207192043064ba1c2e799f3c2004a80428688434dffb57fbd7977bcbdfbb55f3d19772c3526b53b886975b4a5068521886955b0a4008400080844002
  | 2 => 0xffffffffffffffffffff77fbf7f7fbcfffbffdf7f9fff6f7ffff77fbf7f7fbcfffbf75f3f1f7f2c771fcfe1ebffddfbe73ffffbebfffdffeed9cec47f9ece4b7619cec06b9ecc4b6ef9fede7f9eee4f7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6102000000510600000041070000004106000000210700000021060000002105000000210200000000070000000006000000000500000000040000000003000000000200000000010000000000
  | 1 => 0x28062060002804207000280420600028022060002408206000180220600010062060000048106000000a107000000a106000000a10500000091060000008106000000610700000061060000006105
  | 2 => 0x91018043065002804306500084830600230052060014002207001300a2060013002206001200420600120022060004804207000440620700038042060003406206
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 3 => 4
  | 4 => 82
  | 5 => 121
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xac6b24129f2d60dc9ba2ed6b75a63d62
  | 4, 0 => 0x97656dc696c1a668941bdf99941bda5492446dab8ef66bad8e8bc98d8dfe1eef8ca2006c89cadbe285c6c77384867601830e49947f6662c57e48adc57e127cd8750112d46d05ca1c6beea3516bd8e4f86a16bcf25eb40ba85e265aa758d3d949581d3dac54e7702954d6e618532170f04eabced04b5f3d2a4a58329b4886f4ee45d41be145483d423ee63cec3c14bb323bd131ff3aba56eb3a9fd1c537b0fdd2325989112df1d3562cea80a32cc93a7e299ea99625e088d322f7f7ae22f09eb01f662b3f1980938b19804ec0169531f615ee82511565e45e1496783b145041db12eb3c31111699e10a1e97e90a022e63099955d305b6b218052f16ec001e5108
  | 4, 1 => 0xea74d876df261b24d611697cd5ae7236d1d8c615c8611d27c49f6a37bafded49b86d6a38b2803eafac9cc60cabddc778aabd664ea939b9ada0394f569803727b97f6d60497e9944f
  | 5, 0 => 0x4c4ce5274c2884a74c1f20f84b8876c24a45e8cf49d7623c486c8397482ecfb3448e491e43a8ef9e435ce8e44351e5f14210cdd441e4e30e41ba0bff400b8a9f3e9e29f53e8c85703b16a0303817de433693e1b134b2863c3244067d2e0a529b2a97448129e5f0722997d53128cc5d8f28984af1281045302720923226be9705263491ae25e140c524e8335d1ff0b7d41fe1505f1f5e0c3a1f20a2031bacd2231afe456e177ca23c17556748172cd26115d107ca1565e45e11919068115fd81c1103d76610c00fee0fe734840f2a43050e40962a0e1ade190dddbe5a0c65e7b80be27f440801eb5807e8b34207c55e600745d4ca0308014c00260d84001e5108
  | 5, 1 => 0xff7758a2fc200142f5ffafb4e08f52dadd147b97c1b2b250c19d1b6ec140458cba042140b7b50f24b1f6d0ccb08c7852aee511d5aa576eada8f66675a83055d59f7ebd879b0c62f69a6c9ac898137faf978aede596f2417d964f39a495aaeaad929288ec8b766157899af7ac8705c4e483793de282fb0fa5822b29ee808e0b458014ef7a7e96c90678904088786c352174c4f5967282fb70710435e5704a9c9b6f18979a697d915868151f2562f16ebe629d069f61caa29a6131ef545d65a90558f082f45881e6b057ba46665488e1195367f0bd5327c6b751ae8b154f9ec3144f0a3dc2
  | 6, 0 => 0xd3e7725dca6fc96fab05fb629d740758767982aa6d01d9bc264b6abc1565e45e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x22baec
  | 4, 0 => 0x91a0080886e105e2210912226489902c39e808072201c0d50845829207019048d9758a679eaa419c71821033c11a59cd
  | 4, 1 => 0x4a00a096501f06708180969b225
  | 5, 0 => 0x960110e704e60258c44100e10260039630c58108c28458a54010604429861798a0c76023040c019898a0804c6101580
  | 5, 1 => 0x143d40432821912914461910510c40916110410464555940d105660444c0960032a70cc0124cc141066093
  | 6, 0 => 0x186186186187
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_100 roots_100 4 s ws hint
  | 1 => checkCutEntry dom_116 roots_116 4 s ws hint
  | 2 => checkCutEntry dom_128 roots_128 4 s ws hint
  | 3 => checkCutEntry dom_134 roots_134 4 s ws hint
  | 4 => checkCutEntry dom_142 roots_142 4 s ws hint
  | 5 => checkCutEntry dom_146 roots_146 5 s ws hint
  | 6 => checkCutEntry dom_151 roots_151 6 s ws hint
  | 7 => checkCutEntry dom_152 roots_152 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_153 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_100 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_128 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_134 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_142 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_146 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_151 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_152 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_153 == dom_153) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_153 goalM u ys) : RunD dom_153 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_153 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 53 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 53 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
def RootG (s : Nat) := ((roots_153.map (· &&& dom_153)).sublists.all
  (rootCheck dom_153 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_153 roots_153 goal_153 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_153

theorem low_153 : Lower dom_153 roots_153 goal_153 8 := S_153.noCircuit

def dom_154 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_154 : Nat := 0xa2a282a0a082808
def roots_154 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_154 : Lower dom_154 roots_154 goal_154 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 1, 3)] (by decide +kernel) (by decide +kernel) low_153

def dom_245 : Nat := 0xaa000000aa
def goal_245 : Nat := 0x2a00000008
def roots_245 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_245
def pairsG : List (Nat × Nat) := [(1, 33), (5, 37), (1, 3), (7, 3), (39, 35), (39, 37), (1, 37), (1, 35), (7, 35), (5, 3), (5, 33), (7, 37), (39, 3), (39, 33), (5, 35), (7, 33)]
def r1sG : List Nat := [0x1, 0x5, 0x1, 0x7, 0x27, 0x27, 0x1, 0x1, 0x7, 0x5, 0x5, 0x7, 0x27, 0x27, 0x5, 0x7]
def r2sG : List Nat := [0x21, 0x25, 0x3, 0x3, 0x23, 0x25, 0x25, 0x23, 0x23, 0x3, 0x21, 0x25, 0x3, 0x21, 0x23, 0x21]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x70707030303, 0x272727030303, 0x272727212121]
def goalM : Nat := goal_245 &&& dom_245
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb52dbf267062b2d0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000000a0000000a088000000882200000022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3030ff3ab93846c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xedf30862539cac63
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_245 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_245 goalM u ys) : RunD dom_245 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_245 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_245.map (· &&& dom_245)).sublists.all
  (rootCheck dom_245 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_245 roots_245 goal_245 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_245

theorem low_245 : Lower dom_245 roots_245 goal_245 4 := S_245.noCircuit

def dom_258 : Nat := 0xaa00aa00aa00aa
def goal_258 : Nat := 0x2a002a00080008
def roots_258 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_258
def pairsG : List (Nat × Nat) := [(17, 19), (1, 33), (21, 53), (5, 37), (1, 3), (17, 49), (55, 53), (7, 3), (39, 35), (39, 37), (23, 19), (55, 51), (1, 37), (1, 19), (17, 51), (5, 53), (17, 53), (1, 35), (1, 49), (23, 53), (7, 35), (5, 3), (17, 33), (21, 49), (39, 53), (23, 51), (17, 3), (21, 19), (21, 37), (5, 33), (7, 19), (39, 51), (7, 37), (39, 3), (55, 49), (23, 3), (55, 35), (55, 19), (55, 37), (39, 33), (1, 51), (1, 53), (7, 53), (17, 37), (5, 35), (5, 49), (7, 51), (5, 19), (17, 35), (21, 51), (23, 35), (21, 3), (23, 49), (39, 49), (7, 33), (39, 19), (21, 33), (23, 37), (55, 3), (55, 33), (5, 51), (7, 49), (21, 35), (23, 33)]
def r1sG : List Nat := [0x11, 0x1, 0x15, 0x5, 0x1, 0x11, 0x37, 0x7, 0x27, 0x27, 0x17, 0x37, 0x1, 0x1, 0x11, 0x5, 0x11, 0x1, 0x1, 0x17, 0x7, 0x5, 0x11, 0x15, 0x27, 0x17, 0x11, 0x15, 0x15, 0x5, 0x7, 0x27, 0x7, 0x27, 0x37, 0x17, 0x37, 0x37, 0x37, 0x27, 0x1, 0x1, 0x7, 0x11, 0x5, 0x5, 0x7, 0x5, 0x11, 0x15, 0x17, 0x15, 0x17, 0x27, 0x7, 0x27, 0x15, 0x17, 0x37, 0x37, 0x5, 0x7, 0x15, 0x17]
def r2sG : List Nat := [0x13, 0x21, 0x35, 0x25, 0x3, 0x31, 0x35, 0x3, 0x23, 0x25, 0x13, 0x33, 0x25, 0x13, 0x33, 0x35, 0x35, 0x23, 0x31, 0x35, 0x23, 0x3, 0x21, 0x31, 0x35, 0x33, 0x3, 0x13, 0x25, 0x21, 0x13, 0x33, 0x25, 0x3, 0x31, 0x3, 0x23, 0x13, 0x25, 0x21, 0x33, 0x35, 0x35, 0x25, 0x23, 0x31, 0x33, 0x13, 0x23, 0x33, 0x23, 0x3, 0x31, 0x31, 0x21, 0x13, 0x21, 0x25, 0x3, 0x21, 0x33, 0x31, 0x23, 0x21]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x70707030303, 0x171717030303, 0x272727030303]
def goalM : Nat := goal_258 &&& dom_258
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x24808d75
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa00000000a000a000a000a022002200220022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xca000f681000b40fffef4fffbb88fcc510bbb003ce7f03f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfb777fd5b3dfdb6e02000e411109924cab702ec531cd926e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
  | 3, 0 => 0xa9348a69
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_245 roots_245 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_258 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_245 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_258 goalM u ys) : RunD dom_258 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_258 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_258.map (· &&& dom_258)).sublists.all
  (rootCheck dom_258 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_258 roots_258 goal_258 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_258

theorem low_258 : Lower dom_258 roots_258 goal_258 4 := S_258.noCircuit

def dom_260 : Nat := 0xaa00aa00aa00aa00
def goal_260 : Nat := 0xa0028000a002800
def roots_260 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_260 : Lower dom_260 roots_260 goal_260 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 9, 11)] (by decide +kernel) (by decide +kernel) low_128

def dom_265 : Nat := 0xaa00
def goal_265 : Nat := 0x2800
def roots_265 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_265
def pairsG : List (Nat × Nat) := [(9, 11), (9, 13), (15, 13), (15, 11)]
def r1sG : List Nat := [0x9, 0x9, 0xf, 0xf]
def r2sG : List Nat := [0xb, 0xd, 0xd, 0xb]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xf0f0f0b0b0b, 0xf0f0f0d0d0d]
def goalM : Nat := goal_265 &&& dom_265
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa7b54d8a8e5f4e3b4ead4518
  | 3, 0 => 0x8e5f4e3b4ead45180cf87be3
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
  | 0 => 0xa000880022000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_265 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_265 == dom_265) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_265 goalM u ys) : RunD dom_265 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_265 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_265.map (· &&& dom_265)).sublists.all
  (rootCheck dom_265 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_265 roots_265 goal_265 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_265

theorem low_265 : Lower dom_265 roots_265 goal_265 4 := S_265.noCircuit

def dom_268 : Nat := 0xaa0000000000
def goal_268 : Nat := 0x280000000000
def roots_268 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_268
def pairsG : List (Nat × Nat) := [(41, 43), (41, 45), (47, 43), (47, 45)]
def r1sG : List Nat := [0x29, 0x29, 0x2f, 0x2f]
def r2sG : List Nat := [0x2b, 0x2d, 0x2b, 0x2d]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2f2f2f2b2b2b, 0x2f2f2f2d2d2d]
def goalM : Nat := goal_268 &&& dom_268
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xbe47cc68a262936462a3c61d
  | 3, 0 => 0xa26293647c43912262a3c61d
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
  | 0 => 0xa000000000008800000000002200000000000a0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_268 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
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
def RootG (s : Nat) := ((roots_268.map (· &&& dom_268)).sublists.all
  (rootCheck dom_268 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_268 roots_268 goal_268 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_268

theorem low_268 : Lower dom_268 roots_268 goal_268 4 := S_268.noCircuit

def dom_269 : Nat := 0xaa000000aa00
def goal_269 : Nat := 0x280000002800
def roots_269 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_269
def pairsG : List (Nat × Nat) := [(9, 11), (41, 43), (9, 13), (41, 45), (47, 43), (15, 13), (15, 11), (47, 45), (9, 45), (9, 43), (41, 13), (15, 43), (41, 11), (15, 45), (47, 13), (47, 11)]
def r1sG : List Nat := [0x9, 0x29, 0x9, 0x29, 0x2f, 0xf, 0xf, 0x2f, 0x9, 0x9, 0x29, 0xf, 0x29, 0xf, 0x2f, 0x2f]
def r2sG : List Nat := [0xb, 0x2b, 0xd, 0x2d, 0x2b, 0xd, 0xb, 0x2d, 0x2d, 0x2b, 0xd, 0x2b, 0xb, 0x2d, 0xd, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xf0f0f0b0b0b, 0x2f2f2f0b0b0b, 0xf0f0f0d0d0d]
def goalM : Nat := goal_269 &&& dom_269
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6e867af7
  | 3, 0 => 0x9f37d9526239a693
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000a0008800000088002200000022000a0000000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe8f0e8f0170f170f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x65ac9a5365ac9a53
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
  | 2, 0 => 0x7de0fdb9
  | 3, 0 => 0x7de0fdb971c6f560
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
  | 0 => checkCutEntry dom_265 roots_265 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_269 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_265 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_269 == dom_269) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_269 goalM u ys) : RunD dom_269 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_269 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_269.map (· &&& dom_269)).sublists.all
  (rootCheck dom_269 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_269 roots_269 goal_269 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_269

theorem low_269 : Lower dom_269 roots_269 goal_269 4 := S_269.noCircuit

def dom_274 : Nat := 0xaa00aa00
def goal_274 : Nat := 0xa002800
def roots_274 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_274 : Lower dom_274 roots_274 goal_274 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800, 9, 11)] (by decide +kernel) (by decide +kernel) low_124

def dom_276 : Nat := 0xaa00aa0000000000
def goal_276 : Nat := 0xa00280000000000
def roots_276 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_276 : Lower dom_276 roots_276 goal_276 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880000000000, 41, 43)] (by decide +kernel) (by decide +kernel) low_127

def dom_282 : Nat := 0xaaaa
def goal_282 : Nat := 0x2808
def roots_282 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_282 : Lower dom_282 roots_282 goal_282 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00, 5, 13)] (by decide +kernel) (by decide +kernel) low_265

def dom_286 : Nat := 0xaaaa00000000
def goal_286 : Nat := 0x282a00000000
def roots_286 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_286 : Lower dom_286 roots_286 goal_286 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa0000000000, 33, 41)] (by decide +kernel) (by decide +kernel) low_268

def dom_287 : Nat := 0xaaaa00000000
def goal_287 : Nat := 0x282a00000000
def roots_287 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_287
def pairsG : List (Nat × Nat) := [(41, 43), (41, 45), (47, 43), (39, 35), (39, 37), (41, 33), (47, 45), (39, 43), (41, 35), (39, 45), (41, 37), (47, 35), (47, 37), (39, 33), (47, 33)]
def r1sG : List Nat := [0x29, 0x29, 0x2f, 0x27, 0x27, 0x29, 0x2f, 0x27, 0x29, 0x27, 0x29, 0x2f, 0x2f, 0x27, 0x2f]
def r2sG : List Nat := [0x2b, 0x2d, 0x2b, 0x23, 0x25, 0x21, 0x2d, 0x2b, 0x23, 0x2d, 0x25, 0x23, 0x25, 0x21, 0x21]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x272727212121, 0x292929212121, 0x2f2f2f212121]
def goalM : Nat := goal_287 &&& dom_287
def NN : Nat → Nat
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9696e366778e337470bc1f41ad493fb1a1dcf72
  | 4, 0 => 0xfb3f6e728c657fd7817ddd20806ee48817832480
  | 5, 0 => 0x6110bbdd
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x98334103640354139213
  | 4, 0 => 0x9643498644094139762496424
  | 5, 0 => 0x9643
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000a8a800000000a2a200000000a0a0000000008a00000000008888000000008080000000002222000000000a0a000000000a0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2eb3fadcffffeb72eb3fadcf5b8148c2918523
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1639fdfece45948042898d0001d9cb4d68085
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
  | 2, 0 => 0xdef84a96
  | 3, 0 => 0xb582cbeda7fac78374fbeb5b74d80ea26110bbdd2db59cfc106bda49
  | 4, 0 => 0x7ab086e26110bbdd5736734e546aed5f4b1c6af54850e506
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x2
  | 3, 0 => 0x33d8
  | 4, 0 => 0x100
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_268 roots_268 4 s ws hint
  | 1 => checkCutEntry dom_286 roots_286 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_287 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_268 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_286 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_287 == dom_287) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_287 goalM u ys) : RunD dom_287 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_287 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_287.map (· &&& dom_287)).sublists.all
  (rootCheck dom_287 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_287 roots_287 goal_287 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_287

theorem low_287 : Lower dom_287 roots_287 goal_287 6 := S_287.noCircuit

def dom_288 : Nat := 0xaaaa0000aaaa
def goal_288 : Nat := 0x282a00002808
def roots_288 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_288 : Lower dom_288 roots_288 goal_288 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_287

def dom_289 : Nat := 0xaaaa0000aaaa
def goal_289 : Nat := 0x282a00002808
def roots_289 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_289
def pairsG : List (Nat × Nat) := [(1, 33), (9, 11), (41, 43), (5, 13), (5, 37), (1, 3), (9, 13), (41, 45), (47, 43), (15, 13), (7, 3), (39, 35), (39, 37), (15, 11), (41, 33), (47, 45), (9, 45), (1, 37), (1, 11), (9, 43), (5, 45), (1, 35), (1, 13), (7, 35), (41, 13), (39, 43), (5, 3), (7, 13), (41, 35), (15, 43), (9, 33), (41, 11), (7, 11), (9, 3), (39, 45), (5, 33), (41, 37), (15, 45), (7, 37), (39, 3), (47, 13), (15, 3), (47, 35), (47, 37), (47, 11), (39, 33), (1, 45), (1, 43), (9, 37), (7, 43), (5, 35), (7, 45), (9, 35), (5, 11), (15, 35), (39, 13), (41, 3), (7, 33), (39, 11), (15, 37), (47, 3), (47, 33), (5, 43), (15, 33)]
def r1sG : List Nat := [0x1, 0x9, 0x29, 0x5, 0x5, 0x1, 0x9, 0x29, 0x2f, 0xf, 0x7, 0x27, 0x27, 0xf, 0x29, 0x2f, 0x9, 0x1, 0x1, 0x9, 0x5, 0x1, 0x1, 0x7, 0x29, 0x27, 0x5, 0x7, 0x29, 0xf, 0x9, 0x29, 0x7, 0x9, 0x27, 0x5, 0x29, 0xf, 0x7, 0x27, 0x2f, 0xf, 0x2f, 0x2f, 0x2f, 0x27, 0x1, 0x1, 0x9, 0x7, 0x5, 0x7, 0x9, 0x5, 0xf, 0x27, 0x29, 0x7, 0x27, 0xf, 0x2f, 0x2f, 0x5, 0xf]
def r2sG : List Nat := [0x21, 0xb, 0x2b, 0xd, 0x25, 0x3, 0xd, 0x2d, 0x2b, 0xd, 0x3, 0x23, 0x25, 0xb, 0x21, 0x2d, 0x2d, 0x25, 0xb, 0x2b, 0x2d, 0x23, 0xd, 0x23, 0xd, 0x2b, 0x3, 0xd, 0x23, 0x2b, 0x21, 0xb, 0xb, 0x3, 0x2d, 0x21, 0x25, 0x2d, 0x25, 0x3, 0xd, 0x3, 0x23, 0x25, 0xb, 0x21, 0x2d, 0x2b, 0x25, 0x2b, 0x23, 0x2d, 0x23, 0xb, 0x23, 0xd, 0x3, 0x21, 0xb, 0x25, 0x3, 0x21, 0x2b, 0x21]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x70707030303, 0xf0f0f030303, 0x272727030303]
def goalM : Nat := goal_289 &&& dom_289
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 190
  | 5 => 382
  | 6 => 87
  | 7 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5c33253
  | 3, 0 => 0xf5770f00ef65b690dfc482669e9e3b8f4f1107563be9870a
  | 4, 0 => 0x5a59d2dc55b199f8502a2c984f54b8014f18f4fd4f0187424d8d8be94d2a4f1f4cca03514b85ed924ac769d447cb9a8a42dd2400426c6f9b4169f3714049a4f43f71e7733e3f644a3d1fef1a3cc8a86d38df67f738b38b9338949ab337bd749a37b5dc0136dffbf5348bf9c533d5fa7f33bbfd5532a39634308400a92f81f1942d89e5962d0574412cf5e0642beeaa402adf228626810940263bfa6c262ecfc3259a80a1249ac9cc229862f621878f55205d89c21f6c330b1e8787931d711d3e1d2bbf471a4d64ad1817684015afa4f71453f88f1214172d1004db600d0425110c522e940bfc3a720a5a229604662111038ee948022b27e90148cd48002c1550
  | 4, 1 => 0xaa8690c6a9b5a751a70b2bb4a4fdb4cfa4e68e58a4b78cfba153880b9f436c1b9e31bc919e0bba679dc28c3b9d116e149a87c93e9a5a566199f69d8d95c9bd62957b54b39561026b94d7ae58941232ff91425b9190beab198eccf7908e38f25e8d7c75de8d4b99ec8d07be3d8ceab9098c4e31de8b86f9648909df15852b9d9a82e9922f8125e7fe8124695a7da5a0277d1dc64e7b567ff6778fcb81757bfb147532cce87415ace5735729277166de3a6e1298916d39fe0f6ccda0de6c1e84b169ce8dfa680967d7671350de66603c26663d383d65a9330b64bbda996477feea63be728b62f73a11616f274a615c139e5cdfc1da5c9bde475c65b9d25c4bbca8
  | 4, 2 => 0xfefb0c3bfc3a988efab107e4fa8a555bf8f7d002f87c15ecf73cf986f6254e7ff4e15debf49425cff201bd13f124358fed867439ed130a5eeb7834caeb23fa0eea17cce9e8194f70e3c26f41e1db4f50e1ca6343de84b360dd04a7e7dcfc5250daff29f5da8d6426d93bf831d8468767d69d5ab2d6185c9cd59d950ad553eb85cf9aeb07cf3932a3cead3a33cd958f2ccb205c81ca128027c9e3475ec971fdc0c96706a3c894763cc751e762c5cf6152c4387dc7c3c66549c348fb45c3178891c28c6829c014875dbeb3d311be673a5abe1c7b5fbd676dabba64acdfb765e7e7b60c3531b46e26feb46c92fdb1999e68afb6c814ae0d9b5f
  | 5, 0 => 0x2db21b672d89e5962d7b29092d1eb2622ceb00402c2288da2b0f27292ae8c5982acb3c9027d8f34323f45b0823c13bff23ae8bda2392bb66216dc62d215299152096acd81f7d9e8c1f3bdb371d912df41d3430421d144b4d1c1e35d21aebe341193744831875be4617ff18f517c929461792dce617618c38167895eb164342ca1453f88f13bff35d13b6d4ea11d93a221191c8920e69e5f70d70aa6a0b9608540b67d4690abe07b70ab29e990a26a629099490500908f01f0871c084084d03e20710e4210702279406f2324105e3b6e204fa264304eb69b604e0729904c89e9a045b40ed03d1bb0803b281e2034f644601789a170147f5700071a21e002c1550
  | 5, 1 => 0x5b5194125ae59f015967b03e58b3171356fbaeee56bb9771566a5df25651fa1455cc663755ae71b555a5f346554a0f7553f88ced537884eb535afbe3523b86b35220599b512910ed510fbc9d4de7dd5c4dd30ff14db3f6144d9505344d8d83234ce70a384c63cf1c4be066764b7e475649f0686c495feac349549e5b4869ca2747cb9a8a45a40aa04556b43044825c1543c66fd843b5f7c04329383240229c393f9ea9683f08553e3ed839d93eb205f83dc68dc93ce2b7303c02b6ed3ba581463b0f741c3af625d538df67f7384ce22e364e762e346f7619346c9d8c342a550e3425c7a7334dc70a32b6657c32a5408a300d91c52f8b78ed2f81f1942dc23ac1
  | 5, 2 => 0x857dcf58850c2aa6841e65a1814f61ea8057cd5d8019d4c97f8b6e417f6b894c7f04e4957ed68da27e7a32957db0ba6e7d09d2587ce35f677c884c407c4de61b7bc310ea7bb9ab607aac0d087a2b71ee79b8d0407909e23378995b107788be127775242376b39c3376501f1f75797c50753a61167458d3ed742cf78974295558740e06a97315f3a772a049eb725967eb70f9897a6f9f339d6d3ec26b6c45b7136bb8f7856afb5d8a691c8b47682e68bb6741c54b6721e05666564d1c65d0b93f64927640647acd67639f336f639067ba63525f3961a619a8616f274a5fdd62595ee155315cfc5cdf5cf3de705cee10055cba14615bdd330e5bbda1685b8ea64e
  | 5, 3 => 0xaed0951daea00b49ae5d199aadd785bdadd00ed9adb59da3ace04a30ac07aa02abde2884abc9464ea8d88377a81d5399a7fb489fa7f99049a709f1e8a6cb0067a5bf159aa4d2f469a3be7373a382d3cda2bb3141a26bcfeba22c60d4a20650a2a1eb238aa004e3769ff16ae09fa956999e59f4ec9d6890ec9d4d63d49ce893409bff62f59bd9d57c9b36a5f69b03a93d99e35f33994fc1d098b6f84c97f53d4196c3db8b9673a6a79644c15294edd6b6947fb09c93f0e6f693dc31f393615ef59217571691bd809f90ce8ae78fb19fa98c5239238c1373cb8b9d07628b2374138afdcf2b8ade56a688cdd3db883518e786cef66f8640d5ca86104bf685cd5a47
  | 5, 4 => 0xd93bf831d8e8dac4d8b8361dd79c55fdd727330ad65fce2cd5effc76d5700983d514f1ded4976955d467c22ed45905a1d26528b1cf8b9ef5cf5abfbacdb93b30cd849bd6cd62b3bccc7da3ddcc38170fcb2b0b9fcabc2027c8e1d4f7c8b03931c8a59e14c86424ffc6e9b43fc69a08e9c619b7cfc60b5557c5af44f1c53d9709c4834b0bc3c66549c3b121d2c2b73b39c07d26d4bf566cb2bf539adebed480a5bea3d277bdeb8c06bd57ed97bc6bf146bbf11e48bbd13953baa71669ba53ab6fb9c15888b86fa52ab65572a5b56c438eb4a3331eb42cc6b5b42483cbb2e21d89b2c2f6bcb2b2e831b0ac38deb05a7a48b03949d2afada9a1af07877baef7080e
  | 5, 5 => 0xff4933f0ff3fd13ffd19b9f1fd0f1774fcccac96fc01791cfbeec8f7fb8df353fb649bb5fa1d3e6df9e0a650f9049d17f8de2a26f8c5131df806ed85f7e55d3cf7b4761ff57ec16cf4a470eff46b5fbbf458af96f3e4f502f3dd90ccf3ad468cf2851ff8f217e9e9f171944af16fc850f13ff884f0005cc7efe5fef3ef6f59a2eea97722ee9b14aaeddaf71aed46f1e8ed130a5eec40e125ebc4393ceb46fa8ceb30340aeb271597ea19773fe6f62849e6c6e663e5e631d6e460f8a6e4399d24e396bf8fe2835ddee25117dbdfbd448fde677124de3a1812ddfc02e1ddcb5e3add130d7cdc7cb041db42a784dadc1ff0d9b313dbd9944214
  | 6, 0 => 0xc07d26d4c06dc29dbe6668f6bd1dbe1abc0a5c69bbd13953b9f39e8bb4834e29b3022a08b268fb6dad16b84da4b20a2aa2bb3141a29b4c4c9d1f859e9ce89340968143f39204f22f8c89289386cef66f7c422fcc7a2b71ee766f91cb7458d3ed71c7e2246afb5d8a6a452f4c6721e05663525f3962af15eb6055f4fa5f6dc6fe5e3f371c5af70a824b4ee0af45dafcfe44825c1543c66fd8426b9e3740420a903cf2060d3cd95dc43beb0e143ba581463ac29fe636de07ab347e090d3457961c332de2152a1480a0226f943f1dca83d11d4d6e631d44eff41b36b08516558be6152c7fd1146246ba1315c1f311d93a220dde94a706faae7c045b40ed0184c14d
  | 6, 1 => 0xff3fd13ffbf692caf53ac47ef1f39a31efdc8a71eb6038adeb271597ea19773fe9497acfe6f62849e4a68574e396bf8fe37e1746e2835ddedf997f0bdb22c28fd8e1fce2d8c6cfcad6b011eccdf01046cb2b0b9fc3a075cac189b7ec
  | 7, 0 => 0xfbf692caf9dfd4eca29b4c4c226f943f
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
  | 2, 0 => 0xe8f2
  | 3, 0 => 0x1d363c764e913d27879e4685cf41e1e786ca73
  | 4, 0 => 0x6cb4f0a4a6d9597482d8f0a45670b914c335a1e4c964f114c4acb9149b11b1d43c7088a4b8d959d4b2d0f1c4b2d959d4c2f4f114c335b214d0d8f0e4c364f114
  | 4, 1 => 0xc365a1e4c8d8b954b2d8f1d4c2d931e40165b1d3c2d8f084c935a1e4d3665a54d0d981e4c355a1e470d8f0a4c501b1e496d8e174c364b914c335b9e4c2d8f1a4
  | 4, 2 => 0xc965a1e43c70b9143c445094b2d961e4c2acb914d164f114c478b914c365b9e4b2d8e174c36cf114b8d8f1d4d0d959b46cace8a46cbcf0a46cad1004c27888a4
  | 4, 3 => 0xd101b2b4c2d8f0d4c9362a54c2d8f0246cb4f174d0edb1e4c37db1e4c3363254c365a174c3355924c8acb9146c78e0a4a6d8f174a4d8f0a4c87888a4d170f114
  | 4, 4 => 0x6c781804d07888a4c2dcf0a4c3663254c2d159746cace974c3655924c2ad11149ad959846cacc974c278b914c331a1e4c2d0f0a49cd95974d0d8f1b46c78e8a4
  | 4, 5 => 0xd101b1e49b0db2b4cd35a1e46cc0f0046c7cf0a49a8cf114d0f5b1e46cb15974c2ac8834c334f124c878b914d0acb91478d8f1c4c2fdb2b4c965b1746cb0f0a4
  | 4, 6 => 0xd1665a54c359a1e4c33558f49b04f114c2f1b1e4b2788804c2d0f1746c78e9746cace034c364f124c288f114a734f1149ad8f1846c78c974c2c159149cd8f174
  | 4, 7 => 0x6c78b8949b0db1e47ad95804c2d971e49ad0f0049cd991e46cc159c46cc169e4c92d28a46cb0f174c2788834d1725a54c33d5914cd65a1e4d078b914c2fdb1e4
  | 4, 8 => 0xaad8f004c33cf114c335b2743c445004c36528b4a534f114b2d0f004c334f0f49b2db1d4c93528b46c78e034c2d8f044b2ace114c2c0f1149aace914c36558f4
  | 4, 9 => 0xcef5b1e4c2dcf0347ad8f0049d34f114c35559149af9b2b4c2d0f0346cc8f0946cc0f1c4565c8804d364f1149ad159c4c2d8f054d07888e4c4d981e49a78e114
  | 4, 10 => 0xb2d8b804c8d8f0349ad979e49ab0f114567088a4c365b1b4b2d159c49d15b2b4c2e5b1e4b278e114c2f55914c935b1b4c2d8f0349a78e914c364f0f4c360f114
  | 4, 11 => 0xc8d981e4c3355a746cc0f094c32d2834c501b2b4c2d8b834c354f1149af9b1e4c2d959a49a7888943c5c88049ad0f1c4b32d2804c2d981e4
  | 5, 0 => 0xc365a2b3cad959e2e0140615644526176d8f0a50186cb456801b2b2e010069b2d8f2619aa8f115c335b2b16b86ccd9695744d96d8f2e1b965b1e5c33529e22b85b1e2e4570e09aac8a80c364f114
  | 5, 1 => 0x1866b43c8026b63c7530cb6c7852e19ad8f0a50186c363c985b303c5d70b63c2832e19aac88e5c3726cb4ab35b2b2a01404e9ad8f200c355b2b49ad959e12b8559e222970b6407852e19a78b915
  | 5, 2 => 0x9ad8f1c2ea0344d3c45003656705261b2d958b5c2d8f172ab865b6565d744d96d92ae29ad8f175c36e6b63ca02cb63c7130cd62788ae19b155a559ad992b38b35b1e220140617ad95a649ad958b5
  | 5, 3 => 0x9b15b2b00a030d9687900363c5c02649ad95975c335b1e16b865b64a2970d96c7852e19ad98ab5c2d959c2eb866b23c4570cd50788ae49ad8f0a5d12db2b14a026b6587930b63c7052b65678e0a5
  | 5, 4 => 0x9ad959c22b8559e2e454061565c8a61c115b2b5c335a9e22b866cb6ca570d96cacbae19aad2115c334f111cb35b1e2a014061aad8f261b8d8f0a50135b1e12986ccc6c7940613c4452689b11b2b5
  | 5, 5 => 0xd8f1c149865b63c5d70cd6c945ae16cacf0a5c335b1e2eb866c76cad70c06cacbacd6cc8f1c5c335b3356a030bd6c7930cd96d922e19aaca915c311b2b14ba26b6562d70dc6cacba80c365b1e4
  | 5, 6 => 0x6cacf0a12a01b2b385d26ab3c4402e19ad8f075c9826b656ba2cb6567971365678ba80c965b1e4c2d958b14b665b6560170db6cacf280c4d95974c3766b656b866cb6c5570d49ad8bae19aac88c5
  | 5, 7 => 0xc37a5b656a030d96c5d30cb6cac1ae16c78b9459ad959c2ab8669e22417236567852e89b11b1e5d1365ab4ab926b63c5d40649b2d2a68b8d959e5c365b3256b866b6627970b63c70bae16c785095
  | 5, 8 => 0xc371b1e2eb8704d6c7966b63c708ae1b359b1e5c335b323cb866c5564540613c5c8a619b1158b5c331b1e14b86cb63c5d4061b32d2a616cad28a5c33521e22b866b6622d66cb6c7802e1b8d992b5
  | 5, 9 => 0x189b1e2e9666b63c0170d46c785280c36db1e4c334f1118b866b63c3970cb6cc15ae19b1db1e5c301b1e2ea030b63c2930cd6c780ae19ad999e5c334f1522b866cb564570c46c7852e196ad28a5
  | 5, 10 => 0x1a2e363c92db2b14016e4d6c7802e19ad9595500d8f1c2e9926cb564540363c284a009a788804c365b2b22b361363c71746096d95ae89ad929e5c935b323ca030b6565d0068b2d8f24d96d92805
  | 5, 11 => 0xc2d929e14ba6ccb6cad70dc6cc8f2e16c78b965c3665ab22b866b63c0d66b63c70aacd96d959c5c3355a516b4e6b63c7170d99aac8ae1c165b1e5d0d959e14a032363c2930d96cc8f2e89ad8f175
  | 5, 12 => 0xa935b2b00b86c4b6cad70cc6c78bae19b2cf115c2d8f1714b926b6565570cd6cd15ae1b93591e5c365b353cb3a6cb6cad70b6547852e1af35b1e5c335b1e22a03236565d30dc9aac8acd88d95805
  | 5, 13 => 0xc3362362aba26b66479404d56708a61a335b1e5c3361363cb86cb63c0d724d6c788ae89ad941e5b335b2b38b85b1e141d70cd88c95acd6cac5805c3365b456b866b6607970d09aac8ae1b2d95955
  | 5, 14 => 0xb2d959e00b86cb668ad66cb6cb15a80d0d8f0a4c335b1e2ab35b1e140170cd6cacdae1a735b1e5a735b2b3cb86cb63c4540616cad12689b2d5915b935b2b38b8669e384566ab3c708a80c2d8f174
  | 5, 15 => 0x191b1e2e986e4d3c4566c46c7802cd96ad2805c33559114b86ccb68ad40686cacba619b19b2b5c2d991e14b35b2b2e0170cd92d8f2e19b2d29159b2db1e38b85b283c2970d99a788ae16cac88a5
  | 5, 16 => 0xc33622b22b86c4d6c7970d98ad95ae19ac95a55c935b1e2ab866b6687970da9ad8f2e1ab2db2b5c2d959e06ba26b6565540616cac1a6198d991e59b2db2b12b865ab2229724d8ad95ae86cacf175
  | 5, 17 => 0x185b305680269e384530b66aacbae16caca8a5c33559e22ba26b63c456ccd6c78e2e19b1191e5c3365b122b86e456cad70cd76d8f2e1a134f115c365b1e2ab86ccb6cad6a4d6c7802e16cd4f0a5
  | 5, 18 => 0x9ad929e00b86cb66879704d6cac0280b2d8f004c3365b63cb866b63c6d70cd56445ae19b01b2b5c2d8f0a06a029cd6c792e4d6c78e2e16cc159e59ad959c14b86a4d564570cd8ad8f2e1b319b2b5
  | 5, 19 => 0x185b1e069866ab4a4570b6565c8a80c3655914c3365363cb8669e222970e06cc95a80d0d8f1746cacf0a00b866c66c7970d99ad0f2cd6c78b805c93559e22a026c16c7930b63c4452e4b32db2b5
  | 5, 20 => 0xc3665b63cb3a6b6567970cd96d92ae1b335b1e5c33621e22b866ab2e4574d96cacf2e19ad8f145c3359253cb85b323c5d724d96d8f2e16cc0f0a5d135b1e2ab866cc3c4570d956788ae1ab35b1e5
  | 5, 21 => 0x165b2b389866b1564566b63c7052e1a934f115c335a2b3cb35b2b3c7540616cc0f2616cd4f17501866b456985b1e2a29404d6cacea6196d958a5c3726b63ca030cd3c4531cd96d92ae19af5b1e5
  | 5, 22 => 0x9ad959c2eb8684d6c7966cb564402e49b2db255c2d95972ab92ccd6c79745996d95acd6cc8f005c3565b64ab966b6647970db96d95ae1b2d8f1c5c334f1116b866b63c4d70cd80d8f2cd6ca0f005
  | 5, 23 => 0x30cd64ac8a809ad8f1c49ad962b3cb925b6562970d996d92ae4b935b1e5d1725b656a01b1e140130cd56a08ae19b2db315014a6b63c9a26ab3c4540649a788a4b6cac5095
  | 6, 0 => 0x1365b656014061a935b1e500030cd6c7900619b11b1e5c335b2b3c5d80619b2d5a5501866b6565d40619b31b1e50186cb6567940619ad95a5500030d96cad00619ad8f0a501926b6567970cd96d9591601866b6562d4061a935b2b5
  | 6, 1 => 0x1866b656454000d135b1e4c335b355679b0cd9715b2b60185b2b3c2940619ad8f17500030b6562900619ad951e501866b64a7970cd6cc959e6018704d6cad4000c365b1e401866b664ad40619ad95a8501a26b656794000c935b1e4
  | 6, 2 => 0xc33664b6cadb0cd96d958a60135b2b3c0140619ad8f115c335b2b3c5580619ad959550185b2b3c5d4000c2d9597401866b66a794000c2d8f0a4c3726cb6cad80619b2d591501866b6647970d99b2db2b6c335b2b3c4580619ad941e5
  | 6, 3 => 0x1866ab3c4570cd96d95aa600030cd564530cd96d95a56c3666b656798061b32db2b50186ccd6cad40649b2db2b500026b63c0130cd6cacf1c6c3365b6562db0cd96d959e601866b63c5540619b2db2b501866c56cad4000c2d8f174
  | 6, 4 => 0x186e4d6c7940619ad958a500030cd3c4530e09b2db2b601866cb6c9570cd96d992b60186ccd6c7970cd96d95a8601a26cb6cad40619ad8f1c50135b2b3c7140009ad959c4c3365c86cad80619b2db1e5c3726b656798061b935b2b5
  | 6, 5 => 0x9ad8f1c401866b6567940619b11b2b5c3365b66aadb0cd98d959e6c335b2b3c29806196d958a5
  | 7, 0 => 0xc335b2b3ca030cd6cad30cd96d95a80c335b1e4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0800000a080a0000000a0008aa000008aa08080000080802020000020200aa000000aa00aa0000000000a2000000a200a0000000a0008800000088002a0000002a0022000000aa002200000022000a000000aa000a0000000a00000000aaaa
  | 1 => 0x22aa0000000022220000222222220000220022220000000022200000222022200000220022000000aaaa2200000022222200000022002200000000002020000020202000000020000aaa00000aaa0a2a00000a2a0a0a00000a0a0a0a00000000
  | 2 => 0x88aa0000888888aa000000aa88aa0000000088880000aaaa88880000888888880000000088800000888088000000880082820000828280aa000080aa8080000080802a2a00002a2a2a2a000000002a0000002a0028280000282822aa000022aa
  | 3 => 0xa2a000002200a2220000a000a2000000a200a2000000a000a0aa0000a0aaa0aa0000a000a0aa000000aaa0aa00000000a0a20000a0a2a0a00000a0a0a0a000000000a0800000a080a0200000a020a0000000a0008a8a00008a8a88aa000088aa
  | 4 => 0xaa080000aa08aa000000aaaaaa000000aa00aa0000000000a8a80000a8a8a8a80000a0a0a8a800008888a8a800000000a8a00000a8a0a8880000a888a8000000a800a2a20000a2a2a2a20000a200a2a20000a0a0a2a200000000a2a00000a2a0
  | 5 => 0xaaa80000aa88aaa80000aa00aaa80000a8a8aaa00000aaa0aaa00000aa00aaa00000a0a0aa880000aa88aa880000aa00aa8800008888aa8800000000aa800000aa80aa220000aa22aa220000aa00aa2200000000aa200000aa20aa0a0000aa0a
  | 6 => 0xaaaa0000aa88aaaa0000aa00aaaa0000a200aaaa0000a080aaaa0000a000aaaa00008888aaaa00008080aaaa00002200aaaa00000000aaa80000aaa8
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1110012d10940c601110012d10940c646aee0cd0ef61c3900000000000000000111c012d16f40e746aee0cd0ef61c39048020840200180046aee0cd0ef61c3946ae20cd0e901c18068a20c50a801c004024c00804760039422ec0490cf604394024c00804760039422ec0490cf604390000c00000660021ca7fc26b6cff267b
  | 1 => 0x5802094930058844135c01ad57f40ff01110012d10940c601000010910040844135001ad51940de01110012d10940c6cb7fc27bfdff66ff4135c01ad57f40ff01110012d10940c601000010910040844024000804100018000000000000000047bfe0dfdfff5cff4135c01ad57f40ff0111c012d16f40e70100001091004084
  | 2 => 0xbeca3fe52a80bf0076aefdcd0ef69d3934803d8402009900feffffef6effbf7bbeca3fe52a80bf0034803d8402009900beca3fe52a80bf00b8401f202000a300bfdbfff7fbefffe7feeeffed2ef6bf39beca3fe52a80bf004135c01ad57f40ff010000109100408401110012d10940c6402400080410001847bfe0dfdfff5cff
  | 3 => 0x35913d96d309d9c6b9401f30b100e384b9511f32f109e3c6b9401f30b100e384feeeffed2ef6bf39bcc03fa42200bb0076aefdcd0ef69d3934803d8402009900feeeffed2ef6bf39feee3fed2e90bf1834803d8402009900beca3fe52a80bf00f8641f282410a318b8401f202000a300bfdbfff7fbefffe7feeeffed2ef6bf39
  | 4 => 0xb9511f32f109e3c6fb7fdf7bfdffe7ffb9511f32f109e3c631001d109100c184feee3fed2e90bf18feee3fed2e90bf18beca3fe52a80bf0034803d8402009900feee3fed2e90bf18beca3fe52a80bf00b8401f202000a300ffffffffffffffffbdd13fb6f309fbc6ffee3ffdbf90ff9c35803d949300d984ffff3fffff99ffde
  | 5 => 0xbfdb3ff7fb89ffc6bdd13fb6f309fbc6ffee3ffdbf90ff9cffff3fffff99ffdebdd13fb6f309fbc6ffee3ffdbf90ff9cbfdb3ff7fb89ffc6bdd13fb6f309fbc6bfca3ff5bb80ff8435803d949300d984bfdb3ff7fb89ffc6f975df3af57fe3ffb9511f32f109e3c631001d109100c184f9751f3af519e3deb951df32f16fe3e7
  | 6 => 0xbfdb3ff7fb89ffc6bdd13fb6f309fbc6bdd13fb6f309fbc6bfca3ff5bb80ff84bdc03fb4b300fb84bfca3ff5bb80ff84bfca3ff5bb80ff8435913d96d309d9c635803d949300d984ffff3fffff99ffde
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x55769683b6ac2d2644229001a20c2106ff77bedbf6ae7d3755769683b6ac2d26a200200840004001bb552eda54a25c31aa552c5850a25811aa0128584002501108010850000210101154068214a00c20bb552eda54a25c31bb012ada44025431aa01285840025011b354268a54a04c21b354268a54a04c2115a013838d44266a
  | 1 => 0xaa5d6c7c50b3d891aa89697c4953d2d9aa89697c4953d2d9aa09687c4013d09108894974095392d808894974095392d815a853a78d55a6ea00884124095182c800884124095182c8000840240011808008894974095392d800884124095182c8ff77bedbf6ae7d37ff77bedbf6ae7d37f776b68bf6ac6d27e256a40872a84905
  | 2 => 0xff77bedbf6ae7d37fb57aeda76aa5d35ea57ac5872aa591555f69783bfec2f6e55769683b6ac2d264056840032a8090444229001a20c210644229001a20c2106a200200840004001bb552eda54a25c310000000000000000ffffffffffffffffea5fec7c72bbd99544aad125ab5da3ce5dffdff7bfffbffebbdd6ffe5df3def9
  | 3 => 0x8894974095392d8aa89697c4953d2d900884124095182c800884124095182c8bbdd6ffe5df3def9aadd6d7c59f3dad9bb5d6efe54b3dcb1aa5d6c7c50b3d891aa89697c4953d2d908894974095392d8080948740013909000884124095182c808894974095392d800884124095182c8f776b68bf6ac6d27ff77bedbf6ae7d37
  | 4 => 0x55fed7a7bffdafee55aad3a7af5da7ee44aad125ab5da3ce400ac024221981845dffdff7bfffbffe48dfcd743bfb9bdc5d7fdef7b6bfbdb6485fcc7432bb99944cabd975ab5fb3de55fed7a7bffdafee44aad125ab5da3ceaa89697c4953d2d9aa89697c4953d2d9aa89697c4953d2d9aa09687c4013d09108894974095392d8
  | 5 => 0x5dffdff7bfffbffe4cffdd75bbffbbde5dffdff7bfffbffe4cabd975ab5fb3de4cabd975ab5fb3de488bc9742b5b93dc55fed7a7bffdafee44fed525bbfdabce557ed6a7b6bdada6405ec42432b9898444aad125ab5da3ceeeabf97deb5ff3dfeeabf97deb5ff3dfea0be87c621bd1954cabd975ab5fb3def7fef7affffdefef
  | 6 => 0xffffffffffffffffeefffd7dfbfffbdfeadfed7c7bfbdbddeadfed7c7bfbdbddeadfed7c7bfbdbddff7ffefff6bffdb7ea5fec7c72bbd995eadfed7c7bfbdbddea5fec7c72bbd9955dffdff7bfffbffe
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6103000000610200000051050000005104000000410500000041040000002105000000210400000021030000002102000000000500000000040000000003000000000200000000010000000000
  | 1 => 0x4910400000481050000048104000000e105000000d105000000c105000000a105000000a104000000a1030000009105000000910400000091030000008105000000810400000061050000006104
  | 2 => 0x28062040002802205000280220400024062040002402204000188d205000180d20500018092050001802205000180220400014042040000809205000008d105000008c105000004c1050000049105
  | 3 => 0x12402204000480d2050004809205000440e205000440a205000380a2050003809205000380920400038062050003802205000340a20400034092050003402205000288d205000280d2050002806205
  | 4 => 0x34002205002444c205002440e205002440c205002440420500240022050023449205002340920500234052040023404204002340220500230062040023002204001400920500130092040012406204
  | 5 => 0xd012402304d0024063040034409205003400a205
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 106 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 10 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 106 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 106 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 106 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 106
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
  | 3 => 18
  | 4 => 324
  | 5 => 479
  | 6 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xeb027704c9a400f7c8759971b734c313b031213eacd6920fa36d61079ecd72fd8d8d2eb37b14197d6b2f1a9155f12b0555b9265140e49c4e2d42613d2adf2286268148031cc386d6
  | 4, 0 => 0x2d21daa52cad42e828cd8541286097c82699e59825c2b6f92599af97256818cf2552bf1624fdc3d0244baf7f2420905423e88ba02392bb662356b79b226f943f202892d91f7d9e8c1f3bdb371d4b36e11c0ea8061bd8923e1a610e10194e21e018da341e1886b4041875be4617b9e5a116e22820167895eb155c81d614cd42cf14902fc71438e91a13bff35d137aef9d1315c1f312caf4af11c36e7411416f0f110dfa6310efee4a1023cc400f86a27c0cf8e2bc0cd1fda10cb4d2ac0c768bfa0c63c2900ab29e990a26a629091ced28077dd27206f2324104fa264304eb69b604e07299041d839503dfa68c035eeaed02ebfdb401e92de800975a0a003dc5ee
  | 4, 1 => 0x63f953c4632c3fe262ee980962dfc928603d090d602405445e4822cf5cf3de705b1c103d5af70a825ae59f015894aa0757ee32025515e0d45453a0145385f6dc533e67e453335197532a823152c6c0a3512910ed50099bbd4f29a4eb4f000c2e4ef8febf4ec150494e52764c4dde40374cf9aa784cdb6ed24b9d38364b7e47564a193ed54a049df649c9a89849437ecc48a68d0a459bc50b45682553438ec55e426b9e374220d0f3413ecea740249cd13f79a8843f08553e3d93c5403d08c46c3c0aaef03ba5814639d12e62395e7fe038cc544b34f381e33457961c3450028734364edd32b6657c320b126a313f0a2c300d91c52e573c792d7b29092d437a93
  | 4, 2 => 0x9b36a5f69b2236119ab93bf297d366469784c80a95d77b07958cbc0c958bdc5f936d1544921b3bc98f75ba5c8f40050a8ea3ee2789684ae288ccc86087a15a4986d7e2228640d5ca844169c88429c60b8392029981f6d1737fe632be7e9d793f7ce35f677c56cf057bc310ea7af3147a7aba87c379b8d04078995b1077a112ab7788be1277510f9c76b3acc8766dff8a764b67c274d1028c7459a5517458d3ed742cf789740e06a972fd01f472d8fb5b729276be71ca970e7081f0b66edbe04d6e2b845e6df7e4a66cd143186ccdb70c6b8273ac6b3ddbbf6afb5d8a698e5d7568b45c24682eebc666b045b76623849366115bd965ecc483645af9b664006391
  | 4, 3 => 0xcdbc3f7ccd94a7bfcc38170fcc2d7a91cc04667ccc006899caef2652c8812a33c86424ffc73c490dc5d5a35bc4834b0bc346510ec31ac63fc2943abbc1968fcac0a06c14bf89901dbe6668f6be4a3664be1b9bb2b90a52b3b904d40bb83558bab80579afb4a7fe4ab4865275b3022a08b2ca7b92b295e760b1d96cbdb0e76d90b0ac38deb031199caf6ff48faed0951dae653778ad39d4ebad0dd5b7ace04a30acc42c32ab10161fab06c2a7aae0de2ea875f211a7d9db2ea6fbdfa2a3a857bca382d3cda370a946a2909d2ea2901c19a276e984a2245e5ba1309933a0d747509fd465ac9fcbbe179edb27159ec2280f9d3fa1ff9ce893409ba8be749b595713
  | 4, 4 => 0xfdac3b19fd0ac14efc0b0a79fb8df353fb5644ddfb02fc13fac624f2f9e0a650f9dfd4ecf99507a8f8de2a26f798d386f6eddf39f6c4d6e9f6246712f37ee5a5f282f027f253908bf1d14ebdefe5fef3ef87a8edee620592ebc4393cebaa8592eb30340aea3b355cea264f1de98457dae933af21e9302b67e902093fe8cc634de87e3b10e8602ef7e6f62849e6d9f5b7e4251359e222df46e19a1206e08d2dd5dd9d76a6dd8ee9e2dc50b346db25a6b3da0c99abd8f6d1cfd79c55fdd72fb772d6f4f6cbd6b011ecd69ba207d66b4ce8d57d6665d5700983d49ff5fcd39681fad2fe3400d25bb929d1bcff1ed150e6fdd04e6ad3cf8b9ef5ce38c20ace351796
  | 4, 5 => 0xffd296a1ff3fd13ffed69ddffdf149ed
  | 5, 0 => 0x21d0f11221cabb60217c8dd9207516c8202023aa1f7737a81f5c2f3a1dca83d11d6ad2bf1d64d4e91d44eff41d1247901cb9b11a1bfc90391b36b0851b0ad4211adb83641abaae541a02b5ba19c2430d1973c6ae17bf478a17b24b3d17926d8e16558be615b556f8152c7fd1146246ba13f2357813ae44ab137f9ff1136cc32a1315c1f311d3857d116973251140be7210715c600ecfa6340e70b1850df9c1bf0dde94a70dbeb6db0c7b43570bc7d6c90a15813709b6a9ce09afbd68097c0fbe077dd2720722c65b071d54ac06fbb99a06ee6e6706e4bda006d662e905a738cb040418b1027f67d6025a77ed01e8f8d001c37b99018592b10184c14d01446715
  | 5, 1 => 0x3f89e48f3f6eb7773e6a85ed3cf2060d3c3e03fe3c0f5f443bfc827d3beb0e143b00a8673ac29fe63a6344d03a5009d53a0c379039011bb3370070d836de07ab367adcfb365195de363637c13523e7be34993625347e090d3457961c332de21532f6339f32674b2f3246692130e83844302357c02fb285ae2f7e2dba2f643ee32f481ee92f2cf1d12e2bd81e2df5cbb72d9833c12d8bc1312cd57d3a2a1480a02a04b74929abc760289b2a62283d8dc3272faec627250e81271919d6271481ae26ad2d0b267b7fb9264a489726085fd125e99543259fbb1325581e09253f63d9253498e6252072f924fdc3d024a917f7243946842371da3122a0ed82226f943f
  | 5, 2 => 0x626e0fd8603e14885fe3016d5f6dc6fe5e3f371c5db3a7115af70a825977f79758bfa2975810521e578a157656858b0a56830e975646ce4f5627f31455653c8d5520fb1b5495401d5453a01453be26c8533fcecb53335197521c4db5512ae9b5503bf2da50168fe05013f4b250099bbd4fb4cdd44ef8febf4edd02294eda07ea4e981f244e23dce04dcf232c4dc458394db0324c4d38d74a4ce9bcfd4caaa1c34b9d38364a8634544a60b0654a5a7ab34a108a9849bd0ee6493822d148c6098847bf517f471523ce470f744a46cf477845d4af47453015c44471ec634435507c434a6da742fa638f426b9e3742038601408ccbf440420a9040222ce13fb639e5
  | 5, 3 => 0x834e6931832e8fde82a29d4b82058c3081a15134818bc2e180a01171809e0b45806bdc907f69d0f67d4a835f7d24ff707bfdc04e7bd4677e7b449d567af3147a79dc109878c980d378a3b40578866a3e766f91cb7558a0a674e7600574d8d19974728457743f7cc573aa9db2734a16297273e9ea71c7e2247155c8db713c99a970c0027d702738f9701513026fb3c37f6fa3c1046f657dee6de3e7546dc062316dbfd5176d5eec306cc50fcf6bd63d9f6b8a22e26b6127a36af902416a018ccc69a54414697492ab683ecb94682e9b11682aecb267fe76ca67e2583c66690e88653afd4464fbf58164f2681763dce7e263c279d0629e7a77629bf6e36293b4c0
  | 5, 4 => 0xa736d362a7038ed8a6fbdfa2a6e9f23da6e821afa5da42b2a5cb7320a4f4dc83a48d7fa1a46426d1a3d45ca9a3a857bca384b77aa29b4c4ca256cf34a0cd900da015dec19fd465ac9f01de259de85ff99d20eaff9d1f859e9cbcf1e29c5521cc9bb6750398a4d255984382d29833805797a9bc8c975637e696c6ad5f95eeab8394c82e44940e87819344d602923503679230c601922b4a3e91c3ec1c8edb45bb8ea3ee278e402c998dcabc978dc77cd28cc5df578ca455ab8c8928938c6ca7358c517a1d8b936f9d8b2e39ca8a726ab58a3abc3f8a14e0678938641088d9ae0b8872c0c0885793a887cabaf5868275d38476d75f83e3361d83d3cbd883afe401
  | 5, 5 => 0xcf559de9cd94a7bfcd05e430cbdba068cb5535afcb1d8739caef2652cae68e87ca960993c9882a96c961828dc8e008fdc851ec02c7709d74c6ff98d0c54cb135c531841dc4e4e11fc4463456c4052081c382d3c0c31ac63fc30fee8dc23a3f6cc1b1b5d0c189b7ecc0397bdfbfe5f739beaef43ebe6668f6bd567283bc9e46d4bbd49555bb16e096babb0991b9f39e8bb76b050eb5f2dee9b5aa58bfb53b9ee7b4834e29b3ecf0eeb3022a08b2ca7b92b24c609db1c82363b17564b6b15706acb10482c1b0523d8faf123526aca05fa3ac72f570abd802dbabbe4f31ab325c9eab2a43c2aaf312a0aaa773f8aa954b83aa4f5867a9f09676a9efb608a92dca98
  | 5, 6 => 0xef8f5823eed1cce5edc5cc93ec94dfd4ec129313ebaa8592eac9febfea27a0ade9bb2cf0e9497acfe8b340e1e8b0ff1fe5da26a4e5ab4ee9e4e0eb17e3eb8404e3a69fe9e37026e5e30b8135e11ffe15e0ec506bdfe20131df091325de8d9559de829e3cde54fe4dde46a396dd8fba87dd53f78fdd177978dc5bd2ecdc50b346dc38df47db22c28fdabfa4f3da052409d9e6c5ffd8f5d35ed8e1fce2d8c6cfcad8b4a7c2d7e4c3cad734b312d6faf9c0d6b22763d6b011ecd5ad935ad5a6fbe1d5301ef6d41f38e8d3ba0315d382d1f3d371b9c9d337334bd31c0633d2fe3400d28055c9d24fba19d20b017ed150e6fdd1054855d0d4a059d0900adcd04e6ad3
  | 5, 7 => 0xff41e6b6fe9fef73fe895a83fe3d52adfe1d6db8fdd42778fd59d5f0fd34e709fd0ffbc0fbf692cafba98731fb317cacfb02fc13fa9ac0d1fa112e2ff9dfd4ecf99507a8f91fca2ff8ecce86f8de06daf8bd8363f6eddf39f6e77855f53ac47ef4d51596f37ee5a5f325c8e6f27b14cef25c23eef1fcbcd1f13283ba
  | 6, 0 => 0xfe895a83f9dfd4ecf751825cedc5cc93e780c04ae56a026cb4c4ee32b0523d8fa744d1e3a7038ed88e2579cc8ca455ab8b2e39ca8a726ab5808a8d637e73cf85662b543664b5385564149658629e7a77493822d138f4c5893499362532674b2f272f46e5253498e619c9091b17b24b3d167904980e2034b00df9c1bf0cd00db80c0976d20bc7d6c9039b7f2b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x29860d483060c08a860c18306a6ae906
  | 4, 0 => 0x2183000610ac710d20860c204090e98bbf8c01f865e2004082000251c544182cac3100e196004ab55bf08225c3a0c214356080817eac0c6
  | 4, 1 => 0x30c18820023803f140c17ed58950d2530f01403816e40404021a4435602706046219832b5c175e021ab5a9130682219825a000ad0e1a1c3
  | 4, 2 => 0x1e9a3065e3e090023880810193100d0df870604a875b05fb20c0032d4c98088867c04a570c02b21043805b0e0871e197010cb02430c0072b
  | 4, 3 => 0x571d5841eadf000c003bb0d45c1004408824c084004c1843610100007a99fc304980c30404fbf56ac1b95a541040cac1ac070e1828929aad
  | 4, 4 => 0x82d412d5af03070a2130354183081008f942e1e108105532c701a60706093862b343438e1a8880e0142d0d3c4358f0c3bf7404303521c3c1
  | 4, 5 => 0x113c802
  | 5, 0 => 0x305618000184000200007100c08602004000854d0a100000b0800e802c004000830008104039b0440388060219500003c300084040200000
  | 5, 1 => 0x1020a00001c0022a7800404200130060004102040c188d31502000074a008180000f800e60808564040000205031020115190ca801010309
  | 5, 2 => 0x2a621802220400020012d100c03f0460c01007cfa618000024c404000e0d587860051d2a543070401092046008100106180040c880420008
  | 5, 3 => 0x25490810000030204aad00542183020000001040f041061d042000c04401800048117101168c4c044042020087102018300001040210301
  | 5, 4 => 0x8e2018410ac60a00ac415103400804086080604200081c0002a0080802281871800c00100c0080020408100841c08300008600ec30400408
  | 5, 5 => 0x4084153a7420006502014a48c08100040008108080e8158010440870e0c01600540811804408200018004221980008307300c2081040207
  | 5, 6 => 0x5a4110010204011e64400020411f0e2061808044435600181030c415203010700004002404408080c0015a096873e204184c040030820810
  | 5, 7 => 0x20a8400004081010484301001f0a213432e3080100004072a04000
  | 6, 0 => 0x10280082020c063040c102020808204040810008083018008004081810200
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_134 roots_134 4 s ws hint
  | 1 => checkCutEntry dom_245 roots_245 4 s ws hint
  | 2 => checkCutEntry dom_269 roots_269 4 s ws hint
  | 3 => checkCutEntry dom_282 roots_282 5 s ws hint
  | 4 => checkCutEntry dom_287 roots_287 6 s ws hint
  | 5 => checkCutEntry dom_288 roots_288 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_289 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_134 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_245 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_269 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_282 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_287 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_288 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_289 goalM u ys) : RunD dom_289 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_289 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
private theorem z4_168 : ∀ i, 168 ≤ i → i < 190 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 22 168 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 190 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72)) (range_split (range_split z4_96 z4_120) (range_split z4_144 z4_168)))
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
private theorem z5_360 : ∀ i, 360 ≤ i → i < 382 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 22 360 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 382 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168))) (range_split (range_split (range_split z5_192 z5_216) (range_split z5_240 z5_264)) (range_split (range_split z5_288 z5_312) (range_split z5_336 z5_360))))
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 87 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 87 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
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
def RootG (s : Nat) := ((roots_289.map (· &&& dom_289)).sublists.all
  (rootCheck dom_289 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_289 roots_289 goal_289 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_289

theorem low_289 : Lower dom_289 roots_289 goal_289 8 := S_289.noCircuit

def dom_291 : Nat := 0xaaaa0000aaaa0000
def goal_291 : Nat := 0xa2a00000a080000
def roots_291 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_291 : Lower dom_291 roots_291 goal_291 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888000088880000, 17, 19)] (by decide +kernel) (by decide +kernel) low_142

def dom_297 : Nat := 0xaaaaaaaa
def goal_297 : Nat := 0xa082808
def roots_297 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_297 : Lower dom_297 roots_297 goal_297 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 1, 3)] (by decide +kernel) (by decide +kernel) low_146

def dom_298 : Nat := 0xaaaaaaaa
def goal_298 : Nat := 0xa082808
def roots_298 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_298
def pairsG : List (Nat × Nat) := [(17, 19), (9, 11), (5, 13), (9, 25), (17, 25), (1, 3), (9, 13), (29, 25), (15, 13), (29, 13), (7, 3), (15, 11), (31, 27), (23, 19), (17, 27), (9, 27), (1, 19), (1, 11), (1, 25), (1, 13), (21, 25), (5, 3), (7, 13), (21, 13), (29, 27), (17, 3), (7, 11), (21, 19), (9, 3), (23, 27), (15, 27), (7, 19), (31, 13), (31, 25), (23, 3), (15, 3), (31, 11), (31, 19), (1, 27), (5, 25), (9, 19), (17, 11), (21, 27), (5, 19), (7, 27), (5, 11), (17, 13), (21, 3), (23, 13), (15, 25), (23, 25), (29, 19), (23, 11), (15, 19), (29, 11), (31, 3), (5, 27), (7, 25), (21, 11), (29, 3)]
def r1sG : List Nat := [0x11, 0x9, 0x5, 0x9, 0x11, 0x1, 0x9, 0x1d, 0xf, 0x1d, 0x7, 0xf, 0x1f, 0x17, 0x11, 0x9, 0x1, 0x1, 0x1, 0x1, 0x15, 0x5, 0x7, 0x15, 0x1d, 0x11, 0x7, 0x15, 0x9, 0x17, 0xf, 0x7, 0x1f, 0x1f, 0x17, 0xf, 0x1f, 0x1f, 0x1, 0x5, 0x9, 0x11, 0x15, 0x5, 0x7, 0x5, 0x11, 0x15, 0x17, 0xf, 0x17, 0x1d, 0x17, 0xf, 0x1d, 0x1f, 0x5, 0x7, 0x15, 0x1d]
def r2sG : List Nat := [0x13, 0xb, 0xd, 0x19, 0x19, 0x3, 0xd, 0x19, 0xd, 0xd, 0x3, 0xb, 0x1b, 0x13, 0x1b, 0x1b, 0x13, 0xb, 0x19, 0xd, 0x19, 0x3, 0xd, 0xd, 0x1b, 0x3, 0xb, 0x13, 0x3, 0x1b, 0x1b, 0x13, 0xd, 0x19, 0x3, 0x3, 0xb, 0x13, 0x1b, 0x19, 0x13, 0xb, 0x1b, 0x13, 0x1b, 0xb, 0xd, 0x3, 0xd, 0x19, 0x19, 0x13, 0xb, 0x13, 0xb, 0x3, 0x1b, 0x19, 0xb, 0x3]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x70707030303, 0xf0f0f030303, 0x171717030303]
def goalM : Nat := goal_298 &&& dom_298
def NN : Nat → Nat
  | 3 => 3
  | 4 => 19
  | 5 => 18
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc4ccbe6da3cb516c4e6b6ad3
  | 4, 0 => 0xfdb6ee4efb9985e1f7649acad25b6534d18ae43dc95cba77ba7195d9ae4ff0c88643b28c79f5bcf172c454405dabc30650d4a462469633e43990a7c3289e505c079b160a0508ec0c00289c1b
  | 5, 0 => 0xf79173fdde11e701cf21da35cc8fb037cb89afabb80a515fb4da41d69df5aadd86d2618384a1dd69831237fd80800dff5cfeebd35946544f5047a992376b63fd0e4a4b6e0732ff90
  | 6, 0 => 0x8a0557433df5b50b0dbd509e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 24
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x54a03051ac3bcdc64
  | 4, 0 => 0xbcd844b45874bcdc54b3989461c6247b588499ca247b1474bcdcb49bce549b98049b0e149c1cc4bd585405ea53b49884
  | 4, 1 => 0xbb9834a4dcc4b1ca34
  | 5, 0 => 0xb4d882a82d34152d36b10b69b1475059871a62d361d4179b9896731035b4d872a82d33953369b10b69b1045b4dc82a826c3890137b0e93731025
  | 5, 1 => 0x2f69b98b37b9885
  | 6, 0 => 0x2d36210169b0e969b9885
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000a8a8a8a8a800a800a0a0a0a0a0a08080a000a00088aa88aa88888888222222220a0a2a2a0a0a0a0a0202020200aa00aa0000aaaa0000aa0000002222
  | 1 => 0xaaaaa8a8aaaaa0a0aaaa8888aaaa0000aa88aa88aa888888aa00aa00aa00a800aa00a000aa008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8c8003301001280fffbcbfedf03f848ea003b41001b80fffbcbfedf03f84eff943fedd03f808ea003b41001b807b7feffeeff7d352b7103fe4403d00d48efc01bbfc2ff1006bc0122fc07f0004340120fc07b0004340120fc07b715fec4aeff643532239c8d46f8d6e02201085000894a10029c0102f806e
  | 1 => 0xffffebfeff07f95ffffebfeff07f95effd63fefd07f91cddc6372b907291aff113ff540bfcaaff103fe5403f808ea013b51009bca8ea003b41001b808ea003b41001b808ea003b41001b80
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x30614c26114d098df9ff7dffebff67551765165cadb46001400100c80344000000000000000001400100c80344df8bf7cff23fc23df8bf7cff23fc23207408300dc03dcfffffffffffffffffebffeff37fcbb2060082001400988a8892c9a212421cd1e21d16ea0f66451621104ca0b46001400100c80344
  | 1 => 0xfffffffffffffff32f5de3e9ddf3ddffebffeff37fcbb32e1de2e915f099fffffffffffffffffebffeff37fcbb75776d365dedbde75776d365dedbde30754c361dcd3dc75636d26516d89a
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3840c00a1030028400009101001840c0061020018404006100000840c0021020008404002100000000c0000020000004000000
  | 1 => 0xd02480e406201023040c048100
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 26 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 26 0 = true)
def wireS (i : Nat) := if i < 26 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 26 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 26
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
  | 4 => 30
  | 5 => 47
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf2162f0ac27e931879d0106a757e3b17
  | 4, 0 => 0xf34bdf4df0b9b54fea6722f9d7936230d6f7c750cc8fb037c9c36fcbc69023c8c6055f29c18a0287a0a2573c9ce4469a9cc7ffd892444ca48bf3db278a055743852ed839837b063580800dff77e81f9a686dcc015a59eda648690e9a46be486543743d023df5b50b3bb89ab512d819cd07cd398a00e9e40e
  | 5, 0 => 0xfe736744fd59dffbfba2d681f43a18afea6db433ea054d15e5e8545be517ddb3d059df28d04dc0d9cf53fdb5cd217b8ecb190020ca74d558c1adae66bfc1524fbb070171b6a67d20b1e74b3ba82a7677a61d570a9ad2bbd296a285878a05574387ebe8cc844a3cf0837b06357f095de87e4148937cc8a5de74f301eb5f0415b55a59eda650af99ea4ec3199a4df2b621496982333f0f3c543df5b50b2f48d92925e3730d168477900dbd509e049ff7b20433ef710419f39700e9e40e
  | 6, 0 => 0xfba2d6813f0f3c54
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x94e52
  | 4, 0 => 0x18c440cb6c1428250520caf23491611271118e
  | 5, 0 => 0x1004000401004a00000030840180a23000000426000000002028021
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_146 roots_146 5 s ws hint
  | 1 => checkCutEntry dom_274 roots_274 5 s ws hint
  | 2 => checkCutEntry dom_282 roots_282 5 s ws hint
  | 3 => checkCutEntry dom_297 roots_297 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_298 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_146 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_274 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_282 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_297 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_298 goalM u ys) : RunD dom_298 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_298 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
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
def RootG (s : Nat) := ((roots_298.map (· &&& dom_298)).sublists.all
  (rootCheck dom_298 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_298 roots_298 goal_298 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_298

theorem low_298 : Lower dom_298 roots_298 goal_298 7 := S_298.noCircuit

def dom_300 : Nat := 0xaaaaaaaa00000000
def goal_300 : Nat := 0xa2a282a00000000
def roots_300 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_300 : Lower dom_300 roots_300 goal_300 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888800000000, 37, 39)] (by decide +kernel) (by decide +kernel) low_151

def dom_301 : Nat := 0xaaaaaaaa00000000
def goal_301 : Nat := 0xa2a282a00000000
def roots_301 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_301
def pairsG : List (Nat × Nat) := [(41, 57), (41, 43), (41, 45), (47, 43), (55, 53), (61, 45), (39, 35), (63, 59), (39, 37), (41, 33), (61, 53), (47, 45), (61, 57), (55, 51), (41, 59), (41, 49), (39, 43), (41, 35), (61, 59), (39, 53), (55, 59), (47, 59), (39, 45), (41, 37), (39, 51), (63, 57), (63, 43), (55, 49), (61, 37), (55, 35), (63, 53), (47, 35), (61, 49), (47, 37), (55, 37), (63, 45), (39, 33), (63, 51), (41, 53), (39, 59), (41, 51), (47, 57), (55, 57), (61, 51), (55, 43), (39, 49), (47, 53), (55, 45), (47, 51), (61, 43), (61, 33), (63, 49), (63, 35), (63, 37), (47, 33), (55, 33), (39, 57), (47, 49), (61, 35), (63, 33)]
def r1sG : List Nat := [0x29, 0x29, 0x29, 0x2f, 0x37, 0x3d, 0x27, 0x3f, 0x27, 0x29, 0x3d, 0x2f, 0x3d, 0x37, 0x29, 0x29, 0x27, 0x29, 0x3d, 0x27, 0x37, 0x2f, 0x27, 0x29, 0x27, 0x3f, 0x3f, 0x37, 0x3d, 0x37, 0x3f, 0x2f, 0x3d, 0x2f, 0x37, 0x3f, 0x27, 0x3f, 0x29, 0x27, 0x29, 0x2f, 0x37, 0x3d, 0x37, 0x27, 0x2f, 0x37, 0x2f, 0x3d, 0x3d, 0x3f, 0x3f, 0x3f, 0x2f, 0x37, 0x27, 0x2f, 0x3d, 0x3f]
def r2sG : List Nat := [0x39, 0x2b, 0x2d, 0x2b, 0x35, 0x2d, 0x23, 0x3b, 0x25, 0x21, 0x35, 0x2d, 0x39, 0x33, 0x3b, 0x31, 0x2b, 0x23, 0x3b, 0x35, 0x3b, 0x3b, 0x2d, 0x25, 0x33, 0x39, 0x2b, 0x31, 0x25, 0x23, 0x35, 0x23, 0x31, 0x25, 0x25, 0x2d, 0x21, 0x33, 0x35, 0x3b, 0x33, 0x39, 0x39, 0x33, 0x2b, 0x31, 0x35, 0x2d, 0x33, 0x2b, 0x21, 0x31, 0x23, 0x25, 0x21, 0x21, 0x39, 0x31, 0x23, 0x21]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x272727212121, 0x292929212121, 0x2f2f2f212121]
def goalM : Nat := goal_301 &&& dom_301
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 35
  | 5 => 81
  | 6 => 31
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x341038dd
  | 3, 0 => 0xfc46cf9aedb4a7f9dce21ecfb8662616a285c40d578999d50303ad48
  | 4, 0 => 0xfd5363aff31b4bc7edfc3ab2e7ece10be1415941db0d4159d8025db0c79762b1c244dbdcbee25bc3be81376cb9605ad1b8337473b14becfcad4ad0eaaced0c19aaa2e04ea36c9450767022cc73f1910a6fb3451e6ba7b3d16afcfcac693c26e54aa9d70145312d66423eddb7413011543b81f9663a30d40b309955dd2da21e542ab9bfff1f4448c605dc86e3
  | 5, 0 => 0xc8023f07c7802f15c4fdd3fcc36e3ad0c06dbd1cc03fc7aebb592f8cba153073b84147ceb785c88ab49c86d8b39893e3b192607eb0f6a910ad498b3baaed52d8a6a9bcf58c196ff48b90cede8a2cea4487e0435d85dc20df83df274b7ec78a667cf79fd4798b98f973dee6dd71ec7cdc6bc1e5a16b76cf6167915b406703d9536687c14b63e91f1e62b1c1465af6c445588599cf57583a7d554278b64b6ed3343f9d43e23a8efd5f3788d60d35738f79324ed1472dec90de2d6e8a212b9fe9f726e1dda9213e2d6220b7466e1f5bd7ce1d95f1401b50e0a319c16149165589d91606e5f716016f5510ece1c510dce03e0e556ce50a93278c072dac3e011f4251
  | 5, 1 => 0xffe5ab50fd27822cfcad0bddfae919bdf5f02e2febd5dd5de4ccbd39e404d8fae1f2b5c6e1ad222de1277dedda6252afda07b768ce56de59ce33713bcb6e1677c8d33504
  | 6, 0 => 0xf74b9ccff42a47a1ece9e03ae941a418e4e9c346e157d64ecb6a07b7b88bba58b7819035b05119a0a6f42f7f9e9695689a029131989f319f9719c94f93adf1df932be1ed90a986d488a969e07d3e13566225253f5b4136cf538bf6354a733d3e42563c023dc237cb3d982fb43ad96fe93a7d757f376d9879033488e5
  | 7, 0 => 0xbfd5fa796a4248400e01eeda
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x3062
  | 3, 0 => 0x24717375034c090c294c08ec90c390d30e45c83
  | 4, 0 => 0xa2240d475c5d249226d545d44434a1e5d2444d1c5499d44d4b2534c49a46d74891343475134b45d11c34a595d247585d1489740f475744b4
  | 4, 1 => 0xa513474a1f44d489b5c649225c9402c94c389740549e46d74a6244d401d5d039226cd4751347491b5c74a1f5d146574834a1751047574884
  | 4, 2 => 0x89744449226574a575114
  | 5, 0 => 0x89d5d44540891345475b5d21d68717487502848d1d31a1751159a25d115405d11c54a22697496889234b5a225d2394099d5d14a1744d1d69a1744750225d10d2889b5d35
  | 5, 1 => 0x89d65749685d23475a228174571a195d25a225d645696d74875a225d32562757489502889741289995d25a2244d1d6889b4cd59dd6d7496989b5d25a225d2296275b48d5
  | 5, 2 => 0xa195d21d6889744b5a174891d40a625d1402275135225d11c5502489b5d30a2248d501d5d11d2aa225d25c285d21d6889444d5a1b48d1d688e244d589744d15685d44475
  | 5, 3 => 0x2844d1d2889448d589b48d156ea174475a2244d2d625d44455a225d1395b5d21c55a27657496fa225d2599d6d74940a574474a2265235688985d15b6889745626d74835
  | 5, 4 => 0xae889135688974885a265d4456889c5d25c6889135625d22455a2285749688974805a225d22d69a225d15a185d11d688974415ba8891356275744d5a26891356ba225d15
  | 5, 5 => 0x226574855
  | 6, 0 => 0xa17447402889751250226d74855a226d748d60288995d250288974895c6889b5d2600089d5d14030a225d2502889b48d5ba889b5d260288975115a2689b5d2602889748d50286d748750288974475
  | 6, 1 => 0x2275b5d25000a2248d40008974454000a17487402889744d5a226d75126a226d95d26a2789b5d26031a225d15a226d74896a226d74876000a2244d402ea225d15c2889b5d260289a25d15
  | 7, 0 => 0xa225d24028897452889b5d25
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x22200000000000000aaa0aaa000000000a0a0a0a000000000a080a08000000000a000a000000000002aa02aa000000000202020200000000020002000000000000aa00aa0000000000222222000000000000aaaa000000000000aaa0000000000000aa0000000000000022220000000000000a0a000000000000020200000000
  | 1 => 0xaa000a0000000000aa00020000000000aa00000000000000a8aaa8aa00000000a8a8a8a800000000a8a8a80000000000a800a80000000000a0aaa0aa00000000a0a0a0a000000000a0a0a00000000000a080808000000000a000a000000000008a8a8a8a00000000888888880000000022222222000000002220222000000000
  | 2 => 0xaaaaa80000000000aaaaa0a000000000aaaaa00000000000aaaa888800000000aaaa0a0a00000000aaaa020200000000aaaa00aa00000000aaaa000000000000aaa8aaa800000000aaa0aaa000000000aa88aa8800000000aa88888800000000aa0aaa0a00000000aa00aa0000000000aa00a80000000000aa00a00000000000
  | 3 => 0xaaaaaa0000000000aaaaa8a800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x406080110041420180b5d429dbe35700001400082c20700001400082c20700001400082c207180b5d429dbe35700001400082c20700001400082c207180b4942959215000001400082c20734163d281ebcb4f34163d281ebcb4f241434280a2ca0f00001400082c20700001400082c20700001400082c207
  | 1 => 0xc3e09695686d6a7c3e09695686d6a7c3e0829560414a0ffffebfff7d3df8ffffebfff7d3df8effde2ffe343cb8e7f4a2bd6241ca8ffffebfff7d3df8ffffebfff7d3df8effde2ffe343cb8ffffebfff7d3df8e7f4a2bd6241ca8bf9f7feeffbebdfbf9f6beef7929d840609411086d62740609411086d627
  | 2 => 0xeffde2ffe343cb8ffffebfff7d3df8effde2ffe343cb8ffffebfff7d3df8cbe9d6d7e96f6b7cbe9d6d7e96f6b7dbebcbd7f5d35f0cbe9c2d7e1434b0fffffffffffffffffffffffffffffffffffffffffffffffffebfff7d3df8e7f4b6bd6a6deafe7f4b6bd6a6deafe7f4a2bd6241ca8e7f4a2bd6241ca8
  | 3 => 0xeffdf6ffeb6febfffffebfff7d3df8
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x100464042081411fff7ff7ffbff7dbfdf3fb1af37f2cb5131fa0a73770cb10216800635508bffd6f77fb8ab751bcc26110a009201100060002001001efd6977f98aa750aece05f58c88f34cf6901eb4c30b6e022900e14c1092e00290080441082e8e4801e10c00b24cd61010a403024a8c4001000000200
  | 1 => 0x10216800635508b100068002345081100068002345081efff9fffdffeffe433d9eef5ff6dfe003d9e8457d6cbe0029088047548aeefde97ff9caaf74020c04e50c80d34000c04840480c34000000000000000000800800400824fdf3fb1af37f2cb41319a0a53760cabece65f5ac89f35120c64e52c81d35
  | 2 => 0x30bffe94f7dfcbf329efef5bfcfdb5309efe94b7cfcb571b7fe1ef3ff4dbfdf7ff1ef3ff6dbbcd6ff14b3cf691ffd6ff7fbbef7d13096fe14b3cf491533dfeef7ff7dff122d6ce56fd5dbf5139fa8a77778ef5131fa0a73770cbfdfbfb9af77faef1029688067558af1029688067558af1008688027458a5
  | 3 => 0x30bffe94f7dfcbf73bffeffffffdff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6103000000610200000061010000006100000000510300000051020000005100000000410000000021030000002102000000210100000021000000000003000000000200000000010000000000
  | 1 => 0x8d103000008c103000004d10300000491030000049100000004810300000481020000048100000000e103000000a103000000a102000000a101000000a100000000910100000091000000008103
  | 2 => 0x3809201000380620300038022030003409203000340620000028062030002806202000280620000028022030002802202000280220000024062010001802203000180220200018022000001404202
  | 3 => 0x1101848300003440a203002400e20300234062000023049203002300a203002300620300230062020023002203001300a20000124022020012006200001200520000120022000003848200000380a203
  | 4 => 0xd0124023021103849302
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
  | 2 => 1
  | 3 => 11
  | 4 => 74
  | 5 => 260
  | 6 => 51
  | 7 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x5c1ff05f
  | 3, 0 => 0xe212b499c7e48170bf3d4275b844805da50ab48a81cd2b7979634b9770b6676264a5861746d5344111653afa
  | 4, 0 => 0xe422dce6e33f62b0e03cfe68dfc09c7ddd73f596db008ee9d87adfeed492b04dd3234b69d28b520dd0dfd104cba0ead0c8023f07bfd5fa79b9439cefb7373facb39893e3b0e1dfc6b0929d25b0466a42adf9c35ba9761c7aa91fa86ea7b0a8aba5a9f99ca03d893a9e96956893adf1df8fc486448c3f02d58a2cea4480964b9d76d1df9b70b667626be93c126908ed816670927765b6c3e05cc15e775b70391c5aea94dc538bf6354f7e430d47e334234757ad6044959f843d8093443cfa909a398f3a062d472c3c2b895acc28e6f1d71e1dc0cd1d95f1401b855a6b19f435a218772a0e16ce4a84138ee6fb1291729c105aee7a092c461c07cc27bd072dac3e
  | 4, 1 => 0xfe0e6a62f7ae8341f42a47a1f325c6d9f219b0ccece9e03aeae26f28e941a418e637dbe0e49884d0
  | 5, 0 => 0x376652c93722823936e0c937364f5a84346e893f3436ac6c33bceb333048a457303ede4d2ff604e82f8d8c462ee06cb42e1916892cb012732a9c83eb2a726e3e298ebd45294e08e327aa611d242ea54f241c82e523ea909223c72374231f2ae92101c8b02015febe1f1cb3cb1e66e73d1d0621b81ce291fe1cb2c7e51caa292b1ca9f15b1b29f5e51a1a0c311901ed091746a5d915d379e71586ba61152d5b3513eebda1138ee6fb13036038102128850e01eeda0d9d11fb0d15426e0c9173060c5e02500be4df8a0b03434409939c05098c20fe092c461c0799eb760734de4406d334ae068d9821054fbc10033488e502dd3d7401d4f38200e61c71004f5ba4
  | 5, 1 => 0x7786eb2f7737812f76d1df9b76421013759e2896758bc95170e492dc7035b2006fe1eb236dd2566d6d501d826d4fe5b26cda58126c74c4f16c28ba066be93c126a5fc5f76a42484067d773e765f4efdc65d3155d64717c9363e1d96e63b1afb262d69c9562d359366258b65a61f1b4896026d9c55ed577465dddff3f5960347a59500aab58c83b1e57eab5ad57ac727554082d8a53d3289953a973ec52bb34655198375451827169507ccbf64e6e59594d9a4eee4bacaad74a733d3e47dd562d47bdae7e46af93cb43e473e342e27abb427d927342563c0241698f9640e5c02e40c4074e3d982fb43c422e1f3b15d49b3b05450c3a7d757f3a29282f376d9879
  | 5, 2 => 0xbcd9535bbc978b8cbc82919bbbb80df9bb405133b9cdecdfb91c4ed3b74e8d95b2a288fab0ff4d97b0ddb490b057adaaaf7c1bc6aeeb1588aee54956ad63558da99bdfc3a9268714a91fa86ea616aa0ea5f51107a493783da35c48dda27ab204a1b7ea96a0cb3e2a9feb82269eb4131f9e9695689d0b33959a493d049915544b982e49d397899ae3974c9da896b1790a9694c4279679726793cb6f9693b3b17a93adf1df936da9bc932be1ed8d1c88468cb634728bac209e8b9ebb008abe58578a6c04f9883f3acd8749a8de834c3f268289f73e806377447fd7b2e27c758fe27c3e4ffd79b0351e79a5763378c46b2c7897e5987838c10b7838893b77bab1a6
  | 5, 3 => 0xfbb6a05ffa55145af6282887f581af2ef4df8b05f4b2172ef42a47a1f01e12f7ef96436aef6c70d1ed9f9c84ed354b15ed075df1ecc289c9ecad7b88ec7e36daebe724ebe9c973a5e941a418e92c0d39e8621ed6e4e9c346e49a46c6e422dce6e1d9e640e1326d39e0ed39d4e0cfd7e1dedad706decb5d23dd9b1033dd73f596dce4260edcdd5b17db0f3a70d9f5e024d7078dd0d3f2337dd377da95d21d19a1d0ce36d4d00fc65dce2f1665cdcc7344cd65a44bcd1ad538cc91cf49cc5f73c4cb1f7b8ac9ba1d3ac8905791c60dfc78c4b01566c42368e9c35d526fc2e3cfbbc14fe225c10a819ac08572eec01c112fbff30828bfd5fa79bd33494dbd250d79
  | 5, 4 => 0xff30ff62fdcf6698fd1709e9fc735e6d
  | 6, 0 => 0xffe25f44f53a701df39a7819ef96436aecad7b88ebc1b196e7a41a7de2f258b1d3a59418c600c732c05dca06bfd5fa79b86e3ca1b2ecfb84b06c6b60aa8689dea91fa86e9fa6bde49978261c92103074905bc83e86ec040b86b1ff4b85799fb77cab006f7c8967687b27ce9e790f08656b6fde8d6a5fc5f76a4248406846009264c10723624076ff58c83b1e52a85fd04e46307843e473e343e43c134366647e427d927339eda5f738860aea2e7f0c0e2126273a1d43ea2c1a1a0c3117585daf0e01eeda0d15426e001a3c17
  | 7, 0 => 0xebc1b1961d43ea2c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x3f
  | 3, 0 => 0xcd7a4669124167015a0
  | 4, 0 => 0x668493e72159810ae9aa1420cc3c78b193c6428f0268a51a77085e345c498057625eb84cdd9224ad06a666d820542a9e281acd8a482f9136
  | 4, 1 => 0x12b61ea1e2d02582a2
  | 5, 0 => 0x14c001c105001804008086028608304010a387051a1008e18280860460815446470c1018986166cf844c00213100400a186010c3220205
  | 5, 1 => 0x14287130a18c9808293151c14515121da8430602081010c152a1830518586000a1808e0814084021088c08309862e107041820313083c30c
  | 5, 2 => 0x1804c06081088a101020c08306040210f0c183098c301898d0824204101061308100881800d0d0230300001930626148993004c083088704
  | 5, 3 => 0x261040222107913a301092810e051030b18261060118082864408d8e30542002298300086c08e0028006044c41308288950c34291440c48e
  | 5, 4 => 0x264c600
  | 6, 0 => 0x40400a0c0000006000000c08002140000a0000000000008000000010028302000800200000000000102
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_151 roots_151 6 s ws hint
  | 1 => checkCutEntry dom_276 roots_276 5 s ws hint
  | 2 => checkCutEntry dom_287 roots_287 6 s ws hint
  | 3 => checkCutEntry dom_300 roots_300 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_301 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_151 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_276 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_287 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_300 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_301 goalM u ys) : RunD dom_301 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_301 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 35 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → Z 4 i = true := (range_split z4_0 z4_24)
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 81 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 81 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_301.map (· &&& dom_301)).sublists.all
  (rootCheck dom_301 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_301 roots_301 goal_301 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_301

theorem low_301 : Lower dom_301 roots_301 goal_301 8 := S_301.noCircuit

def dom_302 : Nat := 0xffffffffffffffff
def goal_302 : Nat := 0x5f7f6c7f5f4c6c4c
def roots_302 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_302 : Lower dom_302 roots_302 goal_302 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 6, 7)] (by decide +kernel) (by decide +kernel) low_154

def dom_305 : Nat := 0x3333333333333333
def goal_305 : Nat := 0x1333203313002000
def roots_305 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_305 : Lower dom_305 roots_305 goal_305 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 12, 13)] (by decide +kernel) (by decide +kernel) low_153

def dom_325 : Nat := 0x30003000
def goal_325 : Nat := 0x10002000
def roots_325 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_325
def pairsG : List (Nat × Nat) := [(12, 28), (12, 13), (29, 13), (29, 28)]
def r1sG : List Nat := [0xc, 0xc, 0x1d, 0x1d]
def r2sG : List Nat := [0x1c, 0xd, 0xd, 0x1c]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1d1d1d0d0d0d, 0x1d1d1d1c1c1c]
def goalM : Nat := goal_325 &&& dom_325
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe4ea86c07ca6711f5fa65bc8
  | 3, 0 => 0xe4ea86c07ca6711f417d8ebf
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe220b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc00000020002000400040000003000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_325 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_325 == dom_325) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_325 goalM u ys) : RunD dom_325 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_325 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_328 : Nat := 0x3000300000000000
def goal_328 : Nat := 0x1000200000000000
def roots_328 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_328
def pairsG : List (Nat × Nat) := [(44, 60), (44, 45), (61, 60), (61, 45)]
def r1sG : List Nat := [0x2c, 0x2c, 0x3d, 0x3d]
def r2sG : List Nat := [0x3c, 0x2d, 0x3c, 0x2d]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3d3d3d2d2d2d, 0x3d3d3d3c3c3c]
def goalM : Nat := goal_328 &&& dom_328
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x618b49a13047f1b916fd0b58
  | 3, 0 => 0x618b49a116fd0b5813a5b503
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8242e2
  | 3, 0 => 0x8238b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000000020002000000000004000400000000000000300000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_328 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_328 == dom_328) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_328 goalM u ys) : RunD dom_328 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_328 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_328.map (· &&& dom_328)).sublists.all
  (rootCheck dom_328 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_328 roots_328 goal_328 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_328

theorem low_328 : Lower dom_328 roots_328 goal_328 4 := S_328.noCircuit

def dom_329 : Nat := 0x3000300030003000
def goal_329 : Nat := 0x1000200010002000
def roots_329 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_329
def pairsG : List (Nat × Nat) := [(44, 60), (12, 28), (44, 45), (12, 13), (61, 60), (29, 13), (61, 45), (29, 28), (12, 60), (12, 45), (44, 28), (29, 45), (44, 13), (29, 60), (61, 28), (61, 13)]
def r1sG : List Nat := [0x2c, 0xc, 0x2c, 0xc, 0x3d, 0x1d, 0x3d, 0x1d, 0xc, 0xc, 0x2c, 0x1d, 0x2c, 0x1d, 0x3d, 0x3d]
def r2sG : List Nat := [0x3c, 0x1c, 0x2d, 0xd, 0x3c, 0xd, 0x2d, 0x1c, 0x3c, 0x2d, 0x1c, 0x2d, 0xd, 0x3c, 0x1c, 0xd]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d0d0d0d, 0x3d3d3d0d0d0d, 0x1d1d1d1c1c1c]
def goalM : Nat := goal_329 &&& dom_329
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xda3eed36
  | 3, 0 => 0x7a138eb905278d4d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000c00000020002000200020004000400040004000000300000003000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe8f0e8f0170f170f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x65939a6c65939a6c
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
  | 2, 0 => 0x30b6853f
  | 3, 0 => 0x6c7fdbed30b6853f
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
  | 0 => checkCutEntry dom_325 roots_325 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_329 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_325 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_329 == dom_329) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_329 goalM u ys) : RunD dom_329 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_329 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_335 : Nat := 0x303000003030
def goal_335 : Nat := 0x203000002000
def roots_335 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_335
def pairsG : List (Nat × Nat) := [(44, 45), (4, 36), (5, 13), (12, 13), (5, 37), (44, 36), (4, 37), (12, 45), (4, 13), (5, 45), (44, 37), (12, 36), (5, 36), (44, 13), (4, 45), (12, 37)]
def r1sG : List Nat := [0x2c, 0x4, 0x5, 0xc, 0x5, 0x2c, 0x4, 0xc, 0x4, 0x5, 0x2c, 0xc, 0x5, 0x2c, 0x4, 0xc]
def r2sG : List Nat := [0x2d, 0x24, 0xd, 0xd, 0x25, 0x24, 0x25, 0x2d, 0xd, 0x2d, 0x25, 0x24, 0x24, 0xd, 0x2d, 0x25]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c242424]
def goalM : Nat := goal_335 &&& dom_335
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa9fac21f538cee82
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000030000000300080800000808101000001010
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2421aca91214edeb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdef3638de7dd1822
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_335 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_335 goalM u ys) : RunD dom_335 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_335 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_335.map (· &&& dom_335)).sublists.all
  (rootCheck dom_335 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_335 roots_335 goal_335 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_335

theorem low_335 : Lower dom_335 roots_335 goal_335 4 := S_335.noCircuit

def dom_343 : Nat := 0x3030000030300000
def goal_343 : Nat := 0x1030000010000000
def roots_343 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_343
def pairsG : List (Nat × Nat) := [(21, 53), (20, 28), (20, 52), (61, 60), (61, 53), (29, 28), (20, 60), (20, 53), (21, 52), (29, 53), (21, 28), (29, 60), (61, 28), (61, 52), (21, 60), (29, 52)]
def r1sG : List Nat := [0x15, 0x14, 0x14, 0x3d, 0x3d, 0x1d, 0x14, 0x14, 0x15, 0x1d, 0x15, 0x1d, 0x3d, 0x3d, 0x15, 0x1d]
def r2sG : List Nat := [0x35, 0x1c, 0x34, 0x3c, 0x35, 0x1c, 0x3c, 0x35, 0x34, 0x35, 0x1c, 0x3c, 0x1c, 0x34, 0x3c, 0x34]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1d1d1d1c1c1c, 0x3d3d3d1c1c1c, 0x3d3d3d343434]
def goalM : Nat := goal_343 &&& dom_343
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdffd48281c2da791
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000000000030000000300000008080000080800001010000010100000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3018ba38ff3900c6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xebdd5c6a0291fd6e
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_343 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_343 goalM u ys) : RunD dom_343 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_343 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_343.map (· &&& dom_343)).sublists.all
  (rootCheck dom_343 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_343 roots_343 goal_343 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_343

theorem low_343 : Lower dom_343 roots_343 goal_343 4 := S_343.noCircuit

def dom_347 : Nat := 0x30303030
def goal_347 : Nat := 0x10002000
def roots_347 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_347 : Lower dom_347 roots_347 goal_347 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30003000, 5, 13)] (by decide +kernel) (by decide +kernel) low_325

def dom_351 : Nat := 0x3030303000000000
def goal_351 : Nat := 0x1030203000000000
def roots_351 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_351 : Lower dom_351 roots_351 goal_351 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300000000000, 36, 44)] (by decide +kernel) (by decide +kernel) low_328

def dom_352 : Nat := 0x3030303000000000
def goal_352 : Nat := 0x1030203000000000
def roots_352 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_352
def pairsG : List (Nat × Nat) := [(44, 60), (44, 45), (61, 60), (44, 36), (61, 45), (61, 53), (44, 37), (44, 52), (61, 37), (61, 52), (44, 53), (61, 36)]
def r1sG : List Nat := [0x2c, 0x2c, 0x3d, 0x2c, 0x3d, 0x3d, 0x2c, 0x2c, 0x3d, 0x3d, 0x2c, 0x3d]
def r2sG : List Nat := [0x3c, 0x2d, 0x3c, 0x24, 0x2d, 0x35, 0x25, 0x34, 0x25, 0x34, 0x35, 0x24]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x2c2c2c242424, 0x3d3d3d242424, 0x3d3d3d252525]
def goalM : Nat := goal_352 &&& dom_352
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd10b6e51
  | 3, 0 => 0xb538769f952c61e38a38aa2b6ec29626618b49a13ee761eb
  | 4, 0 => 0xc83a8ea69450fc93804e251a5f9c07c831a4445b0a326d20
  | 5, 0 => 0xd5b7bfc2
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x322
  | 3, 0 => 0x84339413b963a83305029403
  | 4, 0 => 0xa97640a94309703a9714ba97497104
  | 5, 0 => 0xa973
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0808000000003030000000000000c000c000000000030000000000000008080808000000002020000000000000800080000000000101010100000000040004000000000000303030000000000000c0c000000000000300000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb34b34fffb34b34b34b344cb4cb4cb4cb4cb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7f76a5017005572420012a8d005ffa95a012
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 4 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x4ad0b968
  | 3, 0 => 0xf399a047d5b7bfc2af5e4b059b5b738c804e251a52bfbb3a21830a1e
  | 4, 0 => 0xf0c50e34d5b7bfc28836d7e035bfe6d12c8e64e2162aec1903a3c155
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x0
  | 3, 0 => 0x36f2
  | 4, 0 => 0x408
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_328 roots_328 4 s ws hint
  | 1 => checkCutEntry dom_351 roots_351 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_352 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_328 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_351 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_352 == dom_352) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_352 goalM u ys) : RunD dom_352 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_352 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
def RootG (s : Nat) := ((roots_352.map (· &&& dom_352)).sublists.all
  (rootCheck dom_352 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_352 roots_352 goal_352 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_352

theorem low_352 : Lower dom_352 roots_352 goal_352 6 := S_352.noCircuit

def dom_353 : Nat := 0x3030303030303030
def goal_353 : Nat := 0x1030203010002000
def roots_353 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_353 : Lower dom_353 roots_353 goal_353 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303000000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_352

def dom_354 : Nat := 0x3030303030303030
def goal_354 : Nat := 0x1030203010002000
def roots_354 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_354
def pairsG : List (Nat × Nat) := [(44, 60), (21, 53), (12, 28), (20, 28), (44, 45), (4, 36), (5, 13), (12, 13), (5, 37), (20, 52), (61, 60), (44, 36), (29, 13), (61, 45), (61, 53), (29, 28), (12, 60), (20, 60), (4, 28), (4, 37), (5, 53), (12, 45), (4, 13), (5, 45), (20, 53), (4, 52), (21, 52), (29, 53), (20, 36), (44, 28), (44, 37), (21, 13), (12, 36), (29, 45), (5, 36), (44, 13), (21, 37), (21, 28), (44, 52), (29, 60), (61, 37), (61, 28), (61, 13), (61, 52), (4, 60), (4, 45), (4, 53), (5, 52), (12, 37), (20, 37), (20, 13), (21, 45), (44, 53), (5, 28), (21, 60), (12, 52), (29, 52), (21, 36), (29, 37), (61, 36), (20, 45), (12, 53), (5, 60), (29, 36)]
def r1sG : List Nat := [0x2c, 0x15, 0xc, 0x14, 0x2c, 0x4, 0x5, 0xc, 0x5, 0x14, 0x3d, 0x2c, 0x1d, 0x3d, 0x3d, 0x1d, 0xc, 0x14, 0x4, 0x4, 0x5, 0xc, 0x4, 0x5, 0x14, 0x4, 0x15, 0x1d, 0x14, 0x2c, 0x2c, 0x15, 0xc, 0x1d, 0x5, 0x2c, 0x15, 0x15, 0x2c, 0x1d, 0x3d, 0x3d, 0x3d, 0x3d, 0x4, 0x4, 0x4, 0x5, 0xc, 0x14, 0x14, 0x15, 0x2c, 0x5, 0x15, 0xc, 0x1d, 0x15, 0x1d, 0x3d, 0x14, 0xc, 0x5, 0x1d]
def r2sG : List Nat := [0x3c, 0x35, 0x1c, 0x1c, 0x2d, 0x24, 0xd, 0xd, 0x25, 0x34, 0x3c, 0x24, 0xd, 0x2d, 0x35, 0x1c, 0x3c, 0x3c, 0x1c, 0x25, 0x35, 0x2d, 0xd, 0x2d, 0x35, 0x34, 0x34, 0x35, 0x24, 0x1c, 0x25, 0xd, 0x24, 0x2d, 0x24, 0xd, 0x25, 0x1c, 0x34, 0x3c, 0x25, 0x1c, 0xd, 0x34, 0x3c, 0x2d, 0x35, 0x34, 0x25, 0x25, 0xd, 0x2d, 0x35, 0x1c, 0x3c, 0x34, 0x34, 0x24, 0x25, 0x24, 0x2d, 0x35, 0x3c, 0x24]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x1d1d1d0d0d0d, 0x3d3d3d0d0d0d, 0x1d1d1d1c1c1c]
def goalM : Nat := goal_354 &&& dom_354
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | 4 => 37
  | 5 => 53
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x60d3576d
  | 3, 0 => 0xccd85a7b
  | 4, 0 => 0xfebd4a52e6c0bd77d57e6d82a780e395a69084ab9eb58c0d905e66dd8626ce3b804b45237bcca722762c34b87326941b6ceda44c5d2590dc50e4070b4b36730c4a56303f42050435403399ed3caa755c392b5273381180d7316ebd7b2da6438e2cdefb702b985b182ae2877d2a7186c5272cf611268d64fe25bfc10019db400b18022d9a1650c7c210612a930ed35fcc0bc2625b
  | 5, 0 => 0xe5c72483d3fb2749cb92411cc5d55941c2a1703cb3fec3aca9128732a780e395a75b9f14a17703319e1149669d0eeb0296ea9cdb9599a651922183e47bcca722786db63d70e69be36e21022b67fcb40464ac65b458b8f6a75727530a545f7c7e4e3682954cdebe4b4c3c9cd74bcf8ac249bcd9124948d49b48587b1044e1f7dc402b6d6f3a86bf9836a305252b985b182b5b2e3e270cbfc425c3c86f23da0b7422c05bdc212eb83f1d4eb4001bc68d26196a92391404dda81248bf8211b07f150ef6a8b309681ef60918a12e089d845a028aca62
  | 6, 0 => 0xe3ccf53bd6627b43b3b261f5add45a70a4dc99217ee671995278f2ef34014145310e207c2b5138a10918a12e0513586e
  | 7, 0 => 0x4948d49b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 16
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x2062
  | 3, 0 => 0x2b3013
  | 4, 0 => 0x61108149cf143486044549d82c449d114149e12c546080c04a182c147c814049da608460f0c049d859049ce1414ad82c149e32854ad52c84
  | 4, 1 => 0x9d854c49e160b49e120549e540549d838149d11c549d830149ce1434a1114149d820149d824349d850149c814349d82c74a983814a585484
  | 4, 2 => 0x60e04049cb143402b38139d82034ad13814
  | 5, 0 => 0x9db6152d67758443502b7d821277d854b50276152d276112c359d838305677d12c55018441012799f60859d84d105677db60859df60b15409df60849df61645409df6144
  | 5, 1 => 0x9df55115409d544549e47d839677db2c559d844e05409d82c34ad8443056795855159df61135409df2c549df61721676582c35027718451f6d82c0502744505009df60c4
  | 5, 2 => 0x6110c101677d820350276080d009d854e49d8491056789f60b50277d415009d83c349d82c305677de608502760e052761544e59e57d115677d444559d844f0d677d82055
  | 5, 3 => 0x9e561049df60e0d674450c159df4501540a184414
  | 6, 0 => 0x277d1152795f61159df6d82d409df60b49df61115677d844b59e67d845409df60e49d844305677d845050277d821277d844e5
  | 7, 0 => 0x9df6114
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x800080808000808200020002000200080000000800000010301030103010304040404040404041010000010100000400040404000404100010001000100000c0c0c000c0c0c003030300000300000c000c000c000c00203030002030300000c0c00000c0c00003000303030300000c0000000c000000000030303030
  | 1 => 0xc0c00000c0c00003030000000000000c080c080c080c083020000030200000c040c040c040c043010000030100000c000c0c0c000c0c3000300030003000c000c00000000003000200030002000c0000000c00000020302030203020308080c0c08080c0c20203020202030208080808080808082020000020200000
  | 2 => 0xc0c0c0c0c000c003030303020002000c0c0c0c040004003030303000003000c0c0c0c000000003030300030303000c0c08080c0c08083030200030302000c0c04040c0c04043030100030301000c0c000c0c0c000c3030003000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcd208f860890f5408d000f820800f4008d000f820800f40072fff07df7ff0bff30977049736f0abd100600001102020820917049626d08b5209100496021089572fff07df7ff0bff2091004960210895526ef03497de036a62f9f07de6fd09f760b1f04d62fd09f5f7fff0ffffff9bff2091004960210895f7eff0b79fff93ee
  | 1 => 0x9f4e0fb29d02f60a08000f0000006400eff98fffecb1fdd78f480fb28c00f402bd977fcb7b6ffebd9d060f821902f608edb1ffcf6afdfdf5ad910fcb6821fc9508100f4860006c118d000f820800f4008d000f820800f400df6effb69fdef76aeff9ffffeefdfdf7eff98fffecb1fdd7cf688fb68c90f5428f480fb28c00f402
  | 2 => 0xad910fcb6821fc958d100fca6800fc1128910f4960216c9528910f4960216c9508100f4860006c11bfdf0ffbfd23fe9fdf6e8fb69d92f74a9f4e0fb29d02f60abfdf7ffbff6ffebfbfdf0ffbfd23fe9fdf6effb69fdef76a08000f0000006400
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x140f251ac0e831d0100c240a80e030d00000000000000000eff3dbf57f1fcf2fcbe09ae536078e2d41e09ae02607860dca6012a530078c2d406012a02007840dbf9fed5fdff87bf2bf9fed5fdff87bf2af93c9555f184b22be1f651fd9f879f29e0f251fd0e839f0102c262aa0e4b0dc100c240a80e030d000240628a04490cc
  | 1 => 0x61f0dae02f17c60f61d0d8c00f134603747f77bae9fff5df607052a02917c40fdbecbeefb6e7befd41e09ae02607860dde6f37bff0efbdfd506c36aaa0e7b4dd5048308200a32411506c36aaa0e7b4dd406012a02007840dbf9fed5fdff87bf2be1f651fd9f879f2341f651ac9f871d2341f651ac9f871d22010400009104002
  | 2 => 0xffffffffffffffffffdffddfdffb7ff3fffbfbf77fbfef3fffdffddfdffb7ff3ffdbf9d75fbb6f3371fcfeeaaff7f6df75fffffaeffff7df71fcfeeaaff7f6dfebf0dae53f17ce2f61f0dae02f17c60feff3dbf57f1fcf2fefd3d9d55f1b4f23
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6102000000510600000041070000004106000000210700000021060000002105000000210200000000070000000006000000000500000000040000000003000000000200000000010000000000
  | 1 => 0x280620600028042060002802206000240820600018022060001006206000084820700000491060000048106000000a106000000a10500000091060000008106000000610700000061060000006105
  | 2 => 0x91018043065002804306002340620600230052060014002207001300a2060013002206001200620600120042060012002206000480420700044062070003848206000380420600034062060003049206
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 44 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 12 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 44 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 44 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 44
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
  | 3 => 4
  | 4 => 82
  | 5 => 121
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd57e6d82b053ac25703d14122a87bb8a
  | 4, 0 => 0x857b6d927f98f76f709c57ac6fc6911668b7c7b368396d4e66fe071d65eff46d6543326663f579ac6319e5565e98b7485d6016cc555a26dc554829de517605154f1589a14eae1c854b1c372149b41cf64948d49b4659c55e461c988444ddf0ff42d2666141dfbfb43eefb82e3e501a333bf022853950f9be36000c69356cd7f734c1190134014145325569a92f66ee7a2b880ac02b5b2e3e2a4c424423da0b74237666d322b5ab02221551dc212eb83f1fff8e321dd95a871d4c34a818b581ba17fa4ddb168b4db21404dda8106948d10e4315260cf8074f0918a12e08f4f04d07537f900525dad20510ce8603f6b97003bec07d028aca62009f6aa900888ec9
  | 4, 1 => 0xe46d8a92e3ccf53bdfaf3e8ed6b2c05acf2d4007c2a1703cc21d095ab30be245b1ac0721add45a70a55b23eba4aac3759d0eeb02968e1168932222ee8b13e371871d27ea86aae361
  | 5, 0 => 0x509415844ec2ab8b4cdebe4b4950a1494948d49b461dc8524612a2e745c3f03244e6c7a3419eba4d412579373f93d59a3d37a5333d315f993ca03fd33c1863353bcba37f3aee01183aa39a5b3937822c3828676036dd3d26340141453259de60310e207c30c4fda02fae49f62d6484a52cb90a442a8d6cbf29f79eb0297dca1528ba368327cd3c51237a6db022c05bdc21dfa6a820373021202223d52002453a1fd4c2b41f964be91e9a2d611c530e5a1b505f101af8827e1aaef21b193e4cc618c797ca1836f6f01609a54b12a3aa56115fd77a0fcb55670a4c29380a26a2d50655507505c14ad90458217a040424e50272814801ec076a01d714c901140e5b
  | 5, 1 => 0xfe8e5f81f123e589f11f79afebe70bddea8a03ccdd39b7b5d7246073ce73cc3bbfbc18c4bf9e0367bd0a23fbb778e987b6d93bacb5bb9f82b429fbe5b423d570b3b261f5ae41dbd1aa10184ba998038ea5355934a4dc9921a01f79bb9c6132ba9acf3fc59411a79192a5de159234e9a48fdcbe768ad96d73850e246c7ee671997e2b3aa5789971057836e62b752fea827213f2b271955f0870b9f9b86fca97f36d3a5d356cd5d7f16c875a646b0f9c2569bf71d469a70fd4684d5b9f67fcb4046781980a66bd986b63ed4d2e629b564061ed42d8616b1aad5e1e8ee85c9d186e59531e73
  | 6, 0 => 0xcc3977cbab3fcf9285122b4981ceedba640a3ee15a2e5af94948d49b199fb4d0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xbaebcf
  | 4, 0 => 0x8422027277402436e3b5eb1a2684061cf888102a8298418200d3c13259e93c39d9860866002a82084add11f6de024a5c
  | 4, 1 => 0x1210176a9c43cb29190f12eaaa
  | 5, 0 => 0xcc1061c24d13295d70821834c145604a01710a2440980170115810962813115d154429628200010a3860c1316580282
  | 5, 1 => 0x115020450d120644c1805d74404e91944915860440800c22ca06a10259631844ca5710310144310ca820d4
  | 6, 0 => 0x1861861861c6
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 4 s ws hint
  | 1 => checkCutEntry dom_116 roots_116 4 s ws hint
  | 2 => checkCutEntry dom_329 roots_329 4 s ws hint
  | 3 => checkCutEntry dom_335 roots_335 4 s ws hint
  | 4 => checkCutEntry dom_343 roots_343 4 s ws hint
  | 5 => checkCutEntry dom_347 roots_347 5 s ws hint
  | 6 => checkCutEntry dom_352 roots_352 6 s ws hint
  | 7 => checkCutEntry dom_353 roots_353 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_354 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_329 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_335 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_343 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_347 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_352 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_353 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_354 == dom_354) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_354 goalM u ys) : RunD dom_354 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_354 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 53 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 53 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
def RootG (s : Nat) := ((roots_354.map (· &&& dom_354)).sublists.all
  (rootCheck dom_354 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_354 roots_354 goal_354 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_354

theorem low_354 : Lower dom_354 roots_354 goal_354 8 := S_354.noCircuit

def dom_493 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_493 : Nat := 0x5070607050406040
def roots_493 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_493 : Lower dom_493 roots_493 goal_493 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 4, 6)] (by decide +kernel) (by decide +kernel) low_354

def dom_575 : Nat := 0xff00ff00ff00ff
def goal_575 : Nat := 0x7f007f004c004c
def roots_575 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_575 : Lower dom_575 roots_575 goal_575 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 6, 7)] (by decide +kernel) (by decide +kernel) low_258

def dom_596 : Nat := 0xff00ff00ff00ff00
def goal_596 : Nat := 0x5f006c005f006c00
def roots_596 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_596 : Lower dom_596 roots_596 goal_596 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 12, 13)] (by decide +kernel) (by decide +kernel) low_260

def dom_617 : Nat := 0xffff0000ffff
def goal_617 : Nat := 0x6c7f00006c4c
def roots_617 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_617 : Lower dom_617 roots_617 goal_617 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 6, 7)] (by decide +kernel) (by decide +kernel) low_289

def dom_625 : Nat := 0xffff0000ffff0000
def goal_625 : Nat := 0x5f7f00005f4c0000
def roots_625 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_625 : Lower dom_625 roots_625 goal_625 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000, 22, 23)] (by decide +kernel) (by decide +kernel) low_291

def dom_633 : Nat := 0xffffffff
def goal_633 : Nat := 0x5f4c6c4c
def roots_633 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_633 : Lower dom_633 roots_633 goal_633 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 6, 7)] (by decide +kernel) (by decide +kernel) low_298

def dom_636 : Nat := 0xffffffff00000000
def goal_636 : Nat := 0x5f7f6c7f00000000
def roots_636 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_636 : Lower dom_636 roots_636 goal_636 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000, 38, 39)] (by decide +kernel) (by decide +kernel) low_301

def dom_637 : Nat := 0xffffffffffffffff
def goal_637 : Nat := 0x5f7f6c7f5f4c6c4c
def roots_637 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_637
def pairsG : List (Nat × Nat) := [(44, 60), (0, 32), (4, 6), (17, 19), (16, 48), (1, 33), (21, 53), (41, 57), (12, 28), (20, 28), (44, 45), (9, 11), (41, 43), (12, 14), (44, 46), (0, 2), (4, 36), (5, 13), (40, 42), (9, 25), (20, 22), (12, 13), (17, 25), (8, 24), (40, 56), (5, 37), (16, 24), (1, 3), (8, 10), (17, 49), (9, 13), (16, 18), (41, 45), (20, 52), (29, 25), (47, 43), (23, 22), (15, 13), (61, 60), (44, 36), (55, 53), (29, 13), (61, 45), (31, 30), (63, 62), (7, 3), (39, 35), (63, 59), (39, 37), (7, 6), (47, 46), (15, 11), (41, 33), (61, 53), (55, 54), (47, 45), (29, 28), (31, 27), (15, 14), (39, 38), (61, 57), (23, 19), (55, 51), (40, 32), (0, 18), (0, 36), (4, 38), (17, 27), (9, 45), (9, 27), (16, 22), (16, 49), (8, 13), (1, 37), (1, 19), (12, 60), (20, 60), (8, 26), (40, 58), (0, 10), (16, 26), (4, 28), (4, 37), (12, 46), (40, 43), (17, 51), (0, 6), (5, 53), (0, 24), (0, 33), (16, 25), (4, 14), (16, 52), (8, 25), (40, 57), (20, 54), (1, 11), (12, 45), (8, 56), (9, 43), (40, 60), (16, 56), (8, 11), (1, 25), (0, 34), (4, 13), (4, 22), (44, 62), (5, 45), (20, 53), (8, 42), (9, 57), (0, 3), (0, 48), (17, 57), (17, 53), (20, 30), (8, 28), (16, 19), (16, 28), (16, 50), (1, 35), (41, 59), (12, 30), (40, 45), (8, 14), (40, 46), (4, 52)]
def r1sG : List Nat := [0x2c, 0x0, 0x4, 0x11, 0x10, 0x1, 0x15, 0x29, 0xc, 0x14, 0x2c, 0x9, 0x29, 0xc, 0x2c, 0x0, 0x4, 0x5, 0x28, 0x9, 0x14, 0xc, 0x11, 0x8, 0x28, 0x5, 0x10, 0x1, 0x8, 0x11, 0x9, 0x10, 0x29, 0x14, 0x1d, 0x2f, 0x17, 0xf, 0x3d, 0x2c, 0x37, 0x1d, 0x3d, 0x1f, 0x3f, 0x7, 0x27, 0x3f, 0x27, 0x7, 0x2f, 0xf, 0x29, 0x3d, 0x37, 0x2f, 0x1d, 0x1f, 0xf, 0x27, 0x3d, 0x17, 0x37, 0x28, 0x0, 0x0, 0x4, 0x11, 0x9, 0x9, 0x10, 0x10, 0x8, 0x1, 0x1, 0xc, 0x14, 0x8, 0x28, 0x0, 0x10, 0x4, 0x4, 0xc, 0x28, 0x11, 0x0, 0x5, 0x0, 0x0, 0x10, 0x4, 0x10, 0x8, 0x28, 0x14, 0x1, 0xc, 0x8, 0x9, 0x28, 0x10, 0x8, 0x1, 0x0, 0x4, 0x4, 0x2c, 0x5, 0x14, 0x8, 0x9, 0x0, 0x0, 0x11, 0x11, 0x14, 0x8, 0x10, 0x10, 0x10, 0x1, 0x29, 0xc, 0x28, 0x8, 0x28, 0x4]
def r2sG : List Nat := [0x3c, 0x20, 0x6, 0x13, 0x30, 0x21, 0x35, 0x39, 0x1c, 0x1c, 0x2d, 0xb, 0x2b, 0xe, 0x2e, 0x2, 0x24, 0xd, 0x2a, 0x19, 0x16, 0xd, 0x19, 0x18, 0x38, 0x25, 0x18, 0x3, 0xa, 0x31, 0xd, 0x12, 0x2d, 0x34, 0x19, 0x2b, 0x16, 0xd, 0x3c, 0x24, 0x35, 0xd, 0x2d, 0x1e, 0x3e, 0x3, 0x23, 0x3b, 0x25, 0x6, 0x2e, 0xb, 0x21, 0x35, 0x36, 0x2d, 0x1c, 0x1b, 0xe, 0x26, 0x39, 0x13, 0x33, 0x20, 0x12, 0x24, 0x26, 0x1b, 0x2d, 0x1b, 0x16, 0x31, 0xd, 0x25, 0x13, 0x3c, 0x3c, 0x1a, 0x3a, 0xa, 0x1a, 0x1c, 0x25, 0x2e, 0x2b, 0x33, 0x6, 0x35, 0x18, 0x21, 0x19, 0xe, 0x34, 0x19, 0x39, 0x36, 0xb, 0x2d, 0x38, 0x2b, 0x3c, 0x38, 0xb, 0x19, 0x22, 0xd, 0x16, 0x3e, 0x2d, 0x35, 0x2a, 0x39, 0x3, 0x30, 0x39, 0x35, 0x1e, 0x1c, 0x13, 0x1c, 0x32, 0x23, 0x3b, 0x1e, 0x2d, 0xe, 0x2e, 0x34]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x70707020202, 0xf0f0f020202, 0x171717020202]
def goalM : Nat := goal_637 &&& dom_637
def NN : Nat → Nat
  | 4 => 11
  | 5 => 113
  | 6 => 104
  | 7 => 33
  | 8 => 10
  | 9 => 3
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdfaf06decebe0d29be5cee8bb533a03baa80a5b1953318b594587dd15d60900f490869c345b4370b2ad6fda3
  | 5, 0 => 0x8b33bb738af9f8858a879ea38a51894389aa996b86a77d128511095d83eb3fda83090daa825c91947ede2a1d774b3d067619a70b75965caa72b73c16706d96f8706b78eb6eccfe05666471f76265d7f85f9ee4025a6f0ae956659a1555e5e89e55329f1c51b23ea64ed72ff34ed4f46c4e48191a4df4fdc34d224f974c401d67481539da462056fc430eff68408ab09a3d1d172a3a7cce2033cd4ab431c263e03098b79b2f381b102cbe92092c6535642b3173bb2b1a31b42a6288ba2736d803229d5702218c4d151d1d23fc1c4b62001b645d69190ff33015530dec13bdaabb0fd6074d0d6f13390cea34770c752f220c4304240b6425350b4606580799f64f
  | 5, 1 => 0xfe90dd14fc07488dfb00cd94f7119347f3999877f15df228f01a7e63e8dacafde4c7f3cfe24702eddf5b0803df338c41de23821ed9de76dfd7dac7d1d7611f3bd5ac3edfd49b34f2d32c8608ce9d8634c90b6461c52c438ec28774cdc03f3148bffe6e1cbf35b800bbbe1628bb34d23abae0135ab99a5be4b9773a08b3a7c886ad474753ac5f4ceda724ac5da595ee48a12220659fdf3a4c9b39313d9ab0dceb9a1367ba9931358a950651fd947cdc309242741e90e868a190c885a98cc551328bf3b155
  | 6, 0 => 0x8e2076278b14e4b087f2b89e86e1aeb184508b797e0f60f77c20e71f7beeff256be0d5a36884b50867e7391766d2329765ac691464ca36e460f77c4e60f2f4815fddf4d758da34cb57a44dad561290f753689a2452839d3c51b9518b4f6e8a2b4bba3e9749b5ccf74882f468455836914488eddd43d9e6933d4072443bb593d63518c1553452311c311e48d42d9de26c2c6d5dd42b3559ac2a0f9029292d5df927eb5d4327dcd66926073a75224f7c42211377c41e48ba881cffe3e71c442d4b1b2e9902164535f41636829d12ecdcb410ba8b460fd6ee690f6c764c0eaafd520d03ed8c0bde24090b4ac127082c625d0677820105a44fe000e19a19008e92d9
  | 6, 1 => 0xffcb510bff68c956fe869726fa5bb399f882d572f866d0bbf00f348cef9aec07ed7d7766e613c473e31f3997e280c236df7c45b1dd8443a8dcd821e8dc55daf2d9935689d86d8d06d78b5ad6d1a5eb37c98c95dfc36ec58bc1b9e52fbf34437fbaab2c84b6e3be74b2997f71b1d64ceeb05c6f6cac2f2c48a985deffa892c63da5e01236a1108d4e9f704aac9822bde996ee405f96070468948d7cac941ba51a
  | 7, 0 => 0xf6bfb092ed15131bea4a55dfe364c293dd568f7cd8fd5010cc18e9bfc5335673bc698643b8bdfbc0b2155fcaaf2f98bea8577649a3c51b9b9ea725c19855d50a958e313691c2bf70851efd9c7b313415791e54c874005eee608f1803505226d0451ff01f3b7d4d642cf917a524dbd02222142c4e1dbaece21cffe3e711a4f8b410d68691
  | 8, 0 => 0xdcd821e8cb5387c3c1959e42aef7524c981a85169134f1ca84508b7979cd3ffc5dc45ac706533b14
  | 9, 0 => 0xf61649e1b158ad0f505226d0
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 53
  | 9 => 53
  | 10 => 46
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x88ed99a48ec4b074a2c989648f1599249ac9896490dd118464c4b0249109992490c989a48ecd792490c96124
  | 5, 0 => 0x9add11610b35ca2343165376288b2c764b0b1258f099b124aed622240966b7627cb2c76e88a085011d9312c91d7ac445966376288b2b7445840258f098a02cae511a180963b744588ac784c53965
  | 5, 1 => 0x8ee561a1eaedd1a1e3163b144586acd70b111a58ed18a22cb1d93134595b921e305abb74cd11a56e9511218b35dac44495112182c32bb748890c58ebd62224b1dda644495c2c446812c78a8890c5
  | 5, 2 => 0x8edd11a30b1dd921e3163b8444862c76288b0958ec57a22cb1ddb3444963b144581ac86ec4b0f5848890c16b11da234316431445832c784ccb1258ec55161eb218ae445963b12c3c32c762b8b0f5
  | 5, 3 => 0x8ec51140cadd8961e0963a2343022c762b911458f0d11a18b1dba2305958aa445812b14458302562b911604b1e0b144595cac446812c884c511658edd9312cb1e1312c3d63ac44482ac77ec51165
  | 5, 4 => 0x84c511604b1d8a22c155da2243012cd6ec4b0f576e962224b358aa445963c5588892cd6288b0659ac57222cb35cac44695bb1445cb2c76ec4a0f58ee532234b1d8961e355bb144580ac76eb11135
  | 5, 5 => 0x8ee4d0f18b1e12c4e4963a22c2032b76288a02588ed62234b3613144595bb1445802c76291116596dd8a22cb35da2243163b26288b2c7728890c576e961a1eadd8a3445963c26288a2b76288b0e5
  | 5, 6 => 0xa4d98a22cadd8961e3963c2445842c770b0d0f58f098a734add322242d63b262b092c780c511658eed6121eb35bb1425966b76288a2c76ec511358ee162224b3dbb144596437445842c76e587885
  | 5, 7 => 0x4e6ec51165
  | 6, 0 => 0x8edd11c34599bb1588890268edd8ab4459a3b7585890f66e88d12182da3b76288f1668edd6274449a6b762b111668eb15222c49a3ac44589066a51dbb1445980486ec51165011dbb12c3d63b7444880c68f098ac4449804762a91165
  | 6, 1 => 0x8eed11a3231a3c25888b1268edd89a2c3da3b7629d11a69add8ac4449a3b15488d1668ec511a2c19a3b15c88d1668edd8ac4441804784c511658edd8a23e59a3b74470d0a6011dda2243163b7628890c68ef1bac4469a3b762c11166
  | 6, 2 => 0x9add6222c49a3b7444860a68edd9b14449a3b7447090c60135bb1445963c26288d1668edd1162431a3b76ab111268eed11a24319bac445890268edd8a24059a3b75ab11106011dbb1445163b7629d116600dd8a22c0963b75a8890c6
  | 6, 3 => 0x8f09bb14459a3b76688b126011dba22c2140477288d0c58edd6222a49a6b76288d1666e88e1b3431a3bd6eb1112600edd2c446963b76cc511666ec511a2c09a3b762a911668edd8a22c19a3b762b911668edd6222421a4476ec51166
  | 6, 4 => 0x8ec56222c19a8375888b1268edd11a2c21a3b76288b0f68ef5bb14459a6c76ec511668edd11a2831a3bb5888d196011dc2c446963b76a88d166931dbb14459804758a911a58ef9bb14459a3b76288b026011ddac444963c66eb11126
  | 6, 5 => 0x8edd11218218037444860b58f098ac4459a3b762a111668edd8ac243da3b7445090c68edd11a2a31a3bb588890c68ec562a4449a3b1588890668ec572c4449a3b7446880c68edd6223849a43762b111668edd8ac2c3da3bb5888d126
  | 6, 6 => 0x8edd8ac445180476288b065011d8ae4459404772b111a56ec56222c09803b7488d0c58edd8a242599bac4470d9a6
  | 7, 0 => 0x11dbb15888930076e9629447580476eb562234c023b758889106011dbb15888b300011ddac446940476eb111a2ac023b75888d106011dba2344863008edd622342180476e88d0c14c023b74470d0c6011dba2345863008edd6223451803b74a511d18c000476e8890c5
  | 7, 1 => 0x23bb446862808edd8a2343180476ec511a2cd1dbac4470d0c78edd622345863808edd622243180476eb111624d1dbb15888d12700023b76288b28000dd11a182d40476eb562224c023bb5888d0c68edd622344883c76ec56223459c0476eb111a14c023b75888e1a6
  | 7, 2 => 0x11dbac446890c7
  | 8, 0 => 0x8edd11a18a01ba9447460b68eed629447463808edd622344980476eb111a18c023b75888d16600023b7588892808eed629447580476ec562234c023bb5288e8c6
  | 9, 0 => 0x8edd4a23a31a3b758a511d18e000476eb111a5
  | 10, 0 => 0x23b758a511d6
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x33333333333333333333333300000000333300003333000000ff00ff00ff00ff00ff00ff0000000000a000a000a000a0005fffff005fffff005f005f005f005f00333333003333330000ffff0000ffff0000ffa00000ffa00000ff5f0000ff5f000033330000333300000000ffffffff000000005fff5fff0000000033333333
  | 1 => 0xcc80cc80cc80cc80cc00cc00cc00cc00aaaaaaaaaaaaaaaaa0ffa0ffa0ffa0ffa0ffa0ff00000000a0a0a0a0a0a0a0a0a0a000a0a0a000a0a05fa05fa05fa05fa000a000ffffffffa000a000a000a000a0000000a00000005fff5fff5fff5fff5fa05fa05fa05fa05f5f5f5f5f5f5f5f5f4c5f4c5f4c5f4c5f005f005f005f00
  | 2 => 0xffa0cc80ffa0cc80ffa00000ffa00000ff5fff5fff5fff5fff00ff00ff00ff00ff00ff0000000000ff000000ff000000f0f0f0f0f0f0f0f0ecececececececececccecccecccecccccffccffccffccffccffccffccccccccccccffffccccffffccccccccffffffffcccccccccccccccccccccccc00000000cccc0000cccc0000
  | 3 => 0xffffcc00ffffcc00ffffa0a0ffffa0a0ffffa000ffffa000ffff5fffffff5fffffff00ffffff00ffffff00ff00000000ffff00a0ffff00a0ffff005fffff005fffff0000ffff0000ffff000000000000ffecffecffecffecffecccccffecccccffccffccffccffccffccccccffccccccffa0ffa0ffa0ffa0ffa0ffa000000000
  | 4 => 0xffffffffff000000ffffffffecccecccffffffffccccccccffffffffcccc0000ffffffffcc80cc80ffffffffcc00cc00ffffffffa0a0a0a0ffffffffa000a000ffffffff00000000ffffffa0ffffffa0ffffccffffffccffffffccffccccccccffffccecffffccecffffccccffffccccffffccccffff0000ffffcc80ffffcc80
  | 5 => 0xffffffffffff0000ffffffffffccccccffffffffff00ff00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffffffffffffff913006c7ffffffff5400081040104000903004c10104548101dc2020942110c811200646a450025883df37a19fe796cf68436112ae53827e0000000000000000484141000000000000001000008000006843611002020040ffffffffffffffff8c9f60abffffffbf83df27a19f6796cf00000002ac51823effffffffffffffff80100083fffffffffe23dfdf6bdeef378c9f60a95baffda77c20d85e609869308c9f60a953ae7d81fe23cfdf6b5eef37849c00a959adfda7fe23dfdf6bdeef37801000815baffda7abfff7efbfefbfff270a2a36fefbab7eabfff7efbfefbfff20022012fefbab7eabfff7efbfefbfff01000206fefbab7e
  | 1 => 0x6ecff938000000000000000000000000068c982800000000060c908900a006387fffff7d6a4a18e883df37a19fe796cf7fefff7eae53827e000000000000000058e5d5480000000000001000008000007fefff7c0202004000001000008000007b63ff540202004083df27a19f6796cf17ac9e6eac51823eabfff7efbfefbfff37aebe7efefbab7e000000000000000017ac9e6c00000000000000000000000013209e4400000000ffffffffffffffffe8536193ffffffff7c20d85e60986930e853619153ae7dc1ffffefffff7fffff80100083fdfdffbf7c20c85e601869308010008151ac7d817c20c85e601869308010008151ac7d81
  | 2 => 0x7fefff7c00000040000000000000000073609f5400000040ffffefffff7fffff97bc9eeffdfdffbf7c20c85e6018693097bc9eed51ac7d81540008104010400090b494c901045481000000000000000013209e440000000088103e02888e18047feffffe0233674500001000008000007fefff7c0202004000000000000000007fefff7c0000000083df37a19fe796cf6ecff93aae53827e00000000000000006ecff93800000000fe23dfdf6bdeef37eedff9b95baffda7abfff7efbfefbfff6fcffb3efefbab7e00000000000000006ecff93800000000000000000000000048c5d1080000000000000000000000006240991000000000
  | 3 => 0x1dc2020942110c877ec9f7ea450025801dc302094a110c87fefff7ea652025801dc2020942110c877ec9f7ea4500258fffffffffffffffffb73ffd7ffffffff83df37a19fe796cf7b63ff56ae53827e00000000000000005861d5400000000001dc302094a110c87b63ff56a652025883df27a19f6796cf73609f56ac51827e01dc2020942110c873609f56a4500258000000000000000050609540000000007c20d85e60986930fffffffd53ae7dc100000000000000007fefff7c000000407c20c85e60186930fffffffd51ac7d8100000000000000007fefff7c000000007c20d85e60986930fffffffd53ae7dc15400081040104000d8f5d5c901045481
  | 4 => 0x5400081040104000dbf5dfcd010454815400081040104000fffffffd010454815400081040104000fefffdf9010454815400081040104000faf5ddd9010454815400081040104000fefffdf9010454815400081040104000defddde9010454815400181040904000fffffffd030654c15400081040104000dffddfed010454815400081040104000d8f5d5c9010454817dfcf87ef4b979f8fffffffff7fe7fd983df37a19fe796cf7fefff7eae53827e00000000000000007eeffd780000000001dc302094a110c87fefff7ea652025801dc2020942110c87fefff7ea450025801dc2020942110c87be5df5ea450025801dc2020942110c87fefff7ea4500258
  | 5 => 0x55dc2830d43150c8fbf5dfdfa55456d95400081040104000fffffffd010454817c20c85e60186930dffddfed51ac7d81
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x90aeb2b677861b9291b107e767eb07f3900eb03652841a9290b105c3230104f380aea0b4758218801120014625c803d1834b250092e406c7e8736192aa11807e830a210092a40286c87141822201007200082000008402000021010002000040f343574b9a7c87d7ecdf66bbfa37fc3e83430500926004c7e8526092a811803e900a32021284039280b107a3622304727201534b0a5c83168c9f66a95a27fc267000524b081c8310048d062952267c007201534b0a5881168c9e66a95827fc261000120202040312809106a14223042228f106c12d43a569270a2a34dcfaab0c28f104c12d43a469270a28149cd8ab0c00a00280250201000100022444ea0300
  | 1 => 0x6c1048490819e028060c9808100478006c1048490819e028060c980810047800164db2cb66b407b872b9e72d6a6a1ce8934b370292e407d7e8f367b3ea33847e930a310292a40296c8f1458322010472100832020084031000a10721422204400008200000840200002101000200004093431702926005d7e8d266b3e833843e38f116c32d43a579278a2e35dcfaaf0c1000120200000110008006214022040000000000000000000000000000000000efffedfdfffffeefff7ff9debfddfbff6cbce8fd6d9ffa28172d994c17cc7bc1eff7cdfdff7bfcefff5ef8debdddfbbf6ff5cdfded7bfc6d7f4ef85c9ddcfb8d6cb4c8fd6d1bf828170c984c15cc7b81
  | 2 => 0x6cbce8fd6d9bf828172c994c15cc7bc10cbca8b4658378281320994405c803c1fff7dfffff7bfdffffdefefffdffffbf7cb4daff6d1bf938178c9e6d55ee7f815404d83e4018581010849449010454810cb488b4650378281300984405c80381f8b83e1298ce1b560de71ff3423367457f597f4b88fde77d6eefff39da36fc4c7f515f4b8879e57d6ecefe39d836fc0cef5b6d499afde6efee7ff99aba15f87eef5b6d499afde6efee7ff99aba15f87e7f515f4b8a7de77feedffeb9da37fc2e6ff14fc9ad7be56d6f4efa3cdcfefb0c6f514d498879e46d6e4ef8189814f80c47004908803840044844d008000450000d500c00802164696240981080100008
  | 3 => 0xedfeecfdfdbbfce9776c995eb5dc7bd99dfebeb6f5a77ff973e19f77e7fa07d99dfebeb6f5a37df973e09f77e5fa07d9efffedfdfffffeefff7ff9debfddfbff8fffadb4f7e77eeffb73f9d6afd983ff870ea934d2a45a86d871d1c2230100f38dfeacb4f5a77ee973619956a7d803d98fffadb4f7e37ceffb72f9d6add983ff8dfeacb4f5a37ce973609956a5d803d9850ea834d0a0588050609142210000d17ffdffffedffff7d7fefff7ddffeffcd6ffdedfdedfbfc6d7f6ef95c9ddcfbcd7ff5dfffed7bfd7d7fcefe7dddfeff8d6ff5cdfded7bfc6d7f4ef85c9ddcfb8d7cbcfaff6d9ffb3817ad9f6d57ee7fc1540cf83e409c5a1010a59549030454c1
  | 4 => 0xdfbef9bef7bf7abedbf5ddcf27cd57f3ff5fff7fdafdfffffefffffbfb37fcffff5ffd7fdafdfefffefffddbbb15fcffdf5efd3ed2bd7efffaf5dddba31554fbff1ef97fdabdfabedefdddcb33057cf3ff1ef97fdabdfabedefdddcb33057cf3d70efb3ed2bc5b96d8f5d7eb632754f3d70efb3ed2bc5b96d8f5d7eb632754f3d70ef93ed2bc5a96d8f5d5cb230554f3fdfefefffdbffff977ed9f7ff7fe7fd9efffedfdfffffeefff7ff9debfddfbffef5fed7ddafdfeeffe7ff9dabb15f8ffefffedfdfdfffeed7f6ff95ebfdcfbddefffedfdfdfbfced7f6ef95ebddcfbddcffeedbcf5bb7ced7b64d95ea5dc53d9edfeecfdfdbbfce9776c995eb5dc7bd9
  | 5 => 0xdffefdbef7bf7efffbf5dddfa7dd57fbfffffdfffffffefffffffddfbfddffffffbefbffffbffbbedffddfef77ef7ff3
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x40840000002041c000001020c000000810500000040810000001040c00000000140000000009000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x14021018000923080400041a040400020062060000c249008000223080400001a0204000000e10a00000070848000003841c000001c204000000a10400000050818000002840400000102140000008109
  | 2 => 0x340410100016020828000b01041200058082070002c041030001601080c0009118402000480820700022461008000e340808000701041400038082090001c041038000e0208180007010404000288c201
  | 3 => 0x1b004101000d5028810006a814406003540a201001aa04105000d502081c006a0104140035008209001a804103800d102081c004a808406002500420300122461008004d020820002681040c0012448201
  | 4 => 0xd0100718506808038c24340401c60e1a0200630a0d0100318386804028c0c00ac01c404004640e2020022a0710500115038824008a01c40e004500a204002280510180114028804006c8104040036012202
  | 5 => 0xd1aa04185068d5020c1c346a0106141a350083070d12a0218186894010c0c34248906021a120493010d0106818506808144c2834040a260e1a0204d30a0d0102698386808134c1834040246141a02012307
  | 6 => 0x6c0100718536008038c1d320b008606990100a3034c80803180a6016010c0d300700c602980100a3032e9a00418116009124c043c6c8106041e360083020f1a00418107808340c083c0409a6041e0200e302
  | 7 => 0x8c01402181b741a020c09b80d010604dc048083026e0100718136454028c05b20b010614d9058083076c81448980b640a018c05b205008606d9020d030a6c8100718536408038c1db00b010614d805808307
  | 8 => 0xac81402181d608c010c0eb007092603580380830aac01c04183d600a010c0eb0030126031d038d53028e81c041814640e020c2a3207010613183540a3048c1aa05181c60d5028c06300701060f1802806301
  | 9 => 0xce81c041816700e020c0b38041a06055d34008302ae232071815700e020c0ab2070106155903808307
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 83 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 19 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 83 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 83 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 83 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 83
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
  | 4 => 8
  | 5 => 125
  | 6 => 499
  | 7 => 383
  | 8 => 128
  | 9 => 37
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdf0ac42bc261b6289ba0f96a8c86f9325f446dea27f1d6891f48cfd00df22972
  | 5, 0 => 0x806190b47bc63b647a70a9f778a286037453d26a720435e26be0d5a36bc1a0736ae3416269caba8e68bab24964c3c543608f18036044ed2e600f6be95eb2a94c5e044c265c1eec935c1aa15d598dc95b58a71daa57b6e05b569f21f7557e693452c8fd4a52a8c05a523f80044ffcf9764e9b9d634ba72b614a3219b64488eddd4416de4d42ddccbf3eb8d76d39c0f54f38543a43363955de32cd5c4d326cfc9932660d4e2e5a1842281c3cb424a8b901226ba2ed21787857211377c42072e93c1fab5eea1eaa5bb11ca5346d1c3b47991b8f892f1a69bfac198d3e6a17d2ad2012c3dfc51204d50710015b5c0c1c8d7e09f52334093604b4026d8aab00df7cd0
  | 5, 1 => 0xff2f49ecfe8a30fafe01a38bfda1fce7fd249e53fa5bb399f866d0bbf827ea02f650b5a6f1193157ed15131bec0c1b9ae7cdd752e6f0dfd0e5dc442ae0e59da5de5d464add80a404dcd821e8dc34b731da60a2bed8cbc8a4d09cd965cfc34fb7cdbb5404cc212292ca236ccdc92ee056c3233d23c25250fdc03d41d6bf213049bdea3e24bae521aaba289e81b8bdfbc0b73f89fab2155fcaaa6e63c1a85a7919a76a325da3747b899d5f0b3e9a9f7ed799a080539822bde997907a37948d7cac93f7547a8ffab51c8c5984f68a85876a89d325ea890c754587f2b89e875f505586e1aeb1865b27a6863de4ad85a59e8c84508b79
  | 6, 0 => 0x280fa70f27c1a6d227632b012670a640258f64b224dbd02224a8b90124664be723f7776722a0bd4e22142c4e21343a731ea97fa61e4e73671dbaece21cffe3e71cd84b8e1caf888d1bc34a961babb2a41b18e3211add40811acfc8c51a10a7ba19d27000198391bc17c858f31763273c16d7d9911633b50d15dbd27914a1bd1013e980d813c8f32c13c4944f13a91a9d12c3b75511a4f8b410ed3d5610ac627b0f6b54e30eb04be80ea34eda0c23b1f40b017e5c0a17bc7609eed7bf07b72f2d0774afb30727e68006eef46704df997204b5779d04ad0bdf0458e4640447b71903e478000334f5e5032573c502f2cced0286ee9201fbe379015f698700865a06
  | 6, 1 => 0x451ff01f44eba1ff442e05c443351bcc430214ad425f61d342028ed141da5872417783b84112c25240da68a7405e537340556dc13f84be0c3f7113b53f48f5e23effe3053ee42b513eda56973dd820ab3c3a5e493b864dd23b7d4d643b37c4683b17d4493ace995c3a994d073a79db143a5ccb4e39e1ed2b3803dc20378c0d4036e4dcb936d0582035cc55e53518c15534ddb1dc33b20f42336840f93300736e32d3293032a35c583264c25032511d8130f52375305cc69d3038cf9a3012f1452ee28a122ebe997a2df7de152dd4a1b42d2db5652cf917a52cd9eccd2c85843a2c4688852c1ae63e2a9e22f82a50039a29c082ef2895f0bb2876eb13285b3869
  | 6, 2 => 0x67f40cbb67ef793a66c3882366b2784266722fac65b0c6ef658b83fb64e5535a64d07b006465ba7863aab17d63634bf8632d3d1862bcfe2362a59ec761f824ed61349703609f5357608f18035fee897b5f5e7ef55f03cd1e5ed21db05e900cd25e3763475dc45ac75b9ba7e15b6fbf735b4d80b659e0ad0e59a76931598dc95b5969308858a71daa57a672ed578154275729b46f568b4a08568722c1567620ac5400488b5360ebac52b82451523f8004512d62df50fe4890509b6043509308c1505226d04e8e44ba4dad32364b697df84b008bd94a8d99f84a21609d49f6a0b149da37224827bf5d48168ae4478e5b38474166ef46f7fe274615628545840754
  | 6, 3 => 0x8777da3187571782873e993786b688fa856bb8d7851efd9c850d1aa984f4f443848af2c784508b798434902e83dbfa7283732771834de47d8287030b823e336082281afa81f8da427ff5613a7df5055a7d94b42b7cb5cdea7c4f308a7b3134157ab29de67a9d2b187a35b78d791e54c878599e5a782f7c8577f0d14575dc782175216f26751126fb74c9aebe74b5e8b973a3e53b73475a8b72955663726f9b757197899f6fdd652d6fcdb28f6f2fb4b06ecccc636e4f0d6e6e3904866e014bfa6d57c2f86d29537f6ce19c166c30b10c6b869db86b7da7fd6b7473236af0669f6acebcc96acb6f186ab96a2869e4c36769b9044b69904ec968f843a668bef9e4
  | 6, 4 => 0xa5cb2269a5a45e05a33abcb2a23d6366a1825a6ba171e2fda15627a1a14ea69ca10c2edca0e000bfa09b7f399e8b08999e0bad119d417b5e9d3a87d79d325d939cf6a84f9c95c1bc9c17f24e9bf0effb9b96419c9b2949f29add2fe99aa346659a07de4a9855d50a9822bde9981a851697e050cf972ba1c196fcf46695f0710e958e31369564ec959558fd1593faaacb93ecee24939ed8a392d976609224609991fa77fc91c2bf70916d383c9134f1ca913306f790dedf7c90640aeb9045a4698fab6edd8e92e8098cfd96a48cf087388ce9338f8cd9c78b8c1ebe908c13e3348bcabdb58b425ddb8acd96c08a51de798a063d0b8936d3a588e45d0c87bfb17f
  | 6, 5 => 0xc3ebec98c301cb2ec25250fdc1dc01abc127371ec0eeebe1c09d3fd9bfffc3e8bfc9225ebf8793c1bf866e86bf710179beeabd68becbfb69be079ee0bdc951c0bdc4f3e5bcbecab2bcb2a382bc1c19babbd0f607b9c8fa54b97f12bdb8bdfbc0b8658b46b7aa824bb7a80aacb6d5feb2b695c68eb63c9809b4bc9a36b4546d8fb43ecac8b3cf72a9b3a933e9b2eb189db25e3039b2545b7fb17b8e29b02e095cafc0f644af2f98beaef7524cae91d931ae7ad688ae489e44ad32c164ab8124f5ab2db0f8ab061228aa9c280daa6e63c1aa5ee1a1a9e358a8a95e46a6a8b44d62a892c63da8577649a84945aea7f6209aa710eceda6e245e1a696a2d2a61d6140
  | 6, 6 => 0xe6d1641ce63900f8e62d6449e60f5b4be5118e87e3bf5aede3576a15e347b777e2fc1bc4e2e17224e1b3096ee08643a3e0266c23dfeb1c2fdfca8e83df00a2a0dec57b1cde6a6b87dd5ec84fdd330933dcd821e8dc38feccdbd82640db9078f6db7e5d34d9a2c2aed85f5842d6fd8d30d627ebc8d61fa3afd5f6be8bd57229d5d5152a94d4d49d54d4769594d3d769acd3c76207d3bef216d32981d7d2f08fbed2d883ddcf94a645cee55cebcdfd7ed0cd6104decc5439b3cc18e9bfcc0ab924cbcef0facb30e543cac057ebca5e1bc3ca1926dfc9b5c44cc9a266a3c8eaba56c8891561c83ecbb1c7a3b609c6d7db09c6607d33c6322939c4a767c7c4626f94
  | 6, 7 => 0xffcee60bffcd55a3ffb3aa99ff98835cff11299efebebc94fe665da7fda0cb4cfce91efffc9a52f2fbb0f1bdfb97d0effb39b667fad11c6afa874712fa3b6d18fa308de2fa190e04f8c02d60f7ea5141f788d57df7516a30f71bcd0bf7002fd7f610fc8af5da6654f572df2af4bfedb2f45cd3c0f4510fcff350f327f338735af2f82ac4f2daa5e2f2273fe7f199ca2eef06cb30ee1f8f39edafbc75ed254e6fed15131beca33b89eafcc534eaeaf2bdea85a5d3ea500ebee8bafedfe8b123e4e83d2f71e7d6bd04e788ebb3
  | 7, 0 => 0x274f1c0d268fdba625fef95f258f64b224d754b524a8b90123a80e4423a5e9042382ef7e233afb2c232b4fc621ebaad820f9ea72208d80ee1fc5a0211efb29dd1e162cf51df39f961d229ff91c9cfb9a1c50dc9d1c15d1151c0ada321b7025821ae326121ae2d728193e7681190d0e04176b194f15d87aeb15b7684e14d5f8e8148ebdcd1477de6014295ab41415842113fd43dc1258e33511fe555911253c911059f5040f8a923d0f4f24830ed40be50e9b16070d8b140f0c769b530c6fd9290bd8919e0b8659630adbf1ee0ab2c81b09d095eb096ac2cc08d301fd07395fbf0718dd8b069ae85e06533b14061044f505747ce404a65b0d018417b30053cc73
  | 7, 1 => 0x50ca3539505226d04f74c2c84f0a7dde4ee9b7af4e8eef6e4bf6fc914be144934a3219b649a1f0b047f09a7c47e13e5e46a386bf462ebbed461814c645cc75a24508f26a4476a9b343dc4af1438e2b9341d418b440fbab1240a152fa3faece393f4928a13f48f5e23ecd8cab3ebc4af43e484b1b3e235f1e3de6e0fa3da473e03bf49f663ba640873b0d636f3a72626c3a6b4b9c3a50a8c53969ea8b35fdbf993501728f34570b1a341744c133f114913379c8d03326d52e32c5237a3264c25031bfa45e313ef8cd30fa01e7301b43b72f64e74f2ea73a1e2d3b72e82c4e51f92c3fd6182bdf902e2a91a82929b69cf129a617f228e2597927e176d327df7dbe
  | 7, 2 => 0x79cd3ffc7841f51778205ff577e740b677c1bc017782c04c764ac9b57600f37a7575e86175638dbe74d8e0897312884472e5912a70fd72ea6fc54aba6f6536696e7dfa726d8f74686d7cff7d6d57c2f86d3e70846c9f13a56c9d1a906b7da7fd6b02da656a6b8ad869d130ba69904ec967f28b5266eb5a2f66976c31648ad93e6445c86863cbc1f16280d01861999421618f8ef7615a986c601d40715fa073fa5ebe0b945dfc13535de2aee15d6c2dbd5d0b89235c403ca65be5bfa05b18806b59b305e0599395ba5822534a57395fd557168007571648a4570a8d8356dcabf555e2d9635578864254c84975545d63c4540cc1555358b2d9534eb7a951358b4f
  | 7, 3 => 0xa80fa37aa7d11002a64e913ca594f1e0a58cb90da548b23ba47406cfa46f285da41788a5a38cf62da26882d4a2213f06a0fdd978a0b6022aa0b577d0a0a7ba4da01caf349fc856e19fc08d6d9dc91ac09b5a06fd9857522e981a8516980c547b96d2dc24961ac23695a9a13895159393933fa509916da47e9134f1ca9132d6448d2796eb8c9edb308c405af48b8bb59e8aec58bf8ad5b1988a9424438a4d42f889caed1789c68f3c893fe1fe88d365768787213d87772c7f871154288695eaf184a622528467423e8459ccb38304972582f72c4482e559cb82b5af53825a4eb281e026a88084bc3b7ff0a03b7eccd4027e55f6d67d68dca77b2c5fb97aa1eb68
  | 7, 4 => 0xd7dfbf60d7881fa8d745c6d9d6dd50e0d5f07316d55a41b3d50993dfd2ad7c7dd20a11bad0e632a5d0495270d01426abcf6bbde2cec7859ece8889e9cdfd7ed0cd0d9aa2cce75be2cce33570cc212292cbcef0facbc7e931cb9c5832cb0d997ccafb590fcaa3b957c8862a96c7b8fe81c786c63dc6d2b7c1c6322939c61e551cc46bd8f1c4443a21c38a70d4c1dd4b8cc1959e42c1876da7c14a8c52bee382e0bd9b6585bd70a599bba1c445bb3ce1a4bb086687baf7b840ba4a56d5ba212a90b865a6e7b62c130ab4dd4d70b46771ebb41b57e2b3d8585bb3460643b23a9c4fb160e5e2b11e78c8b051202eafbae998aef7524cae1351efab7de108a83b54ec
  | 7, 5 => 0xff6b8c42fe4fb680fcb0d88dfc5e61f4faf13167fa308de2f9c46b9cf96e4c71f9294428f8871f91f86ef92bf803a315f6c7e965f671312cf5fa4e96f5b83848f5a21fe2f5930bf3f54a802af478866af36f6622f16f0a42f14e9ea8efda1d46ef34e684ef3377bfeead78a7ed89536feaa74a7de9e99d4ce98a49b3e9567d09e84de473e6dedbd8e6488b18e5d40b57e3c1b731e39c43bce30c6dbae2f3ec45e2917f3be246d14be1c91256e14e448de0a35867e08cacd9e01e3350dfeb1c2fdfaab5f4df9ea52cdeee780bdee84c32dec552acde6db2f4dde58fc0dbabebefdb9078f6db6e11a3db697e22da655f17d9d65f91d90588e3d8ba18c2
  | 8, 0 => 0x69904ec9690b0d3967e36ec26535248a61318505611f665760c081b75f6ce3e65e471a6358871ddb538ed0be51529dc44d2f3c8a4cae6cf64c034b73496a77fe48a30f4847e5621746cd9c50465f78f845a5e83043cfd02243c3575842028ed1417783b8411da5b7408d44063ecd8cab3de6e0fa3cc11777370475bc35db2393327c9e7a30a941482e826b6f2dbb214e2d9b2f782d6782ad27d93e0025b4a13724c4815c244d7067241a19e720bd10b4207787b81c7f660e1c1160c61c02e4e51633b50d0f88aeee0ed133ec0e532e160db6ae630c9500f20c041eab08719fb807f0d0240451cc9a03e572760327c545020fff7e00e84b5e001d03d10018e018
  | 8, 1 => 0xff123350fe665da7fd409424fbcfa734f9294428f8037aa5ef2e9b0febeba476eafcc534e9877a69e8a9e5dbe7c6b1e2e50d18f3e0171f78e010dfbadf5c7d15dbff73e2d753c3f4d4d49d54d35f5289d31a78e2d176183bd111535acb78c448c8f91191c4cca2acbf710179bb5f66ffb158ad0fb14a7c74adcaadadaa70fe3da76b1979a5ef21d7a5dd0329a4c9dd97a42a80b8a3091510a304b735a2deec37a04f7c219e0bad119ac920f59822bde997941ecf96fcf46696a554ae90c0e8458ea1b5b78c53b6888b1d15ca8ae51e3787a35f9c86bb27768695eaf185db4289836cb1a68130b34b7a98c0657a14ed46773a3b4c7278be206c96dad26c8cdfa2
  | 9, 0 => 0xf9554771ee12c54deab44034d8af2972c708d5a6c0a94172bc1d1430ba47a138b749d50ab40748eeb160e5e2b03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d669904ec962a89ff75d017f515b40b6ca4e31041e46d95771448b58423ef2c9303e51fe3b3ba45360358f846f2f71dd062b694f54242a74e0196926bf1957081117a485a0167ebc1d043aed2d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x312b0c320c31522a
  | 5, 0 => 0x662b0c2c4d0f820d4e2b8555874f2d811e0d4f804d234d67674e770c508161580f568d740d2b270d0d0025200d4c764d0c24290c5751314b2b632b2a4e000c0d
  | 5, 1 => 0x2c0c78310f7a821c2b22870d69001a2a2d0d2385000d0c0d0d622e0d34810d810c106b3094920d0f67810000541d0d7600530c4f330c594d7a002b892c
  | 6, 0 => 0x5b688675929620750e23977f5f6d7b648c6d8683864a2a914a908300758e6d004d6a912a4d931f8c6f5d235e6a0a4a0d8a4d2e0d758f8f4a7f0d910e4f4d000d
  | 6, 1 => 0x7d4a750d750d367f0e6d2573232e0d0e6a754f868100604a0d754a5f000d6c8624710d0d7f79868a001f2c0c722c8f728a700c254f65862e258f7f230c814a2e
  | 6, 2 => 0x684a4a75380d6e455c6e5c4d78704a1f848b870e8381004a8a410e8f4f82752d6c4d2d4d4f00258a7523238686004f7f0e6a754d83861f256d4a000d86825a4a
  | 6, 3 => 0x7f4d914d0093256c252f2d0d2b4d0d4f4d464a4f0d0e847e5b118f7d0d7545685a6d5e715e2c8a2486758f00734f750d926f791f8b886883710d5a9075027990
  | 6, 4 => 0xc0a816f5d0c2b1181794a248e6a0f8c790d5b2a112386348696952175780e0a970d4f8a2c4a6a104a1b0d3f8f8f71819186907011685a00708378758c4a2375
  | 6, 5 => 0x6a780d7875704d4f700d8a8e4d78864f4d8f457f0d0d0d00685a75230e4f00116a7c0c0d754f5f6f4a7e2f0d75753b4a7f864a0d10008c710d87866c2e86910a
  | 6, 6 => 0xa4a758a864a758f8a5a75758b206a8b8683907521907f450d2a45374a4a240a0d286e34862e4d11832e0d230d00604f230e00862c7f716d0d0e5b6a810e8671
  | 6, 7 => 0x7f4d792500000e716d7f8e23754d0d2e2c0d816a4f0d75787578462c116c0d750d5b242a4d4f8f8b87728e5d0d6d006d6a2d25
  | 7, 0 => 0x254442102c233935232a254434343c2a2a3d4325342e4235441f1f43234339163e3d1f2a3434453e3d3c3d3e233a3d2e3a11253a3a3d2e1f2a1f482a2a3c2c34
  | 7, 1 => 0x470b3b063a3c1f3c2a2a37232c23473c233b43164537473d370e492a4437263d3a3c3b430d25394447472c1f2e351f2c2a2c3c2a231f3e3c3e341f2e3c35161f
  | 7, 2 => 0x48453c392a1f232e2c252a113d3e1837393a1f0d3d161f472e4743020a3d343942472c2e3e253a1f2c1f003d2c3d2c432a163d2a34473c353e453c2e3d232535
  | 7, 3 => 0x2a47423a0d2c3c3a3b3a2a1f3d433e2e2c3c11183e3a2125060e2e353c3d371f2c232e1f2347423425232337353d2349340a2a3c3d393e372a3b3d25252a422c
  | 7, 4 => 0x3739472c1f433e232a3d1f161f2e25234005352c23373d352c2e343d3d230e254347251f48473b2c0a112a3b233445252a3c3516473b471f193d3a1f2f2a353b
  | 7, 5 => 0x3d472a0e3d2c3d2e261135472c3d422e2c252e1f2a2e4200171f3935231f2c34341f2a1f37472a43253b2e3c39350d230a4534352325473906342a3d00372a
  | 8, 0 => 0x214121312161416160718141314130a1613121414130a110e1318081616111813160e141113160a09141812131412140a12181413141213141416131214130e
  | 8, 1 => 0x130e0e18161613160a131318160a1618121211180a0a121313040a13151811130a1216131618160e160a110e180e11131812140e0a1306131203180a13141618
  | 9, 0 => 0x3090303090307010309070707030104010102030309010901030101010301010107070703
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_32 roots_32 5 s ws hint
  | 1 => checkCutEntry dom_154 roots_154 9 s ws hint
  | 2 => checkCutEntry dom_302 roots_302 10 s ws hint
  | 3 => checkCutEntry dom_305 roots_305 9 s ws hint
  | 4 => checkCutEntry dom_493 roots_493 9 s ws hint
  | 5 => checkCutEntry dom_575 roots_575 5 s ws hint
  | 6 => checkCutEntry dom_596 roots_596 6 s ws hint
  | 7 => checkCutEntry dom_617 roots_617 9 s ws hint
  | 8 => checkCutEntry dom_625 roots_625 6 s ws hint
  | 9 => checkCutEntry dom_633 roots_633 8 s ws hint
  | 10 => checkCutEntry dom_636 roots_636 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_637 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_154 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_302 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_305 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_493 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_575 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_596 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_617 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_625 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_633 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_636 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_637 == dom_637) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_637 goalM u ys) : RunD dom_637 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_637 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 113 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 17 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 113 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96)))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 104 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 z7_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 10 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 3 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 0 = true)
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
def RootG (s : Nat) := ((roots_637.map (· &&& dom_637)).sublists.all
  (rootCheck dom_637 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_637 roots_637 goal_637 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_637

theorem low_637 : Lower dom_637 roots_637 goal_637 11 := S_637.noCircuit

def target (x : Fin 6 → Bool) : Bool := (6881338049960897612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_637.testBit r.val = true →
    roots_637.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_637.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_637, Avail mask256 roots_637 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_637 hfan 0 roots_637 roots_637 rfl hsup0
  set out := (execN C.gates roots_637).getD C.output 0
  have hout : out &&& dom_637 = goal_637 &&& dom_637 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_637.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_637 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_637 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_637).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_637)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_637).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_637 &&& mask256 = dom_637 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_637 = goal_637 &&& dom_637 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_637, hd63, hout]
  have hncT : ¬ IsConst dom_637 goal_637 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_637 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_637 roots_637 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_637, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_637 roots_637 0 roots_637 from rfl) hwsD
  have hL := low_637 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126946__k11_aux

theorem PEqualNP.Outside.V_meta_126946__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6881338049960897612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6881338049960897612 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126946__k11_aux.upper, PEqualNP.Outside.V_meta_126946__k11_aux.lower⟩
