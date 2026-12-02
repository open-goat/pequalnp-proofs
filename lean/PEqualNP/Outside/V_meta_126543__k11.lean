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
namespace PEqualNP.Outside.V_meta_126543__k11_aux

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

def dom_145 : Nat := 0x8000800080008
def goal_145 : Nat := 0x8000000000008
def roots_145 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_145
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (35, 51), (35, 3), (19, 3)]
def r1sG : List Nat := [0x13, 0x23, 0x23, 0x13]
def r2sG : List Nat := [0x33, 0x33, 0x3, 0x3]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x131313030303, 0x232323030303]
def goalM : Nat := goal_145 &&& dom_145
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe197ef0082843cb3522f0cb0
  | 3, 0 => 0xe197ef0082843cb326be1c46
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x82e242
  | 3, 0 => 0x8238b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000800000000800000008000000008000000080000000080008
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_145 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_145 == dom_145) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_145 goalM u ys) : RunD dom_145 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_145 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_145.map (· &&& dom_145)).sublists.all
  (rootCheck dom_145 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_145 roots_145 goal_145 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_145

theorem low_145 : Lower dom_145 roots_145 goal_145 4 := S_145.noCircuit

def dom_150 : Nat := 0x800080008000800
def goal_150 : Nat := 0x800000000000800
def roots_150 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_150
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(43, 59), (27, 59), (27, 11), (43, 11)]
def r1sG : List Nat := [0x2b, 0x1b, 0x1b, 0x2b]
def r2sG : List Nat := [0x3b, 0x3b, 0xb, 0xb]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1b1b1b0b0b0b, 0x2b2b2b0b0b0b]
def goalM : Nat := goal_150 &&& dom_150
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa41e77e39f93dea05ce3799e
  | 3, 0 => 0xa41e77e36850dd9b5ce3799e
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe2e4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x800080000000000800000008000000000080000000800000000008000800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_150 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_150 == dom_150) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_150 goalM u ys) : RunD dom_150 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_150 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_150.map (· &&& dom_150)).sublists.all
  (rootCheck dom_150 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_150 roots_150 goal_150 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_150

theorem low_150 : Lower dom_150 roots_150 goal_150 4 := S_150.noCircuit

def dom_154 : Nat := 0x808080808080808
def goal_154 : Nat := 0x808000000000808
def roots_154 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_154
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (43, 59), (27, 59), (35, 51), (27, 11), (43, 11), (35, 3), (19, 3), (35, 59), (19, 59), (27, 51), (19, 11), (35, 11), (43, 51), (43, 3), (27, 3)]
def r1sG : List Nat := [0x13, 0x2b, 0x1b, 0x23, 0x1b, 0x2b, 0x23, 0x13, 0x23, 0x13, 0x1b, 0x13, 0x23, 0x2b, 0x2b, 0x1b]
def r2sG : List Nat := [0x33, 0x3b, 0x3b, 0x33, 0xb, 0xb, 0x3, 0x3, 0x3b, 0x3b, 0x33, 0xb, 0xb, 0x33, 0x3, 0x3]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313030303, 0x1b1b1b030303, 0x232323030303]
def goalM : Nat := goal_154 &&& dom_154
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf2ac1239
  | 3, 0 => 0xcf5fbba13f174d6e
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
  | 0 => 0x808080800000000808000008080000000080800000808000000008080808
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x716a8e95716a8e95
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x270f270fd8f0d8f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 2, 0 => 0xd66e9c66
  | 3, 0 => 0xd66e9c669edf8e44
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
  | 0 => checkCutEntry dom_145 roots_145 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_154 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_154 == dom_154) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_154 goalM u ys) : RunD dom_154 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_154 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_154.map (· &&& dom_154)).sublists.all
  (rootCheck dom_154 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_154 roots_154 goal_154 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_154

theorem low_154 : Lower dom_154 roots_154 goal_154 4 := S_154.noCircuit

def dom_161 : Nat := 0x80008000800080
def goal_161 : Nat := 0x80000000000080
def roots_161 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_161
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(39, 55), (23, 55), (39, 7), (23, 7)]
def r1sG : List Nat := [0x27, 0x17, 0x27, 0x17]
def r2sG : List Nat := [0x37, 0x37, 0x7, 0x7]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x171717070707, 0x272727070707]
def goalM : Nat := goal_161 &&& dom_161
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc5384cd258cd5b3b48e3a8f2
  | 3, 0 => 0x58cd5b3b48e3a8f20b6f3fd4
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
  | 0 => 0x80008000000000800000008000000000800000008000000000800080
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_161 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_161 == dom_161) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_161 goalM u ys) : RunD dom_161 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_161 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_161.map (· &&& dom_161)).sublists.all
  (rootCheck dom_161 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_161 roots_161 goal_161 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_161

theorem low_161 : Lower dom_161 roots_161 goal_161 4 := S_161.noCircuit

def dom_162 : Nat := 0x8080808080808080
def goal_162 : Nat := 0x8080800080008080
def roots_162 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_162 : Lower dom_162 roots_162 goal_162 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8000800080008000, 23, 31)] (by decide +kernel) (by decide +kernel) low_161

def dom_174 : Nat := 0x88008800880088
def goal_174 : Nat := 0x88000000000088
def roots_174 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_174
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (35, 51), (39, 55), (23, 55), (39, 7), (23, 7), (35, 3), (19, 3), (35, 55), (19, 55), (23, 51), (35, 7), (19, 7), (39, 51), (39, 3), (23, 3)]
def r1sG : List Nat := [0x13, 0x23, 0x27, 0x17, 0x27, 0x17, 0x23, 0x13, 0x23, 0x13, 0x17, 0x23, 0x13, 0x27, 0x27, 0x17]
def r2sG : List Nat := [0x33, 0x33, 0x37, 0x37, 0x7, 0x7, 0x3, 0x3, 0x37, 0x37, 0x33, 0x7, 0x7, 0x33, 0x3, 0x3]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313030303, 0x171717030303, 0x232323030303]
def goalM : Nat := goal_174 &&& dom_174
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa1f2af1a
  | 3, 0 => 0x8fc38c3c2e141990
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
  | 0 => 0x88008800000000880000008800000000880000008800000000880088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x695696a9695696a9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x270f270fd8f0d8f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 2, 0 => 0x8b9eccb0
  | 3, 0 => 0x8b9eccb010becfb5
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
  | 0 => checkCutEntry dom_145 roots_145 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_174 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_145 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_174 == dom_174) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_174 goalM u ys) : RunD dom_174 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_174 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_174.map (· &&& dom_174)).sublists.all
  (rootCheck dom_174 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_174 roots_174 goal_174 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_174

theorem low_174 : Lower dom_174 roots_174 goal_174 4 := S_174.noCircuit

def dom_176 : Nat := 0x8800880088008800
def goal_176 : Nat := 0x8800800080008800
def roots_176 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_176 : Lower dom_176 roots_176 goal_176 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8000800080008000, 27, 31)] (by decide +kernel) (by decide +kernel) low_150

def dom_201 : Nat := 0xa000a000a000a
def goal_201 : Nat := 0x800000002000a
def roots_201 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_201 : Lower dom_201 roots_201 goal_201 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8000800080008, 17, 19)] (by decide +kernel) (by decide +kernel) low_145

def dom_206 : Nat := 0xa0000000a0000
def goal_206 : Nat := 0x8000000020000
def roots_206 : List Nat := [0xcccccccccccccccc, 0xffffffff00000000]
namespace S_206
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (49, 51), (49, 17), (19, 17)]
def r1sG : List Nat := [0x13, 0x31, 0x31, 0x13]
def r2sG : List Nat := [0x33, 0x33, 0x11, 0x11]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x131313111111, 0x313131111111]
def goalM : Nat := goal_206 &&& dom_206
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x74371f1b634a3e5e5879f04a
  | 3, 0 => 0x8e3dff6e634a3e5e5879f04a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0x383348e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000000008000000080000200000002000000000000a0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_206 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_206 == dom_206) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_206 goalM u ys) : RunD dom_206 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_206 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_206.map (· &&& dom_206)).sublists.all
  (rootCheck dom_206 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_206 roots_206 goal_206 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_206

theorem low_206 : Lower dom_206 roots_206 goal_206 4 := S_206.noCircuit

def dom_210 : Nat := 0xa0a0a0a0a0a0a0a
def goal_210 : Nat := 0xa08020002020a0a
def roots_210 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_210 : Lower dom_210 roots_210 goal_210 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 33, 41)] (by decide +kernel) (by decide +kernel) low_201

def dom_212 : Nat := 0xa000a000a000a00
def goal_212 : Nat := 0xa00020002000a00
def roots_212 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_212 : Lower dom_212 roots_212 goal_212 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x800080008000800, 25, 27)] (by decide +kernel) (by decide +kernel) low_150

def dom_227 : Nat := 0xa0a00000a0a
def goal_227 : Nat := 0x20000000a0a
def roots_227 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_227
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(33, 41), (43, 41), (43, 11), (35, 3), (33, 1), (35, 41), (35, 11), (33, 3), (33, 9), (35, 1), (43, 9), (43, 3), (33, 11), (35, 9), (43, 1)]
def r1sG : List Nat := [0x21, 0x2b, 0x2b, 0x23, 0x21, 0x23, 0x23, 0x21, 0x21, 0x23, 0x2b, 0x2b, 0x21, 0x23, 0x2b]
def r2sG : List Nat := [0x29, 0x29, 0xb, 0x3, 0x1, 0x29, 0xb, 0x3, 0x9, 0x1, 0x9, 0x3, 0xb, 0x9, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x212121010101, 0x232323010101, 0x2b2b2b010101]
def goalM : Nat := goal_227 &&& dom_227
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x46f86fb7
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000000a0000000a0080800000808
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fffe6036e6e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8dab398cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_227 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_227 goalM u ys) : RunD dom_227 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_227 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_227.map (· &&& dom_227)).sublists.all
  (rootCheck dom_227 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_227 roots_227 goal_227 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_227

theorem low_227 : Lower dom_227 roots_227 goal_227 4 := S_227.noCircuit

def dom_230 : Nat := 0xa0a00000a0a0000
def goal_230 : Nat := 0xa08000002020000
def roots_230 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_230 : Lower dom_230 roots_230 goal_230 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0000000a000000, 49, 57)] (by decide +kernel) (by decide +kernel) low_206

def dom_238 : Nat := 0xa0a0a0a00000000
def goal_238 : Nat := 0xa08020000000000
def roots_238 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_238
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(43, 59), (49, 57), (35, 51), (49, 51), (33, 41), (43, 41), (35, 59), (33, 57), (33, 51), (49, 59), (35, 41), (43, 51), (43, 57), (49, 41), (33, 59), (35, 57)]
def r1sG : List Nat := [0x2b, 0x31, 0x23, 0x31, 0x21, 0x2b, 0x23, 0x21, 0x21, 0x31, 0x23, 0x2b, 0x2b, 0x31, 0x21, 0x23]
def r2sG : List Nat := [0x3b, 0x39, 0x33, 0x33, 0x29, 0x29, 0x3b, 0x39, 0x33, 0x3b, 0x29, 0x33, 0x39, 0x29, 0x3b, 0x39]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2b2b2b292929]
def goalM : Nat := goal_238 &&& dom_238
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
  | 0 => 0x220a18219c65639a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbcff6f34b4db4b2
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_238 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_238 goalM u ys) : RunD dom_238 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_238 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_238.map (· &&& dom_238)).sublists.all
  (rootCheck dom_238 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_238 roots_238 goal_238 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_238

theorem low_238 : Lower dom_238 roots_238 goal_238 4 := S_238.noCircuit

def dom_239 : Nat := 0xa0a0a0a0a0a0a0a
def goal_239 : Nat := 0xa08020002020a0a
def roots_239 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_239
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (43, 59), (49, 57), (27, 59), (35, 51), (49, 51), (33, 41), (43, 41), (49, 17), (27, 11), (43, 11), (19, 17), (35, 3), (33, 1), (27, 25), (19, 3), (35, 59), (33, 57), (19, 59), (33, 51), (49, 59), (35, 41), (27, 51), (33, 17), (19, 11), (35, 11), (33, 3), (43, 51), (49, 25), (43, 57), (49, 41), (19, 25), (27, 57), (33, 9), (35, 1), (43, 9), (27, 9), (19, 1), (27, 17), (43, 3), (49, 1), (27, 3), (33, 59), (33, 25), (33, 11), (35, 57), (19, 57), (35, 9), (49, 3), (19, 9), (27, 41), (43, 25), (49, 9), (35, 17), (43, 1), (27, 1), (19, 41), (49, 11), (35, 25), (43, 17)]
def r1sG : List Nat := [0x13, 0x2b, 0x31, 0x1b, 0x23, 0x31, 0x21, 0x2b, 0x31, 0x1b, 0x2b, 0x13, 0x23, 0x21, 0x1b, 0x13, 0x23, 0x21, 0x13, 0x21, 0x31, 0x23, 0x1b, 0x21, 0x13, 0x23, 0x21, 0x2b, 0x31, 0x2b, 0x31, 0x13, 0x1b, 0x21, 0x23, 0x2b, 0x1b, 0x13, 0x1b, 0x2b, 0x31, 0x1b, 0x21, 0x21, 0x21, 0x23, 0x13, 0x23, 0x31, 0x13, 0x1b, 0x2b, 0x31, 0x23, 0x2b, 0x1b, 0x13, 0x31, 0x23, 0x2b]
def r2sG : List Nat := [0x33, 0x3b, 0x39, 0x3b, 0x33, 0x33, 0x29, 0x29, 0x11, 0xb, 0xb, 0x11, 0x3, 0x1, 0x19, 0x3, 0x3b, 0x39, 0x3b, 0x33, 0x3b, 0x29, 0x33, 0x11, 0xb, 0xb, 0x3, 0x33, 0x19, 0x39, 0x29, 0x19, 0x39, 0x9, 0x1, 0x9, 0x9, 0x1, 0x11, 0x3, 0x1, 0x3, 0x3b, 0x19, 0xb, 0x39, 0x39, 0x9, 0x3, 0x9, 0x29, 0x19, 0x9, 0x11, 0x1, 0x1, 0x29, 0xb, 0x19, 0x11]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x131313010101, 0x1b1b1b010101, 0x212121010101]
def goalM : Nat := goal_239 &&& dom_239
def NN : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 109
  | 5 => 179
  | 6 => 36
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x476bd043
  | 3, 0 => 0xd7fd3f2ca53367a885f7498e
  | 4, 0 => 0x9cc1368299dd930d8dfed5d78cfc800b89b27e1989abbcf585dfb3a585c486ea855c57da836cde8182210c74818507f67e1afc8d7b0c615278b4b8e9765ce9e6763b095572ed3f206dd94b5f674a76be61af55e65edd4ad75ae6d6da5420c4e153a285c653677112532fc9a952cc9472526a3dc35054bb914de1e66d4c44f3a84b8363944b6836d949d5abc0441fc73b43cdde28439fc178311591f0306d1b6f2f2149622de66a0929ac701928f89d10282d9b6026ac8b8b26a0f4a7205f1e3b1fe1a3d21db71c451b7030771a8837fc144ab3ac114fbb8f0f0441ef0d6ca9b60cb97ad60660198104f7e0ac040871180316ff3d018ec1840156c4eb00e9755f
  | 4, 1 => 0xfda28f2bfb57f368fae2235bf3e7b92df2089289f140db7df115fc93eee93314ee9c4cffe9713a12e6d3d79ee3bee0f3e37d28e4dd90c4d7d7d84b2cd7cfb79dd598da9ad580a2c3d3a310a1d3a13195d306f32fd11b5105d0bb5d5acfb928facc03c970c95cacf8c8b6c4d7c43b540fbd60ff82bc33de00bb8241a2b7b2c0b4b666eea7b15aa127b10a8d12b108ae06a971eb0fa910dd82a84985f5a4e058b4a41d8b85a0e7f61b9e1639819e0e99959cd56ed2
  | 5, 0 => 0x53421459519d1af84e1375404d95fe8d4d8fbb3a4cc8306d4bc2cc0b4a54609147fcb8283f517d0a3dd37b013d1a486b3beb11953993692c396fa280396cfe043541ee5e33415fb8332d873f32c0f9b4325a3bba30e9b74f306d1b6f3062a66c2feb5a8a2d12d7a42bb0290c28981c8827938a9d270fe57826dbf03d26a0f4a7256eb8d0219458c720df9095204458011b3af7721949d907190820f818179d3016d47a751503d58215035c74131bd54012bd68c8102876250e9a2b880d6343400c0cf47b0bab32a40b0b9ad70a1b4e0c08a650dd086acdce07f018da06a64919064ea8740646556e05e4ed3e04d80c560408711802f2ab5102d63541018ec184
  | 5, 1 => 0xb0975966ae3fb0fdadf0a182a8ec8e81a82535daa7ab780fa477260ea3644373a1d16e0ca0dfea989edb1dea9cd6d8199aba91969a9f64db9638e7de916dc8d891011fd89071ceee8fb073138f8ce38e8f49a3d18f35be1f8dfed5d78c7965e28c3538198ba72d6e8a77756c8945fb2f892d7dda87c81d1185dfb3a585410abe836cde818320f6a1825957737f38ea7d7ee44f057ec795dd7eafec1e7c9bb16c7c429a5b7b908ffc79aabf4f768a33d773df53a76dd94b5f6c9a08656acce67266ceac8a65ee23b46536b7a8652f99825f37682d5db893745c96de1d5c37839f5c2f124e5b6a90e05b4b0c105aefdbec5ae6d6da58ba0d5b55eccb6f540ff01c
  | 5, 2 => 0xffe885c4ffcaf443ff30116efe9d57e6fcfdd243f9c64c23f57807b5f4fcf516f4d1311ef26ba2c8f00036cced3db8c8ec7c5cedebf1e6bbe880c665e77a157ee6f5153fe6958526e693a61ae49406ebe2859330df9c2644dd3270b4dbe293f2db937fb7da6b50c8d7029b72d6cd25d0d58e51e0d3a13195d238ad8fd1d3f9cdd11b5105cfbefdfbce90530eca43fb9ec9a150dbc8373640c4c0b633c389cdebc3786e27bf6f5ba8bcecdffeb9f8f810b8367abab7b2c0b4b710000ab2184008b1ce41aeb1b26dabb108ae06
  | 6, 0 => 0xf57807b5ed3db8c8e880c665e693a61ae37b9996ddb02deedd367023d66ae2acd261d02dc53b6b27c4c0b633c389cdebc1322582b7e44f87b4c3e291b1cd926fa36443739aba919691ba0a629071ceee831ab34e74dc751e701f82bb6dd94b5f5f2f3e8250c5ef864c5f728945b36e39409e00173993692c38612d552b02ffc92207550118108b4412bd68c807c3a5a3
  | 7, 0 => 0xa36443732b02ffc9
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe112
  | 3, 0 => 0x496670cc910e6707853
  | 4, 0 => 0x927078747cdd005496a4c874931519948ab0c8549ca4f9d400f8c91393158a5492e0f9d45274c8547ca8c854526438545280f05492a4e19492f9aa0492f8c0c4
  | 4, 1 => 0x92a4f9c49270c8c493156194728038547ca4c9149310c8c47c6480549314c8c49315399492f90094526430549294e9947c6458548a90c8549294c87493158a94
  | 4, 2 => 0x929501c49294f9d47ca4c854586438545284e85492f100c47c94c8547c6488545280e0547cb0d19492f9295492d8e9949af8c8b4527ce854323038549294c864
  | 4, 3 => 0x92d8f9d492d501d45280e8547cacc85492f8e0f492f8c91492a4f9d49274c8c49270c92492646074929cc8747ca4c05492a4e1744a80e8544a8038549314c8d4
  | 4, 4 => 0x9314c8a40124e0f37c6460547c9cc8549298c8747ca4b0548aa4c85492d101d4926460647ea4c8546c80e85492f929849314c8b48a94c85492a4d99492b0c874
  | 4, 5 => 0x92a4e9a4407460547ca4c82492a4c9344030385492f92964931529949280e0c47cb0c8547ca0c854927ce8c45270c854926468749314c8e488a4c85492649074
  | 4, 6 => 0x7c6468549af961948a6460549264587482a4c8545880e8544a643854588038549294e19492dd007493112994323c38547c90c854
  | 5, 0 => 0x92f949902b256a9321d404940303a497ca4e99592a501d0ab262a94a6564c574a4ca8092f9619492a50070aa024be50651f2c52642ac97ce9ca0500a4c870a925f31526568be52642a8092a4e194
  | 5, 1 => 0xa325f2532b25f38407d64c55288cac97c64a0c57ca50190aa024991e1d00497c90ca5192f8c8f57ce94a00aa024bc528124c584a4cac97ca4f9959b25f2932af94992e1564be746462809280e8c4
  | 5, 2 => 0x7ca4d190ab254a03e7540497c646a497c94c97592f8c8c0ab254a03e1d40498a64625292e9499592f972932b466be526564c552642ac97ce5005501260a93294a4be323164be7aa4ca809294c874
  | 5, 3 => 0x125f3740925f19181d64a9323c3abe5264284500f8c8f0a9261be526564be58642ac964a4e99592c94990ea01f20181524be4a80cabe52642805012549d328024a9321d24c77c94cac97ce92a05
  | 5, 4 => 0x9525f2932b2549c321d64c5526462be5280f85501254990c8024be322d26c97c646280931521947ca501d0ab254a5321d66c97c9ccac974a4c87500f92990a801f2c401526c98aa4cac97ca4f9d5
  | 5, 5 => 0x124c8c0e925f2932115f29323c2ac57ca4c85592f9da932b25f25407564a9321c2ac98ac94a057cc94990ab464c55265404972803a3e5285005592a51190ea01f29321524a932503ac97ca4d195
  | 5, 6 => 0x93154a432a024be4a651f294a642ac97c64b8c59b25f292eaf9d293215402940742a497ca4c88580f94990aa014a00e1527c97c8062c98cf9499501254a038925f25407d4049527cea0096f94994
  | 5, 7 => 0x1252a03a8024a5401d003e72802a4d92a4c8757ca51190ab49f29321564be74647a8092f949949315f2532af9499281564be6494cac87ca4c85592f94a03eb25f20323164be748062c97cc14995
  | 5, 8 => 0xa525f2532b3a4a9407564be323c2ac97ce9499501254a03a925f25325164c87c94cad292f8c8f592f900c0ab25499181d403e32302a0092f949849321f191eb25f3a4a6566497ca4ca808aa4c854
  | 5, 9 => 0x92f901f18a01f25401528497ca4cacd7ca4c85592a4c970eb25f203a3140496c80ea3e526428359f254a00eb25f25321540498a94ca3e526438559309f2932a01f2c321524be5270cad192a4c875
  | 5, 10 => 0x9315f1918b2a4a9321d404988a4ca007ca50054931592932b25f25321d64be5280d2c97cc529950125f19188f9499181540497c9cca497ca4c85592f8c8f0eb254a0321d40497ca4b20093154994
  | 5, 11 => 0x12e4be526566c97c94cac97cbd4995
  | 6, 0 => 0x24be323d000092f900c40125f29401540007ca4c85492f9929406580497ca501950125f3a528140497ca4c975013e4be5281400092a4c87401464be5265400092f94a040125f293231400092f92a0401364be526540497ca4c875
  | 6, 1 => 0x24be728100497ca51195014a4be526540497ca4c945012643e526540497ca529950125f3a5265400092a501d400024a9401d00497ca4c8f501262be526540497cc9499500024be526500497ca501f50125f294075400092f92994
  | 6, 2 => 0x1f294015000092f8c8c40125f293215400093154994
  | 7, 0 => 0x92f9499492f94a04
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x20002000200020000a080a000a080a00a000a0a0a0a0a00a000a000a000a00a000a0000000000a0002000a000200200020a0a0a0a0000a0a0a0a0a0a0000a0a00000a0a00008080000080800000000a0a0a0a00000000a0a000000000000a000a000000000080a080a000000008080808000000002020202
  | 1 => 0x80808080000000080800000a0a00008080000080800002020a0a02020a0a2020a0a00000a0a20202020a0a0a0a2020202020202022020202020200002020202000000002020200020202002020200020200002020000020200002000a0a02000a0a2000a0002000a0020002000a0a0a0a20002000a000a00
  | 2 => 0xa0202020a020202a0200000a020000a000a0a0a000a0aa000a000a0a0a0aa000a000a0a0a00a000a000a020a02a000a000a000a00a000a000a000000a000a0002000200a000a0000000a00a000a0000000000a0002000a000200a00020000000000a0000000a00000080808080a0a0a0a808080808080808
  | 3 => 0xa0a00000a0a0202a0a00000a0a0000a0a00000a000000a0a000008080000a0a000002020000a0a000000000000a080a080a080a08a080a080a000a00a080a0800000000a080a000a080a00a080a0008080000a080a0000000000a0802000a080200a020a020a020a02a020a0202020202a020a0200000000
  | 4 => 0xa0a0a0a08080808a0a0a0a08080000a0a0a0a02020202a0a0a0a02020000a0a0a0a02000200a0a0a0a00000a0aa0a0a0a00000000a0a0a000a0a0a00a0a0a000a0a0000a0a0a0000000000a0a02020a0a0202a0a02020a0a0000a0a020202020202a0a020200000000a0a02000a0a0200a0a00000a0a0a0a
  | 5 => 0xa0a0a0a0a0a0000a0a0a0a0a000a00a0a0a0a0a000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7bfdaeffbfbdf77b7ff77d7fffb7d733fd26d7bfb975631bd0656bb31743135d22d59ea9653975f73d5deeb6ddeefeffafeffedbc68bc8e2eab34d2c68a08c2a21149218642718144ca0918642718144ca0908402510040420818642718144ca0918642718144ca09000000000000000
  | 1 => 0xc68a08c2a21149218642718144ca0918642718144ca09e79bd8e7ebb35f6e79bd8e7ebb35f63975f73d5deeb6d2111d02549a21642111d02549a21642111d02549a2164211010050100124211010050100124211010050100124c68bc8e2eab34d284800882800048218642718144ca09084025100404208
  | 2 => 0x2951f5354da636c29503515050432ccecbedf2eeb76da9ce42f9a944ce8b9ce42f9a944ce8b8cc02d92840468a8cc02d92840468a8cc02d92840468a848008828000482848008828000482848008828000482084025100404208000000000000000084025100404208deee2fdab65de9bdeee2fdab65de9b
  | 3 => 0x3974371d154cb2d3974371d154cb2d29503515050432c3974371d154cb2d211010050100124211010050100124deee2fdab65de9bceca2dd2a61569ac68a08c2a2114929ce42f9a944ce8b9ce42f9a944ce8b84800882800048218642718144ca09add1fdb7cda67eea591d8a7c9a25e6a591d8a7c9a25e6
  | 4 => 0xffffffffffffffffffffffffffffffe79bd8e7ebb35f6e79bd8e7ebb35f6e79bd8e7ebb35f6e79bd8e7ebb35f6e79bd8e7ebb35f6bdf43f9f954cfafbdf43f9f954cfafa590188781005a63975f73d5deeb6d3975f73d5deeb6d2111d02549a21642111d02549a21643974371d154cb2d3974371d154cb2d
  | 5 => 0xfffffffffffffffefdbfdf7efb77feefdbfdf7efb77fe
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x51ee81bf02240c4ae113e40fc8bf31efb9bfe9fc8ff318e103e40cc8b9310000000084800318e0016408c82931efb9bfe9780ff00fff9bfed7a0ffc03d793be4720b6c0201128007009600efb9bfe9780ff00c2808409080490061a981a93004600ae113e40780bf00201128007009600cfa897e90806900
  | 1 => 0x400085d003bc280c4098dd493b0000400085d003bffffbfff7a2ffc43d7f3bf6722b6c4ffffbfff7a2ffc4dfee97ff0a269c4d2c6841f0a249c41046001602200c4d3ee85bf0a249c4d2c6841f0a249c4c286841b08249047dffbbff722f6c471ef81bf32246c4ffffbfff7a2ffc471ef81bf32246c4
  | 2 => 0xdfeed7ff0b769cec286c41b097490e7dfffbff737f6ceffffffff7b7ffcef3efc5bf3b74fceffefd7ff3b76fce71efc1bf33746ce50c6c01f03740ce51eec1bf03740ce316f41b633706ce1046401603700ce51eec1bf03740ce1046401603700ce4086c01b017400eefb9ffe9fddff3b20116800f5d963b
  | 3 => 0xcfaed7fb8df693fc286c41b8df493f4086c01b85f403f0006401285f003fc286c41b8df493f0006401285f003f71ffe9bff7fd6ff71efc1bfb7f46ff1046401687f00ff71efc1bfb7f46ff1046401687f00ff1046401687f00ff51eec1bf87f40ffffefd7ff3b76fcedfeed7ff0b769ce1046401603700ce
  | 4 => 0x30576816f7f96ff1046401687f00ffdfeed7ff8ff69ffd2c6c41f8ff49ff51eec1bf87f40ff3d7f7bf6f7fb6ff1046401687f00fff3efc5bfbff4fffd2c6c41f8ff49ff1046401687f00ffdfeed7ff8ff69ffd2c6c41f8ff49ffdfeed7ff8ff69ff1046401687f00ffd3eec5bf8ff49ffefbffffbfdfff3f
  | 5 => 0xd2c6c41f8ff49ff71efc1bfb7f46ff50c6c01f87f40ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840000510500144080041030010404002105000840c00210200084040000060000014000004000000c0000020000004000000
  | 1 => 0xa0108060042030130408048105003840800a105002840c00a102002840400a100002040c00810200184140061030018408006101
  | 2 => 0x3804201
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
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
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def CN : Nat → Nat
  | 3 => 18
  | 4 => 224
  | 5 => 294
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf5de91b3e947ada0e5d4f0d0e3d946f2d9646869c58c88a0c053999fbb8241a29d5f08ed96a2fe457b3fbca46e7a3e455233a4961e3597031c47f16b0f0441ef072ac1370259693a
  | 4, 0 => 0x4d3f25c34b879f074a63951c4975b815480becb346776fa441a617a741a0de573f517d0a3eedd8083e584d723cb5b94b3beb11953b23a27e3993692c38c4990538a76a5c37eabfa33574b21d332d873f331074f430af99d8306efa7b2b02ffc92aa82dec2a3e0aa42787c0f62731d9c926cbd39126b1cc14268d88832651e52c264bd07425d2248024742b2823844e0321b8876f1f60df061ea954c91c059f281bc491661ba181701b2b7b6e1949d907190820f818108b4414a11618119ad4e90d7208ba0d6343400d0d698c0cfb14300cdfc7140c598a920b0b9ad70ae5f5c2088053cc0749fa7806a649190646556e0619339e0447e0af021160fd0192fcf7
  | 4, 1 => 0x9f4ebe509d3768229c757b27973a4dfa96c66fe59466e2d2922ff45190bf1de19071ceee8e45056f8e00594a8de511c48d65192c8d1504bc8ba72d6e8af43abf8931b94d892d7dda86dae0a08587623085414b8185410abe83551c36831ab34e816508797dde1dec7cc4aadf7c51cee67c463b717c0267b87b8675837b4bdf447a0aa63779047b5975e6c08a74dc751e7390a311716cfff26e3262706ac4cc5067a022ad66a08a0465cf32f8656e799464f77a99629dbb96627ee0626021009f5f37682d5db893745c3cc4285c37839f5b3fedeb5ad36ab658ba0d5b57d18b7253a6c139535311b753421459514fe88c5135c55f50fb694e501c04b14d8fbb3a
  | 4, 2 => 0xe2859330e145315fdf78dd6ede9913b6de7bb00ada6b50c8da676691d97cbbfed7cbf6b7d759bb3cd758d555d52e7790d4db45b2d3e3affed3763eb6d1bf0264d0718dc5cf1a8013cdceae06cd7c6f4fcbdb3ab6cba35803c9f1dae6c8706d65c6a29eb3c64bf501c64a15f5c40ece2ac389cdebc2ce6f00c29ffcd0c287781fc1322582bb58cad9bacc4395ba45c650b8b5681ab8774c9eb80bd7c5b710000ab54f4a75b3972daeb1dcc6fab14b2c6fb0975966afcc57b6af3746b1af3246f3ae50886aae3fb0fdadf0a182add5f5c7ab71b89ea90e1ba2a7a3f873a4e37ef5a4d4b921a43cc3a5a3644373a0e8955da0a6dd4ea0352281a00f00b79f6c26cf
  | 4, 3 => 0xffb7fe1ffdf547b6fb26a052faf3bfa6faafcec1f9c64c23f5de91b3f57807b5f2af732bf26be9e1f20c02f9f06d36c8f04bdddbeea11b45ee3f465aee3599a1ed994ea1ed3db8c8ed2b70e5ec17d368ebf1e6bbebc8e27bea17655ee7dc6fb3e7bfbcf5e6d62483e693a61ae5574fcae5323811e3db807ee3d63ff5e37b9996
  | 5, 0 => 0x3aad02713a651888396c4ec53969660d38612d5535ae16de331074f4325ca32f317fde76311a82b930f794aa307eb7ba307c5f612fc3f2302f4a34652e7680382e3d8e532dab8b922d67a4a42b02ffc92a9ed5d02a67c01628a37bf227e9301b2789a34325aba4852569de1424766f952475946f23983dee2207550120bb82f42065d2ca1d4dc6461c3b4582199a45531922bea0184535cf18169a5718108b44174f2f6915d8fdca159311e0159132d41418223813d3f46f1329b29b1202f48c118e12cb0f34ed010f14e07c0e61c4e00c8d93860c5874e30b8a24330b1308030abfb2f70ab96fa4093e895308014fc407c3a5a30749fa7802f3e5d101bdc4dc
  | 5, 1 => 0x67f72378673db1f5672872e36614d0246610a350654eea4464f77a9964d52c7963fa61585fb2731f5ea157c85e20b8bd5e099f025d2d0e365d18f3455c3cc4285bdcdd405a008c8359d769e5598a5abf58bdb4845886b7cd575dba51562f0f645504aef35502da6753332b6352f71db551e2b7f45190973c50c5ef864dd1bd314dc0e3644d9f76f64cda277d4c8a4e5e4c6217054c5f72894b3586b34b30b26b4af3084a4a99f9974a32a42f495eec8347dafbc64790810845b36e39450bcea1440ed52d437c4c95427fa040422cdf7941e482a6413002d8409e001740844a5f4018821e3fd537103f830bdd3e7d7e313c629ee73c1396b13b6fe5523b0ff1a7
  | 5, 2 => 0xac152bebaba7e00cab71b89eab08e101a9a61157a99ddf91a958d854a89b8d3fa4f1db02a2c9a488a08aaec69c1576e99a5c251e99c116d299984c34947a526c942c4fdc93f5522d93abb0d19349eefa92822fad91ba0a629184024a9106606190a67979905e62ca8f6261f98ee8b6ce8ea784f38e45056f8d83a9948c7944218c754d388bfabfc98a74f19789a317608931b94d88e2d0e086c3088a84f654f2849c8e9983eb67dd831ab34e82af25fc823aa2aa802a81a47c6fed747c0267b8790744a976de43d376ae1edf757c0ceb74dc751e741b1943736595dc72a5407f727cf1477097074b701f82bb6e3262706c2bbd136bd535516a462c3c6890f5e6
  | 5, 3 => 0xe03b54d7df9ef59fdf90da03de9913b6de71e6faddb02deedd367023dcd2efc7dcc7aedbdca36b49dc5ba502dbec63d7dadfd5b6d93bd74ed924ce39d7e41e6fd66ae2acd57a36efd534bae3d3618861d261d02dd1d44c5cd15172ddd12de57ed11db684d033a8cacd522a8fcd48e052cc889b51cabdb969ca1e5c96c9f1dae6c8cebf2ec7f6889ac64a15f5c53b6b27c527ff03c30ea1a8c2e0b9fec207920dc1c0302dc1322582c10e5ed6bfffe9abbff1c4b2bde8f993bd669dc9bacc4395b8ff43c1b80162c2b7e44f87b6215287b5dc4aa9b5100072b4c3e291b1dcc6fab1cd926fb0cc03f1aeaea1ceae745b88addfaf74ad4a60dbacc9502dac85007f
  | 5, 4 => 0xfebb771ffeaef431fdd5b866fd5bfa9bfba707c4fb13b22efa43fcd5fa1bad9df91699e4f8a62aebf7fba5aaf5c3c714f3ca7969f373f1a7f2875aa5f273d8a3f1688853f0e22cbaf093e2d1efe48873ec9636efea113a7be94cbda8e7a3b382e7988571e7512f75e6d62483e6a66333e560f59fe5574fcae4e640abe3db807ee37b9996e33411f9e3094d36e2ba3dbbe28e9842e1386c14
  | 6, 0 => 0xf373f1a7bfffe9aba9a611578f6261f9790744a9654eea4464d52c795a008c834cda277d396c4ec5184535cf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2c02e02de7e08171de58b5967e0
  | 4, 0 => 0x28030a4963cf5cf00b00728b6855c70532422c91473163d628b49600f1172801cf1dd1ca28b40405940b2472471c0180
  | 4, 1 => 0x3872800161561c31c101968a0440075c754714c29918c48048959104714a1c72811c92cf28924a71664058b0d62d0496
  | 4, 2 => 0x5cf18b1cc5402461d729c2961471c00001c024000b50a0c960b0490004ca3c00da2d92816506491df1c40e021005e100
  | 4, 3 => 0x30b3d904a2db00f3c580004028728a1c02cc4052810c314d
  | 5, 0 => 0x400c02400453861430176891c628200a1c51c90006431c728e2400011415c924a11a28314c1d01c014610100a280187
  | 5, 1 => 0x1c101c0410050495c600604000168300c1121c900070100700104928514a28100538100b29a1cb0c7003290047147247
  | 5, 2 => 0x10010492841c11c01872400401922450092401411436401cb65000028514a0072447001410c90572801ca1851c724a
  | 5, 3 => 0x1c01cb1c728028124725300a00018624a2400c10071c704004a0070034ca2850411d71c10051c005528324c4d22832c1
  | 5, 4 => 0x1c32c524000100704a04130028a1c40490040011432c31030c4419149
  | 6, 0 => 0x10c11450450c10c3
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_154 roots_154 4 s ws hint
  | 1 => checkCutEntry dom_201 roots_201 5 s ws hint
  | 2 => checkCutEntry dom_210 roots_210 6 s ws hint
  | 3 => checkCutEntry dom_212 roots_212 5 s ws hint
  | 4 => checkCutEntry dom_227 roots_227 4 s ws hint
  | 5 => checkCutEntry dom_230 roots_230 5 s ws hint
  | 6 => checkCutEntry dom_238 roots_238 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_239 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_154 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_201 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_210 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_227 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_238 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_239 goalM u ys) : RunD dom_239 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_239 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
private theorem z4_96 : ∀ i, 96 ≤ i → i < 109 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 109 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
private theorem z5_96 : ∀ i, 96 ≤ i → i < 120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 96 = true)
private theorem z5_120 : ∀ i, 120 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 120 = true)
private theorem z5_144 : ∀ i, 144 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 144 = true)
private theorem z5_168 : ∀ i, 168 ≤ i → i < 179 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 179 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 36 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_239.map (· &&& dom_239)).sublists.all
  (rootCheck dom_239 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

theorem noCircuit : Lower dom_239 roots_239 goal_239 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_239

theorem low_239 : Lower dom_239 roots_239 goal_239 8 := S_239.noCircuit

def dom_240 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_240 : Nat := 0xaa88a200a222aaaa
def roots_240 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_240 : Lower dom_240 roots_240 goal_240 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 27, 31)] (by decide +kernel) (by decide +kernel) low_239

def dom_251 : Nat := 0xa0000000a00000
def goal_251 : Nat := 0x80000000200000
def roots_251 : List Nat := [0xcccccccccccccccc, 0xffffffff00000000]
namespace S_251
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(53, 55), (23, 55), (23, 21), (53, 21)]
def r1sG : List Nat := [0x35, 0x17, 0x17, 0x35]
def r2sG : List Nat := [0x37, 0x37, 0x15, 0x15]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x171717151515, 0x353535151515]
def goalM : Nat := goal_251 &&& dom_251
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xaa5782a68adab58203104d4e
  | 3, 0 => 0xaa5782a68adab5826ce31988
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd2e242
  | 3, 0 => 0xd238b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000000000800000008000002000000020000000000000a00000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_251 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_251 == dom_251) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_251 goalM u ys) : RunD dom_251 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_251 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_251.map (· &&& dom_251)).sublists.all
  (rootCheck dom_251 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_251 roots_251 goal_251 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_251

theorem low_251 : Lower dom_251 roots_251 goal_251 4 := S_251.noCircuit

def dom_259 : Nat := 0xa0a00000a0a00000
def goal_259 : Nat := 0xa0800000a0200000
def roots_259 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_259 : Lower dom_259 roots_259 goal_259 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0000000a0000000, 23, 31)] (by decide +kernel) (by decide +kernel) low_251

def dom_269 : Nat := 0xaa00aa00aa00aa
def goal_269 : Nat := 0x880000002200aa
def roots_269 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_269 : Lower dom_269 roots_269 goal_269 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 17, 19)] (by decide +kernel) (by decide +kernel) low_174

def dom_274 : Nat := 0xaa000000aa0000
def goal_274 : Nat := 0x88000000220000
def roots_274 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_274
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (53, 55), (49, 51), (23, 55), (49, 17), (23, 21), (19, 17), (53, 21), (19, 55), (49, 55), (53, 51), (49, 21), (23, 51), (19, 21), (23, 17), (53, 17)]
def r1sG : List Nat := [0x13, 0x35, 0x31, 0x17, 0x31, 0x17, 0x13, 0x35, 0x13, 0x31, 0x35, 0x31, 0x17, 0x13, 0x17, 0x35]
def r2sG : List Nat := [0x33, 0x37, 0x33, 0x37, 0x11, 0x15, 0x11, 0x15, 0x37, 0x37, 0x33, 0x15, 0x33, 0x15, 0x11, 0x11]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313111111, 0x171717111111, 0x313131111111]
def goalM : Nat := goal_274 &&& dom_274
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x77c228e
  | 3, 0 => 0xb653ea61469a1463
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0x34b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000000880000008800002200000022000000000000aa0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8e9671698e967169
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x170f170fe8f0e8f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 2, 0 => 0x83e1e101
  | 3, 0 => 0x83e1e10175073de9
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
  | 0 => checkCutEntry dom_206 roots_206 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_274 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_206 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_274 == dom_274) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_274 goalM u ys) : RunD dom_274 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_274 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_274.map (· &&& dom_274)).sublists.all
  (rootCheck dom_274 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_274 roots_274 goal_274 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_274

theorem low_274 : Lower dom_274 roots_274 goal_274 4 := S_274.noCircuit

def dom_297 : Nat := 0xaaaa0000aaaa
def goal_297 : Nat := 0xa2000000aaaa
def roots_297 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_297 : Lower dom_297 roots_297 goal_297 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a0, 43, 47)] (by decide +kernel) (by decide +kernel) low_227

def dom_303 : Nat := 0xaaaa0000aaaa0000
def goal_303 : Nat := 0xaa880000a2220000
def roots_303 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_303 : Lower dom_303 roots_303 goal_303 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000, 27, 31)] (by decide +kernel) (by decide +kernel) low_230

def dom_308 : Nat := 0xaaaa0000aaaa0000
def goal_308 : Nat := 0xaa880000a2220000
def roots_308 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_308
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (23, 31), (53, 55), (49, 57), (27, 59), (27, 31), (49, 51), (23, 55), (53, 61), (49, 17), (23, 21), (19, 17), (53, 21), (27, 25), (27, 63), (53, 63), (19, 59), (19, 55), (49, 61), (19, 31), (49, 59), (23, 63), (49, 55), (27, 51), (53, 29), (27, 29), (53, 51), (49, 21), (49, 25), (23, 51), (23, 29), (53, 57), (19, 25), (19, 21), (27, 57), (23, 17), (27, 17), (53, 17), (19, 63), (49, 63), (19, 29), (53, 59), (23, 61), (27, 55), (53, 31), (49, 29), (27, 61), (23, 59), (19, 57), (23, 25), (27, 21), (53, 25), (49, 31), (19, 61), (23, 57)]
def r1sG : List Nat := [0x13, 0x17, 0x35, 0x31, 0x1b, 0x1b, 0x31, 0x17, 0x35, 0x31, 0x17, 0x13, 0x35, 0x1b, 0x1b, 0x35, 0x13, 0x13, 0x31, 0x13, 0x31, 0x17, 0x31, 0x1b, 0x35, 0x1b, 0x35, 0x31, 0x31, 0x17, 0x17, 0x35, 0x13, 0x13, 0x1b, 0x17, 0x1b, 0x35, 0x13, 0x31, 0x13, 0x35, 0x17, 0x1b, 0x35, 0x31, 0x1b, 0x17, 0x13, 0x17, 0x1b, 0x35, 0x31, 0x13, 0x17]
def r2sG : List Nat := [0x33, 0x1f, 0x37, 0x39, 0x3b, 0x1f, 0x33, 0x37, 0x3d, 0x11, 0x15, 0x11, 0x15, 0x19, 0x3f, 0x3f, 0x3b, 0x37, 0x3d, 0x1f, 0x3b, 0x3f, 0x37, 0x33, 0x1d, 0x1d, 0x33, 0x15, 0x19, 0x33, 0x1d, 0x39, 0x19, 0x15, 0x39, 0x11, 0x11, 0x11, 0x3f, 0x3f, 0x1d, 0x3b, 0x3d, 0x37, 0x1f, 0x1d, 0x3d, 0x3b, 0x39, 0x19, 0x15, 0x19, 0x1f, 0x3d, 0x39]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x131313111111, 0x171717111111, 0x1b1b1b111111]
def goalM : Nat := goal_308 &&& dom_308
def NN : Nat → Nat
  | 3 => 8
  | 4 => 54
  | 5 => 52
  | 6 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe3d17cc8d23a4f43aa00d6aa86f504e37cced8996bca2c325cf5a13123752ff9
  | 4, 0 => 0xfae25e13f63c30caf526b85cf20b7b80f1a56c70e600c6dbe22f7b64dc7eb317d65e2620c4643b2cc03e04b4bc5ec917b875d072b7050967b1ea3f69aa00d6aaa77d31df991cd4f392bc5be08d323147821ae42c6df300b06d308612658a5dcf642456406220094c5e21ae0953e21a9e51292ddc4cd3f26b43fbdec84340a2ea41817b2a407d89843fdb723e3f7c30d93c4796a4358a903a34429488337946c02af9db06297c2419254854982469ac6223c07e6223752ff92183e2871a5228dc149a8ce1131f06ae11e1a01f0b7785c409b0b128068703a8
  | 5, 0 => 0xfad60e10f6a23e8ff4a0cb42e61395c1e3e717d5d858811ed7e0ed9fd5721e0dcc3c480ac7b7096ab88d9b33b779cfbbb287ced1ade2024aa9dfd713a7ec237f9e10afa39da637999d408a969a4106ed993e5f5f92bc5be08db8b30e8d6f37ef83e1b8c87f483c447c580ec67c36983e7b46110d736db2766f76e99d6b95208a63c80e9462cc3ac260ec98575e5fc0745547f2c24d9cd23845cfc0423b1a4fae3a1d9bcd2d49abfc297c2419253c0495228317d31d22015c16c45dc6149a8ce111355c350b83d5c70b7785c409b0b128
  | 6, 0 => 0xfad60e10dcddbfbe83e1b8c80b7785c4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2685030142443023895301b2443028889301c240395c4d1401c5443
  | 4, 0 => 0x1c2440d00a23709402970911008d324540102c511009a36504023853410071224440236902d008dc40a401c4c911008e14c940268dc25008dc5d340008dc54c08c91854
  | 4, 1 => 0x8db24c0a1c40948dc4d005408e070b402a99c41004d014440268d01500aa970940237dc41004c91444023510250095c4c840298c915008da4c9402671011237102c15
  | 4, 2 => 0x2379c590002870930237100923713449502471325008d624540008d424dc4ce244502340c15008e2489401c58911008dc3c9402371541257134045023715250099c40e4
  | 4, 3 => 0x232c915008db40940238502d008dd713401c246110070b2444
  | 5, 0 => 0x237102c950237102c450237102c550237184c950008d3405402389340d50008d3245400071340440009a3710402371840b502371640950007132444000a6370940008d02c5402371349050008dc4894
  | 5, 1 => 0x278dc4c9502371240950008dc589402a8dc4c95023713409502371038b5023713349502371340450278dc40b50258dc4d0502a8dc40b5023713244502371324550258dc4c95023710246502371034b5
  | 5, 2 => 0x23713247502379c4d050008dc246402389c4c950008dc2c9402379c4c95023713408502389c40b50234d0245502371340e50278dc4d05023713248502a8dc4d0501c4d0244502371338950298dc4095
  | 5, 3 => 0x8dc4c940007102c448dc4d0244602389c4d05
  | 6, 0 => 0x2371325008dc40b48dc4d025408dc4d04
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000808000008888000000000000880000008800000080aa000080aa0000808000008080000080000000800000002222000022220000222200000000000022000000220000000a0a00000a0a000000aa000000aa000000000000aaaa000000000000a0a00000000000002a2a00000000000022220000000000000aaa0000
  | 1 => 0xaa80000080800000aa220000aa220000aa22000022220000aa000000aa000000aa000000a0000000aa00000088000000aa00000080000000aa00000000000000a8880000a8880000a2a20000a2a20000a2220000a2220000a2000000a2000000a0a00000a0a00000a0000000a000000088880000aaaa00008888000088880000
  | 2 => 0xaaaa0000aa000000aaaa0000a0a00000aaaa0000a0000000aaaa000088880000aaaa000080800000aaaa000022220000aaaa000022000000aaaa000000000000aa880000aa880000aa880000aa000000aa88000088880000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x850810c0400904000000000000002240a014030187bb7ebfd7f9fcf850810c040090400000000000000c19504eaa49a61832a09d54934c00000000000000d5a75c6b7da9e7ddbf5febfcfe7e7cd5f62ab6cb3850810c040090495255c0a2da0c4000000000000067cd5f62ab6cb3
  | 1 => 0x850810c040090471ead27f53cdf0c19504eaa49a604481402806030000000000000001120500a0180c0000000000000000000000000000cf9abec556d9676adaa3f5d25f38c19504eaa49a600000000000000952c51ca412b0c000000000000033e6afb155b659e7cd5f62ab6cb3
  | 2 => 0x71ead27f53cdf2d5b547eba4be71832a09d54934cffffffffffffff6adaa3f5d25f38c19504eaa49a61832a09d54934c3065413aa926999f357d8aadb2cc2240a0140301867cd5f62ab6cb3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x21358049f781ee022b0093cf035484960001ce0191418fa2ceadee720318000d5814c40430000a3008b7b29fed821f8461440480040108d6ca0ba60842112e08f6d244a9642041d16610f629e313b5b083e22286204961028443884ed6c00f8007109dad801f000e003b18003e00
  | 1 => 0xe3bd8900ff837dffdfff6cf7fceb7f3ffed9aff8c7bf7c5d33de13ae3ef89867b8275c75b1200f704eb8eb62401ee09d61c6c48035c11861ff80cfff83effdf7ff6dbbfebbfbaffed967f957b75c5d32ce12a68fb8496ddab4cc1d7010cb30488f5dfdbffdff7b909ac024fbc0f7
  | 2 => 0x1efff17dfff87ffaffe377ffeafff1ffc4e7ffc1ffe3bd8949ff83ffc77b1293ff07ff7f7fffffbffeeebefc5f7f7e1ddc39d8949ef83bbefff17dfff87ffdffe2fbfff0fff1dec4a4ffc1ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x28408000a1010002840000061030001840400061000001440400051000000840c00021020000840400021000000000c0000002000000040000000
  | 1 => 0x344482039013480c34482000013440c00491010012040c00481000003840c000a103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 3 => 23
  | 4 => 76
  | 5 => 34
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xed202acbe03844c8dc7eb317d3d98f87c9174826b875d072b4d3d7279be54a158b43d2617dd1fdc66d308612654887ef3ffe88013856c73135fd3c3c343129aa1f7eb1561c38bd6b1a5228dc0fa9084b0b9745b70b24c92009b0b128
  | 4, 0 => 0xde4587b3dcddbfbedc7eb317d7e0ed9fd7da16ecd1ffcfc8cd0040cbcc3c480ac9174826baa24e5eb875d072b81ea993b755549ab1ea3f69a9be4ca7a77c708da2e0fa1ba148c7b59f699cda9e5a2ac29d90d5c9923f82678db8b30e83442960784139ea74b5311f72a2b1ac72698e627067bbc169da32a2679fc236645c22c45d87f72a5d756a1f5d60d8585938baee5684a7e6507ce9f2501da88d4dd0a21248f83ee544e40c3c43fc9ba343c378593c7dd2583b9b52ba3a1d9bcd3856c7313416a7ad332200a52b1f8d6b253c049521d6d3e9204a7fff1c38bd6b1a7e15b71a5228dc17287b5c11355c350fa9084b0b83d5c70b7785c409b0b1280246e424
  | 4, 1 => 0xfc5a8ce2fad60e10f6a23e8ff2c1baedf0a51340efea9007edcda13debb9152ee96d6456e8826553e2a1477ce0039b8c
  | 5, 0 => 0xfad60e10f4888f89ed7fe9cae8826553e50eaeb5e3ba7a8cde89ebbfdcde7216dcddbfbed9a7c23bd31902d8ce031ca6c9064a87c57f42c7bd61a4f29e5a2ac28f7f87aa8cf9867a842796357ede0ff67469864873eedd8273861e817284411b699ba98b634d65ce4bbbc76243c3785921d6d3e91a5228dc12fc30d10b7785c4064f0f3b025ab91d
  | 6, 0 => 0xce031ca673eedd82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x6004304c611ae5b18cf31a40318c4
  | 4, 0 => 0x8421164120ce6ac26098a1014a2094aa280a46d08412c45534a02ba0669011ac8449a8a650c8d
  | 4, 1 => 0x1da60a4042b005
  | 5, 0 => 0x820000011000280892042201440200051002000c05
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_230 roots_230 5 s ws hint
  | 1 => checkCutEntry dom_259 roots_259 5 s ws hint
  | 2 => checkCutEntry dom_274 roots_274 4 s ws hint
  | 3 => checkCutEntry dom_303 roots_303 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_308 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_259 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_274 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_303 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_308 goalM u ys) : RunD dom_308 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_308 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4_48 : ∀ i, 48 ≤ i → i < 54 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 54 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 52 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 52 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
def RootG (s : Nat) := ((roots_308.map (· &&& dom_308)).sublists.all
  (rootCheck dom_308 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

theorem noCircuit : Lower dom_308 roots_308 goal_308 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_308

theorem low_308 : Lower dom_308 roots_308 goal_308 7 := S_308.noCircuit

def dom_314 : Nat := 0xffffffffffffffff
def goal_314 : Nat := 0xbb99f755b333ffff
def roots_314 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_314 : Lower dom_314 roots_314 goal_314 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 30, 31)] (by decide +kernel) (by decide +kernel) low_240

def dom_394 : Nat := 0xc000c00000000
def goal_394 : Nat := 0x8000400000000
def roots_394 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_394
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(50, 51), (35, 51), (50, 34), (35, 34)]
def r1sG : List Nat := [0x32, 0x23, 0x32, 0x23]
def r2sG : List Nat := [0x33, 0x33, 0x22, 0x22]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x232323222222, 0x323232222222]
def goalM : Nat := goal_394 &&& dom_394
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xadfb4a010c86c458068a8c99
  | 3, 0 => 0xadfb4a01131150f1068a8c99
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe2e0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000000800080000000040004000000000000c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_394 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_394 == dom_394) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_394 goalM u ys) : RunD dom_394 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_394 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_394.map (· &&& dom_394)).sublists.all
  (rootCheck dom_394 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_394 roots_394 goal_394 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_394

theorem low_394 : Lower dom_394 roots_394 goal_394 4 := S_394.noCircuit

def dom_397 : Nat := 0xc000c000c000c00
def goal_397 : Nat := 0x800040000000c00
def roots_397 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_397 : Lower dom_397 roots_397 goal_397 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x800080008000800, 42, 43)] (by decide +kernel) (by decide +kernel) low_150

def dom_405 : Nat := 0xc000c0000000000
def goal_405 : Nat := 0x800040000000000
def roots_405 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_405
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(43, 59), (58, 59), (58, 42), (43, 42)]
def r1sG : List Nat := [0x2b, 0x3a, 0x3a, 0x2b]
def r2sG : List Nat := [0x3b, 0x3b, 0x2a, 0x2a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2b2b2b2a2a2a, 0x3a3a3a2a2a2a]
def goalM : Nat := goal_405 &&& dom_405
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xea2a777bb7224351b5262b49
  | 3, 0 => 0xea2a777bb72243510acad6a0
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
  | 0 => 0xc000000000000008000800000000004000400000000000000c0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_405 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_405 == dom_405) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_405 goalM u ys) : RunD dom_405 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_405 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_405.map (· &&& dom_405)).sublists.all
  (rootCheck dom_405 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_405 roots_405 goal_405 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_405

theorem low_405 : Lower dom_405 roots_405 goal_405 4 := S_405.noCircuit

def dom_413 : Nat := 0xc0c0c0c00000000
def goal_413 : Nat := 0x808040400000000
def roots_413 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_413
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(43, 59), (58, 59), (50, 51), (35, 51), (58, 42), (43, 42), (50, 34), (35, 34), (35, 59), (50, 59), (50, 42), (58, 51), (35, 42), (43, 51), (58, 34), (43, 34)]
def r1sG : List Nat := [0x2b, 0x3a, 0x32, 0x23, 0x3a, 0x2b, 0x32, 0x23, 0x23, 0x32, 0x32, 0x3a, 0x23, 0x2b, 0x3a, 0x2b]
def r2sG : List Nat := [0x3b, 0x3b, 0x33, 0x33, 0x2a, 0x2a, 0x22, 0x22, 0x3b, 0x3b, 0x2a, 0x33, 0x2a, 0x33, 0x22, 0x22]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x232323222222, 0x2b2b2b222222, 0x323232222222]
def goalM : Nat := goal_413 &&& dom_413
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8caf0eb5
  | 3, 0 => 0x9644acf5155bcb66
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
  | 0 => 0xc0c0000000000008080808000000004040404000000000000c0c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4e56b1a94e56b1a9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2b0f2b0fd4f0d4f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 2, 0 => 0xf0a0735c
  | 3, 0 => 0xf0a0735c9cc900fc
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
  | 0 => checkCutEntry dom_394 roots_394 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_413 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_394 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_413 == dom_413) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_413 goalM u ys) : RunD dom_413 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_413 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_413.map (· &&& dom_413)).sublists.all
  (rootCheck dom_413 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_413 roots_413 goal_413 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_413

theorem low_413 : Lower dom_413 roots_413 goal_413 4 := S_413.noCircuit

def dom_416 : Nat := 0xc0c0c0c0c0c0c0c0
def goal_416 : Nat := 0x8080c0408000c0c0
def roots_416 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_416 : Lower dom_416 roots_416 goal_416 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080, 30, 31)] (by decide +kernel) (by decide +kernel) low_162

def dom_419 : Nat := 0xc000c000c000c0
def goal_419 : Nat := 0x800040000000c0
def roots_419 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_419 : Lower dom_419 roots_419 goal_419 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80008000800080, 38, 39)] (by decide +kernel) (by decide +kernel) low_161

def dom_427 : Nat := 0xc000c000000000
def goal_427 : Nat := 0x80004000000000
def roots_427 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_427
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(39, 55), (54, 55), (39, 38), (54, 38)]
def r1sG : List Nat := [0x27, 0x36, 0x27, 0x36]
def r2sG : List Nat := [0x37, 0x37, 0x26, 0x26]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x272727262626, 0x363636262626]
def goalM : Nat := goal_427 &&& dom_427
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9d8ae63882dcd4f37f7d44bf
  | 3, 0 => 0x9d8ae6387f7d44bf372c3ac5
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe220b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000000080008000000000400040000000000000c000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_427 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_427 == dom_427) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_427 goalM u ys) : RunD dom_427 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_427 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_427.map (· &&& dom_427)).sublists.all
  (rootCheck dom_427 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_427 roots_427 goal_427 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_427

theorem low_427 : Lower dom_427 roots_427 goal_427 4 := S_427.noCircuit

def dom_446 : Nat := 0xc0c0c0c000000000
def goal_446 : Nat := 0x8080c04000000000
def roots_446 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_446 : Lower dom_446 roots_446 goal_446 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c00000000000, 39, 47)] (by decide +kernel) (by decide +kernel) low_427

def dom_447 : Nat := 0xc0c0c0c0c0c0c0c0
def goal_447 : Nat := 0x8080c0408000c0c0
def roots_447 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_447
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(23, 31), (30, 31), (62, 63), (39, 55), (54, 55), (39, 47), (23, 55), (39, 7), (23, 7), (30, 14), (62, 46), (39, 38), (22, 6), (54, 38), (22, 31), (54, 63), (22, 55), (30, 63), (39, 63), (23, 63), (22, 7), (62, 31), (39, 46), (30, 46), (23, 15), (22, 14), (54, 46), (62, 55), (22, 38), (39, 15), (30, 15), (62, 47), (62, 14), (23, 6), (54, 6), (39, 6), (30, 6), (62, 38), (22, 63), (39, 31), (54, 31), (22, 46), (30, 55), (23, 47), (30, 47), (22, 15), (54, 47), (54, 7), (30, 7), (54, 14), (39, 14), (23, 38), (30, 38), (62, 15), (23, 14), (62, 6), (22, 47), (54, 15), (23, 46), (62, 7)]
def r1sG : List Nat := [0x17, 0x1e, 0x3e, 0x27, 0x36, 0x27, 0x17, 0x27, 0x17, 0x1e, 0x3e, 0x27, 0x16, 0x36, 0x16, 0x36, 0x16, 0x1e, 0x27, 0x17, 0x16, 0x3e, 0x27, 0x1e, 0x17, 0x16, 0x36, 0x3e, 0x16, 0x27, 0x1e, 0x3e, 0x3e, 0x17, 0x36, 0x27, 0x1e, 0x3e, 0x16, 0x27, 0x36, 0x16, 0x1e, 0x17, 0x1e, 0x16, 0x36, 0x36, 0x1e, 0x36, 0x27, 0x17, 0x1e, 0x3e, 0x17, 0x3e, 0x16, 0x36, 0x17, 0x3e]
def r2sG : List Nat := [0x1f, 0x1f, 0x3f, 0x37, 0x37, 0x2f, 0x37, 0x7, 0x7, 0xe, 0x2e, 0x26, 0x6, 0x26, 0x1f, 0x3f, 0x37, 0x3f, 0x3f, 0x3f, 0x7, 0x1f, 0x2e, 0x2e, 0xf, 0xe, 0x2e, 0x37, 0x26, 0xf, 0xf, 0x2f, 0xe, 0x6, 0x6, 0x6, 0x6, 0x26, 0x3f, 0x1f, 0x1f, 0x2e, 0x37, 0x2f, 0x2f, 0xf, 0x2f, 0x7, 0x7, 0xe, 0xe, 0x26, 0x26, 0xf, 0xe, 0x6, 0x2f, 0xf, 0x2e, 0x7]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x161616060606, 0x171717060606, 0x1e1e1e060606]
def goalM : Nat := goal_447 &&& dom_447
def NN : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 12
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x81ddf26
  | 4, 0 => 0xe96bf756e516fdf8d4113e06bec637a28c4123187fdc0ce63135395e1557ae730bc774fe
  | 5, 0 => 0xfe7717c3f8719949c6651628b11a0fc4a933d76ca0144fd2926827f4432a661729c729311723811914ff5c0e1283518e
  | 6, 0 => 0xf8719949926827f4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x18813
  | 4, 0 => 0x34c4350c20468c40480c414839a346ad4348a861469cc448bda34
  | 5, 0 => 0x83daa1ac1aa4a140d50c080828614835480a820d18920d5246b06a86158358a1a820a40520d418aa08b5434
  | 6, 0 => 0x835484835434
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c000c0c0c000c0c0c000c000c000c0c00000c0c00000c0c0000000000000c000c000c0c0c0c0c000c000c000c000c0000000c0000000808080808080808080808080000000008000800080008000800000008000000040404040c0c0c0c0404040404040404000c000c000c000c00000c0c00000c0c000000000c0c0c0c0
  | 1 => 0xc0c0c0c0c000c000c0c0c0c000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffbff77dfbbf757ab3d535cca2a616ffbff77dfbbf757aa2c1258c20a414df93e73dbbb57478b11431c8a206068b11431c8a2060644c088a214c09e90040088204408a8000000000000000000000000000000ffbff77dfbbf757bb3f775deb3f61674eebce375df9f90040088204408a85593e52539b5343
  | 1 => 0xab7d5bdece6aebeaa6c1adac64acbc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7667fc1efefc67f7667fc1efefc67f00005c0082fc05f0000440080f805cfe7fbdfe7fed7a77667bc1e7eec62700001c0002ec007b21fdc0e93fc1ff1005c40880f807c32079c0e12ec02700001c0002ec007effa3bf77f07f834de023f16c03e00899843e181139d8ffffa3ff7d03fa0ae7a19f63305383
  | 1 => 0x77e7fe1ffefee7f5185e609ccfac7c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840c00a101002840000910000204080061020018404006100000840c0021020008404002100000000c0000020000004000000
  | 1 => 0xe02080b004201013440400e101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 3 => 5
  | 4 => 35
  | 5 => 46
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xfcaf3751e9e96c8d837e80b74d549c9444cdbfed
  | 4, 0 => 0xf8719949e99d154ee76725f5e25c48c3de4d381add2aa0efd24113b1cd477828cd11425fb9c89b9ab11a0fc4af735ff0996381a5973eaab3926827f48d555dc580cf74407d706d7c79777c48788cc2e34dd211cb4d549c944b469d594b206f4d4505376233b143de2e7a84292c6e877d24cfa8f7202f796c1fd20cef1f5ae63c1723811914c8fd28061dc127
  | 5, 0 => 0xfa2727ccf8719949edee642be95ae768d78af2f0d6c4c459bf9b504abafd302bba370194b38f2be1af11e56faef5eab9ae5f5a8faca1f365aabc69b4a4d56069a3e140159d3cac0298152f9a941db677926827f48fd09a8687e4f2d687ca286d8351761378e88d86788cc2e364808918610e411f424b34b041223bc23b193a0c37333aad33131b9031be3ccb306974cf2c6e877d245d5066217c8a63212a26ee1e8b7747157cd14515307a0614ff5c0e12df1c31061dc127
  | 6, 0 => 0xaabc69b415307a06
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x139ce4b
  | 4, 0 => 0x5ab6a168220c822d45330eb8ad6b7890c828c25b989
  | 5, 0 => 0x411880000000100000084301803380e210840100e20006000002000c2
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_162 roots_162 5 s ws hint
  | 1 => checkCutEntry dom_416 roots_416 6 s ws hint
  | 2 => checkCutEntry dom_419 roots_419 5 s ws hint
  | 3 => checkCutEntry dom_446 roots_446 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_447 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_162 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_416 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_419 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_446 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_447 goalM u ys) : RunD dom_447 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_447 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
def RootG (s : Nat) := ((roots_447.map (· &&& dom_447)).sublists.all
  (rootCheck dom_447 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

theorem noCircuit : Lower dom_447 roots_447 goal_447 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_447

theorem low_447 : Lower dom_447 roots_447 goal_447 7 := S_447.noCircuit

def dom_448 : Nat := 0xcccccccccccccccc
def goal_448 : Nat := 0x8888c4448000cccc
def roots_448 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_448 : Lower dom_448 roots_448 goal_448 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 27, 31)] (by decide +kernel) (by decide +kernel) low_447

def dom_462 : Nat := 0xcc00cc00cc00cc00
def goal_462 : Nat := 0x8800c4008000cc00
def roots_462 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_462 : Lower dom_462 roots_462 goal_462 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 30, 31)] (by decide +kernel) (by decide +kernel) low_176

def dom_475 : Nat := 0xcc00cc0000000000
def goal_475 : Nat := 0x8800c40000000000
def roots_475 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_475 : Lower dom_475 roots_475 goal_475 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c00000000000, 43, 47)] (by decide +kernel) (by decide +kernel) low_405

def dom_476 : Nat := 0xcc00cc00cc00cc00
def goal_476 : Nat := 0x8800c4008000cc00
def roots_476 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_476
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(43, 59), (58, 59), (43, 47), (30, 31), (27, 59), (62, 63), (27, 31), (26, 10), (27, 11), (43, 11), (58, 42), (43, 42), (30, 14), (62, 46), (58, 63), (26, 59), (43, 63), (27, 63), (30, 63), (26, 31), (43, 46), (27, 15), (26, 14), (58, 46), (26, 11), (43, 15), (62, 31), (26, 42), (30, 46), (62, 59), (30, 15), (62, 47), (43, 10), (58, 10), (27, 10), (30, 10), (62, 14), (62, 42), (26, 63), (26, 46), (27, 47), (26, 15), (58, 47), (30, 59), (43, 31), (30, 47), (58, 31), (58, 14), (27, 42), (43, 14), (27, 14), (58, 11), (30, 11), (62, 15), (30, 42), (62, 10), (26, 47), (58, 15), (27, 46), (62, 11)]
def r1sG : List Nat := [0x2b, 0x3a, 0x2b, 0x1e, 0x1b, 0x3e, 0x1b, 0x1a, 0x1b, 0x2b, 0x3a, 0x2b, 0x1e, 0x3e, 0x3a, 0x1a, 0x2b, 0x1b, 0x1e, 0x1a, 0x2b, 0x1b, 0x1a, 0x3a, 0x1a, 0x2b, 0x3e, 0x1a, 0x1e, 0x3e, 0x1e, 0x3e, 0x2b, 0x3a, 0x1b, 0x1e, 0x3e, 0x3e, 0x1a, 0x1a, 0x1b, 0x1a, 0x3a, 0x1e, 0x2b, 0x1e, 0x3a, 0x3a, 0x1b, 0x2b, 0x1b, 0x3a, 0x1e, 0x3e, 0x1e, 0x3e, 0x1a, 0x3a, 0x1b, 0x3e]
def r2sG : List Nat := [0x3b, 0x3b, 0x2f, 0x1f, 0x3b, 0x3f, 0x1f, 0xa, 0xb, 0xb, 0x2a, 0x2a, 0xe, 0x2e, 0x3f, 0x3b, 0x3f, 0x3f, 0x3f, 0x1f, 0x2e, 0xf, 0xe, 0x2e, 0xb, 0xf, 0x1f, 0x2a, 0x2e, 0x3b, 0xf, 0x2f, 0xa, 0xa, 0xa, 0xa, 0xe, 0x2a, 0x3f, 0x2e, 0x2f, 0xf, 0x2f, 0x3b, 0x1f, 0x2f, 0x1f, 0xe, 0x2a, 0xe, 0xe, 0xb, 0xb, 0xf, 0x2a, 0xa, 0x2f, 0xf, 0x2e, 0xb]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x1a1a1a0a0a0a, 0x1b1b1b0a0a0a, 0x1e1e1e0a0a0a]
def goalM : Nat := goal_476 &&& dom_476
def NN : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 12
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbcafb762
  | 4, 0 => 0xf5554288e6aa5965de3eca119063cfeb671b2be4447eb8aa361fbe331cf497c808aa3c7d
  | 5, 0 => 0xaeda1543aaa94733a5f7dc6f96649e9989c460c3821a434e6ec5495944d7ded9447d97c0284a1c14105459f20668f9c7
  | 6, 0 => 0x89c460c3284a1c14
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x18813
  | 4, 0 => 0x50c204839a346ad43469cc4468c4048bda34034c438a861480c414
  | 5, 0 => 0x41480a41ed50d60d50c2a08b5434835491a820d18900d50c0906a0c55835480ac1aa4a141050c2906b1435
  | 6, 0 => 0x835434835484
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00c000cc00c000cc00c000c000c000cc000000cc000000cc00000000000000c000c000cc00cc00c000c000c000c000c0000000c0000000880088008800880088008800000000008000800080008000800000008000000044004400cc00cc0044004400440044000c000c000c000c000000cc000000cc0000000000cc00cc00
  | 1 => 0xcc00cc00c000c000cc00cc0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffdeffefdeef5faaf8ec3af484742affdeffefdeef5faaa8c432a4806422df52bfcfd6eb1f88f02838f40430288f02838f4043028407110502330b55002100102110a05000000000000000000000000000000ffdeffefdeef5fabf8eefafdccf4aa70fd7c70bfbcfd7002100102110a055552bcc596e91d8
  | 1 => 0xafafc3bf6957e2faaad433a6916e27
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x726ffd0f6fff07f726ffd0f6fff07f0005840240fc07b00008402007c033fbef7dfd7ff73ec726f7d0d6ff706c0005040040f4068b387f40e72fc37f1002d40a007c0373207740c62f406c0005040040f4068effd2bf5ff83fc84c780bf18d03c808d9082f29008f93fffa7bfdbf03f84abed21f476813c8
  | 1 => 0x767fff0fefffc7f5412de0b897ec37
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840c00a102002840000910000204040061020018404006100000840c0021020008404002100000000c0000020000004000000
  | 1 => 0xe020807004202013440800e102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 3 => 5
  | 4 => 35
  | 5 => 46
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xa310d3cf92ef70767f40235976b946b23d466c5b
  | 4, 0 => 0xec3138f5e4c72bd3e489f425cb67d808cb4f086ac41685b0bb7a5319aeda1543ad78d1b0a72ff7cea0d2b24f948c58cb93dafdd99021410b8eba812489c460c387978b858666d181830faf7681d4bb727f4023596f67aed86d5844a44a26ca573f0b3d8b34ea59ea284a1c1422877517209ffe9f15bf60a5105459f20f1bfc110d4b04aa01e72a6701319532
  | 5, 0 => 0xf4e50fade8d7b5a9db571c25cea0d20dc659df8fb7a2ab38b1c8f475b05158e0a9cc1ccaa7017ccda6522388a4eeb518a347bfffa075afc3936acafe90e6c3ea9081228a8f7168698b79ef4689c460c3891ab42486a5485b83e7ecfe828e2dcc7e3ba06b6b50e1d861addda65e3207434bfe8d01492f0284476c76f244d7ded94029ec913d868c8134ea59ea301b16bc2c77789d29ffaa97284a1c1427a06f75209ffe9f0fe9b5d80d4b04aa099147dc087bc17c050759fb
  | 6, 0 => 0x86a5485b0fe9b5d8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x139c973
  | 4, 0 => 0x2d6542d09711272bd05305615ad0c62e226a9686408d
  | 5, 0 => 0xa0084000800300c0008400280e000001000210800009c0110c20180e1
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_176 roots_176 5 s ws hint
  | 1 => checkCutEntry dom_397 roots_397 5 s ws hint
  | 2 => checkCutEntry dom_462 roots_462 6 s ws hint
  | 3 => checkCutEntry dom_475 roots_475 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_476 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_176 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_397 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_462 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_475 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_476 goalM u ys) : RunD dom_476 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_476 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
def RootG (s : Nat) := ((roots_476.map (· &&& dom_476)).sublists.all
  (rootCheck dom_476 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

theorem noCircuit : Lower dom_476 roots_476 goal_476 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_476

theorem low_476 : Lower dom_476 roots_476 goal_476 7 := S_476.noCircuit

def dom_496 : Nat := 0xf0f0f0f0f0f0f0f
def goal_496 : Nat := 0xb09070503030f0f
def roots_496 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_496 : Lower dom_496 roots_496 goal_496 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 32, 33)] (by decide +kernel) (by decide +kernel) low_239

def dom_509 : Nat := 0xf000000000000
def goal_509 : Nat := 0x9000000000000
def roots_509 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc]
namespace S_509
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(50, 51), (49, 51), (49, 48), (50, 48)]
def r1sG : List Nat := [0x32, 0x31, 0x31, 0x32]
def r2sG : List Nat := [0x33, 0x33, 0x30, 0x30]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x313131303030, 0x323232303030]
def goalM : Nat := goal_509 &&& dom_509
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x83f0fd98745e66f01eb2229a
  | 3, 0 => 0x83f0fd9838b7111f1eb2229a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe242d2
  | 3, 0 => 0xe2e0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000000a00000000000050000000000003000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 4 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 4 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_509 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222, 1)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_509 == dom_509) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_509 goalM u ys) : RunD dom_509 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_509 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_509.map (· &&& dom_509)).sublists.all
  (rootCheck dom_509 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_509 roots_509 goal_509 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_509

theorem low_509 : Lower dom_509 roots_509 goal_509 4 := S_509.noCircuit

def dom_514 : Nat := 0xf000f00000000
def goal_514 : Nat := 0x9000500000000
def roots_514 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_514 : Lower dom_514 roots_514 goal_514 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c00000000, 48, 50)] (by decide +kernel) (by decide +kernel) low_394

def dom_532 : Nat := 0xf000f0000000000
def goal_532 : Nat := 0xb00070000000000
def roots_532 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_532 : Lower dom_532 roots_532 goal_532 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c0000000000, 41, 43)] (by decide +kernel) (by decide +kernel) low_405

def dom_537 : Nat := 0xf0f00000000
def goal_537 : Nat := 0x70500000000
def roots_537 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_537
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(33, 41), (43, 41), (43, 42), (35, 34), (33, 32), (33, 40), (35, 41), (35, 42), (33, 34), (35, 32), (43, 34), (43, 40), (33, 42), (35, 40), (43, 32)]
def r1sG : List Nat := [0x21, 0x2b, 0x2b, 0x23, 0x21, 0x21, 0x23, 0x23, 0x21, 0x23, 0x2b, 0x2b, 0x21, 0x23, 0x2b]
def r2sG : List Nat := [0x29, 0x29, 0x2a, 0x22, 0x20, 0x28, 0x29, 0x2a, 0x22, 0x20, 0x22, 0x28, 0x2a, 0x28, 0x20]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x212121202020, 0x232323202020, 0x2b2b2b202020]
def goalM : Nat := goal_537 &&& dom_537
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2977382d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000c0c00000000a0a00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1301b7677fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe39cac60043
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_537 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_537 goalM u ys) : RunD dom_537 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_537 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_537.map (· &&& dom_537)).sublists.all
  (rootCheck dom_537 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_537 roots_537 goal_537 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_537

theorem low_537 : Lower dom_537 roots_537 goal_537 4 := S_537.noCircuit

def dom_545 : Nat := 0xf0f000000000000
def goal_545 : Nat := 0xb09000000000000
def roots_545 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
theorem low_545 : Lower dom_545 roots_545 goal_545 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf00000000000000, 49, 57)] (by decide +kernel) (by decide +kernel) low_509

def dom_551 : Nat := 0xf0f0f0f00000000
def goal_551 : Nat := 0xb09070500000000
def roots_551 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_551 : Lower dom_551 roots_551 goal_551 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0000000000, 33, 41)] (by decide +kernel) (by decide +kernel) low_514

def dom_552 : Nat := 0xf0f0f0f00000000
def goal_552 : Nat := 0xb09070500000000
def roots_552 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_552
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(43, 59), (58, 59), (50, 51), (49, 57), (35, 51), (49, 51), (33, 41), (43, 41), (58, 42), (49, 48), (43, 42), (58, 56), (50, 34), (35, 34), (50, 48), (33, 32), (35, 59), (50, 59), (33, 57), (33, 51), (49, 59), (33, 40), (35, 41), (33, 48), (50, 42), (58, 51), (35, 42), (33, 34), (43, 51), (50, 56), (43, 57), (49, 56), (58, 57), (49, 41), (35, 32), (50, 32), (58, 34), (43, 34), (58, 48), (49, 32), (43, 40), (58, 40), (33, 59), (33, 56), (35, 57), (33, 42), (50, 57), (49, 40), (58, 41), (43, 56), (49, 34), (35, 48), (35, 40), (50, 40), (43, 32), (58, 32), (50, 41), (35, 56), (49, 42), (43, 48)]
def r1sG : List Nat := [0x2b, 0x3a, 0x32, 0x31, 0x23, 0x31, 0x21, 0x2b, 0x3a, 0x31, 0x2b, 0x3a, 0x32, 0x23, 0x32, 0x21, 0x23, 0x32, 0x21, 0x21, 0x31, 0x21, 0x23, 0x21, 0x32, 0x3a, 0x23, 0x21, 0x2b, 0x32, 0x2b, 0x31, 0x3a, 0x31, 0x23, 0x32, 0x3a, 0x2b, 0x3a, 0x31, 0x2b, 0x3a, 0x21, 0x21, 0x23, 0x21, 0x32, 0x31, 0x3a, 0x2b, 0x31, 0x23, 0x23, 0x32, 0x2b, 0x3a, 0x32, 0x23, 0x31, 0x2b]
def r2sG : List Nat := [0x3b, 0x3b, 0x33, 0x39, 0x33, 0x33, 0x29, 0x29, 0x2a, 0x30, 0x2a, 0x38, 0x22, 0x22, 0x30, 0x20, 0x3b, 0x3b, 0x39, 0x33, 0x3b, 0x28, 0x29, 0x30, 0x2a, 0x33, 0x2a, 0x22, 0x33, 0x38, 0x39, 0x38, 0x39, 0x29, 0x20, 0x20, 0x22, 0x22, 0x30, 0x20, 0x28, 0x28, 0x3b, 0x38, 0x39, 0x2a, 0x39, 0x28, 0x29, 0x38, 0x22, 0x30, 0x28, 0x28, 0x20, 0x20, 0x29, 0x38, 0x2a, 0x30]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x212121202020, 0x232323202020, 0x2b2b2b202020]
def goalM : Nat := goal_552 &&& dom_552
def NN : Nat → Nat
  | 2 => 1
  | 3 => 17
  | 4 => 282
  | 5 => 426
  | 6 => 96
  | 7 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x26771f97
  | 3, 0 => 0xf1330b7ceeaf76ddebbd8b1fe5735a35d98f9a2ec3fc9e57b62f4a6ea69233d39ce1f2f08c952f827e5356387834e17d701d48a26b84acff6665062555ac547f0adadd73
  | 4, 0 => 0x495ff24348efac70476a0d3d436411d04356e8b14130416a40d1cca73c98feda3c6da3be3a10125b395295d537198a2a36cec561351aa9cc347272f13424e970340c05333334211a32e0bc5d31598a3230fb156f30cb188730279d682d1682e42cb414f02c3e7fd22bd71f862aba3074297bde9d294c94142922bc3d2908e17826f2cf2f251148ed24e33c0224aa6a1f232e1f59216a8e311e26ad021dee64ab1d11ed041c3a08eb1a1dacc11971395115c8ce2d1499c5a113bac89312d036231193d6f9110b77d60e51f3ef0e404a5b0d91bbc20d6a40e50a88b11009da42450951a7350791dd350592c93205484566046a3c550452014703b1fe6803239775
  | 4, 1 => 0x7de58afa7db071df7ba8e7ea7b6e012779c2a242775f3fca76c8c506762f7263758a732f74837993742d487d740c2a4d740526ff73d156ca726e72a67140cb0f6f6b5a476da301926d9a50d56d1082896bd230b26acb37166a53e7d069390b1368ec763a68ae385367888892674be3d665d372c36583ff636476e4a5641be3f9639000ee637e035b6354cd6b62b7141462285e78612a3a7c6014c5175f7738265eaf27045e905b005e9022655e0deddf5d8961645c8f7bdb5b5a64845abea2285a9e1b215a63a17c5481067e5455ab62526be02c5247fad3523336b64fa080ee4f234b1b4d7bf1114d17bda54bbfd0134ac8c4014a4241a24a30224d49db3cb8
  | 4, 2 => 0xac337c4fab72938da9fcbc3da9dedaa7a9219745a8515d58a7e3a5a6a78ddcdca733d661a6e1a2fea5125ea4a483b594a418d364a3f40f1aa347d53ca0954e87a0643ff49fe058d09f6954c89dd59a5f9d2960819c5b271a9c3ad07c9bfdad6e9ab9e1e79a69aeda99c1e41598868e1197d088f296db2f2c96d75893965f85eb94a0abda930d87689268195691fb0c4890f2025190bcba71903fe0ab8e1846758d1f16168c8199de8b6a25188b5fcd9888afd6d98842c9cb87b46246875cefac870477f486fc5665869f021a85db07c68591976e854158dd833a2bdb8336d03080de9ae7806da7157fd227017f7171c67ee520847ee29ece7ec248307e1da648
  | 4, 3 => 0xde02c80dddb9a937dd198336dcd759d8dccfd97edb6e2451da4a641dda22e940da0a5763d6933806d659b9f6d61f1f13d5c29177d5ae1e9ed5082fbfd4f6a09cd4e7d921d3e22cd4d3dbf543d36140b9d3402289d319696ad2b0ac6dd1b5e1d4d1b51a42d194c3a4d02148fbcee9bb04cec96466cc1727d8ca243877ca1e0fbdc8f869f0c8509f2bc7dc8127c7110488c51121e9c360e3a0c1a8e92fc03bdd0fbf137fb5bdaddb71bbb6ddd4bb968736b9b591dfb89591b4b7823bc4b6da70ffb6839a92b6627c62b3b4febab3971d24b2a218e0b229f673b2099fd5b1c40059b163c709b05a2b63aecaa121adac5197ad0017b9acb9631dacaa39e5ac83a425
  | 4, 4 => 0xfdddc9a4fc4fdf12fc1530e9fbba8566fab1f9d8f4e71af4f4be2991f3be5363f27191b4f2475907f23bd03cf025fa8def7070feef61a619ef5669ceee9fb4d6ec1d5b81eb3f7dc3eb2ed877e937f513e92e076ee60b0a8be4213cc8e2651904df7fb296df746f50
  | 5, 0 => 0x22587da62214a645217105241dcb2a8b1d818b141cc03da31c90e2401c3a08eb1be742e81b5906701b5290691b248f811a87d3d61a5ee27319d285861977068618fd2d4617b24bb417660d6d16eb587916735d43151129e014d59aa314406db8143a72cd13519a6c132e09171281c66e11a300d0119a4dec1182aa32116afe3810e237e710a8725f103fb5620ff8b7000fbec4090f44eac90f21a8400f20e6950db051f00d50bbd30ce44c8d0bfaad480b83740a0b4a0f770a7076020a2140a709a864e009581e28068772e5063d1f1905ece82d05dfa82004a00d7d03e9246203cdaf89027557710191ccfa01126e0100ea4f2a00c9f88c0068fe2a00315132
  | 5, 1 => 0x4f22dfee4d5827734d3328ab4d2c6ee14cd4b3e84be0fce44bbe2f2948c13e82473c05c846e0b02a469d170646923c7a442fa55a442c1a2d4413632643f9922243b4f06643742c6442d74e5b4035d9e23ef6f91f3ed6a2813e3dfb273df87b823cb8d9a03c9f75cd3b391e873a414fa539fcade939a439de395295d5382932ec3777feed37198a2a34793e82345d0ce53385c52332e7335032e0bc5d32b8ab4d329854af3229b6ca31ff1fe131f5944131a1cdec2f9a53582f1a857c2ec0ebc52d4993e62c34d5c72c29fb3b2c147f292c0b420f2b2fbda82a68581a2a57959f29ab21e7298acb4928aca0e82739cd91256242ff251148ed23a45b3f2354aab2
  | 5, 2 => 0x791071a078a947f6780c0c7577bc4179775f3fca76ff9fdd76bcabef7677c7487422ef7d7324b1cb72ef076b71f0a56d70c32a0f706fc552703660bf700a5fc56f7a11b56e5a217c6e20bbd46da6fd4d6d0ac61f6ce34b426ca5f18f6a9342416a5150976a17ec046810af88670c42b7670ae79266ebec196697ea6d6603fa4965d9cb6c65c1cdc36546778664aecfbb63b5a3f063aac964635a1e586178d93f612bf01060bc8fdc5e905b005d54003a5d45876e5d33a99c5d28d74e5c4bb7cc5c2a999c5bcd589b5b8e3509595f3a5e57c096c256e50ed455bef5a954d818835254cdd25228ce9651a22207509e520d5013c6a74fafaac54f8f54274f8d64a5
  | 5, 3 => 0x9ccf85bd9c4f51779a69aeda9998f2b299891cb898868e11984dab1d97a59dde978547409703116396fb85ca96e183f196db2f2c96281653959c40bb94d4ce6394ca05b892100f73918837ba90b16c5d90afa6fb908f505d8f00124d8ece4b948eaafc028d8f5d238d22ecaf8cb254108be3fe3e89c92346895544eb8857ccf68800859487abcf2b8769dd8186f7647e86d70de08669db51860b427b85d60c4885c589838517f1088503953f84f2b98584b9e759844fdfe682618a7381a11514818c75e2817483f680f4150580016d9b7fe116fd7f103c127ed5e8677e9b729e7c52fffe7ba8e7ea7a2807cf79ea847979e2f8e079c2a242799a6a117997be76
  | 5, 4 => 0xbd58e73ebce1dd14bc71a7c3bc515125bc40d68ebbc6219abb90eb67bb7493efbadd54e8ba9de6d7b9b591dfb7823bc4b5e0998db45363cbb3fa10dbb3197c24b2d0adf2b2a218e0b20ddf1db1bc5172b163c709b024d898affd4f62aea0c4a4adc9f947ac9d0f47ab17e83aaa61e7d1aa24a342a96139a7a9589266a8e9d663a7ab848ca7126ee7a6c81408a6b3c342a5d738aea4daeccba4897552a3e67561a3859d0ca361f273a3415f35a2de166da268c6d3a205ed9aa1d8954fa1b77359a166c84da15fa5bda15de05ba13d89bda11f09e3a108538aa0882395a07388039fe058d09fb8c3f39fb7676d9f6954c89f27cbe79f106ea99e8d10e09e2a6657
  | 5, 5 => 0xe5e0664de5b82e81e597b14ae318c448e2b410cde14e092ae0eac062e0922b7fdeb393aedd297c3cdd0a1e64dd02a3a4dcf85dbddcddd0cbdc99bad5dc52c80edc3d93cedbdf6ecddb640ae2d9596378d937d606d8deae84d7ad52ccd795c6add793746ed7731dd0d6d9e902d56195f6d50fbb58d5082fbfd4e7d921d4666188d3dcaa8bd34a6127d2e17858d2b0ac6dcfe7a68ace8be5d2ce810b46ce4bc366cd3d6582cb67a29fcb4fed42cb2f96a4caae1f0bcaab593cca10a2d3c8f869f0c8b08309c8307524c7f972e1c778288fc62f640dc5b87920c5768776c4d3a355c49380e9c368a641c1e49655c19a965fc102e450bfadbf09bf8153bdbeb4066f
  | 5, 6 => 0xfe3eb77dfdcae604fd90d45efd8dfdb2fc33f0e8fc1530e9fb73583ffaa8e8a1fa99becafa889203f96b54f8f7d6bc65f7496e40f711b60ff6a1e3c1f65062f0f637099ff58ee5b9f4ac0158f48baabaf48a73e6f46a1d48f412a387f3f275ecf2634b19f25cee6cf23bd03cf206bad0eff115e5efb8ff68ef98a8caef7070feeef2cffeee58cbdbede93458ec297f46e9c28544e9019c82e8838dbfe8407b0fe6e1beb9e6b0a03a
  | 6, 0 => 0xb44bb4e4b1365cf5adc9f947ac8b0ad6a8873b8ea77e1a78a66c961ba19b219da08823959cfff8ac9c18802a9a69aeda97a6ac7596cfe11890b16c5d8be3fe3e8ae730688792f8b18008f93480016d9b7fe116fd7ddab63476492b1e7628d48070b1b6fc706fc552703660bf6d7bc0806b80965a699a4b0464aecfbb61aec0a15f7daf195af68d3e58b398765859642f58390d9157c096c255dce21555abd9604edfb33d4cbb8bc14cb0b1354cafef8a4a31d7e13d06c64f3c8c115b39a439de3229b6ca2febf7612d73ec65232eb69422587da6217105241c429ca31b2f9e9b18a03b2917b8c2a7151129e0124e277b103fb562068772e50191ccfa00b83385
  | 6, 1 => 0xfab0743afaa8e8a1fa889203f82c6687f58ee5b9eef2cffeebd6a33ce99479cce9373903e53a8d81e2713cc9df564ac1ddb1e929dd91928bdcf85dbdda252a1fd76a89e0d0535466ce62328acde77d96c7b97b7fc76306c7c7582c3bc3852305c25f4b49c1e49655c1af6022bfced87fb82c53d8b7823bc4b6434d53b48a22cf
  | 7, 0 => 0xac8b0ad6a088239596cfe1181b2f9e9b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 20
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x291a2
  | 3, 0 => 0x3e36283003e2923e36273542100343211333e2a083663e2a3211a1133e2e213432903329170333e2921346211a33e36293773e293662d1a3
  | 3, 1 => 0x6d3e213
  | 4, 0 => 0x693e3617474433e214663e3c21477402f21477542d2145d2d211a47b43210a4775c21174693e362a477662d174775d362545d3e210e47b21170a47769211745d362d1a44f433e214
  | 4, 1 => 0x5c433e2147b5d211746c432f21466433e2d400772917369433e2144f43360045d48432147769413647766211745d4321104775b2117455362f1744f3e362d4654321034775d21184
  | 4, 2 => 0x69413e364663e21174693e362d44f36170345536170a400463e21370423e2145d4d361a4754321034774336284772117084664a43364663e361740077432937743361d45d3e3d214
  | 4, 3 => 0x5d55362a4433e21084544321034433e211245d211a0044f43210345543210a4693e2d21469433600477663e2d466433e2145543360a45d4d211a4772421174664a432144f43361a4
  | 4, 4 => 0x6c5d21174774336234663e2d2146643360046943361a455362d0a4433e242146936170345d423e21443362f0c4795d211745d43360f4663e362d45d563e2a47753433645d3b211a4
  | 4, 5 => 0x3e362f2a477382117477714121466432d034003e2111353433e3646c4332214694321034432104034772f211745d4b431b4664321004774331214776e432145d55211745d473e364
  | 4, 6 => 0x713e362d4775f2117469362d1a44a43362f43e362f174433e363146643361a45d493e21477695736443360c0a46636170343e362d0745543360d4734a432145d473e214774323214
  | 4, 7 => 0x664d3e2145d4b3e2d4433e2f2147770211747721170a46643210344a432f21445433e2143e2f21174433e31214664d3e3646643211a47750433645d563e2d4724321024662117034
  | 4, 8 => 0x3e36170a443210803468433e214433021034775d211547b693617451432f2145d36170c4775d29174703e362a4776639174785d2117477661c174723e362a43e362a0a443211a124
  | 4, 9 => 0x77431c0845d43210c4703e211744a43210a4663e3b2143e21170a44324210347752433643e362f2d45d3e3c214775d211947b6943364703e361744a43360a4776743364724321064
  | 4, 10 => 0x432f210047743322145d3e362a47736291747b66361747772412147741210a466433e1c477463e214775d2117477322117470433e214775243214433e210a43e2f2d21461433e214
  | 4, 11 => 0x3e362a264463e36214703e362d4362f170345d3e2a2143e362d0a45d43210647729211747726211747b662117452433e3645d362d0c47b5b211747743362947b6643364776221174
  | 4, 12 => 0x4d3e362f4432f211a4703e2d2142f21170345d4a43214723e2d2143e2d210a47766433445d3e211745d4c3e21452433e2147743292147b6643214775d2116443362f1a45d4a21174
  | 4, 13 => 0x5d3e362d43e36322d443361a0a45d3e2a0e436170a0344643210346955433644d3e2f2145d514321462433e21472432100443210a004432f210347765211745d433e214433e32214
  | 4, 14 => 0x43210a0345543360945d413e214704d3e3647043211a46b5d3e2a45d3e2d2144d3e360a47243211a443211a0a400663e2d372211703421170a034773e2111477432e2144e433e214
  | 4, 15 => 0x77662a17469563e2d4704d3e2146955362d43e36211144d3e210a47754362a45d362a1a466431c0347043210344f43360145d21170043e362d26465433e2147243210344f43360c4
  | 4, 16 => 0x5d43211a4703e3b2145d21170345d55423647b432f2142117110345d211a1747a5d211744336320347b2f21174554336084774f211747766432a45d361a1747b362f174775d43254
  | 4, 17 => 0x433e2105477422f2145d4d3e2146243210347b36170a443322103443211103477432a0845543362445d4b43204
  | 5, 0 => 0x774321044775d3e362a5775d43362d55d4321200355d433e21175774336322d5775d432a0e55d55433b365774f43363357770433e2155d5943360355d554f433657772433e21577433e210a5775d362d1755d433e211e5
  | 5, 1 => 0x7c77432f215776b5d432a5775d432d21500775c4321480776643365774d43360a5005d3e3b2145d3e362d2a5007766432d477554f43365815d5543365765d5543365776959432d55d59432103500776943214775d2d21175
  | 5, 2 => 0x774d43210a50069433e3645d432f210355d43332103577695943365775d36211755d43360b035773621171157754432f2157743362d26570433e362150077663617472433e36215775d3e36175433e36210a5775d4341215
  | 5, 3 => 0x77664321477694336335775d433e2155e5d43210355d433e362d55d59362d035775d4a4321500776621174005543362f4007b5d36174775d3e211755d593e3b36577433632215774336211158177432f21580776643215
  | 5, 4 => 0x5d4a43362157c7772432157772433b2157c7743210a55d3e3621175007b5d432145d44432103577665a432157f7772432157f7743210a5775943360955d433e2d21577645d43365007b5d2117477432f21035776943362b5
  | 5, 5 => 0x4f4336034005543360a45d433e211b543362f21035775d4d21175775d3e362d500693e362d4725d43210355d43210a0355d433e362155d43362a03500774321084776959362d50066433e36477645d43215775d5843365
  | 5, 6 => 0x77664333215777243361f5775d43210e500726c43214777243210357743210a0355d43211e03577594336085775d21170e5775d3e2d215007743242145d43361703577664336335775d4d432150066433e21400775d42214
  | 5, 7 => 0x776943361755d3e362d215594f4336035777243211f5595543360a57766433c2155d4d4a43215776b5d2117577594336245776943362a57c775d21175775d3b211757766432f215775d59423657f775d211755d432117035
  | 5, 8 => 0x775d43211a58077432f2155d43362d035775d2117035005d55433645d433621005006943360340077362f17477754336215774f43362d5005d55361745d4d433e215775d5443215724336210354336210a03581775d21175
  | 5, 9 => 0x6b5d433e2157759432f2d55d432d210350077432f2147c5d433e2155d433e3b215774f433e365005d55432147f5d433e215006c5d4321400772f21174777243361c5775d57432157743361c0a5775d432c215775d4d3e365
  | 5, 10 => 0x775d362a1c50077464321477635d4321500664336034775443362155d4336211a5815d433e2157759362f1757769362d1755d3621170357d776943365777243211c5776643361757743211c0a5775d433d215775d4d3e215
  | 5, 11 => 0x775d3e3b215775d3936175775d59432a5775d361c17500664321034807743210a55d4d3e362155d433e210355d433e2c2155d433e211a5005d55362d400433e362f477664321175776943362d55d433621035007736170a4
  | 5, 12 => 0x777043214775d211c1757759432d0a500777243214007743210a45d433e3a215775d4322215775d2117145774336332f500433e2f2147769432d21577665d2117500777221174007721170a47b5d43211755d5543362f5
  | 5, 13 => 0x77725a4321559433e362f569433e362d577724336205774336200a5775d43352157743332f215775543362f5775936170a577694336215007766431c45d4d4336035775d432114577433621045775d39211757769433e365
  | 5, 14 => 0x5d5543360a57766432d21580775d2117500775d3617477724321205774321200a57b775d211750070433e3645d4d43210357770594336500433e360a4775d4342215775943360a55d3e3b36215005d43360c4776643362d5
  | 5, 15 => 0x77693e362d5775d4d431c500775d21174007721171147766433e3650070433e214775d474336577724336335774336330a5665d433e2150072433e2147766362117500433e210a400774336324775943210a55d433e361c5
  | 5, 16 => 0x774f4336035775d362017577724333215774333210a57743362f2a5775543360a500775d432145d594336015007743322147b5d362117500774321114005d3e362a47743360b0a55d5943360c55d433e211c5775d59362a5
  | 5, 17 => 0x5d3e361747759362d0a5775d4943215007762432147b5d43362157743362d0757059433e3656b5d43210357e77432f21500554f433647766433e21559433e360a5775d5a21175775d47432157772432f2155d433b21035
  | 5, 18 => 0x775d4236215005d4a43214775d363317577664d43365005d3e21174775d59211750043362f034805d433e215005d433e36477433621085775d21201757f77694336577726c432157743362f175776a5d43215005d4a43364
  | 5, 19 => 0x776943362c500775d41214777243362a57743362a0a5775d2f21175775d3321175775d553617577664d43215726c4336215775943360d500432f21034005d433e21477433624215775d433421566433e3621577432f21175
  | 5, 20 => 0x777243211e55d433e2120577605d211755d5543362d5775d4b433655943362f0356943362d0357c776643365774336170a5775d21170b5775d4333215775d433f215776f5d43215776943360355d5a433e21500776543214
  | 5, 21 => 0x5d4322210355d56433e3655d43361c035005d3e2d214775d4b432157c7766432157766433b215774321170a55d59433e215775d5543215007243360340043360a0347743362f2d5776c5d43215775d433c215005d3e362d4
  | 5, 22 => 0x5d432100477433e362f56c5d43362155d433e2f21577362f211755d433e33215007775432147766433603577725d21175775d21170a5775d362a175775d4443215665d4321035007243210340043210a03477432f2d215
  | 5, 23 => 0x7743362d0a5005d361703477433e2f215775d211e17577665d431c5776643210355943360a035775d2a211755d593e362d55d4b433e365777243322155d56433e215775d43362a5775d55362d55d43211c03500774f36174
  | 5, 24 => 0x5d43211a466433621035776663432157772432d21577432d210a5005d2117034775d43211755d433721035775d4c4321500774f432147743362a26577464336215005d43361a45d5943360055d4b433e215775d432a215
  | 5, 25 => 0x4f433e36480776943365775d211711577433e360a55d59432d035433e362f215705d433e215005d4321034725d433e2155d433e210a577723621175773621170a5774d43362f55d433e362a500775443214005d4d3e364
  | 5, 26 => 0x5d5943361a5774d432f215775d43322155d5a432103577704336215005d4d3e2145d5936170357772433621500776936174774336210a5
  | 6, 0 => 0x5d433e3621500775d4d43365775d59433e366775d5a4336216000077664321400775d433e215775d5943362d600775d4336215000077664336400775d433e36500775d362117580775d433621600775d432d21500775d43362d5005d5943360350000776943364
  | 6, 1 => 0x775d432103500007743362f4775d59433b36677725d4336216775d4336210a600005d5543364775d594f433660081775d4321500776b5d43215007c775d4321500775d433b215775d43362d2a6007f775d43215775d43362f216775d43363321600775d4d43215
  | 6, 2 => 0x775d43362d21600775d43211c50077665d43215000077724321400007743210a400775d43361c5000077724336400007743360a400775943362f500776943362d5005d433621035005d595543365775d594336036775d433621176000077432f21481775d5943366
  | 6, 3 => 0x775d4d433621600775d432120500005d433e36400775d594336500775d5a4321500775d433620500775d593617500775d59432d50000775d432140077664336215775d433e362160000775d211740080775d432150000775d433640000775d3617400775943360a5
  | 6, 4 => 0x775d59554336681775d4336216775d5943362f6775d59433633600775d59362d57c775d4336216775d433b36216005d59433e36500775d432f21500775d433321500775d554336500775d43360b500775d433633500005d433e21400775d5943215775d5a5943366
  | 6, 5 => 0x77665d4336216007772433621500774336210a50077594f4336500005d432103400775d432117500005d4336034775d5943360a600775d43211e500775d43361750000774f43364007743362f2150077725d4321500775d43210a500775d43362a5775d433621036
  | 7, 0 => 0x775d594336500775d4321400775d43364775d4336215
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2020e0e0000000020202020000000010f010f000000001010f0f0000000010101010000000000f000f0000000000e000e0000000000a000a000000000070007000000000030f0f00000000003000f000000000030003000000000000f0f000000000000f0c000000000000e0e000000000000c0c00000000
  | 1 => 0x50405040000000050005000000000040e040e000000004040404000000004040000000000003030f0f00000000303070700000000303030f000000003030303000000003030300000000003030202000000003030000000000003000f0c000000003000f00000000003000300000000002020f0f00000000
  | 2 => 0xa000a000000000080a080a0000000080808080000000080800000000000080008000000000070707070000000070507050000000070407040000000070407000000000070007000000000060606060000000050f050f000000005070507000000005050f0f00000000505050500000000505000000000000
  | 3 => 0xc0c040400000000c0c000000000000c080c0800000000c040c0400000000c000c0000000000c00000000000000b0b0b0b00000000b000b0000000000a0a0f0f00000000a0a0a0a00000000a0a0a0000000000a0a080800000000a0a000000000000a080a0800000000a080a0000000000a000f0000000000
  | 4 => 0xe000e0000000000e000a0000000000d0d0d0d00000000d0d0c0c00000000d0d050500000000d0d000000000000d0c0d0c00000000d0c000000000000d050d0500000000c0f0c0f00000000c0f000f00000000c0c0f0f00000000c0c0c0c00000000c0c0c0000000000c0c080800000000c0c080000000000
  | 5 => 0xf010f0100000000f000f0f00000000f000f0000000000f000a0000000000f00030000000000f00000000000000e0e0e0e00000000e0e0e0000000000e0e0c0c00000000e0e0a0a00000000e0e000000000000e0c0e0c00000000e0c0e0000000000e0c0a0000000000e0c000000000000e080e0800000000
  | 6 => 0xf0c0c0c00000000f0c0a0800000000f0c030000000000f0c000000000000f0a0f0a00000000f0a000000000000f080f0800000000f080f0000000000f080a0800000000f050f0500000000f050f0000000000f05050500000000f05000000000000f040f0400000000f040f0000000000f030f0300000000
  | 7 => 0xf0f0a0a00000000f0f0a0000000000f0f080800000000f0f050500000000f0f030300000000f0f030000000000f0f020200000000f0f010100000000f0f000000000000f0e0f0000000000f0d0f0d00000000f0d0f0500000000f0d0f0000000000f0c0f0c00000000f0c0f0800000000f0c0f0000000000
  | 8 => 0xf0f0f0000000000f0f0c0c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe5ebda6dcfda6f9404ac8288bc826873cfc8eadfff27ca5a3d245ceda4d100000000000000073cfc8eadfff27c73cfc8eadfff27c61cbc868cfda278524ec8aa9bed26ce5ebda6dcfda6f961cbc868cfda278404ac8288bc8268a5a3d245ceda4d1a5a112454412491a5a3d245ceda4d1a5a112454412491
  | 1 => 0x1a14259230259060810251020009027bdfedfaffffb7e1a14259230259061a1425923025906e5ebda6dcfda6f9404ac8288bc826861cbc868cfda278404ac8288bc8268404808280100228404ac8288bc8268404808280100228a5a112454412491842012050000481000000000000000e5ebda6dcfda6f9
  | 2 => 0x842012050000481e5ebda6dcfda6f9a5a1124544124910000000000000008420120500004815a5eedbabbedb6e1a14259230259061a14259230259061a14259230259060810251020009025a5eedbabbedb6e7bdfedfaffffb7e5a5eedbabbedb6ebfb7f7d7feffdd71a14259230259061a1425923025906
  | 3 => 0x1a14259230259061a1425923025906adb137556412d939e3437973025d878c3037152000d83081025102000902e5ebda6dcfda6f9842012050000481e5ebda6dcfda6f9e5ebda6dcfda6f9c4681a2d01006a9e5e91a6d45126b9404808280100228a5a112454412491842012050000481842012050000481
  | 4 => 0x8c3037152000d838c3037152000d83bfb537d77437d97bfb537d77437d971a14259230259061a1425923025906bfb537d77437d971a14259230259069e3437973025d87fffffffffffffff7bdfedfaffffb7ebfb7f7d7feffdd7bfb537d77437d979e3437973025d87bfb537d77437d979e3437973025d87
  | 5 => 0x8c3037152000d83adb3f755eedadd38c3037152000d838c3037152000d83081025102000902081025102000902fffffffffffffffde7c3fbf3125faffffd3fff7537fbffffffffffffffff5a5c2dba3125b2ebfb537d77437d979e3437973025d879e3437973025d871a1425923025906adb137556412d93
  | 6 => 0xbfb537d77437d97bfb537d77437d971a14259230259061a1425923025906edfbff7defdaffb48582d382100b2aadb137556412d938c3037152000d83adb137556412d939e3437973025d879e3437973025d871a14259230259061a14259230259069e3437973025d879e3437973025d87cc7aff3dabc8feb
  | 7 => 0xfffffffffffffffde7c3fbf3125faffffd3fff7537fbf5a5c2dba3125b2e5a5eedbabbedb6e5a5c2dba3125b2e5a5eedbabbedb6e5a5c2dba3125b2e5a5c2dba3125b2ede7c3fbf3125fafbfb537d77437d979e3437973025d879e3437973025d87bfb537d77437d97bfb537d77437d979e3437973025d87
  | 8 => 0xde7c3fbf3125faffffd3fff7537fbf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x50570334d4435c81015003404400c8afe8bfcbaa8fa34fffabfeade0ffc0afa8bcca0a0ca008cc00fc1a88f23400400301a0830340000000120800348cc00fc0880f200dfda3fe0de0f7c08cc00fc0880f2008c800cc0080c2005f5a3be0d60b5c0535a3320d6035c050520320d4035c040420300d003500
  | 1 => 0x636ab30ad203d00632ab00a5200d0040420301f08353440420300d003500000000000000000ffffbffede4ffc8ffffbffede4ffc8bffdbffe8e4fac8bfbdbcfe0e4cac8b3bdb43e0e44ac8b0b5843e0c44ac8a0a5841e0844a08737fb33ed643dc8733fb03e5640dc8333db03e06408c85f5f3bf4d64b5c8
  | 2 => 0x1015403405700cb0000400121b00370000400121b00370000400121b0037000040000130003ffffbffede4ffc8ffffbffede4ffc8737fb33ed643dc8733fb03e5640dc8733fb03e5640dc850570334d4435c8efeabfcbfa8ff34efeabfcada0ff00fffabfeade0ffc0efeabfcada0ff00a0a0840a0804a00
  | 3 => 0x40424301f1b35370000400121b00374002400171b053740424300d133503400240005130503000040000130003bfbdfcff2ffcaff333df03e07708cb5f5f7bf5f7fb5ff1015403525f00ff1015403525f00ff0005401521f003f0005401521f003f1015403525f00ff1015403525f00ff531f703457705cb
  | 4 => 0x5017403455705cb1015403405700cbefeaffcbfbbff37e0e2c70bf9b7f37efeaffcbfbbff37a0a0c40b29b4a37636af30bf3b3d372020c00b21b0837efeaffcadb3ff03ccc24fc1f9bf7378cc04fc1a9bf2375f5a7be1f7bb5f740424301f1b35374002400171b05370000400121b00370000400121b0037
  | 5 => 0xffbffcfe5f7cfcb7f7ffbfed77bdcb733ff03e5770dcb3035c03e05708cb333df03e07708cb2025c01e017080b50574335f5f35ff5017403575f05ff40474315f1f353f1015403525f00ff0005401521f003f50574335f5f35ff5017403575f05ff1015403525f00ff0005401521f003f5017403575f05ff
  | 6 => 0x6067c31ff1f3d3f3035c03f25f08ff333df03f27f08ff2025c01f21f083f733ff03f77f0dff2025c01f21f083f733ff03f77f0dff733ff03f77f0dff3035c03f25f08fffffffffedf7ffcbf3bff43e5f74fcbefefffdedb7ff0ba0a5c41e0974a0b737ff33ed773dcb733ff03e5770dcbffbffcfe5f7cfcb
  | 7 => 0xb0b5c43f2df4affb0b5c43f2df4affa0a5c41f29f4a3fefefffdffbfff3fbfbdfcff2ffcaffb3bdf43f2ff4affb0b5c43f2df4affafadfcdf2bfca3fa0a5c41f29f4a3f733ff03f77f0dfffffffffffffffffffffffffffffffff3bff43f7ff4fff737ff33ff7f3dff733ff03f77f0dff733ff03f77f0dff
  | 8 => 0xf3bff43f7ff4fffe0e7c71ff9f7f3f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x30828001840c000c204000410300010830000841400042060002102000108080000018000000a000000400000018000000800000020000000
  | 1 => 0x90011010e120808009820c004910600248828012040c0090204000e1060005083000284140014206000a102000508080020418001020a0006106
  | 2 => 0x2681040b2004203
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 130 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 2 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 130 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 130 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 130 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 130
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
  | 3 => 40
  | 4 => 357
  | 5 => 516
  | 6 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xebbd8b1f083571ff
  | 3, 0 => 0xf4ce1f03eb15dc86e4a387b8e1c2a83bdfbe5f96d80a65bed02148fbcfd757b1cd29e953b8f536b4add5b96cac21aeada7da2afca43dd348a2696c30a0c4942299bb144c9329b07385761e2183062e5b770da8a16fc34227660affaa62285e7861cc6a8258701bfb489d4a8545c47af4421fb0764046ac433fa6063938676df930cb1887294c94142881c4082712d60a232e1f591e67365015d9b9ac0b62b290
  | 4, 0 => 0x2f600a0d2f04e6432e70f06f2dd1c4892d3dfdc12c69f9a12b62674f2b2fbda82a5f01802a2bb28329eb8f5929821da328a4e57b283d51c42712d60a266f5aeb259f8565259294a924408cc522fbd27322587da6223290ad221edd0921777b2b20a27d0f2078968f207370061f51b1301d4d688b1ca9b9a71be742e81b5906701a884a48192d853918a03b2917b96ca317b24bb41782265415996eb314d6a9fb12f1772a1281c66e11e89f3810eea73910656a440f21a8400db051f00cd3026f0b9394470aa907ae0a70760209a864e0095d6348089d543908018df10753355906407483056965c30499b172048a92f303d979450389f02500d06e9300b83385
  | 4, 1 => 0x6178d93f60bc8fdc5f355a345e836a445bf63f455bcbbce65b30976c5af68d3e59f72ca759c5c0de58701bfb57c096c2578f7e1357044d5f55bef5a9557d17b754f6e48754d81883543ce99e536a0a185368c2a1533632605268517151a22207510ac17450d165df4f708db84edf0a6b4dd73b964c1d732d49bc3df3487af43946fb13ec41c0e22940f223454035d9e24022fa3b401583444003fb763f3769f33edb9d7b3eb237253db1cac03d42d16f3ccdffc83b391e873a586a653a176527399ea63438c4e90f382932ec3777feed3739e0c83715b39136f6403e36dabc63367d976535235afe333a6020325d27f831f594413180dc0a313bc50b2f9a5358
  | 4, 2 => 0x8ab85e458a2a1d228a280c82895544eb8938f1688863206988580bdd8739bfd486879e2e862c537a85f09bbc859591cd855439ab8503953f850381668499e98a8499045b83dad75f83da77df818c75e2800ddebf80016d9b7fe116fd7faeb96b7f3bede27d4413e87ca749e87bdd4f507b9bf72e7ae0c1de7a124c2079e2f8e0799044b077d4336576492b1e7628d48075f676ee7583ab65746563cb7330a3f172ef076b71f0a56d71b5beaa702ab663700a5fc56fd802336fa4e9eb6ee1741f6e5a217c6dd4877d6da6fd4d6c772fe66a1151ad68ce8ef168b63029683bacc167f8394e66fa62216690d0ff660affaa64ff792464aecfbb64a1deff641c4500
  | 4, 3 => 0xb3f598f4b3299a97b1fe9b57b1de44b9b1da1764b18db657b0930ae1b0564612b0414a80affd4f62aedd4f37ae9aff96adc9f947ad524b1cad222e82ad1a34f0aa37481fa99bbe46a8e9d663a871b3f6a7ab848ca6dac864a6b3c342a60bce64a5f74d3ea586a064a4e2bd19a39a089fa36b4deaa2cb61a8a0882395a03205e89fb7676d9f04f7429ec4485e9d7b93e49d437db89cfb80c59a6090e79998f2b297e1bf1396fb85ca96dd0c0a96cfe11896abfd779628165395ff24f0954cb4c594f8b2d59470a0c2945ab84b92f528a0921b62e691019f6a90dd110f90b16c5d9009a1988fe0b0358ece4b948e7b94158e297c968d43434d8d2ff5108d22ecaf
  | 4, 4 => 0xe76d0533e6e3b175e5b82e81e59e2751e4ef287ee4e77259e3dd4bc5e39242e7e3493350e2afb00ae28ce9ede28c93e1e2713cc9e1ccdc3de0a1bd31dff87525de7d6dd3dc3d93cedb8e7aefda250948d9da006ad8d4a770d7ad52ccd74a1d41d6ca0006d652ea6ed6398185d3485466d2855151d1d63872d18ede11cff9c90acdf5104fcc66dc96cb4fed42cb2f96a4cb121754ca23b2c6c9dcd127c987e00cc7fcd7c5c7d69b94c5317887c3bb7b38c3052716c25ee55bc0953750c065cd40bfd8da06bfcfe7d7bf0ff5f4beb4066fbe90631cbce1dd14bbdcd548ba9420ceb9f98cfdb9b1731cb9a8a123b85bfc58b6b17f9cb6209789b4fbc3f2b49cb196
  | 4, 5 => 0xfff02263ffa520cbff267be0ff101dcffca87e92fb9002e9fb0170ecfa99becafa115fa7f9e97f3df9d1ada8f96b54f8f8a0cac3f58ee5b9f4258727f34ce03df2634b19f25cee6cf20242e9f0eb984ff0a019b0f08d3656f0591d2aeeea603eeea76afbee7a9ba8ec74f5d2ec44d65eec297f46ebd6a33ceb05e714ea6ec19be9c74817e9b0b7a2e8ab089ce8838dbfe835b050
  | 5, 0 => 0x23373f59227c934a225c3cac21777b2b20b0159d209f53221ff2df6a1fd288cc1f7aabbf1d8063651d7f26531c6481fd1b2f9e9b19ec18c219803420191d83e418ee64ec18a03b29183d6a0017b8c2a716b622461511f04114d71860147dfa9b1412e80e13c6e3d613bcf6ae135ad730132f0b2813065f6312f1772a12d89fc312ac3f80117669e010d75d5b104d92bd0f6541670f267eb60e8527830e5884070dadcaf00d3315fc0b7034300b1ed5e30a823050099c7525096352c20938c5fb07e09f9807be27630729f56a0618266a056965c304a0418a04643ed00461cda40448647d029032c1027a8f2001e4a904019f8141016a4b0e014a842d00b83385
  | 5, 1 => 0x4228ba674205ecac4201625a4165128e414f8f4e40ad1a62407995644021b8573f08fc053e53e2fa3e2f1c123de1f9193d19e7f73ce4d4893cd9f9fd3a7762dd3a5b20a93a3787873a03439c391f0bde38e476983813a7643739e0c8367d9765361435e0355dce5a355155a5353eb6a2353b69ca3525236635235afe351e60043504ccc8349ba07d3485b8aa3306b7063300972331a26ca63180dc0a3114302e30dbe9322febf7612fd1e9552e5b64e72e58fd432e38a6a52e2f22a52d719d4d2d1f39122caecf6d2c09a49d2ba58bdd2ac0fc0529cd82a629bf7bf5294e7489290068d028e01232283d51c4263fa28125b46c3d24fc0e2823b95ad02338769d
  | 5, 2 => 0x666ff2eb655454e16546c0ba64a1deff63fae25e62edaf12628bd747619197e2614f50975fbfaebb5f82433a5f7daf195f61ec9c5eebc3d85e68af135e5de1665e3a88735dc0e44e5d9bacb75d10463b5cb7b06e5c9759d05c2188ef5b9c12645af68d3e59fd617359f286e757d955655773ad93571bd08655ca00bd55c56c9c55abd96055a9aa1f538d44f1537094d1535803be5272571f5215161e511a17f94ffae6204fa6f7e14edfb33d4edf1fa24e3494584cf50a864cbb8bc14cb0b1354bf396e34bb9a4d74b09f79e4a655cdf4a31d7e149d9fad449ade9c946e60f9046d22a74462c5d2e45d522284583e926452770c04458511f4303494442f86eb8
  | 5, 3 => 0x840655e183f584a5824f32ef81146ba380bf8e298008f9347f9abd547ec7bcb17ddab6347dc0545e7d93046b7d40fea27d3e66687bd7a4047b01a4dc7a69f9797a5d08bd791d0982787caa6d78428d7d77d43365773402fd771ff67b771ff1ad7650b6b776492b1e763176b57628d480755d091b7557f995751da5ea74e3302174a43033724e7d2f70c9691570b1b6fc70a1f2b8703241fc702ab6636fe227946f582f236eff03376e8a4b006db324db6da9328e6d7bc0806d67b3fe6d475d606cbf84cb6cade7b46ba4c69e6b60cd7e6b0793146a6aad006a0933d0696c6f4e68a406556820f190681623e3675d4bc56758e06e6711269866d0fa4c668b9160
  | 5, 4 => 0xa06c60c5a041c9ec9f4822859f389a059ecef9119de655709cfff8ac9cfb80c59b7cace29b331f529a2e32e499cd5a8f995209b7990926dd98e99a1598b08456980a0b6897ff30dc97a6ac759794f29496cfe11896413d7595ff24f095cd002495bc975995287a7b951e870894ea5c5694387e9793082b3792faed7c91fcdfdb917adcd59058e4889029624f8fe0b0358fa60fcf8f99c73a8f3157988f14efc68e99ca698e14ac298dee69f88dbe985e8d4acee68d43434d8c7676ad8c1af1158c14bda78c07756c8c0454dc8be027a58b66448b8ab85e4588aa3129887fff2e87e02ef687cff53d8792f8b1874b46e886f6a8e58547cfd084d8ab79845c69ac
  | 5, 5 => 0xc12882bac0666724bfcfe7d7bfced87fbef8408cbed7e9eebe7832a7be413064bd66ae4abd0adc91bc5048f8ba4e2a63b9b063c4b9a26b4cb96c5845b91d1c31b8a708ccb89539ccb86fcad3b82c53d8b81a8fe9b770403db72e286bb6740cbcb6434d53b623ce3cb5c91140b4fbc3f2b4deef46b495b301b434c3f5b2889411b1bf3fdbb18acad6b1365cf5af0fc32dad75e5eead5de529acbbca3fac8b0ad6ac6b8bbfab639072aab29b84a8873b8ea77e1a78a732c585a66c961ba62b432ba59bd9f3a5341fe2a4e88227a4e2bd19a4d69b6ba41fd9f4a3a5a2aca39a089fa2fe6d0ba2c1695aa1fe2966a1c24de5a1b83eb1a1ab4df5a19b219da128aa28
  | 5, 6 => 0xdd91928bdc205445dbcabe00dafd4928daeeff01d9d94ebbd98fc5a9d96081cbd90a079ed8a97851d86adb29d77c3371d6c8f0aed68053bed608fb54d584aef3d4fd2aa5d3f9a6acd3d9500ed351dbe7d2855151d245288cd171bdfcd0b00d4ecfa120fbcf623fcfcf266c07ceb298acce6c1a04ce17e79cce09cd3bcdf5104fcddb31f1cdc3f0f4cdbadb53cc5b5affcc25edd6cc0a9d0acc0231f2cb5778dbca24680ec9871afcc8dfc219c8c46867c8902c6bc7b9af5ec7b97b7fc6c7fa5dc6088b75c5a9fd52c4c8c8c9c4b3d787c45fa51fc4518abec4066ce0c3852305c3249ac2c2928a5bc26dab59c25f4b49c249ef75c2280d50c1af6022c169e054
  | 5, 7 => 0xff80837efe66325afe285d1bfd67e2fbfcbc28f9fc84dc9cfc34a5b0fad64278faabfc53fa52e0b1fa511478f8d7f044f8c24ca3f8bd14f4f82c6687f8078bebf7e73ec4f7320cadf6790eb5f4a727a5f46ae3a9f3bc27f9f3afa07ef37afbc1f3440e4bf20df1ccf179c3b0f11dfffbeeb0d9d3ee2213d6ed912bc3ed4ce8b7ed3c7d4eecad6e99ec7ec722ebd6a33ceafa78ffeaf3bedbead3683deac5b639eab2a12cea7054c2e9c2b944e9b840fee9373903e8ab089ce7c18133e72e8d1ee638d368e600bcebe5c66d64e53a8d81e4a0895ee469d159e430f1dbe2713cc9e10d73bce10b1700dfc13dd1df7ef686df5ef0e6df564ac1df3cf170ddb1e929
  | 5, 8 => 0xfffa75cbfff02263ffe432a8ffab1045
  | 6, 0 => 0xfaf5b73ff6c89d7ae9b4d06ae10d73bcdf7ef686d58a023dd3f9a6acd3d9500ec9872e43c4d952e7b8a708cca3a993b69ecef91192f990268dee69f88c0454dc7d3e66687650b6b763deb4095e68af135ae29a7e5634bf2255c56c9c4bf396e3452770c04303494442f86eb8407995644021b85730eac8592bddd7fb023a73b7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x7d9
  | 3, 0 => 0x7d981f8198217c71c781f05e65e81f05f65f7997c27c73597c81d91df1df
  | 4, 0 => 0x1ce66004834a1c868108265a0011d524c3851c908830900f0490c96890950ce28711f30e2072491ca31a099687047583
  | 4, 1 => 0x920d2045921cd64029954254d6891ca04164125115a7d92491c978965a2404c30481c73c42540401c90c31c824205a
  | 4, 2 => 0x15528468121a50801f1c014f7df0c91c92082550196596471c371708311301938e34d24821f559593547541819288099
  | 4, 3 => 0x6856d62091c30d43887480402810410412400810822412c020834d0433c72473864430821ca10a1d91d004d69f0da299
  | 4, 4 => 0x493d169328700c24108824104a1c50432426897df1411d90cf5541c52444ce4d93192197c854900a65924e51f1d90c1
  | 4, 5 => 0x304a02004338950e65429a0470550012030077c91c86141c71c2107
  | 5, 0 => 0x21b5851436d60880090111470032051092415400400800c40c920a04108050500308a009283440651240088200000083
  | 5, 1 => 0xc10030001423880030cf3433cc34120004314921b0890d624250004008104100024904a0002031012405540c808114a
  | 5, 2 => 0x24a08201a04900424a2400c22832480c36850856431590c52430440844440cf2410812880800c028814124a389088142
  | 5, 3 => 0x1410090800080800c50400440480c01ce0c30020191010cc1c00ce0416490802006d614800c0040c400920124100a
  | 5, 4 => 0xc204a08900304a54200020d1542821800891d428168000214a08124508a0881406812800ca04014500020f00824f102
  | 5, 5 => 0x2160c008210e04900504a08008108508224900964304810d2000030c80c00c828800104105114200c08204000a202041
  | 5, 6 => 0x2000803c304d28428904a0c30c20831550096401051c92433833400080151000092030030000c10c2281205008008108
  | 5, 7 => 0xc11480c40400c404208400514164524808010100024734904a6850da64a0820052010050c1141141042153242280249
  | 5, 8 => 0x283500
  | 6, 0 => 0x400450800c20000810801410c30030001430c5085080000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_238 roots_238 4 s ws hint
  | 1 => checkCutEntry dom_413 roots_413 4 s ws hint
  | 2 => checkCutEntry dom_514 roots_514 5 s ws hint
  | 3 => checkCutEntry dom_532 roots_532 5 s ws hint
  | 4 => checkCutEntry dom_537 roots_537 4 s ws hint
  | 5 => checkCutEntry dom_545 roots_545 5 s ws hint
  | 6 => checkCutEntry dom_551 roots_551 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_552 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_238 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_413 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_514 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_532 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_537 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_551 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_552 goalM u ys) : RunD dom_552 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_552 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 17 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 17 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
private theorem z4_120 : ∀ i, 120 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 120 = true)
private theorem z4_144 : ∀ i, 144 ≤ i → i < 168 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 144 = true)
private theorem z4_168 : ∀ i, 168 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 168 = true)
private theorem z4_192 : ∀ i, 192 ≤ i → i < 216 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 192 = true)
private theorem z4_216 : ∀ i, 216 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 216 = true)
private theorem z4_240 : ∀ i, 240 ≤ i → i < 264 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 240 = true)
private theorem z4_264 : ∀ i, 264 ≤ i → i < 282 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 264 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 282 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120))) (range_split (range_split z4_144 (range_split z4_168 z4_192)) (range_split z4_216 (range_split z4_240 z4_264))))
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
private theorem z5_96 : ∀ i, 96 ≤ i → i < 120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 96 = true)
private theorem z5_120 : ∀ i, 120 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 120 = true)
private theorem z5_144 : ∀ i, 144 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 144 = true)
private theorem z5_168 : ∀ i, 168 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 168 = true)
private theorem z5_192 : ∀ i, 192 ≤ i → i < 216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 192 = true)
private theorem z5_216 : ∀ i, 216 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 216 = true)
private theorem z5_240 : ∀ i, 240 ≤ i → i < 264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 240 = true)
private theorem z5_264 : ∀ i, 264 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 264 = true)
private theorem z5_288 : ∀ i, 288 ≤ i → i < 312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 288 = true)
private theorem z5_312 : ∀ i, 312 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 312 = true)
private theorem z5_336 : ∀ i, 336 ≤ i → i < 360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 336 = true)
private theorem z5_360 : ∀ i, 360 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 360 = true)
private theorem z5_384 : ∀ i, 384 ≤ i → i < 408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 384 = true)
private theorem z5_408 : ∀ i, 408 ≤ i → i < 426 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 408 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 426 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 z5_288)) (range_split (range_split z5_312 z5_336) (range_split z5_360 (range_split z5_384 z5_408)))))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
private theorem z6_72 : ∀ i, 72 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 96 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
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
def RootG (s : Nat) := ((roots_552.map (· &&& dom_552)).sublists.all
  (rootCheck dom_552 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

theorem noCircuit : Lower dom_552 roots_552 goal_552 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_552

theorem low_552 : Lower dom_552 roots_552 goal_552 8 := S_552.noCircuit

def dom_556 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_556 : Nat := 0xb090f050b030f0f0
def roots_556 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_556 : Lower dom_556 roots_556 goal_556 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 20, 22)] (by decide +kernel) (by decide +kernel) low_447

def dom_609 : Nat := 0xff00ff00ff00ff
def goal_609 : Nat := 0x990055003300ff
def roots_609 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_609 : Lower dom_609 roots_609 goal_609 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 32, 33)] (by decide +kernel) (by decide +kernel) low_269

def dom_628 : Nat := 0xff00ff00ff00ff00
def goal_628 : Nat := 0xbb00f700b300ff00
def roots_628 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_628 : Lower dom_628 roots_628 goal_628 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00, 24, 26)] (by decide +kernel) (by decide +kernel) low_476

def dom_649 : Nat := 0xffff0000ffff
def goal_649 : Nat := 0xf7550000ffff
def roots_649 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_649 : Lower dom_649 roots_649 goal_649 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 32, 33)] (by decide +kernel) (by decide +kernel) low_297

def dom_655 : Nat := 0xffff0000ffff0000
def goal_655 : Nat := 0xbb990000b3330000
def roots_655 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_655 : Lower dom_655 roots_655 goal_655 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa0000, 30, 31)] (by decide +kernel) (by decide +kernel) low_308

def dom_670 : Nat := 0xffffffff00000000
def goal_670 : Nat := 0xbb99f75500000000
def roots_670 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_670 : Lower dom_670 roots_670 goal_670 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000, 43, 47)] (by decide +kernel) (by decide +kernel) low_552

def dom_671 : Nat := 0xffffffffffffffff
def goal_671 : Nat := 0xbb99f755b333ffff
def roots_671 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_671
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (43, 59), (58, 59), (23, 31), (43, 47), (30, 31), (53, 55), (50, 51), (49, 57), (27, 59), (35, 51), (37, 45), (62, 63), (39, 55), (27, 31), (49, 51), (54, 55), (39, 47), (33, 41), (23, 55), (53, 61), (43, 41), (26, 10), (54, 52), (49, 17), (27, 11), (39, 7), (23, 7), (43, 11), (18, 2), (58, 42), (49, 48), (23, 21), (37, 5), (43, 42), (26, 24), (58, 56), (37, 36), (19, 17), (35, 3), (50, 34), (30, 28), (35, 34), (30, 14), (62, 46), (18, 16), (50, 48), (33, 1), (53, 21), (39, 38), (27, 25), (22, 20), (62, 60), (33, 32), (19, 3), (22, 6), (54, 38), (53, 52), (58, 63), (35, 55), (26, 59), (37, 47), (35, 59), (50, 59), (50, 55), (43, 63), (27, 63), (37, 55), (35, 47), (22, 31), (33, 57), (53, 63), (19, 59), (19, 55), (18, 51), (49, 61), (54, 63), (22, 55), (33, 51), (30, 63), (19, 31), (39, 63), (26, 31), (49, 59), (23, 63), (49, 55), (37, 61), (33, 45), (22, 21), (43, 46), (37, 38), (27, 15), (18, 10), (33, 40), (62, 61), (26, 28), (35, 41), (27, 51), (53, 29), (22, 7), (27, 29), (43, 45), (53, 51), (33, 17), (53, 60), (26, 14), (58, 46), (19, 11), (22, 52), (49, 21), (35, 38), (35, 11), (33, 48), (33, 3), (50, 42), (26, 11), (18, 20), (37, 41), (58, 60), (58, 51), (26, 56), (43, 15), (62, 31), (35, 42), (33, 34), (43, 51), (53, 45), (18, 24)]
def r1sG : List Nat := [0x13, 0x2b, 0x3a, 0x17, 0x2b, 0x1e, 0x35, 0x32, 0x31, 0x1b, 0x23, 0x25, 0x3e, 0x27, 0x1b, 0x31, 0x36, 0x27, 0x21, 0x17, 0x35, 0x2b, 0x1a, 0x36, 0x31, 0x1b, 0x27, 0x17, 0x2b, 0x12, 0x3a, 0x31, 0x17, 0x25, 0x2b, 0x1a, 0x3a, 0x25, 0x13, 0x23, 0x32, 0x1e, 0x23, 0x1e, 0x3e, 0x12, 0x32, 0x21, 0x35, 0x27, 0x1b, 0x16, 0x3e, 0x21, 0x13, 0x16, 0x36, 0x35, 0x3a, 0x23, 0x1a, 0x25, 0x23, 0x32, 0x32, 0x2b, 0x1b, 0x25, 0x23, 0x16, 0x21, 0x35, 0x13, 0x13, 0x12, 0x31, 0x36, 0x16, 0x21, 0x1e, 0x13, 0x27, 0x1a, 0x31, 0x17, 0x31, 0x25, 0x21, 0x16, 0x2b, 0x25, 0x1b, 0x12, 0x21, 0x3e, 0x1a, 0x23, 0x1b, 0x35, 0x16, 0x1b, 0x2b, 0x35, 0x21, 0x35, 0x1a, 0x3a, 0x13, 0x16, 0x31, 0x23, 0x23, 0x21, 0x21, 0x32, 0x1a, 0x12, 0x25, 0x3a, 0x3a, 0x1a, 0x2b, 0x3e, 0x23, 0x21, 0x2b, 0x35, 0x12]
def r2sG : List Nat := [0x33, 0x3b, 0x3b, 0x1f, 0x2f, 0x1f, 0x37, 0x33, 0x39, 0x3b, 0x33, 0x2d, 0x3f, 0x37, 0x1f, 0x33, 0x37, 0x2f, 0x29, 0x37, 0x3d, 0x29, 0xa, 0x34, 0x11, 0xb, 0x7, 0x7, 0xb, 0x2, 0x2a, 0x30, 0x15, 0x5, 0x2a, 0x18, 0x38, 0x24, 0x11, 0x3, 0x22, 0x1c, 0x22, 0xe, 0x2e, 0x10, 0x30, 0x1, 0x15, 0x26, 0x19, 0x14, 0x3c, 0x20, 0x3, 0x6, 0x26, 0x34, 0x3f, 0x37, 0x3b, 0x2f, 0x3b, 0x3b, 0x37, 0x3f, 0x3f, 0x37, 0x2f, 0x1f, 0x39, 0x3f, 0x3b, 0x37, 0x33, 0x3d, 0x3f, 0x37, 0x33, 0x3f, 0x1f, 0x3f, 0x1f, 0x3b, 0x3f, 0x37, 0x3d, 0x2d, 0x15, 0x2e, 0x26, 0xf, 0xa, 0x28, 0x3d, 0x1c, 0x29, 0x33, 0x1d, 0x7, 0x1d, 0x2d, 0x33, 0x11, 0x3c, 0xe, 0x2e, 0xb, 0x34, 0x15, 0x26, 0xb, 0x30, 0x3, 0x2a, 0xb, 0x14, 0x29, 0x3c, 0x33, 0x38, 0xf, 0x1f, 0x2a, 0x22, 0x33, 0x2d, 0x18]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x121212000000, 0x131313000000, 0x161616000000]
def goalM : Nat := goal_671 &&& dom_671
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 16
  | 8 => 17
  | 9 => 7
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfd1698f0
  | 6, 0 => 0xf524d58e99ab46a05f3c4d2a4c539e4328855b771654c0e90efd143c
  | 7, 0 => 0xf715bcc6df4022ffd7e19022d769f1afcd9463dcae6037389311a7b38a7a9db8712651f169904ec96750c41e481c977a39ae918a380d96e9196930370f88a23a
  | 8, 0 => 0xff33d146fdf4a2a0f303c3f4bb969c62a50f6f2d91869cbe85db4289655e0be14b5b950a43cfd0224125de8a3ecbcf6f3cc1177728b52a3021da3c201f97a2cb07540f08
  | 9, 0 => 0xf9554771f61649e1c0a94172b749d50ab03b1c5f9311a7b317a485a0
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 39
  | 9 => 39
  | 10 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0xc59c615
  | 6, 0 => 0x2ed394616bd66d4a1af351c616bb567185af38350669b587185a6d38c206
  | 7, 0 => 0xbd6718350f7b566d391ef3945a81bded59c5a97bdab38350f7b4e4d40def59ca2e6b82f369c61605eb38b52d7b5672735c17ace0d4302f3935036bd6726a42f7ace4d419ef6ace4d13deb3945a67
  | 8, 0 => 0x5eb369c2d7b56726a5c17ace4d435ed59c60d7bdab39348f7b4e5168def6ad26d3bdeb3945a8705ed369c6d7ad2728b5c17ace306b02f3934616bd6728bdaf7b56726a1c179ca2d1b5eb3941a17
  | 8, 1 => 0x5ed59c9ed7
  | 9, 0 => 0x17b56728b5c17b4e4d1b5ed59ca0d705ed59b4ec0bd672685817ace516b5ed5a4e4d7
  | 10, 0 => 0x2f6ace4d6
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000cc000000c0000000c0000000aaaaaaaaaaaaaaaaaaaaaaaa00000000a0a0a0a0a0a0a0a0555555555555555533ff33ff33ff33ff3333ffff3333ffff33333333333333333300ff003300ff000f0f0f0f0f0f0f0f00ffffff00ffffff00ff00ff00ff00ff00cccccc00cccccc0000ffff0000ffff00000000ffffffff
  | 1 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0cccccccccccccccccccc0000cccc0000cc00cc00cc00cc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5c80612c804800414141a1842405224040000004000800000101a00000010207a23e9f72efb4bde6a6784e79f3eef5b7a23e1e526ea48da6a2384a69536ad524020014404520088220300230c1a284885dc1608d104b42195987b1860c110a4d837f9cd35fb7ff9ebebe5e3ad9fadc97a23e1e526ea48da6a2384a69536ad52502321c424e848c8222180228114894022000020020000020000000410200012bbdfeeb3baad4f57dc64e5dcf364c797fa37f9ed37fb7ffbebebe5e7bdbfaddbd837f9cd35fb7ff9ebebe5e3ad9fadc9aa14d82913133733c9ca65c53cab249b3a23c0a126c2405a682284a614262c1281181a1a9915a72410cc2a492a484229
  | 1 => 0x7ee7e5e566ea58dbef33d5b6d5b7bdd6c5dc3f5ed93dbfa597dd7b59ebd9d3ed27c80632ca04800614141a1c5260523605c80612c804800414141a18424052244420114c4552b0a8239b1a230c9b3868afdcde3bdb17b737ddde7fdd7eeb76bf85dc1e1ad915b72595dc7b596ac952ad27c80632ca04800614141a1c52605236
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4000000001f91a6d40000000000522e04000000001790a6040000000000502866aaa8ff49fffffffc4580c31f3fffff60a0006340faffdffc000000003fbfd74600203c49f7babf2c0100030c1b787899555700b600000003ba7f3ce0c00000f1f371ffe5e06e490bffe7fbadbdadc1db7fffbdffc0085023fffffffff60910c17131b5e1c00840023de27b81b40900cb6c8f35fac0085020141a1c52760910b9af88c330084540d064e5dcf36487877abffeeb3fa066192bebfde7ffefacd1309370ca052066090bebe5e3ad89a4c13a8ece4a1e20661929c21d847e4ba4d15a2ece293e80001021e29da67e660810861aaa9c9905002000cdaacb3f404028
  | 1 => 0x79e5556366faffdfff325534c0bfbfd7a5d131d6c17fffefde1d62598199f7efcf6c8f35fadf99f6f4141a1c52765b3e85400114c05f99e6d41402180010532e4650773ccff7babf2f9b1a230c9b78783e8ece4a1e3ff7bffdc21d847e4bf6ff24800042003ff7afdc0000000009f6ef0e0c8e001a1f91b6f40018045242523e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6109000000610800000061060000006103000000610100000021000000000009000000000800000000070000000006000000000500000000040000000003000000000200000000010000000000
  | 1 => 0x4810300000121090000012101000000e109000000e108000000e106000000e104000000e103000000e102000000e101000000e100000000c100000000a103000000a102000000a1000000008100
  | 2 => 0x180a203000088c20000000d010900000d0101000008c103000008c102000008c10000000501090000050101000004c109000004c108000004c106000004c105000004c104000004c103000004c101
  | 3 => 0x380a203000380a202000380a200000380820000038062090003806208000380620600038022000003008200000284c203000280c2000002802200000188c2030001812201000180e203000180e201
  | 4 => 0x588c203000588c2000005850209000584c209000584c206000584c204000584c2030005848203000580c2000005808200000484c209000480e209000480e201000480620900038502010003848203
  | 5 => 0x340502090034006209002504c203002500c200002304c203002300c20000160d12010016012201001600e201001404c209001404c201001400e20900130482030013006206000685020100058d0209
  | 6 => 0x1a130483031a1300a3031a1204c3031a0300a3001a030083001a0200c300004604d201004600e2010046006201004504c209003605020100360122010036006201003505020900350482030035008200
  | 7 => 0xdc01850301980584c3035c0480e3011a1404c3091a1400e3091a13050309
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked : ∀ i, 0 ≤ i → i < 24 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 24 0 = true)
def wireS (i : Nat) := if i < 24 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 24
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
  | 5 => 1
  | 6 => 71
  | 7 => 582
  | 8 => 377
  | 9 => 42
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x86d4a4cc
  | 6, 0 => 0xf5a8c875f3d6bf36f32ae74fee8ce4c3ebd33aa2e7c32548e2beee81dbd089c7d40f0559d3f6baabd1fafbf4cf5653d0cc9f0dfec71d7665c580c5fdc4934fdbbb969c62baae315fb93d9597b2c6cf50acce5b3da9ee4998a52792e59f4e632f978bbe34965d268a95d61dbb7ce92b5377b8d606722046f471c5a08f714dca3570f7ee7a6d7f752c69904ec967f012bc65530cb06021db675e4fb01d5b7d7edd5336b8fd4872f9cb45e8016343cfd02241055f6b3ecbcf6f3cc117773c1273903b544bfe3a8b2515379ce6b832ff527c2e2b0c6b2c6b4d212c5b4f5d2929c4a926d7efb61f97a2cb1cde46ec135c75a009f598050986e7cd03e65872000066c8
  | 6, 1 => 0xffa2037efea7592dfdf4a2a0fdac4d09fd007522fca5789df70e4508
  | 7, 0 => 0x184e84e3182077a417bc20f017a485a0176707ad1747ce4016420dfe160913421606f6df15e78dfc1493a869142d93f5138d7ee11324cfcd1308d35312cf574f12af8f0b129ab5831243cd8d122ebf771206306611cdb06811b565ba1182c6e91151151f10dfd40610d730f7103915950fcf05c80fb9a7030fb640b70f505f990e8e71dd0e2361c90d3495950cf3e2130c4deed10c3025590af505e80acb05150a5db90d095022a308c04d1d08028ac807fda91f07ccb65107942f9006a93f060618f403060d968705a8d0ad05a617bc04385820041836a303d65aae035efaa8033f710c0331cac602fedf15023921f701dfe0b300c88e5e00a4cffa00252651
  | 7, 1 => 0x3a1fbb5339df800d39ad638a37f910a1375cfd243738074d36607174363e5dbd35d968a5355299493464738833bcc06d337098c033513a6032f88a2e32c69f34327cd22431956a4530e9925e303247ff2f9a4ced2f2fa5122f2d333f2e2836472cf45da32c4b8fd22c35d6762ae3339f2a49e7482991e5b1295478ce28b52a30289b69732870857727370c6c270504e82640d4382564966d23efb985236c84c42305e8be21f055932161cccc212bd5322118d8ca201d447c1f8ad5b41ec8714f1e85d81f1e0c97d61deac2c41dc9b08e1d60bfef1d3e982e1ce1e4ef1c851cde1c14d8171a39cc121a0a201f19c69e41190f233f18aff3f918917f9418911d69
  | 7, 2 => 0x5a9cf1fb5a24f22f598ac6a058871ddb585168bc583e347c56e8db975675b68d550d954954d1e35454617bf9535f9d495336b8fd528baf7851767aac513a1edf5133c5d3509d684b506d52fe4f33e1574da6f2b54d9b72d14d1a63024d0752284ced57874bfe37d34bddeb9a4b5b950a4b4480574b341f324a3e699e49f19482499b524548fae86848c8d586486b9cc5485e2aaa4815a6f347b4431447890a414770bf93474592dc46da15bd4600bef845de9edc45d0f49d45c38cdd45bd00e64592b9b044a2471a437e9152424c63d04222f01b41c52d284183d82440bd4a35401912e63f884fc93f6b1e0d3cba8dcd3cb7623b3c66043c3b22fa393b143770
  | 7, 3 => 0x77863a7877784e2e769bbbec766eb0717630c279762fc5e07412504373a86ee7725c5d4b7224683271fe46de71d3a02871c56b2b7166bb0170c21d1670be6121704ef53a701f7d856f93c2616e7696f56dd831db6d60d6bf6d51290c6d4297ae6be9b77a6bcdbcba6b6f74586b5d55aa6b05310e6ac4e77d6a38ec4f6a19fa6c69e849f869de091c69cae70769aad33969a0974b69904ec969729642689eda766889673d688509b66767de4a66e86fb866484c3065d5f46765955dd9658410e76534eb9c64c6e65464b7656c6438425e6360d8f762bc2e5c622d0e095f455d895dadfbca5d63d3255cbf0a655c24a47f5b6d297d5b3ade7c5aef23a75ac80da4
  | 7, 4 => 0x946bd60593da0a20935f6206932e32399311a7b392fb6e89928c662392293cb0915894d6911fadd990f916c990cd29dd90584bd48f8a1cfd8f0e9a808edf64cb8e902fad8daaa0f98d7869e68cb5433f8c8473f68bf16b828bd6858c8bb9cc5e8b0df4778b01e95e8a41daa18a0fc32e89cec5d18942c9948833f5518826a0348795d20886e52c0f86942db585b3577d84bc376684689b4d8449668e83b647ca82771924817f7581816954e98130b34b8050a21c800a3dff7f89bf0c7f21f4997efaab3c7edde7257d6f9ced7d00cfd07c0d08627af7d3967ad3f6ae7a5716df7a43146779ef6f1079e5a8ed79d11e9f795ec6d67912f70d78ebb70b7849d024
  | 7, 5 => 0xafb5dacfaf52b15caf35259baf0c7544af07cceaae7a07f8ae49084eadcd7a96adcca9ffadb45f51ad412c15ad37a0b4acb391a9ac2b3fc8ac08d977ac037a7babd01660ab8a10aaab71c5fcab16eba0aa452991a9d1fb06a98b96e9a98a32b7a9760745a9536d8da927f774a8a34d83a76b4f4da65cb2a4a5aebdcba41a194fa3b74bbea30914bca304b735a169f4f5a138fd27a03751b7a00525279fd554459f55e0699f0c24059e7b41be9e71a95d9e469a269cfbd14e9c44564c9bfa170a9bddb6359bc650769b46c4159a67f3379977410b993c29ec99151b4b98dfa50a97fd6b5a96f5fc8f9691a5db965c9589961833bc95cfe8909563f2849539e7a3
  | 7, 6 => 0xcc5e9a47cb51ca87caeb4ddfcaa5f2a0c9f3d846c9d21f1bc9795635c93615f1c92d0f93c90627aac8c8ea72c89b3aa8c85246a6c83f449ac7f30247c7d77a27c7c57366c7b58e37c71fc81ac6b0bde5c607f014c5a8550ec4f12484c462aae4c38e0dc0c34e45f3c1438dfbc10cd1d1c0a94172c0324461bfcda32bbded2eefbd569d44bd4a1200bb2e43aebb07f5a8ba506113ba382276b9238bb6b8e55231b8261bbdb749d50ab6c4937ab63e8ff7b605cce0b5faab07b5902909b5778115b572c46cb53b2548b4dcc47fb4aeed90b4a7980fb4a2f16db49e6eb4b48f4d61b3c24a54b3b7786fb1e1004db1a7f91eb1969bceb03b1c5fafdef203afc35721
  | 7, 7 => 0xe59a4bdce4aea01ae3b33cabe35c0239e29557f5e283c095e1ffb88fe191b347e170a356e101f31ee02d2220dfb96348df86cf84df130c3cde244a57dd193586dc15be7adb625937db5796e8db3dab48dada05f9dacbd55eda31c8e2d8ed43cdd8d69c0bd8824792d8316a54d824896ad788e6c6d74e02e9d735b83bd622647ed584d365d509016fd4bea4e6d46f51ecd41bd199d4130060d3f580b8d3d29b58d39be04fd394c8cad38328efd2b65212d1c7e360d16ca0bed12c2851d0dc25c2d008a737d00843b7cfde0b8ecfa9f353cf707ac1cf5e5c13cdabd9a2cd5d922ecd43454dcd359d45cd184c69cd0001bbcc8a6da6cc86101fcc78d20ecc6e980b
  | 7, 8 => 0xfe3ffdd0fe09c814fdeaed64fd76d9a2fce0ab73fc30d494fbf189cffbcc1debfb80c9c7faf702f8faad813bfa92ac44fa5a91d5f965f586f9554771f86cdc6ef8037aa5f7f54a0af69beb92f62993c9f61649e1f6097ccaf4fa1d32f4a423e9f459523df42435d0f416578cf3bd3f44f3a8a818f396896af3608c05f34bd92af30fa0e9f2e7d52ef2215d5ff21bf636f1e406f9f195bf85f1382f12f0be3d76f0857a5ff077f6f6efb69e9def5ce72fef2e9b0feea4a765ee9288b7ece00646ec99ef6debbe9a4aebba3cc3eb96d871eb32daeeeb124f7fea8e2abbea8d064ce9e08265e7acf4a7e7750cb2e7307eb3e6cb6aeae63d6335e634e7cde6074950
  | 7, 9 => 0xff478495ff123350ff0402b5fe9a1802fe8189d5fe69f639
  | 8, 0 => 0x2c9d909e2b5379482974afef28f185fd2818739c26b6092925e00859257200952521fe06241a19e723fc0e442358f6eb22ccb64422af2a8321f40ce020bd10b41fbe639e1f505e561f0415921eebcae41ed943511e21c84f1dbf2e791da3c2791d4bffee1c7f660e1c1d526b1c1160c61b54b30e1ae5543517941e3717416487168319a4167ebc1d1579d6e914c25be7147387c8144456111435991e133606d912c7ac7e11f546a6116093e110bcd6ce0f741bf20e6b1e3e0e62c7b30de1f81f0db6ae630db3a33c0d359d660bd1405f0b203b970b15b62809d69a7108719fb80790ca2a05a341980499b2c10346c6ec01c0cf2f0193adbd00f26ece002f4827
  | 8, 1 => 0x5f10dd595e4f53365a5fb9955785495056cdce4e564fc878564cc3ef55fdc57d55b00d5b54eaa83e5400b90d537f76e652377d0751f0701b51529dc450c1bb7d506e3a1a505960925046c4424fed6a864ef5be6c4ef3597f4dabcdca4d2f3c8a4cae6cf64c8364a34c50a0f34be20cd84a1cb69d4a0c99e048a30f4847e56217470ecdb246ce968746cd9c50458b61604541e848452bb7f643cc41964323f83b42ea7fa942d860fb424b4c7341cd32dd411da5b74004728e400015073fd89f2f3f9ad3953e0da1cd3d9f9c853d0bb5b13c153f903bcc4b8e34bd92e333e83ed833ac494933740dd1333adb57315f0dca3116eaad30a6803d2d6782ad2cfda151
  | 8, 2 => 0x83b31a7d838f9fac83490ab0828241fd8260f229824f20f6824ebd7681f06d12805efbd87dd7bdf57dcefbd27c3a52057b7c8fb07b4367897a98c0657a7938dc79fc07f67922d59578a9357977b25d0877505f9676abcfae75d4877f75b7bbb0751d0c7d749f06a7739f2b39738d54e07278be20724ff73c72141cea71e3fb2170821968706ffaba705ab05b6ee55b736ebd78496e7107e06e3ca8b56e0cb12c6d97aec66c96dad26be6e1566a314b0769904ec9690b0d3968a7e3c66874221a685bd80f67d35725679e3ab86722ad0067108e526689a5d16608c4136525ac4a6438425e63ff7f4762df652162a89ff7621b7fc560c081b76013f4555f6ce3e6
  | 8, 3 => 0xa9536d8da92e1f67a91c00b9a7de7870a7697e48a7420870a6ea9da8a648124ca643b4c5a5ef21d7a5dd0329a549f6c7a467d71ea42a80b8a3dc3944a3ac4ce7a37ea8d1a304b735a14d2a6c9df24a1a9c26fc249c08a19f9bea8a5f9ba44aeb98c8770b97b7adba96f519d9966e67f0960bbbd9956af0e4956a5a7b94dbd1b494acc9529492ddb294213f909406f9df92bd46099242763791ffdd078f87e3d58ef8c9ee8e5c135a8d8425078ca877188c90870c8c29f8e18c0b847c8b9a7c8c8b659dc48b3625d88b1d15ca8ac1d3288a361f85895dd9a188f2ca41878389bf873e6272868acfaf8682d83b85b3ccb18547b550852f6aa284fccbd1841693fa
  | 8, 4 => 0xdd44ebefdc5b1b28dae1e332dada05f9dab6ff36da1ba67fd97d862bd69e5019d6363344d4b4a79ed45050ead35f5289d24ac501d23eabb7d175aa0ed111535ad0bc3a17cee4c42bceb7c1d8ce16f6e3cda49f1acccd458fcb78c448cb694c08cad7f953caa64789ca94fea2ca62e07fc9ad816cc98e47ffc77d5d96c76b3ee8c6b0bde5c58557c3c5547d17c492f2f4c2ade63fc2157f87c09467eabe769f18bdb86e86bd15572dbb2e47fcb9daa94fb9c192a0b97ac3e0b90cbe98b7ef4a6cb5c668b8b536f93db4d5fc31b41a71fab3ef6d88b19f34c8b158ad0fb14a7c74b0b06ff8b0316723ad48081dacab5189aca10b94ac840cc0ab768fc9ab7128a0
  | 8, 5 => 0xff123350fdbbdf89fc453af5fbadfa39fba0a51cfb3c38d9fab21684f8037aa5f7fa7a3ef4ed8e48f46969daf3caa704f303e5cdf29f8f19f29bf981f26d989ff1dccc71f141a992f08a2e90f00c28baefb5a3deef2e9b0fedbd194fed820230ed6973f8ed070007ecc677f9ec663512ebf3dd49ebc5bbfbeb500845eb1c83beea2a9a5cea15c0d4e9b88a37e9a9cac8e9a376e3e9877a69e884d77ce78c552be7125d9fe6a45857e59e6d1ae50d18f3e4386609e3c8fa22e3a3bb46e1f09bdde173acfee0cb2df4df47c1a2de9c7c68de7c5035ddf5fcc6ddb2f137dd93ff54dd88a1d8
  | 9, 0 => 0xfe971ab2f92dd199f56a71faee12c54deab44034e5f2c308dc21e8aed43a869fc7c050a8c708d5a6c68acfd0c43bc065c02871debc1d1430ba47a138b40748eeb158ad0fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75dbd09885d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f2b694f54242a74e0196926bf19570811167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4a
  | 6, 0 => 0xe12f5bee48d0ede3b37eae3b75a2a3b81ee97cb8750fadf39d8fa96fe8480cbdae916fe7d353073561ebdf2cdea1c3b76b3307670d9c8423
  | 6, 1 => 0x2363225a9f6a
  | 7, 0 => 0xbcfdeac70be3d0936ae026f6ea532f369c94951abd80dcd3f694f14749363dd8ec5437a85debd431ef479335a086b3db4b6ed2d372e25b9b
  | 7, 1 => 0x5c386c96649e0d7d6c950899298d5491bc492687c9b048638515926570d174c936dc373049ee3771ca2f7e69a979d26e92ac6a2479a49a49
  | 7, 2 => 0x6b9d9e8b8dea172e90d4e36163878d241359352a535400bd18525ac525229c29c01acd8f5a1364b264b96b1d51168903129b252177ad58bd
  | 7, 3 => 0x992ea2a8eda2150d5203bc24ad346a5cbb46e7890610d63cd49117b6a785a070a05bb19a5deb79c6a43ca6dcd321cf5c8d91812b884258d9
  | 7, 4 => 0x926aebc4ec5b36acecbaa8ed64aa7d1debb92922a4c0ddb0971589138f7124f51a52668422b576d1c9352f1a3940f1db316afe037494e324
  | 7, 5 => 0x7efdb539abd8b89b1e6e27a5c74db751a887cda3c5a6c8d357f3525484721e6151cdc9b4bda034adeb36494eeaf6f4cbcd7f263bb495a9cc
  | 7, 6 => 0x7e931377124bb8794c93d768d0b78c38958257dbcb5d5a26040bdc4970029871a61f92062d7979248bb54892317c51db5c696c336a674949
  | 7, 7 => 0x2e363df71124c76b58231120a39778920428351ab15f58d4f55363b59b1f0a46e0f0531c492387ec435370ce6b46b5125a245efdaa86e808
  | 7, 8 => 0xbb35c5ca93eb0280d923568dd3b687123cb2c009426abefc968ef0bd6d358971ab973a6d2671260deb247b592b58f82e24bd583c8291f305
  | 7, 9 => 0x13076f5534
  | 8, 0 => 0x307c11442255864270a02308461142514142098b9f424ca11206141f127450f3430126282882a425410c0c78c2b4cb478642847a61ea4a8f
  | 8, 1 => 0x2821314508429e3e50a000ca499104a0fa15a90a0626406280a50e120440894309940a28a148248a04180aad49f2a3cf24187cf9752a0e00
  | 8, 2 => 0x3084510285559154a13152a40e02102969442294a15aac40326a4a8a20994020c855944a190ad024c982525060a1e848941c8530b5a4ca86
  | 8, 3 => 0x2e5140210acf281044e10301949e526d0a65a7c51054ac30204401153e3cfab2030c2d0e84f105608518425498c562908842094135050a90
  | 8, 4 => 0x140caa422414a82a84a1c04a4991147c1144884914227d6a82a4d4ad1030a0828454182808a2d0484a110090fa6281cb1c22542ab2250602
  | 8, 5 => 0xd42a41030c78d265a450ab525010d28a1090245109854a14863e4158250a50ab3818f1f20a030a28a4509045128328310a8
  | 9, 0 => 0x1830024103060c009060018900243061200180000c0820624009060010006000000000488
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_240 roots_240 9 s ws hint
  | 1 => checkCutEntry dom_314 roots_314 10 s ws hint
  | 2 => checkCutEntry dom_448 roots_448 8 s ws hint
  | 3 => checkCutEntry dom_496 roots_496 9 s ws hint
  | 4 => checkCutEntry dom_556 roots_556 8 s ws hint
  | 5 => checkCutEntry dom_609 roots_609 6 s ws hint
  | 6 => checkCutEntry dom_628 roots_628 8 s ws hint
  | 7 => checkCutEntry dom_649 roots_649 6 s ws hint
  | 8 => checkCutEntry dom_655 roots_655 8 s ws hint
  | 9 => checkCutEntry dom_670 roots_670 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_671 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_240 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_314 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_448 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_496 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_556 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_609 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_628 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_649 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_655 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_670 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_671 goalM u ys) : RunD dom_671 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_671 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 17 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 17 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 7 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 0 = true)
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
def RootG (s : Nat) := ((roots_671.map (· &&& dom_671)).sublists.all
  (rootCheck dom_671 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

theorem noCircuit : Lower dom_671 roots_671 goal_671 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_671

theorem low_671 : Lower dom_671 roots_671 goal_671 11 := S_671.noCircuit

def target (x : Fin 6 → Bool) : Bool := (13518107703980064767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_671.testBit r.val = true →
    roots_671.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_671.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_671, Avail mask256 roots_671 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_671 hfan 0 roots_671 roots_671 rfl hsup0
  set out := (execN C.gates roots_671).getD C.output 0
  have hout : out &&& dom_671 = goal_671 &&& dom_671 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_671.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_671 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_671 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_671).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_671)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_671).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_671 &&& mask256 = dom_671 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_671 = goal_671 &&& dom_671 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_671, hd63, hout]
  have hncT : ¬ IsConst dom_671 goal_671 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_671 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_671 roots_671 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_671, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_671 roots_671 0 roots_671 from rfl) hwsD
  have hL := low_671 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126543__k11_aux

theorem PEqualNP.Outside.V_meta_126543__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13518107703980064767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13518107703980064767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126543__k11_aux.upper, PEqualNP.Outside.V_meta_126543__k11_aux.lower⟩
