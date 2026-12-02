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
namespace PEqualNP.Outside.V_meta_126988__k11_aux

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

def dom_199 : Nat := 0xa0a00000a0a0000
def goal_199 : Nat := 0x8080000000a0000
def roots_199 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_199
def pairsG : List (Nat × Nat) := [(27, 59), (49, 51), (57, 59), (49, 17), (27, 19), (25, 17), (25, 59), (49, 59), (27, 51), (25, 19), (57, 51), (49, 19), (57, 17), (27, 17), (25, 51), (57, 19)]
def r1sG : List Nat := [0x1b, 0x31, 0x39, 0x31, 0x1b, 0x19, 0x19, 0x31, 0x1b, 0x19, 0x39, 0x31, 0x39, 0x1b, 0x19, 0x39]
def r2sG : List Nat := [0x3b, 0x33, 0x3b, 0x11, 0x13, 0x11, 0x3b, 0x3b, 0x33, 0x13, 0x33, 0x13, 0x11, 0x11, 0x33, 0x13]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x191919111111, 0x1b1b1b111111, 0x313131111111]
def goalM : Nat := goal_199 &&& dom_199
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc25f67d48eaefc74
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000000a0000000a000000808000008080000202000002020000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9c8ef7752111deee
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x45c700c5cfd73028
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_199 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_199 goalM u ys) : RunD dom_199 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_199 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_199.map (· &&& dom_199)).sublists.all
  (rootCheck dom_199 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_199 roots_199 goal_199 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_199

theorem low_199 : Lower dom_199 roots_199 goal_199 4 := S_199.noCircuit

def dom_232 : Nat := 0xaaaa0000aaaa0000
def goal_232 : Nat := 0x88880000808a0000
def roots_232 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_232 : Lower dom_232 roots_232 goal_232 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a00000, 17, 21)] (by decide +kernel) (by decide +kernel) low_199

def dom_235 : Nat := 0xaaaa0000
def goal_235 : Nat := 0x808a0000
def roots_235 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_235
def pairsG : List (Nat × Nat) := [(29, 31), (21, 23), (27, 31), (21, 17), (27, 19), (25, 17), (21, 31), (25, 31), (25, 19), (27, 23), (29, 23), (21, 19), (29, 17), (27, 17), (25, 23), (29, 19)]
def r1sG : List Nat := [0x1d, 0x15, 0x1b, 0x15, 0x1b, 0x19, 0x15, 0x19, 0x19, 0x1b, 0x1d, 0x15, 0x1d, 0x1b, 0x19, 0x1d]
def r2sG : List Nat := [0x1f, 0x17, 0x1f, 0x11, 0x13, 0x11, 0x1f, 0x1f, 0x13, 0x17, 0x17, 0x13, 0x11, 0x11, 0x17, 0x13]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x151515111111, 0x191919111111, 0x1b1b1b111111]
def goalM : Nat := goal_235 &&& dom_235
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaa8ddde87e823349
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000a0a000008888000022220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7b59c4b2214ddeb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc546c7cfd73028
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_235 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_235 goalM u ys) : RunD dom_235 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_235 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_235.map (· &&& dom_235)).sublists.all
  (rootCheck dom_235 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_235 roots_235 goal_235 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_235

theorem low_235 : Lower dom_235 roots_235 goal_235 4 := S_235.noCircuit

def dom_264 : Nat := 0x303000003030000
def goal_264 : Nat := 0x100000001030000
def roots_264 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_264
def pairsG : List (Nat × Nat) := [(48, 56), (49, 17), (48, 16), (25, 24), (57, 56), (25, 17), (48, 17), (25, 56), (48, 24), (49, 56), (57, 17), (49, 16), (25, 16), (57, 24), (49, 24), (57, 16)]
def r1sG : List Nat := [0x30, 0x31, 0x30, 0x19, 0x39, 0x19, 0x30, 0x19, 0x30, 0x31, 0x39, 0x31, 0x19, 0x39, 0x31, 0x39]
def r2sG : List Nat := [0x38, 0x11, 0x10, 0x18, 0x38, 0x11, 0x11, 0x38, 0x18, 0x38, 0x11, 0x10, 0x10, 0x18, 0x18, 0x10]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x191919101010, 0x303030101010, 0x313131101010]
def goalM : Nat := goal_264 &&& dom_264
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb719834f68e3d04c4ed02d8e19bce87806327208010f18c3
  | 4, 0 => 0x10f18c3
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3567603d09fb0f547ac3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000c00000303000000000000c0000000c000002020000020200008000000080000010100000101000000c0000000c000000000003030000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffef57b4b8febab4b801454b4710a8
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x63990291639904620000fb9d9c66fd6e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
def RootG (s : Nat) := ((roots_264.map (· &&& dom_264)).sublists.all
  (rootCheck dom_264 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_264 roots_264 goal_264 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_264

theorem low_264 : Lower dom_264 roots_264 goal_264 5 := S_264.noCircuit

def dom_311 : Nat := 0x33000000330000
def goal_311 : Nat := 0x10000000130000
def roots_311 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_311
def pairsG : List (Nat × Nat) := [(48, 52), (49, 17), (48, 16), (21, 17), (21, 20), (53, 52), (48, 17), (21, 52), (49, 52), (48, 20), (21, 16), (53, 20), (49, 16), (53, 17), (49, 20), (53, 16)]
def r1sG : List Nat := [0x30, 0x31, 0x30, 0x15, 0x15, 0x35, 0x30, 0x15, 0x31, 0x30, 0x15, 0x35, 0x31, 0x35, 0x31, 0x35]
def r2sG : List Nat := [0x34, 0x11, 0x10, 0x11, 0x14, 0x34, 0x11, 0x34, 0x34, 0x14, 0x10, 0x14, 0x10, 0x11, 0x14, 0x10]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x151515101010, 0x303030101010, 0x313131101010]
def goalM : Nat := goal_311 &&& dom_311
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeaeed46cc0c0cc849eef856d7f9f54c978d3087a6e4b0a51
  | 4, 0 => 0x7f9f54c9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3d87aa3d59eb0ec07a13
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000c000033000000000000c0000000c0000220000002200008000000080000110000001100000c0000000c00000000000330000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffb67acb8fdbaacb8024553470498
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4bb101a14bb1204a0000dfb5b44efe5e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_311 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_311 goalM u ys) : RunD dom_311 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_311 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_311.map (· &&& dom_311)).sublists.all
  (rootCheck dom_311 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_311 roots_311 goal_311 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_311

theorem low_311 : Lower dom_311 roots_311 goal_311 5 := S_311.noCircuit

def dom_334 : Nat := 0x3333000033330000
def goal_334 : Nat := 0x1110000011130000
def roots_334 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_334 : Lower dom_334 roots_334 goal_334 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 17, 21)] (by decide +kernel) (by decide +kernel) low_264

def dom_377 : Nat := 0xc0c00000c0c0000
def goal_377 : Nat := 0xc080000040c0000
def roots_377 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_377
def pairsG : List (Nat × Nat) := [(50, 51), (27, 59), (50, 58), (50, 18), (27, 19), (27, 26), (50, 59), (27, 51), (50, 19), (27, 58), (50, 26), (27, 18)]
def r1sG : List Nat := [0x32, 0x1b, 0x32, 0x32, 0x1b, 0x1b, 0x32, 0x1b, 0x32, 0x1b, 0x32, 0x1b]
def r2sG : List Nat := [0x33, 0x3b, 0x3a, 0x12, 0x13, 0x1a, 0x3b, 0x33, 0x13, 0x3a, 0x1a, 0x12]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x1b1b1b121212, 0x323232121212, 0x1b1b1b131313]
def goalM : Nat := goal_377 &&& dom_377
def NN : Nat → Nat
  | 3 => 19
  | 4 => 28
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfa3f6ecda5f71251856abc7b7d436ea568bb0bca6809f2025809448b52ba1307515ef61c46c376bf4126a9f73fa5f4683d3a0c3a339350be30ecd6b92db4b6f1115593b1092e45db030a4616
  | 4, 0 => 0xfec56f5bf0cff339dc5d3dd6be22edc9b81600b59a9980758d021f34856abc7b8400306c8214d29f7d436ea57517fb2d5ec865ed59356f04515ef61c46f61f9c4606428c426b21a43d3a0c3a3cd107be39e4225e3900a37a2c2b297f167ea7390f7bd966092e45db06539e0a0102d263
  | 5, 0 => 0x7d436ea52c2b297f092e45db
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xc458788acf7161e9823c4e27838cf1131e2b13945871600f2c19b5833c40e67180f0c19e2c73
  | 3, 1 => 0x18ba4f1741c4e03
  | 4, 0 => 0x8b0604c39834060e33c45274f62274c44e54045803c30614c458a4ee2274c45874e62274d622c4061833c44e04c5d834
  | 4, 1 => 0xc45894ee22c4c45824c45804c30e34c522c4c45e74044e03c45844c454740622c3c5e2c4
  | 5, 0 => 0x622c3c45874061833
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000000000080c0000080c000080c00000000000080800000808000080800000800000080800000000000080000000800000040c0000040c000040400000404000040400000400000040400000000000040000000400000000c0000000c000000c00000000000000800000008000000000000c0c0000
  | 1 => 0xc0c00000c000000c0c000008080000c0c000004040000c0c000004000000c0c0000000c0000c0c000000080000c0c000000000000c0800000c080000c0800000c000000c08000008080000c0400000c040000c04000004040000c04000000000000c0000000c000000c00000008000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfff54dab2ab2000ab254d54d54d54d00054d54d000ab2
  | 1 => 0xffffff54d54d54d54d54dab2ab2ab2fff54d54dab2ab2
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2469db0c31d30c30c3042fbde2c624204624999081191d38
  | 1 => 0x6e73d7eef6e7bdf3d72c77f76e73d7e6ee6e246666246
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_377 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_377 == dom_377) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_377 goalM u ys) : RunD dom_377 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_377 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 19 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_24)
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
def RootG (s : Nat) := ((roots_377.map (· &&& dom_377)).sublists.all
  (rootCheck dom_377 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_377 roots_377 goal_377 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_377

theorem low_377 : Lower dom_377 roots_377 goal_377 6 := S_377.noCircuit

def dom_431 : Nat := 0xcccc0000cccc0000
def goal_431 : Nat := 0xccc80000c4cc0000
def roots_431 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_431 : Lower dom_431 roots_431 goal_431 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c00000, 27, 31)] (by decide +kernel) (by decide +kernel) low_377

def dom_486 : Nat := 0xf0f00000f0f0000
def goal_486 : Nat := 0xd080000050f0000
def roots_486 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_486 : Lower dom_486 roots_486 goal_486 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c0000, 49, 51)] (by decide +kernel) (by decide +kernel) low_377

def dom_491 : Nat := 0xf0f000000000000
def goal_491 : Nat := 0xd08000000000000
def roots_491 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_491
def pairsG : List (Nat × Nat) := [(50, 51), (48, 56), (49, 51), (57, 59), (50, 58), (57, 56), (50, 59), (48, 58), (48, 51), (49, 59), (57, 58), (50, 56), (49, 56), (57, 51), (48, 59), (49, 58)]
def r1sG : List Nat := [0x32, 0x30, 0x31, 0x39, 0x32, 0x39, 0x32, 0x30, 0x30, 0x31, 0x39, 0x32, 0x31, 0x39, 0x30, 0x31]
def r2sG : List Nat := [0x33, 0x38, 0x33, 0x3b, 0x3a, 0x38, 0x3b, 0x3a, 0x33, 0x3b, 0x3a, 0x38, 0x38, 0x33, 0x3b, 0x3a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x393939383838]
def goalM : Nat := goal_491 &&& dom_491
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaa446c48999632e8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000000000c0c000000000000a0a000000000000505000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x24280851b62c49d3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdefae7dd634d9cb2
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_491 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_491 goalM u ys) : RunD dom_491 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_491 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_491.map (· &&& dom_491)).sublists.all
  (rootCheck dom_491 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_491 roots_491 goal_491 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_491

theorem low_491 : Lower dom_491 roots_491 goal_491 4 := S_491.noCircuit

def dom_492 : Nat := 0xf0f00000f0f0000
def goal_492 : Nat := 0xd080000050f0000
def roots_492 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_492
def pairsG : List (Nat × Nat) := [(50, 51), (27, 59), (48, 56), (49, 51), (57, 59), (50, 58), (50, 18), (49, 17), (48, 16), (25, 24), (27, 19), (27, 26), (57, 56), (25, 17), (25, 59), (50, 59), (48, 58), (48, 51), (49, 59), (57, 58), (48, 17), (27, 51), (50, 19), (25, 19), (50, 56), (25, 56), (48, 24), (49, 56), (27, 58), (57, 51), (50, 26), (25, 26), (48, 18), (49, 19), (27, 24), (57, 17), (27, 18), (49, 16), (27, 17), (25, 16), (50, 16), (57, 24), (48, 59), (49, 58), (48, 26), (25, 51), (48, 19), (25, 58), (25, 18), (57, 26), (27, 56), (50, 24), (49, 24), (50, 17), (57, 19), (49, 18), (57, 16), (27, 16), (49, 26), (57, 18)]
def r1sG : List Nat := [0x32, 0x1b, 0x30, 0x31, 0x39, 0x32, 0x32, 0x31, 0x30, 0x19, 0x1b, 0x1b, 0x39, 0x19, 0x19, 0x32, 0x30, 0x30, 0x31, 0x39, 0x30, 0x1b, 0x32, 0x19, 0x32, 0x19, 0x30, 0x31, 0x1b, 0x39, 0x32, 0x19, 0x30, 0x31, 0x1b, 0x39, 0x1b, 0x31, 0x1b, 0x19, 0x32, 0x39, 0x30, 0x31, 0x30, 0x19, 0x30, 0x19, 0x19, 0x39, 0x1b, 0x32, 0x31, 0x32, 0x39, 0x31, 0x39, 0x1b, 0x31, 0x39]
def r2sG : List Nat := [0x33, 0x3b, 0x38, 0x33, 0x3b, 0x3a, 0x12, 0x11, 0x10, 0x18, 0x13, 0x1a, 0x38, 0x11, 0x3b, 0x3b, 0x3a, 0x33, 0x3b, 0x3a, 0x11, 0x33, 0x13, 0x13, 0x38, 0x38, 0x18, 0x38, 0x3a, 0x33, 0x1a, 0x1a, 0x12, 0x13, 0x18, 0x11, 0x12, 0x10, 0x11, 0x10, 0x10, 0x18, 0x3b, 0x3a, 0x1a, 0x33, 0x13, 0x3a, 0x12, 0x1a, 0x38, 0x18, 0x18, 0x11, 0x13, 0x12, 0x10, 0x10, 0x1a, 0x12]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x191919101010, 0x1b1b1b101010, 0x303030101010]
def goalM : Nat := goal_492 &&& dom_492
def NN : Nat → Nat
  | 3 => 1
  | 4 => 99
  | 5 => 196
  | 6 => 33
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3bb89d82
  | 4, 0 => 0xaf34be5baa9be1c1aa4f80daa8a410fba7a5c353a189b77ca1803565a14d3c90a0ccda859e9812f29def18b79d2339c39c3d8fc09bbf345e9490ae929093198a8c55c73e87e3037682d24fa075d5045575bcd14a75786dc6743535816e2c158c6d22a5516c929d156b6c138c6947d2c9690fc9dd6265b876620a10aa600bb7f25fc1a05858defbe252e48ae94caf950d4933401b44289df33e65017f3a04ff203513e1c230cab1ea3033bede2fe263bd2d15784d2cbeba642835556925d7b62e23128e551fd3282a1ee4dd8e1a954b3c19d56a7919a6345e16e1f35812f0d66d12e3a157114f652b107d3a910e7cc4b5055279af053588860477051001a876b5
  | 4, 1 => 0xfd371f11fb3f4408f8c54823f8466a13f7efac2af7d32871f1e32dd0efdb1fe4edc9563fea9e854dea6e4640e5bb92ccde93712ddda52ff7d5d0658fd572855bd08e4298ce44d562cdcd71f3cd76b40acd741be6c9508079c934db4fc8ed4f0fc39d8a21c1521704bf09a6b2bdc69a88bc2e262eb9b5cac1b5552b88b39b9afdb29003afb121b2edb01222bd
  | 5, 0 => 0x585e54165531d76b5460bf0e524ef5694eed6fea43ecd650431910574274ff91422acf214132a0563e89c6d93ddbb6243b65049d39f5cce03946134a37bc3b533784326736047fae3513e1c233ff28ba32592bdc322122f031f9bb1030f6d9872f58ad972d5123942d15784d2cdd6f6129a771ff2951d77b2917a4ca28e639502893582c2843289b269bc5a3268e908d25d7b62e24a39312240e23ec238f45dc2227b3eb1fec8d951d76d7021c4cc3d11a9d3fc019fa00d9182754e61817fe7b144e49861136a5a5101c28d40fe41fe80f40249c0ee5cdd40d6076e00b0ca97e0a71bc1c09c4871c09383c3007460ef0067de16704a075e801a8d8ed011565b5
  | 5, 1 => 0xa6870a54a5caca6da26116b1a24950d7a156b8b59fc148c99f6195429f02ab229ecaa2369eabed399ca0a66e9bc5a57e9a8a1ed899d46221999a2f709962268495261db894ee14cc9490ae92919b17779144598e9092db0f8eb9d0398dfced4c8d0def8d8cbaf4938c3a77c78c1ec9578b1fca668a7c8b7f8899ddd586aa4da984f20d47803d8c4b8028a3e67e2cd1bb7c63654d7c31542e79ff2f4b79ecadc977975f1977694081730263df6d3bec1b6c56ba056a39f979690c8d76685bd58465c5e7c1654ddae96305171c62d9872961bcbe3b605d6c0f5fcb53ee5da207a55d4ae74d5c6a46835b64774c5b2f233a5aeb310a5a5083c75a270c20593b2b03
  | 5, 2 => 0xfbd42f5ffb0dabd8fabca30af91c687bf9164dbcf911a23bf7d94adef72fddbbf5435d1bf0c016f1efdae169ee16a10bee01d693ed1f7cffed05fb72ecb3ded4ea2d27ffe81c3012e43a13a1e1459f1ae03dcf98deddcee8de6ae544de406600d9fe0cf0d9d9895ed94735a5d6df6573d595fdf0d4b72260d2097386d1a8447bd0dc592fcfd91564ce073c33cdcd71f3cd956907cd5e8054cbaef906caa996c6ca4b86ebc7468a33c4e30b39c491571cc2dfad91c2af283fc1d6a136c19e984ac06ef981bed622f1bc92eda7bc3dbec9b895bfc9b2bf814bb03f5a23ae79ebd4ad07d9b7ac199881ab33461faacb0013a9f035d6a7fe0896a7a4ca40a6c097bd
  | 5, 3 => 0xfe7f77f2fd907a33fd4a7c63fca153fd
  | 6, 0 => 0xf9164dbcf2828c76ed1f7cffe7dbc970cd922ca0ca4b86ebc75f2653c4e30b39c06ef981bce3f3409dcbb2749884c7e4919b177791630e8b8b142fb78893c31686ad53156dbddb5a6bcbae1a6305171c5f934b025da207a559c8fc45585e541654608093528775bd4fec6edb48bfb2cb3dccd4cf3b65049d2bd2441c21188cd106e6b5db
  | 7, 0 => 0xbce3f3404c61689a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x129c9b3
  | 4, 0 => 0xa104d9249b294a349b0581849b29aa849b04d9049ab518d4a10581b49af932349a8cd8d4606c68b49b054a449a9918d482c148b4a90599b49b04d124a10591b4
  | 4, 1 => 0x82d4d064a8c0d95482c0d80482a520648705829482e539b49ac4d8d49b298294a90581b4a305ca94a905c9b49ad562949ac0d8d49ad0d8d49ae4d8d49b05d1b4
  | 4, 2 => 0x9b297a949b220ba49b1a0bd482c0d8b49b294a14364868649b04f9b4826c9864a0d548d49b0519e49ad548c4606c68647a6c68649ad4d96482e8d864a8c148d4
  | 4, 3 => 0x829918646aad48d49b29e9b4a92d82949b0542249b05015494d54864a305c9b460a468b46a6cb06482ccd8649ad540d482d4d974a90581a46a6c68648280d864
  | 4, 4 => 0x82d0d8649a6c98d4a905d1b49ad548e482e4d8649ad548849ae8d8d49ad4d0d482d4d8349b054234870581b49b05d294828cd864a10549249b05c1b49b04d914
  | 4, 5 => 0x9b0581a49b05a1a49b05d1949ad549649a80d8d46c6c68649b05a9c49b05e1b49b2daa84528c6864a0d4d8d49b29a9b4a904d934a8c0d8d49b05d9b482c0d864
  | 4, 6 => 0x9accd8d484d4d86460a46864
  | 5, 0 => 0xa9360a946b520b5529d68cd82c0dad19b05e9b59f360b536b360be528d68cd82d4cacd82d4d8b59b054a31ab05a9b321966b5529c6acd6a6ca0d5a905a9b0cb365c16a99404d82d542417cd4d865
  | 5, 1 => 0x9b320b536b360a94e8d66be6aa532cd6aa4d8d501360ba369360b052354035523432009b05a9a49ad54a61ab360bf6a6d66c1606caad19b04d9258705aa90cb362c16aa566c8828cda809b01aa94
  | 5, 2 => 0x9b05e9b0cb35aa91a2d405482c0da4d96d548d59b220b036b364417a6d404d826c9a549b05a9a59b05a9b12b35aad5235404d606c6a009af4d8d49b04d9524b220b5521966c17cc14ac16a74d865
  | 5, 3 => 0x135a9b1a9364c16aa5404d8280da0082d8d8649b0e0b536b3609b24194041528c324d82c14a7501420b5369360a94c8d66c8826c92d49b2daa95a3360b536b05a9b0c11404d36486a4d82c0d865
  | 5, 4 => 0xa935a9b1aa026ca6aa526c16a6c32d29ad548d501360b336935f35363566c160a4dacd9105a9b501058290c9360b76a6d66c160a532cd8f05a9b59b05ca936b35aa91a2566c16aa47acd9105aa65
  | 5, 5 => 0x82d4d950cb360b5527966c180d54acd82a53a159b05a9b0ab360b5527560b5606c32cd6a6c68a5a305a9b0ca026c1466d004d82991a4d970582959d35a9b1ab526be6a6d66b536646ad482f9a9b5
  | 5, 6 => 0x9b0581b1ab360bd36354035363432009b0581b401360b436905f35521960b55c6c32cd6aa468659b21f3552a026c1726d26b53c6c6ac16aa468658705a9b0cb362c16a6d66c86aa46acd94d54a75
  | 5, 7 => 0x9ad4d8d16b360be3649404d528c6a4d82c0d9959b04d921ab4e6c16a6d68cd82f54ad49b0581b5a9360bd36b526c1686d66c16a6c12c17aa4d8659b05aa916b220b5361966c17cc0dacd82f9e9b5
  | 5, 8 => 0x9b05a9b1ab360b55225404d60a46a4d82d8d86582d4d860ab360bd4e6d66b536343acd826cc9259b054a30cb426c16a6d6a4d826c92cd9105a95582d54a70cb05a9b281966c882a51acd82e981b5
  | 5, 9 => 0x9d360b536b360b552a166c882a4928082c0d8640105e9b0c9365416aa566c17a98dacd82d4d8f5a9360b536b05aa9361966c17cd4da80a905829482d54a60cb05a9b0c0566c882c14acd9105ea95
  | 5, 10 => 0x9b05aa94ab360b5360166b536546ad482d581b5a3360b336b528c16a6d66c382d54acd82d539b50104d920c9360b54e9966b5606c6ad19ad4d8d5ab360b536b2e0b5521966c174d4da80a105aa94
  | 5, 11 => 0x9d35aa91ab35ea9363560b554a432cd90d4d8d50105a9b0c9362416a6d6a417cd54acd82d531b5a935aa91ab360b53c6d66be6aa46ad49ad4d9559ad571b1ab364416aa566c682d4dacd82d4e9b5
  | 5, 12 => 0x9ad4d8d0cb3643e6a6d66cc82c0dac16a6c6865
  | 6, 0 => 0x1360b5529d404d82d4d94501360b53619404d82f549b501364416a6d40549b05aa9500026b53635004d82f9aa9501360b55c6d404d82d548d501360b53655404d82d581b501466c16a6d66c882d549b600026c160a500009b054a34
  | 6, 1 => 0x1360b55219404d9105aa9500026b55235004d82d4d99501526c16a6d40529b05aa9501360be6a6d404d82d4d8d500026c16a6d00009b04d92401365c16aa540009b0581b400026c17a6d004d82d549b500020b55219004d82d54a65
  | 6, 2 => 0x82d4d864
  | 7, 0 => 0x9b05a9b49b05aa94
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000f0f000000f0000050f000000f0000000f000000f0000000a000000f00000000000000c0000000c000000a0000000a00000050000000f000000500000005000000000000f0f000000000000f00000000000000c0c000000000000a0f000000000000a0a00000000000050500000000000000f0000
  | 1 => 0x70700000000000050f0000050f000050500000f0f00005050000050f000050500000505000050500000500000050500000000000050400000500000050000000f0f000050000000f00000050000000500000040400000404000030300000f0f000030300000303000020200000f0f000020200000a0a0000
  | 2 => 0xc0800000c000000c0000000c000000a0f00000a0f0000a0f0000000f0000a0f000000000000a0a00000f0f0000a0a00000a0a0000a0a00000a000000a0a000000000000a0000000a000000a0000000000000080800000f0f0000808000008080000808000008000000808000000000000707000007070000
  | 3 => 0xf00000005000000f00000000000000d0d00000d0d0000d0d00000d050000d0d00000d000000d0d000005050000d0d000000000000d0c000005000000d0500000d050000c0c00000f0f0000c0c00000c0c0000c0c00000c000000c0c000004040000c0c000004000000c0c0000000c0000c0c000000000000
  | 4 => 0xf0f000004040000f0f0000000f0000f0f000000000000f0c00000f000000f0a00000f0a0000f0a00000f000000f0a000000000000f0500000f050000f0500000f000000f05000005050000f05000000000000f0400000f040000f0000000f0f0000f0000000f050000f0000000f000000f0000000a000000
  | 5 => 0xf0f00000f050000f0f00000f000000f0f00000c000000f0f00000a0a0000f0f000005050000f0f000005000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6bdfdf7dff7efef4b85d234d5781ed4b85d234d5781ed4b85d234d5781ed4b85d234d5781ed028010041408061490082208040088028550145538165028550145538165205a0d492a06e02205a0d492a06e02204005410200c02205a0d492a06e02205a0d492a06e02000000000000000000000000000000
  | 1 => 0xdfa5f2b6d5f91fd4b85d234d5781ed22df5d5d7f3ef67028550145538165028550145538165028550145538165028550145538165028010041408061205a0d492a06e02205a0d492a06e02000000000000000028010041408061fd7feffbebf7f9edd3feabae9f739cfd7aafebaac7e9afd7aafebaac7e9a
  | 2 => 0x204005410200c02204005410200c02fffffffffffffffdfa5f2b6d5f91fddfa5f2b6d5f91fdfd7aafebaac7e9afd7aafebaac7e9afd7aafebaac7e9add20a2a280c1098b47a2dcb2a87e12942020820081010205a0d492a06e02204005410200c02204005410200c02000000000000000dfbffabefdff3fd
  | 3 => 0x94202082008101094202082008101022c555555738d6722c555555738d6722c555555738d6702855014553816502855014553816502801004140806122c555555738d6722da1d4d3e0ee6322c015451608c6322c015451608c63028010041408061028010041408061028010041408061028010041408061
  | 4 => 0xdfa5f2b6d5f91fddfa5f2b6d5f91fddfa5f2b6d5f91fdb6fa3dcf3e8fe73fd7aafebaac7e9afd7aafebaac7e9add20a2a280c1098b6ff7ddf7fbff77b6ff7ddf7fbff7796a5709655b917596a5709655b9175b6fa3dcf3e8fe73b47a2dcb2a87e12b47a2dcb2a87e12b47a2dcb2a87e12b47a2dcb2a87e12
  | 5 => 0xffffffffffffffffffffffffffffffffe5f7f7d7f9dfffffffffffffffffdfa5f2b6d5f91fddfa5f2b6d5f91fd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffb73ffe4f22fc9ffb73ffe4f22fc9be161fb20f225c9060604a20f224890002000202200098c1601320e20449060604a20f22489be141fb00d025c0b8101b100000140ffb53ffc4d02fc041a1204c4000a00cc35013c0c00c40be141fb00d025c0060404a00d02480f9b13b5c4000b40be141fb00d025c0
  | 1 => 0x488001b091024ffffbfffffb3fedfffdbffdfd93fe4fffdbffdfd93fe4f9f9bb5df091b6441e9a04df091a2400488001b09102441e9a04df091a24fffdbffdfd93fe441e9a04df091a2441e9a04df091a24c839811d0090860fff53ffcfd03fc433c03ec0f103384ffb53ffc4d02fc0060404a00d02480
  | 2 => 0x402bc00f02fc83b4029c00d00dc832be165fb20f6e5dbbe165fb20f6e5db00024002026c01bffb77ffe4f6efdb060644a20f6e49b00024002026c01b00024002026c01b00004000004c01200004000004c012ffb77ffe4f6efdb040640220e6c41b00024002026c01b00024002026c01bfbf9bfddf193be4
  | 3 => 0x41e9e04df0dda360048c001b0dd036fdfffb7ffefdf7ff9fbfb5ff2fdb7f41ebe04ff2fda3ff9fbfb5ff2fdb7f004ac003b2fd03f41ebe04ff2fda3ff9f9fb5df0ddb76ffbfffff4ffeffbcc3fc13f0efcc7b402bc00f02fc83bc83bc11f02fc87b402bc00f02fc83b8c1ec1330efc47b000ac00302fc03b
  | 4 => 0xc87bc11fb2fd87fbe5edfb3bfff5ff004ac003b2fd03f41ebe04ff2fda3f47efe4efffffebf41ebe04ff2fda3f004ac003b2fd03ff9f9fb5df0ddb7641e9e04df0dda36f9f9fb5df0ddb760048c001b0dd036c9f9e15df0dda76fffdfffdfddfff6f9f9fb5df0ddb7641e9e04df0dda360048c001b0dd036
  | 5 => 0xf9fbfb5ff2fdb7f41ebe04ff2fda3f406bc00fb2fd83f064ec4a3bfff4bff9fbfb5ff2fdb7f41ebe04ff2fda3f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2040800061030001840800061010001440800041030001040800041010000840c00021020000840400000040000000c0000002000000040000000
  | 1 => 0x600880810022030023440c008c1030013040c004910200124404004810300120408000e1030002840c000a102000284040009103000244080008103
  | 2 => 0x4c02880d30092024c00880c484c2031201080c408d2030e02880c38062030e00880c30492020a01880c28062020a00880c28022020801080c1802203
  | 3 => 0x340042039103080e400d2038d13080d440e2035100880d408d2034d020809300e203
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 86 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 22 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 86 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 86 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 86 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 86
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
  | 4 => 137
  | 5 => 230
  | 6 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x79d8c76f77f0c8cb77694081736954ef730263df7063053b6b4434c4697b824a654ddae96538d6df64effab561bcbe3b5fe70ed75d4ae74d5d12de615cf191405cd05efb591626fe585e5416565d773b5460bf0e544a58f753e9d3ff524ef5694ff9e26c4d440fe24c61689a4a2db95749d914d048263a1746359a1d422acf214114711d401421ed3ddb33693c7f94e03a5bebd43946134a337e98a031f9bb10311654282ec116c82d16b31c2cdd6f6124d47ac4240e23ec238f45dc218f24bb21188cd120c1cee820108ee41c3869ed1817fe7b16a9ea6c161c9aed0d91c9610a89a3a00a5c43d706e6b5db04f5e320041fe5ce01a8d8ed009f087d00492946
  | 4, 1 => 0xeccf22b2ea21bccae93a53a5e7dbc970e3de3468e2909821e2620043e1cc6ac3df3335f7dd378e86d9fe0cf0d8e8b4add669a5ded65ffd24d4369246d29d4bbcd1a8447bce29e95bcde276d9cd956907cd52e9a1c8ec0cffc8c388a4c668d2cec49238efc491571cc177306abce3f340bc942876bc92eda7bc5ae4bbbc3c2fbeb9675207b8a8c4bdb5847d00b196fbc3b00c7933af3690acac3cb574a8d621bda2eaa0a9a1974b7b9dcbb2749c285c429902b977919b177791630e8b9144598e9125ec0f905e5a828e6fbf068cbaf4938c2d91bc8bb13541889a89218893c31687c1c925842e01ef7feb2f9d7f5952d37f58953e7e2bd3887d46cb997c619ad4
  | 4, 2 => 0xfda98ae6f9164dbcf8ffbdaff84abfd1f80e6127f4e3f9acf4db1f39f25e5300f13a3395
  | 5, 0 => 0x404ac9653dccd4cf3d94cbe33d7616e63b970ddb3ab0bb7939edf12e39daf5fe37e1b0f935483fc73533eeb6336f34f1318ebd4530d42e0f2f0cd3342e80207c2e5a23432e2962932d4927ce2c1e1bc8273e99f42706910824ba8ada239afdd921188cd120e083e520c1cee81f3421371eb494031e3745931d3ece161d1f9ef71b84e6011abb250e1a8b5c9c161c9aed161b0d7015fa431d15ad3fa214c4f94d13ef68e813bc2fd61380068e1290e77d124bf01a11e9119810ea971f0f8321d40f106c980e921a350e437e540dee7b930d6bcd360c60cc440be0daa7097ca4a5096a23230921e0f60907528a09021c53059aaa64039180cf02594d64001be0b3
  | 5, 1 => 0x867ccdc3862fca488471f38e8402913481fd763881e47394816d21c57ecccfb37d7f4bed79c7265f796c87187799a56c74f545fc735613d572cc328170c31474709e6b596defc24d6bfbeeeb6bcbae1a6b79297e6ac00cf469b77a6a697b824a68c4aaff68507644679512496584f1a26513734a62420cf96059ce89602bc4e65f934b025d8404065d1f749a5d0fa1fa5cd05efb59c8fc45592917c556304af85460809353ea235b531e2a61530a1525528775bd51cbcd9f50486d8c4fec6edb4ea59a8e4e92d4094d36f1624cb36d4e4c61689a4bbb34234a953f0149fd6fcc48bfb2cb4813352345997cf84435f52243b8d521426011f941b4c1844082d251
  | 5, 2 => 0xd0ae4f8cce068eaccde36950cda1ff40cd922ca0cd4a4a29cd12413dccf38c40cae279f7c973423ac8c388a4c739b0adc6deecfec4b16410c46cae01c469adc4c3a0b507c3876994c24e5845c177306abfeded2ebe8a488ebdd7989dbd3f5495bce3f340bc3cdfa7b8f4a688b4380034b2e29c9fb1b36d6aaf8d4bf4af3076d0adc9bfa0ad04abb7acbc4370aa869793aa707bd4a846e587a59a1047a4426ea7a3dcddffa21147eba105340a9f00972e9e4d17369dcbb2749c164a8a9884c7e4981d53a9980437ca95fb56c19315bc3491d6c2be91630e8b8eb9ed8f8dfe281b8da2299d8d40e7be8cc7f1bd8b142fb78893c3168868b69187a2683a86ad5315
  | 5, 3 => 0xfe80b2c1fdc37264fb492374f9b76ed3f81a1924f65945e5f4e3f9acf2828c76f227c8c7f08d0fd1ef4acdafeb890665e8a68d1fe888305ee7dbc970e577d0a2e4279714e3de3468e224749de204eb17e1cc6ac3e17a3b9adfc5e2e6de724cf3de2b7868ddb9408add866dd5dd70fba6daa3bbf7da3a0510d935ddd7d90f2cb9d83d2825d6077c48d5f5aaf2d36a4baad1f9f583d13236de
  | 6, 0 => 0xfb492374f227c8c7e888305ee204eb17d97ae526cd4a4a29cd12413db318733381a53e21800a852b7805a5b84c61689a49fd6fcc3d94cbe339fbea912d4927ce20e083e50bc5085a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100781844128dc06457f050ce068c51840a22040c0002c4034b11f15f30588019f1290226f24c2d801861622a422a899
  | 4, 1 => 0x105055ae61347e28861444c0006322148946035b070af34c0867df4cc8801448084edcc511f00600c016146885300905
  | 4, 2 => 0x149ee3001a2041
  | 5, 0 => 0x18618511a00501718600d0048843841468866c204919400d3401061805005c134218600610508518011434600f104002
  | 5, 1 => 0x2215f1800003622c434619a18d18604005434424210010d18008005d1407020401820153cd1860d404600400b181005
  | 5, 2 => 0x7c024601b09a1143441821861411814405061d40141401801820060110801401821861120411000060147d4047581190
  | 5, 3 => 0x88518418619618650004655f00101850600514100118509f006194180
  | 6, 0 => 0x46182082082082083186002086
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_199 roots_199 4 s ws hint
  | 1 => checkCutEntry dom_264 roots_264 5 s ws hint
  | 2 => checkCutEntry dom_377 roots_377 6 s ws hint
  | 3 => checkCutEntry dom_486 roots_486 7 s ws hint
  | 4 => checkCutEntry dom_491 roots_491 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_492 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_199 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_264 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_377 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_486 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_491 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_492 goalM u ys) : RunD dom_492 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_492 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 99 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 99 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 196 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 196 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192))))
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
def RootG (s : Nat) := ((roots_492.map (· &&& dom_492)).sublists.all
  (rootCheck dom_492 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_492 roots_492 goal_492 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_492

theorem low_492 : Lower dom_492 roots_492 goal_492 8 := S_492.noCircuit

def dom_567 : Nat := 0xff000000ff0000
def goal_567 : Nat := 0xd8000000df0000
def roots_567 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_567 : Lower dom_567 roots_567 goal_567 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc0000, 21, 23)] (by decide +kernel) (by decide +kernel) low_311

def dom_572 : Nat := 0xff000000000000
def goal_572 : Nat := 0xd8000000000000
def roots_572 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_572
def pairsG : List (Nat × Nat) := [(50, 54), (48, 52), (53, 55), (50, 51), (49, 51), (53, 52), (50, 55), (48, 51), (49, 55), (48, 54), (53, 51), (53, 54), (49, 52), (50, 52), (48, 55), (49, 54)]
def r1sG : List Nat := [0x32, 0x30, 0x35, 0x32, 0x31, 0x35, 0x32, 0x30, 0x31, 0x30, 0x35, 0x35, 0x31, 0x32, 0x30, 0x31]
def r2sG : List Nat := [0x36, 0x34, 0x37, 0x33, 0x33, 0x34, 0x37, 0x33, 0x37, 0x36, 0x33, 0x36, 0x34, 0x34, 0x37, 0x36]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x353535343434]
def goalM : Nat := goal_572 &&& dom_572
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
  | 0 => 0xc2420499d3462cb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfb67cfdd45dcba23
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_572 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_572 goalM u ys) : RunD dom_572 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_572 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_572.map (· &&& dom_572)).sublists.all
  (rootCheck dom_572 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_572 roots_572 goal_572 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_572

theorem low_572 : Lower dom_572 roots_572 goal_572 4 := S_572.noCircuit

def dom_573 : Nat := 0xff000000ff0000
def goal_573 : Nat := 0xd8000000df0000
def roots_573 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_573
def pairsG : List (Nat × Nat) := [(50, 54), (48, 52), (53, 55), (50, 51), (21, 23), (49, 51), (50, 18), (49, 17), (48, 16), (21, 17), (21, 20), (53, 52), (50, 55), (48, 51), (21, 55), (49, 55), (48, 54), (48, 17), (21, 52), (53, 51), (50, 19), (21, 22), (53, 54), (53, 23), (49, 52), (50, 52), (48, 20), (21, 19), (48, 18), (49, 19), (50, 22), (21, 16), (53, 20), (49, 16), (50, 16), (53, 17), (48, 55), (50, 23), (48, 22), (21, 54), (21, 51), (49, 54), (48, 19), (49, 23), (53, 19), (50, 20), (21, 18), (53, 22), (49, 20), (50, 17), (49, 18), (53, 16), (48, 23), (49, 22), (53, 18)]
def r1sG : List Nat := [0x32, 0x30, 0x35, 0x32, 0x15, 0x31, 0x32, 0x31, 0x30, 0x15, 0x15, 0x35, 0x32, 0x30, 0x15, 0x31, 0x30, 0x30, 0x15, 0x35, 0x32, 0x15, 0x35, 0x35, 0x31, 0x32, 0x30, 0x15, 0x30, 0x31, 0x32, 0x15, 0x35, 0x31, 0x32, 0x35, 0x30, 0x32, 0x30, 0x15, 0x15, 0x31, 0x30, 0x31, 0x35, 0x32, 0x15, 0x35, 0x31, 0x32, 0x31, 0x35, 0x30, 0x31, 0x35]
def r2sG : List Nat := [0x36, 0x34, 0x37, 0x33, 0x17, 0x33, 0x12, 0x11, 0x10, 0x11, 0x14, 0x34, 0x37, 0x33, 0x37, 0x37, 0x36, 0x11, 0x34, 0x33, 0x13, 0x16, 0x36, 0x17, 0x34, 0x34, 0x14, 0x13, 0x12, 0x13, 0x16, 0x10, 0x14, 0x10, 0x10, 0x11, 0x37, 0x17, 0x16, 0x36, 0x33, 0x36, 0x13, 0x17, 0x13, 0x14, 0x12, 0x16, 0x14, 0x11, 0x12, 0x10, 0x17, 0x16, 0x12]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x151515101010, 0x303030101010, 0x313131101010]
def goalM : Nat := goal_573 &&& dom_573
def NN : Nat → Nat
  | 4 => 35
  | 5 => 26
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xed47ed5ae2798c3dcddac4dcc86d8dc9c578f5d8c3900877c22e754db316c320b12644c3ab704c37a9243c24a2887c6ca1df36cf8e21fa02869a1606782751ec6c42cfe66c2e34856653028065393e9e61e378205603e21542b943773c1da2352de242c82c7569ab288f4adf20da195b1596b1bc13567a5a06134b4602e6022202d48f1b02bd84c801a3c0e6
  | 5, 0 => 0xf48d5d87ed47ed5aece08937dc9b3cb9cc35b271b62a5438b51811eead510663a40fe164a1df36cf9fcdbb9e8f2663448d0836208b9b5d0361e37820419f7f953d220b773cdaf3f32ee6ac0a2c7569ab1ef75cc81c8102b1169b1afe0a963f8f05c06f0401930ac3
  | 6, 0 => 0x8b9b5d032b5ba5c9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xa3da24d524a4d522a47a8614f3d464f3da34d3d434dd1ea4a28a14f61ed4ad1ea47b4624d51444f51ca4d49434d524d4
  | 4, 1 => 0xd51e74a3d424f524a4d5a924ad1ed4d52484d28a34d5ded4a3d404a3d414f3d434d520a4a49414f51454d51e947a8624
  | 4, 2 => 0xf51ea47b4614f51e94
  | 5, 0 => 0xeea8f52ea8f50d41ea3da80d51ea406a9252028f6853547a8cbaa4dea5d51ed1a834f50d3547b58baa3dab5d628f6a835451539aa3d4bed51ea5
  | 5, 1 => 0x3547b54a0f51ea4d668f52ea937b541a7b469aa3d415d5a8f52ea927a97547a90a0a3d414
  | 6, 0 => 0xd51ea4d51ed4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000cc0000cc000000c00000aa000000aa0000aa000000000000a0000000a00000550000005500005500000050000055000000000000540000005400005000000050000033000000330000220000002200000f0000000f00000f00000000000000000000ff0000000000000f0000
  | 1 => 0xff000000f00000ff000000cc0000ff000000550000ff000000500000ff000000000000fc000000fc0000fa000000fa0000fa000000f00000f5000000f50000f0000000ff0000f0000000f00000f0000000000000dd000000dd0000dd000000cc0000dc000000dc0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4404884202092088091084041276edc5d4f6675a6d9a0b21c888a491a31311d89c284891d1584cc52c9123a2b0998a59224745613314b0440488420209200000000000003eefeddef7f7db6ddb8ba9ecceb46e5cecee2763d6dcb9d9dc4ec7ac020c04412230800000000000000
  | 1 => 0x1fffffffffffffffdf3fbbeddcf7ffbe7f77dbb9efff7cfeefb773dffef9fddf6ee7be578d6e57e2f2eeddb8ba9ecceb4dbb71753d99d696bd7f77bfdfd7e468c4c476270a48d18988ec4e14912012019010084891d1584cc52c9123a2b0998a582202442101049
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe9bfe0f1f3e0fac22fc103a7c0f490e9c144d795e0001100008f02c2010600101a029b78b1f5d94350d0d160a3b2860180028003450803cbc582aeca1886868b051d94300c59007c38307c1020008000202809caa1d703447d0000400002080a3ffe37fe5903e84e540eb81203c0
  | 1 => 0xc6afc51fb7f0ffa6ff83dfefc3fede3d7d76dfd6f4347a28edbf85e000e400d37e0bfafff8bffefe3fb3bff96ffffebf6357e28fdbf87ff7abdf5f97755ffff7ffffbefebb1aaf147e5dc17000520068bb00ff7ffdffff7f5ffa6ff83dfefc3ff5fff17ffdfc7f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8d101491000e1010a1010a100061010610004101041000210102100000020000100000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
  | 4 => 24
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8679decd1e0d1dfd073f8c2cc35b271c09a6221b2ef5c79aa568855a294d7e1a127fec48d0836208b9b5d0386781b547fa83481703441884b3094fd4248c532419f7f952b5ba5c928f7ea64110e4e300c0318ac0af11f400a963f8f05b7541c
  | 5, 0 => 0xf5c41698d3be7204bd6bfc1cbba1cfcbb6aeb9d6b409f829aa568855a15353898ca0d1fd703441885603cdd255ea9cfe4e3730ae3f8e04642b5ba5c91dabb35616ee7110
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5c3a908c3d492672b137c332
  | 5, 0 => 0x3000202003200133
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_311 roots_311 5 s ws hint
  | 1 => checkCutEntry dom_567 roots_567 6 s ws hint
  | 2 => checkCutEntry dom_572 roots_572 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_573 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_311 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_567 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_572 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_573 goalM u ys) : RunD dom_573 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_573 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_573.map (· &&& dom_573)).sublists.all
  (rootCheck dom_573 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_573 roots_573 goal_573 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_573

theorem low_573 : Lower dom_573 roots_573 goal_573 7 := S_573.noCircuit

def dom_618 : Nat := 0xffff0000ffff0000
def goal_618 : Nat := 0xddd80000d5df0000
def roots_618 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_618 : Lower dom_618 roots_618 goal_618 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 17, 21)] (by decide +kernel) (by decide +kernel) low_492

def dom_620 : Nat := 0xffff0000
def goal_620 : Nat := 0xd5df0000
def roots_620 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_620 : Lower dom_620 roots_620 goal_620 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000, 20, 21)] (by decide +kernel) (by decide +kernel) low_235

def dom_624 : Nat := 0xffff000000000000
def goal_624 : Nat := 0xddd8000000000000
def roots_624 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_624 : Lower dom_624 roots_624 goal_624 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 48, 52)] (by decide +kernel) (by decide +kernel) low_491

def dom_625 : Nat := 0xffff0000ffff0000
def goal_625 : Nat := 0xddd80000d5df0000
def roots_625 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_625
def pairsG : List (Nat × Nat) := [(50, 54), (48, 52), (53, 55), (50, 51), (29, 31), (61, 63), (27, 59), (21, 23), (27, 31), (48, 56), (49, 51), (57, 59), (50, 58), (50, 18), (49, 17), (61, 60), (48, 16), (21, 17), (25, 24), (27, 19), (27, 26), (57, 56), (29, 28), (25, 17), (21, 20), (53, 52), (25, 59), (50, 59), (50, 55), (48, 58), (27, 63), (21, 31), (53, 63), (29, 63), (48, 51), (48, 60), (21, 55), (50, 62), (49, 59), (49, 55), (48, 54), (25, 31), (57, 63), (57, 58), (48, 17), (27, 51), (21, 52), (29, 30), (53, 51), (50, 19), (53, 60), (25, 28), (25, 19), (61, 59), (27, 23), (61, 55), (21, 22), (53, 54), (53, 23), (50, 56), (49, 52), (25, 56), (61, 31), (48, 24), (49, 56), (50, 52), (29, 23), (48, 20), (61, 62), (27, 58), (21, 19), (21, 28), (57, 60), (57, 51), (50, 26), (25, 26), (48, 18), (49, 19), (29, 60), (50, 22), (27, 30), (21, 16), (61, 56), (27, 24), (53, 20), (57, 17), (27, 18), (29, 17), (61, 28), (49, 16), (27, 17), (25, 16), (50, 16), (53, 17), (57, 24), (29, 24), (29, 20), (61, 52), (25, 63), (50, 63), (48, 62), (21, 63), (49, 63), (48, 55), (48, 59), (57, 31), (49, 58), (50, 23), (25, 23), (48, 26), (21, 30), (57, 62), (48, 22), (53, 59), (29, 62), (50, 60), (25, 60), (25, 51), (27, 55), (27, 62), (53, 31), (21, 54), (29, 59), (50, 30), (53, 62), (25, 30), (49, 60), (29, 55)]
def r1sG : List Nat := [0x32, 0x30, 0x35, 0x32, 0x1d, 0x3d, 0x1b, 0x15, 0x1b, 0x30, 0x31, 0x39, 0x32, 0x32, 0x31, 0x3d, 0x30, 0x15, 0x19, 0x1b, 0x1b, 0x39, 0x1d, 0x19, 0x15, 0x35, 0x19, 0x32, 0x32, 0x30, 0x1b, 0x15, 0x35, 0x1d, 0x30, 0x30, 0x15, 0x32, 0x31, 0x31, 0x30, 0x19, 0x39, 0x39, 0x30, 0x1b, 0x15, 0x1d, 0x35, 0x32, 0x35, 0x19, 0x19, 0x3d, 0x1b, 0x3d, 0x15, 0x35, 0x35, 0x32, 0x31, 0x19, 0x3d, 0x30, 0x31, 0x32, 0x1d, 0x30, 0x3d, 0x1b, 0x15, 0x15, 0x39, 0x39, 0x32, 0x19, 0x30, 0x31, 0x1d, 0x32, 0x1b, 0x15, 0x3d, 0x1b, 0x35, 0x39, 0x1b, 0x1d, 0x3d, 0x31, 0x1b, 0x19, 0x32, 0x35, 0x39, 0x1d, 0x1d, 0x3d, 0x19, 0x32, 0x30, 0x15, 0x31, 0x30, 0x30, 0x39, 0x31, 0x32, 0x19, 0x30, 0x15, 0x39, 0x30, 0x35, 0x1d, 0x32, 0x19, 0x19, 0x1b, 0x1b, 0x35, 0x15, 0x1d, 0x32, 0x35, 0x19, 0x31, 0x1d]
def r2sG : List Nat := [0x36, 0x34, 0x37, 0x33, 0x1f, 0x3f, 0x3b, 0x17, 0x1f, 0x38, 0x33, 0x3b, 0x3a, 0x12, 0x11, 0x3c, 0x10, 0x11, 0x18, 0x13, 0x1a, 0x38, 0x1c, 0x11, 0x14, 0x34, 0x3b, 0x3b, 0x37, 0x3a, 0x3f, 0x1f, 0x3f, 0x3f, 0x33, 0x3c, 0x37, 0x3e, 0x3b, 0x37, 0x36, 0x1f, 0x3f, 0x3a, 0x11, 0x33, 0x34, 0x1e, 0x33, 0x13, 0x3c, 0x1c, 0x13, 0x3b, 0x17, 0x37, 0x16, 0x36, 0x17, 0x38, 0x34, 0x38, 0x1f, 0x18, 0x38, 0x34, 0x17, 0x14, 0x3e, 0x3a, 0x13, 0x1c, 0x3c, 0x33, 0x1a, 0x1a, 0x12, 0x13, 0x3c, 0x16, 0x1e, 0x10, 0x38, 0x18, 0x14, 0x11, 0x12, 0x11, 0x1c, 0x10, 0x11, 0x10, 0x10, 0x11, 0x18, 0x18, 0x14, 0x34, 0x3f, 0x3f, 0x3e, 0x3f, 0x3f, 0x37, 0x3b, 0x1f, 0x3a, 0x17, 0x17, 0x1a, 0x1e, 0x3e, 0x16, 0x3b, 0x3e, 0x3c, 0x3c, 0x33, 0x37, 0x3e, 0x1f, 0x36, 0x3b, 0x1e, 0x3e, 0x1e, 0x3c, 0x37]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x151515101010, 0x191919101010, 0x1b1b1b101010]
def goalM : Nat := goal_625 &&& dom_625
def NN : Nat → Nat
  | 3 => 2
  | 4 => 19
  | 5 => 135
  | 6 => 281
  | 7 => 111
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaedef9dc37f89e43
  | 4, 0 => 0xef4d3415d514d320c30530dac053ef11ba5879198300801782150762819e7cd67fc450397a8d18e25cf0fcd2532efe904bfb2eb949e6e8d144941af5388dba103281cc6106505c2102001968
  | 5, 0 => 0x6775313b646390de60ff4d2f5f0aa6165ca553515bf38e155bb5686959c8ac44593cd0db57d4052b56d675e655834e02556ac6d752062ff0504c16ab4e01ff434877a3fc4863196444767e5b429544294176cc2c40517dcd3f06ade33ea8a9203b8f039e3a45799139aee0d5385b931034076c0a32affa9b328dbdd53114b6ee2e01edf92c8206b82bc0d269291baf4b28edfc5928a34ac924d651092321038b22d2e12c2189b9a9215932f71fde50b71f313c3f1ce085161c38f48f1a5318be176ebfeb151e08c214d9e404139cb5e712c578bf1268963611ff052a10603fbc0eca07750baf48460ae22cf70a977cb409a38938098e4e5003caf47c0353a3be
  | 5, 1 => 0xec2fe54ce9a61bc5e467f9f5e3b28e3be1b04fd2dfbba8b9dd6af190db0465c6da6d0226d9fb13c0d9edd37ed902c60fd8eaf0b5d79979c1d797a2f0d5a9eeedd51e1025d3437bead10edbb2d07ae81dcc42d2c9c83d2deac839215bc73e6660c663ce6cc50c31dec1bc5fd6c0c5c989bd81f1c2bad09e77b98f289eb8fdde32b1c73d47ad50eb56ac71d50caa760c7caa1e3cd7a631a1cea21a908a9c28c2e39a16b68399dbc47d958ae6a7945f34e592ebb3448c6968f288e22ba5850472eb83008017811a404e7ef7b8997ca701707c29958d7924745b772fcd42759dd42474df161974d8dee6718858777161f807700eaa426bba833c6985e3046864b67f
  | 5, 2 => 0xffec388dfcda9830f904034bf4c8ad3af405abadf0826c7aee3fe5fc
  | 6, 0 => 0x2d6d7f6d2cac4b1e2ca5c6032c7a26cf2b489d632a2decca2987025a2942741528a34ac9281280e727b18e3f2606a97a25933c4224dc2f0924c5c6a7243dfa5123da4df22342851921054d5b20ea980820c07781208808032056214520472f6f2030fec1201cb4f42005ea3c1f6aa8901f0e59ce1e280ddb1bd756b21b80061f1b0167021ab52522198de17f185a38a01832fe9217ed413817ecd1a815f3ddab159c1a7f14882e9c139a395512c7d448121f6bfd121efc6d1150300e10661607101533620f7b40d40d60a8c80a4c9ac60a2b78d90a0421c607950bc106d3b4b706a5867d05afaf3705a629bf04d8b42403ed3b6f01cfd45100bf1b9f006227ba
  | 6, 1 => 0x67614d326561ff5f621d4b2d61ff0fb160c5fb065ff61ecb5ee39fef5dc81bdc5d29e7245ad708a359bae29858bf7de057c1ee9b57b9016e570ecdec56b2b9265670993452b2d7b952091b09508b618f4fea025c4ee372244dd46b634d961fcf4bf989c94b7005ff4b35afe6494e921948bfb864487086e8457f54aa43ba92dc42cf1a2742c4468c40d7aa8b4080cd9e40774826404333c83ff2fcbf3f57bb133dfe8daf3ddbf4713da245963b52930a3b3bff893b26f3d63afab88e3a75c55d3a0b34313977c71039470bc538ba4f9d381c1ae537b740ce37a1b51736fab599365c80e13564334134db93ae3478ba8c343d5ef632be79202f7daf4e2e70468b
  | 6, 2 => 0xa7f24826a10723e8a0b021f6a01bab339c648c5c9bc657a49a21cd8b98b5d90c982747ba93f27d6193d72bf993c6de2d92cb68f5928a1fd591b6e57890cb6cc390419f6e902c43778d3e16ef8c40d0858b603a8e886e05ea883be19b86c2cf518697527c8660b1da86572c62851a988384ee751b849e3e12840ffab184067539834ebc6583231d3180895727805db7f380342f447fe3314e7c43f63f7b23320379a864ab79a7f51b799d57687975d432781b45f77717489d76c7f83272fa676172e4652972de567272d1ea5b7273d12c70fa22f7709f4f47703f30f46f54cc496f33a0386f0801046e3945706dd9ea096d3920336aee6bda6a715bb967d4ba6a
  | 6, 3 => 0xe25ace37e2340cbfe22a8747e0a7216edbe72223d980dc16d8ba3b1ad8831ba5d86a0411d7cec265d72bd86fd6ddc4f7d626b7bed6194ce8d4716a40d3b306dbd363da5cd2fa6d6ad1fa5467cf15d9a0cef443a6ccaa8c6ccb9e0ffacb71d4b2caeaa290cabf035cc96e64d5c82ec2cac8253d52c7f99e1ec7f4b6a0c5ba96f3c51ccd55c4f12e21c369dfcac2e13b4dc2d47838c14959a9c10399bdbf41fa1cbe0a4394bc515544bbb98c6bbb575b47b9f1547db90419dfb8fb1ab1b8684371b8145a3db7d5c960b6f0b274b3f70d71b26d6037b24acbefafe1ad9cafba1189af073123adbf43e8ad5d4dc1ad2b2972abf9a006ab0e2751a9ef2767a81f3148
  | 6, 4 => 0xffd85484ff7f1d28ff6ffedfff6f8f4ffe245810fd38df5bfd287c7cfc8a47c4fa94527ffa365461fa131883f27ad598f1df93ecf18f5ce3ed739645ecdf6a53eae8b8d5eade3a2eead7b513eaac15dfe8124fd5e7e6b0a1e75b429ce729d54ae3acb738
  | 7, 0 => 0x887c3f24874c2a8f8742a517871705e3843a351a840e95e67e5f61e17cc23b677c0eaab877b370e7760e1a397383bbf97243191b723993a3718ac7fc712aa9a96e2498e86cdcabad6bd9e48f6730347c670fafeb5eb394915e724f5e57fa46a15744af7f52f493be4ebab4f14e8198844c5b7eb43b94e19e3af6ace639cec39d39a5c85238a2b98337e62e4e377e0c7435c70c633517c66731fbbe3730e73aba2ffbc2052f5c98b9298ec37e276c36dd26f2222f267eb4f725c7a7be211c77761f1386901a53874518d8b9ed18d84a5d16df566016d669331485b20a13ff2dc213d38e8e11d03f7e1066b9890b16f18e07dd2029069b27ec0691a274014da06f
  | 7, 1 => 0xfe13f531f6d4a893ebc9b2e3ebc32dc8eb978e94eb5b9ae6ea660528e1f79c2be1ee16b3e1cbfcf7e1c2777fe007ffcddf73890adf235201de881055dd2ee2f1dcd29ad8da6c54cbceae0490ce98a899cbd61b45cbaa7c11c96ac0fac58c050bc4cd16fcc4c39184c3f61be9c30aa334c27c5fd3c272da5bbef5bc49bab05b61b953bc26aeab9616add829d9ac90fe0aa8ddc0dba69b61dba44aaab29d50051199436dc597a218d193847374937aedfc9117bc2c8a080a5589dc6b21
  | 8, 0 => 0xf7c02148cf84214ec5b88fb1c5af0a39af970ecb8af3830a8ac7e3d66dc8fddb67fb28a03c805a533048116e1d8fb7231b3efffa
  | 9, 0 => 0x6eb47690
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2b556e75aa933
  | 4, 0 => 0x80d14904ad557a94ad556294aab14854ad554a04bb556294acb14864ad556284c3556294ad01f3747cd148c4ad5561a4ad554974ad51a284b7556294ad55cac4
  | 4, 1 => 0xb5556294ad01f134b9556294
  | 5, 0 => 0x80f94a10ab7603e52855ebb52506ac0767cd055ad55a2c52b6603e68a56e3b34506ad6a4f1a295ad55f3052b6603e52856b3b686862d69cf96295a2ecd140ab5a73e68a56b5480b94ad680f949f5
  | 5, 1 => 0x80f5da134b01dae34155db252342ad698f96295c355f3452b01da134156ecc7cd14adda935a295acf9a2914b59f3434356b4c7ca50ad698edc1a580f96290ab7603e58a56b407cb94ad6aaf9a1a5
  | 5, 2 => 0xacf1a291aaeda2918155a1a24342ad676a508c5ad01f1a28b5aad468a56b5480bd4ad6426890d5bb35f3452b05db434156b4068688acc76d0d055aceda1a14b5aabe68a16b4c7684d2d6ab016295
  | 5, 3 => 0xad5202928b00d1424156b3e58a46abe68a46855acfd92924b5a63b527d603b44682ad6aaf96295acf94a11ab55f3452155db834342addaaf9a295acecf9a1ab5aabe52856b3e68a432d6a7014a15
  | 5, 4 => 0x15aaac5295a6345245603e52502add80f94945528490d0ab5a02c5245603452442abd76d0d0d5bb01a2922b5a63b5ca55db452282ad680a5091598ed4a10ab59da942295da134342ad680f14945
  | 5, 5 => 0xad55a2922af5da94235603b64682adc7684d0d5aced49418b58d14243568bb42682ad680f99295ad31d9a28b01f345201603d7668a2da98f9a29576a4f8d0ab6a03e58a56b4c7ca4a2c076d149c5
  | 5, 6 => 0xad01f3052b59da928295d9a28342ad67eed4955b4f9a291ab01e3434156b5480d0d2d680f9c1a5aced92918b6aabe68a56b4076a4f2d67ca4a0d5ad01a290eb5a03552456b557ca4a2d668a488d5
  | 5, 7 => 0xb501f2928b5a63e68696d4068a48aa928486855ad01f2c34b01f3434156ec07cd0d2bb52886855ad05da928b5aaac52996b407c84d2c068a488f5ad0149422b59a292239663b52502ad680f94975
  | 5, 8 => 0x15aa405285602134482ad680f9a285ad31db252b5a83b64a55db4529862d676c8d0d5
  | 6, 0 => 0xad3e03b6869803b52506855ad01da93251ab4c76d14a76b301da94215ab4076d9a1a6015a03c68a56b5580f9a296015aa4068a55db462a4685676d14a61a15ab3b68ad48d676d15a91a15ab4076a4f856ad31db45285a03b68a53856
  | 6, 1 => 0xad3603b5259ab4076b94856ad2a03b4269805680f94a15acfddb464a5a44076d14856b101db43415804076e0d055bb6203b6869805680ecf9a5bb01da94215a1c076d14856ad2203b5285ac5680ed09a6bf5a03b5285a03b68a94856
  | 6, 2 => 0x80ed5a92815aec076a53146ad35db4529dab3b68a46816ad3603b527dab4076d148a6aceda291a0dab4a80eda1a680eda1a3015805680f96295aceda1a1a159db452342836ad3203b528580407cd14855017603e68a56b4b80ed4946
  | 6, 3 => 0x15a03b5c69405676c948d5aced49a2835ad5676a4a0d6aceda293a35ab4480ed4a16ad31db45229a24076a508560101da13415405698f9a295ad0603b68a5a03b74d1485680ed4a62815a64076d14856ad01dab5251aed698eda296
  | 6, 4 => 0xbb35db45215ab4076d148b6015a63b686966c076b94856bb5a6bb5ca59db452846856ad01f344c69a03b68a44856bb59db45225ab4076a51a169b01da94215a03b528d0856bb5a6bb5285ab4076a508b6ad31da94c51a03b68682846
  | 6, 5 => 0x80eda294815ab4076c94a66ad01da92805a03b68c5480680eda294c01ab4076a4a036ad01d9a2815a03b52502836c15a03b5251ac5680edc296bb5a03b3451ab407cd149a6ad2203b3451ad5680f9a296b531db45299ac5680eda196
  | 6, 6 => 0xbb5a53b5285acd676d148d60101da93e156c5680ed4a16b55a03b5255ab407cd14916ad1e03b6869a7c076d14856b359da94235ad4076d0d056ad01da93a51805676d148c5b559db25235ab4076d9a296ad3663b68a5ab4076d14a46
  | 6, 7 => 0xaced4a62835ad5676d148c6ad01da94e51ab3b6868c0d6ad1603b686980567cd148d5ad3603b3451a54076d14856bb5a53b68a5ab4076d0d006b159db434358056aaf9a2950159db834356b3b528468569501da94215ad4076d149d6
  | 6, 8 => 0xbb5a6bb689dad3b68a530d6bb01f345299805676d148a5015a63b5285603b70a4d05600eda1a1a156b407ca53216ad01da93e69ad5680ed49f6ad3e6bb68a5ab4076e131a680eda1a3215804076b948550159da134356b3b74d148d6
  | 6, 9 => 0x80ed4a13415ad4076a50856ad01da64269ad5680ed32168901db45211805680f94945ad2e03b6869aec076a4a056ad2203b5251ac5680ecd146015a0bb68a56b4c76d16a96015a03452456b407cb14a660131db452156b4076a50826
  | 6, 10 => 0xad31db44c6980407668a055b559db43435ab4780eda296016a03e68a540567eed9295b559fbb5251abd680eda1a6ad3203b5251a03b68c4d05680eda263415af5680eda1a680eda2b520da03b68acd056bb01db46269aec076d131a6
  | 6, 11 => 0xed4a11a156b4076d0d03680eda1a0a05a03b686828369b01da92815aed69aed49460101da944156b4076a4a096b159db45235ab4c76d149a60159da93e356d5698eda296b501da94c51ab4076a50806ad1203b5251a24076a4a056
  | 6, 12 => 0xb15a03b5251ab4b80ed7296acf9a294c35ab4b80ed4a16acedc293435acc076a53216ad01f3458a5ab557cd14a66aceda1a32359db452342846015a03b64696d5680ecd146ad01db43a69a03b6874d056ad01da94c7dab407cd14a16
  | 6, 13 => 0xaced4a13435ad5676a508d6bb5a03b7069ab4076d139a6ad01dae5299ab4076d14a56ad2203b7069ab3b5250685680ed4a64215a03b56a50856bb01da94c85ab4980ed4a16ad1a03b6869acc076d14a66ad35db45201a03b6884d056
  | 6, 14 => 0xb35a03b6869ab4076d149b60159d9a28356b4068a53116ad01d9a3251acd680ed09a6bb5a03e68a5aecc76d14a6676d149a1a15ad3b68a46856aceda294c29ab3b68c4d0d6aceda263435ad5676d130d6ad31da94c85ab4076e0d056
  | 6, 15 => 0xb501f345299aecd76d18a96bb35db45299805680f9a1a5bb01db43415a44076d0d056ad01da9420d805698ed4945ad01da13415a03b52842836bb365bb68a5ab407ca53146ad3203e68a5aed680ed09a6ad526c068a5ab4880ed09a6
  | 6, 16 => 0xaceda213435ab4076a4a006ad1203b6869a24076d148368901db43415ab3b68a4c8d6ad3603e68a5ab4076d148860101db25215603b5268a056b501da92815ab407698d146b55a03b4c51ab4c80eda1a6bb01db45275ab4076a509d6
  | 6, 17 => 0x2b3b529908d6bb5a03b527dab4880edc296b15a03b7069ab4280eda2968501db45215a6c076d0d056bb5a6bb6869ab4076a53a16
  | 7, 0 => 0x2b407cd14a80bb01db4521580569101db452c02c5680eda1a60002b4076e0d280ad01da94215805dad01da942d5a03b68a509a7b55a03b68a50b80b35a03b68a58000aced4941aa02cd680ed4a16016ab4076c94b00aceda315235805676d14a61ac02b4076d14a76
  | 7, 1 => 0x15a6c076b94b00aceda294235805680eda2912d76b4076d149a7015a6c076a50b569101db45269c05a80eda294cc02b4480eda296011203b68a42b000101db434154000ad01da134a02d567eeda296015a03b74d14b00ad01da94c5180569901db452c02b4076d0d186
  | 7, 2 => 0x15a03b6868cb0080eda290a118000ad01dae52b76b4076d19a97000203b52842a80ad2a03b68a5805676d148d0ac02b4a80ed4a160162b4076d14b00015a03b527d6b4076d14a642e02b4f80eda296016ab4076d0d3009b01db45215805dad35db452d5a03b68a4d057
  | 7, 3 => 0xad365c076d14b80ad01db46269805680eda2634c02d5680eda266015a03b5284d300b55a03b5285805680ed4940ad5a64076d14a670176b4076a4a300015a63b68a5405680f9a294cd62b4076d149a7bb5a03b68c54bddad01db45299c05680edc2934c0005676d0d0d5
  | 7, 4 => 0x15a5c076d14b00ad01db44269800076d148d0ab76b4076d14a77015a03b68a4cb000159da942356b4076d14a10af76b4076d14a17015a6c076a4a300ad01db45201ad5680eda3252f5a6c076d18a97ad3603b68a53380015a03b3451404076d149a0ac02d4076d14856
  | 7, 5 => 0x182b4076d14b00bb5a03b686980569101db434c02b4c76d14a66000203b52502a80aceda293435805aaceda291ad5a6c076d17297ad3603b68a50b8080eda315215804076d14a60ac02b4076d15a960101db456a42b00bb01db462a5805d80eda294cc02b4076a53216
  | 7, 6 => 0xad3603b6869804076d14a10ac0005680ed9295015a03b5268a300b55a03b5251ab4d80eda290ae02b4076d149d6ad01db462a4d3d680eda294c69ed5680eda3152f6ab4076d14a67015a03b68a40b00ad01db4520d805680eda1a0ac0203b68a42836
  | 8, 0 => 0x2b4076d14a16015a03b52516b4076d18a96ad01db45299805676d148d5ad01db45269ad5680eda2960101db45215405680ed4a15ad3603b68a5805680eda1a5ad01db45215aed680eda296
  | 9, 0 => 0x5680eda295
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x505000000000000050000000f00000000ff000000ff000000ff000000aa000000770000007700000055000000ff000000550000005500000033000000ff0000000500000f0f000000050000000f000000000000ffff000000000000cccc000000000000aaaa0000000000007777000000000000555500000000000000ff0000
  | 1 => 0x7777000077770000777700002222000055550000ffff000055550000aaaa00005555000055ff0000555500005555000055550000000000004444000044440000373700003f3f0000337700003377000033330000777700003333000033330000222200002a2a00000f0f00000f0f0000050500000f0f0000050500000a0a0000
  | 2 => 0xccc80000c0c00000cc880000cc880000cc880000cc000000c8c80000c0c00000aaaa0000ffff0000aaaa0000eeee0000aaaa0000aaaa0000aaaa0000aaa00000aaaa0000aa000000aaaa000000000000aa880000aa000000aa000000aaaa000088880000ffff000088880000cccc000088880000888800008888000080800000
  | 3 => 0xff000000aa000000fafa0000f0f00000f0f00000ffff0000f0f00000f5f50000f0f00000f0f00000eeee0000aaaa0000eaea0000eaea0000dddd0000dddd0000dddd0000d5d50000dddd000055550000cdcd0000cfcf0000cccc0000cccc0000cccc0000cc000000cccc000088880000cccc000000000000ccc80000ccc00000
  | 4 => 0xffcc0000ff000000ffc80000ffc00000ffaa0000ffaa0000ffaa0000ff000000ffaa000000000000ff880000ff880000ff88000000000000ff550000ff550000ff550000ff000000ff55000000000000ff440000ff440000ff000000ffff0000ff000000ffcc0000ff000000ffaa0000ff000000ff550000ff000000ff000000
  | 5 => 0xffff0000ff880000ffff0000ff550000ffff0000ff000000ffff0000f0f00000ffff0000c0c00000ffff0000aaaa0000ffff000088880000ffff000055550000ffff000044440000ffff000000000000fffa0000fff00000fffa0000f0f00000fff80000f0f00000fff00000fff50000fff00000fff00000fff00000faf00000
  | 6 => 0xffff0000fff00000ffff0000ffaa0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x80929981000940a8802112c3801320b20f010040c49082020582200449c01405b0b6df83212b4cb9f0751fdbb03768f5b0b6df83212b4cb9f0751fdbb03768f5b0b6df83212b4cb9f0751fdbb03768f0a0969b8100294ca8902513cb903328b080929981000940a8802112c3801320b530365f0221230c9970551dda303468628f9399c1c499c2aa85a332c7c9d334b080929981000940a8802112c3801320ba6f450258ccb48e42158e212c5de01d000c00000044900200040200040180140a6f450258ccb48e42158e212c5de01d0a6345025888248c42118c21285c600900000000000000000000000000000000002004020000200c00100401081020080
  | 1 => 0xff3ffffffbb6ffdfffbfdfffbfe7febfff3ffffffbb6ffdfffbfdfffbfe7febfaefd79bd9ccbdceea95af33efddf33dbaefd79bd9ccbdceea95af33efddf33db0a0969b8100294ca8902513cb903328b080929981000940a8802112c3801320b080929981000940a8802112c3801320b08080808100084020802002018003009ffffffffffffffffffffffffffffffffff3ffffffbb6ffdfffbfdfffbfe7febff737f7f7ebb67bddf7bddfdfa7e7ceb6f737f7f7ebb67bddf7bddfdfa7e7ceb6f7f6d667efff6bf577fdeed3c7fecdf468f9bfdc5e69bf2bb85a3fec7cbd7f4b28f9399c1c499c2aa85a332c7c9d334b28f9399c1c499c2aa85a332c7c9d334b
  | 2 => 0xc0000004490020004020004018014000c0000004490020004020004018014000000000000000000000000000000000f7f6d667efff6bf577fdeed3c7fecdf4f7f6d667efff6bf577fdeed3c7fecdf4f7f6d667efff6bf577fdeed3c7fecdf4f7f6d667efff6bf577fdeed3c7fecdf4f5f69647effd6b3576fdaec346fccd74510286426334231156a50cc10220cc24a4f49207cded4b3460f8ae0244fc8970a6f4d227cdef4bf461f8ee12c5fe89f0a6f450258ccb48e42158e212c5de01d000c0000004490020004020004018014000c0000004490020004020004018014000000000000000000000000000000000
  | 3 => 0xa4f49207cded4b3460f8ae0244fc8970d706c663e3b663d557a5ccd38362ccb4b7f65027addf48f467fde213c7de81f497064023a19640d447a5c013834280b497064023a19640d447a5c013834280b4fffede6fffffeff77fffeef3dffefdfdf7f6d667efff6bf577fdeed3c7fecdf408c929981449942a8842312c7819334b080929981000940a8802112c3801320b080929981000940a8802112c3801320b28f9399c1c499c2aa85a332c7c9d334b08c8080814498422084220205818314908c8080814498422084220205818314908c808081449842208422020581831490808080810008402080200201800300900c00000044900200040200040180140
  | 4 => 0xacfc9a0fddedcf3668faae225cfcb979a4f49207cded4b3460f8ae0244fc8970f7f6d667efff6bf577fdeed3c7fecdf4f5f69647effd6b3576fdaec346fccd74510286426334231156a50cc10220cc24a4f49207cded4b3460f8ae0244fc8970000082024124031040a00c0000208820acfdbb9fddeddf3ee8fabf2e7cfdbb7bacfdbb9fddeddf3ee8fabf2e7cfdbb7b0809ab9a5124971ac8a21d2c3821ba2bacfc9a0fddedcf3668faae225cfcb979a6f4d227cdef4bf461f8ee12c5fe89f0a4f49207cded4b3460f8ae0244fc8970a6f4d227cdef4bf461f8ee12c5fe89f0a4f49207cded4b3460f8ae0244fc8970a4f49207cded4b3460f8ae0244fc8970
  | 5 => 0xfdffbfdffffdff3ffeffbfef7efdff7ffdffbfdffffdff3ffeffbfef7efdff7ffdffbfdffffdff3ffeffbfef7efdff7fdf0feffbf3b6f7dfdfa7ddffbb63febf590bafda7334b71bdea71ded3a21fe2fffffffffffffffffffffffffffffffff59cbafda777db73bdee73ded7a39ff6f590bafda7334b71bdea71ded3a21fe2f590bafda7334b71bdea71ded3a21fe2f590bafda7334b71bdea71ded3a21fe2ff7f6d667efff6bf577fdeed3c7fecdf4d706c663e3b663d557a5ccd38362ccb49706c223e1b643d447a5cc13836288b4b7f6d227edff4bf467fdee13c7fe89f4b7f6d227edff4bf467fdee13c7fe89f4b7f6d227edff4bf467fdee13c7fe89f4
  | 6 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x40000040021280008002020120000002400c00c0c21a800080020341200826118833ef2b24e17d37194138b648f8260188224a0224616d37194128a448f020100033ef2900a1300510003836003020118033ef2b04e17525100038b6083020100031a52900a1300410003012003000118033ef2b04e15525000038b608200002000feea3c4080121000009f6000000000003ee2304000121000008b600029017a01fffbbcccc55a920081df619029017a000041bc44455282008018219001001a0024a0204444521200808a419028016001fffb9c888108900001d7600028016001db5b9c888108800001552000000118013ef2b04c05521000018b6080
  | 1 => 0x7a9de413ffffddbbbb0cd92823f7f203529c841224a441333a04592822a2d2037b9dfe13fffffdffff5edb28a3fff393539c9e1224a461777e565b28a2aad3937a9dfc13fffffdffbf5ed92823fff2837a9de413db5fddbbbb0cc9282375b203529c8412000441333a044928222092033a85e41000419c30030089202010300140182403fffe7debb81e580823fff20242190003fffed18bbb0c510803e7e20368196003ffffdd8bb90cd00803f7e20240180003ffbe418bb80c500803e7c2020000000024a0204000121000008a400004222500feee3e61a83338442cbf7e4800002400feee3c61a812180020bf72000000040024a420612812180020aa5200
  | 2 => 0xbfe7dffc0001823447e1aff7fc001dfdbde6fffc00012e7444f3aef7fc181dfcbde6e7fc00010e3040a1aef7fc101d7cbfe7dbfc0001821447e1a7f7dc000dfdad637bedfffbbeccc5fbb6d7dddf6dfcad637bec24e1be4445f3b6d7dc9a6dfc85621bec24a0224444f336d7dc8a4dfc85621bec0000020444e126d7dc000dfc856203ec0000020040a126d7dc000d7c846201ec0000020000a124d75c000c6c856203ec0000020040a126d7dc000d7c05021b6c24a0204444721643cc8a49f0ad637bedfffbbeccc5fbb6d7dddf6dfcad637bec0041be4445f3a6d7dc182dfc85621bec0000224444f326d7dc080dfc85621bec0000020444e126d7dc000dfc
  | 3 => 0x559e877c0004413168240e6bec209b70ffffdbff0111c39e57ede7ffdf408dfffbddfafffffbfdded7ded7bbd3dfe1b7fbddfaffdb5bdd9ed7ccc7bbd355a1b7fbdddaff0111c19e57ccc7bbd34081b797e69ffc24a0227446f33ff7fc8a5dfdbfe7dbfc24a1a25447f3b7f7dc8a4dfdffffffffdb5fffffffffefffff7dbfffffffffffdb5fdfbfffedefffff75bffffeffe5ffdb5fdfbbbbadedff7f75be6fbfe7fffcfeefbe75eff3bff7fcbf7ffdbfe7fffc0041be7447f3aff7fc183dfdbfe6e7fc00010e3042a1aff7fc101d7d97e69ffc0000227446f32ff7fc081dfd96e685fc0000023002a12df77c001c6dbfe7fffc00018e3447e1aff7fc101dfd
  | 4 => 0xfffee7fcc10d4fb1eaadaffffc749f7dfffffffcc10dcfb5efedaffffc749ffdfdfefffce5ad6ff5ecffbefffcfedffcfdfee7fcc10d4fb1e8adaefffc749f7cd4fe85fc0004433128a52cff7c209e6cfdfefffcc10d6ff5ecffaefffc7c9ffcd4fe85fc0004433128a52cff7c209e6c7f9fe77fdb5fddbbfb2ccf6bef75bb737f9ee77ec10d4db3fa2ccf6bee749b73569e857e000441333a244d6b6e209a637f9fe77cc14dddb1eb2c8f6bec74bb717d9fff7dfffffdfded7e9e6bedfffbf07d9fff7cc14dfdf5ed7e8e6bec7cbbf07d9eff7ce5ad6df5ec7e9e6becfedbf07d9fe77ddb5fddb9e92c8e6bed75bb707d9ee77cc10d4db1e82c8e6bec749b70
  | 5 => 0xfffefffec10d6ff7feffeffffe7c9fffffffe7ffdb5fdfbbfbadefffff75bf7ffffee7fec10d4fb3faadeffffe749f7fffffdfff0115c3bf7fedefffff609fffffffdffe0005c3377fe5effffe209fffd7fe9ffe24a463777ef77ffffeaadfffd7fe9ffe000463777ef76ffffe289ffffeffe5ffdb5fdfbbbbadedff7f75be6ffeffe5fe0045df333ba5edff7e30be6fd6fe85fe000443333aa56dff7e209e6fffffffffc11dcfbfffedefffff749fffffffdfff0115c3bf7fedefffff609fffffffdfff0115c3bf7fedefffff609fffffdfffffdb5fddbfffeccffbff75bbf7ffdfffffc11dcdbfffeccffbff749bf7ffdfdfff0115c1bf7feccffbff609bf7
  | 6 => 0xffffffffc11dcfbfffedefffff749ffffffefffee5ad6ff7fefffffffefedfff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2082800000104100000008206000000210500000010820000000840c00000042040000002101000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x68820000003440c000001a204000000c10500000060820000003040c0000018204000000a10300000050810000002840400000122060000009102000000308280000018410000000c2060000005105
  | 2 => 0x468808000014441400000a020a000004d10500000268800000013041000000982060000012105000000888280000040414000001c20a000000e104000000708180000038408000001c202000000d105
  | 3 => 0x14011018000a008808000480c406000240420300012011018000600881400030044080001802203000080110280004008810000200440600000d110500000680828000023441c000011a206000008d102
  | 4 => 0x1c011010000d03880c0006818406000340a2030001a031018000d0108140006808406000340220300018071018000c02880c000600c406000300420300018011028000c00880c000500c4060002804203
  | 5 => 0x20469010001003880c000800c40800040022050001c051018000e028808000701240600038062050001c031020000e01880c000700840a00038042040001c021018000e00881400070044080003802203
  | 6 => 0x280710280014018814000911a406000480e20500024069018001203080c000901240600048062050002402102800120108100009008406000480220500022261018001103880c000880840a000408d203
  | 7 => 0xa0061018005002480c0028004406001300e20300098051018004c00880c000b02240a00058102050002c0210280015340814000a82440a000540e205000286890280014144814000a09a40a0005012205
  | 8 => 0x11a031018008d01080c00468044060015412205000aa0110280054344814002a02440a0015011205000a8069028005400881400288184040014402204000a2011018005003880c002801a408001400d203
  | 9 => 0x1a004901800d000880c004a82040a002444c2030012207101800910308100048818406002440c20200122021018009100880c004801a406002400d2020011a261018008d03880c00468184060023409203
  | 10 => 0x2280690280114014814008a00840a0045002205001aa09102800d5040814006a80840a0035402205001a809102800d400881400688a040a0034410205001a204901800d101081000688084060034402203
  | 11 => 0xd0080918286804038c14300302460a180180e3050c00c0118285891030c0c2c2801a606160100e3030b0080518185091030c0c008a81c40a004540c2050022a0210280115008814008a09a40a004500e205
  | 12 => 0x2c022011829600d048c14b00680460a550080e3032a8040518195091030c0ca80881c606540340e3032a01a051819500d008c0ca80481c60654024023030d1aa08182868d4044c14342a02260a1a1500d305
  | 13 => 0x6c82003182b6410010c15b20800460ad8044043054c82068982a5412034c0d2a0601c60695030063034a81802181a540c008c0d280680c60659008123052c8040718296015048c14b00882460a580440e305
  | 14 => 0x1590400e305ac82005182d6011038c16b00881460b5804406305ac01a03182c64d4008c162a03004607140340a3036ca2802182b6495040c15b20b02260ad904012305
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 98 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 2 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 98 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 98 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 98 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 98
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
  | 4 => 10
  | 5 => 259
  | 6 => 1290
  | 7 => 393
  | 8 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc1fc0276bb42b486b9889b419bec7f31838f9d5478068c0b76cc02b922cbad340da1404305472dbd
  | 5, 0 => 0x3b30f24639561a6839470bc5351ec0b533d6951632eb1c6131b7afc2317f91722f5c98b92dbc0f332dba91062d6d7f6d2d4a801c2cac4b1e2bf93c022a5bd3bb298ec37e28ce94e528048d952727083226d4938226406870250d946c20dad79920d131c920abd2311f6142201f1386901ebab1b31d85df801bd756b21b5280db18f6961f18ed4bca1887cc681801d31516df566015f3ddab14f97252145645c11399134c1066b9890ec91e1d0df6effe0dcd7e830d7e592c0d0b77490930189e08cb492f087576e107b8c0ec06a9930c05ba0dc805aacb82051bd910049f7ba703b402f203b284c50369569f02a736d701a4ccd400e3988500dbbdd10053c77a
  | 5, 1 => 0x71c2bbbe71465107712aa9a970fa22f7704d0f0a702414e47010394d6fc7dc716f389c2f6ebcefa06eb476906ea8769b6e591af26e5017a86d7230306cb0fbe16bd9e48f6b3cfba06b3b7d736aee6bda6a715bb969f408be681731aa680e796067dcc028670fafeb66b3117364557fef61c8df106058ab43602165b75e4ab5d95cb9eeed59cfe40558bf7de0585ee96357c1ee9b576d05945767be3956c78342566e3837554bbb82550bd338548cdf5f546042cd52f493be5292079552091b094dd4a4cf4d35833f4cf3d56c4c4a0a8a4b4e6af04aff45994a01a0c8494e921947881eb846ab1e9346aa374045e5f76f458095b54531705e3f25b9413d247b33
  | 5, 2 => 0xad5d4dc1ad2954c2ad098e63acba690cabd10415aaaa4b3ea93227b4a8ddc0dba87824f1a774f52ba6fc6ad6a6e4c52ea36c90fea263629aa222d0bfa1a71ff0a01244c39ffacf8e9f8070bb9f1c4e459e131fe19d47968d9b0d46409a21cd8b98c42ea3983c492797c69f5e9750d072962e53bd95a1de789542db089533e86493d72bf992dd3a219117bc2c8f6b236c8f47692f8dff745d8d3973c5897bfcc0895342dc88a413f787828d35850dca7284a6ec9e84525c918366e3dc82c07be981949b287ffb06a87e91ba5a7c4f94237c269b627b22fcec799d5768794bbc8878b1deb377b370e7777faa8b76c7f83274b92d5172f23a7b72e409787273d12c
  | 5, 3 => 0xf69d5ad6f5b1e221f56a2ff4f55215d9f03cdd5eefe40ce6ef98e6c5ef976898ef420509ed82da8aed61fe84ed06de2aec38ab4debc9b2e3eade3a2eea2b2b12e8bf7c03e70bc75ce5f166f3e465b19be0a05685de7ea9e5ddc739a9dd933130dbefde7bd986df0bd8831ba5d3dbdcbcd07969f0ce98a899cc00ebc0cbff6d93cb8060cac94f1ff8c928a69fc8a0b048c872b6adc7770193c68b88dec5593996c4d6c083c48e8cd9c48e72a1c47a82ecc349181cc2d2db0dc1fc0276bfe7e211bf158795bc81e0e7bbb7d997b9a2082bb830f5b4b81ff6bab5cfc358b4e44aa3b27881efb195ed61b163992eb0fed3bab076878bb0236defaec8e622aeab9616
  | 5, 4 => 0xff2a18c5fe6d95bbfc8a0a35
  | 6, 0 => 0x981ef30097a2c7109697bba0936361f08e6859708e49314089dc1c20887394d0808bf5d0804b34807dd202907b3bc680729754807103d9b070d156a06f1a77406c0114206aac06b066379ef06608c5e0634f17f06330b9e060b61960603bd9805e366b505d85a4b05d6257205c43f1105516abb0527ff18051e8821051cd202049f7ba7049dfd7a047fec1304330f6c042c42360426fc1503faccac03e43a560396b9ff0393e620037f501603734adb035ef80e035572960353b0e2033afffc02cfec8702c6bfa4027ee15701d644ec018c1671017d670c01721186016161c9014da06f013f402f00c3705000b9ead800945a7f008e4ba40079a60600322394
  | 6, 1 => 0x1831806518097dfe179d969a1786a72d1734065416df566016d6693316c74ad2167fecae15e4eb071567854215587349151c9b3414ccfd7d14620dce13d1b2b11370ed46136663de13552f7b12bab38611f85d2611cfc15f117fbff4115c8faf111ef31610e4c6c9109fa95f10337a610ff0b98a0fef840f0fcc2f050fc862ec0fb64fd20fa829f60f2dfa4d0effd6240edef09b0eb2b5530e615b3d0e0f00220e0a55a20de2c3380ddd15b90dc9ac0b0da8bfde0d56f3640d1cc7df0d19da4e0cda06ea0c2e61990c1d7bb50bdacc080baf2cd40b8eba740b46c2880b16f18e0b07231d0aa1e3f80a8f01ed0a6d50e20a6bd2b50a65a52609fe59ca09c3c73a
  | 6, 2 => 0x23d87b6723bb58ea23b9dabd23ad84c3239c24a1234c0a912341443c2313442622c20c0e22b8e5eb224a00eb2239b17321af434221a2897820dcb4d420b2e8ed20b16ac02092cc1b2081f5a1203b25042038d43f200cb0901ff13c1f1fb22a751f7839cd1f3ee0801f2802c41ed901cc1ebc93611e5367cb1e4cef9f1e117b2c1dd11aac1db533131d8fb7231d4f3de11d3393b41cf18be01ce2d6b11cd74b9b1c63c52c1c350c631b4eed061b4993ae1b3efffa1b355a7d1b30c3951aee99961ab420661aa544a71a71058e1a6329861a3cab2c1a2366e41a1ded6d195a2d891946413118ed4bca18ecb61b18d8b9ed18d84a5d18d17f741885929018646df9
  | 6, 3 => 0x30e73aba30d4eee2305494bd3048116e303630ea30288974301f9f962ffbc2052f9d58722f8928ee2f62c81f2f5d8d4d2f5bbf402eff23ba2e7214982e657b712dfe27ee2d4ca1492d4bf5242d0ea2aa2cfafb372c3194082bce63a62bc7de8b2b9c3f572b7bfce62b6810802b4df4dd2b4270472b0719a72ad23ee82a6ab5eb2a627c2829fd024d29e6c633299b46cd2994f2e4298ec37e2987b8b528471f3c277d187d272be12526fd0f5f2698319d268eb17a2680be28267f3ffb26159d5e260843cb25f34c6525c7a7be25af0d4f259cc1ba252594af24f95cce24b1d6f2248ab435248a689c2475c35c24379a99242f2d12241ac4da240bfb6523f87cdd
  | 6, 4 => 0x3d6d61aa3d6137eb3d2246693d13232e3ca03bf03c81e8f53c805a533c3303453c1d81313bf3a5943bea201c3bb4c33b3b46fd523b32087c3aee172e3aea22d83ad768f23a5c61673a41931d39a5c852393b35033923eadd391478fb38a8f5ef389066d9386d020a3845612b37e9739337e1ec3337ac99bd377615e33704d3353703953036b1244e369d9cdb36823cc1364276de3610e42a35f65eaf35c70c6335c5ab993586fe9a355a6535355829f7350b9c4d34bb3be93492014c3427a122341bcc2634155d433407456333f63ad433d695163319ca5f32f8297032f2c3a632ede67032eae1f832cb01e732a99cc5323d9a4a321d8462312ce05e312ab113
  | 6, 5 => 0x49b839f749b327aa4950868d490e491a483431bf480fee5a47e1d0ec47c84a94474ab57b4702db9d46f6100846e80f05469fd8af469653374642e03745c2156345a230c44561f710453e2403452d8e3d44ccf18044912a084477c6b84444bf6d444215884430a4334419f0a6439bea6c438937244384aa054364adb9432f72b942f3b1bf42cdcc0442bffdc94297389d425be64f424072df423038aa4200d88041eb62d041525132413324c6412101b24117a66c4113f91440f384ce40bbec6940b0ca11401131f63fdd38cd3f9c97323f01537c3ef68d6c3eec09153ec6ef433ec354cd3e6ad2f83e445cbd3e3ad7453e18a5f43deff8a73ddead9f3d95ad64
  | 6, 6 => 0x57fa46a157bf07ef57a453515759b0ec5744af7f56f1f7b256e8155156e4072356db19f656a628b2569586d65674a4b7566e3837565936ca5649e09956067efd55684a4555525b4b554bbb8254bbddda548a62cd546042cd5451502954087fa153e39a8c53c4d86b53c172815393d18c52f493be52a16b4e5296af4852018b5151f5eacc51d4f041518460c2512b40db511a401650709c9f506b6a4c5045f81f4fcdab5d4f79590f4f3ed3ad4e7b9d144e04036b4dfc72894d97ee7f4d94fd524d35833f4cce62bc4c89afd24c39e3a54c33e6c74beabe4e4bc03d084b929ac54b863f704b6c6aa24b483d614b1ba2514b1513824a9ac6bb4a81dcdf4a816456
  | 6, 7 => 0x63d0f28e639f27c26372a2b1631c853c62e579d9625ce2b8625b648b62535d406251df1362500691621dfc4961bf4d0f61b0197f615967d4613283946121283960f613b460b8b84a60b5b44f609430935f88dc985f739f0e5f57c82e5f302faf5f1837535efca7405ef321c85e9d63e35e969ec95e724f5e5e5da1415e43796a5e3f57bc5e13b8885e07d04f5d1d3c205cff41775cbfcced5c5f6d225bd902905bcddc0c5ba54e9a5b8377f65b79f27e5b4e534a5b361f805afa8b3e5ad0b3a15a441f445a0f12895a0649df59bb5228597f458e595f710b58eacecb58dd6ab058dcfb2058cf8ea858af38bc589a97c2587182815845e34d58350cd357ff5616
  | 6, 8 => 0x708c530c7076d9db704bee54702414e46fedb7126fd3f0ab6f93ef506f2016e56eb476906e2498e86df8f9b46de9850c6de36f816dc8fddb6dc824626db71d576d7abb2c6d3a15cc6c7db2be6c719d086c6e531b6c2874556c26f6286bd9e48f6bcb133d6bc8040b6b945b656b6957bd6b29f64a6b1f8c0d6b1606956a93fbe96a8bf4846a2d6bda69a8833469937441694b296d68d8cdcf68c838dd684d50eb6848144d67fb28a067e9481c677edaf26770e7a0676b4af8676ad2aa670ed67266f6d2f266aa3ff9668365ba667a4e2366235dbd66155adb65e8d5ca65cc5881654f09936540f8a4653a7389650ed45564921e6663fa645363dd4ae963daadf9
  | 6, 9 => 0x7c7779d97c3945f07c0212867bcd9d0d7b8eab8b7b39a8967b009b4c7afb5da97ae289eb7ac4e6307aa332d67a940f9b7a88608d7a8010567a21285d79b3b55179aa791579640e7a7958ba0d790861a87905b23c78e894fe78c8c68978a76a46787bd35a7858555f77eadf1177e4063977b370e7778b3af27737488976fbe3a476a9a49e76a73bd0763d0ba976179fb1760e1a3975cbbd267522a18474d55d9b74c63a60746e129674535322743a25097398bd6673924c42736d1e327367da6d7317b3227307eb0772e9db0872a2ffd2729fea3c7281c2657253da7b723b4edd7222a5ad71fe625371c9d2f5718ac7fc7187527870ebeb7d70de5a4070b35526
  | 6, 10 => 0x886c87bd883a636e8818f109880bbd3f87ed51d587c1cced8742a517873bda2e8728faf18720448a865f3af886458c0f862b8d2e8589b6c78575c712855e1793855a135a8524fe5b848e374f84729ede8462bd52843a351a840e95e683cee97083be051183abf49e83a16b368385fdb28380ef2a82ff93f982e5b75c82e2e37d82d28c5c823d191482141b4481ec83a481ec22348194f54d817d4fb1815465ea81010aef80e3263780c84b7180b05f268092dc9f80183669800e8b3e7ffe84497fb883767f81db1f7f0d14907f04cdca7ed7e4bd7e96626a7e5f61e17e34d6a37e069a6a7d8b77e77d81f2007d586e377d150e427cf07df07cac52d47c9a36bd
  | 6, 11 => 0x94e75834949c4e7d9464744f9462f6229458d5ae940baadb93cacd0693b0d5c893656127932d09b0932842fc9303dca092f9448192d6ed8b92a95fc992901255924fffae924f901e922dd7a391eb74d6911deb92910438d79061489290569c21904daef49016003a8fc313da8f66ad858f6430bf8f4989648f3b0e518ee7a8c88ee57bd18ec002c58e9b2c838e8649478e5df5ca8e59c2818e4b77728e1091698dfcf7cb8d8b098d8d5ccdcd8d407e398c68d7ab8c602f778c37336c8bd2fbca8bcb57cc8bb825c08b9ff47f8b47853f8b0cb0848af3830a8ac7e3d68a9373578a88dbce8a080a55899d63198997883a894ec46589383bf088d0ec8d886f7227
  | 6, 12 => 0xa2538c1ba1e0830ca19b9aaba1729877a15b9a66a118bc13a0fe409fa09d71a9a06b74d3a06967f0a02f72d2a02bb231a00d68ac9ff5fab89feb01189fe1c9789fd0f2fe9f962ccc9f40397c9f3eed7f9f21a3c69ec27dcf9eb845549e8268e89e7ac4ea9e7700219e4f619d9e362b119dc8720d9d9becfc9d93d9549d489f689c856e7f9b559c6d9b0d46409ac515289aa4f3769a93bd379a6a23b89a1294569a031dc399726441993a11f29904646398fadeeb98dcdedc98a92ae69857f51098543c4d983c4927982d69509810d43297fef76497c78bbb97b18222974960429741f09b96b3ad3a96aa27c2962e53bd95e70e2a95dd88b29536423195131071
  | 6, 13 => 0xaedca6b8aed5a3eaaeaabc9daea3a232ae544495ae2949abae0d3f79ad61fb18acecaa72acbc7ccaaca10352ac90fe0aac55ea2eac4fd4a3ac464f2babde9552abce00d2abc4076cabbc8850aba58555ab7303f8ab10c434aab5da2eaaaaafc0aaa99e90aa5e807ba97307c6a94bffaaa900610ba8f821dfa8d3de7aa8606de0a83f6a3ea7fb9e71a7ae5847a7371c4aa6ee188fa6cc15daa6a44f08a64c4d7ba625cf0aa5d7b01aa5b8d653a5a9e3afa55461c3a508af8da4817330a47ff503a4503e23a44d2744a4489a25a41d36d8a4075e82a3fc8c3ea3964748a37f0220a37e2a6fa369c237a332c5caa306093fa2e551f7a2cff600a2624183a25e112c
  | 6, 14 => 0xbc54e81fbc3375a9bc135b7bbbef394dbbc311e3bba771fabb9f19d1bb09c8dabb03c098bab05b61baa5ab12ba26664fb9c4e2acb9ba325db99596a6b926adf4b90d9f57b8e0f35eb8ca892fb8a338c4b882f80fb88187b9b7f7b285b7b821aab7742b83b75fa703b6d78b91b6d3ceb2b612cafcb5688827b50c275fb4b7090db4a970cbb48bc934b43f4d34b43e1971b40a3946b3f94397b3f79d8cb3ec5d22b3aad671b37865bcb35a9f68b3469601b31d0e13b2bf5dbcb2b3b27eb2a04f99b1ff5b62b1dae78db1ca1224b1c956bbb18f78bfb1663058b15d740fb12f5a6cb109e83fb07884fbb03d492fafc81f6daf970ecbaf514342af3e5224af10fa8a
  | 6, 15 => 0xc7f8de45c7e0952ac7cc9542c7a712abc7762b0cc750db52c74755dac71874a7c6b9285dc67319f7c5dd7bf6c5d2c475c5c3a89bc5b88fb1c5af0a39c5061188c5001b36c4c7bd7ec4673057c43ee5ddc41de1f2c41346a9c40f0bb7c3f61be9c3af55b8c391637dc386fda5c30e360fc30aa334c2f6b37fc2ddfdb0c2b59c19c27c5fd3c272da5bc24f5406c210a937c1fec007c17e0316c16cef0cc163db51c101db97c0018d88c001004abffa7b2fbfe9b4d3bfcedbfbbfbe0581bf833f4fbf5a8ee9bf3245fbbe9d528fbe7af060be6412a4be13c90cbdce7bf3bd8f77abbd3ccdf9bd327815bd28de44bd1eee5ebcf142f3bce45bd0bc9837ecbc7143c6
  | 6, 16 => 0xd8b820c0d82ada52d8249a93d81b151bd7a67714d6759501d62b623ed5e2f409d584edd6d55c6136d3f74bc9d3dba342d2c53ad0d2b28df4d293fcded24b4298d2356365d233443dd2256de4d1a59c93d1718c62d11c6cefd0bbf540d02a4c36cfb92669cf84214ecf7240cacf134d4bceb78a08ceae0490cea0113ece9e9311ce64ba9ecdeec723cdc28bdbcdac566bccec6475cceae648ccde9468cc6bd97fcc439d68cc40ef32cbf94004cbdaaeeecbd61b45cbc932efcb63a6a7cb5ec6c2cb1cd555cb0bf5faca59959cca3f60ecca2bba2cca2234b4ca0c59a1ca0a6e26ca068bc5c98c28fdc9842c49c970bb07c939122dc8a6a23cc8694664c8145fc4
  | 6, 17 => 0xe2899bfae26b8299e25cb5c2e225314be1eb6742e1ce13b1e0c5e5fbe0ab3911e086f5ace007ffcddfd47888df90a43cdf852135df73890adf4e3ef5df235201df1c8718de881055de860ac7de7ea9e5de57663ade329d4cdddb1487dd83c15fdd54b5d4dcef0fcbdceece0adccdd1b9dcc49468dcbbc6bfdc9fb260dc5721dadc436a3cdc37592cdc146d90dc003e76dbfbb157dbd91bb3dbc2ab17dbb5048adb951ceedb86d1dcdb14c5c1daf1d3a1dad73262dad27553dacf2a58dac8efdbdac081f5da9e338ada9b5927da6c54cbda5450f0da260600da1fe9e6da1caa2dda07be34d97b0701d94eb1ddd9481e88d93a8d4bd91e4412d90f5ff7d8de0535
  | 6, 18 => 0xef4afe91ee8ad4acee6f1442ee518117edbe359ced3900e8ed100754ed0f97c4ec9f7253ec95aecdec4d8833ec455e08ec1a5a60ebc9b2e3ebc32dc8eb16a3c7eb0db69aeb020dbdeaf0e0a5eaeb4835ea6d96dfea660528ea306c8ee9f68bbfe97c6937e97a8c73e96fdd87e8ffd1bbe8fe538ee8e41f70e8e2719ee8bcff71e8b0963de891b0a1e885bd0de82b9c2de82a8afde81cdfb6e81bd54de7f06061e79bdea9e786e743e777111ae7097c2fe6790e4ce66a1c77e653f16ee61e4f13e61e037ae6078ce5e59429e8e55a7db1e5512a50e510b42ae4ab3a23e49e06f0e481f531e431fa45e4253b75e41648d1e3ea32a7e3e6b385e3967c7ce2bca345
  | 6, 19 => 0xfcb33268fc334bc3fba38444fb9edd37fb938c8efb92f39cfb45123efb396330fb296f96fab6025efab50c24fab36482fab19fcdfa92172bfa2401b7fa192459f9fef525f979c92cf9586ce9f920063ef8cf5d29f87932ccf8757242f85db99ff7ef8172f7d6a7a2f7c02148f7b30c58f75aa741f70da61bf69d5ad6f661dfcbf6242531f61b62a3f6105cacf60c0569f603e47cf598ddf2f585f079f5773d03f553c4ddf522a18af4e58f47f44b4f1ef43c287af3b11f40f39addabf38f5915f364ff7ff3540275f2d3a850f2af64f6f21c6c05f21bd797f1e1dbb2f12aa416f0948b5ef0638158f04eeb99f03f2b61f0360f41efd062d2ef69e42def6372e4
  | 6, 20 => 0xffe1d9fcff5b0189ff09c687fefa6d0cfe6c5a48fdc610e5fdbab4ccfdb17adbfd85dba7fcdb7b56
  | 7, 0 => 0x22ee5a532202e19e216d6e5620dcb4d420970587207ded26206b665320137b791faabb5d1fa135e51f4b9de01f3ee0801d8fb7231d03d95d1cd83a291cb3235a1ca364f51c20d33218890f4f183020b715df698e15b036e7135f7fbe124de34412480864111ef31610b7a7ba10a1c8870ffd2c1b0f88d2110eb5140b0e8523630e245a890d5b212e0d19da4e0c8686350c645ce20c0f6f4c0be3d0180bd3a3600b58c9970b574b6a0b0a6a050ab0028a0a65a5260a35cf0c09d00bc909893a770868d3d807f88e1f061377cd05f34bd705bd407405b3bafc05b2121104adbb27047f5ed5046ac8cb043f2997036c8058024cda7e01d126d7014fc0a400047a2c
  | 7, 1 => 0x558aea75554bbb8251b24cf44ec43a694dd3d4dd4b863f7048fb670f47ee545246d47bf346caf67b45cdf72f457ca2bd451b33bb447022ba42ec513542ca7c92425d28b542031f2142004b4241a7651e416098d13fcdc6eb3f2fd5723f264ffa3e5f1aaa3c6e79cf3c3276073aa4911d3a9b0ba539fff1b039b1776039a3246937c4d20b37526d403720c3e736e1d76434a0da173405431433e3a225320c0bc3320742cd31c0679731400d72313e8674311bca183088d127304e40d42da5b73b2d14fdb92c4bc45e2b7729652ae87b022ab1c32a2a86bf8229e7e1a528689132276ab8b026bd3f8a26b3ba1226883a6f2575e15125063d8f248a689c2426fb90
  | 7, 2 => 0x79beb2e87943ce14794221fe78dc0d8a7781e2cf76cc44ce75312ba67493d044748a4acc73f363bc7327a10b72d15c7c71376709704cc2316eb476906ea2960c6dc824626cac22b46bc5371e6a93fbe96869676f68230c37681986bf67c54bea65e97d9f640bd6eb629b9234628729fc6244e089617fa948601ba8645f88dc985f4919f65f2ad0715effbe7b5eff313d5eee5ac35e5da1415dab45a25d9467e65d1790ee5cf84c1a5cccace65cbfcced5cb954c15c8b204b5c2198355b5c122e5b528cb65b43b0bd5920858858c4d12158bf66cd5893c799588fcc0657dba19e57d38e0657c8e60457c692ab57bf608c5759b0ec56f1f7b256dbfc8f56b05d5b
  | 7, 3 => 0xa53bb6d8a53412daa508af8da481bffda4553aeca3bb6eb5a247131ba188ea5ea0bc6bb3a02bb2319f6278d69eaba3659d850a2c9c7736669c5aec3c9b3437bb9adbea369a2a9dce99efdd1899e657a09907384297bd58c197b3d3499706fce4967285ff95547a7394b645bb927bb88f91a10936919783be914cc147902b01668f86a5388e4ec99d8d63a3c58af3830a8a3a3d1a89d0779b89b96c5b8593ec9e85684d6a83ce5c32831402ce82e8639a819bd7db7fb1af2b7f860ff77e9466fc7df63b507d62f28e7c850b167c43afd37c18dff27bed40be7bc7e9127b8eab8b7b8826707b7f88507b5c873c7b0ca1127abeed157a934de17a21285d79ea521c
  | 7, 4 => 0xcbf76eafcaf833cdcacc9499ca248ae2ca1a408dc9c4ea58c8ffd879c8d00a84c8b80df7c803ed5cc7bb2987c7a4a112c5eb93ebc53f6d85c513ce51c4ad3e42c3e22c34c3a89acdc25867c1c1ed544cc0a97e36c058f945c04f73cdbf4f8b59beff41c1be7af060bdd90f75bdcf89fdbd9c4695baa5ab12ba76bbd2ba6d365aba4bb82ab96d006eb883c269b6ddec99b6d46721b64d3317b643ad9fb5f7a014b583f9bcb57a7444b4af5ec3b4a5d94bb33339a0b27effa2b253606eb16c5bbfb163fdb0b0e28277afa00d76aef8b82ead8c7c07ad4f564daafac6b4aa37785fa9bf572fa899d0fca814e856a7ffd963a7b78e8fa706f050a6a44f08a585b1a5
  | 7, 5 => 0xfc1b6d13fb9edd37fb049d0efa0b7ef3f9425037f74d5880f70f9de6f706db58f6ef5d31f2608adcf1c7048af0367746efe0a10cef9bbf8eef948033ef764d61eee4ea1deea9ae51ed440c49ed43c90aed3a86d1ec7e4d69ebf832e3ebcc93afeb590f94e97d2956e97830a8e91714e2e91603b2e90ae3bde8e57e30e854c4aee7bf3f49e78b8b53e7648701e740439ce727797fe6b6f05ae510b42ae4e5aeb6e4ba0f82e3a81bfae37514afe2b98c66e2b4ff47e1726e61e0e28360e0bff13ddfc27b4ddce72a0cdcd8ca3edc003e76d5806db4d45121e4d37f7593d223dcd0d1c99ae6d115c4ebcecdadb4ce90b0a6ce2f78fccd2c67e7ccc627a3cc7cf68b
  | 7, 6 => 0xfffaf4b4ffe72874ffdf8476ffd9542effb42129ffb3e542fdc6f40bfd9eab1dfc308af3
  | 8, 0 => 0xefd062d2e82bbc51e3a077fccfb92669c8a6a23caeb92753a900610b963ff3286eb476906954e02466d4f6546372a2b15fd9d3785f4919f65e7fe09b5dab45a242ebc3f740b93fa03a9cf0150457f90d00c4cce3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x99d7bab6d6ca32d83299
  | 5, 0 => 0x22dd18c1210906643938cd07d0cb39374d2b06c6b8c2850042179d7fe4dbcc99bbd84f8bd44f99c95808023fd622d8d52b8507068506dc54539a04c4c70054
  | 5, 1 => 0x990052dec5e7994f222b05ccc936c4c7875756ce36d699b7576712c885987f989a3ee244d312b83ebd8b11e5d477e6bfdac02b215bd900ea9aba9f0840d7c502
  | 5, 2 => 0xcf2b41d854e34d55e4d99ac47f1a81d70946c97f1aebd2d299bccb5ad3ba5a17be9a3acc5fe55f99e42b07c72b012122c62b9a4fd994e1d607aadae0162b00c3
  | 5, 3 => 0xec24089ac80e6665910dc611b788d1cce508e4c52be82b22165ddfb7b9685150b8c70051070b512b1b172b9ae9369945c81a9ada0b6a0a50ba3ee3d7cbcb006c
  | 5, 4 => 0xe0017
  | 6, 0 => 0x9214b0e7b575a41008388092f425b0701830235224d3838043984a012239b090e0d099b072262307a5050002a1b4e3f17081d30410e2a5073407a425f4d0641
  | 6, 1 => 0x8007240b1a8b673d02090e00070340850201806d410e835bad07022101045912568590831a9990179a2f7e14401b720a4050693f4c400ab34196382423ad3c99
  | 6, 2 => 0x9074d0416300608249c020435173a0049485003016b4f925e52506d0e51091f540b289ba31a168d9b530b533424023035039608120906350e0907a8b200360e
  | 6, 3 => 0xab23230c0a3c30ab570d23060812067e6b12029f009780384ba00e0d000d016a535021530d3712185065001a06074e819e17aa80221465123fa7013f354f4c09
  | 6, 4 => 0x6209083f096220020693914f5306402a090b0287020e532400441f172424060b030102810330594a21099b900050049f21007e00012253000b97355b01830014
  | 6, 5 => 0x99037196115680010e22181b7b461483003f95040d47381224a065990956ae3f010165029e911b226660011f7c82595b017e0e98030b9e9344837c473b147e0a
  | 6, 6 => 0xa941226eb255508353a3049922078d540e1d8b008e220207960000077706561601a14184350e418f4d8fa399043f1b650181021824990717030216a165230a24
  | 6, 7 => 0x5b742e385b2a291b1a3f023e5322227d3f02802286999a531a7b4621126c682f504e76007e6c830e227e7a424d24030e0023660b6b9a5e96a00101503549535e
  | 6, 8 => 0xb0153026a99830905ac0038092889236d02b498531211873f7e1740002a1b432f4851353f99414c980f0d9995001701631b457e210b3e993880384b0e7e6a36
  | 6, 9 => 0x2408030288090b904060215b0e658c077e00120485000b4006226984aa3b9a800e030b069d3c0601401b020109191d22412218181d009982185b248b3d9b2409
  | 6, 10 => 0x804b0062001d5c000062461206000b005700a106003761175602010009b07b5b563824020906088022389e5b089a396a65030622012368010085839e40120002
  | 6, 11 => 0x1010e0d099992217e4400956511381196a000561140518353060b502a094e9f0109539c8035170b8e350b6618480383833884a1030c27360264227a4f381704
  | 6, 12 => 0x9490024540b4056166385583f45094c5b0e5a9900009735355b36060e17080b0b010106077d210040170b7c470e40240717620197603da06293911793910135
  | 6, 13 => 0x24801696199e24070b0e22ac1102197e060804064d36a1093e9b9b5b1c0a50990e954e06005b8b450e004f0902a600805009505101a1240b405a1b3599561604
  | 6, 14 => 0xa2248f172f02350e5aaf8a17062100061d0909383f241b991b03015b1a69599a04236b1b5b6604015e07509c7e5e0e031b810b4d83a3693f8d4f8d0425303c00
  | 6, 15 => 0x9c65240a0e7a427c56020e480e2d2606519363350b499575060007a275240107a5a422060e065022221d8038014b56140b366a585621805700080e2412b50b16
  | 6, 16 => 0x1b9706066f0098656004563f0208533b38090b989738a0563313110206aa004d950606220b0a0e6509220853520b39093e5322837c478400023f820056106254
  | 6, 17 => 0x2441172404217e0d537922940b70a16407706302021202303d803503020e01070707807753220604805e2104067b174681005ea80024010b097e006d24060109
  | 6, 18 => 0x24921724920396a0999e230935883a835383000e247801094c0622004883408e0d5400225a04098e9e3e7d0b2380823f51a104007e8b0041500e2202805e5050
  | 6, 19 => 0x54539587351b500063459f21a31d0024990b3553980b3b0600560f97000e0422562201855b098f357d020e0e03830a00060a0a5039000a07b1990007402c0306
  | 6, 20 => 0x16996044973501354924
  | 7, 0 => 0x23230a090b301f0a02190d0b280a1e060704042331233122180115113011231522230a2431091d3004033102010412171518031b291a00150a0a1e240a14092a
  | 7, 1 => 0x40202021e0311020219071a231102312a2923180623291a1a150d291a0d23070d07151515020d0e03030314231203151415040a020d220a1e2a1b0204092419
  | 7, 2 => 0x1f020e0222043006060223060d0a0503010d010b2301060a23150d2202010d01130a1d1e23222523290a1e24020d04021b310d0e000002240a290d1a020e0a1e
  | 7, 3 => 0xa0a0b0417110e1118171822041a30310101291a29291a2314233123291a0b310d07020c090d070a1e180a1e18091d24010415040a1e000109181d020a1e220b
  | 7, 4 => 0xd0a1e11070d0e00042922110b0b1f1e040d0a0211291a110112291a140102190d0401291a021915291a2a1b240a1e1509042304023100180a1e240d18000901
  | 7, 5 => 0x1040d00021102180d23040d182331223129311a020b1f040e230217040d02010d0323310e02091d0a0401230d2302060d31011f240d042311241504020d04
  | 7, 6 => 0x1b0a0a230b1e040e0a
  | 8, 0 => 0x20303040203040305030302030203040303030403
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_232 roots_232 5 s ws hint
  | 1 => checkCutEntry dom_334 roots_334 6 s ws hint
  | 2 => checkCutEntry dom_431 roots_431 7 s ws hint
  | 3 => checkCutEntry dom_492 roots_492 8 s ws hint
  | 4 => checkCutEntry dom_573 roots_573 7 s ws hint
  | 5 => checkCutEntry dom_618 roots_618 9 s ws hint
  | 6 => checkCutEntry dom_620 roots_620 5 s ws hint
  | 7 => checkCutEntry dom_624 roots_624 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_625 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_232 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_334 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_431 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_492 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_573 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_618 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_620 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_624 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_625 goalM u ys) : RunD dom_625 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_625 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 135 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 135 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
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
private theorem z6_264 : ∀ i, 264 ≤ i → i < 281 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 17 264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 281 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120))) (range_split (range_split z6_144 (range_split z6_168 z6_192)) (range_split z6_216 (range_split z6_240 z6_264))))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 111 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 111 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 (range_split z7_72 z7_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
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
def RootG (s : Nat) := ((roots_625.map (· &&& dom_625)).sublists.all
  (rootCheck dom_625 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_625 roots_625 goal_625 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_625

theorem low_625 : Lower dom_625 roots_625 goal_625 10 := S_625.noCircuit

def dom_626 : Nat := 0xffffffffffffffff
def goal_626 : Nat := 0xddd88888d5df808f
def roots_626 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_626 : Lower dom_626 roots_626 goal_626 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 4, 20)] (by decide +kernel) (by decide +kernel) low_625

def target (x : Fin 6 → Bool) : Bool := (15985676998636699791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_626.testBit r.val = true →
    roots_626.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_626.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_626, Avail mask256 roots_626 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_626 hfan 0 roots_626 roots_626 rfl hsup0
  set out := (execN C.gates roots_626).getD C.output 0
  have hout : out &&& dom_626 = goal_626 &&& dom_626 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_626.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_626 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_626 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_626).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_626)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_626).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_626 &&& mask256 = dom_626 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_626 = goal_626 &&& dom_626 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_626, hd63, hout]
  have hncT : ¬ IsConst dom_626 goal_626 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_626 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_626 roots_626 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_626, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_626 roots_626 0 roots_626 from rfl) hwsD
  have hL := low_626 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126988__k11_aux

theorem PEqualNP.Outside.V_meta_126988__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15985676998636699791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15985676998636699791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126988__k11_aux.upper, PEqualNP.Outside.V_meta_126988__k11_aux.lower⟩
