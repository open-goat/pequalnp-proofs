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
namespace PEqualNP.Outside.V_meta_126522__k11_aux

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

def dom_16 : Nat := 0x1010101
def goal_16 : Nat := 0x10100
def roots_16 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_16
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(0, 16), (0, 8), (24, 8), (24, 16)]
def r1sG : List Nat := [0x0, 0x0, 0x18, 0x18]
def r2sG : List Nat := [0x10, 0x8, 0x8, 0x10]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x181818080808, 0x181818101010]
def goalM : Nat := goal_16 &&& dom_16
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc1b73c7aac9aa05ba4060eae
  | 3, 0 => 0xc1b73c7aa4060eae0166b7a6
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
  | 0 => 0x8080004000400020002000101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 25 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_16 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_16 == dom_16) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_16 goalM u ys) : RunD dom_16 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_16 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_16.map (· &&& dom_16)).sublists.all
  (rootCheck dom_16 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_16 roots_16 goal_16 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_16

theorem low_16 : Lower dom_16 roots_16 goal_16 4 := S_16.noCircuit

def dom_17 : Nat := 0x101010101010101
def goal_17 : Nat := 0x101010100010100
def roots_17 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_17 : Lower dom_17 roots_17 goal_17 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x101010100000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_16

def dom_50 : Nat := 0x40400000404
def goal_50 : Nat := 0x400000400
def roots_50 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_50
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(2, 10), (2, 34), (42, 10), (42, 34)]
def r1sG : List Nat := [0x2, 0x2, 0x2a, 0x2a]
def r2sG : List Nat := [0xa, 0x22, 0xa, 0x22]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2a2a2a0a0a0a, 0x2a2a2a222222]
def goalM : Nat := goal_50 &&& dom_50
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xbde393274f9b1fbc39539821
  | 3, 0 => 0xbde39327395398211e4cf87e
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
  | 0 => 0x8080000000100000001000020000000200000000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 43 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_50 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_50 == dom_50) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_50 goalM u ys) : RunD dom_50 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_50.map (· &&& dom_50)).sublists.all
  (rootCheck dom_50 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_50 roots_50 goal_50 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_50

theorem low_50 : Lower dom_50 roots_50 goal_50 4 := S_50.noCircuit

def dom_51 : Nat := 0x404040404040404
def goal_51 : Nat := 0x4000400040400
def roots_51 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404000004040000, 2, 18)] (by decide +kernel) (by decide +kernel) low_50

def dom_99 : Nat := 0x505050505050505
def goal_99 : Nat := 0x105010500050500
def roots_99 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_99 : Lower dom_99 roots_99 goal_99 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040404040404, 40, 42)] (by decide +kernel) (by decide +kernel) low_17

def dom_111 : Nat := 0x500050005000500
def goal_111 : Nat := 0x100010000000500
def roots_111 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_111
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(24, 56), (26, 10), (24, 8), (42, 10), (58, 56), (42, 40), (24, 40), (26, 56), (42, 56), (24, 10), (58, 10), (42, 8), (26, 8), (58, 40), (26, 40), (58, 8)]
def r1sG : List Nat := [0x18, 0x1a, 0x18, 0x2a, 0x3a, 0x2a, 0x18, 0x1a, 0x2a, 0x18, 0x3a, 0x2a, 0x1a, 0x3a, 0x1a, 0x3a]
def r2sG : List Nat := [0x38, 0xa, 0x8, 0xa, 0x38, 0x28, 0x28, 0x38, 0x38, 0xa, 0xa, 0x8, 0x8, 0x28, 0x28, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x181818080808, 0x1a1a1a080808, 0x2a2a2a080808]
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf52b341edecadb038c4f644474e3af663c80538f34ddc6f5
  | 4, 0 => 0x74e3af66
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3567aa3d09eb0ec07f43
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a0000014001400000000028000000280000040004000400040080008000000000040004000400040000028000000280000000005000500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffad38f6d7fdbaad380245092852c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61f161f10191060a0000f9f5fe6e9e0e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_111.map (· &&& dom_111)).sublists.all
  (rootCheck dom_111 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

theorem noCircuit : Lower dom_111 roots_111 goal_111 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 5 := S_111.noCircuit

def dom_114 : Nat := 0x50500000505
def goal_114 : Nat := 0x10500000500
def roots_114 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40400000404, 40, 42)] (by decide +kernel) (by decide +kernel) low_50

def dom_122 : Nat := 0x505000005050000
def goal_122 : Nat := 0x105000000050000
def roots_122 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_122
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(24, 56), (26, 18), (58, 50), (24, 16), (58, 56), (26, 50), (24, 48), (26, 56), (24, 18), (58, 18), (26, 16), (58, 48), (24, 50), (26, 48), (58, 16)]
def r1sG : List Nat := [0x18, 0x1a, 0x3a, 0x18, 0x3a, 0x1a, 0x18, 0x1a, 0x18, 0x3a, 0x1a, 0x3a, 0x18, 0x1a, 0x3a]
def r2sG : List Nat := [0x38, 0x12, 0x32, 0x10, 0x38, 0x32, 0x30, 0x38, 0x12, 0x12, 0x10, 0x30, 0x32, 0x30, 0x10]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x181818101010, 0x1a1a1a101010, 0x3a3a3a101010]
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4b71b3c5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141400000000000280000002800000404000004040000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x12853fffeeb6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe3d40489326
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_122.map (· &&& dom_122)).sublists.all
  (rootCheck dom_122 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_122 roots_122 goal_122 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 4 := S_122.noCircuit

def dom_125 : Nat := 0x5050505
def goal_125 : Nat := 0x50500
def roots_125 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_125
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(2, 10), (2, 18), (0, 16), (0, 8), (26, 10), (24, 8), (26, 18), (24, 16), (0, 18), (0, 10), (2, 16), (24, 10), (24, 18), (2, 8), (26, 16), (26, 8)]
def r1sG : List Nat := [0x2, 0x2, 0x0, 0x0, 0x1a, 0x18, 0x1a, 0x18, 0x0, 0x0, 0x2, 0x18, 0x18, 0x2, 0x1a, 0x1a]
def r2sG : List Nat := [0xa, 0x12, 0x10, 0x8, 0xa, 0x8, 0x12, 0x10, 0x12, 0xa, 0x10, 0xa, 0x12, 0x8, 0x10, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x181818080808, 0x1a1a1a080808, 0x1a1a1a0a0a0a]
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xab551d08
  | 3, 0 => 0x3cd288da120002cb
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
  | 0 => 0xa0a000140014000280028000505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd8f0d8f0270f270f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x55c6aa3955c6aa39
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 27 (i % 16)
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
  | 2, 0 => 0xd9e4941a
  | 3, 0 => 0xd9e4941a78668e32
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
  | 0 => checkCutEntry dom_16 roots_16 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_16 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_125.map (· &&& dom_125)).sublists.all
  (rootCheck dom_125 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_125 roots_125 goal_125 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 4 := S_125.noCircuit

def dom_128 : Nat := 0x505050505050505
def goal_128 : Nat := 0x105010500050500
def roots_128 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_128
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(2, 10), (0, 32), (2, 18), (0, 16), (24, 56), (2, 34), (0, 8), (26, 10), (24, 8), (26, 18), (58, 50), (42, 10), (24, 16), (58, 56), (42, 34), (42, 40), (0, 18), (2, 50), (0, 10), (0, 34), (0, 48), (0, 40), (24, 40), (26, 50), (2, 32), (42, 50), (24, 48), (26, 56), (42, 56), (2, 16), (24, 10), (24, 18), (2, 8), (58, 18), (42, 32), (58, 10), (58, 34), (26, 16), (58, 48), (42, 8), (26, 8), (58, 40), (0, 50), (0, 56), (2, 48), (24, 50), (2, 40), (42, 18), (26, 48), (42, 48), (26, 34), (24, 32), (26, 40), (58, 32), (58, 16), (58, 8), (2, 56), (24, 34), (26, 32), (42, 16)]
def r1sG : List Nat := [0x2, 0x0, 0x2, 0x0, 0x18, 0x2, 0x0, 0x1a, 0x18, 0x1a, 0x3a, 0x2a, 0x18, 0x3a, 0x2a, 0x2a, 0x0, 0x2, 0x0, 0x0, 0x0, 0x0, 0x18, 0x1a, 0x2, 0x2a, 0x18, 0x1a, 0x2a, 0x2, 0x18, 0x18, 0x2, 0x3a, 0x2a, 0x3a, 0x3a, 0x1a, 0x3a, 0x2a, 0x1a, 0x3a, 0x0, 0x0, 0x2, 0x18, 0x2, 0x2a, 0x1a, 0x2a, 0x1a, 0x18, 0x1a, 0x3a, 0x3a, 0x3a, 0x2, 0x18, 0x1a, 0x2a]
def r2sG : List Nat := [0xa, 0x20, 0x12, 0x10, 0x38, 0x22, 0x8, 0xa, 0x8, 0x12, 0x32, 0xa, 0x10, 0x38, 0x22, 0x28, 0x12, 0x32, 0xa, 0x22, 0x30, 0x28, 0x28, 0x32, 0x20, 0x32, 0x30, 0x38, 0x38, 0x10, 0xa, 0x12, 0x8, 0x12, 0x20, 0xa, 0x22, 0x10, 0x30, 0x8, 0x8, 0x28, 0x32, 0x38, 0x30, 0x32, 0x28, 0x12, 0x30, 0x30, 0x22, 0x20, 0x28, 0x20, 0x10, 0x8, 0x38, 0x22, 0x20, 0x10]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x181818080808, 0x1a1a1a080808, 0x2a2a2a080808]
def goalM : Nat := goal_128 &&& dom_128
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 48
  | 5 => 52
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3c6a5371
  | 3, 0 => 0xe843fb18d95feedf9499aa5c608983df26f6c2351627a09101ea535b
  | 4, 0 => 0xf5450ed9f49ed7b7f190fb6bf11e4e57eada62ace95181c2dc65bb7adc64501bdadcda90cef545edc7616960c6b372c3c3ec5da3bc901b08b4136450b31d3bffafeec4bfa0c124ec9edfeec990b554be905c2a938e7115d58ab7ac1a861c4389853996868167fbd98020fd6c7f6a56257e981c8277a386ce761aa5e473b718a4650e1a5064c7d7496330e0b35cebcc7e5bbe6a0f565330173fa6f2271d254eb51b3a39f716c7e021153eff3714b0f0e50cea218e0b7a8a2c0b6140a4042ba08e
  | 5, 0 => 0xffcb6dfbea97f874e3490ed6df2b467bdabeff21da2806ead2613793d0d856a9d0ae69b3cc65fcd3cbd7ee81c86ef00ac4157b94c2a187c8c2883e40c118a6dea6bc6b09a5d0e10ba0787f5e9330d298923aaa479203d82c8711efae7b41c382783fa47a75441ade7471e13b6bf46a9d68234faf66383af1645704ce5e87c46d57e82288565f419e563554a85538142c547e0b7b45981371440f328743e54591424e4efb3c8efc65369153c135bf1a1e2d41a3802c22113a2262e2831ed32c591bd657a31289e9300be4698301544ee5
  | 6, 0 => 0xfb363023d800ff35d2fd553fb6f26b97a0361526914f048687ff5445783fa47a1d5f388d1bd657a31bac6aad0d863f3a
  | 7, 0 => 0xd2fd553f
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | 7 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x1202
  | 3, 0 => 0xca48e501e5413ca4a799a4f3149d9243
  | 4, 0 => 0x8a8624cc5e64cd6274b2ca448a0624cc5ec4b4d254b522849a0a34b34a048b46048a8834b20a44cb4a348a0834cc5a14
  | 4, 1 => 0xbda264694834b1ca448bda04b52264998a34b45404b44c24064e53b45004b18a44cc5434898834cd9054cc5034b4d414
  | 4, 2 => 0xb4e294b44c04cc5e84694624cd8c54cc4c34cd9854c4e274cc583489862405a693cc5c74ccce549a8614cc4e44cc4e54
  | 5, 0 => 0x5a272202d33150138986969c5e65b56713a83317b5019b45480b44c44066d1424e2d1854169aca969c60d504e2d1a02d15912d3944cb9b4da55
  | 5, 1 => 0xb4e272a83368b12d38b8cb99c5ed5066d16a66d38a96d38988b9b4e28505a916a026d28d01699ca969c5435059a522022d20d2d17b48b69c5035
  | 5, 2 => 0xb45a41a827150d0169a0a809c5034b4e2f4282d16810168a88969c4c35cda306a83366950168a0880cc5a34045a3125a7171d419b44c969c4e45
  | 5, 3 => 0xcce2d1ada6d28d6d38b42b9b4e265
  | 6, 0 => 0x5a713202d38ad0169c5a99b4e2d5b4e2d1a82d38a90169c5080cda2d405a6d2a027168d2d38bdaa0b45a44
  | 7, 0 => 0xb4e2d4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000000000140000001400000202020202020202404040404040000808080800000001000100010001000828082800280029010101010101012020202000000004000400040004000280028002800280005050000050500000000a0a0a0a00000001414000000000002800280000000000000505
  | 1 => 0x282828282828000505050505000000a0a0a0a00000a0b41414140000000282828002828280505050005050000a0a00000a0a000141400000000000280028002800280500050005000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8e282de1200ec006fd237accc03790df7d3ff3b82eea5cf783fe1a80ee808e282de1200ec00cf783fe1a80ee801005c01213f006f2082c00c47d115a0000000000000002082000c44011101005c01213f006f902dc85333fc86f71d7d21edff13ff61d2120ccc0139061d2120ccc013901005c01213f006f
  | 1 => 0xeffa3fedec0ff90effa3fedec0ff909e2dedf333fec6f8e282de1200ec00effa3fedec0ff90effa3fedec0ff906fd237accc037900e0025a00002400effa3fedec0ff90effa3fedec0ff90
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1104a001860a010100080018002010204a41ac28f4ea5204a412828b46242042410028a4420000000840040881f7ffe76bffbf63edfb5be53d70b15a53b5a441d70a0121904b811860a150e6fb476a79b562e6bc439d416cc9e38c081abe0051bcd8408022a001120c0800189400409c10800189400409c1
  | 1 => 0xf7ffe76bffbf63e73f7e541ffae4327bf7fdd5ffeedf373f7e541ffae4329d3ffebfef7bfdd953fe62bef3b61c943bc62be93361c1033c401e9224101904b895864a9d11104a001860a010
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3080800184000008208000410200010820000840c00042040002101000108000000018000000a000000400000018000000800000020000000
  | 1 => 0x2488080124400001c204000c1020005083000284100014206000a10200050808002840000102080008103000308300018410000c2060006102
  | 2 => 0x92011008e124804011a2040049103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 18
  | 4 => 149
  | 5 => 184
  | 6 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x3cf33d38
  | 3, 0 => 0xfaa627d1dcc02ec7b0444483aa332b7da06eb6728efe0b91853996867f079d906ca3b89b6ab7b3bb64e9ade4560cd3243ad7b3381c10ab801142f27f103a6bc409a0e831046a9cdc
  | 4, 0 => 0x7824495c769b687271cbe26b6fb32b676d26f9a56c71bff76b3be4e7684b500968234faf66ad153866383af1645704ce64315dd8633163c762ce23e45e250bd85de368a55b9ea4d05b62eb945a6f8ba2565f419e560cd3245564ddd5547e0b7b53dbfceb4c1f73394818e9f446079922458be482440f32873cb7e8e13c8efc653b719b093ad7b3383813fe4a37236c3f369153c135bf1a1e359a8b5534a40206319758dd2dc2660e2d41a3802b481db527276ee42674fef62489ea382484937a2345930b1d5f388d1c3517ec1bd657a319f521801639d1cf1562959412e567ab10afdc210d863f3a0c1f90b40999540908e957360801058c07127d2b02119b97
  | 4, 1 => 0xd2fd553fd217cd29d1e0dd64d169a6c9d0d856a9d08eec3fceadb61ccd781b91cc65fcd3c9ea9cc6c9ba77bac9a4278dc8dc7dd5c865271ec81b46a3c7a531bec2a187c8c118a6dec044e20ebf3770bbbd78c17abbdd9d0fbb6bd920ba844a8db9cb2e3ab88c2dcbb6d8d879b28532fdb161dfefb0fc5213b04549c2b0444483ad300732ad0a603ca9d1d3f7a8454bf3a753ead2a6fe0e3ca6ecaf25a6bc6b09a1ce91c0a0787f5e9e3de0399d570ddf9c3f424d94bf9a41927acd429203d82c914f04868fedc7d08f61b2cb8cb993d187ff544587b5e9db86f0dfb380f3370f7f8c24ba7f0bca8b7e0343d07d434e707b283064798a7a5578bc6999783fa47a
  | 4, 2 => 0xfb363023fae0abacfaa72d10f695f752f06060c7eef70ba0e94f7e99e8be5679e62a3085dedec029dd897812dc02bab7da95ed3eda2806eada18cf36d9c39619d9433bead83ab52fd800ff35d5123163d37a1a5e
  | 5, 0 => 0x59b170e856e6f9575564ddd554f801f3513cb04d504687fc4f809b674c3906574b61587f4b42de064818e9f4457864614568f6ce442f851e4340e774430c9ad5411f33583c1b8962376c08fb367456f2352a416c334b21b42e0d71ed2dc2660e2c8491032b1c288c2736583c27275f54238f5d9e220fdca920da019920b014a31f9b1eac1d5f388d1d2ac4111bac6aad19f5218018987ee717316c921543009114cd3b2a13db13d013aecff9133129de1225ef0f1196893e10d86e840f48cea60e655de70d863f3a0b18c3f00b02fa870a8ab59e09948d4d0644dd2c046a0da9041b640502e12cbf02630153013b055d00f19af3006ae14d005a2cb00044dd0c
  | 5, 1 => 0xaddf19a7a7b2172ea6d616cca539bf1ca48f6966a3decaa6a30b3694a1fd3de6a098d1f5a03615269f6250569c962fc29a89476899a1b8d598ad8da598925354980bc64d969ae9a5960915b5951208bb941be06a923f5a4f914f04868f61b2cb8edf628c88edddda87ff544587b5e9db86cbb11185cbc80184f48bc6831355a381e510197f58946c7f42443f7e0343d07d434e70797c368076a4735d769223f675403e9a740b0352737bb8ea73562fac71983b8a717f4f57700f5aa06ffaebab6e8f3be66a067f6b6612986f660e4dfb64856d116454644663dcbec062a436ee61bf423760c2a3c6600a6ef65f4a79965ed914ca5e2938d35de368a55a459eac
  | 5, 2 => 0xffff1112fb5682bafb363023fa6d38a9f8a15e5af4911456f39db464f17b5592f11d8868f10b7f45f0852d41ecc188f1ebe438f8e99d1351e8af3895e56f3226e3ab8e9fe15dd89ddbb0e7d4d9fe19f4d800ff35d7bb23d4d2fd553fd0b69f49cf89cd3dcec8b417cc899330cc78a777cc46f367cabe127dcab89c70c94cecabc86cece1c0eeb9e8c089ddd3c0294cc3be0b5b89bca6e65abc2f3210bbf6158dbb2028ffba5851bbba082a5bb9a83201b860aa32b7260eaeb6f26b97b61abdbfb46862b9b2df81cfb1ef63abb0fe4bacb0d2651db0cdb3a3b05b132bb05881c0
  | 6, 0 => 0xfb5682bae3ab8e9fd7bb23d4cf89cd3dc94cecabc0294cc3ba082a5b923f5a4f81e5101973562fac6a067f6b6612986f5ed914ca4c3906574b42de063c1b89622736583c10d86e84
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1f
  | 3, 0 => 0x8df7e28e28c64c65df7818d37e2
  | 4, 0 => 0x1d680f1874ce8056481845c61006d669f20f5ce78d3d72e069f7c778f59f5c079482065e19035d01164b79805319b441
  | 4, 1 => 0x9279b59a6c614f20781359380619f1017df39b7a07c67df4c61527c63da79f65b89f8de31105524482021f5de19f7a1
  | 4, 2 => 0x8206887df04539e7e058521f5dc3c0
  | 5, 0 => 0x5c30c05540443c37c611910150320f04348068601e2801860030c305e04100b2075c001e0441413430c711618b10350a
  | 5, 1 => 0x39a1463800cd8061840412c00120da6400018040047d164600100618e4510de2802005df7c000318a5463c05de0c1106
  | 5, 2 => 0x18304300e00428180064355a1200c30000850000df1d604004610004058605600304511f1d600018414a
  | 6, 0 => 0xc40000410010000001040c3041
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_17 roots_17 5 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 2 => checkCutEntry dom_99 roots_99 6 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 5 s ws hint
  | 4 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 5 => checkCutEntry dom_122 roots_122 4 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_128 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_99 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_128 goalM u ys) : RunD dom_128 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_128 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 48 → Z 4 i = true := (range_split z4_0 z4_24)
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 52 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 52 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
def RootG (s : Nat) := ((roots_128.map (· &&& dom_128)).sublists.all
  (rootCheck dom_128 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

theorem noCircuit : Lower dom_128 roots_128 goal_128 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_128

theorem low_128 : Lower dom_128 roots_128 goal_128 8 := S_128.noCircuit

def dom_237 : Nat := 0x202020202020202
def goal_237 : Nat := 0x200020000000202
def roots_237 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_237
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(49, 57), (25, 57), (33, 41), (25, 9), (17, 1), (33, 1), (33, 57), (17, 57), (17, 9), (25, 41), (49, 41), (33, 9), (25, 1), (49, 1), (17, 41), (49, 9)]
def r1sG : List Nat := [0x31, 0x19, 0x21, 0x19, 0x11, 0x21, 0x21, 0x11, 0x11, 0x19, 0x31, 0x21, 0x19, 0x31, 0x11, 0x31]
def r2sG : List Nat := [0x39, 0x39, 0x29, 0x9, 0x1, 0x1, 0x39, 0x39, 0x9, 0x29, 0x29, 0x9, 0x1, 0x1, 0x29, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x111111010101, 0x191919010101, 0x212121010101]
def goalM : Nat := goal_237 &&& dom_237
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
  | 0 => 0xac65f79b120aedf5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x46c700c3cfcf3030
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_237 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_237 goalM u ys) : RunD dom_237 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_237 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_237.map (· &&& dom_237)).sublists.all
  (rootCheck dom_237 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_237 roots_237 goal_237 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_237

theorem low_237 : Lower dom_237 roots_237 goal_237 4 := S_237.noCircuit

def dom_312 : Nat := 0xa000a000a000a00
def goal_312 : Nat := 0x200020000000a00
def roots_312 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_312
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(25, 57), (25, 9), (43, 41), (27, 11), (43, 11), (59, 57), (25, 41), (25, 11), (43, 57), (27, 57), (59, 41), (43, 9), (27, 9), (59, 11), (27, 41), (59, 9)]
def r1sG : List Nat := [0x19, 0x19, 0x2b, 0x1b, 0x2b, 0x3b, 0x19, 0x19, 0x2b, 0x1b, 0x3b, 0x2b, 0x1b, 0x3b, 0x1b, 0x3b]
def r2sG : List Nat := [0x39, 0x9, 0x29, 0xb, 0xb, 0x39, 0x29, 0xb, 0x39, 0x39, 0x29, 0x9, 0x9, 0xb, 0x29, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x191919090909, 0x1b1b1b090909, 0x2b2b2b090909]
def goalM : Nat := goal_312 &&& dom_312
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x81f3c7c67ebf895c70a31e436be62c6c3777b8f02494040d
  | 4, 0 => 0x2494040d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3e87ab3d51d80f427ac3
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a000000a000a0000000000a0000000a0000008000800080008008000800000000002000200020002000000a0000000a0000000000a000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffad34f6ebff3cad3400c3091452cb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x47654765032120980000df67fcdeb89a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_312 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_312 goalM u ys) : RunD dom_312 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_312 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_312.map (· &&& dom_312)).sublists.all
  (rootCheck dom_312 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

theorem noCircuit : Lower dom_312 roots_312 goal_312 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_312

theorem low_312 : Lower dom_312 roots_312 goal_312 5 := S_312.noCircuit

def dom_313 : Nat := 0xa0a0a0a0a0a0a0a
def goal_313 : Nat := 0x200020000000a0a
def roots_313 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_313 : Lower dom_313 roots_313 goal_313 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 33, 41)] (by decide +kernel) (by decide +kernel) low_312

def dom_318 : Nat := 0xa0a00000a0a
def goal_318 : Nat := 0x20000000a0a
def roots_318 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_318
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(33, 41), (43, 41), (43, 11), (35, 3), (33, 1), (35, 41), (35, 11), (33, 3), (33, 9), (35, 1), (43, 9), (43, 3), (33, 11), (35, 9), (43, 1)]
def r1sG : List Nat := [0x21, 0x2b, 0x2b, 0x23, 0x21, 0x23, 0x23, 0x21, 0x21, 0x23, 0x2b, 0x2b, 0x21, 0x23, 0x2b]
def r2sG : List Nat := [0x29, 0x29, 0xb, 0x3, 0x1, 0x29, 0xb, 0x3, 0x9, 0x1, 0x9, 0x3, 0xb, 0x9, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x212121010101, 0x232323010101, 0x2b2b2b010101]
def goalM : Nat := goal_318 &&& dom_318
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_318 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_318 goalM u ys) : RunD dom_318 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_318 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_318.map (· &&& dom_318)).sublists.all
  (rootCheck dom_318 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_318 roots_318 goal_318 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_318

theorem low_318 : Lower dom_318 roots_318 goal_318 4 := S_318.noCircuit

def dom_419 : Nat := 0x303030303030303
def goal_419 : Nat := 0x301030100010302
def roots_419 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_419 : Lower dom_419 roots_419 goal_419 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 0, 1)] (by decide +kernel) (by decide +kernel) low_17

def dom_426 : Nat := 0x300000003
def goal_426 : Nat := 0x100000002
def roots_426 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_426
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(0, 32), (0, 1), (33, 1), (33, 32)]
def r1sG : List Nat := [0x0, 0x0, 0x21, 0x21]
def r2sG : List Nat := [0x20, 0x1, 0x1, 0x20]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x212121010101, 0x212121202020]
def goalM : Nat := goal_426 &&& dom_426
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x456487dd2e0dd5bd14b99d45
  | 3, 0 => 0x93440470456487dd14b99d45
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd242e2
  | 3, 0 => 0x393348e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000020000000240000000400000003
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 34 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_426 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_426 == dom_426) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_426 goalM u ys) : RunD dom_426 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_426 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_426.map (· &&& dom_426)).sublists.all
  (rootCheck dom_426 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_426 roots_426 goal_426 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_426

theorem low_426 : Lower dom_426 roots_426 goal_426 4 := S_426.noCircuit

def dom_427 : Nat := 0x3000300030003
def goal_427 : Nat := 0x1000100010002
def roots_427 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_427 : Lower dom_427 roots_427 goal_427 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000000030000, 0, 16)] (by decide +kernel) (by decide +kernel) low_426

def dom_441 : Nat := 0x30300000303
def goal_441 : Nat := 0x30100000302
def roots_441 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_441 : Lower dom_441 roots_441 goal_441 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30000000300, 0, 8)] (by decide +kernel) (by decide +kernel) low_426

def dom_451 : Nat := 0x303000003030000
def goal_451 : Nat := 0x301000000010000
def roots_451 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_451
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(49, 57), (24, 56), (25, 57), (49, 48), (24, 16), (17, 16), (24, 57), (17, 57), (24, 48), (25, 56), (49, 56), (17, 48), (49, 16), (25, 16), (17, 56), (25, 48)]
def r1sG : List Nat := [0x31, 0x18, 0x19, 0x31, 0x18, 0x11, 0x18, 0x11, 0x18, 0x19, 0x31, 0x11, 0x31, 0x19, 0x11, 0x19]
def r2sG : List Nat := [0x39, 0x38, 0x39, 0x30, 0x10, 0x10, 0x39, 0x39, 0x30, 0x38, 0x38, 0x30, 0x10, 0x10, 0x38, 0x30]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x111111101010, 0x181818101010, 0x191919101010]
def goalM : Nat := goal_451 &&& dom_451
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
  | 0 => 0x1409a356fead0152
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfcf46c700c5ff3a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_451 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_451 goalM u ys) : RunD dom_451 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_451 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_451.map (· &&& dom_451)).sublists.all
  (rootCheck dom_451 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_451 roots_451 goal_451 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_451

theorem low_451 : Lower dom_451 roots_451 goal_451 4 := S_451.noCircuit

def dom_453 : Nat := 0x3030303
def goal_453 : Nat := 0x10302
def roots_453 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_453 : Lower dom_453 roots_453 goal_453 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202, 0, 1)] (by decide +kernel) (by decide +kernel) low_16

def dom_456 : Nat := 0x303030303030303
def goal_456 : Nat := 0x301030100010302
def roots_456 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_456
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(0, 32), (0, 1), (49, 57), (0, 16), (24, 56), (25, 57), (0, 8), (33, 41), (25, 9), (24, 8), (17, 1), (49, 48), (24, 16), (17, 16), (33, 1), (33, 32), (0, 9), (33, 57), (24, 57), (0, 48), (17, 57), (0, 40), (24, 40), (17, 9), (33, 40), (25, 41), (33, 48), (24, 48), (25, 56), (49, 56), (17, 48), (49, 41), (24, 9), (33, 9), (25, 1), (49, 16), (25, 16), (25, 8), (49, 32), (49, 1), (0, 41), (0, 56), (17, 41), (17, 56), (33, 56), (24, 41), (49, 40), (17, 32), (33, 8), (33, 16), (25, 48), (17, 8), (24, 32), (24, 1), (49, 9), (25, 40), (0, 57), (17, 40), (25, 32), (49, 8)]
def r1sG : List Nat := [0x0, 0x0, 0x31, 0x0, 0x18, 0x19, 0x0, 0x21, 0x19, 0x18, 0x11, 0x31, 0x18, 0x11, 0x21, 0x21, 0x0, 0x21, 0x18, 0x0, 0x11, 0x0, 0x18, 0x11, 0x21, 0x19, 0x21, 0x18, 0x19, 0x31, 0x11, 0x31, 0x18, 0x21, 0x19, 0x31, 0x19, 0x19, 0x31, 0x31, 0x0, 0x0, 0x11, 0x11, 0x21, 0x18, 0x31, 0x11, 0x21, 0x21, 0x19, 0x11, 0x18, 0x18, 0x31, 0x19, 0x0, 0x11, 0x19, 0x31]
def r2sG : List Nat := [0x20, 0x1, 0x39, 0x10, 0x38, 0x39, 0x8, 0x29, 0x9, 0x8, 0x1, 0x30, 0x10, 0x10, 0x1, 0x20, 0x9, 0x39, 0x39, 0x30, 0x39, 0x28, 0x28, 0x9, 0x28, 0x29, 0x30, 0x30, 0x38, 0x38, 0x30, 0x29, 0x9, 0x9, 0x1, 0x10, 0x10, 0x8, 0x20, 0x1, 0x29, 0x38, 0x29, 0x38, 0x38, 0x29, 0x28, 0x20, 0x8, 0x10, 0x30, 0x8, 0x20, 0x1, 0x9, 0x28, 0x39, 0x28, 0x20, 0x8]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x111111010101, 0x191919010101, 0x212121010101]
def goalM : Nat := goal_456 &&& dom_456
def NN : Nat → Nat
  | 2 => 2
  | 3 => 9
  | 4 => 77
  | 5 => 173
  | 6 => 49
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x779034533f251e5a
  | 3, 0 => 0xf05d15babcb6c4e99935b2ac8cf1b6728b8e8d6081341db34d3d02db35f60c431a0b32fe
  | 4, 0 => 0xcbfcd3adc3447f99c2aeefc8c2728d77bd1295dfbbded274bba98313b0d35263afe5256aaf026e63ae9734cba9994c7ba4feb3319d1365239c6128009b773ea499306b3a94f67a419123d5dc907ea8ba8b07a627879e407e86eb878386e43cda86c9662f8283da337f83f3da7d6fc8dd764886f075a3259a71f8364471632a456ee281346ecb45336e4dd9e367e1b39f653ab94c602053015e5c1e415d8743f25b3f6266580d08a2579b8a9c5468c4fb4a6daa0c4683787944afa6e14161b8f74043a7803bf8970f3bb0b1573a1e462b2fc3d67e2f39f64627aac369237c198b1d0c36df10dc23ee0a7eced20a7c0ffc07a56ec206cec4e20681b441045780d8
  | 4, 1 => 0xfaa8afadf3ca14a2f3c3a86bee60f2baec86a1d6ea15fd79e90ee2f9e6c80f8fdeb4734cda1d9d42d6269ce9d1668d70cd7496b3
  | 5, 0 => 0x62758aac61bb86cc5fcf2c2b5f630b2e5e9075385e5c1e415deafdfd5b9a1f3858c0403d553d1317539978f552c22d4151ef252d515a192e4e4b5c834c144b264b74d6a84a106ac1494440e64673187b4521dd694161b8f73e65d9bd3cfcc6f13bf8970f3b30cef43620e8f134602ee133faaf5533bb962f30f0e38e30bbeb3a2f34d6e02dd689382d99a3152af4ec4c2a1a7095298564962874433b2513f6f4244810ea2232b46b1d9608fd1b0c3b081994780218bfe20616601a5513baa4b41266b5ce123a719611a56597106df9351014174e100a31cc0f0ab3ed0e53a7fc0c8aff4c08d381fc0817a54a07b5b7f707aec151045780d803c274d9029b51ac
  | 5, 1 => 0xb920fb4cb70b9ecdb6689adfb633c8a0b59604e9b57a6de6acc6caaaac4fce8eabf3c296aaf655e1a9c7bcf2a71382f5a6e132c9a6adf48ea25bee75a1311d4aa05f2b289e8f83199d23ae589a808ec7982bacb496d6ad9d931146699249d76f91e8c65690dbf165901b45928fb85ef08d2678a28ccd57a88c7985568c384ba98b5594a28a191dab8986efbe898411ac85921be8841f0dfe83acf03d82b32c5281b433a47c044f7e7b6e2d8d7aee1c947a9c3b6b79d705917929908176a457e6758bbaa27581d520753b451a73e18c1b7113bde06ee98a776c3f0eff6aa3db346828f6d26724a8b466b28af3661d7ef4656a3226650016b3633eadc263376319
  | 5, 2 => 0xfff28ed2faf8d490f9266a8cf7bd57c0f75f6147f599afc6f56c5084f1f128aaf12f503defa5ea61ed15e3d2ece8a8b7eb759acdeb1d4000eaab0978ea883401e821c88ee6d1f511e6c80f8fe57352ace2631d89de7395badc8a3fe3d6b06c95d535e4d3d4f2b9fdd3dba2fad309df2fd01b7e88cfd82178ce7b3583cde62984cca42286cc927d67cc6c3eaacab25ca0c912139bc1ef0477c0b7285cbf8fda99beface9abdee9c71bd03f535baf005c4b9b6074b
  | 6, 0 => 0xfda35008f75f6147f4ab274ae5c35109e5802633e4690f30e317269de0a8eabee013debfde7395bad1b6b253d1449492cc1ad44fc6c134d6c675e24dc1a5f095bd5436e0bc812eccb301d67babf3c296a657e492a0b2f2909be300d894ac7a34861926d87ccc7b357b31476a77b214ea771d08eb6ee98a776d2d5b4b5ffe5a235ed02edf55af499f51ef252d515a192e4d8a33274b3af45d4a0b00a73f23ddef3aad8827390d3f222a21e438244810ea20a183841d2251041960ee320b8640c604368577
  | 7, 0 => 0xe2441e89bc812ecc4b3af45d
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
  | 2, 0 => 0x42008e8d2
  | 3, 0 => 0x7ce9937e84699c1a00c03f424f1184378d919bf5084da21186fd5213
  | 4, 0 => 0x68a94124687cc8047ea8e0d468a0a0446cd141446c7cc80468a941046c7cc854505060546864a04478d118c47ed14134547c685468a942146cd0c9445464a054
  | 4, 1 => 0x7ea0e0d47aa941c468acc944787cc84468a0f8046868a0043e64605478d8f99468a8c8e4548c2834687068c47ed119443e70c80400d15213687c68c46864a0c4
  | 4, 2 => 0x7e64a054687cc87478a0f8447ecd41c468b4c944507c605468bd523468a9181478d941f4345060547ed0a0d468c9414468a908d468a94134548ca0547e8cf854
  | 4, 3 => 0x467c6054325028446a7cc8c47ea0a0547ea121c46888c8c47ea0e0c478a94a347ef1a234688ca0c400fce0d3688cf8047ea1314454506854687cc894467c2844
  | 4, 4 => 0x68a0a004325060546ea8c9443e642804505028447ed0f8d4688cf8447ed0c9446cd119f4685068c47ea0e1946864a00478a91854
  | 5, 0 => 0x5ca8f9a0aad152832515fb4507ccab45468a0d578d141f18a01fb450511a2a509cfab454a519f57ed0d1928ad0f9c32315d2a3e642abf68a941f568a8f990ca015192815003f3e642a3f68a8d145
  | 5, 1 => 0x54a0f990aa00f990a11002a50502a34548cf8555468c940aafcf9a32155a2a50706abe68a9414568c551f32b05a2a3e65551f3214128078d1523400d119f188d151928455a2a447ccab4627cc8c5
  | 5, 2 => 0x82d15283ead19aa50715db4547ccab968a8f99574d0f9918a01a1928311a315090fab462a0f8c500d0f99008fda1f36655a2a5264a2aa3e64283568c151f32ad0f9918295a2a507c32bf687cc945
  | 5, 3 => 0x7ed0f9930ad0f9a3201403f3e70ca3454a5414568a942628a00f9918151fb43e6402bf687cc955547cd990aa01a2a3e350f9a321422b45464a05500d151928801fb43e65151f32502abf68a919f5
  | 5, 4 => 0x78d0f9a18a01fb434511a2a507062bf68a8c94500d9a1f3280151f32151a283e64628068a0a0c400d151c1a8d0d1928315a2e5464a2bf68b8f99562a8f9a0aaf1a2a467d5a2f547ccab4547cc815
  | 5, 5 => 0x687cc9418ad15192c515a2a32507abf687cc9657e7ce1a32a7cd191815572a3e642ab45aa8f99568a8c941aad1528281540343e6422345464b94500fda283e8e9a2a3451551f32542ab454a121c5
  | 5, 6 => 0x7ed141f34ad15284a7d5fb454a0a2b43e6460b500a941f0a8d9a1f3465402a34502a3458a8f99568c55233eafd51f32155e34547c6ab454a0e19578a949f32af1a2a32515a2a507c0abf78d0f995
  | 5, 7 => 0x7ed189f32b05fb43e655e2a52a0fab43e64a8c578a94263eafde34507d5a1f32302aaa3e68282500d0f99188d152828355e2a3e642aaa3e64b05500d181f328d15233e315a2a407ccab43e68c845
  | 5, 8 => 0x687cc8c10ad151928315fb43e6462b4607cd19568cd52828a01a2a446500343e680234547cc80570d151f32ad171f32314034548ca2007ed119f454a0f9a0aad18aa3e35551f321422b462a8c945
  | 5, 9 => 0x74d151928a01a2a28351fba687cca8068a0e0c478d0f9918a01fb43251203f687ccabf68c541f57ed151f32a015233e1518aa3e642a8068a0f8c4687cc9718ae9a1f34315e2a507c2a806868a0c4
  | 5, 10 => 0x3154a0f85568a0f9a18ad152848515a2a505062bc68a8f99500d169f328d172a34515a2a3e680abf687cd1857ed0f9e32a00f9a18151faa3e70caaa3e646055
  | 6, 0 => 0xe9a2a3e65400068a8c9440001fb43e65003462a941f50001a2a3e691a31547cd19668a8f9c34658000687cd0c400d151f3231400068a919f400d18aa3e65403c68a941f578d151f34658034547ce19500d15283e695fb4547cd196
  | 6, 1 => 0x1a2a3e65003462a8f9a50001a1f32310034547cd99500d15293e654034547cc94500a8f9a3215403c68a8f9a500d15283e65400068a9414400d151a3251403f687cd195000151f3215003f68a8f9a500d172a3e695a2a3e68c8c6
  | 6, 2 => 0xf1a2a3e654034547cc9650001a2a507d0034547cc97500e9a2a3e695a2a3e68c8560001a2a345100007ed0f9a400fda2a3e6540343e68c8c500d172a3e655a2a3e6cd19600d151f32555a2a527cd19668a8f9a32518034547cc855
  | 6, 3 => 0x547cd054
  | 7, 0 => 0xd151f34654034547cca0068a8f9a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0000000c000002000200030003004000400040004000303000003030000c0c0000000000030000000300000080800000c0c00010100000101000000c00000c0c0000030000000300000000c0c0c0c0000000303000000000000c000c00000000010101010000000000c000c00000000000303
  | 1 => 0xc000c000c000c0300030003000000c000c0000000c0f00030000000000c0000000c0000020202020202020240404040404040501010101010000404040400000001010000010100004000400040004000300030003000300c000c000c00000300030002000200c000c0000000003000200030002
  | 2 => 0xc0c0c000c000c0303020203030202c0c04040c0c000303010003030100c0c000c0c0c000303000003030000c0c00000000000302030203020302c080c080c000c0302030200000000c080c000c080c0302000003020000c040c040c040c0701030103000300c040c040004000701030003010300
  | 3 => 0xc0c0c0c0c0c000303030303020302c0c0c0c0c08000303030303000300c0c0c0c0c00000303030302020202c0c0c0c0404000303030301000100c0c0c0c000c000303030300000303c0c0c0c00000c0303030300000000c0c0c080c0c0c0b03030203030000c0c0c000c0c0c0303030003030000
  | 4 => 0xc0c0c0c0c0c0c0303030303030202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa48ccc8e0902c04b4bdfcae5bbeccf10003000029004b1031302052bc0cb00310020502c0800000000000000001031302052bc0cb10003000029004b1031302052bc0cb1031302052bc0cb7bcaf355afd377b6bcac355ad437304b420351a4413301302301086d125b3088f0040b9244b10003000029004b
  | 1 => 0x4b420351a4413304b420351a44133010003000029004b0000000000000004b420351a441330ecfdcfef792eda41302301086d125b030200108441210000000000000000030200108441210030200108441210b4bdfcae5bbeccfa4bdccae592ec84a4bdccae592ec8484350caa502c884a4bdccae592ec84
  | 2 => 0xcf460fdba441b34efffcffffd6ffb4efcecfdfad43f34efcecfdfad43f34efffcffffd6ffb4efcecfdfad43f3484040c8a0000804efffcffffd6ffb4cf770ffbf46dbb484350caa502c884efcecfdfad43f34efcecfdfad43f345b423351a6d137b4b420351a44133010003000029004b4b420351a441330
  | 3 => 0xefffcffffd6ffb4efffcffffd6ffb4efffcffffd6ffb4cf770ffbf46dbb4cf770ffbf46dbb4ecfdcfef792eda487370cbad46da9487370cbad46da94a4bdccae592ec8494353caa52bc8cf84350caa502c88484350caa502c884efffcffffd6ffb4efffcffffd6ffb4efcecfdfad43f34efcecfdfad43f34
  | 4 => 0xefffcffffd6ffb4efffcffffd6ffb4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x600184c083808022009c0000740a41680584c08b809ef9e5e783e1c7c3690e54083608081ac9652383e103c086925a7828147c2e99c06001608241c7980e70081c74343080c40000c40386b00bf0081774a00200180000300884900230081034080b003800003248022009c0000740a86900a700814742
  | 1 => 0xbc97f23b3f703f43807f00b37600b4be97fa7b3f747f63807f00b37600b41001a00301600341602587829745a6e9fda787d68ba59696da587d68b819694da407d6888110061a187c083818a895a203160025043680dc4c08fc0b41680584c08b80943480c44c08cc0341480404c088801026009c4c087c0a
  | 2 => 0xbcd7f23ffff0bf41663f9ffe9f7dbe796da587d7eb83db8f5a387d7e3a7c5169a587c1eb83d1061a187c1e383c1041a007c1e0834be97fa7b3f747f6bc97f23b3f703f43807f00b37600b4bc97f23b3f703f41001a0030160034fdfff7bffffbbfdfddff63ffff8bf5796ff58ff7eb8bdbcf7f3bffff3bfc
  | 3 => 0x796ff58ff7eb8bdffdffe7ffffcff7794ff40ff7e88b5fddff63ffff8bf5794ff40ff7e88b57f4ffc7ffffcdb7796ff58ff7eb8bdf9dff60ff7e8af5796ff58ff7eb8bdffdffe7ffffcff7fddff63ffff8bf5794ff40ff7e88b5bef7fbfffff7ffe3867f18ff7e38bcbcf7f3bffff3bfc3867f18ff7e38bc
  | 4 => 0xfdfff7bffffbbfd7f6ffdffffffdbf
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840000510600144100051020008418002104000840c00210200084000000060000014000004000000c0000020000004000000
  | 1 => 0x212480c08d1020124410049103012440000e102002841800a104002840c00a10200284000091000018418006104001840c006102
  | 2 => 0x3849203e01481a805206
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 66 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 2 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 66 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 66 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 66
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
  | 3 => 13
  | 4 => 153
  | 5 => 397
  | 6 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x66fe95a3
  | 3, 0 => 0xf8ebd424ec12eaf0e9d175d8db5c62dbd322848fc8c814e2b5db1700ae9734cbac46b0ef466154f23f1d72bd29bbf09e209057aa
  | 4, 0 => 0x74e563e9737a9e3a7308f56d7113bde06f6cd9076ee98a776aa3db346828f6d267130e6065d872f664e0627a63a9cd71633a65326145290c5fcf2c2b5f4200605b26043b5b0a355d5af0739a59498e745718ab75553d131752e1b0a15288facf5212c60151fe452a51ef252d515a192e4ef5e8124b3af45d4749efcc466154f2449b78653f1d72bd3d6102513c4f292a3bd9edf73aad88273a1b46913a0cf416359af85a35523f583140b86d2dd689382d99a3152d0497162a21e43827ea30cb201b568a1e4a7cae1e07cd8f1b0c3b081a91527d19947802176931cc15088de21481e835100a31cc0ff317040f90bcd00a27f31e0404785e03c274d9028cb558
  | 4, 1 => 0xd9276f9dd8e4fa97d85d236cd535e4d3d219f445d0faeb69d0235506d01b7e88cef430f3cd6fe197cc36ef49cab25ca0c866112fc5827d39c4d30f0fc21598f3beface9abdf3bbd7bc904ec9bc812eccbb55894eb25b72a4aed51c1bad41c3d8acc19320abf3c296abcb4bf5a88817efa8020b71a7f30bf0a6e454dba6e132c9a5a4acf7a4b223e5a36337dfa34114589a8a24399a55e01d98d1548c982bacb497faabb99619b3ce953b79d293114669927c3a6a8febe8c08fd289ba8d881f268cebefae8c388d0189114e688899d72e8843e85685e792fb845375577ed49a557d1ab84b7b6e2d8d7b31476a7a9c3b6b79fba53878e426167581d52075086024
  | 4, 2 => 0xfff316f9ffcd8371fda35008fd01e134fcd45a83f8eb545af8af34c4f8674992f794b39cf7791c99f53d228cef65aac3ee88f1bced15e3d2ec410983eaab0978e882e08be821c88ee64e9a93e5c35109e43f645ae3b15823e0a8eabee013debfdc8a3fe3
  | 5, 0 => 0x293a545827bf46a327362e18271e830926a2476f267c9eec2575603c22506cfd20a4d06720a183842081fd481f95b6f61e98a72d1e7224811ded49871d775f0b1d3b8f781d3606b21ca0fab31be03e331b871d391af2113a1a0f5a3319828b131960ee3219606b3218d2e33c18cb5f3318c9f0421840b54f183dd73d17c40126170fc3701637b01015e8420c15885f8013f899fe13af89f7131a7df8131a218e12f70a7712235c1c1138b53d10e37cf6105354b20fbf0fb50ec248700ead7f5f0de264c90b8640c60a4b450209a7e2250983b6440912d6260887aa1907e3561205eb7cd005d474440463119103c0f22f02f472a6024d2fa0021ece2c00dbb1d3
  | 5, 1 => 0x50a55741509a684a4f8735eb4f70eded4f2d943b4ebfb7024e42ed5c4d8a33274c3f8ea94c1f090f4c0dfc714b3af45d49a9cb5548bcf289486fccdc481a87d647dac0dd467db1b545ca4f0845c5645e458532cd4528f42844ed8e314449026542a3106f422b99354202044340cf2ac53f91421b3f5767bf3ee549fe3e2a87833e1f43cc3cf39e253bc5daf33b919cd93b80903b3aad88273a7651ee3a306bfc390d3f2238818283384d8d8d384cb2d937827f2237248706365ad07c3644bbf335cd4886358bdcf23511aa23349ee5233461ea42338d673f328b861831fc8d1b30a9ef412f6cb8212f1696812e9a222b2d06ce122bccb11d2a9cc6692a21e438
  | 5, 2 => 0x7ccc7b357c5993c77c4135a17ba26e487b31476a7b1109187b0002d47a5910957a2f605e7941f99277b214ea773aa41b771d08eb743aad157439ebc4742d183d73936a0f7365089b72d780a5726562e47028b54d6f1f533f6d42099f6d2d5b4b6b2dad526b0f036068d364586866de22666f31416663de566653552765da254263b8742b63ac7f8e62a03237624f615f624bdcb6620f913360f54a39607616e25ffe5a235fbb00715e91e7095e86bfcf5e6a22215d34fb145cd2d65f5c9fef155c5665db5c2f2b375aecb77e5accffff59d76be659644ff157cbd92c569904c55603f8c655af499f557afa675320db9f531b4e3b52e4b09652865166522d2142
  | 5, 3 => 0xa657e492a5923891a41ec6b2a342c78aa291e44ea2746a45a1f029b0a0f43727a0b2f290a07954f69fe05c9a9e4d08819c9c2a5a9be300d89a2f1912996d66899905811299050a939877f9039864bd7897e881de978d478d96d16adb966886e295ca785c94cab11c94ac7a34948e39d5927c3a6a91c837b79025865a8fa600938ebd997a8e7c41218de735228bc22bd88ac8c5828971924c8855fddf88127bcf877dea7f8701a39e861926d884f5c46684cd895a84a9a0b18460b867843d44e683f274d18369968b8364ecdb8351eba582f815848263098581f7d336817738c381054a2480c66e4480b833fa7ff3b9ce7ef16bdc7e5faff27e453e777e419396
  | 5, 4 => 0xce4b07accd9ca04acce44d14cbc949ddcb1da655ca4b626ac9f514cdc9ea9485c930177fc9227ed7c7c704b3c6fc9acdc6c134d6c5252315c514960dc4fe8184c4daae82c445a283c42aeb05c34fff0bc319f472c2755bc0c1eb91b0c1454ba9c12b0e64c073ceaac005f171bf75b0cbbdd60c7bbd85c918bd5436e0bc904ec9bc812eccba8676aeba73446fb960c245b6cb6d3cb66f2e97b60f79e5b5eff3a9b42f25cdb34efc28b301d67bb2c911fbb2156534b0ec79fcb0c00cbcb09da22eb0948c75af657e3baecee493ae39d894ad34970eabf55509ab76a66bab0dfafdaa476c61aa234bbaa992ed48a88817efa81ab3c3a81a30c3a78524c4a779a797
  | 5, 5 => 0xf56b3611f51da3e7f4d74485f4ab274af493ead3f43e4ff3f418f95df3a943f4f20ff41ef20ca8b3f0c956c4f0035713ee88f1bced9fce36ed8a1f23ed6d0d42eca4c38eec463d43ebe4acd6eae8f0c8ea6d30a1ea53e4c9ea4ad0d7e9a67d0fe986c590e8ea8fa2e880de8ae81e1582e7a516dae77a05cee696591de5fc61cde5c35109e5802633e552ca56e4bdbe57e4690f30e41dbb14e30f38c1e2f82988e2a2e482e2441e89e17bf2d2e14016f7e0e6e6d3e0a8eabee0658daee013debfdf542ddbdefa61cfdd052214dcfcb2eddc553dcfdc0e6292d9ad1891d7998f96d776b81ad612712fd1b6b253d1449492d0faf3d3cfb05c90cf9a06cfceb5e33b
  | 5, 6 => 0xfff316f9ffcd8371fe2d3a6cfda35008faadd67ffa86b6cffa435d1df9e772e3f9584030f90e4ac0f8af34c4f613c3c9f5efdb20
  | 6, 0 => 0xf90e4ac0f707844ff6c42a9def87ce05ed8a1f23ec842493e6edfe21e2441e89d1013ae0cf9a06cfc7c704b3c5252315c12b0e64a9b5648ea81ab3c3a28f6af287c810518493494f83f274d18364ecdb7e4193967b72395c7439ebc45fbb00715ed05992557afa674fe4d3f54c0dfc713511aa232f6cb8212a9cc6691ed13a7d1a6e1707154abdc212ac3a620b4315f0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1c
  | 3, 0 => 0x217df84e81f7df71c883
  | 4, 0 => 0x2d450a2554497c970b6cb7c05095cb3895498131db28271c29c7095560d40db00b5ce0137db7d484f6ce25c1ce1142cf
  | 4, 1 => 0x8953d184f0d171f7197d52916d86086d772070f6c72db70924925c80d39744e49718f01c39f71f80a6cb64a0dc70f706
  | 4, 2 => 0x311a8541c338e39f45c61d25544b300390795
  | 5, 0 => 0x10f1c61800002430062c33552c76dd0c645b24749b0031000430012476c01155402433800402d32462970092c91153c3
  | 5, 1 => 0x5010443c33c300a1826090c414e24518f4490c90d41cf01501c24a64429528600000154060b0c90030405440c61800c0
  | 5, 2 => 0x42dc0c004b6061cf6ca00554f1040c10040400c31c10db35938d0090030001400d20c40492496ca1476c00002c300b
  | 5, 3 => 0x2400003845432802cb0490003c304b2d118528a5431802815476c06c00402490c71806ca01500b1db24024400005c240
  | 5, 4 => 0x1c154b6c435c10e1000035404842805d150100f25c2402c60000ca2cf0c70090c35050cf04024b00654b0c00030c76c3
  | 5, 5 => 0x2c11406c729b24a0c370a0031412c301c0030c03c419738b0c01db00a0c33404c018304604f5cf00e2490c03c00090c0
  | 5, 6 => 0x310a18a0400400032c0
  | 6, 0 => 0x31030000c00000040001800030060c40c0000000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_17 roots_17 5 s ws hint
  | 1 => checkCutEntry dom_237 roots_237 4 s ws hint
  | 2 => checkCutEntry dom_419 roots_419 6 s ws hint
  | 3 => checkCutEntry dom_427 roots_427 5 s ws hint
  | 4 => checkCutEntry dom_441 roots_441 5 s ws hint
  | 5 => checkCutEntry dom_451 roots_451 4 s ws hint
  | 6 => checkCutEntry dom_453 roots_453 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_456 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_237 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_419 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_427 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_441 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_451 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_453 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_456 goalM u ys) : RunD dom_456 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_456 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
private theorem z4_72 : ∀ i, 72 ≤ i → i < 77 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 77 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
private theorem z5_96 : ∀ i, 96 ≤ i → i < 120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 96 = true)
private theorem z5_120 : ∀ i, 120 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 120 = true)
private theorem z5_144 : ∀ i, 144 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 144 = true)
private theorem z5_168 : ∀ i, 168 ≤ i → i < 173 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 173 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 49 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 49 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
def RootG (s : Nat) := ((roots_456.map (· &&& dom_456)).sublists.all
  (rootCheck dom_456 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

theorem noCircuit : Lower dom_456 roots_456 goal_456 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_456

theorem low_456 : Lower dom_456 roots_456 goal_456 8 := S_456.noCircuit

def dom_511 : Nat := 0xc0c0c0c0c0c0c0c
def goal_511 : Nat := 0x4000400040c08
def roots_511 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_511 : Lower dom_511 roots_511 goal_511 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 2, 3)] (by decide +kernel) (by decide +kernel) low_51

def dom_532 : Nat := 0xc0c00000c0c
def goal_532 : Nat := 0x400000c08
def roots_532 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_532 : Lower dom_532 roots_532 goal_532 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80800000808, 2, 3)] (by decide +kernel) (by decide +kernel) low_50

def dom_617 : Nat := 0xf0f0f0f0f0f0f0f
def goal_617 : Nat := 0x305030500050f0a
def roots_617 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_617 : Lower dom_617 roots_617 goal_617 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_128

def dom_624 : Nat := 0xf0000000f
def goal_624 : Nat := 0x50000000a
def roots_624 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_624
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(0, 32), (0, 1), (2, 3), (2, 34), (35, 3), (35, 34), (33, 1), (33, 32), (0, 34), (0, 3), (2, 1), (2, 32), (33, 3), (33, 34), (35, 1), (35, 32)]
def r1sG : List Nat := [0x0, 0x0, 0x2, 0x2, 0x23, 0x23, 0x21, 0x21, 0x0, 0x0, 0x2, 0x2, 0x21, 0x21, 0x23, 0x23]
def r2sG : List Nat := [0x20, 0x1, 0x3, 0x22, 0x3, 0x22, 0x1, 0x20, 0x22, 0x3, 0x1, 0x20, 0x3, 0x22, 0x1, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x212121010101, 0x232323010101, 0x232323030303]
def goalM : Nat := goal_624 &&& dom_624
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc051c5d5
  | 3, 0 => 0x41256d010fd0dafe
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
  | 0 => 0xf00000000a0000000a50000000500000000f
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf0f0f0f00f0f0f0f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa9a95656a9a95656
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 36 (i % 16)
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
  | 2, 0 => 0xeba8bc99
  | 3, 0 => 0xeba8bc99a0489875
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
  | 0 => checkCutEntry dom_426 roots_426 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_624 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_426 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_624 == dom_624) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_624 goalM u ys) : RunD dom_624 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_624 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_624.map (· &&& dom_624)).sublists.all
  (rootCheck dom_624 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_624 roots_624 goal_624 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_624

theorem low_624 : Lower dom_624 roots_624 goal_624 4 := S_624.noCircuit

def dom_625 : Nat := 0xf000f000f000f
def goal_625 : Nat := 0x500050005000a
def roots_625 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_625 : Lower dom_625 roots_625 goal_625 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0000, 0, 16)] (by decide +kernel) (by decide +kernel) low_624

def dom_643 : Nat := 0xf000f000f000f00
def goal_643 : Nat := 0x300030000000f00
def roots_643 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_643
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (25, 9), (43, 41), (26, 10), (24, 8), (42, 10), (27, 11), (43, 11), (58, 56), (59, 57), (42, 40), (24, 57), (24, 40), (25, 41), (42, 41), (26, 11), (26, 56), (42, 11), (42, 56), (25, 11), (25, 56), (43, 57), (58, 57), (24, 10), (24, 9), (27, 57), (59, 41), (43, 10), (43, 9), (58, 10), (27, 9), (59, 11), (59, 56), (27, 10), (25, 8), (43, 40), (42, 8), (26, 8), (58, 40), (26, 57), (24, 11), (42, 57), (24, 41), (42, 9), (26, 9), (58, 41), (25, 10), (27, 56), (43, 56), (27, 41), (58, 11), (26, 40), (25, 40), (59, 10), (59, 9), (27, 8), (59, 40), (58, 8), (43, 8), (26, 41), (58, 9), (27, 40), (59, 8)]
def r1sG : List Nat := [0x18, 0x19, 0x19, 0x2b, 0x1a, 0x18, 0x2a, 0x1b, 0x2b, 0x3a, 0x3b, 0x2a, 0x18, 0x18, 0x19, 0x2a, 0x1a, 0x1a, 0x2a, 0x2a, 0x19, 0x19, 0x2b, 0x3a, 0x18, 0x18, 0x1b, 0x3b, 0x2b, 0x2b, 0x3a, 0x1b, 0x3b, 0x3b, 0x1b, 0x19, 0x2b, 0x2a, 0x1a, 0x3a, 0x1a, 0x18, 0x2a, 0x18, 0x2a, 0x1a, 0x3a, 0x19, 0x1b, 0x2b, 0x1b, 0x3a, 0x1a, 0x19, 0x3b, 0x3b, 0x1b, 0x3b, 0x3a, 0x2b, 0x1a, 0x3a, 0x1b, 0x3b]
def r2sG : List Nat := [0x38, 0x39, 0x9, 0x29, 0xa, 0x8, 0xa, 0xb, 0xb, 0x38, 0x39, 0x28, 0x39, 0x28, 0x29, 0x29, 0xb, 0x38, 0xb, 0x38, 0xb, 0x38, 0x39, 0x39, 0xa, 0x9, 0x39, 0x29, 0xa, 0x9, 0xa, 0x9, 0xb, 0x38, 0xa, 0x8, 0x28, 0x8, 0x8, 0x28, 0x39, 0xb, 0x39, 0x29, 0x9, 0x9, 0x29, 0xa, 0x38, 0x38, 0x29, 0xb, 0x28, 0x28, 0xa, 0x9, 0x8, 0x28, 0x8, 0x8, 0x29, 0x9, 0x28, 0x8]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x181818080808, 0x191919080808, 0x1a1a1a080808]
def goalM : Nat := goal_643 &&& dom_643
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
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
  | 3, 0 => 0x30e1cfe3
  | 4, 0 => 0x65ab6c1c30e1cfe3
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
  | 0 => checkCutEntry dom_111 roots_111 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_643 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_643 goalM u ys) : RunD dom_643 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_643 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_643.map (· &&& dom_643)).sublists.all
  (rootCheck dom_643 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

theorem noCircuit : Lower dom_643 roots_643 goal_643 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_643

theorem low_643 : Lower dom_643 roots_643 goal_643 5 := S_643.noCircuit

def dom_645 : Nat := 0xf0f00000f0f
def goal_645 : Nat := 0x30500000f0a
def roots_645 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_645 : Lower dom_645 roots_645 goal_645 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_114

def dom_649 : Nat := 0xf0f00000000
def goal_649 : Nat := 0x30500000000
def roots_649 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_649
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(33, 41), (43, 41), (42, 34), (35, 34), (33, 32), (42, 40), (33, 40), (35, 41), (42, 41), (33, 34), (35, 32), (42, 32), (43, 34), (43, 40), (35, 40), (43, 32)]
def r1sG : List Nat := [0x21, 0x2b, 0x2a, 0x23, 0x21, 0x2a, 0x21, 0x23, 0x2a, 0x21, 0x23, 0x2a, 0x2b, 0x2b, 0x23, 0x2b]
def r2sG : List Nat := [0x29, 0x29, 0x22, 0x22, 0x20, 0x28, 0x28, 0x29, 0x29, 0x22, 0x20, 0x20, 0x22, 0x28, 0x28, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x212121202020, 0x232323202020, 0x2a2a2a202020]
def goalM : Nat := goal_649 &&& dom_649
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf1948099e93d2bcdba656e52725fcac52977382d1858cab8
  | 4, 0 => 0x2977382d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3547f53ac1e64f567a33
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0a00000000f0000000000c0c00000000c0000000000a0a00000000505000000003030000000000f00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb926fdaeb926f6db0924025146d9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x61e361e3120c00000183fe7cedf39e1c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_649 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_649 goalM u ys) : RunD dom_649 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_649 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_649.map (· &&& dom_649)).sublists.all
  (rootCheck dom_649 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

theorem noCircuit : Lower dom_649 roots_649 goal_649 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_649

theorem low_649 : Lower dom_649 roots_649 goal_649 5 := S_649.noCircuit

def dom_650 : Nat := 0xf0f00000f0f
def goal_650 : Nat := 0x30500000f0a
def roots_650 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_650
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(2, 10), (0, 32), (0, 1), (2, 3), (2, 34), (0, 8), (33, 41), (43, 41), (42, 10), (43, 11), (42, 34), (35, 3), (35, 34), (33, 1), (33, 32), (42, 40), (0, 9), (0, 10), (2, 11), (0, 34), (0, 3), (0, 40), (2, 1), (33, 40), (35, 41), (2, 32), (42, 41), (35, 11), (33, 3), (42, 11), (33, 34), (2, 8), (33, 9), (35, 1), (43, 10), (35, 32), (43, 9), (42, 32), (43, 3), (43, 34), (43, 40), (42, 8), (0, 41), (0, 11), (2, 9), (33, 11), (2, 40), (35, 10), (42, 9), (33, 8), (35, 9), (42, 3), (35, 40), (43, 1), (43, 32), (43, 8), (2, 41), (33, 10), (42, 1), (35, 8)]
def r1sG : List Nat := [0x2, 0x0, 0x0, 0x2, 0x2, 0x0, 0x21, 0x2b, 0x2a, 0x2b, 0x2a, 0x23, 0x23, 0x21, 0x21, 0x2a, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0, 0x2, 0x21, 0x23, 0x2, 0x2a, 0x23, 0x21, 0x2a, 0x21, 0x2, 0x21, 0x23, 0x2b, 0x23, 0x2b, 0x2a, 0x2b, 0x2b, 0x2b, 0x2a, 0x0, 0x0, 0x2, 0x21, 0x2, 0x23, 0x2a, 0x21, 0x23, 0x2a, 0x23, 0x2b, 0x2b, 0x2b, 0x2, 0x21, 0x2a, 0x23]
def r2sG : List Nat := [0xa, 0x20, 0x1, 0x3, 0x22, 0x8, 0x29, 0x29, 0xa, 0xb, 0x22, 0x3, 0x22, 0x1, 0x20, 0x28, 0x9, 0xa, 0xb, 0x22, 0x3, 0x28, 0x1, 0x28, 0x29, 0x20, 0x29, 0xb, 0x3, 0xb, 0x22, 0x8, 0x9, 0x1, 0xa, 0x20, 0x9, 0x20, 0x3, 0x22, 0x28, 0x8, 0x29, 0xb, 0x9, 0xb, 0x28, 0xa, 0x9, 0x8, 0x9, 0x3, 0x28, 0x1, 0x20, 0x8, 0x29, 0xa, 0x1, 0x8]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x212121010101, 0x232323010101, 0x2b2b2b010101]
def goalM : Nat := goal_650 &&& dom_650
def NN : Nat → Nat
  | 2 => 1
  | 3 => 15
  | 4 => 108
  | 5 => 234
  | 6 => 68
  | 7 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x10ecfb30
  | 3, 0 => 0xf00418b1e6c9a69ae0046622d34ca89b9ef9f1a675f78750668b82695940173a4463c85242bd21982d5e3e2523d38de60bbe43f809d80e48038116b0
  | 4, 0 => 0x90cdf4ae8e40d6458c7b92e08b0e1aa6818973497d52fb817d2bf9d77b99ce287b3825917a5f31cd78da27bb701423826e4da52f6e1ac3bc6c699eb36b86131766822b2b6290e770615ccb3160021d1d5bcf86ad59e950fd56532605562107ee543ad23e5246fdf8502280b74e168b8348981cbf42cad4294297123d3f5e83563f35111a3d4edb6a3ab9cb5f3989f3cb3953e61338d1d311362233383367d9e632c40899309b80aa2fdf75a92bced4a6254b236e1ea4d6ae1e8ffca71e82abad1cbea0fe1c9c75fd196ac3221427d166103bbcd00ea991210abd327e09af0c8b087042cc08652a22048e743a048a8b0e03a1dfc502e7cd8002b6ab6301725702
  | 4, 1 => 0xf9ae7fa5f7706150f56a826af4d48041f3d856bbf3844cbaf1f2210bf112eb62ed09063dec1fa6eeebe19260e724d3b9e635634ce2e7068de25a4a2fe19aef62dfb4b9b2dad5aeead8ef793ad3c6fc93d24884d1d0965662d044e205cf042ab3ccbea07accbc4c6ccad86acac821c3c9c71fc595c5ea4462b75695abb52f19d3b3bb643ea644231aa1a6a792a02f120a9e87d9d09e079c529c7570a39bc81e1399cb3a6e97e504be9604013695c66e5c
  | 5, 0 => 0x4a30ae8146f337c5448facfa447d47ed442b3cfc4245c8864217b1854144b906411d57363ce057a93c758f5c3b3a1bc33aa437513a60d30a37f9dd8a36835fef35a7287d354e0f9634f5b89233776ce933638ce33301e44c31c1188c2fb8dcb92eb85931294679d82880315627a0772d2783a0082777aec32731591e269656242562fa0f22d1b297227ba1852263a555212602761e9b1e011e86c1e91ac5123119e55808195f53ee18d0f4c7176dbec515b4916c1516937215087676127c9d471221f280115666fe108fc6d1100dc2650fa244c10f89ec240e41376b0de917680d3cfc720a5f43a608d7170408cd17f707ec3f7204aa88330440c65d02916fdd
  | 5, 1 => 0x945aa67c910c2257906f8ded8effe9608df9b6378cf450568ceb4af58c0ce44f8b90bb4e8b5da3988b05154589ffdad689cb77e988f1236f85868af384c0ae468449b9218342666b83399b41823cda2f8144ca3b802cc8f27ffd63e97f3931317f122f877d8003d87cd1474f7c1617117b594d6979feec8f768e99fc768154b07667985275c4007b74ef29017431d4cc71fa59327033dadf6e6617836e4da52f691eedf767f4f86766206b7465229da764008131624796c9615373f360e7b1935f6d3e435f5585e45e0de1d55ddb1fb75bcf86ad5aa4358759a8d03e562107ee55b91caa5324ef7852edca63522203b54ed862644ed5aa104d7670b94b5faed7
  | 5, 2 => 0xd8506e2bd82b0ad1d7e71aebd6ffb9abd659bb62d644d521d5c12630d598008dd5869575d3ded334d2ec9655d2ad075fd27c8c12d1adcc96d10fc3bdd0ea6063d0965662d02e6b1ecf042ab3cea2821ccd9a3decccdd7444c862f11ac7ebbf2dc7ae24bcc26b0825c12fc05fc02ee8ddbe8c7486bc76adbdbbba077aba806a1eba27dbcbb8ddf5c7b755a61db7154f83b52d5735b475ccdbb22e5609acf704ceacd16508ab97d3f9ab1d2b14aaedab9baa7dc2f4a9a1b2f2a8dcaa1da82a58caa6aabbeca652311ea38cdd42a1ecfd379f997df39f7fc1959edc29be9d5bb8159caa46979c586b679bb4d55c9b005ad29a9328029a218333991a252297f51620
  | 5, 3 => 0xffff8ab3ff5fbd02fd798752fc884d16fc754c59fc019263fbba18affb94b555fb31737dfa373c10fa1b5cb3f9ae7fa5f7f5524cf7b95063f6ef690ef6bab5f1f582f4bef3f0c90ff2b30ef4f241aa18f153b286f103e870f05b7468ef647775ef12f2c3eea72340ee559582ecc369d3eac29182ea7647e0e7d24855e798fd71e7895647e6dba93ce68a1b7ee4f7efcfe4d230bde3989361ddb84f55dd655b30db7f2580d979469a
  | 6, 0 => 0xf2ea1e20f14aad25f08d58f0e6b8666dde460040dbb10a08da36a3dbd82b0ad1d67a863cd2f5f96dd27c8c12d214a0ced0ea6063cf80739ccec3a9f4cd7e5027c9d1f4ddc5b2d623c34ebbe9c086c120bda03d2abc0e117bb93bdbcdb45561aeafbf1107a3d332e79fa6a4169d9b0b0c9640dc2c91eb84f18fdfebe78ceb4af58ba891ef85289c1b7414d487704c4d336b2a8701691eedf7642dcc79635f0cfd615373f35ff417855749805054429f0f4d6b47e14d45e4874c77250b4b5faed7461172ac3c8a6d013869959f36dbee4236835fef3549c29333dfd5cc33a74e3c33230c242e31570d27492fbf16eeac2612c21d550626fc0d0506fe3001fa6d3c
  | 6, 1 => 0xfda04e5ffb94b555f9db87fcf43f4e17
  | 7, 0 => 0xc26cf6d0b1a546b74f517d914d45e4873869959f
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
  | 2, 0 => 0x5812
  | 3, 0 => 0x48863cd206026015812903c09c85604e1ab2e6280803565c09ab3604d59b046f508035a0401b82e2ccb8b0e70d2063
  | 4, 0 => 0x5a5c38049090381490b4b814910d4064910c687486a038049109c0d4910d4024910da8d47ae0f80490b4d81490e0b904506cd00490b4d8247ae06804910a0284
  | 4, 1 => 0x70acd974566cb874708cb8049af5c244910d2074506c1004910d69749098b874910d4054705c88049094b8747ae12004525c380470b4b80490f5c27490e12014
  | 4, 2 => 0x90d5401490e11174705c50049ae0b8e4707cb8043e5c380490a0b074705c68042e343804705c700490f5c294566cc07490a8b8747080b804905c607436343804
  | 4, 3 => 0x90a0987480a4d804870140049a90b8749af5aa84485c380490f468747aa0380490f5c0e486e11804910cb8a4909cb87490a038147078b804910dfa8490a83814
  | 4, 4 => 0x9090383470b8f8049b21e9f4908cb87490b0b87490f5207490a4b874012168137084b80490343834501c1804910c501490e1597490acb8749abd21b486e06804
  | 4, 5 => 0x7088b80401205013910df2847090b864485c386400e1597300acb8737ae1480490f0f9b4905c687456a0b874505c38047090d864905c7074486c3864705c6004
  | 4, 6 => 0x9090b87490a0301490e06814910d187470a0080490343814501c080490f5c0c4910daa349101401472e1217490f0f974
  | 5, 0 => 0x1221b81a921c1b2e45404370a00248707cb95590e1aa42eb221385061642d36603ac87ae1aa85910daa830b21c172a35404887014238505ca80590e149b2eb36440506d6443505c3ac87090d875
  | 5, 1 => 0x91194170eb364382e35643b70d542c870bd21b590e189f36b21c2436555c29505c02c8707cb80570c541b00b222b8505d4048501c1a487090b87590f5c280eb21c171a01644350603ac870d12175
  | 5, 2 => 0x90fdc2836a024384c5d241b2e343ac87090b955506cb8700b21c1b2e396548505c3ac868a03835910dc343eb264282e1d66c8707cbacd70c541b59101f2836b0dc3450014038525c02488701c285
  | 5, 3 => 0x9b21eb850a01c1f360124386290da8090e0b8c4506cc0700a024385c7d2438365c5280706c68049d2202836ae14172401643d70a00280910dc244907cd970eb21c282e214040506c020090a0d874
  | 5, 4 => 0x90d54170eae141b28016424365c3ab8687cd80500e0f97008e141b32016648707cba80705c680480e141b00ae141f2e0164283a5c3ac886e1a245910141b04b21c1e365d5c282e34028090a0b874
  | 5, 5 => 0x90f5c281ab21c17283561b8506c02b8505ca0050121c272e8024385005242836543a8090a0381490e14170eb220b8506d64386ca0bac878e141b590e141b12b21a282e1d64386aa0bac8706ca0d5
  | 5, 6 => 0x9ae14242eb214172a1d404886d542385070b80570d121b00ae5c282e014048506cd2007090b8040121eb81a801eb85001244170a0bac87ae141f59921eb850b21e38505d5c28485c02c886e0d8d5
  | 5, 7 => 0x90c541b0eb221b83e5d642d505c3acd70d121b590a0b8700a026b8485d004886e1424870a0381570a4d9700b221b82e35404886a03a487090d94586e141700b21c2f505d404884e1420090f5c1f4
  | 5, 8 => 0x9b217a836b21c37505d404870a4ba4886d14075910dc2436b21eb850916438485ca2cb90e0f97590e19242eae149b300166c8505c3a8090e1697486e141800b221b568a140485a5c3a488ca0d945
  | 5, 9 => 0xa0d870092a4382e3564282e483a8090e11974012141b049221b8485d6446707cba8090e0b914911941728b21f38506d643862a0bac670a0b80590e181f2eb22238505d6438365c628090f5c244
  | 5, 10 => 0x120b8d0e922028361d40282e1c020090e0b8e490a0f970eb324282e1d64406aa0dac8505c68759115c242eb22343505d644770a0dab83e6cb8059521c1f2eb221c170a1404836343a38365c6805
  | 5, 11 => 0x90d0f9b0ea024383e5d1c28361c02c870a0d99590e139b2ea0241f2e1d243866a0dac88ce1217590e9c282eb2233d70a16438506c12c8506c38150121c171a921c3536355a28361c028070a0b804
  | 5, 12 => 0x90e0b8d0eae14170e01644370c5428090e0f17470d141700b221b5506d64282e1c0ac86aa0b94590e1a971aae1aa82e014048486c3a38486cb8050121c1714921c2836196428361c32c8706c6875
  | 5, 13 => 0x90a0d870aa024242e1d00487aa03a385ea0d805910141b00a02443708d243836546ab8506ca8059ae1aa82eb21c282e1966b8486cbac85090b87590a0b870cb221a8361d6438687cbac8505ca075
  | 5, 14 => 0x24282e1c22c870b4d97590b4d970eb21cb8505d64436aa0bac870a0d85590d121b0ea02438485d24383e6caac870a0c015
  | 6, 0 => 0xe141b30014048707cd9750002438506d0048706cb8d50002428361d0038506cb80590e141f365d804a90e141759921c28365da438506cb8d60122338505d404886e141859b21c283661804886e1417590e141b3001a6c870a0d976
  | 6, 1 => 0x9119c28365d804870a0b9550121c2f506d404870a0d95590e1a28361d804870a0b8750121c34505d64386ad141b60121c35505d40487090d97590e1424365d804870a0d8750121a28361d400090e141740121c35506d400090a0b874
  | 6, 2 => 0x121c282e3564386aa0d97600024383e6d0048506cc07500024383635000070a0d8040121c282e494000910141b4012141b2e1d404886e1a2859b21c34506d804d90e141750121c31506d643868a0d8060121c282e014000910dc284
  | 6, 3 => 0x121c28485d404886e141b50121c282e51400090e121b490e141b301d804870a0d9450121c343e6d400090e0f97490e1aa83661803868a0d80500024382e35004880e141b50001c282e01004870a0f9750132438505d6438506cb876
  | 6, 4 => 0x121c34486d400090e12174000243d70a12438506cb806
  | 7, 0 => 0x4870a0d98590e141b2eb21c34506d404870a0ba0090e141b4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3050000030530300000f0f303000003033030000000030000000f0f3000000030010100000f0f00f00000f0f00f0000000f00f0000000000e0000000e00c0000000c00a0000000a007000000070050000000500000000f0f
  | 1 => 0xc0000000c00c0000000000a0f00000a0fa0a00000f0fa0a00000a0a80f0000080f80800000f0f8080000080850500000505505000000055050000000050000000500405000004054040000040430f0000030f30f00000000
  | 2 => 0xe0000000e00d0500000d05c0f00000c0fc0f00000c0cc0f00000000c0d00000c0dc0c00000f0fc0c00000c0cc0c00000c00c0c00000808c0c0000000cc0c00000000c0800000c08c0000000f0fc0000000f00c0000000c0c
  | 3 => 0xf0800000808f0800000000f0500000f05f0500000f00f0500000505f0400000f04f0000000f0ff0000000f00f0000000c00f0000000a00f0000000000e0e00000e0ee0e00000e00e0e00000a0ae0e00000000e0a00000e0a
  | 4 => 0xf0f00000f08f0f00000f00f0f00000c0cf0f00000c00f0f00000a0af0f0000000ff0f00000000f0e00000f00f0c00000f0cf0c00000f00f0c00000000f0a00000f0af0a00000a0af0a00000000f0800000f08
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1005c00827f003f3027c01d2ff607f2022c0150bb60662022001508060401005c00827f003f0000000000000001005c00827f003fb16fc0bdbff787fb16fc0bdbff787fa16a00b59807840b16f00bdbc47859914d00a8b441819a16a00b598078403027c01d2ff607f1005c00827f003f1005c00827f003f
  | 1 => 0x4e903f4240087804e903f424008780bf6fddfdbff7affbf6fddfdbff7affaf6a1df59807ac0bf6fddfdbff7aff9f4ddde8b7f1abf8f481de09001a805095e20a67f853f5095e20a67f853f4090220240085004090220240085005095e20a67f853f5095220a6448519b16fc0bdbff787fa16a00b59807840
  | 2 => 0x4e903f4240087805e95ff4a67f87bffffffffffffffffffff3ffffc4ffd9effa3ff7d80ffc0dfddffeaf7f9fbfdfddffeaf7f9fbfdfdd3feaf449f99cfd83fe2d009f80cfd83fe2d009f80dfdd3feaf449f99cfd83fe2d009f80cfd83fe2d009f805e95ff4a67f87bf4e903f4240087805e953f4a6448799
  | 3 => 0xcfd83fe2d009f80cfd83fe2d009f805e95ff4a67f87bf4e903f4240087805e95ff4a67f87bf5e953f4a64487995e95ff4a67f87bf4e903f4240087804e903f4240087804e903f4240087804e903f424008780ffff3ffffc4ffd9effa3ff7d80ffc0effa3ff7d80ffc0effa3ff7d80ffc0effa3ff7d80ffc0
  | 4 => 0xeffa3ff7d80ffc0effa3ff7d80ffc0ffff3ffffc4ffd9effa3ff7d80ffc0effa3ff7d80ffc0fffffffffffffffeffa3ff7d80ffc0effa3ff7d80ffc0dfdd3feaf449f99cfd83fe2d009f80cfd83fe2d009f80effa3ff7d80ffc0effa3ff7d80ffc0effa3ff7d80ffc0cfd83fe2d009f80
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9d757b9c7a9d4f2fffff7fbff7ebefdf7573b87e1e0e6150452807a0c0c2fbfff57bdf7abed997571185a180e0efffb7fbaf7eb2feefbafffa5f7f3f46800ea52587c1e04000a84208541242800c250583c1c00800c050181c1842800421050280c46000aa4248741604000a842085412eafba57b8572b2d
  | 1 => 0x200a8042806030100000000000000056d3cfb7f5d7edefafbe57bd572bed52d3c533d552acc46828ea7a5c7e1eeafba57b8572b2d008284038140a08ad2c3acc2aad53305041a842a8d41205041a842a8d412a92c30480a2812124080ac420a55132008084400a1511dff57fbd7f9fcfe15045a847a8d4d2
  | 2 => 0x305bc152d0703c1ad2ebaceaaed733668a8ee7a5e7f1f248a8ec7a1e5f1b04000a842085412248a8ec7a1e5f1beafbad7f85f3f3d208a8c4781e1f19200a884680e171100828c0781c1e1800800c050181c18000008040081410208a84438160b09eafba57b8572b2da87ba15a8070321208a84438160b09
  | 3 => 0x1186d403db48ac8110450005a080c0bd7ffbdefafd7f3bd7ffbdefafd7f3bd2c7acc7aad5f3b97ff95edaf97f1fbfff57bdf7abedb97ff15ada783e1310ed042da683c11157d112da582c0110450005a080c072dbcd77d5f3fdd305bc956d0f17d152d3cd37d5d3edc1000480450814d072dbc573d572bcd
  | 4 => 0xbdffffdffbfdffbbd7ffbdefafd7f3358edec7fbedfdb350edac6faed7d357d7dfb7ffdfede57845ea57f8fcde15045a847a8d4d2b97ff95edaf97f1b9fffd5fdbf9ff9b97ff95edaf97f1110458045a894d0fbfff57bdf7abed53d7d533df5aacc110450005a080c0b9fff55bdb78be9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1440c00510200104000021060008414002104000840c00210200084000000060000014000004000000c0000020000004000000
  | 1 => 0x12041400e105002841800a105002841000a103002840800a1000024418009105002040000610600184140061030018408006100
  | 2 => 0x3805203a01480c04c1050124408048106
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 79 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 15 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 79 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 79 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 79 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 79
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
  | 2 => 2
  | 3 => 30
  | 4 => 281
  | 5 => 538
  | 6 => 78
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xfcbbd638e0046622
  | 3, 0 => 0xff9e76a3fbdd6f92f4d27899e2e7068ddad5aeead8ef793ad81b0883d787c13cd759ceedcebe3193c5f96002c4a48b56c4132a52beead4c4bce68220bad05126a9b9c249a02f120a876b525f8342f27f605de4335e1062914d2e6d664b81954b4158f27b408afdfc3c141c3a251445380d8d2e4c0aac4736
  | 4, 0 => 0x33bbcdd7339827a0335a789033011b9231886c0f314211dc30769c802fa0f9052e4c34b72dbac3552d9249632c77e6f72b0174682a1bae4e2a01676e274dec5b2731591e25dd7c772567b6ab2145e4502088901b2071c0ae2069fe9a1fe58e001fe286ac1efcc2311dff58501d5db5c31bd1dfdb1bbf31c21ae35df41ab72a771a3407ed19e0397319693f0d18d0f4c718a1dc3e180e8a1c17d0713f17c117d41711c28316ff994712550a361221f280108fc6d1106ed486106bb13d0fb5af320ebd18310e6e12190e47e88a0d3d73780c87dc690bb0bd5c0bac41330a9c5a6909c887c609be0eaf092b06cf07e2521606de171d05340b740380e6f8020fd7f9
  | 4, 1 => 0x7bd5e2e178631a857845f04c7818016e7631cbbe72a6820071fa59327033dadf6d6c48c76a5ce2496876ac9967b5dcf766d6bf8c668b6b1263fdd8d363aaf2f8637c28036340849e628e05b360c748365f3271245d1e0a4a5c46fa585b460288598ca84358cb8c5058029c2156bc97af54abbc60549105954e6435b64dd6af1d4d45e4874cd62c724c807c494b5faed7492f570d48908db74795fe474776467a46f337c546e9e35145afc897450d021544ae55b9447d47ed434c3130433bf6944245c8864144b906405f92d63d6aaf103c2a3b433b60d8cc3b3a1bc33b051e183a63fec03a4405933869959f36e5650236835fef358e6a9f346e225733d55bc1
  | 4, 2 => 0xb34e2d51ad458ecbacf704ceab9e7572ab10cf1ea98fea7fa82a58caa6015668a59c50c1a476b5e2a3dcf453a38cdd42a239009ba212f040a1c94886a136b09ca0c54b06a052caeb9fedd2029f8fe3109edf15569ead71989e5ba6539dd57c119be513dd9b74ed1b9b005ad2992192c7991a2522981ab5e697fbbb5d97847ad5970beb5596a2f68696348036961585ad94d9b2d193a4b9a492c82504925df19492128df58eb08e5a8e0dbe8f8cf450568ceb4af58b0515458a4df2ca8a3b8b57898d8ff886240bea85868af384cf373e84c0ae46843dd63a8422ae5b83a0554383399b4182da78967f3931317f122f877eac395a7d8003d87c9a4c327c2a86f9
  | 4, 3 => 0xe6b8666de648ae58e5628994e4d230bde1e3b30be06ea0a9de886af9ddb84f55dc2c796ddc1e5521dbd219a5da0345dbd909d659d8bf8b90d82b0ad1d6f32163d644d521d599f8f8d47f193fd3ce6a12d3b3c348d2ec514bd27c8c12d18e62dcd1591464d0ea6063d01048c4cea2821ccdb7da34ccd3d2e9cc99b6c4ca7dc056ca09a61dc931b096c905fb45c8dc006dc7502a85c6f5cabdc658fef5c34ebbe9c1688639bf26584dbede979fbe100263bdee512abda03d2abd308515bce68220bcbce2e7bc0e117bbc081b7abbba077abb33f9dcba27dbcbb9c63334b8f28b72b7dffd84b725e7d2b5d902ddb5a199eeb57a6c8cb4e68db8b45561aeb43beaeb
  | 4, 4 => 0xff9e76a3ff7baac7fe39c2c9fbbb725efb94b555fb190129fa595126f9e0c949f9db87fcf932cb79f7f5524cf6bab5f1f59ed50ef4d27899f43370c5f403cd7df0faa409f0b169a0ef1fe07fec245fedea82634cea7647e0e9944c0ae9917944e8901230
  | 5, 0 => 0x1ce1b8781c2e7a7e1bc0046c1baf794b1b9b9e7d1b7783b71afb82c81ab72a771a5544fb190e1ca818dc42ca18b3ef8b17d0713f171438e716eeac26165060a0157a3575146a2af013a3e26e1336f24e127691cb126ce0d712619fb412550a36124a935d11784a3f10c36fee1086ab27107e5b4710276d1b0f36aced0f25da0a0f23a9280f0604450eb3c41f0e6e12190e6910620e39117a0df563af0da29de30d73d8960d7099a50d32c9f90c89bafa0b216a460acfdc880abc4dc20a9cc54f0a8783ff0a00c51a09aa730109775b4b093db0d90905cf1406c2cced067911f30626fc0d05e8c3490519432f03daa67c021b629f01e5c0630185010c003a448a
  | 5, 1 => 0x3668cce935d3271b35beb3ea3549c2933509eea834d6a13a3415b97133e805cb33142b11328f848e31be3f9031be0760319f1269314211dc30e17204309c53543058e09f3032bf5e2fff04512fa0f9052f44b32f2f3193e32dea6b902d9112c62d65ac522ca378612c64a3ca2c41e9242bf087cf2ba29a3d2b2caf882a1f516e29a980c12996347029526dcd293cf2282914f2652909da7228eed492280408c127492fbf273dee9c273afcc02726e24525848422255aaa2f241ad0d623e2532d224ce88d220f18e1218c7e01216609e2213f86e8211c30d720bb0d631ffa52521fac2b701f989caa1f63d2e71ecaff541e24ccaa1e19ffc11d0bc9291ce4c9a4
  | 5, 2 => 0x58c91615582ca0f857d4880d57c15088574b485956e812a7567dd595566b2f3854d4001354b71b2754429f0f53fa517f52ae5db35299403a526825d051ff0f71511db0ad4f517d914e2ef8c34d6b47e14d45e4874c77250b4c48c3134c16ef284be9dbda4b6be76a4abe65034aa4a7444a90ef5b492f570d48f2085948c454b34829f9ce47f079f9461172ac45bd68ab456810c34421021743046dbc4285b7794241fb3a4140f2b2411e380c40afcf8b40887f043ff7b12b3e7283583e58c2df3e48a0903e2ebcb53e117b7b3c9e25703c8a6d013c174ba83be40bca3bd2b0b8399b3151398c0939389a21d13869959f370d8cf236dbee42369033e7368ff0c3
  | 5, 3 => 0x7568b9f57446bbb5743598a57405f23c734cb4aa733a3d3173173914730f46e272cd744972a2d370724f62f5722e9ed7716e02ec71636dce71310364712a4369712146e870850450704c4d336ff667096fd92bda6f566ac06ed591ee6e74363c6d608b476d3679346cb0d6f56b5a247d6b507a0a6a5ce2496a30a7e0694fc1fd68d9162a678aac9b66ee962d66dde770669ca3326696305265d17f4265a3f1d3630b47ab62a4327c6296ece3622e6c0261b47f4f612511fb60570e7360173eff5ff417855f9d5a295f80f62c5f6a6ccd5f3e03185cf9c7185c7fed435c54b47c5c4df4815b1a18215aedc1945a7a1bd85a67bed15a445fab59f99b4759d6c956
  | 5, 4 => 0x96115cb395a1740c94fd606293f2db8f93e95b5892da783592583ffb9255c39d920ca5df901a81798fdfebe78f3bb4428e58ace68d6621cc8bc47fb48a51cb0189cf5cba88cfc30f88bebc24887f692d88168c1987e9270a87cdf7af87a9c331878121a1877f2258871bc2d186d8867486240bea859934fd859816868561533885289c1b849d2690843dd63a83b8635483b2ff4d82a9d42a82a31586828b735b81ff1f4280be17228063719c804077337f9b9ac27f168ca77f0d0c707f0cf6c87dcf446a7d7974b57d3056f77d127ac27c2fd36f7bb5ed707b933f057b78f21a7b727f3a7b3e32917b039cff7a5f655a791d674f7820c5ab7818016e77c21777
  | 5, 5 => 0xb4f5a5f5b35ec65fb30f7045b2d1d5d4b2bc9f82b1cc9ab0b1c05956b1a546b7b132255eb0cfa9d7afbf1107af4befaeaf029dd8ae6ab84ead8eb93dac7fd74aac2d095bac2b4b0aa9b0259ea8c45465a82f04c7a7c6dec2a6a52ab6a65ceb92a648cf17a598764ca4ba8ba8a45f8ce5a44c6d99a41ecf35a401a6dfa3d332e7a2d455f8a2be0643a2795735a24270b4a239009ba1fd155aa1d3d270a0f8da61a0e5e6c5a08634549eababa29dbca3099d9b0b0c9d22fc659d0bf3dc9ce40a6e9c80bea69c6e72e59c5d70899c2553b19bd66d599b25be2c9ae2460d9ab6cb639a6fa0c699941a5f998e6966988f4e359873770c981ab5e69767c24396db6e2a
  | 5, 6 => 0xd332b83ed2f5f96dd2a1ef6cd1ff5a54d0f698f6d0ae1b26d08b25fad01ba0e7cf855255cf80739ccec3a9f4ce723c3ecde99406cd19d022ccef61c3cb481a37cb3d49a0cb308946c9d1f4ddc931b096c8dc006dc89689ddc83b1547c81ba92bc6c587dbc6a8e998c5f7eae7c53d7cf4c533b377c5318b27c4ce0289c34ebbe9c26cf6d0c24f7fb7c1fd3ebbc1bf32afc1688639c1205c6ac1095843c10799f2c086c120bf410130bdec4981bdacba5dbda03d2abd44d384bc0e117bbbaed712bb81799ebb251dffbb0a1422baa424b4b9e75b0cb9c63334b93bdbcdb90d451eb8bdef04b8ae6a84b801255cb7a4fc37b760a23cb74bca18b6d96442b5725809
  | 5, 7 => 0xf24e54b8f1533e8af14aad25f0d78bccf08d58f0ef8fc380ef260940eefe5794ee63c7b6ee5b75c9ee101ebced09717bec81e0eaec389a3deb233bcbea7e1a64e9e5ed23e9bc0f6be9a78864e96f8bf7e9647404e9201076e81c701ae7331acbe7216b7be6f0efb6e6b8666de626e4a2e37191b7e34e8b26e2082a7ae1f61f0ae1df6608e1cbb0abe1849c0ce14c13e6e03cf1b1e0194047dff2705ddfe973dcdf27c559de511210de0dcf38ddd6c00cdd40717adcf7f813dca37532dc76efa2dc420395dc279988dbf6380fdbb10a08dba1d6c3dabd3f82dab37498da1aea53d9cad458d97f26e1d89e038fd75c4b55d599f8f8d5631008d50db820d4933d0f
  | 5, 8 => 0xff5a694cfef9fad1fec23c0bfe985e53fe83d74cfdfc5f5efcf8bf02fcb0ba1dfac5f5d9fac546c8fab5c5a7fa86ba3bf9db87fcf94b7c12f8e1423bf89f6e5df899f86ef84de09ff6bbb4f0f660eaf4f62862cef4c5c2c4f460437af429802cf4041441f2ea1e20
  | 6, 0 => 0xcbdd8de7c88d2ea9c719e927c26cf6d0bf16ecb9bd0b53afbaa424b4b9e75b0cb4f5a5f5b1a546b7b132255ead28c41ea8ce6085a82f04c7a763cfeca60504e5a45f8ce59c811cef9c7042089c55d6769a7583e59806b06c8afcbc7989cf5cba88bebc24869f5c88859934fd7b4e0e567b039cff74f57c927335dc737317391470bbc79e6abf4bda6a865e3d681130695e3aea2c5c4df4815c1801ff54ecbb204f517d914d521d1a47a39e5b44a785e543eabc3d43046dbc3ef907263e58c2df3ba8a7e835b2e74633c9a06a323265f8300866162e281ed42954c8c9216ab5df1ecaff541d9b3dfd1ce1b8781591878e13d2bdeb126ce0d70f9c962e08329517
  | 6, 1 => 0xfed4e615fc9bfb57f4f5b72af4c2ad0be987fe4be1ff75f7de0dcf38de01d119d954dec2d7769b44d74945b8d488251cd18c0ca6d0cf42fe
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x3e4
  | 3, 0 => 0x38a3e424a90f9000ca4a43e42a42a32843c42a392410a
  | 4, 0 => 0x48d08d5c28424520e45ce64431910f29510935128f3992801d05d060038f20868e5dd10f30039040810f6885db5d154f
  | 4, 1 => 0x29042174e2010597515c43cd44a00c54210328f00c08810f2d869038028164f29b3c954235929928e39844a149700397
  | 4, 2 => 0x1c620a2805483512093576490d11d049060005b25028202428045040760d60338c5842892035ca3523c45ca3072583ce
  | 4, 3 => 0x89925154928920228108434028210f4491cd8182481235c940054209265f4485c329364f55e2910dd08c44e00941900f
  | 4, 4 => 0xf24821528218029038c3ca84820021920e04a
  | 5, 0 => 0xc000c3c348009500310300609d80c30204600001234304e0070c03c050160219500708319068e60c340020240848014
  | 5, 1 => 0x1c20181980d534e0090020800c11030885401c801024030018219a04f55924134010d00720c1d53000181c130009821d
  | 5, 2 => 0xda08008254804810908330300001200640231169510f25508d61108800e1c041800120064c10e34d089202645187102
  | 5, 3 => 0xc80c25c001101848430f4092060010084401802151860084083c20c401800200d5d000f5425420421d00c1602489089
  | 5, 4 => 0x68200030068940830108220000c18201008035805d0c054c00210340000218e09800018020340c100489282181748188
  | 5, 5 => 0x8744201800000f4100883c908280400334240300021d50f40044808438411a0043000c060134e11224040409024220c
  | 5, 6 => 0x39a4846420465c82413460990032000c41c709820e48604200c60f10024840018108218135000208200d44648000c288
  | 5, 7 => 0x31500001500060138208a45804610124d08308008c1c110c6080c00106991000865c7015011240210540102004090241
  | 5, 8 => 0x60404128d20018041700338064760900c646288
  | 6, 0 => 0x800c00000830800030000060800800000c01800001820c00800020030000c20820800800010c00000c01800c0003001
  | 6, 1 => 0x80000083000003083
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_318 roots_318 4 s ws hint
  | 2 => checkCutEntry dom_441 roots_441 5 s ws hint
  | 3 => checkCutEntry dom_532 roots_532 5 s ws hint
  | 4 => checkCutEntry dom_624 roots_624 4 s ws hint
  | 5 => checkCutEntry dom_645 roots_645 6 s ws hint
  | 6 => checkCutEntry dom_649 roots_649 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_650 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_318 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_441 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_532 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_624 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_649 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_650 goalM u ys) : RunD dom_650 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_650 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 15 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
private theorem z4_96 : ∀ i, 96 ≤ i → i < 108 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 108 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
private theorem z5_96 : ∀ i, 96 ≤ i → i < 120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 96 = true)
private theorem z5_120 : ∀ i, 120 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 120 = true)
private theorem z5_144 : ∀ i, 144 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 144 = true)
private theorem z5_168 : ∀ i, 168 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 168 = true)
private theorem z5_192 : ∀ i, 192 ≤ i → i < 216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 192 = true)
private theorem z5_216 : ∀ i, 216 ≤ i → i < 234 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 216 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 234 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 z5_144) (range_split z5_168 (range_split z5_192 z5_216))))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 68 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 20 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 68 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
def RootG (s : Nat) := ((roots_650.map (· &&& dom_650)).sublists.all
  (rootCheck dom_650 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

theorem noCircuit : Lower dom_650 roots_650 goal_650 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_650

theorem low_650 : Lower dom_650 roots_650 goal_650 8 := S_650.noCircuit

def dom_657 : Nat := 0xf0f000000000000
def goal_657 : Nat := 0x305000000000000
def roots_657 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_657
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(49, 57), (51, 50), (58, 50), (49, 48), (58, 56), (59, 57), (49, 56), (51, 57), (58, 57), (49, 50), (59, 50), (59, 56), (51, 48), (58, 48), (51, 56), (59, 48)]
def r1sG : List Nat := [0x31, 0x33, 0x3a, 0x31, 0x3a, 0x3b, 0x31, 0x33, 0x3a, 0x31, 0x3b, 0x3b, 0x33, 0x3a, 0x33, 0x3b]
def r2sG : List Nat := [0x39, 0x32, 0x32, 0x30, 0x38, 0x39, 0x38, 0x39, 0x39, 0x32, 0x32, 0x38, 0x30, 0x30, 0x38, 0x30]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x313131303030, 0x333333303030, 0x3a3a3a303030]
def goalM : Nat := goal_657 &&& dom_657
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf0e98b07f06e0a8daa446c48999632e891b868590d8d4e7d
  | 4, 0 => 0xaa446c48
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3467583d59ea8fea7993
  | 4, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0a000000000000f00000000000000c0c000000000000c00000000000000a0a00000000000050500000000000030300000000000000f000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffad34fdb6ad34deeb2114024952cb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49f149f10606000001a1fe5ef9f9b60e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_657 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_657 goalM u ys) : RunD dom_657 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_657 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_657.map (· &&& dom_657)).sublists.all
  (rootCheck dom_657 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

theorem noCircuit : Lower dom_657 roots_657 goal_657 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_657

theorem low_657 : Lower dom_657 roots_657 goal_657 5 := S_657.noCircuit

def dom_658 : Nat := 0xf0f00000f0f0000
def goal_658 : Nat := 0x305000000050000
def roots_658 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_658 : Lower dom_658 roots_658 goal_658 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f000000000000, 24, 56)] (by decide +kernel) (by decide +kernel) low_657

def dom_660 : Nat := 0xf0f0f0f
def goal_660 : Nat := 0x50f0a
def roots_660 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_660 : Lower dom_660 roots_660 goal_660 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_125

def dom_663 : Nat := 0xf0f0f0f00000000
def goal_663 : Nat := 0x305030500000000
def roots_663 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_663
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(49, 57), (33, 41), (51, 50), (43, 41), (58, 50), (49, 48), (58, 56), (42, 34), (59, 57), (35, 34), (33, 32), (42, 40), (33, 57), (33, 40), (35, 41), (35, 50), (42, 50), (42, 41), (33, 48), (33, 34), (42, 56), (43, 57), (49, 56), (51, 57), (58, 57), (49, 50), (49, 41), (59, 41), (59, 50), (35, 32), (42, 32), (59, 56), (58, 34), (51, 48), (43, 34), (58, 48), (51, 34), (49, 32), (43, 40), (58, 40), (33, 56), (35, 57), (42, 57), (33, 50), (49, 40), (51, 41), (43, 50), (58, 41), (43, 56), (51, 56), (49, 34), (35, 48), (42, 48), (35, 40), (51, 32), (43, 32), (58, 32), (59, 48), (59, 34), (59, 40), (35, 56), (43, 48), (51, 40), (59, 32)]
def r1sG : List Nat := [0x31, 0x21, 0x33, 0x2b, 0x3a, 0x31, 0x3a, 0x2a, 0x3b, 0x23, 0x21, 0x2a, 0x21, 0x21, 0x23, 0x23, 0x2a, 0x2a, 0x21, 0x21, 0x2a, 0x2b, 0x31, 0x33, 0x3a, 0x31, 0x31, 0x3b, 0x3b, 0x23, 0x2a, 0x3b, 0x3a, 0x33, 0x2b, 0x3a, 0x33, 0x31, 0x2b, 0x3a, 0x21, 0x23, 0x2a, 0x21, 0x31, 0x33, 0x2b, 0x3a, 0x2b, 0x33, 0x31, 0x23, 0x2a, 0x23, 0x33, 0x2b, 0x3a, 0x3b, 0x3b, 0x3b, 0x23, 0x2b, 0x33, 0x3b]
def r2sG : List Nat := [0x39, 0x29, 0x32, 0x29, 0x32, 0x30, 0x38, 0x22, 0x39, 0x22, 0x20, 0x28, 0x39, 0x28, 0x29, 0x32, 0x32, 0x29, 0x30, 0x22, 0x38, 0x39, 0x38, 0x39, 0x39, 0x32, 0x29, 0x29, 0x32, 0x20, 0x20, 0x38, 0x22, 0x30, 0x22, 0x30, 0x22, 0x20, 0x28, 0x28, 0x38, 0x39, 0x39, 0x32, 0x28, 0x29, 0x32, 0x29, 0x38, 0x38, 0x22, 0x30, 0x30, 0x28, 0x20, 0x20, 0x20, 0x30, 0x22, 0x28, 0x38, 0x30, 0x28, 0x20]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x212121202020, 0x232323202020, 0x2a2a2a202020]
def goalM : Nat := goal_663 &&& dom_663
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
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
  | 3, 0 => 0x2ce117b8
  | 4, 0 => 0x96cfe1182ce117b8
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
  | 0 => checkCutEntry dom_649 roots_649 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_663 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_649 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_663 goalM u ys) : RunD dom_663 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_663 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_663.map (· &&& dom_663)).sublists.all
  (rootCheck dom_663 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

theorem noCircuit : Lower dom_663 roots_663 goal_663 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_663

theorem low_663 : Lower dom_663 roots_663 goal_663 5 := S_663.noCircuit

def dom_664 : Nat := 0xf0f0f0f0f0f0f0f
def goal_664 : Nat := 0x305030500050f0a
def roots_664 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_664
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(2, 10), (0, 32), (0, 1), (2, 18), (49, 57), (0, 16), (24, 56), (2, 3), (2, 34), (25, 57), (0, 8), (33, 41), (25, 9), (51, 50), (43, 41), (26, 10), (24, 8), (26, 18), (58, 50), (42, 10), (17, 1), (27, 11), (43, 11), (19, 18), (49, 48), (24, 16), (58, 56), (42, 34), (59, 57), (35, 3), (17, 16), (35, 34), (33, 1), (33, 32), (19, 3), (42, 40), (0, 9), (0, 18), (2, 50), (0, 10), (2, 11), (33, 57), (24, 57), (0, 34), (0, 3), (0, 48), (17, 57), (0, 40), (24, 40), (26, 50), (2, 1), (17, 18), (17, 9), (33, 40), (35, 41), (2, 32), (35, 50), (25, 41), (42, 50), (42, 41), (19, 11), (35, 11), (33, 48), (33, 3), (26, 11), (24, 48), (26, 56), (42, 11), (33, 34), (42, 56), (19, 50), (25, 11), (25, 56), (43, 57), (49, 56), (51, 57), (17, 3), (2, 16), (58, 57), (17, 48), (49, 50), (49, 41), (24, 10), (24, 9), (24, 18), (27, 57), (2, 8), (33, 9), (35, 1), (58, 18), (59, 41), (59, 50), (43, 10), (35, 32), (51, 18), (43, 9), (42, 32), (58, 10), (25, 1), (27, 9), (27, 18), (59, 11), (59, 56), (19, 1), (27, 10), (49, 16), (51, 3), (58, 34), (25, 16), (51, 48), (43, 3), (43, 34), (26, 16), (58, 48), (51, 34), (25, 8), (49, 32), (49, 1), (19, 16), (43, 40), (42, 8), (26, 8), (27, 3), (58, 40), (0, 41), (0, 50), (0, 11), (0, 56)]
def r1sG : List Nat := [0x2, 0x0, 0x0, 0x2, 0x31, 0x0, 0x18, 0x2, 0x2, 0x19, 0x0, 0x21, 0x19, 0x33, 0x2b, 0x1a, 0x18, 0x1a, 0x3a, 0x2a, 0x11, 0x1b, 0x2b, 0x13, 0x31, 0x18, 0x3a, 0x2a, 0x3b, 0x23, 0x11, 0x23, 0x21, 0x21, 0x13, 0x2a, 0x0, 0x0, 0x2, 0x0, 0x2, 0x21, 0x18, 0x0, 0x0, 0x0, 0x11, 0x0, 0x18, 0x1a, 0x2, 0x11, 0x11, 0x21, 0x23, 0x2, 0x23, 0x19, 0x2a, 0x2a, 0x13, 0x23, 0x21, 0x21, 0x1a, 0x18, 0x1a, 0x2a, 0x21, 0x2a, 0x13, 0x19, 0x19, 0x2b, 0x31, 0x33, 0x11, 0x2, 0x3a, 0x11, 0x31, 0x31, 0x18, 0x18, 0x18, 0x1b, 0x2, 0x21, 0x23, 0x3a, 0x3b, 0x3b, 0x2b, 0x23, 0x33, 0x2b, 0x2a, 0x3a, 0x19, 0x1b, 0x1b, 0x3b, 0x3b, 0x13, 0x1b, 0x31, 0x33, 0x3a, 0x19, 0x33, 0x2b, 0x2b, 0x1a, 0x3a, 0x33, 0x19, 0x31, 0x31, 0x13, 0x2b, 0x2a, 0x1a, 0x1b, 0x3a, 0x0, 0x0, 0x0, 0x0]
def r2sG : List Nat := [0xa, 0x20, 0x1, 0x12, 0x39, 0x10, 0x38, 0x3, 0x22, 0x39, 0x8, 0x29, 0x9, 0x32, 0x29, 0xa, 0x8, 0x12, 0x32, 0xa, 0x1, 0xb, 0xb, 0x12, 0x30, 0x10, 0x38, 0x22, 0x39, 0x3, 0x10, 0x22, 0x1, 0x20, 0x3, 0x28, 0x9, 0x12, 0x32, 0xa, 0xb, 0x39, 0x39, 0x22, 0x3, 0x30, 0x39, 0x28, 0x28, 0x32, 0x1, 0x12, 0x9, 0x28, 0x29, 0x20, 0x32, 0x29, 0x32, 0x29, 0xb, 0xb, 0x30, 0x3, 0xb, 0x30, 0x38, 0xb, 0x22, 0x38, 0x32, 0xb, 0x38, 0x39, 0x38, 0x39, 0x3, 0x10, 0x39, 0x30, 0x32, 0x29, 0xa, 0x9, 0x12, 0x39, 0x8, 0x9, 0x1, 0x12, 0x29, 0x32, 0xa, 0x20, 0x12, 0x9, 0x20, 0xa, 0x1, 0x9, 0x12, 0xb, 0x38, 0x1, 0xa, 0x10, 0x3, 0x22, 0x10, 0x30, 0x3, 0x22, 0x10, 0x30, 0x22, 0x8, 0x20, 0x1, 0x10, 0x28, 0x8, 0x8, 0x3, 0x28, 0x29, 0x32, 0xb, 0x38]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x111111010101, 0x131313010101, 0x191919010101]
def goalM : Nat := goal_664 &&& dom_664
def NN : Nat → Nat
  | 3 => 2
  | 4 => 31
  | 5 => 96
  | 6 => 88
  | 7 => 44
  | 8 => 8
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xab500d4866e8b4b9
  | 4, 0 => 0xfa36818cf0fca4a0dacbc5d4d7d8d541d79237c3d38b7854c8330e1cc505c1b2beafd647a85d04799f2e1f729abe82ab9381626c824166d97e9de1227280ee6a70f999f2688d975063ccfaea626b24c251950c084709a19945396ee130406bc72ec4c5b6271d64ef1fb668960f527f6d0f12239909dc48b1058eebc4
  | 5, 0 => 0xb8e19ff2b7fdd452b121e63eb07650c0adf1b882adec93c4ab9417629f8e8e949a1fe3ec992093c0991f366792fcc3d9904eadb28bddd4fd8944105c86de2c8282be1fe981a8519a80fc28117d5af4ad7b9caaa77b6e95a17b649b8e7b41d2217a03d721790dd46372028a756f8fcd416ef6b8026d34e21f6aa95b1566f07f99634ec7715f50f0dd5f3a83425f016a845e799cfd5c75a1d3569aceb354c8026d5309b867522c80d251ce2204511b6152442f3ad040bb201e3955e8de383e4b9e3737a9533666f30333d2f6a9336feffb333376503287d549311721ee3042a3912cd29b8b29998e922278195014315a420dcbee420b5d64eb021b450800d5030c
  | 5, 1 => 0xff8d1744fd4980bafc83b885fab2907ef3f07f58f015d4f9ed7e48b8ebe3ebb4ebc8780ceb294877e9733f09e7968ec7e3c81b55e36ba6aae260971de0700dd4e059a039dfda7527df19ba47de77f497dc3e248fda945fced3286878cf09dcc9cda806a1ca0635adc8824afac82f6492c6041021c54e57c7c2d137aebf8aa200
  | 6, 0 => 0xcdfcb2bfcd8c4f25cb7ae20cc72f4e14c5824d6abe469a46b8d6cd01b121f1c7aac11702a4be3201a10bb5839f5d82e29f1b2c3a9e70582f9cba6afc9ae942f59a7b7dcd8fcc22598db4fb2f8bfd632b89a9f1808920a8c38444a30c7e35c0667bd4ff287b37fc3178a10bf5768839fa7638e5d5735f1aef721761456a2bad0568eb110f663ac29865ef725d613f47f25f2d61375a2ca00657a67e1056ecc68a5116e3ef4e8dae5a4c36e72f4c0a23af477b066e46a3b28e461de00940581ecf399a0dee3957463736c5487830ada8db3002d4d02de6a1c22053df6b1e82c0e11dfc0f431bd35d1e1b9b4e0510eb3f500fc67fb8081ab69b03a9dde603258615
  | 6, 1 => 0xfe39a5b8fa44cb56fa3046daf9531705f7f25298f781eefef5691d03f40dd44cf21b0e61f0f8444eefc24054e7aed5dfe6d98c86dd3f6c54dd28feb9daefe8e1d90d830fd874fe15d871c3fed833e702d4c2106bd19d549ad05dc5d2cfaccb51
  | 7, 0 => 0xf73a450af14d9666f0dd32cceec460d1ee82f3c0e3a77b58daf47542ce1d5439cc7c29d1c84a408cc2e35fefc08a91e2adf150479bea8aba9a66f9519989c97c97b8a175944486c38850daf387103efd8114018c75706a757357987a71fc4fc371f4eae16fe37dc86ee6bfc56dc3019c5f4ab62b56fbfe864efe11f44c0bcfb04b7aca9c49695d834961f8a14370c8e136b7c3eb214ab40318d7be6c0dba9dd00a625f7c0921c386062624d40175fa69
  | 8, 0 => 0xff8168a2ebb17d139113e5436ecbae436cb2dc484638bc0315a71cec1233023a
  | 9, 0 => 0xf0260ba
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
  | 3, 0 => 0x23a1186ed2913
  | 4, 0 => 0x8eec98548eed81648ecd508486ed78048eed50f476bc38548eed81848f0ddad48eeca8f48ed5826476bc28448ea8d0f48eed81448e9890848ec128848ec0b884
  | 4, 1 => 0x609840048ea878b48eed9a248eed29248eed82048eecb9247698900476c5826476c0b8048eed09248ef1da548eed819476c108048eed78548eedb214
  | 5, 0 => 0x76c13070aafddb3521563bb60990ab34c6c900586fddaa1eb1e1ad363d5db7669802b362c131b57ea0d8f0ab1e1bb6085404786ed7a4382c130858f0dda41eafddb3441563bb66742ac766984055
  | 5, 1 => 0x8eed8264aac131b1e014047546c7a4776c131758eedcb04cb0e0b8668d61c170ccfac786ed817586fddaf0aa023bb608523c576987ac35e6c78058e6cb8f0aafdd971e1561bf66a842bf586c7855
  | 5, 2 => 0x7eed8210aa023bb6095239d363c2a808eed817400fddaf0a91d9b04c2560a6363c2ac776cd30a58f0dc261eb0e0b34c25403b609802475e6c78558ec129b1eb1e1bb4c4163b0365c7abf76907855
  | 5, 3 => 0x11d8261091d31a1e1563be76982ac786cd69b57eed9a80aafddb02e1561bf76cd12bb4c3c28458eed9a10ab09db34c155fb354202abf76a878558f0d82610b1e1b24c2163a61e2c2a808eed3124
  | 5, 4 => 0x11ddb35490dfa6242163c3586c7ac76098d0f586ed30f00b1ddb764995fb84c3c2ac366bcd8058ecd51b1eaed30f0e1561c170ccbac786e930f58098d8f0ab1ddb32e1563c35c6c7ab866c13005
  | 5, 5 => 0x86fdab04cafd31c1e1560bb66982ac77698785586ed8260cb1ddb3609563b35e6c2ac786ed28f58eed9b02eb1debb60995fb04c202ac786ecb8f586e19a60cafd39b1e1561b34c2002bb66c13005
  | 6, 0 => 0x11e226363d404384ed9a658f0d9a6363980008eed8264010dfaa363d5fa6363c68567eedbb34c159fb46698d826011d826363d400086fddaf4010e0a6363d403f76cd5055011e1af363d404786ed8265011e1bb64995fa6363c2826
  | 6, 1 => 0xfd79b1e1540438098d8f58ecd31b1e15803f76c1305586cd8263619804376cd3005010dfbb4c4962437e98d8d600fdc334c155fb04c6c785686fd9b04c25a1bf76cd30a686cd31b1e01a3c376e59a66011e1ba669961bf5e6c7856
  | 6, 2 => 0x86fddb34c0d803f546c7855011e1b35e6d404382ed8265010dfb04c21403f6678d8557eed9a60a09804770cd8265010e0b86699403f6698e055011ddb34c1563c376cd82668d0e0b34c6d80437ee130f58f0ddb36499a23f4c6c7856
  | 6, 3 => 0x8d0dfb86699a33f4c6c785686fdda61e15a3c376dd9a667ed131b1e15a1bf66bcd8568f0d31b1e3980437eed9aa500fd9a836155fa636487856011e1b34c2163c374cd9266011ddb3609961bf66a8d8f6010e0bb6699404786ed30f5
  | 6, 4 => 0x11d9a6364963c36498d8f6011ddb7669961c276dd9a6600fd9af361540336098d80500023b3546d00437eacd8f5010d31b1e0140437eb0d8f58f0d9a63641803f76d130558f0d31b1e35a1bf669840567e98d8f0a059fbb66c13056
  | 6, 5 => 0x7ecd51b1e159fbb6698283600fd9a6101540416698d855011e1b8669940474c6c78558f0d826363d803f76987855
  | 7, 0 => 0xfd9a6363c2b00010d9a6360140437ee19b04cc021bf6698d8d60119fb34c6c2b0086fddb34c15a3437ecd82636e01fb46698d85686fd9a6363c2b8086fd9a6360980008f0ddb34ca0003f66a8d85501121bf4c6c7b00010dfaf363d404786cd31b1ec000437eed8265
  | 7, 1 => 0x21bf66a8da80011d9b04c6d400086fd9a610a0004382cd31b500023c34c6c7a80010dfbb4c3d404486fd9a636c000437ecd79b500fd9a636141300011d9a63615404786cd82636c0003f76cd30550119fb36098db0086fddb36099804786cd92636c023437e98d8f6
  | 7, 2 => 0x10e0b36098db00010dfb8669940007e98d8f0aa021bf6098d8f6010dfb34c6c0b0086fda334c6d804686fd82636c021bf4c6c78d600fd9b04c6c2b0086fd31b1e1580437ecd31b24c021bf76dd9a66
  | 8, 0 => 0x86fd9a6363da3437ecd31b6010dfa6363d403f6698d85586fd9b04c6da1bf6698d856011e1b34c6d40437eed9a65
  | 9, 0 => 0x437ecd31b5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000f000f000f00f000f000f000000f000f0000000000a000a0f0a0f0a00a000a000a000a00500050f0f0f0f0050005050505050050005000500050000f0f00000f0f000000f00000f0f00000000f0f0f0f00000000f0f000000000000f0a0f0a00000000f000f000000000000f000f000000000000f0f
  | 1 => 0xc080c0808080808c000c000f000f00c000c000c000c00a0a0a0a0f0a0f0aa0a0a0a0a0a0a0a505050505050505307030703070307303030303030f0f30303030303030330303030303000030303030000000030203020302030230003000300030000f000f0f0f0f0f00f000f0f0f000000f000f000f0f0f
  | 2 => 0xc0f0c0f0c0f0c0fc0f0c0f0c0f0c0cc0f0c0f0c0f0000c0f0c0f0c0c0c0cc0f0c0f00000000c0c0c0c0f0f0f0fc0c0c0c0f0e0f0ec0c0c0c0f0c0f0cc0c0c0c0c0f0c0fc0c0c0c0c0c0c0cc0c0c0c0c0c0000c0c0c0c00000000c0c0c000c0c0000c080c080f0a0f0ac080c080c080c08c080c080c080000
  | 3 => 0xf0f00000f0f0000f0c0f0c0f0c0f0cf0c0f0c0c0c0c0cf0c0f0c0c0c0000f0a0f0a0f0a0f0af0a0f0a0f0a0a0af0a0f0a0f0a0000f0a0f0a0a0a0a0af0a0f0a00000000f080f080c080c08f050f0500050005f000f000f0f0f0ff000f000f000f00f000f000f000000f000f0000000f0ff000f0000000000
  | 4 => 0xf0f0f0f0f0f0000f0f0f0f0f000f00f0f0f0f0c0c0c0cf0f0f0f000f000ff0f0f0f00000000f0f0f0a0f0f0000f0f0f000f0f0000f0f000f0f0f0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf074268061c3bc50f1fcfbf7e1902dbf0074268061839c50f1784207e19028100034260061830c10e1600203a1002810067d379c61bf9dd7f37b4607e3b3ba500074268061839c50f1784207e1902810f649119c007cb1c7129ffdf442b397eff2010000005c20070087bdf0020385eff0000000004020000084b9f0000005aff180c001b1c02238ede4bbfba8484daff000000021c02010e1e4bbf3a0000daff649119c007cb1c7129ffdf442b397ef0649119c003c91c7121b440442b392400649119c003c91c7121b440442b392400609111c003c01870203040002239240f04000800040b040109cf9f4409005aff0000000004020000084b9f0000005af
  | 1 => 0xdc6edfbff204a683d40000cbcec60000f8bd97f9e3c43af0e0304081e6fd2400f83c97b9e20422d0c0200081c6ec00006fdf7fcfdbf9fd7f37b4607f3f3fa5004fcf7fcfda39fd0f3784207f1f07a10fb030803025c602f0c87bdf80e0f85eff038120400dfb592c2bdfff343111ffff038120400dfb592c2bdfff343111ffff0381204009f9592c239feb343111e7600381204009f9592c239460343111a500030020000830410c02002030100081000381204009f9592c239460343111a5000081004001c01820201040002011240f67d379c61ffbdd7f3fffff7e3b3bfff067d379c61bf9dd7f37b4607e3b3ba50f074268061c3bc50f1fcfbf7e1902dbf
  | 2 => 0xfff7effbffe3fe7dfdfefbfffdfeedbf0ff7effbffe3fe7dfdfe434ffdfee9990ff7effbffa3de7dfd7a420ffdfee8100ff7effbffe36e7dfde6034fbdeee99909b6ee63ff834e38ed60020bbd4c6810ffcffdffff7cfbef3fdffdfcfefff7ef0fcffdffff7cfbef3fdf454cfefff3c90fcffdffff7c6bef3fc7054cbeeff3c9ffc7edfbff60fa6d3ddef9fcfcfee5af0fc7edfbff606a6d3dc6014cbceee1890fc7edfbff204a6d3d42000cbceee0000986ec63ff004a282d400008bc4c60000fc7edfbde204a6d1c02000c1ceee0000fcffdffff3cdbef3f5b440cfefff2400fc7edfbff204a6d3d42000cbceee0000fc7edfbff204a6d3d42000cbceee000
  | 3 => 0xe7f3ffe4e3fddc7121b440457b7b2500fcffdffff7c6bef3fc7054cbeeff3c90fc7edfbff606a6d3dc6014cbceee1890fc7edfbff204a6d3d42000cbceee0000fffffffffbfdfffff7b460ffffffa500fffffffffbfdfffff7b460ffffffa500fffffffffbfdfffff7b460ffffffa500dfeffffffa3dff8ff78420ffdfc7a1009b6ee63ff834e38ed60020bbd4c68100fc7edfbff204a6d3d42000cbceee000f982c8639e4062280c84b9f81c4c45afffcbd9ff9e7cf3ef1e9ffdfc5effd7ef0f8bd97f9e3c43af0e0304081e6fd2400f8bd97f9e3c43af0e0304081e6fd240f982c8639e4062280c84b9f81c4c45af0982c8639e0042280c0000081c4c4000
  | 4 => 0xfffffffffbfdfffff7b460ffffffa500fbfff7fffbf4fbfef63060bbf6ffa500ff7effbffe36e7dfde6034fbdeee999f9f6eee3ffc3fe78fdfcfbfffddc6dbf09b6ee63ff834e38ed60020bbd4c68100fffffffffbfdfffff7b460ffffffa500fffffffde3fdfef1e1b440c5ffff2500e7f3ffe6fbfddd7f37b4607f7b7ba50
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2477fe956b11b052c58e3867eb9621ae2057ba116a11a052458a2862cb86212a2016a801280180524582284289042102472845ae91cc1089b01411952079948504204484010010008004100520100084677fffbffbddb0dbf59e39f7ebffb5af235fbb137a55a052458a28e2cb8fa52b2057ba116a11a052458a2862cb86212a5fbccdafb5ce1099baf5999fa879dd87473ccdafb1cc1099b0941997a8799587476957bed3dc3089b01c11b562fb94ad00411210421020000008002042820028472845ae91cc1089b0141195207994854308012a90cc008930100190006994010461569443103000800c1025629200ac472845ae91cc1089b014119520799485
  | 1 => 0x4400442000001089b0001104206000804308012a90cc0089301001900069940140000122100400893000018000688001572845ae95ee5a89ba5457953079de95542044ac85aa5a89ba54571530705a94abdfbb537a55a57645aba8eacf8fa56bbbffbaddeffbef764fffee7bdf977f7edffb77efb5eeffaffaf5f79f7779def79bfb32cda5eaef264af5e61b57115e7698d332412422ef264ae1e60a57004a72989220412422cf264ae1e60a15004a529ba800cc85ea4f240a75c61914115e549b88004884ea4f240a71c61814015e50677fffbffbddb0dbf59e39f7ebffb5af2057ba116a11a052458a2862cb86212a677fffbffbddb0dbf59e39f7ebffb5af
  | 2 => 0x6477ffb77b15b0dbf58e39e7ebfea1af6457ff337a15b0dbf58a39e6ebeea1ab2057ba116a11a052458a2862cb86212a6416ed337a1590dbf58a39e6a9eea18b2016a801280180524582284289042102676ddfbedbdd30d9b51e19f5eaffb5ad672ccdbedbdd10d9b51e19f5a8ffb58d670ccd3adadd10d9b51a19f4a8efb5896465dfb65b1530d9b50e19e5eafea1ad6404cd325a1510d9b50a19e4a8eea189200488104a110050050a08608886210820048800080100500502084088042100200000104a110040050a006000862008472845ae91cc1089b0141195207994854400452210041089b00011842068808100000000000000000000000000000000
  | 3 => 0xa04332504a31ef66450a666057862278ff8ccd7adeff5ffdbf7bdffcbcefffd9fc84cd725e375ffdbf6bdfecbceeebd9b88488504e334f740f6bce689c866b58dfa845ee95ee5fadba75d79d3479ded5dca044ec85aa5fadba75d71d34705ad49880004004224f240a61c60814004a50dca044ec85aa5fadba75d71d34705ad49880004004224f240a61c60814004a50dc80456214265fadba61d78c3468cad1b8d7ba516e33ef764febee6adf866b7adfe957fed7fe7fadba7dd7bd76fbdefddb88016a94ee4fad3a71c7981469de519880004004224f240a61c60814004a50dfa845ee95ee5fadba75d79d3479ded59880004004224f240a61c60814004a50
  | 4 => 0xb8d7ba516e33ef764febee6adf866b7afb9ea96bbcefcfff7ff3efda9d6dff53fc96ed737e37dfffffebffeebdeeebdbbcf7fed56f33ff76cfeffe6fff966bfeb896a8412c23cf764fe3ee4a9d046b52b8c332504e33ef664f6be66857866a78b8c332504e33ef664f6be66857866a78a057ba516a31ef76458a6e62df86237a
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x30800000001440c000000a204000000410000000010828000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x708100000038404000001c200000000a10a000000508480000028420000001420e000000a1040000004885000000244240000012210000000910700000048820000001840c000000c2040000006101
  | 2 => 0x460840000023041c00000a0208000004d10200000268800000013041c0000098204000004c1010000026080000001204100000024208000000e108000000708380000038418000001c20a000000e103
  | 3 => 0xc2610000006038808000300a404000144c2020000a071010000223481400001a2208000009110400000480820000023441c000011a20c000008d105000004688180000234408000011a202000008d100
  | 4 => 0x14261038000a048810000501240e0002809204000126890200009240810000491840e0002450204000122610380009048810000311a406000188d2020000c4690000006134808000309a400000184c202
  | 5 => 0x220310000010018808000711a40e000388d2000001c461038000e1348000007098400000380a2070001c049038000e018800000700a406000380420000014689020000a23481c000511840e0002850204
  | 6 => 0x244690100012234800000911840e000484d2020002426900000121308080009098400000484820400024049048001202481c000900a4060004805202000224610380011130808000881c4000004406201
  | 7 => 0xa04690000050038808002801c400001344c2020009a261000004d038808002601c40400058d12040002c4890200016240810000b012408000549020400028051020001223481c000911a40a000488d203
  | 8 => 0x11a261010008d1308040046898400002340e2020011a029018008d01480800468084000023009208000aa0910200055028810002881c410001440e207000a20710100051038800002881440e001408d202
  | 9 => 0x1a203100000d002881c006801240e0034006202001a003100000d0014808004a82440800254022040012809102000940188100048898404002444c20000122071038009003881c004801c404002348c207
  | 10 => 0xa80c4698005406038c00282611a600140188d3020a00c0718100115038810008a814408004500a2040022803102000d5240810006a0244080034490204001a224102000d1048810006881440e0034406202
  | 11 => 0xb00a4698105805130c082c0281c60415340063000a920071838548c038c1c2a4601460e151408d3020a8a00718105450038c002a2611a604151300e3020a8980318105412130c002a0711a6001503806300
  | 12 => 0xc0140918205891130c082c46898604162344c3000b11a031810588d018c002c4680a60616234053020b118049838584c234c082c2611a60016130053020b0222618105809230c1c2c0481c60e160148d303
  | 13 => 0x2a81c049839540e014c08aa0501c60e55028093072a11a029811508c024c1ca80881c600540388d3002a01a4698015002234c00a80101c6001a240d13040d1200498206494048c1032481a260818028d1304
  | 14 => 0x4a81c04983a5051038c1d280700c60494038053022ca280518216494048c10b20b12060859048d13042c8240518216412024c10b2051a260859028123042c81404982154d0028c1caa4801c60e550380a307
  | 15 => 0x4c8046898226402048c11306881260898154123044c0246898226006344c11300302460898018093044a9a003181254d0018c012a6800a604951300e3024a898071802544c018c092a2600c6009513005302
  | 16 => 0x8c00c6898246006028c123003012608d94500a3046c9200498236012028c11b009012608d50188d3026a80c4698035051028c1da82481260ed4044063006a01404983b5005234c09a80111a6009904809304
  | 17 => 0x2b2480046095904848304ac81c481825640a140c12320701460919038093048c8146898246055028c12300501260918024d1304
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 2 => 2
  | 3 => 8
  | 4 => 88
  | 5 => 550
  | 6 => 980
  | 7 => 295
  | 8 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xa91df91b7d65ff22
  | 3, 0 => 0xd66a6df3c620bc939b9661f18f8b58764e54b3aa4e3676dc31d75ded07759e2d
  | 4, 0 => 0xbca3fa3bb8e19ff2b36f22fbaef7a4e0ae2ee73eabe6f26aaaac1067a9ef4d84a7c7326aa08f64dc9db635479d71df6d9d143fcc98fb0eaf96e90e2186de2c828363b7bb7ec815f37c8a38857a01bbc879e2c70173e9d43a72b2800c721af6e172028a756eeb20176c5eb37f6bdc3238671a1130662c21105da489465d1f092b5bbfab2c53417bff4e3676dc4e3376b34d6ad0024959d2ef4431809e425134733db234863c84a23e3b84dd443b10a967315d9e7230ada8db2fdcecb32d0fca472bc44b3f29e164f126b7b89b25a3849c21ae81d31f1d05381bd77d551bd35d1e190e0ed418da7a82173331c0167e5b2b15acc4001516f9dc12b7a0e103d0a1be
  | 4, 1 => 0xfb7cc388fb2fc0a4f9629b38f6b25baaf4463eabf33a13d8f2cab743e1ec1810de7375a8dd28feb9daa08e35da6077e9da2618bbd95cf85fd0bcd39acecdae83cb2bbfb3c9cf0b2fc8230481c7541766c620bc93c5509d95c2fd3334c03ea287
  | 5, 0 => 0x1e7de0531dfc0f431dc097381d7d0a0b1d1882e41d0861f11bbf33891bb53ac11b6eaea81a4c688b1a26ebbe1a22247d18d7be6c178ffb8216fb2b69158cac43152c2f63146bcb5713f868fd13ee60d0131986011304144912f7213812cfa2d511fdd78711f29af21141184b11117f1510eb3f500ffecc5d0fc67fb80f9d16490f5909800f0260ba0ee1ce2c0e7a86140dba9dd00d5cc5340cc0023a0c4c699d0c12e4af0b322d4c0971ab690921c386081c2f11081ab69b07aff97907328bd3065c753c05fb3631054f383b04b2354404ad8729041e8f2704026cbe03f6909003a9dde60315e7bf0225f0000175fa69009e9090004744ef002e377f00060749
  | 5, 1 => 0x3ec85a333e55ab203d709c703ccaaf6e3c7e678c3c6f8c263c27efc93b6b91903b4cdca13accd0413ab9366a3a0a9062399a0dee3947343238d6d09836f4729e36a791023668a192350bed0e34a1630b32b121233290f945315d9e7230ada8db30063c7d3002d4d02ed6ce892e3e052b2dbc43c72d9edf712c87fcba2bdcb37a2bc15fbb2b93ab222a85ee9629ecb826297ac2d32966f66329575b3a2946074c290d4c9b289a3e66289650b32895654d284e2b0928431a9d27ddc76f274f2351270f455026b8b67926b6a7ec2634a40f25bacee12528b5dd24ee621324e132d4242965b1231d3a0c22d606a1218e43b7212cb0c320a4ffcd1fc306191ecbef85
  | 5, 2 => 0x5e4b3a425e3b2adb5da1695e5d43207e5ad61e2e59daecd6592a98a059155f5a58fb8ff158de6458588f09ac57f0949257bba02157a67e1056fbfe86569ab72f567f7af45665a0c45663798c5641d14a554fd00254a486a5542c094953fc16b953b303f551305d9250826275505729b8504807ad4f7cc19d4f551b614e4fb92a4e4e2a7c4e30e0834e24ea7a4e1e29484bf02e5c4af7c9794aca0d564aab188f4a241151499c8e17496f983549577c5048ecfb5748b7d82f487c97bd4755d69346dd92ac460062d745e7b39945b5e43e44febf80449f9e6a443fd2b04315b72041126d7d40e0f91940bfb32540bce91340983b5a3fc5410b3fb371a53ee37270
  | 5, 3 => 0x7ac733517a700eea793c796779255607788f83f8786a9979783d3ab077f6376b7722d68f768c893375706a75742c92ea73bf1cb27347b03b72ccad1771fc4fc371d8208071d3c4dd70b932ba7097f02a6f9cfa186d71a4816d12f2276ced3c186cb20a3f6c9e05d66c2133816c1bb28f6c15b7266b3cfc566ad4fde56ad062b26acfa46d6acbb8026a3931926a371f73699d440368eb110f687d9ad7684899d767f6bc6867e4042467b4859d66b9a567666cb79165c738c965c483ba64e5daa96444741063732b6f62a4eba16287bc22623ab93e620213e561ef3d89614633326140f89b613f47f2607554fe6067de195fa252e15f83208a5f190a245ee37aa5
  | 5, 4 => 0x9418e5e593a92c4892cb2bdb92ad7a4f925a46ce9194efae90e59caf90deba908ff2621e8fcc22598e7df9528e4e96f98dc2b1358dc1a1c08db4fb2f8d78cce98d51b74c8d2416f98cc930058c514a438bfd632b8b64cec38a94b6ad8a85d43d8a6826ba89ed4bb4893b7b1b8920a8c3884645e2878c8a768772c1a3871a532887103efd864759c08604920985e04ad885c2267e8536c9ff8515ad87844af0b38437748983b4a14a83aa7fed838e6a3282cd5018829f542a8270139f8231ddf281bb3d0a817e9616816c8bab8164c14480b978637ef738cc7e3cc3347e35c0667df482c07d5b0da77cd1555a7c41cb637bab77fd7b9547747afd61e87aeeef88
  | 5, 5 => 0xb2e80e6ab296f3b5b1a7ec31b121f1c7b0e84a42b0d40171b05a82f2b04d1a12afbe30a1aed731a7ae6d5f76ae2c4863adf15047addf9826ad7c3b22ad5d6f63ad20a810ad1ee834ac39f184ab68dfc3aafe45bea8f331a2a7c1841da75571daa6d9ebd8a6cb8194a5e72d92a5b10122a453c9e2a4075435a3905428a348a2a8a25aa8dfa188a116a064e9f69f7cbf2e9f25b97c9f2155ff9f1b2c3a9dc42fc19dbb51a89da4e40d9cba6afc9c5ded149bea8aba9bce57c59b6bce359a961dca9a66f9519989c97c9989686398f0e36998eb560f98a7358c9842069297b8a175971888c896e90e2196bdc0279670de8b9609ed8695f5de4b944486c394235894
  | 5, 6 => 0xd2b82223d29cce64d293e6fed1f8563dd16902efd08a5e1fd042650cd028a83bcf98191ccf306925cedcd480cd3a9069cd2f0d85cd0f4b53cc614dd7cbfefd72cb886699cb5c2f4ccae30c38ca89295dca2aecc6ca181768c9ccfe36c9b32c3fc99bb4b4c895c246c88f22a1c7e54803c34d2613c2d17f4ac2001610c1c4f62ec18b3d4ec09a0431c00c66c1bfbc4d54beff95aabe7e5ddebe3942f3be0a6c00bd42df46bcd1ede7bca066fabc6bf998bc681aecbbebed38bb68cac0bb5f4a95ba8ebcf5ba4c7499ba29a918ba27e1eeb9f5ed8fb9cefc59b908836ab9008b56b8a7b1e1b7c6adf9b7888965b77541f5b76fcb99b5d57b31b4a27dceb3820986
  | 5, 7 => 0xf005d37cefc24054ef584002eeb7aa75edb90155eda18279ec6c2813ebc6b0b4eb6cf932eab98105ea0a2e06e9d66062e9c60a26e967b6cee8c88739e8be1fe4e87e270ce78bd488e773aa03e6e3a0b1e6d98c86e675158ee641c63ce53e9da7e53119c9e48ea810e4293e0fe400c212e3a6d919e38cb811e359d635e32130dce22de6d2e194a513e16f9370e0ceedd1df053883ded8a334dec08655de48a0dbdcd6367bdc173359db9e4cb1db9c9638db00e474dafa09cddaefe8e1da911d02d9f3b9b0d98c8fccd9246f10d91d6de5d8aaaefdd833e702d79c0683d78fe606d761548bd7191417d69da57ad6573d52d53b4545d51f8f5dd466440dd42b9155
  | 5, 8 => 0xffd9ceb7fee00e78feae0747fde683b1fdd81bd5fd410f6dfd02bf18fc979e37fc8c9ccdfc3bf0b0fc2b3eabfbe65048fb2fc0a4faad326dfa997f26fa15f342f9b3eda6f9b2bef9f990dc93f8f1c129f8dd6afff845e756f7fce3f6f7f25298f7ced09af74f5231f54bafe1f52b27d3f3ebca0ef366a954f2b19b2cf21b0e61f2065e42f1cbbe7ff14e981ef14d9666f07eba24f0097258
  | 6, 0 => 0xe897c150e38edfe0de0dd950dba9dd00d9300fc0d49a49e0d37ddb40cd6b6c20cacc9c70c8a0f8a0c87b5040c6c74c90c61a4120c5265060bf6aff00bb12cac0ba1cbd50b8286f50b1418d30b084c7e0acb70730a9b4cc20a8e3a9f0a66e94c0a629b5b0a625f7c09b60e27097512620956c6540921c38608b44d4e084f9ed807273210070b39a406d750220634c159062624d4059db1ef0587a83b04aa7866049b4837045daa990458d40a0455c2b103ecae3503c89825034264f002d9505f02cbea1b02bb202f02b20a22027a716b02779ebc0246c6da0225f00001faa20601b7ba030190d498017ce5a90175fa6900d52aed00ce8e0b008dcfa1004e3c92
  | 6, 1 => 0x1fc69b7f1fa1580f1f9077f21f61bee41f30f4751ed416cc1e2e0d1b1dfc11741de9bcd31d8e990b1d7d0a0b1ced0c4d1cc804401c787dda1c5ec81d1c5c91a51c2ae96d1bfd0c3a1b918e511b8ad74e1b6eaea81b03710b1af43be31acaa00b1a4c688b1a321a3319e165e7198029bd19692a42192975a318eaad6b189c78d7188499411830520e181d739f17e019a71777e3da169205c0165bb30316531dc2163bb7991601f5b215a71cec157e6d0b1511ee0f14f78c5e145f5a021431448213ad36e3132502d512f6b9a712e7985112601c7b1233023a11f509e511cb140611a94aa7119dd35d11071bae108dac320fa46e150f90abc10f0260ba0ecd3607
  | 6, 2 => 0x3124f8e930b568dd3079ba293054c72a2fc9bc122f62a5192f037c692ea9db122e4b20502e3ee6f02db701f12c9e3f502c94bbd42c69e8412b752c972b4e126f2b0d63ab2a3c778929c3e17f297ac2d329722d9229575b3a29474ddf293c830e2923d4d828b8e6202898cb4d2883f1af287fc12527f183d727ef703527dbb64b27a1c114268cc29c2610cf25260a8e4425cb9ed425a6cf05259ab2012564c3cd24f67355247b558323e13264230600112304028f22fac6a922f4d26022d606a122d2168822cd3ff922acad7822967392228a96bc2268906922279aac2204311121732bfd214ab4032132da882132ad0521125d1020af2342205cd2b22002f119
  | 6, 3 => 0x45d6b78a45b2571c456653f0451a4d88451576f944f4e47844876e4043e790dc43bb62fd437f551f4370c8e142d8e862429c166b42951ab842879d0e42843a09418fe6e0415556f940ffff86407827244076441b3ea6ff1d3e48b9c53dfae2383df7d41f3dd9b0433d8a7e9e3d3c72e33c949f8b3c7702aa3b71aca33b303f923b2cebd93abdc2cb3a6595913a5696633a3a9d8c39e46177394dc60c38ac55b2383af0103809ef63377e44a03735091f36a9990336483ed935f9b5be35ec4fc935c60b3c3543178c34cc4da034b5503c34a43cfb346d1481343a778233f7afcb33d37dce33ab1adf336d3d2f32fed03932b129bf3270d0353263983f31b690a0
  | 6, 4 => 0x55685b1355407b745513424154ba8aff5460c2075440208d5405691853159f3152d720c252d370a652c3d8de52b08be251e9145251c4799f515898b5510ab3e850826275500e19b54fcb89ef4f3c71304efe11f44ead7f474eab6c1c4e9d80844e4c41494e23463b4e2038224e05abc54dd7208f4d9959b34d6ac8b14d5a0b6e4d575a874cdd78354c5d99024c0bcfb04b8f84df4b78dd024b22cc094b1d88fc4af7c9794a9186e64a1585134a04caf5496b0e2c49695d83494c36cd4947603e48ccc04748be88f94847a9984813185a47f4b12447ed4c42478c2451472b8015470d903646eb758f46e69f0046a16a614698b6a94638bc03462b327c45dbdf29
  | 6, 5 => 0x654b89a964f0cf8564dd51b86478f732646eae55643041b364148c4a640be14563bfde1963bf5b5663916802630bb279627b57ab61a70c1e61659f0d616127b160db2c2c60400b1f5fdf75975f4ab62b5f48742a5f16e8875f0c324c5e493c545e411e775da2436e5d401cc25d2b16f85d08a05e5c6e45505c66700e5c254a395c2271835bfde1b65bd0e1fe5b95fd0c5b71c5cc5b6b58315b4e25cb5b3c5fc65acbfc2c5a0c61ea5a05aed0595e3bd158edd83758de64585841244c583486c957a909f25720cd93570fab4e570c62ed5703929356f14f61568a26a556662a565663798c5652ffc655ff1b8d55f662e455f47a5e55e29c2c55a2ce2655685cdc
  | 6, 6 => 0x778f46e5778d04e4774fc68e7721d0ad771615aa76cac63c767568bc75cb433b75bfde5e754f7ac475258c6175219d9174c6618e7467bdce7458a5b673dcc70273cafad47357987a7341758973108ce672c007307256b484717298307154e36570947849705f5ab27056f9bb6ffec0b26fe37dc86f80445a6f5b71066ecbae436e6d359b6e52c99e6df7ffd56d60df906d21b46b6cf676336cb2dc486c96a9536b84add26b6b195e6b64c3c96b16b0966affc4466ae8357a6a3ce8246a1cf05769eae92669d2672b69869fd468b5ef586818ec616805e3e36739301967075e8f66d23f1466be2fd9667b63c9666ca28365b8ffe165850a3e6581fc25657bde04
  | 6, 7 => 0x899b5b2c88ed226188c625e0885564c38850daf3883d938387ca332587c4d51487b8bdbe8772b8bd87103efd86a4b7ff869dccbf85d52f17856c076f854fc02f83f86d5683e9b1a883c93e8c83c36a88838c2d66835f4543829f542a827b5f3f82703dbf81ea37cc81e50c078171befc8114018c80b47e1d8086822f803542518031d17d7f9f83357f2f1f9b7ebf43587e8a1b3c7e3403177d450ac97c3341ee7c25df2e7c218cbe7bc6974c7b8ea1d87b5424d77b108e6e7b060b4a7ad760e77ac7cf797a576bdf7a2a6c2779bb8330794bc9937908d02178f38eb778de535b78d629fa7899a713786a9979782bb0cd77fd2cd377fce419779807027793d322
  | 6, 8 => 0x98dbc15098b91b82987c99cd983bf40e9828166e97f6260997e8463297cf8d0497cb90749769d491975ad49096fe56a896fe419a9682f3439624fe029616a9559589ac89944a2e7a94419939942d5f50939d1a65937b27ba936ce88292e0eae292c8679e916255bf911d47339113e54390a2d5f7907eb66690753431906460399038eaa2901e14b38fc7e7388fa05de78ef597258ee83b4b8eccc9f28e99398d8e3259cf8d940b7e8d92e98c8d804f7a8cf80f258c741fe48c6992a28c678cd98c3c2eb08c3335ca8bfc1c6a8bc59abf8bba69b98bb2eab58b817c738b4ed3b78b42871b8b121a6c8af0337c8ae601398aa06ca08a788b018a40e07d8a08d164
  | 6, 9 => 0xaa3a06aea9ecc09ea9baefbda9a85de0a963a80ea8f57f84a8645811a8583794a854b0e1a81d6617a811890ba807914da7693e4aa760a909a729ab3ba70e0299a66b73d0a5cc42e6a5768d0ba52e959ba50c4b32a4f3e2e3a4c3963fa42360aca415b59aa3c42c1ea3b370eba3aef473a3a94a58a387ee4aa35c388ca344318ea2c0a7cba2748b32a251f77fa231547da10bdd64a1077a58a050116c9fa5260e9e7b78ee9e42a1ed9e3ededf9e3a08509e02e1f79dd6d8d89d7f53be9d7624069d0ef0249c5ded149c2480da9bea8aba9bdb4eb89bac1f179bab5dc69b705a969ae3e4e49aceef429a954fc49a56e7479a13b06899bb95ce99adaf009912fd3c
  | 6, 10 => 0xbb177354ba8ced67ba704d6eba4d68aaba1b73ecb99fdcb9b95b0b27b946789ab93b5818b8bb4bb8b8bb1d8cb8542616b8286ba5b80a71d5b7b62a5eb7888965b6c6d4c5b6c54c0fb67e990ab63394dcb606ef35b5c35ebab556f99eb52921e2b4ac7a14b4960c79b3dbc1acb35bb54cb2eb0cf7b2b64ef5b292b872b228f2f9b1d485d4b1b261dbb1591820b0ecd6a3b09fa536b05b3e09b052e278b03ba15fafcd8a11afa0f4c2af7cb48faf429725af404625af36760daefed914aec75f7dae8465b0adf15047adb9dbc8ada7b7c1ad9e8809ad52cb20ad2358f7ac4f4f5cabf801fdabd51d39abc93602ab851faaab4acb4aab0222eaaac4ed16aa7d2a0c
  | 6, 11 => 0xcade44d0ca59c00bca592e21ca3e4c63ca00c3fbc9dea9d3c99da8dac9881c21c8babafac880025dc84a408cc8256e88c81479e6c7dd8b25c745f7c7c6d5942dc6a20a28c68570e7c66b1334c614016fc60c631ec5f72b73c5cca07bc514d732c4bcc232c47b5521c4524139c42efae2c35ab58bc2e35fefc298486cc21db647c21cad70c1e6615bc1e0bd41c1cfaa8cc1bc5cd3c175fdc1c0433bacc004e44cbfe16884bfc72a69bfc61c14bf0d6f43beee7afdbecf7490bea99b95bea236b3be5b8fdabe1faf0dbdc1b26ebdb3bc82bdb2917dbd3faaeebd0b03e3bd096a4bbc90c99abc4c08d0bbf19a05bbd9db36bbcfae2fbbc4dde6bb940b97bb60f130
  | 6, 12 => 0xdbeb1923dbeada47db90bee5db8fe4d5db6e467edad9dbf7da52a8d5da0cf52ed9ba8e7bd9857ab6d959d3a8d8f71de1d8784b07d842c912d7fadd61d7f4fe56d7dae7b5d7c9684dd78db3e9d76e5bcad758946ed751fffdd724c6cad701b923d6306835d60899e1d5bcb76ad58608c3d4fe26c5d4f503afd39540bfd320e603d2e7d39ad2e39696d24f3d7ed22d6178d20ec55ed1a3798cd18ace25d14df5b9d10f967dd1041aa8d0ffae46d0c024c5d0b426f3d0a22045d022bc88cfbc9d7bcf0b657fcef92f5fceeefcbeceb00d4ece8ba950ce81d2c7ce5365b5ce368324ce1d5439cdc14d5ecdafde01cceb01f4ccaea1d6cc823daecc1365f1cbf81232
  | 6, 13 => 0xe8cda7e7e8c4ef3ee8b34a34e897d68ce8584d10e81a287ce806e10ce74b98cbe7144523e6d81cd8e6b4508fe63a43c7e637154ee5f45f5ae5d0dfdfe54deb55e527ab90e4defb10e4d7962ee4d342c8e4c0ba8be465ed47e45b3308e4293e0fe3cc65d7e3b2ff31e3a77b58e3374a6fe2c62915e2baec80e26772a9e25fb86ee20969d9e1cc9e4ee1c96b12e1c69957e1993174e15f2816e111679ee0f1d295e0eec47ce0ceedd1e0a5ace9e091195fe0763799e067e60de05ac0dde02934b5dff08f5cdf4fa328df41bcc9df3c9b81df1a24e7dec9a7a3de8c5d97de84921ade5368c5de2516c2ddc5ebefdd3bf3c7dd2858bfdd1cfeaddd0563fedcb51a03
  | 6, 14 => 0xfa6ae68af9d5eae9f9614b17f95db6dbf94cae5ff90b6c2bf8b5aec8f860f8d8f81774dff7431564f73a450af72801d8f6fb84e4f6a1b0a2f69c533bf641dedbf62b2cd5f605cfd9f5e077b7f586dac5f5868279f57b805bf52a2d93f527aff2f4fba6cbf4ea17cbf468390df4066f6af3f38099f2fa8b55f2c96c55f292bc2cf291b527f247ff5ef230ede7f2225892f1f50251f1b39540f16d515bf16cf58ff10cd789f0ff085df0bb288ef08ace16f073abdeef498f59ef20e468eef18329eef01a75ee866ba1ee82f3c0ee12eaa0edf8dadded6ebfd1ed57a283ece53379ecbb77f5ec41c299ec15a85debb17d13ea69ba29ea62a9e8ea4c378aea41d88a
  | 6, 15 => 0xff8522faff8168a2ff6c62b1ff603a73feeaa388fed2ac28fe8f32dcfe335023fe204cf4fdea5c2efdcc2f80fd79d2f5fcd1d18dfc8bdfccfc7c53a3fc5bfcb0fb7688d6fb6f23f4fb338640fb051340
  | 7, 0 => 0x364a4db3344b04db33b1da3133179d5930d9886e2f4793972dd52a4b2d2ec19c2c72e1272b7939922b11d46e293946c127a96b34272e7be4260be18e22e7d85c22d606a122b211b62094c3432093db7d207b194c1f65d2121ef5f5cf1c69f4651c311d641c2d5a561c2883c71bc5544f1afd6b9b1addd6a11a8e1e561a4c688b1a14885b1a0fb1cc1a053ebc18e499a018db69e8170178b316d186f815ba0beb15862d3b1558500814ecd21f1468f87a1413797913a139f013782800128d66fb118b95dc0fb6f6d10f0260ba0e6d31dd0bbb6049093102920921fd800718309706b4a15705b8ae9c0458878d03f69090030c6ee302b20a22027ee22e00c68e68
  | 7, 1 => 0x6d380ad06b1f38d56aa2178c6a303e106a0f8e076970320268b6b4d467920e0d670c46a466bc235e66a1c5ab6658f8196486d202625468be61acb038606fa20a5f4421ba5ee04e0c5edd3ff35e9428605e5661845d31e4305cc46df85a1cbe715935bcbc58f1d00358810f4c5841244c56fd873c56d22bfd55a04673541ee3ac540a89c653c2227e518fca9750b6e6734f79499c4cdd78354c2eb4744ab3dc834a70b92548483b82477de1c94638bc034602f55d44c40fa444a5189043fade9543e5a6ea42ab3da94086c3e3403a9e373f6479383e7591563e70bac73d4ba73d3d45a29b3cfbeaba3c8ad7983bdf02243ae318bf385ec8e5380242eb3734f411
  | 7, 2 => 0xab3e2563a66fc64aa3ff4a9ca3f909bba3e93791a3954a7ca17c7881a0c48218a084ef099f2155ff9d1f6fec9cc292439bad3b4d9b069df19ac1dd279a1964e499e6bcf199132926990e529797e33a6b968af44e949eeb84942a331092e607d5929fdabb92590b0991438a00904e97f28f97c61e8f8041d08e8a03fc8dd355718da572488b553ef58a788b018902944a88fba1b58889c8398616d1628515ad8783f3b09a812576f380c7cbd680ae66f57e247a307d53b1247c21cb9a7b02583c7a43a7a57a28e3a87a0369e27990861f78cfe2db77c46660778f46e577386b9a752bb62674b1f441748c7dac726413ef7023c50b7010d4096df8020e6decaa00
  | 7, 3 => 0xe09e1052df958795de2e8696ddc13115dd36efa1dc3084fbdbc30ec3db1e1da6d9ec5d2dd9847883d8ba77a3d7d38b32d6e04b7ad6dc53aed6a1a5a8d6230240d579ca03d4ec02b3d4c381b3d48aa8d2d3d117a3d1b845a8d01a3397cfb2f516cdb1a519cc8bfbfbcb4886e5cb321019caab03fbc97e0056c75f5362c6ce2167c5dd817cc56b0a9bc354cf67c308c8ffc303f270c1a9de74c13bfd6cc0e03709bffd4df6bf67a6ecbe64bf92bc957a94bc4a4808bb78fa15bb2aee5aba831b02b9e1b98ab960281ab9215fe2b91b6750b5238496b4a3fd61b3e83135b1596aedb0278563aea3e454ae49616eace314b5acde3e26ac985689ac2d6267abb325fa
  | 7, 4 => 0xff8168a2ff7f26a1fdedc52ffd1d9b12fc34942dfba20aa8fb04c917fb02aea3f9248aaef91910bef87470a8f845e756f62d155bf6194ea3f39a6816f3959187f33df63bf26a795bf2563945f1daae9ef1b9764bf1252440ef92fa52ef6113a7eee21e93ee56ea99ed2719abecf6a2d9ec59dfdfeac8395dea1dd9a0e9732949e82b639be75a574ee5da3f9de59d0667e527ab90e2cbcd2fe1ae5990
  | 8, 0 => 0xff13f26ae4fac21bdf9b2bafdd329d31cf7e460ebc640ccdbc5f363ebb341e12b5f0be62a967b5099d544d89987c99cd9374a8b289a9dbc081e50c077d6da2187a230fa478f12a1a771306257407ca1a638b81de5bafac8c43cbfcf33d562263104786800f0260ba0d6ebd47
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1168b
  | 3, 0 => 0x6022c74c96022ce2c9
  | 4, 0 => 0x45b088a8b808d15eef45b811c16388d164c51d15516346c11ce0ed662c416d544a2c68d71a22117050b41c368b1a1c48a2163235164433aadb48b6f9942ce345a2e068b602b5acae
  | 4, 1 => 0x38ab46a550b3b09e3445ba0688e45a2d58c90b8d11cdc458591054
  | 5, 0 => 0x42145eb096e0c47cdf692942c9f25859622249b7468bf0731868200b2c604c8732e1caf0578111405438d42c007c0843c861a2356a5c22b800ab70aa2cb0507eb79d24a030d02c44
  | 5, 1 => 0x632b91c341dc0970157038036cd8985cb00e0d82868ee5ea04668d4739c2a3b0db1c0ab410a317ecd682b9f82218250c034314087c355d2edecf065b6c6ade0a90ce6b01a4090805
  | 5, 2 => 0xb2c47c557ab807c175ac4868bf04b4cf01b780edd6e15736d7c431a2edf6db583640c1e2babd668865ba80a7d7fb642eb95aad4380e5ebd0cc1a0aad510c644114670211134c2dd
  | 5, 3 => 0x2281e04c46240062310b36d443462a21c0467a8d4541077c197a21823c1dc210ead96a1e6531c38bc1a3915cf26e0580ecd0c8f5c08b5885e04cb22454402447164182261025dccc
  | 5, 4 => 0x2f81570c86e8d0681b65b9de50822385ca8b10b6c282185b6e10b122124acfc2c1242adf43421ea316e0589033093bd7a1a7a33d3c1d19b1d6adc70c355ed17d3c00a56643182c1c
  | 5, 5 => 0x7bb1468e6830fa08311a2d5c4ef43af1e0f12b0f9ea0587a399aae640d02ec16217c2cfe1a2bc2c616e28d1ab4662c6170a520d208e03aa9994bc140c012535c038aa1b1a0d098dc
  | 5, 6 => 0x5a8d0690719a555ec15c2d51ab12c320c6ce1ac1d6ac4031798a170bc58acb78cbd516b0188d5668a0b8bde05502b75eadf1ab7c6a3e6d8681c342bbcd86b80485a26b10b12502c2
  | 5, 7 => 0x4c4012095f859b81602884420e0cbc1e06e1a0506adf722f96634578d21821640f915140286c2d114685876341a3c413175ab7e24b47a2fc66f7784006a31573e41cbe780006902
  | 5, 8 => 0x11af0030161c8a5c2e97cf257a2c68ae42c1db6de8405414687b345bc121a0c5be8e8c3517edc199d16091
  | 6, 0 => 0x418a0de8702991345f4083d36951d814b4320497cb07b2c110fc8140aa412491aa18be7d1ea3c3a2329844c8951e1b8dc6641075064431124981f3311006202f80c104a118f03a3b
  | 6, 1 => 0x2b1883e571f10c769404234ae080383d186121a284602008503e9c52850de62499e4765142228ae8437234860f28a107206460f8129436a11080f2184cf8a01f0ec3805029a8088f
  | 6, 2 => 0x4844d2831e1fcc23d119040a7e4915d36490fa3cc44307814f28a49190c20902a1014953e0141e4440158628f31814c88d4a81c78732e170123d118000e9e2ea5c88061727d1a09
  | 6, 3 => 0x312547c4321814d29529261328f0315d28613e99138951e910e4622ca3c7c110c9f0806c1f024788a038083e160427060192c054ac5c35160c8560297d429d46829347f089ecc25c
  | 6, 4 => 0x3717c0606028152a11309110409030f914110505c68063a0b84444050f0b2633e1240a5607a88d4a8202292423018f8129a189191a8d4f805408f2ba40be8a372512822320940a49
  | 6, 5 => 0x412009a5f3e18924951f015268311100d8a14f0fd364e2b28004a11e10c0a07409891a1f268f92a110a8f8c2632c15928632c024f04340911409204a11068f0198c78790f160126b
  | 6, 6 => 0x4317d2c5f0308cc684139580a3b03070785c2c290ae814208c7c3b03198120525158882530a0cfc8a41a546e3c2b024928d330ec9a950322892943e868364902814928f03228b809
  | 6, 7 => 0x4a248ac8154984865f0507d0c0824a30dc6f45210be11011a4ac7a028ec5a814ba547e32079887c1e420d14023309854e5a0fa4cdc6f310f92a28029113e94318280c003616cbe05
  | 6, 8 => 0x36a704c623d250864d1f0f492583ca74863b268c0007e1e8ec0c241d8f062180e8f8c6063220c78440517cc29b1197c0a0a2ca04687e2e95d1a6e451880a641f020780f049d40a05
  | 6, 9 => 0x2e00c22014d9f078010011118341800114000387cf8050ca6884824f230527a37a6c0a064f96d14030384076270c960ac5630904c4621f1613ea41e198c47b2f8b8d28d041243e19
  | 6, 10 => 0x3097084064e24c5e4042210b0140008d280a2b08cbe2c028f40a1a05025088407a4006a106824ac900109c020813858b65c1fa10d6092921cc43c1e0c0ac8f1f024c46f2c064fc3b
  | 6, 11 => 0x4f911408f309bcbe09320f89c0508a54c658218ed1805221080c82289c91e3f499d87a8c3798cc4324a9600e8f4000914564e230767c0695d1a1400824880a1e0ec785f3103d0094
  | 6, 12 => 0x2b984861f3724c3457408143e66310343a1d4aa10ae491097c2457079b51a9c501e80009320ec0a3e249b886060284502094689d1e8a2f808380a4781d2861541f936831e10cc43c
  | 6, 13 => 0x1e8f8888f0b028c20932018008f4a8200a6f438ecf88d029100e0835211326c1e184be094d015007d0489c0c3d2b018848c37935423255284041940a78be2f420181401050ed400d
  | 6, 14 => 0x2934223c31a691e80032494c842ea001a9400a3002352f97c5c0a4695cb0052da085c631d99822580281934442b205087f47959029332004ee951e874648f36911023804a74121e
  | 6, 15 => 0x20860cc81460f45c4d001bcc23d479700a1f1d9f1409f
  | 7, 0 => 0xe83c1a080007422271b0443a23010a4640a078b05805158440207118743a2b0f82422231389c58291481c461f07834461d180a428070683c081f0787c6c290e8c058110c8183a19
  | 7, 1 => 0xe89c22320886422190c834642b0c8c83223078343a2c0a0144e2b088641408078b06c00088d81e3618028220d180c846250108c3a32160b81a2c1183c1e2e088740c27138b02229
  | 7, 2 => 0x118440032048744e00068c83e30068a43e30088ac562c170645c1f160641e300f83c4e11000740223088c8580d0783c642b07834281d0a03c5802028500a14160b83e111588c5c0f
  | 7, 3 => 0xf8a44e110e81856270f80846290c88c5c300c83c5c1f118b8321f078c83a060e8a4321f0783c3e30180d8521d078441a321b07c0407158a41a1f038743a1f11808460f078345611
  | 7, 4 => 0x601e0f0f84422290c8646c2b0f8a4321d0e8743e0a1708c4e0f0f8184e1f1b08c222b0e8504e1f08824281f
  | 8, 0 => 0xe07000000000010080402010000002000080e070380804000101c0800
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_128 roots_128 8 s ws hint
  | 1 => checkCutEntry dom_313 roots_313 6 s ws hint
  | 2 => checkCutEntry dom_456 roots_456 8 s ws hint
  | 3 => checkCutEntry dom_511 roots_511 6 s ws hint
  | 4 => checkCutEntry dom_617 roots_617 9 s ws hint
  | 5 => checkCutEntry dom_625 roots_625 5 s ws hint
  | 6 => checkCutEntry dom_643 roots_643 5 s ws hint
  | 7 => checkCutEntry dom_650 roots_650 8 s ws hint
  | 8 => checkCutEntry dom_658 roots_658 6 s ws hint
  | 9 => checkCutEntry dom_660 roots_660 5 s ws hint
  | 10 => checkCutEntry dom_663 roots_663 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_664 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_128 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_313 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_456 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_511 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_617 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_625 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_643 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_650 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_658 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_660 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_663 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_664 goalM u ys) : RunD dom_664 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_664 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 31 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 31 → Z 4 i = true := (range_split z4_0 z4_24)
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 96 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
private theorem z6_72 : ∀ i, 72 ≤ i → i < 88 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 88 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
private theorem z7_24 : ∀ i, 24 ≤ i → i < 44 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 20 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 44 → Z 7 i = true := (range_split z7_0 z7_24)
private theorem z8 : ∀ i, 0 ≤ i → i < 8 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 0 = true)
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
def RootG (s : Nat) := ((roots_664.map (· &&& dom_664)).sublists.all
  (rootCheck dom_664 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

theorem noCircuit : Lower dom_664 roots_664 goal_664 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_664

theorem low_664 : Lower dom_664 roots_664 goal_664 10 := S_664.noCircuit

def dom_665 : Nat := 0xffffffffffffffff
def goal_665 : Nat := 0x337533753075ffba
def roots_665 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_665 : Lower dom_665 roots_665 goal_665 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_664

def target (x : Fin 6 → Bool) : Bool := (3707926446626701242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [1]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_665.testBit r.val = true →
    roots_665.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_665.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_665, Avail mask256 roots_665 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_665 hfan 0 roots_665 roots_665 rfl hsup0
  set out := (execN C.gates roots_665).getD C.output 0
  have hout : out &&& dom_665 = goal_665 &&& dom_665 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_665.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_665 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_665 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_665).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_665)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_665).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_665 &&& mask256 = dom_665 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_665 = goal_665 &&& dom_665 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_665, hd63, hout]
  have hncT : ¬ IsConst dom_665 goal_665 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_665 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_665 roots_665 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_665, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_665 roots_665 0 roots_665 from rfl) hwsD
  have hL := low_665 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126522__k11_aux

theorem PEqualNP.Outside.V_meta_126522__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3707926446626701242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3707926446626701242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126522__k11_aux.upper, PEqualNP.Outside.V_meta_126522__k11_aux.lower⟩
