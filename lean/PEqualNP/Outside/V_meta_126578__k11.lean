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
namespace PEqualNP.Outside.V_meta_126578__k11_aux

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

def dom_135 : Nat := 0x2000200020002
def goal_135 : Nat := 0x2000000000002
def roots_135 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_135
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(33, 49), (17, 49), (17, 1), (33, 1)]
def r1sG : List Nat := [0x21, 0x11, 0x11, 0x21]
def r2sG : List Nat := [0x31, 0x31, 0x1, 0x1]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x111111010101, 0x212121010101]
def goalM : Nat := goal_135 &&& dom_135
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3276245327b5c6f118495a55
  | 3, 0 => 0x3276245318495a550c4c6eb1
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe24282
  | 3, 0 => 0xe220b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80008000000020000000200000000800000008000000020002
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 50 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_135 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_135 == dom_135) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_135 goalM u ys) : RunD dom_135 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_135 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_135.map (· &&& dom_135)).sublists.all
  (rootCheck dom_135 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_135 roots_135 goal_135 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_135

theorem low_135 : Lower dom_135 roots_135 goal_135 4 := S_135.noCircuit

def dom_136 : Nat := 0x202020202020202
def goal_136 : Nat := 0x202020000000202
def roots_136 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_136 : Lower dom_136 roots_136 goal_136 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x200020002000200, 33, 41)] (by decide +kernel) (by decide +kernel) low_135

def dom_149 : Nat := 0x22002200220022
def goal_149 : Nat := 0x2000000000002
def roots_149 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_149 : Lower dom_149 roots_149 goal_149 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x20002000200020, 1, 5)] (by decide +kernel) (by decide +kernel) low_135

def dom_160 : Nat := 0x22002200220022
def goal_160 : Nat := 0x2000000000002
def roots_160 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_160
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(33, 49), (17, 49), (17, 1), (53, 49), (5, 1), (33, 1), (21, 49), (37, 49), (37, 1), (21, 1), (5, 49), (53, 1)]
def r1sG : List Nat := [0x21, 0x11, 0x11, 0x35, 0x5, 0x21, 0x15, 0x25, 0x25, 0x15, 0x5, 0x35]
def r2sG : List Nat := [0x31, 0x31, 0x1, 0x31, 0x1, 0x1, 0x31, 0x31, 0x1, 0x1, 0x31, 0x1]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x50505010101, 0x111111010101, 0x151515010101]
def goalM : Nat := goal_160 &&& dom_160
def NN : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf38e292a73cdeef40d585ee8
  | 4, 0 => 0xd48fe98d726651c04e52d9f231a82c37110b0d540ef73e2e
  | 5, 0 => 0xb360ccca
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x78cd906883
  | 4, 0 => 0xfab415031993d634d594d504
  | 5, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x880088008800022002200000000880000008800022000000000000800080008000802000200020002000088000000880000000220022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbef9a9a4e808fd80275b1656
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4cb4cb4cb4cb000fffb34b34
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3080e100420284000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
def CN : Nat → Nat
  | 3 => 8
  | 4 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb360cccaa62b7c908a309aae726651c04e52d9f24ceb3cbe3f4f71d40f65b5da
  | 4, 0 => 0xb360cccaa45d64aca102e9b865e41ff257e20e144ceb3cbe471210be43689af040ee511a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x324ad2
  | 4, 0 => 0x1000000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_135 roots_135 4 s ws hint
  | 1 => checkCutEntry dom_149 roots_149 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_160 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_135 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_149 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_160 == dom_160) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_160 goalM u ys) : RunD dom_160 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_160 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_160.map (· &&& dom_160)).sublists.all
  (rootCheck dom_160 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

theorem noCircuit : Lower dom_160 roots_160 goal_160 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_160

theorem low_160 : Lower dom_160 roots_160 goal_160 6 := S_160.noCircuit

def dom_161 : Nat := 0x2222222222222222
def goal_161 : Nat := 0x2202220000000202
def roots_161 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_161 : Lower dom_161 roots_161 goal_161 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2200220022002200, 33, 41)] (by decide +kernel) (by decide +kernel) low_160

def dom_172 : Nat := 0x222200002222
def goal_172 : Nat := 0x220000000202
def roots_172 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_172
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(37, 45), (13, 45), (33, 41), (13, 9), (5, 1), (33, 1), (5, 45), (33, 45), (37, 41), (5, 9), (13, 41), (33, 9), (37, 1), (13, 1), (5, 41), (37, 9)]
def r1sG : List Nat := [0x25, 0xd, 0x21, 0xd, 0x5, 0x21, 0x5, 0x21, 0x25, 0x5, 0xd, 0x21, 0x25, 0xd, 0x5, 0x25]
def r2sG : List Nat := [0x2d, 0x2d, 0x29, 0x9, 0x1, 0x1, 0x2d, 0x2d, 0x29, 0x9, 0x29, 0x9, 0x1, 0x1, 0x29, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x50505010101, 0xd0d0d010101, 0x212121010101]
def goalM : Nat := goal_172 &&& dom_172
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
  | 0 => 0x99a5240af75b08a4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x45c7cfcf00c3ff3c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_172 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_172 goalM u ys) : RunD dom_172 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_172 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_172.map (· &&& dom_172)).sublists.all
  (rootCheck dom_172 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_172 roots_172 goal_172 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_172

theorem low_172 : Lower dom_172 roots_172 goal_172 4 := S_172.noCircuit

def dom_183 : Nat := 0x2222222222222222
def goal_183 : Nat := 0x2202220000000202
def roots_183 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_183
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(29, 61), (33, 49), (37, 45), (13, 45), (25, 57), (33, 41), (17, 49), (53, 61), (25, 9), (17, 1), (53, 49), (13, 9), (5, 1), (33, 1), (13, 61), (21, 61), (33, 57), (25, 61), (5, 45), (17, 57), (37, 61), (33, 45), (17, 9), (25, 41), (29, 57), (37, 41), (21, 49), (53, 45), (29, 45), (37, 49), (5, 9), (13, 41), (53, 57), (25, 49), (33, 9), (25, 1), (37, 1), (29, 9), (13, 1), (21, 1), (5, 61), (33, 61), (17, 61), (25, 45), (13, 57), (17, 41), (21, 57), (5, 49), (21, 45), (5, 41), (37, 57), (53, 41), (29, 49), (37, 9), (21, 9), (29, 41), (53, 1), (29, 1), (17, 45), (5, 57), (13, 49), (21, 41), (53, 9)]
def r1sG : List Nat := [0x1d, 0x21, 0x25, 0xd, 0x19, 0x21, 0x11, 0x35, 0x19, 0x11, 0x35, 0xd, 0x5, 0x21, 0xd, 0x15, 0x21, 0x19, 0x5, 0x11, 0x25, 0x21, 0x11, 0x19, 0x1d, 0x25, 0x15, 0x35, 0x1d, 0x25, 0x5, 0xd, 0x35, 0x19, 0x21, 0x19, 0x25, 0x1d, 0xd, 0x15, 0x5, 0x21, 0x11, 0x19, 0xd, 0x11, 0x15, 0x5, 0x15, 0x5, 0x25, 0x35, 0x1d, 0x25, 0x15, 0x1d, 0x35, 0x1d, 0x11, 0x5, 0xd, 0x15, 0x35]
def r2sG : List Nat := [0x3d, 0x31, 0x2d, 0x2d, 0x39, 0x29, 0x31, 0x3d, 0x9, 0x1, 0x31, 0x9, 0x1, 0x1, 0x3d, 0x3d, 0x39, 0x3d, 0x2d, 0x39, 0x3d, 0x2d, 0x9, 0x29, 0x39, 0x29, 0x31, 0x2d, 0x2d, 0x31, 0x9, 0x29, 0x39, 0x31, 0x9, 0x1, 0x1, 0x9, 0x1, 0x1, 0x3d, 0x3d, 0x3d, 0x2d, 0x39, 0x29, 0x39, 0x31, 0x2d, 0x29, 0x39, 0x29, 0x31, 0x9, 0x9, 0x29, 0x1, 0x1, 0x2d, 0x39, 0x31, 0x29, 0x9]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x50505010101, 0xd0d0d010101, 0x111111010101]
def goalM : Nat := goal_183 &&& dom_183
def NN : Nat → Nat
  | 3 => 2
  | 4 => 26
  | 5 => 44
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb2162bc45090cf12
  | 4, 0 => 0xff1312b9ebecf890e4646778e289c768c94cb578ad8434d3a7cfc2f095707bd99451033288820153874a8bab6e10f25256d302d35033cd924b5f3d2a3f1df4543e7fd3063299b31720e8aad614c839fb14671291115a6fc40b5fbbdf096ba56b05202a3104bd8a65
  | 5, 0 => 0xf886af05f83cc020f6ae6496f5ffafb4f50ffcb6f4aa0faff3c347ccf224dfece4a6e16adb036c63dafdbdb9d30f9cc1d21fe9c3cbd84d01c5aeaa38c59e9e66c1b2b250c0176167ae07aa4ca7771d5ba0a0cac29a2e9aa0973c1ffc92becce2899af7ac822b29ee7d957cb06f18979a6e02a9086c2d7ad0645afb1e62b535865584d7db541c54493fa02a9e3074f3532fae964d2a97448128104530272092321fe1505f1f20a2031a17ef2b172cd261
  | 6, 0 => 0xca6fc96fc27bf9cda0eab9a79f126f389e63ba569d7407586d01d9bc6a16bcf225f98752177ca23c
  | 7, 0 => 0x1565e45e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1e5c437922464
  | 4, 0 => 0x1240a0d007923c6401e450290079d58c40122860d00655303401e654310049030340163060d1e652280501e49011007994cc401e5d02900792204401d48e0d007902874
  | 4, 1 => 0x123040d00656283401e6523d007902ca401e58c190079d48e401d58c0d007de490401e65629006523434
  | 5, 0 => 0x79948e315e652286579c652315e4902885792306155e48c183501e656311e752304501e490291f792306579d48c1960792306579948c115e652283565848c0d5e65848a5
  | 5, 1 => 0x81e612315e6523055652303095948e303501948a0d1e652300581e7523140792304479a652316179d48c501958c0d1e75b48c585e652315e6d948c501d48c0d1948c1835
  | 5, 2 => 0x7d948c0d5a65230350123060d1d652303581948c0d5e656303501e48a192079948a579948c055e752303501e490311e75848c5
  | 6, 0 => 0x79948c0d5e65848c57de6523140792306479d652316079948c501948c0d0079948a401e752311e6523065
  | 7, 0 => 0x79948c4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80808888808080820202020222222228080808088888082020202020202020800088008000880020202020202020208080000080808082020000020200000088008800880088000222200002222000088880000000000002020000020200000000888888880000000222200000000000008080808000000000002222
  | 1 => 0x888888888080808222222220000000088888080888880822222020202020208888808000000002222000022222222888800008888000222200000000000088088800880888022002200222222228800880088888802200220022022202880088008800888a2002200220022008800880000000002020222220202222
  | 2 => 0x8888888888888082222222222220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7ffa7ebfe6bf95ffffff7efff7b7f77ffffefdffef6feefbffd1f1ff14dc8d252020c1220090121000b83803ac8dc82001605006501a804002c0a00ca0350dadfcf2adcfb6dcc609a4d5388d5e0b8012010a1118901300000204002120227da7fbd5ab9db6b29b45b2a8572a0d442001605006501a818029140c0045808
  | 1 => 0xf7ffa7ebfe6bf95f04b00854a8c4929bffffefdffef6feefbffd1f1ff14dc8d8258002254200909ff6ff7af773b7f673ecb6558ee543e8c1080001080004802d2078d5239496b2fb4ff7ab573b6d65b68be754ae565ac96903c6a91ca4b59352532d5a30cb2324a4061aa460924640000000000000007bffd3f5ff35fcaf
  | 2 => 0x3fffffffffffffffe7fd6ebf3ffba7f7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49165e01356d815b1d843ff161dbee3420087800c1b604684010f001836c08dc9d65e49b5ed935beffbc3ff9f24fdcadba687fb2a49fa91814d00325090452262101b448006c859faca3f36b90ecb124594004d52001663ea20fcc2c03b2086c001f88080760000000000000000021b0007e20201d80436000fc40403b00
  | 1 => 0x793ffe077f7f89fef27ffc0efeff13fce0aef819e9fe26f9c15df033d3fc4df382bbe067a7f89bf6dd35ffd956fff4cc0a6b81928de2699814d703251bc4d3f9fffe4fffff9bffbfbdfff76fffeef7677bf92edffe4deefef7ffddbfffbbddfdefffbb7fff77bb3bdfc976fff26f5647bf80cddfe05ee7eb2ffcdaf6fbad
  | 2 => 0x1e4fff81dfdfe27fbc9fff03bfbfc4ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24080800003840800001420400000a101000005080000002440800001220200000610100000308000000144040000042040000021010000000018000000008000000002000000000
  | 1 => 0x9801100804912080400881440400384c202001c04900800e014804006814402003406201001804901000a01880400500a402002802201000c049008006008804000098204000049101
  | 2 => 0x220500a60310180930101a003101009103080804800440401440e202
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 34 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 2 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 34 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 34 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 34 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 34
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
  | 4 => 56
  | 5 => 119
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x773ab1a65f26f8ac
  | 4, 0 => 0xfc27f5effbbad3a6f44dc154e8ecc07ee8d71ed6e74a8c90dafdbdb9d78e5a42d2465544d0025093ce9b89e1cbbd58aec8d23be4c83c6514c5478545bd68ebe5b00cb1d1ae5d5e3da4b9e9369ff70e279f126f389bd666969b171bac973c1ffc96c1a668942646429336efc992e97c889150cb208dd8eed47c8611737c4f1e8577d251ef76156d7c6d01d9bc6a16bcf265ccf68752a470c8437b264e41554cfa3fa02a9e3c8a50e437b925db2fae964d2604881d25f9875224b329271dd2d11c1beba3dc1ae7b4521570e5291565e45e0f44b77e0c599ab402c6585c02222a3f
  | 5, 0 => 0x95b181609426464292c4c979913b2978882378fd85038e58811ad33e7e96c9067e5c7fc47de7601a7cfedad27aaa5fe675f9adbf742163507372ae6e7282fb706e12b4da6aa1367a698425e868a4772d65ccf68762f16ebe5d93fd375adcf30b5612e381546250525367f0bd5327c6b74f0a3dc24d1df3d84c2884a74bbc770f4210cdd43fb6e51a3f25b10a3ea10ec23b9afa6b3b28d41b36df0db036bcbff73693e1b134b2863c2b8367bb28cc5d8f28984af126246c9e2562e57424e8335d24b329271ff0b7d41f5e0c3a1e79781e177ca23c1565e45e14f4790c132d7f3f115fd81c0f0a91170c65e7b80bd670810801eb5807e8b34205b7ca7a02a1f0c0
  | 5, 1 => 0xffb6d3f6fb087b6af59b923bf31492eaf2d79de1f19435f5f122f5ceefec8117ef8b8f47ed1c2d14eccd16ceec8b9654e9a06653e47b1551e2eb0d90e29d0dcee1c40b25e0be28dce08f52dade37298bdd147b97dc6a1811d91ce0f8d2576a9cca6fc96fc80f262dc71fcfb4c636dbbec58826dcc4d55ef5c49873dec3b4eaa3c0694ad1bd5883aebb999e56b7a8c220b1e10684b17e5c9bb08c7852aff7f596af5a0733ae1bd51cada15b88abcf4b77aadf9879aa16a4e9a879b4cc9f7ebd879d1d5c2b9cda0a199bb5aa699b0c62f6996aaa73978aede596e3ab22
  | 6, 0 => 0xfe76ee23f76e4864eccd16ceea74d876def7ec53d3e7725dd1306831ab05fb629bb5aa699b3ba8837e96c90658f082f43c8a50e43b28d41b264b6abc1565e45e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x964
  | 4, 0 => 0x1e24cb50775f2e169648620b61b55a35e32051c30301868b3153855d58c881164718a8560120423041d8
  | 5, 0 => 0xc2c420f1c404b2c02481900c91880002083000c42c60c031010804500130830c1010080091c634230320600300030c
  | 5, 1 => 0x418000c3061060c020f18620600600300904e2492061d00c804604000c1c03041900503000c42093c6
  | 6, 0 => 0x40001041041001101040002
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 37 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_136 roots_136 5 s ws hint
  | 1 => checkCutEntry dom_160 roots_160 6 s ws hint
  | 2 => checkCutEntry dom_161 roots_161 7 s ws hint
  | 3 => checkCutEntry dom_172 roots_172 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_183 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_136 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_160 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_161 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_172 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_183 goalM u ys) : RunD dom_183 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_183 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split z4_0 z4_24)
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 44 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 44 → Z 5 i = true := (range_split z5_0 z5_24)
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
def RootG (s : Nat) := ((roots_183.map (· &&& dom_183)).sublists.all
  (rootCheck dom_183 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

theorem noCircuit : Lower dom_183 roots_183 goal_183 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_183

theorem low_183 : Lower dom_183 roots_183 goal_183 8 := S_183.noCircuit

def dom_184 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_184 : Nat := 0xaa8aaa0080800a0a
def roots_184 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_184 : Lower dom_184 roots_184 goal_184 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 21, 23)] (by decide +kernel) (by decide +kernel) low_183

def dom_191 : Nat := 0x8000800080008
def goal_191 : Nat := 0x8000000000008
def roots_191 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_191
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (35, 51), (35, 3), (19, 3)]
def r1sG : List Nat := [0x13, 0x23, 0x23, 0x13]
def r2sG : List Nat := [0x33, 0x33, 0x3, 0x3]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x131313030303, 0x232323030303]
def goalM : Nat := goal_191 &&& dom_191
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_191 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_191 == dom_191) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_191 goalM u ys) : RunD dom_191 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_191 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_191.map (· &&& dom_191)).sublists.all
  (rootCheck dom_191 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_191 roots_191 goal_191 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_191

theorem low_191 : Lower dom_191 roots_191 goal_191 4 := S_191.noCircuit

def dom_192 : Nat := 0x808080808080808
def goal_192 : Nat := 0x808080000000808
def roots_192 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_192 : Lower dom_192 roots_192 goal_192 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x800080008000800, 35, 43)] (by decide +kernel) (by decide +kernel) low_191

def dom_200 : Nat := 0x8888888888888888
def goal_200 : Nat := 0x8888880080800808
def roots_200 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_200 : Lower dom_200 roots_200 goal_200 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080, 3, 7)] (by decide +kernel) (by decide +kernel) low_192

def dom_207 : Nat := 0x88008800880088
def goal_207 : Nat := 0x88000000800008
def roots_207 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_207 : Lower dom_207 roots_207 goal_207 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80008000800080, 3, 7)] (by decide +kernel) (by decide +kernel) low_191

def dom_214 : Nat := 0x880088
def goal_214 : Nat := 0x800008
def roots_214 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_214
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 23), (7, 23), (7, 3), (19, 3)]
def r1sG : List Nat := [0x13, 0x7, 0x7, 0x13]
def r2sG : List Nat := [0x17, 0x17, 0x3, 0x3]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x70707030303, 0x131313030303]
def goalM : Nat := goal_214 &&& dom_214
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x91b3f5302d12ba140d7bc3fd
  | 3, 0 => 0x91b3f5303fa9224d2d12ba14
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
  | 0 => 0x880000800080080008000088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_214 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_214 == dom_214) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_214 goalM u ys) : RunD dom_214 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_214 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_214.map (· &&& dom_214)).sublists.all
  (rootCheck dom_214 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_214 roots_214 goal_214 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_214

theorem low_214 : Lower dom_214 roots_214 goal_214 4 := S_214.noCircuit

def dom_223 : Nat := 0x88008800
def goal_223 : Nat := 0x80000800
def roots_223 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_223
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(15, 31), (27, 31), (27, 11), (15, 11)]
def r1sG : List Nat := [0xf, 0x1b, 0x1b, 0xf]
def r2sG : List Nat := [0x1f, 0x1f, 0xb, 0xb]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xf0f0f0b0b0b, 0x1b1b1b0b0b0b]
def goalM : Nat := goal_223 &&& dom_223
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc72960feab75905879133b05
  | 3, 0 => 0xc72960fe973d786e79133b05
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
  | 0 => 0x88000000800080000800080000008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_223 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_223 == dom_223) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_223 goalM u ys) : RunD dom_223 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_223 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_223.map (· &&& dom_223)).sublists.all
  (rootCheck dom_223 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_223 roots_223 goal_223 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_223

theorem low_223 : Lower dom_223 roots_223 goal_223 4 := S_223.noCircuit

def dom_224 : Nat := 0x8800880088008800
def goal_224 : Nat := 0x8800880080000800
def roots_224 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_224 : Lower dom_224 roots_224 goal_224 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880000000000, 15, 47)] (by decide +kernel) (by decide +kernel) low_223

def dom_228 : Nat := 0x888800008888
def goal_228 : Nat := 0x880000000808
def roots_228 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_228
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(15, 47), (35, 43), (39, 47), (7, 3), (35, 3), (15, 11), (35, 47), (7, 47), (39, 43), (15, 43), (35, 11), (7, 11), (39, 3), (15, 3), (7, 43), (39, 11)]
def r1sG : List Nat := [0xf, 0x23, 0x27, 0x7, 0x23, 0xf, 0x23, 0x7, 0x27, 0xf, 0x23, 0x7, 0x27, 0xf, 0x7, 0x27]
def r2sG : List Nat := [0x2f, 0x2b, 0x2f, 0x3, 0x3, 0xb, 0x2f, 0x2f, 0x2b, 0x2b, 0xb, 0xb, 0x3, 0x3, 0x2b, 0xb]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x70707030303, 0xf0f0f030303, 0x232323030303]
def goalM : Nat := goal_228 &&& dom_228
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4d40a4175531ade
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800000000880000008800808000008080080800000808
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x95562221fbad0452
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x43c7cfe700c5ff3a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_228 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_228 goalM u ys) : RunD dom_228 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_228 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_228.map (· &&& dom_228)).sublists.all
  (rootCheck dom_228 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_228 roots_228 goal_228 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_228

theorem low_228 : Lower dom_228 roots_228 goal_228 4 := S_228.noCircuit

def dom_232 : Nat := 0x88888888
def goal_232 : Nat := 0x80800808
def roots_232 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_232
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(15, 31), (19, 23), (27, 31), (7, 23), (27, 11), (7, 3), (15, 11), (19, 3), (7, 31), (19, 31), (19, 11), (27, 23), (7, 11), (15, 23), (15, 3), (27, 3)]
def r1sG : List Nat := [0xf, 0x13, 0x1b, 0x7, 0x1b, 0x7, 0xf, 0x13, 0x7, 0x13, 0x13, 0x1b, 0x7, 0xf, 0xf, 0x1b]
def r2sG : List Nat := [0x1f, 0x17, 0x1f, 0x17, 0xb, 0x3, 0xb, 0x3, 0x1f, 0x1f, 0xb, 0x17, 0xb, 0x17, 0x3, 0x3]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x70707030303, 0xf0f0f030303, 0x131313030303]
def goalM : Nat := goal_232 &&& dom_232
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdc2206b9
  | 3, 0 => 0x9549d6e506e75623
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
  | 0 => 0x88880000808080800808080800008888
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8e9671698e967169
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2b0f2b0fd4f0d4f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
  | 2, 0 => 0x9e3ea51b
  | 3, 0 => 0x9e3ea51b43822701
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
  | 0 => checkCutEntry dom_214 roots_214 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_232 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_214 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_232 == dom_232) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_232 goalM u ys) : RunD dom_232 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_232 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_232.map (· &&& dom_232)).sublists.all
  (rootCheck dom_232 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_232 roots_232 goal_232 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_232

theorem low_232 : Lower dom_232 roots_232 goal_232 4 := S_232.noCircuit

def dom_234 : Nat := 0x8888888888888888
def goal_234 : Nat := 0x8888880080800808
def roots_234 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_234
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (15, 31), (19, 23), (27, 59), (35, 51), (39, 55), (27, 31), (15, 47), (35, 43), (7, 23), (39, 47), (27, 11), (7, 3), (35, 3), (15, 11), (19, 3), (35, 55), (35, 59), (7, 31), (27, 63), (35, 47), (19, 59), (19, 55), (19, 31), (7, 47), (39, 63), (15, 63), (7, 55), (27, 51), (39, 43), (19, 11), (15, 43), (35, 11), (27, 23), (39, 23), (7, 11), (15, 23), (27, 43), (39, 51), (39, 3), (15, 3), (27, 3), (35, 63), (19, 63), (7, 63), (35, 23), (27, 47), (7, 43), (39, 31), (27, 55), (7, 51), (39, 59), (19, 43), (15, 55), (15, 59), (39, 11), (19, 47), (35, 31), (7, 59), (15, 51)]
def r1sG : List Nat := [0x13, 0xf, 0x13, 0x1b, 0x23, 0x27, 0x1b, 0xf, 0x23, 0x7, 0x27, 0x1b, 0x7, 0x23, 0xf, 0x13, 0x23, 0x23, 0x7, 0x1b, 0x23, 0x13, 0x13, 0x13, 0x7, 0x27, 0xf, 0x7, 0x1b, 0x27, 0x13, 0xf, 0x23, 0x1b, 0x27, 0x7, 0xf, 0x1b, 0x27, 0x27, 0xf, 0x1b, 0x23, 0x13, 0x7, 0x23, 0x1b, 0x7, 0x27, 0x1b, 0x7, 0x27, 0x13, 0xf, 0xf, 0x27, 0x13, 0x23, 0x7, 0xf]
def r2sG : List Nat := [0x33, 0x1f, 0x17, 0x3b, 0x33, 0x37, 0x1f, 0x2f, 0x2b, 0x17, 0x2f, 0xb, 0x3, 0x3, 0xb, 0x3, 0x37, 0x3b, 0x1f, 0x3f, 0x2f, 0x3b, 0x37, 0x1f, 0x2f, 0x3f, 0x3f, 0x37, 0x33, 0x2b, 0xb, 0x2b, 0xb, 0x17, 0x17, 0xb, 0x17, 0x2b, 0x33, 0x3, 0x3, 0x3, 0x3f, 0x3f, 0x3f, 0x17, 0x2f, 0x2b, 0x1f, 0x37, 0x33, 0x3b, 0x2b, 0x37, 0x3b, 0xb, 0x2f, 0x1f, 0x3b, 0x33]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x70707030303, 0xf0f0f030303, 0x131313030303]
def goalM : Nat := goal_234 &&& dom_234
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 29
  | 5 => 23
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8ed5222a
  | 3, 0 => 0xfbb1ee36f91cd7b7ef249ec8c428319bc377c276868fbf2120729658
  | 4, 0 => 0xffc5799ef92ab769f6c748f3f0d774aeeb762fb8e38e2cfbe277ff0ddba62332a95ce943942e5e4291b1458f78f3381e76e87f497629f67b6cf4993663f6688b596c545530f9f7f32e51534a2adb52c1256da0f61dbf69a71b5bfb311abcf04714c138fc125dca860e2786fc0c6df6410228e814
  | 5, 0 => 0xe2fbbcd3cefe54fccd4415d4c445e529c00fa19fbdac3329bc51ef40b1ad9441a8af63969576479e9312d9288b2acf5f70add5155f5854035cf4e58d550cdbc450f646a5491b4c5747f815fa43b30a6f40c8099c162eaf9b11feca52
  | 6, 0 => 0x6f944dcc44faf3cb0edd0030
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 29
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x822
  | 3, 0 => 0x14904eb21182842a45e75a40e6921d2243
  | 4, 0 => 0x51ee5a026e40901393848005692304e2f520293839013730493731405052683a028e40d0138b9280a4e4740524e1a018938d015a4e4809a5074
  | 4, 1 => 0x72503404e493a024e48d0159c9280ad1c84031471a02b49390149b0e80ad1cc404d693a00138a4c0e60c4809a4e64
  | 5, 0 => 0x4dc9420272725013628e807314340526e624dcc48d66f628eaf731435a4dee62cdee52166e624eb393dca504dcb4a566e6256b37314b3735895
  | 5, 1 => 0x4dee5a966e628aa0a4dc840527272026c49d00e6246969b98a5
  | 6, 0 => 0x26e6250137314937b98a5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888808088888080888800008888000088880000000000008800880088008800880088000000000080808080808080800808080808080808008800880088008800008888000088880000880000008800000008080000080800000088000088880000000088888888000000000808080800000000000088880000000000000808
  | 1 => 0x8888888888888080888888888888000088888888808080808888888800000000888888008888880088888800888800008888880080808000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xdffdbfeffecdeef1124a2250e8884d0000000000000008624332940848ca000000000000000ced91dcaf0456a23126e2350fba95d79dbccd6bf7b735eedb5ddaf1777b2860011084004082200240100132110eedb5ddaf1777b2d76db3addecdacf1124a2250e8884dc6491188d045282000000000000000
  | 1 => 0xfffffffffffffff39b6ee772fbad7deedb5ddaf1777b228924c5221325309724b32d4e8c8cf1124a2250e8884d860011084004082
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf6f7c561fff06ffe6f3c561eef027fc6e1c401e6b00397d9dc29e7be4dca558dc20a73a05883237c160fdd06e6cdc83e9f022f91982623d61841b235190c3a9e110fd80190c029e1104d8009083a9e000f90008003894000f800281239f4084fa4608003894000f80008003894000f80008003894000f800
  | 1 => 0xf7ffc76bfff07fff7ffc76bfff07fff7ffc76bfff07ffd7edc60bf7b05b9ffffc7fffff4ffff7ffc76bfff07fff7ffc76bfff07ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x8100000000610200000061010000006100000000510000000021050000002103000000210200000021010000002100000000000500000000040000000003000000000200000000010000000000
  | 1 => 0x13408200001240920300038092020001809202000004c10100000491030000049101000000e101000000d101000000a105000000a103000000a102000000a101000000a10000000091030000009102
  | 2 => 0x951300d301002444c201
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 2 => 2
  | 3 => 19
  | 4 => 60
  | 5 => 42
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xfa46253699f6a898
  | 3, 0 => 0xfcc33de9fa462536dfdeda24dfc92aecdba5e313d693b66ecb79e106b9869015ad47c7229b8b529e91b1458f90a9aa958351cfee6717eb8e596c54554e6735704bf86d78402e56c23ca13656
  | 4, 0 => 0xff6ec1a1feafb012fc8e5d8ff32ff8aeebf55747e4c79b65d942b4bcd8739653d799771bd78f8e13d693b66ed52c1f9dcd4415d4cc2deef2c9e9aeaec7864038c63e1aadc4d0947cc445e529c00fa19fbdac3329bb87a150b4f50af7b28970a5ac47ea16a77ac72a9576479e9312d9289275273191caefcc8be445978b2acf5f87143a4081e806548086288a7e1609957311036c6f944dcc6dfed6c76995044168f969b764efa6f75f498c025d915d4f4ddc2deb4d8d177e4c4f25484877a96b44faf3cb402e56c2326d3f2b30d7c826266d2b7625344ada1919b06e078fbe8a030cf05402c93bbd0068fa50005e1cf8
  | 5, 0 => 0xf69bb38df25c9fdef1164e82e9762975e7657051e66e054ae08ea217df4bdf99de940a0bd64b5865d45382efc9d85f84c67cf481c2fd8878bbc35a539f3f058398642e7787143a407e160995796e5adb70e6aae86f944dcc53696ae94ea045004a6b3a3e485cec5a46147b1444faf3cb39765a3138053faa37d2e9562ed4b8ab2bae59a926d006ee1e81f2561919b06e0edd00300df321710d398f550cacd01507868aad043b5eaa
  | 6, 0 => 0xf25c9fdee9762975d45382ef07868aad
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x85d
  | 3, 0 => 0x1c40a2904054107df59081e7dd45e
  | 4, 0 => 0x44b10520915528e41441531269044c48624b4114d810a25735241920720e44840f00f3820454102026c92903d1
  | 5, 0 => 0x802001050004400080890020820c00004004401410002090c0102000090002
  | 6, 0 => 0x3000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_192 roots_192 5 s ws hint
  | 1 => checkCutEntry dom_200 roots_200 6 s ws hint
  | 2 => checkCutEntry dom_207 roots_207 5 s ws hint
  | 3 => checkCutEntry dom_224 roots_224 5 s ws hint
  | 4 => checkCutEntry dom_228 roots_228 4 s ws hint
  | 5 => checkCutEntry dom_232 roots_232 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_234 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_192 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_200 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_207 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_224 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_232 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_234 goalM u ys) : RunD dom_234 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_234 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_24)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 23 0 = true)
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
def RootG (s : Nat) := ((roots_234.map (· &&& dom_234)).sublists.all
  (rootCheck dom_234 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

theorem noCircuit : Lower dom_234 roots_234 goal_234 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_234

theorem low_234 : Lower dom_234 roots_234 goal_234 7 := S_234.noCircuit

def dom_240 : Nat := 0xa000a000a000a
def goal_240 : Nat := 0xa00000000000a
def roots_240 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_240
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (33, 49), (35, 51), (17, 49), (17, 1), (35, 3), (33, 1), (19, 3), (17, 51), (33, 51), (33, 3), (17, 3), (19, 49), (35, 49), (35, 1), (19, 1)]
def r1sG : List Nat := [0x13, 0x21, 0x23, 0x11, 0x11, 0x23, 0x21, 0x13, 0x11, 0x21, 0x21, 0x11, 0x13, 0x23, 0x23, 0x13]
def r2sG : List Nat := [0x33, 0x31, 0x33, 0x31, 0x1, 0x3, 0x1, 0x3, 0x33, 0x33, 0x3, 0x3, 0x31, 0x31, 0x1, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x111111010101, 0x131313010101, 0x212121010101]
def goalM : Nat := goal_240 &&& dom_240
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xefd301f3
  | 3, 0 => 0x1b9ac5420ab8b17c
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
  | 0 => 0xa000a00000000a0000000a00000000a0000000a00000000a000a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6666999966669999
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x330f330fccf0ccf0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
  | 2, 0 => 0x6192a691
  | 3, 0 => 0x8f7fd5fb6192a691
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
  | 0 => checkCutEntry dom_135 roots_135 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_240 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_135 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_240 == dom_240) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_240 goalM u ys) : RunD dom_240 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_240 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_240.map (· &&& dom_240)).sublists.all
  (rootCheck dom_240 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_240 roots_240 goal_240 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_240

theorem low_240 : Lower dom_240 roots_240 goal_240 4 := S_240.noCircuit

def dom_241 : Nat := 0xa0a0a0a0a0a0a0a
def goal_241 : Nat := 0xa0a0a0000000a0a
def roots_241 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_241 : Lower dom_241 roots_241 goal_241 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 33, 41)] (by decide +kernel) (by decide +kernel) low_240

def dom_267 : Nat := 0xaa00aa00aa00aa
def goal_267 : Nat := 0x8a00000080000a
def roots_267 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_267 : Lower dom_267 roots_267 goal_267 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 21, 23)] (by decide +kernel) (by decide +kernel) low_160

def dom_276 : Nat := 0xaa000000aa0000
def goal_276 : Nat := 0x8a000000800000
def roots_276 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_276
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (19, 23), (53, 55), (21, 23), (17, 49), (53, 49), (17, 23), (17, 51), (19, 55), (21, 55), (53, 51), (21, 49), (53, 23), (19, 49), (17, 55), (21, 51)]
def r1sG : List Nat := [0x13, 0x13, 0x35, 0x15, 0x11, 0x35, 0x11, 0x11, 0x13, 0x15, 0x35, 0x15, 0x35, 0x13, 0x11, 0x15]
def r2sG : List Nat := [0x33, 0x17, 0x37, 0x17, 0x31, 0x31, 0x17, 0x33, 0x37, 0x37, 0x33, 0x31, 0x17, 0x31, 0x37, 0x33]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x353535313131]
def goalM : Nat := goal_276 &&& dom_276
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa779474975073de9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000000a0000000a000008800000088000022000000220000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x14249e2c2103defc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xefb5534ed7cf2830
  | _ => 0
def HintB : Nat → Nat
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_276 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_276 goalM u ys) : RunD dom_276 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_276 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_276.map (· &&& dom_276)).sublists.all
  (rootCheck dom_276 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_276 roots_276 goal_276 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_276

theorem low_276 : Lower dom_276 roots_276 goal_276 4 := S_276.noCircuit

def dom_279 : Nat := 0xaa00aa
def goal_279 : Nat := 0x80000a
def roots_279 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_279 : Lower dom_279 roots_279 goal_279 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x880088, 21, 23)] (by decide +kernel) (by decide +kernel) low_214

def dom_282 : Nat := 0xaa00aa00aa00aa
def goal_282 : Nat := 0x8a00000080000a
def roots_282 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_282
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (33, 49), (19, 23), (53, 55), (35, 51), (39, 55), (21, 23), (7, 23), (17, 49), (17, 1), (7, 3), (53, 49), (35, 3), (5, 1), (33, 1), (19, 3), (35, 55), (17, 23), (37, 55), (17, 51), (19, 55), (5, 23), (33, 51), (21, 55), (7, 55), (5, 3), (53, 51), (33, 3), (21, 49), (53, 23), (37, 49), (17, 3), (19, 49), (39, 23), (35, 49), (39, 51), (35, 1), (39, 3), (37, 1), (19, 1), (21, 1), (7, 1), (17, 55), (5, 55), (33, 55), (37, 51), (35, 23), (37, 23), (5, 49), (7, 51), (21, 51), (21, 3), (39, 49), (37, 3), (53, 1), (39, 1), (5, 51), (33, 23), (7, 49), (53, 3)]
def r1sG : List Nat := [0x13, 0x21, 0x13, 0x35, 0x23, 0x27, 0x15, 0x7, 0x11, 0x11, 0x7, 0x35, 0x23, 0x5, 0x21, 0x13, 0x23, 0x11, 0x25, 0x11, 0x13, 0x5, 0x21, 0x15, 0x7, 0x5, 0x35, 0x21, 0x15, 0x35, 0x25, 0x11, 0x13, 0x27, 0x23, 0x27, 0x23, 0x27, 0x25, 0x13, 0x15, 0x7, 0x11, 0x5, 0x21, 0x25, 0x23, 0x25, 0x5, 0x7, 0x15, 0x15, 0x27, 0x25, 0x35, 0x27, 0x5, 0x21, 0x7, 0x35]
def r2sG : List Nat := [0x33, 0x31, 0x17, 0x37, 0x33, 0x37, 0x17, 0x17, 0x31, 0x1, 0x3, 0x31, 0x3, 0x1, 0x1, 0x3, 0x37, 0x17, 0x37, 0x33, 0x37, 0x17, 0x33, 0x37, 0x37, 0x3, 0x33, 0x3, 0x31, 0x17, 0x31, 0x3, 0x31, 0x17, 0x31, 0x33, 0x1, 0x3, 0x1, 0x1, 0x1, 0x1, 0x37, 0x37, 0x37, 0x33, 0x17, 0x17, 0x31, 0x33, 0x33, 0x3, 0x31, 0x3, 0x1, 0x1, 0x33, 0x17, 0x31, 0x3]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x50505010101, 0x70707010101, 0x111111010101]
def goalM : Nat := goal_282 &&& dom_282
def NN : Nat → Nat
  | 2 => 1
  | 3 => 24
  | 4 => 223
  | 5 => 412
  | 6 => 101
  | 7 => 8
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x47a1f190
  | 3, 0 => 0xfdbe1dbffd404e59eca75dc8c2bfbbc9bcaf6cbeb64c9b71b3db3311b2aa6f4babe0ef44a99e1880a6c8e91b92bf7ba88e7e18af894136d682e423a47df2832276c8a8fa73d4d6d372feb52c43f35b5129cd7b2416d900a6126231a40dd6a876
  | 4, 0 => 0x43213b294210c8e94188e90e3fc510623e1676543dfee0d83dbef5403b440c673a4eca9839dc7ecd380d5e5336cc65c136b8a9113662c211317bc738301a9b992f474eb32ddbaa402dc2cec42ce737562cd677c32ae3828429a558ab27c6cbe5262d138425693f3524bbe2b9241dfd9e239971f1210146ff20f217d8209a96c42000264e1ff9fa251fb333881f03395c1cd3ed0b1c6f8fa11c1c5b3a1bce15321aef2c6519a8074518bbc6551828602618042164133196e1130018361053e0321038b9050f9a46390f13a7370e9fe9a80e058dcf0ddd16340dca4a0e0b07e6cf0a844cf50805f48e075f7d84058e39d604216fab03c598ad00fdf001001945bd
  | 4, 1 => 0x8bd8796b8bc9a2148ad201c089dc3ad387a6684f86a4a7cc8572fa4880d178ec7fabdac37f71d5847e4fd4627c0b0bf77b4503017a876f6079815a9678f2a87d779f0df077467860766473b6730678c272b0752c7215a62a7189292f70d9890a707be2217005cfdb6edb7b676dada3446c78e6f36bb7dafe6a15deed69f1cabe69d62e976980495068d7e6a666a1c0dd662fb86965b3620d62cbce5a602859645fba44af5db1bfa95a453dac59d41cb659bd891859277f7358f9b88758467801566df69754c17ffa5468012954083d9e5249c5424fff2d524f26b3704ccb61504bce55534b7ddb474792b7c14729b25647239e4546c9b72746c806ed435baef8
  | 4, 2 => 0xd58a7a3ad445bb93d3beee11d33e6eb9d22f940ecfb40435cd415c86cb7c03e1cade369dc9b72b78c82d211bc8008e6dc2debacdc2ca7348c1679c35bfc2042ebe3bb66fbd7bb5f2bd14679bbce40999bcda6770bb94aa3abaaa6c57ba195464b8e38f9cb6d16a59b68711e8b61138d8b2dc14aeb171e279b0371418b01cfe0aafffc84badf33b12ab75ef91aa86d6e6aa1d7fb7a8d1fa92a763dd87a74b2965a6d33d42a5a614cca53d0353a4f2d446a163747fa0d0582ea0b542419d1f8abd9b9faa859b2de761996b31ae9891ffd79802019b953599a0938392599374633291f3aa2a916fb7fc913bd8c49112ed838e5191158e4c1b428cf9213b8c2a529f
  | 4, 3 => 0xfff8fff5ff21f90efadc63e4fa9f9757f5553d7df4cd5da2f4bba298f0b8b7b8ef8db030ee88733ded70cdaded300363eb74da9beb51d2e7e863d608e7da43a6e63f3cc9e636e2cce171ee1be0bce30be02fee9edf715de6ddf54c68dd350ef4dba4de0cdb6014ebdb515f39db0b4079db07a6aed896e88ad73db2e0
  | 5, 0 => 0x263c3c5b25693f35247741bc24354ad02392db2b225a55332214e17f21bbeaf820fffa6f208e93c01f2e6f6d1ef208911e7b2ee71cacae861a50368c1a3d9ce21a03fc1019e7769719e1c46c17cac48217671478174141da172d8d2416d83061168e015415ea8aa815b9204f15b4e97014de77f314932cfa13cbe19412c7ff0f127ee83911a874bf1166542d0db2b21b0d1a329d0d011a100cfcbdd30ca24d0a0c5d83e90b9d81bd0b94f5900b7c04cb0805adbe07f8f21d0785ea57077713000758c13c050f904004f53107046c87b1046933b8045a5c610412c3cf0409aa5b028c8b1e01f2d9a1012ec2f00071df6a0062f172003bd9c40037229c002d026d
  | 5, 1 => 0x4d7793b54d2d6ad64d2a59ff4cec8c474ca2d3bc4c97dbd34c7dd3134c5e0a9b4bb7eeaf4a8996ac4a321598491edf4c491b4ec6490c776f48562f5846c036ae45ab23a3457c2da544d99bc7433f861942a67d6242534529423ce511420743d941b24df73f627c753f1aa3263db2f23c3d15bade3cbfc0f03c67156e3c52cde93bfc424a3b94945b399bbb7b382f9424370e3ff0369898e43686aba4346c009134693f5a345ebd993451eba0336cb31e31ef93e13059c4fa304fa16b2fec5d8b2fd6e37d2f39ac1f2eb902282e75947e2d8c72562c646f4f2be8763f2be818f32bbc73cc2aa2fb6c2a7ebcaa298822ec2943185d291fcede2886c527280445aa
  | 5, 2 => 0x77f5217777646f4c768bf5b574a9601d7427f1f872fee137728fa6767234dff57224ca8971942d03718e0d9a7181c1fa70f0d63c706913846f13ac796f06b1786d782bbb6c3ac4656c2d6507671c147f66f9284e66f06a8b66b85e0466b173b0667edd2166688ab06253e4c662414b1c61629e47607b5df65fbf3d6d5fb2aa2e5f838a7b5e89ba415e2fdbfe5d7d43f95bbcb3ed5a4537eb5a0d530759bca57c59b8493f58f9b887582861105776c624562203e7559da36b5591ffa45583607a55006c0d545d637e544175c354329e6c53e1ec66537fb3055344b508533cd77f525c548551cb1bac50c535c75091119a5053cd3f4fd323484e967e7f4dde89c0
  | 5, 3 => 0x99779454991f4312990c2a93983cc26c977bfc03974522189708f43d957750d595464ebb95197ff394da197794a2af92941ca74d9317c824928d44e69237b91192267609920af75c91b5170491b0bac7919b535c91952733918c7c058f72e5498e9c73cc8e5b3fb98e4104128d89dd6d8d6942408cb9f1828c2b0ff48c1efb1b8b43345389c38d348922a0da88bda74f88501fc7879c531b877b7f2c8711921486e984c986bffb5e86a4a16e8525dc5e849b4544846c2cf884567c23844f996683a33b9d835424508344f529834237108116bd15809dab9b80283e8a7e2a838a7ca7e8f77bfae4967b21073d7ad6c69c7ad27f257a864aa27a47fdc2782dfd53
  | 5, 4 => 0xc2ca7348c146911bc11b1262c11a6194c0f726afc0c1e07ebfba6ca3bee055f5bed33bf6be5b7fdabe32a1cbbd506dc6bd249ef0bbcf37e5bbc53fb2bb8d12afbb4c95d8bb4a2252bb3aa898b8ead716b820b012b7e90fe9b7ada84cb79ed0f5b76d6f8cb690a00fb67dbcc9b56e9eedb5374e35b49445a6b41a3a18b3d570f7b3abf5f7b37b9730b351da31b32fdd87b324161cb1fe77f3b0a910e8aefcd688aed701faaec78840aa38cf65a7fdef1fa5eefe78a4cf88eea4c0b197a46e4570a46bdd25a4325190a3d2c833a2592ed7a1bbf779a1813adaa173f7e2a06953a5a02c0f4aa00040749f4849a09ef199d69da6583f9d4c9d069c27254a9a7a7279
  | 5, 5 => 0xed24df11ece0300feb3fbdd3eb1c87a4ea776cd1ea61e3abea52b484e7d33543e7adb3eee735fde5e6014194e578d8d4e4f1c1fee4aa2f54e44ba23ae3b0d338e39e398ee308a3f1e2ab9ad3e27e20b3e1feb814e1fd76bce0d832b9df48d052df3bbcaedb8cf7ccd9b47cded95176a7d94ffeaed9429f50d89e58acd7f8b1fcd72d6623d5595613d51f658bd4446f03d427db71d41f8501d3a51035d35c7757d3491384d2367d25d127b864d016f7a8d0008095cf3d93a0cdb9b173cd73607bccfa5e70cb52f085ca302a99c98787f3c96d5e7ac87ee938c7cd6382c73cb157c6b5bf49c5c35ccdc556aff4c54c72b0c4da5998c2d94a9fc2d72342c2d61899
  | 5, 6 => 0xffeb68f3ffe74850ffa27f2ffdc57fadfc09c8a8fb928d66fb2a5c81fa54deecf9430cbbf9343564f7b84be0f7b2de2bf76143d2f6d8c77df6d1e4c0f51d1078f510fb9ff3c7a96df2aa89e4f2407034f1ebf92cf1c6be76f14c39edf1276891f11aa1b5f08e539ff05a2f72ed300363
  | 6, 0 => 0xa18ca04b9ef199d69dff9c5d9a885510989e304c90c99c7b90165bf5891b094f8343a1cd81814cbe810e44f880ff6da17e97eae17df4e2527cdc33dc79eb4c136ae36be56ad4948e6aa2fc56686d11ce66ad39b263db0f2560a5bec45e7a1c9f5c1299df5b8712b55a56e2da58d12af3557f97c7521e43fb4dccc9a44db036124988db3648c5ee414155be2340c50bf83e62b4393c61a5403c5f7de33c52cde9385b9697382f942437e3da7b37a1f09136e79fbe36d8c867347145a732b58ea21a25d27319f1ae4619da2ce119b469eb18d0a44113ea335810cd7cb90effab760ca022c50c159f8705b36a9505a755bc03c6d53303a6246a034be7d5019030d0
  | 6, 1 => 0xfdbf5a45fccd4fcaf7b2de2bf5eac674f238d8a9f164e256e9904e85e88f0c19e6a276b7e5c31f06e5b5bfa8da47fec8d5450e8ed1b0bbb1cfcb090ccf3d93a0cdc9d064cdbaf90dcd6a4707cb53764dc9c38e1ec997bf48c411f14dc2a3a967c294d210c1eefa4dc1137ad7c048914fbe71984bbb3aa898b2a6aa90b133d1efb0969a91adf45b32ade7183aaae4f605a5707394
  | 7, 0 => 0xda2e1965cf07f2688d728df97747b4e66aed3cf748c5ee41434be8bf12268aed
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 32
  | 4 => 39
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x10012
  | 3, 0 => 0xb498130080c8b3019ef2030145b813019dba03019dbb53019e89f3019f2373019e8a03017ad373010d00b3010d49030001b812a29cb0b40125681300033a02
  | 3, 1 => 0xf48013019d0103007480130179b8130144f81300dc581301aa81d3bd454194
  | 4, 0 => 0x17a8bd028032c35a41005160642200a278c954019e8d03a801699262d0065a30d1a00cf796934019e8be488029d14c65005d86b4aa00a31930140179999208028bd1605003a60648200bd0dba04
  | 4, 1 => 0x19e8cd3a8033d15a7100517264aa00bd45019401461a1028028c35a0d0069a10d3200cf44e904018af51728033d142650067b90d6a00cef98104010ce90168029b032410067a2c09a00bcb0c904
  | 4, 2 => 0x17a8b8328028c54e2d005f86988200d5421a74019e8c3528023434c410067a30d6200a31969940192f37328018192a41005e6e645a00869880140146343428028ad320500674c648200cf261ad4
  | 4, 3 => 0x179919208033d184b50067a3256a00a30d88140098c9016802ead3255004986b45a00bd45b194017a8c54e8021ad2a4d006aa10d6a00a284c8b40179ba0328033d1929d005e6ed4ca5ea3118195
  | 4, 4 => 0x17a8c3528029d15a65005186c01a006ec0c8b4014632d02802f3932410067a2c0ba00a2c09814019ef1d2097a8a73201406586c08200d379b9940146327028028c3582d00517c980a006864a904
  | 4, 5 => 0x17a8bc328033c342410069a10d6a00a30d4814000289d026021a7200500518684aa00cb761ad400f4c90168034d0869d005168645a00bcecc90401458991680355098c1005160640a00a3298014
  | 4, 6 => 0x11a1ad208000517a04c05162640a00cb453194019e8b0248000675a4cc067bd256a0086b4801400b4c952680355086c1005e86808200ceb4c904011a1a72080315e5a4d00434c548200cf465b04
  | 4, 7 => 0x17a6b732800037322cc02d32405a00bd4561940179b99208021a1202d00517064aa00bd256994009cc901680005e8680c05e6080ca00bd461a84019e4a62097a8b032194067a3258200bd716994
  | 4, 8 => 0x17a426208028c3480500514264aa00bcc0c8d4019e8a43280181a324100517cb40a00cef931040131810028028b63255005e8f0d6a00cf461ae4019e1ad188033d14c4d006786d08200cf45f214
  | 4, 9 => 0xecc95208028bf600500435a305a00d59e89d4010da10168021b02005005160644a00bf461a64017a8c3548033b032410067a2c0a200cf298104014a1ad168034d086c1002632548200bd3a1ad4
  | 4, 10 => 0x19eead3280005186a4c05172645a00a2d0c954019e4a7208032d18685005ea30d7200cf0d6934019e89d168021ad2a41005e606c820001790193000339d206034cd5a65005eb544ea00cf0d6104
  | 4, 11 => 0x19e89d028028a63205005e9cb4ca00cf4531c4019a1b0208028c34c0d004358405a00a2f9801401461ae02802f213241005d8d0d6a00cf25690401961a620801819202d005d86b40a00cb456994
  | 4, 12 => 0x19e1a4208028c36009004660648200d36a1ad400d0c90168033be5a41003032400a00bb463274017a42720802f5d5a4d005d5a645a00d39e89d40146326328033d15a4d0000cf25698086b498b4
  | 4, 13 => 0x33c96041005ea2740a00bd0dbb54019dfb0208033d184990067a3253200a2dcc8b4019d6992680325e86dd005e5a6462005a64a9040179a1920802f435641006aa10d3200bd461a04
  | 5, 0 => 0xa30d38b10b7a1be4c416f55a30d32e9bd0d3905bd466ad32a028ad322d2bd16064aadebb453195bb461a716b7a8be5a65405ea2dcca60bd461a65bd3181920b7a8cd86856f515a648280a30d08b4
  | 5, 1 => 0xa30d68b10b9eed198c168b032549adda30d68b5cf7a8bf60b9e8c34c054067a2f93262bd458135c54581916b82f436041755ea30d3280a3318014bd461ad0ab9ef4360416f4d86988280869880b4
  | 5, 2 => 0xd37a8c34ab7aed1868972e3a30d82debb3e1b05bd6e8c360b7a1b0324173d19f0d82dea30d8145bd2a1b020b7981920316f5186c08adea30d38c5bd461a700b86f5160656f51869c42e9cf461a65
  | 5, 3 => 0xcb5e8c360a018192a41005e86748267a30e0265d59e8c34ea028c3600532dea30d6adea3258195bd0e02d20b9ef5d86b54067a2c0ca5ea30d6885019e8ca609466301615405e5a649a00a298c954
  | 5, 4 => 0xbd761ad32b9e8c35a657567a30d6ade930d3905cb461be4ca00067a274e8c382c05a80cf0d3904a2c0c9016b9ef517cc16f5186745a80a2ecc954bd6a8c34eb7a8cc601573dda30d82e3bcc0c905
  | 5, 5 => 0xbd45c9926b7aad14c656f4986b482dea2c0c905019e1ad2097a8c34c056f514c649ade7ac0c905bd6a8c35ab7abb0324168cf86c05ae7bd453195cf461a716a028c35a552f5da30582e9a30d30b5
  | 5, 6 => 0xbb461b016b9e8d086996f518698e280bd450994bd461ac20a02f5c86b5305e606482e0bd461a75bcc0c9320b7a1a620396f54a2c0cadebb0d68b5cf461ad16b7a1a7203d4065a30d3200a2c0c8b4
  | 5, 7 => 0xbd4581928b82f5186b5755ea30d3ae9bd4619d5bd461ad26b7aed1868574dea2bccad186b4c8b5019a8c360802f263241005e930d6a5186c05875bd361a720a021a7202d2f59a30d82deaac0c905
  | 5, 8 => 0xcf461be4cba73d1869d6f4d86b4828086b480b4bd761a620b46643600573d186988280bd461ac4d3466b032b7a1be5a416f5da2b4cadea298c8b5cf4663032bab3d198c173d1869c0ae9a2c0c955
  | 5, 9 => 0xd39e8c35ab7ae51869973d198c05ae2bd461a65bcc0c9016b4664686c172dea30d82e7a30d6815019e8be5a8028b03205006798c08267a3361a65bd45a1920b7aec37c996f5186c03adeb5466305
  | 5, 10 => 0xa33181916b7a1bf6041405e7a64825ebb2a1b0501456992a97a8c38499405ea2d0ca6acf461b05cf4654360b7a8c986996f435a649ad18698c955019e8c348802f37606500518cc0ca67bd460b05
  | 5, 11 => 0xcf8e8b032b7a8cf60656f5da2f932dea3398195019e8bf609a6f514c6573d6a30d82dea2f4c8b5a30df2616b7a4c360416f5d87016ae9a30d38b5cf461c05ab461a6202d6f51a10d3280cf0d8104
  | 5, 12 => 0xa32a1b016b7a8c35a0573de869882dea2b4c935a2c0c8b10ba73d198c173dea2b4cae9bcc0c905d3461ad16b9ef51868571d186c00ae7a331801501a66c35a8028ba606532d186f96adea30d3815
  | 5, 13 => 0xbd461a132b7a1be60414065a30d6a5ebb458195bd568ad32a033dd86b52bd186c00ae7a3421a75c17a1a620ba6f4f86c16f30386482e0bd461b05bd461b026b7a8c04c6568c360645ae7af458195
  | 5, 14 => 0xbd4539916b9e8cc80c173d186c00a80cf45f304bd466c33ab7a8c35a71405186745a5ea2c0c8c5bd4581900b458192a416bd18d0d82dea2c0c885bd4619d20a029d16065004360405a00bc9cc904
  | 5, 15 => 0xa3321b02ab7a8c3422d73d19b0d3a800179b993d39e8c360a02f2d324134d19b0d32debb0d3905a9458192ab8e8b0322d73d1869c82e9bd45e995c57a8a632a02f4342412f434c6482e7a3421ad5
  | 5, 16 => 0x1463434c99e8cd86b573dda30d32debb0df2d5cf461be5ab45eb0322d6bd160645ade869880b5cf321b020b9e8c35a41715e60648280a2c0c95401461a60297a8ad322d6f56a30d8280cf453194
  | 5, 17 => 0xbd461c25ab7a8a6324173d1a13182dea298c955bd464c35ab461a7202d6f51a10d3ad186b4c955a30d30b0ab45819262d715ea30d6adea3261a75cf7a8be4cb7aecd86b5405d86b45a5ea3318015
  | 5, 18 => 0xbd461b002b7a8c34c156f5160649adea30d30e5cf7a8b032a02f435a312f519a98ca80a298c8b4cf7a8ca60a02f4368412f3032407ade68c0c905bd45f2632ba6f514e656f55a2c09ad5a2c0c8b5
  | 5, 19 => 0xc0c90169461b016294065a30d8267a3318105bb461a616b7a8c3605d74dea2b4cad186f968b5bd0e0b020b798192a41745ea30d82cc86c080b5a30d69016b7a8d086b5705ea2c0cae9bd461a15
  | 5, 20 => 0xbd461c042b8af5198c173d1a10d8280bd45c994bd45bb032b82f434e4173e386c082de9f0d8105bd4653032b461a616214067bd44ea67a3366305cf7a1a720b7a6b0324174de869882e7a331f305
  | 5, 21 => 0xbd76c435ab96f5186996f517a6482de87013105cf5e1b020b7a8c34c31705e86b48280bd45d994bd461a600b7a8c34c216f5180b4cad198c0c955cf7a1ad20a02f3032412f5186c052d7a30d8155
  | 5, 22 => 0x1461a62a8033d186852f516064c2e7a30d3195bd0d39016bab3d18699715ea2b4cade86b4c90501461a70297a8cb86c1405e86b0825ea335e995a30dfb016a028bd322d34d19b0d3ae7a30d8105
  | 5, 23 => 0xbd0d69016b7a4c34c4174d160645adea3261b05cf8e8be60a028c35a05006786988200bd756994bd6a8c34ca033d15a6500518d0d3a5160645815c70d81016b9af5186c16f5186c09280bd0d6934
  | 5, 24 => 0xbd458192eb461be602d73d7a2f982d186c080b5bd4539920b7a8d086c173dea2f96ae5a3321b05bd4581902b45db032556bc360405a80a31a1ad4cf7a63020b9eed186b573d186985a80bcd0c904
  | 5, 25 => 0xbd456992ab7a8c34c4d68c34c645adea30df215bd461a120b461ad16156f434c407ae7bd461a45bd466a732a028a7322d31d16064aae9bd458195
  | 6, 0 => 0x17aed186b5405ea30d30b5d38ef5186c18067a3321b05018af5160654000bd0d31040002f515a65005ebb461a750002f518685005ea30d319500028c3602d0000bd453994bd5e8c3602daf51990e0306017a8c37cc1405ea30d8105
  | 6, 1 => 0x19ef5186b54000bd458194019f1d186c1405ea33e1b05019ef51869d405ea335819501a6f5186994000a2c0c8b4017a8c382c1405ea2c0c905017a8b032556f57a30e0306bd466cc86c18051990d80b5bd466437cc1af51990d8106
  | 6, 2 => 0xbd5e8cd86c18057a30d80b5019ef5198c16f57a30df306017a8c35a2d4000cf461a640002f435a410063a30d80b5c77a8c37cc1805ea30d38b5c77a8c36041805ea30d69950002f434e41005ebb461b05017a8c380994067af461b05
  | 6, 3 => 0x18ef5160654000a2c0c9540002f518675005ea30e02d50002f436041005ea30d8195017a8ca86c14069bd461ad5bd768cc86c18067bd461b05017a8cd86994000a30d30b4017a8c37c994069bd461a75017a8c34c41405ea3318195
  | 6, 4 => 0x17a8c35a414000bd453194017a8cd869d4000a30d38b4bd4664360658069bd461b05017aad16065405ea30d3905017a8b0324d73dea3321b060002f5d86b50000cf461ad4017a8bd6065405eaf458195c77aed186c18000cf461a74
  | 6, 5 => 0x18ef43604171dea30d819600033d186c133deaf461b06017a8c37ec14000bd45e994cf8ef5186c1805ea2c0c8b500033d198c12f51990d80b60002f303241005ea3361ad500028c35a2d005ebb461a65017a8c37cb5405e990d8105
  | 6, 6 => 0x5eaf0d8105019ef5186994069bd458195bd5e8c36065b4dea3321b06
  | 7, 0 => 0x17a8c35a802f51869d005ea30d325eaf461b05c77a8c360a02f5160652f51990d8280bd461b04
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000000a0000000a000008a0000008a00000a0000000a00000000aa00aa00000000aa008800000000aa000a00000000aa000000000000a800a800000000a000aa00000000a000a0000000008a008a000000000a00aa000000000a002a000000000a000a000000000000aa
  | 1 => 0x200020002a002a20002000220022200020002000200a00aa000a00aa0a00aa000a000a0a00aa000000000a000a000a000a0a000a000a00000a000a000800080a000a0000000a0a000a000000000a0008000a00080a0000000a00000200aa000200aa0000aa002200aa0000aa000000aa
  | 2 => 0x88008800880000880000008a000a880000008800008000aa008000aa8000aa0080008080008a0080008a800080008a008a800080008000aa800080008000802200220022002222002200220000220022002000202200220020000022002000220020220000002200002000aa002000aa
  | 3 => 0xa0008000a00080a0000000a000008a008a008a008a8a008a008a00008a008a008800888a008a000000008a0088008a00888a000a008800008a0000008a00008a0000008800008a0000000000008800aa008800aa8800aa0088008888008a0088008a880088008a008a88008800880088
  | 4 => 0xaa000000880000aa0000000a0000aa000000000000a800a800a800a8a800a800a80000a8000000a80000a000aa00a000aaa000aa00a000a0a000aa000000aaa000a000aa00aaa000a000aa00a0a000a000a000aaa000a000a000a0a000a000a00000a000a000800080a000a000000000
  | 5 => 0xaa00aa000000a0aa00aa00000000aa00a000aa00a0aa00a000aa0000aa00a000a800a0aa00a000a000a0aa00a000880080aa00a000000000aa008800aa0088aa008800a00080aa000a00aa000aaa000a00aa0000aa000a00000000aa000000aa00a0aa000000aa0000aa000000a00000
  | 6 => 0xaa00aa00aa00a0aa00aa00aa0000aa00aa00a80000aa00aa00a000a0aa00aa00a00080aa00aa00a00000aa00aa008a0000aa00aa00880088aa00aa000a000aaa00aa000a0000aa00aa000000aa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2b0f07e484550325b3aa6a432424a0692523e094154b220050140841501250f0f8193baa7c540e0781919a87c500c0581909a834500c0581909a834550f0b8113b0a4c550f0b0013a024c050f0b0013a024c04020681811a87855030e81833aa7851010c81823aa3050000481801a83055030a0003202480
  | 1 => 0x96dadc1f6beab4d96dad40f6ae2b4896da94076a428487b3feffcb7ff7b72b0f4ffc85fd3372b0f07e484550322005495885bd3172005495885bd31720050950851d0172005014084150122005014084150120004495801b93150000481801a83057b3fe7ecb6f77b27bfff7edbef77f27b3fa7e4b6574b2
  | 2 => 0x9040bf001190350000481801a83050000081001080057b3fa7e4b6574b26b2f27e494554b2692523e094154b249206ab811a87a55930a2a032024a0492022a010004a0b6dbd40feee6b4aa6cb540fcce4b4ab6db9407ee4684aa6cb1407cc4484a96dad40f6ae2b4884c0500b48a0b48ffffb7e7fe57cfa
  | 3 => 0xcde032a35800ce884c01003480084869256bf895bd7b729054bf885bd33769252bf0951d4b7290503e0841503249246bf811b97b520050950851d0170000481801a83050000081001080050000000000000007b3faff4b75f4b76b2f2ff4955d4b769252bf0951d4b749246bf811b97b549242bf011194b5
  | 4 => 0x84000812410880d8400481a41a8b0d840000024000808dffebff77b5bcfd8fce1ff7495987d84c01813490884dffffb7e7fe57cfaffffb7e7fe57cfaff3fa7e6f657cbadffafebf7beafeddffafebf7beafeddffab6a77a42ce8dffab6a77a42ce88fca16a74840868cf2a26a65040ca88f0a06a64040828
  | 5 => 0xff3fa7e6f657cbaaf0f07e6c45583adffafebf7beafed8fca5ebf49e8b6ddffabeb77b4aceddffab6a77a42ce8cf2a2eb65148cad8f0a06a64040828cde47bfb59b9ffdcde433e35811cf8a4c5595bcdbdb5fa4c5595bcdbdb5fa4050142c41581ad4f0f81b7baafcd84c0581b49a8b4d84c010034800848
  | 6 => 0xfffffffffffffffafcf5fffcdfdb7fafcf1ff7cd5d87fffffb7e7fe57cfaefef37e7dc55cfaafcf17e7cc5587aaf0f4ffec5fdb3fef2f2ff6d55dcbfaf0f4ffec5fdb3faf0f4ffec5fdb3fff3fa7e6f657cba
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8e803f08a00f6008e803f08a00f600ae8c3f2aa22f6c4a28c022aa2294c4ae8c3f2aa22f6c4200c002202200c4a28c022aa2294c4ae8c3f2aa22f6c4200c002202200c4ae8c3f2aa22f6c48e803f08a00f6008e803f08a00f6008e803f08a00f6008e803f08a00f600
  | 1 => 0x8e803f08a00f6000c003d000006200000000000000000dff23fdde48ff13dff23fdde48ff13517200d54480913dff23fdde48ff13517200d54480913d3f202dde489d13dff23fdde48ff13517200d54480913d3f202dde489d13517200d54480913cf903f5da00ff028e803f08a00f6008e803f08a00f600
  | 2 => 0x306fc0a25ff00fdbeefffaaffff6fd306fc0a25ff00fdae8dff2abb7f6ec200dc0221b700ecae8dff2abb7f6ecae8dff2abb7f6ecae8dff2abb7f6ec200dc0221b700ec4d103d550006b024110005500009024110005500009024110005500009024110005500009024110005500009028e803f08a00f600
  | 3 => 0x200dc0221b700ec200dc0221b700ecfffffffffffffff717fc0f75ff09fff3ffc2fffff9dff5173c0d55dd093bf3ffc2fffff9dff717fc0f75ff09ff717fc0f75ff09ff717fc0f75ff09ff5173c0d55dd093bbeefffaaffff6fdb2efc2aafff94fdbeefffaaffff6fdbeefffaaffff6fdb2efc2aafff94fd
  | 4 => 0x717fc0f75ff09ff5173c0d55dd093b5173c0d55dd093bb2efc2aafff94fd306fc0a25ff00fd306fc0a25ff00fdae8dff2abb7f6ec200dc0221b700ec8e81ff08b95f628ae8dff2abb7f6ec200dc0221b700ecae8dff2abb7f6ec200dc0221b700ec200dc0221b700ec200dc0221b700ec0001c0001950028
  | 5 => 0x5173c0d55dd093b5173c0d55dd093b717fc0f75ff09ff717fc0f75ff09ff717fc0f75ff09ff717fc0f75ff09ff717fc0f75ff09ff5173c0d55dd093bf3ffc2fffff9dff717fc0f75ff09fffffffffffffffff717fc0f75ff09ff5173c0d55dd093b717fc0f75ff09ff717fc0f75ff09ff717fc0f75ff09ff
  | 6 => 0x717fc0f75ff09ff717fc0f75ff09ff717fc0f75ff09ff717fc0f75ff09ff717fc0f75ff09ff717fc0f75ff09ff717fc0f75ff09fff3ffc2fffff9dffdff3ffddfddff3b5173c0d55dd093bdff3ffddfddff3b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6100000000510300000051000000004105000000410300000041000000002105000000210300000021010000002100000000000500000000040000000003000000000200000000010000000000
  | 1 => 0xd103000000a105000000a103000000a102000000a101000000a1000000009103000000910100000091000000008105000000810300000081000000006105000000610300000061020000006101
  | 2 => 0x180420300018022030001802200000144d203000084d20300008092000000805200000008d103000008c103000004d103000004c1030000049103000004910000000481030000048100000000e103
  | 3 => 0x3406200000284d2030002808203000280620300028062000002805200000280420300028022030002802200000240520000024042000002005200000184d203000180920100018092000001808203
  | 4 => 0x484d2030004808203000440a2030004406203000408d203000404d2030004049203000380a2030003809201000380920000038082030003806203000380520000038042030003802203000340a200
  | 5 => 0x1101809300003444820300340062030024004203002400220300234042000023002200001440e20300140022030013448203001340820300134082000013404203001300220000124482000012408203
  | 6 => 0x94044063039000805300540084d3035000809300150184d3031102805300
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 107 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 11 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 107 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 107 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 107 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 107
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
  | 2 => 2
  | 3 => 67
  | 4 => 506
  | 5 => 749
  | 6 => 98
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xf002320a29cd7b24
  | 3, 0 => 0xf20c16aef1f7e31ff1a13c2af002320aee686e01ec548248e9a466dee986436bdd314686d896e88ad37b9e26cd082f2bc3f2d4a5ba55265bb7c90aadb6c93a04b61138d8b2dc14aeb26edfc1a8708cb2a45b130a9cd9e726992ab5af983cc26c8efbe8158ece18c28bc9a21488f472af88bd986f80485c0c7f71d5847d818426793b59a7774678607215a62a6ea543986c9894de69d506d567a10ecd662fb8696276ec6161ee5570619d5f185cd26c4d5b1840ab58f4328e55da56b0552a3ec04f978e384e00ed0e4a04f6cb40cccbba3d7b2f463b9aa4553a1456963805e0443389718b32a9734f2c646f4f2b21e6f5214cf7910c3ce46d0adc556a0778dd4a
  | 3, 1 => 0xf709dec7f4206f75f41b1946
  | 4, 0 => 0x1e96e34a1d89cc371d54a6bb1ca7508b1ca0a4e81aaa585c1a50368c1a4c16641a3d9ce21a18a223197b6ac518c41644187e7c2817761c0915f6401815e2268d15db200215c3201814cbe84114a5202c13ea335813bf7d2712db98ea12268aed120f9b4e11bc14c61171c27a10e2fa7110cd7cb9108f20dd0fdd45db0fbf657a0fbece6e0ef262670e9b9e3a0e6cd3550d58552b0cfcbdd30ca022c50c7386450c265af00b8923920b7c04cb0b492e6e0af54d250abc055b0ab17cc30a1e023609797dd90899562a07d108d90777130006817bdc05f9c74805dde3a505b9cad005b36a9505a755bc051cd3b8050cfcaf045a5c610258d495012ec2f0000065ed
  | 4, 1 => 0x3c2f80703c19c06a3be16b3d3aec9f553ad7b0073a7a7945397afe84370e3ff036eaa1ec369fc941362ac73535e874c035e024d1358e01b33581d13e3520a26634d99e473453842f33abd3c3328952d63109597330d218fc3059c4fa3018fab02f91461c2ea5f9b12dd5a55a2d660eaa2cc2aee62c646f4f2c3e17632bf053692be818f32ad576af2acaab462aaa43c229dbfaa229a9c2e9298822ec291fda1928e6bffa28ad820e2882ec6e28646712267bb099266f00b52606a42325339dfd24c41bc9249bd80d2428f5fa2408888823a5da58236cd57122fe9e2322fd6bf4225a553321398be9211e9a892087fe1b202fef881fc59e211f7d33111f2e6f6d
  | 4, 2 => 0x5f4ce5625ed5c2995ea3ebce5cb0d2e05bcfcc405b5a94c55b2170795b16a5105a4c174e59b8493f584be4ba5828611057f26bad57b0d891575a6e85561a8e2e557f97c754329e6c536a93f953476700533cd77f52966762511edaaa50a4314d5076edb04ed396f44e9222424cf423d24c95a36c4c19f1924bb7eeaf4afa03d64a8996ac4a3215984a07f6d249b66dff490c776f48db5e6648c5ee4148aefea24830204045546cac4516cb3444ff193b440ec36343e6e74e433f86194312e99942c5be4442ae0047429bb8f7428dd91a425b951842534529422886e64226206c417f8d523f8513ea3efaebab3ea35c393d7b2f463d5a01013c67156e3c52cde9
  | 4, 3 => 0x82f760d68257520380ff6da17e86fcc37dfc79dd7dcb79c87d0d59bd7ced93bb7c9af0f17c7782787c65d4077aae26b77a959b147a093a7178faf86c776062247702594c761ad0d3756304797542bf8d7498b20974681d897446b37a7427f1f873ad9f8f72aa567e729c5f0571c79f14715cd48f712a67b67116114670be02b36f9de02c6f06b1786ea08d186d820b2d6d769d076c5c285d6c2d65076bc005ba6953acd068a50bd568926a7f685236826847786c66f9284e66f17fd566b85e046630a970651532cb643688eb63db0f25630e9e0c629f31da628fb6bd62877c47620d9064619d5f186174da03610905a560a5bec4606762e85fbf3d6d5f7ff965
  | 4, 4 => 0xa46bdd25a2a33bfca29c593fa281d86ca1b66f7aa1afa9d8a1951826a099d820a0261f659f9e4b749f446f299ef199d69dff9c5d9dedc1689da6583f9d90e3299d45ce2a9cbd14039c7b2d279ac1e68a9a7a727999c731f3993e952e98ce29eb989e304c983cc26c974522189641e1509395651a9317c82492eb2ba492e8249f924c70e59200c8f191c0d3cd91b0bac79192dc40911dc2d190115e238fa94a198f652f5f8ee6d5448e4ec6328e0c87828d37da978cb9f1828c5589048c2b0ff48c1efb1b8bfdb61f8b84a20e8b4c4dfb8a8beff78a617cf38a4236ca8922a0da885d6b5c879c531b875aaea686c807d786780b4c84445ffc83d3827c83bc69d5
  | 4, 5 => 0xc556aff4c411f14dc294d210c29165c9c259109cc1ebb14fc199806fc11b1262bf9c1a1cbe0fa916bd950979bca995cabc1e40d4bb9847c5bb680dbabae3c350ba55265bba3082caba11921ab9e1bffbb8743e13b87426dbb82c9a05b7e90fe9b79ed0f5b6ad889cb6a7098bb690a00fb5e831abb4f8eb89b4aad240b4236ecbb38cf70fb267f8c8b1e30268b186405ab134fe68b133d1efb0cda266b0969a91b0583eb5af977f78af70cf61af25276dae3366a3addbded0add694d7ad17ec05acd66dddac03789eabaf83a4ab7a8343ab124c46ab0780ddaaf5b0d0a9ba56ffa910e090a7c9cb0aa7b04e73a73158aea6195e07a5707394a5249e99a4c0b197
  | 4, 6 => 0xe47b4224e41529dbe3b0d338e39e398ee3793ecfe2dc0771e28edc1ce24ee6f8e24aa6b0e1b1af9ae13cf7a8e04070a6dfff1ba0dfbf90c7df828bf7df3bbcaedee7c277de2c84eddd101ca2dbc76102db7033e3dae4dadeda916046d9b47cded9429f50d7061e77d66d6febd5f38554d5c50826d584fa0cd509c7a1d412196fd3faafedd3dba1d6d389827ed3839343d374641cd35c7757d2dd3ee5d208ca44d1b0bbb1d166913ad16149ded090e771cf3d93a0ce6d995bcdbaf90dcd7c9d31cd2a9163cc8bccbecc17b9ffcbc2f0bcca8f5f9cc98a8ef8c98787f3c9749333c8ebd439c836aac2c82bdf59c7f8c3e7c712e037c703f1bbc6e956ffc629f1d6
  | 4, 7 => 0xffb33a98ff8b63e1ff1ad737fed60e16fe214740fddfc4f1fd6b2f5dfd5dec65fcaf0ed4fc00deb1fadfc2e8f9343564f81411fff7ba75b6f7a20d15f666b344f5e989eef5d24daef5c57b37f42b47f2f3ddb4f3f3bc8ebef354c80ef2e8bf98f237ab19f1e3891af1d4fef4f18eb185f1276891f1037476f0f80f05efa32b74ef73f504ef1cb134ef1b76e0eeeb5f1aeec9dbe1ee686e01ecbeaafaec4aa7b9eb145d4aeac2d21fea61e3abea55c683ea52b484ea2e7cc9e9b02b3ae9a466dee9263acde88f0c19e7d33543e76d4292e735fde5e682bd5fe61032b5e6014194e5f79ec4e5b5bfa8
  | 5, 0 => 0x12fd08c912c8323612268aed116c611c10e00cff10cd7cb90f92aeae0f5752190f00639f0effab760ec417c30e632c410e165a350dd0db480d5a5e2e0cea20d50c7386450c265af00c159f870bb9ed660b8923920b625f010b492e6e0ad1efb10a919d8d0a521f340a1ca85b09fa83f9095d4c9b092029ec08f037ff08e14e8a08cc9a7008a1610e089e98cd08217c6007dd0e5e071595bd06dfe2e906a290da0658503905c241ec05b36a9505a755bc05a662820530cccf043c9490042006c703f30254034be7d5032e094e02e384a102ad80d40227d26c019030d0017091b801447727012d29b7006bfb930063250f002cfc0f0027ad99000f3d44000065ed
  | 5, 1 => 0x28e45a4e28bc596528ad820e27b5fc09271fbb72269342872681ab172645ff4e25ac3227251d509924948daf248a4849247ee97a24138522239ab15c23429b1b233155a622fd79fe2276f6fb217d462f20db106d2081507d20049ef01f871b931f82a0931f5482c81dbe33511d905a0f1d7a5c1f1d532d571d36a0a11d15b0511cd8a3571ca2adeb1c62825a1bbcf1311bb1ca081b5b841a1a25d27319f1ae4619ca815719b469eb190cfa3a18d0a44118299e47180b2ea9178a54961785b1b517761c09176c73ea174b9cde16db1d7a16743ce41639476115de6fbf15d9d37215b7c48a153ecbe0153b5a471437864d13ea335813c4bfca13a2ef1213788b47
  | 5, 2 => 0x3d5e1dca3cf4356d3c61a5403c5f7de33be16b3d3bd030233bb237ed3b1b920a3b137d2c3a87014739eb4b2939cd6ca2396665c238ae0d4538201f2137e3da7b37ab7097371d641a36d8c86736d1e5aa36ccb38e36680b2f360df1a33609668735eeebbf35d5d99535a4ab1e353ead2d3520a2663490d26634365f59338afeee3302996132e3c4c232dff69032dc230632aa8ace30eafd723018fab03006176a2fee84e82f708c4c2f5639862f37c3d82f301b5f2ef6f98e2db96de22cc6cc622c67c1042c3a5e3d2c19aaaf2bf053692b878abd2b70ba232b3eb18a2b08108c2a776dbb2a51cafd29c7c71329405e3e293569ef29331b46291fda1929193f6b
  | 5, 3 => 0x557f97c753cb445f537197cc534cdca8521e43fb51b0bc735082ef854fa08cb94f7e8f694edd29a74e9222424deb00324dbbdb434db036124dab03f64d673a9b4cfcbebd4cf7c3704ce7b6ef4cd886044c82fb864c6b3f534bde71c74bbd31524ad6e9a14a7759c14a1942124988db36493e092b48c5ee41486310064843507b47e5e7ed478eb262478b203646d6ca1146a4f4af46394ca3459f0eca450f912a44703e9c441e90ef4413aa1443b7a10343a3f752434be8bf4346116c4312e999430b6f11425b9518424ae91e41f2da8b4159a94c4155be234137e39e40f41a434021d87a4013ba573ff5e1213e7c71b23e62b4393e2d06ed3d9ed40a3d98e417
  | 5, 4 => 0x6ac8c02b6ac87fb56aa2fc566a3ffd536a0c156b699b0d6569942ec368fdd607689941d4685236826801e05267fc0a7667321da766f17fd566ad39b2665d2fe165d7310765d3025a65cf7eb365caaf3f653a384f64eff51c644c86f063db0f25635dab1f61f6e5b3613e5882610f221260a5bec460a2ddbb60868c28606a6fe86020c1d95f83bda25f3c29f25ed47fe35eb47a225e6e07c65e59d8085e1ff2b05d3e790e5d3862b65c4b9a5c5bd301515b8712b55aaa31bc5a9cd8425a5e208a594bcb0d594ba65c58f86bf758d6966958d381f558d12af358c87a0a58514f8c585080fc582a79ff581dea6d57fd1078576d242e56d0beb65698774355c1ac99
  | 5, 5 => 0x7cdc33dc7ccd82ed7c907a337c68b0247c620a557c5577b47be859df7bce48167b434e977b14aae77a82794d79eb4c1379deb73d79726d79790b5d51790a1b3878d5361b78ab40fc781c101377a356127754f7de7747b4e676b31dab769d829a7652780b761a7a5a75fbe9aa75eea6b27523dd3b75185b74750e2c6675045f907502178d74b2b722749b24a074681d89743e375e73f51d3273df131c73bf68d173223173728061e171b2e0807194b03e719473e2712a67b670bfa7486fef0de56f7af1ff6efc4fd66efaf9eb6e9a0e696daf0f1e6d9d1ca86d660f946cdd90406cb0e5626bc005ba6b759dbb6b170c266aed3cf76ad5c2ad6ad4948e6ad0dfa3
  | 5, 6 => 0x92eafdb092b9c79792979fea929554db9294ac2c928d50d5924c70e59228be0c92232b2991cb1c9691c6237d90c99c7b9048f28490468fef8f6a812e8f24f9458e2d7acd8e1534b88d728df98c508cd78c45856a8c39e74b8c1e07e18ba5b0a78b1697d38afa1d1b8ae782328ad36d9a8a19a93689a92dfb894b7eed891b094f88dfacba88c7650e87b77184875638e786ca24af86a4f5998651d79586404d3a86223483852068f28516ef38848d6a5a84445ffc83345c2682ef0dbb82d4a08f825c94a681e68c2381a9d70181814cbe80ff6da180f7e0e4800800637fde59757fdd6c7f7f32904f7ef382397ecf3b997e97eae17df4e2527da688de7d29f8ca
  | 5, 7 => 0xadcaad7eada991c6ad1e9917ab4d959cab4545adaa9b0d89aa751a4da9240d18a8e947c4a8b955d7a885cefaa8299197a73e6f2ca6f32f5aa6d9bdbca6702ecba5707394a5103b7ca4ed3cdda47b6437a3da259ea37cf394a2a48681a2836ac9a27d3805a26cb4efa18ca04ba09d77d29ff8ff0b9f0ac0429ea5ab3a9e27f73b9dff9c5d9dd6495a9d90e3299cdd9b3b9cb9b0479c76945b9c6c84f29be91a159bcf4d949bc4d2419b9b12e19b8f58709ac1e68a9a4a3c849a1058bc99f1841d99b84a2998f2a692989e304c9816dda797a769119757110897468df2973307da96f8602c9695d07c9637051b962e79b495f9949795006cf793f6d2fa92eb2ba4
  | 5, 8 => 0xc118e88cc1137ad7c0dd2488c08fdf00c05f24b2c048914fc02d4f50bfb831dfbf66c862bf52d89fbe725074be71984bbe297a9dbca1c12fbc2ba032bc17ddbcbc110f04bbe3efb9bb9847c5bb60762fbaa0c1c0ba24fc0fb9ac4b94b96c70ceb8f3ac10b8215a24b7f2bc1fb6b941aab6481b91b630890fb5c075a8b59efa66b56c4700b569bdceb4cd3478b4a05a7fb49bd7cdb474f9f6b46a0430b4236ecbb4115c84b3c3b3f4b3ba2ef8b3a799a3b36c222db2406f4ab224cb73b1b40e3bb133d1efb0cb0142b0969a91b07b1fc6b0685caeaf7fa6b8af70cf61af5f294daf165c54aef389e9aea1aabcae4649d1adf45b32ade7183aaddbded0add6b094
  | 5, 9 => 0xd85cda84d76e2f68d6a266bad695d166d6312907d5b20bbcd5450e8ed53b41b8d52b3a49d5171a9bd507cb05d4d3abe2d4b221cfd4a9cb1ad4a6a76fd49effb1d42d0459d422a955d359139bd30c9e31d280c698d250d4abd1b0bbb1d1785e8ccf07f268cee4ce9ece84bbb1cde5f146cdbaf90dcd6a4707cd095e5fccdec940cccdc1f0cc98f7ebcb53764dca96364eca8b4f73c9cb4b22c9c38e1ec997bf48c98d98bbc94c059fc934b82fc8fc391ec832ec9ec7bf760fc7bf6c05c77b981dc73e04b9c709345ec5f33914c5ddb453c5a9cae7c4167969c411f14dc3c8c83dc3478121c294d210c27a6391c266cea8c1df68a7c19fc2b3c16e428ec156b00c
  | 5, 10 => 0xf22c2981f164e256f06c6669ef8ab7e8eea886cbeea53ce8edee32e1edd314a6ec32b11febd793a7ebc64baeebc15c20eba4677feb3b3b21eb1cce83e96589f5e88f0c19e7b5fde1e78462e7e6fe3187e6f54810e620979ae5eeff62e5c03291e5b5bfa8e5682ca2e548cc9de40d9250e3e7aec7e3c47fa9e3793ecfe30b82b7e2dc0771e2b13e54e28ed216e27c386ce2592fc1e23140ede21406f6e1bbf863e19e5aa1e10e6256e0a024b1e03bba26dfb4b793df532b56df013ca2ddf7556bddb729dadd0b1206dc2ac318dc28cee2dc0fd6e8da75a98dda51a05fda40a9abda2e1965d9efbd89d9c61fabd9b46901d9491bf1d940fd60d90c1843d895e95a
  | 5, 11 => 0xff6e8e4fff5bffa4ff386572ff22e65bfee056dffec542fffe9f49d9fe37259efdbf5a45fda67373fd98e32dfd6b2f5dfd44c476fd2ac30afcf6db22fcdf86c1fccd4fcafc062fbcfbdd2c28fbdba8c7fb3ff2a9fa803b85fa65f61af9d7da2ff966b416f914e8e5f8b17e12f857963af81a6d64f7e0c8f7f7af27d6f64870d6f6234b92f57ade11f570b480f53cfe12f5374f1ff501869cf4c541f6f41b27d9f3ba2fe2f3558783f355359ff2d12e12f283530d
  | 6, 0 => 0x9ea5ab3a9e9bde649e07441b9e02ee129cb9b0479c129ac9998bbe0297468df2929554db9193894a912248a18f622e138d728df98c508cd786d6875586d3163180683d8a7747b4e676b31dab767f35c372a057946fd0cb776cdd90406aed3cf766b15ac96645dfa56549b6c163c073d25e88f3f655b12983502ac15b4dab03f64c94f8d24ae448ff441e90ef434be8bf4103f2be3f4f435e3ea48b6d37faab153771fea43520a26634291c6132f4cb6f30ee05ad2fc4a7ab2cf93e672b4778a22b1786b52a037a6727cea4722634a4d023fd74ee22ac67b921b1ec381379debe12268aed0d7f2d9b0c7386450bab85ca0b537737078ddee805c241ec002d503a
  | 6, 1 => 0xffc8a7dbfe9f49d9fc67b7ebfb3366f9f76c5d44f293b7f2f00d3ffce6394003e18a3af3da2e1965d90c1843d4f1f570d4328c5dd39212c1d280c698d250d4abd00e66f0cf07f268cd539f00c86bebc4c5a4424ac566cc68c13bb9c7c02d4f50be97ebcbbbe3efb9bad2537cb73f6df4ae77db8dac6c1f63a86d12b8a7a49395a2a19a0ca26cb4ef
  | 7, 0 => 0xa26cb4ef97468df255b129830d7f2d9b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x3147
  | 3, 0 => 0x8f1f2180408111397cc6264d411822c701cc472fe58f48e180589fb22f1f102044604604cb2988e6089b057e3b2c208118bf8b1983046f91
  | 3, 1 => 0x6239c
  | 4, 0 => 0x2e08dc638d6935b2a55312c1e90f3844132716a183b210818601da828e5c79818d6ddc1a5e30612c411355680bb306002a40bc3876e6011a
  | 4, 1 => 0x6a0013b260403104decbb2c408ceb43df846a4eccd02598b50c5cb0a620811ca4089d88e6a9012f48159265e92d37001379e3cc316218db3
  | 4, 2 => 0x6e04d8268188912ed42b1045810572ec4981e08c5a0a59a82a502d3b5afc25a76109596d18084036430652123591f51504311cc52305ed44
  | 4, 3 => 0x340a09bb408c001efc207040969c2ec9952a85cb352eb6d0d005db361ef8c072e0888662040dd05665870e002ab056439126041117a40981
  | 4, 4 => 0x806cc590e001002d183ddae46306a80410054d6c893a09698a43c7812ec48d630dcd856800d2d0c4c7c85ad48d92e109da38d81467728110
  | 4, 5 => 0x2eba10f23643de7f18887043ed2a30d41360e4cc436e0014d5a71ac90c4015905423553078d3b39282511e70102040a34602a8d460f4dfba
  | 4, 6 => 0xd6a9591a5db0222083820cdc4c630087d2220810f38e8c18a2d48828718846621e017582432d780629ba45e30902b43935470e476b689d2
  | 4, 7 => 0x1d5904700350e1ce0222dcb8262c4e5902098d954156d280420073861a903060f0204c5b868c4d8c3340802653695356f008cc
  | 5, 0 => 0xb41a126182101a34117040010000343212e281072e50b8d2e4c397420860f02847802e9d00608681020c8808f2c58e970a18b94045909a
  | 5, 1 => 0x1e84d1a305cd0a267808f1e086851e5c3940808218080879a1a1cb820c08105206869a005c7820c3cd17045c28704691912e14b811e58313
  | 5, 2 => 0x12849a304dcb9b1e181070e282936e08d170c18318004cb8700683052e3c31a2e240932618259001c1052e04b81344cb802e10086001828f
  | 5, 3 => 0x1e3c6824810098344c113025c31a2e2829a2e347850e143173448d06080420f226010f0c1821a0038b86343c306125ce1a3400a072e00100
  | 5, 4 => 0x3618bb70a343171a147970400d02025c3020018997365c08a1e1809b08b400f00181170c0908234403130c00f1a081881308085041e5c009
  | 5, 5 => 0x1e504860004817001848634347972e001060c64302280030612342970424482046908d2e316801e5c99714081062e4cb971e18a013e18d23
  | 5, 6 => 0xe04480464cb9a1e3c39208680023058406147821a0c0409a2c089a302040020c3c01034688002e186172614026344409e6e6860f148cb02
  | 5, 7 => 0x140098f086078f0a6011e42082072e8cb97081c5002c5430434250180014306001c6862e083860164b8f2e68e800c305822e0809a345c78f
  | 5, 8 => 0xaa00801e085000e6078f305c10c42007a31e0028f3408b8c1830105125c5050068d800218e141208d061a00b8f0484d00020118f0c18017
  | 5, 9 => 0x1e0079730089863468c020008302184430f4a8cb801628b863434bd928dc52d080878f04583170c04d0f2c24b9b0e1031308689a32c68b16
  | 5, 10 => 0x363ce000208bd90c04b0f04187974c401100468b8004080232e106862e369591a08b9700186010e58002085c28f041411a2a04d023018304
  | 5, 11 => 0x46879a2e34b8f42281015a781170c3c684045c2852e4c78508187802804a06180869a3640086
  | 6, 0 => 0xa000010000080000008200180010000305000408008000010a0000200043000000000020000002040850200004000028006000000000280
  | 6, 1 => 0x81000028000000000c040800a040000000080020800000100000004000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_160 roots_160 6 s ws hint
  | 1 => checkCutEntry dom_207 roots_207 5 s ws hint
  | 2 => checkCutEntry dom_240 roots_240 4 s ws hint
  | 3 => checkCutEntry dom_267 roots_267 7 s ws hint
  | 4 => checkCutEntry dom_276 roots_276 4 s ws hint
  | 5 => checkCutEntry dom_279 roots_279 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_282 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_160 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_207 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_240 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_267 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_276 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_279 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_282 goalM u ys) : RunD dom_282 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_282 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 24 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 24 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
private theorem z4_120 : ∀ i, 120 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 120 = true)
private theorem z4_144 : ∀ i, 144 ≤ i → i < 168 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 144 = true)
private theorem z4_168 : ∀ i, 168 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 168 = true)
private theorem z4_192 : ∀ i, 192 ≤ i → i < 216 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 192 = true)
private theorem z4_216 : ∀ i, 216 ≤ i → i < 223 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 216 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 223 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96))) (range_split (range_split z4_120 z4_144) (range_split z4_168 (range_split z4_192 z4_216))))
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
private theorem z5_408 : ∀ i, 408 ≤ i → i < 412 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 408 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 412 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 z5_288)) (range_split (range_split z5_312 z5_336) (range_split z5_360 (range_split z5_384 z5_408)))))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
private theorem z6_72 : ∀ i, 72 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 72 = true)
private theorem z6_96 : ∀ i, 96 ≤ i → i < 101 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 101 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96)))
private theorem z7 : ∀ i, 0 ≤ i → i < 8 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 0 = true)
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
def RootG (s : Nat) := ((roots_282.map (· &&& dom_282)).sublists.all
  (rootCheck dom_282 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

theorem noCircuit : Lower dom_282 roots_282 goal_282 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_282

theorem low_282 : Lower dom_282 roots_282 goal_282 8 := S_282.noCircuit

def dom_285 : Nat := 0xaa00aa00aa00aa00
def goal_285 : Nat := 0xaa00aa0080000a00
def roots_285 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_285 : Lower dom_285 roots_285 goal_285 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 29, 31)] (by decide +kernel) (by decide +kernel) low_224

def dom_298 : Nat := 0xaaaa0000aaaa
def goal_298 : Nat := 0xaa0000000a0a
def roots_298 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_298
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(37, 45), (13, 45), (15, 47), (35, 43), (39, 47), (33, 41), (7, 3), (13, 9), (35, 3), (5, 1), (15, 11), (33, 1), (37, 47), (35, 47), (33, 43), (5, 45), (7, 47), (13, 47), (33, 45), (35, 41), (39, 43), (5, 3), (15, 43), (35, 11), (33, 3), (37, 41), (5, 9), (7, 11), (13, 41), (39, 45), (15, 45), (13, 11), (33, 9), (35, 1), (39, 3), (37, 1), (15, 3), (13, 1), (15, 9), (7, 1), (33, 47), (5, 47), (13, 43), (35, 45), (7, 43), (33, 11), (5, 41), (7, 45), (5, 11), (37, 43), (13, 3), (35, 9), (37, 9), (39, 41), (39, 11), (37, 3), (7, 9), (15, 41), (39, 1), (15, 1), (5, 43), (37, 11), (7, 41), (39, 9)]
def r1sG : List Nat := [0x25, 0xd, 0xf, 0x23, 0x27, 0x21, 0x7, 0xd, 0x23, 0x5, 0xf, 0x21, 0x25, 0x23, 0x21, 0x5, 0x7, 0xd, 0x21, 0x23, 0x27, 0x5, 0xf, 0x23, 0x21, 0x25, 0x5, 0x7, 0xd, 0x27, 0xf, 0xd, 0x21, 0x23, 0x27, 0x25, 0xf, 0xd, 0xf, 0x7, 0x21, 0x5, 0xd, 0x23, 0x7, 0x21, 0x5, 0x7, 0x5, 0x25, 0xd, 0x23, 0x25, 0x27, 0x27, 0x25, 0x7, 0xf, 0x27, 0xf, 0x5, 0x25, 0x7, 0x27]
def r2sG : List Nat := [0x2d, 0x2d, 0x2f, 0x2b, 0x2f, 0x29, 0x3, 0x9, 0x3, 0x1, 0xb, 0x1, 0x2f, 0x2f, 0x2b, 0x2d, 0x2f, 0x2f, 0x2d, 0x29, 0x2b, 0x3, 0x2b, 0xb, 0x3, 0x29, 0x9, 0xb, 0x29, 0x2d, 0x2d, 0xb, 0x9, 0x1, 0x3, 0x1, 0x3, 0x1, 0x9, 0x1, 0x2f, 0x2f, 0x2b, 0x2d, 0x2b, 0xb, 0x29, 0x2d, 0xb, 0x2b, 0x3, 0x9, 0x9, 0x29, 0xb, 0x3, 0x9, 0x29, 0x1, 0x1, 0x2b, 0xb, 0x29, 0x9]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x50505010101, 0x70707010101, 0xd0d0d010101]
def goalM : Nat := goal_298 &&& dom_298
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4df6a6b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaa00000000aa000000aa000a0a00000a0a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa4fa290f239c79390a040470d042048600082903018c6928
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5222df00725ff03ff37bff41fedff4bfffff74ff9ff84fe8
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
def CN : Nat → Nat
  | 3 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x2058d661
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_172 roots_172 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_298 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_172 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_298 goalM u ys) : RunD dom_298 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_298 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_298.map (· &&& dom_298)).sublists.all
  (rootCheck dom_298 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_298 roots_298 goal_298 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_298

theorem low_298 : Lower dom_298 roots_298 goal_298 4 := S_298.noCircuit

def dom_301 : Nat := 0xaaaa0000aaaa0000
def goal_301 : Nat := 0xaa8a000080800000
def roots_301 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_301 : Lower dom_301 roots_301 goal_301 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000, 53, 61)] (by decide +kernel) (by decide +kernel) low_276

def dom_307 : Nat := 0xaaaaaaaa
def goal_307 : Nat := 0x80800a0a
def roots_307 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_307 : Lower dom_307 roots_307 goal_307 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 21, 23)] (by decide +kernel) (by decide +kernel) low_232

def dom_310 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_310 : Nat := 0xaa8aaa0080800a0a
def roots_310 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_310
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(19, 51), (29, 61), (33, 49), (15, 31), (19, 23), (53, 55), (29, 31), (27, 59), (35, 51), (37, 45), (39, 55), (21, 23), (13, 45), (27, 31), (15, 47), (35, 43), (25, 57), (7, 23), (39, 47), (33, 41), (17, 49), (53, 61), (25, 9), (17, 1), (27, 11), (7, 3), (53, 49), (13, 9), (35, 3), (5, 1), (15, 11), (33, 1), (19, 3), (35, 55), (13, 61), (37, 47), (17, 23), (21, 61), (35, 59), (25, 59), (7, 31), (27, 63), (37, 55), (35, 47), (33, 57), (17, 51), (21, 31), (33, 43), (53, 63), (19, 59), (19, 55), (13, 31), (5, 23), (29, 63), (25, 61), (5, 45), (33, 51), (19, 31), (7, 47), (21, 55), (17, 57), (39, 63), (15, 63), (25, 31), (13, 47), (7, 55), (37, 61), (33, 45), (17, 9), (35, 41), (27, 51), (25, 41), (39, 43), (5, 3), (53, 51), (29, 57), (19, 11), (15, 43), (35, 11), (33, 3), (27, 23), (37, 41), (21, 49), (53, 45), (25, 11), (53, 23), (29, 45), (37, 49), (5, 9), (29, 23), (17, 3), (19, 49), (39, 23), (7, 11), (13, 41), (39, 45), (15, 23), (15, 45), (35, 49), (27, 43), (53, 57), (13, 11), (39, 51), (25, 49), (27, 57), (33, 9), (35, 1), (39, 3), (25, 1), (37, 1), (27, 9), (19, 1), (15, 3), (29, 9), (13, 1), (21, 1), (15, 9), (7, 1), (27, 3), (25, 63), (5, 61), (17, 59), (17, 55), (35, 63), (19, 63), (33, 61), (5, 31), (37, 63)]
def r1sG : List Nat := [0x13, 0x1d, 0x21, 0xf, 0x13, 0x35, 0x1d, 0x1b, 0x23, 0x25, 0x27, 0x15, 0xd, 0x1b, 0xf, 0x23, 0x19, 0x7, 0x27, 0x21, 0x11, 0x35, 0x19, 0x11, 0x1b, 0x7, 0x35, 0xd, 0x23, 0x5, 0xf, 0x21, 0x13, 0x23, 0xd, 0x25, 0x11, 0x15, 0x23, 0x19, 0x7, 0x1b, 0x25, 0x23, 0x21, 0x11, 0x15, 0x21, 0x35, 0x13, 0x13, 0xd, 0x5, 0x1d, 0x19, 0x5, 0x21, 0x13, 0x7, 0x15, 0x11, 0x27, 0xf, 0x19, 0xd, 0x7, 0x25, 0x21, 0x11, 0x23, 0x1b, 0x19, 0x27, 0x5, 0x35, 0x1d, 0x13, 0xf, 0x23, 0x21, 0x1b, 0x25, 0x15, 0x35, 0x19, 0x35, 0x1d, 0x25, 0x5, 0x1d, 0x11, 0x13, 0x27, 0x7, 0xd, 0x27, 0xf, 0xf, 0x23, 0x1b, 0x35, 0xd, 0x27, 0x19, 0x1b, 0x21, 0x23, 0x27, 0x19, 0x25, 0x1b, 0x13, 0xf, 0x1d, 0xd, 0x15, 0xf, 0x7, 0x1b, 0x19, 0x5, 0x11, 0x11, 0x23, 0x13, 0x21, 0x5, 0x25]
def r2sG : List Nat := [0x33, 0x3d, 0x31, 0x1f, 0x17, 0x37, 0x1f, 0x3b, 0x33, 0x2d, 0x37, 0x17, 0x2d, 0x1f, 0x2f, 0x2b, 0x39, 0x17, 0x2f, 0x29, 0x31, 0x3d, 0x9, 0x1, 0xb, 0x3, 0x31, 0x9, 0x3, 0x1, 0xb, 0x1, 0x3, 0x37, 0x3d, 0x2f, 0x17, 0x3d, 0x3b, 0x3b, 0x1f, 0x3f, 0x37, 0x2f, 0x39, 0x33, 0x1f, 0x2b, 0x3f, 0x3b, 0x37, 0x1f, 0x17, 0x3f, 0x3d, 0x2d, 0x33, 0x1f, 0x2f, 0x37, 0x39, 0x3f, 0x3f, 0x1f, 0x2f, 0x37, 0x3d, 0x2d, 0x9, 0x29, 0x33, 0x29, 0x2b, 0x3, 0x33, 0x39, 0xb, 0x2b, 0xb, 0x3, 0x17, 0x29, 0x31, 0x2d, 0xb, 0x17, 0x2d, 0x31, 0x9, 0x17, 0x3, 0x31, 0x17, 0xb, 0x29, 0x2d, 0x17, 0x2d, 0x31, 0x2b, 0x39, 0xb, 0x33, 0x31, 0x39, 0x9, 0x1, 0x3, 0x1, 0x1, 0x9, 0x1, 0x3, 0x9, 0x1, 0x1, 0x9, 0x1, 0x3, 0x3f, 0x3d, 0x3b, 0x37, 0x3f, 0x3f, 0x3d, 0x1f, 0x3f]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x50505010101, 0x70707010101, 0xd0d0d010101]
def goalM : Nat := goal_310 &&& dom_310
def NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | 4 => 16
  | 5 => 64
  | 6 => 233
  | 7 => 119
  | 8 => 12
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xefb657b8
  | 3, 0 => 0x39fc363a
  | 4, 0 => 0xe384da83d07afbcdb1292861a8dd16668a29296480e206fb7497a79c727046d359b3e50050ca0d9c3ec2c2ea2f67ac88225c9f6e19dd6b77013ccfc600b66637
  | 5, 0 => 0xfeb3dcb1fd21e48afc264ad7fbed1a5af8ff4525f6de8be4ed94c349ec076ee4e7f66bfde4f60659e412be62daea8a1fd3945d1eceda7a8bcc486d75cbdf0566cb07b0a7ca7e9a9dc2ab83e6c2901b2cbbeff90db575ec94b397356cacc8bc1dabb48aeba6822ebfa5257544a1f37a5194b3c29c937a361792e951ad906f55e48cbb367a8910f2b08815f2107f21d7b47ef8c2927721e3e4770786767177f15b6a219b6469c3751168f6e7a255b45f74521582314d9142024c06618f4901a792489b46a741c6f59e3fcfbbce33f1fe373378347629bccc3c26f3df1126510bc622f0d62420cc5d681c5c14da181f4d6917c954d70ff63e200e5a3d2d00fcca2f
  | 6, 0 => 0x45ccdcec45197dd0430133b741f6f867410145c33fb570793e356f303e1d0f783cbcd90b3bfd0cbe3b1e893638636b9d384f4ac5374b41ca3575d53f355ab1d233eb16fb33b1f8a03390380a332ce7c131a0d68f31690b22310955823005c1342fcd23312d0f9db42d0e7cc82cafe8142b88b679281f30b427e8f4af24ce6f7423c5c3462397c488234045f8225acc14218d04bb209a85a71f19dc461efbd9401d09ce301c4118391bec8d611ae6f7671aa26bd2190b08471412e0f113a5415512b230f61192d2150bd8026209e9399a09dcb4f209a4dc090960985c094ec5ad07ff3e30061475da05834784052f57c5036e602402b3197a00e1efa600c00cf8
  | 6, 1 => 0x8255e44480a07a697f8ccc417f2b726b7eb3c55c7dfc76d67c410e0b79b80a1e786e16ee77b53fcc76bdc79f7533aee9744aacd77225054571ec674271ca59c371560ead708b00326ff7cdfa6da7fa8a6c46937a6b18866c6ad2b2ff6a54886a69fb755167c138a56679459165c5500965b7089965aecb52642d819663e4980962aa0aa5615d9b2b5f60c3d35e7b58eb5e605c4a5c5a7dc05a6cb2575a60d0de599f346c5939a9c65922bc9c5607637055c8fca25594973a5224c1aa505ace984f7762364f3a54104f11434b4ef53dbf4ea909204cac50414c087dab4ada1a574a264a5a499dd9054899520647a66e7047757eb947266eff47149c504680ace9
  | 6, 2 => 0xd18887fdcfa09e7ecf738e04cef65dffcdcd4d84ca353621c9dc39dec620633fc5644248c4e43fc3c4bfa18bc3551546c1411bc5bf294647bea0c8e7be74286cbe60521cbd222b7abc19e65fbb701c0cba7928b5b9fc69e9b9529c98b926ca87b8388d4ab716ae9eb5bb0a11b5760de6b44e324db2f9858cb210837ab0630da9af3dc7feae8d0082acab7e0dab721981aa1b75b2a9bcb4e7a851bdb5a839a105a7894bb4a4c94eb6a3f85047a35c5feaa2f197059d269a7698a23f41983288fa97e840b3964cd94f95e40c40915998218fb523d28f6943ec8f4876108c2a01098b5718a58acf47138ab73d358675d9a584f9e7d78445fb3f83e639af8344fe37
  | 6, 3 => 0xfeb6a6f0fdadc7e3fd962c68fc162b1ffa3cb14afa2a8f37f9e0e4a7f7da4e22f70bdb5af68f9243f66d765ef59c77eff58fe98cf4dbfcf4f15d0c0feff3d4d7edf0ec4fed3a7c7eebc47c0beb9a6769eb18b163ea7154b0ea58e516e82b1b05e753c954e5987cb0e551d84ce3d1ad97e3c72e18e10d6b94e061d0e4de91ab4bdbae8821da92e4ebda383dddd99048a5d783b53ad67b090cd536db37d3a9e2e3d32a47cc
  | 7, 0 => 0x8e20a53b8d002ab38cd719ee8c6431f4889ff0fa87ec20fd85f9908e80c70a5a809c63447a82afae79c2e36177951950733babe271a0e0087177cf4370f2be646ff4fd796f2ee1c56ecf2c2566edb38566a6ef8b65e5075762944617626282d360f286485e605c4a5cc1afe3559373b953e1644b4dde26b747a28b9544ec0dee432641d73fcd0bf43ea7c6493c0028b838c7e87d380287ed37bbbc0034334d0133624e92327edc0c314831202db9ab7a2c9098c125f0f1a81ed342371c5781ee1ac72c83197188f1180303e717561f481682bfcb15c926f415498bdd11bfe28f0d6675210bfb7def0922086907d815390373f78c034ce487032a18eb00c00cf8
  | 7, 1 => 0xfe392a70fae8021df935f2aff518c99df3b0593bf21408f0f2072a76efbe3cf8eecac21eedc2bdbeebdbf8f8eb79d040e7828b8ae6179458e2979299e0058fbade7b4196de79d55fdd510b16d90c9e5ed907d750d8035051d7106cbbd17d4357cf1f6ec4cc7c264ccc2340dfc8951db6c5e8c780c31bf6ebc2bfbe7ac1ac1052c10ad4dac0d3096dc01bbae7bc799bffbbd74e2fbbd4c081bb84fd5eb76d217fb752f2fab2aa4443ae65d78bac73cc7baa0c6a1da89889a2a6804cdba541db94a37cdf3ca23be023a11a51549b4200ad9826a7819130875c8ead1f72
  | 8, 0 => 0xfe98e010ec2bae2ecef65dffb55aeff3a4b38a28758192a34f85b9324b414c7a29a1cf9b209a85a71c41183900e1cd8e
  | 9, 0 => 0x5e605c4a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x26022
  | 3, 0 => 0x130d093
  | 4, 0 => 0xbaacd124bb2d59a4ba80d134c77671a48680d094bb2159a486ac482484acd094ba80f9a49cacd09490acd094cb0978e4bb0901a4bb3559a456689894bb3901a4
  | 5, 0 => 0x1761ba503940435268709501761ab40694026344c7095010d09a1c25405d86acd0e501769c3406940436698709501769c3709940447498709500021ab3425004674987095014e1a63a2540538698b09501769c34c71405d86acd095
  | 5, 1 => 0x14e42f3425405d86ad51a5010e0261c25404374907095014e1ba4c41405da715d275014e1ab342540484c6870950176843749940538c98d095014e1ba7099405da72561a501769c34c5940538e98d09501a29427499405c8694d095
  | 5, 2 => 0x1769c35c69405d8698e8e501761a62c39405386bc482501761ba6a99405d9f0d59a50176426343940538a98d09501764a634396ed38698d066010931a1c25404874a4709501961324c39405da725d2c50002ece566900658498d0e5
  | 5, 3 => 0x19eec3566940434a687095014e43a4c21404774987095014e4a6342540434668709501769ce56694062bb0d2955018eec356694062bb4e4a65017643a523940435e68709501521b24c25405da72179a50002ec340692ed386ed31a6
  | 6, 0 => 0x17aed386e93300bb4e1bc7499805d8698d181cc029c8749870960192ed38698d300bb4e1bb7499805da70d61a2ac02ed39298d15601761ba6ca47300a70d31b34258064a70dd2612c029c374d9302601769cf86bcd300bb4e1ad34618000a72131a12a02ed3950dd266
  | 6, 1 => 0x14e94374984b00a70d31a12098065bb0d9261cc02edca50dd2660186ed386e93300bb4e1b04c69805d8705d324cc032dd8698d0e60002ec35e687280a70dd304c25805da70dd241cc02ed386e9303601961ba4c384b00bb729c34c55805d86e930e04c0305d9f0dd266
  | 6, 2 => 0x1761bf74987300bb0d31a1c25805d8698f1a1cc033d39f0d31a601561ba4c384b00cf761a63439805d8698d0e18c029c374d13096014e43a64984b00cf0dd261c25805386e930908c021ba4c386096014e43a4c684b00bb4e9434c698062bb0d31a1cc029c36c98d096
  | 6, 3 => 0x1821ba4c384b00c5769c34c618000bb4e42634a02ed38698d1460176d5386c93300bb0dd261c1d805da71dd260ec02ed386e930160176d538698d300bb4e1a634458000bb4e4a634a02d5386e930960176e4f86c93300cb669c3749980539f0d31a12c033d386e93116
  | 6, 4 => 0x196ec374a47300a70d31a121d80008698d0e12a02ed386bcd09601769c37a981300cf769c35e69805da721d261cc02ed3870531a60182ec34c687300bb0dd263039805db10d31a1cc02ec374c530e601769c374985b00bb4e1ba5855805da725d262ac029c382e93096
  | 6, 5 => 0x10deba4c384b00a70dd261209805d8698d151cc00000bb0d59a401769c374991300cb761c14c39805da70d31a32c02edba70d31a60002ed387013280bb0dd324c2980538698d1812c02dd386e9309601729c874984b00c54e1ba4c09805386f5d260ac02ed9a70d31a6
  | 6, 6 => 0x1761ba4c787300cb4e1b24c25805da71dd2612c02ed390e931a601969c34c684b00cd769c37499805d8698d0e1ac0005386bcd09501769c364981300a94e1ba4c258043749870d12c02ed392e931a601769c34c681300c5761ba4c39805d86e948e12c032dda70d31e6
  | 6, 7 => 0x1761b24c687300a70dd261425800086e948e12a02ed6a70d31a6019e9c34c684b0086e99261c25805386e930910c021ba4c6870960196ec36c987300bb4e1af3439805fbb4e1ba4cc031538698d09601769d18698d300bb4e1ba6899805da721d324cc02ed38ae93026
  | 6, 8 => 0x176e5390e93300c1761ba4c358058a70d31a12c02ed38698d0760196ed38698ab0086e930e12158055a70dd260ec02ed38ce9309600029c774984a80bb4e1a634018067a70dd260ec029c37498480601769c34c685300bb4e1c074998000bb0d49a1ca02ad38698d096
  | 6, 9 => 0x243a4c384a80bb0dd29343980538698d1512c033dda50dd266014e33a4c242b00a70d31a1c25805db90d31a1cc021ba4c44709600029c674984a80bb0deba4c39805c86e930e12c02ec37ce930e60196ed386e53300bb0dd262a398062bb4e1a62ac02ed386e93196
  | 6, 10 => 0x1769c374984300cf767c34c69805386e930c12c02ec38298d0e60196ed38ae93300c94e7c37499805db14e1a62ac0005da70d59a50192ec3749873008705d261c258000a70d9a612b769c37498d007014e1bd4c684b00c54e1ba4c25805da7461ba4cc02ec374e530e6
  | 6, 11 => 0x1761ba4c382b00a70d9263425805386f1d2612c02ec374c130e601761c17498630001761c04c39405c86e992612c02ec374dd30e60176ad38698d300bb3e1ba4c01805daf4e1a634c02ed386fdd2660002ec374907280bb4e1b64c09805386e931e12c032c374d930e6
  | 6, 12 => 0x1769c37498bb00a70d9261215804f86e930e12c030dda70d31a6014e1a634242b00a70dd334c25805da70d49a1cc0335d86e930e601a2ed286e93300a70dd291c258060bb4e1a634c02ec36c98d0e6017694374987300c14e1ba4c258058a70dd2612c021ba6c987096
  | 6, 13 => 0x1761ba4c6c7300bb4e1bd4c69805ca70d31a12c02ec34c6870a601761c074987300017643a4c394068bb4e1a634c02ed386e938260176e538698f300cb769c382998068a70dd2612c02eda86e930e6014e1ba4c544b00bb0dd262239805d9f0d31a1cc02fdd86e930e6
  | 6, 14 => 0x2ed986e930e6014e1ba72984b0086e930e121d80538ee93090ec02ed38698d0d601769c374987b00b94e1b24c258000bb4e1b34ca021ba4c384806
  | 7, 0 => 0xbb4e1ba649873dda70dd263455eedca70dd2612e0305da70dd266bb4e1ba4c687380bb629c37499805d86e9b261cc02ed386c931a6014e1ba64984b00bb721ba6499805386e931a12c032dda70db266bb4e1ba4c242be5bb729c37499c05dab4e1ba4cc02ed386e931e6
  | 7, 1 => 0xcb769cf86e93380bb4e1ba72998000a721d2612a02edca70d9266c9769c374c93380bb4e1ba4c35805db94e1a634c02ed386f5d26601729c374984b65bb4e1ba6c99f2dda70dd2604e0345da70dd26601769c37498ab00bb3e1ba4c39805386e93090ac02ed386e948e6
  | 7, 2 => 0xbb4e1ba6c987380cf761ba4c39805d86e930e18c02ed386d931a6bb729c374c93380bb4e9437499805386e9b2612d76e5386e931a701769c374982b00bb4e1ba60998065bb0dd261cd9eed39f0dd267bb4e1c174987380cb4e1ba6c998064bb4e1ba4cd9eed386e9b267
  | 7, 3 => 0x176cd386e93300a70dd26121d800086e930e12b9f2dda70dd26701769c382e93300c1761ba4c39805da70dd2636c0005da721d265bb4e7c374987380bb6a9c37499805da70dd2622c02ed39f0d31a6014e7c374984b5da70dd26121dc05d86e930e12c033d39f0dd266
  | 7, 4 => 0xcb769c374987380c5769c34c698065bb4e1b24cc032dda70d31a60002ed386bcd280cb4e1ba4c25805d86e930e1ad769cf86e99267bb72cd386e93380bb4e1ba4c09aed39f0dd2634f9eed386e9309701769c34c68c300bb6e9c374998000bb0d31a1cb96ed386e93097
  | 7, 5 => 0xbb6a9cf86e93380bb4e1ba4c1daedca73e1ba4cf769c37498709701769c37498035da70dd263461c05da70d31a12c02ed386e930a60002ec374a47280ab4e1ba4c258067bb4e1a634c02ec374c930e6019e9c374984b00bb0dd263439aedca70dd364cfa32dda70dd267
  | 7, 6 => 0xcf769c374c93380bb4e1a63455aed386e931a12e02ed38698d0e6cf769c37498d380a70dd261c25805db90dd261cd82ed386e930e7cf769c374e53380014e1a634256edba70dd364cf96ed386e99267cb769c37498d380bb4e1ba4c61805db14e1a634c02ed386e98a66
  | 7, 7 => 0xbb4e1ba4c318067bb3e1ba4cc02ec382e930e6018aed386e93365bb4e9437499c05386f5d2612d769c374c93097
  | 8, 0 => 0xcf769c37499b2dda70dd26601761ba4c396ed39f0dd266bb4e1ba6c99aedca70dd266bb4e1ba6499aed386e931a6bb4e1ba4c39805da70d31a5014e1ba4c256ed386e93096
  | 9, 0 => 0x5da70dd265
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaa0a0aaaaa0000aaaa0000aaaa0000aaaa000000000000a0a00000a0a000000a0a0a0a0a0a00000a0a00000a0a00000000aaaaaaaa00000000aaaaa0a000000000aaaa000000000000a0a0aaaa00000000a0a0a0a000000000a0a00000000000000a0aaaaa000000000a0a0a0a000000000a0a0000000000000000aaaa
  | 1 => 0x2000aa002000aa000a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0a0a0aa0a00a0aa0a00a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a0a0a000000000a0a0000aaaa00000a0a00000a0a0a0a0a0a00000a0a00000a0a00000000000000aa00aa00aa00aa002000aa002000aa0000aaaaaaaaaaaa0000aaaaaaaa0000
  | 2 => 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a00008a8a8a8a888888888a8a88888a8a88888a8a00008a8a00008a8a0000000000008888aaaa8888aaaa8888aaaa8080a0a0888888888a8a8a8a888888888888888888880000888800008080a0a08080a0a08080808080808080800000008000000022222222222222222020aaaa2020aaaa
  | 3 => 0xa0a0aaaa0000aaaaa0a0aaaa00000000a0a0a0a0aaaaaaaaa0a0a0a0aaaaa0a0a0a0a0a0a0a0aaaaa0a0a0a0a0a0a0a0a0a0a0a0a0a00000a0a0a0a00a0a0a0aa0a0a0a00000a0a0a0a0a0a000000000a0a00a0aa0a00a0aa0a00000aaaa0000a0a00000a0a0a0a0a0a00000a0a00000a0a0000000000000a0000000a0000000
  | 4 => 0xaaaa000000000000aa8aaa00aa8aaa00aa8aaa00aa00aa00aa8aaa008a8a0000aa8aaa0000000000aa0aaaaaaa0aaaaaaa0aaa00aa0aaa00aa00aa00aaaaaaaaaa00aa00aaaaaa00aa00aa00aaa0aaa0aa00aa00aa0aaa0aaa00aa00aa00aaaaaa00aa00aa00aa00aa00aa0000000000a0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0
  | 5 => 0xaaaaaaaa0000a0a0aaaaaaaa00000a0aaaaaaaaa00000000aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000aaaaa0a0a0a0a0a0aaaaa0a000000000aaaa0a0aaaaa0a0aaaaa0a0aaaaa0000aaaa0a0a00000000aaaa0000aaaaaaaaaaaa0000aaaaa0a0aaaa0000aaaa0000aaaa0000a0a00000aaaa00000a0a0000aaaa00000000aaaa
  | 6 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaa0000aaaaaaaaa0a0aaaaaaaaaaaaa0a0a0a0aaaaaaaaa0a00000aaaaaaaa8a8a0000aaaaaaaa0a0a0a0aaaaaaaaa0a0a0000aaaaaaaa0000aaaa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfff5ffeffd93f3fff7debfdffbdff79de9352e67f182e32f65989d4efa0ed70ca8002e449082c12c21009c4a900c8704c1352863f18223076498050c6a0656083ec0d78c0c11d0f89346bad391d9a195280006040000c028010098429008810457ffd1ab6f553ad3defe63b56bd378db57ffd1ab6f553ad3defe63b56bd378db16cad1880e5518d09a6662b101d128d3413f002363442a034cb841246a02584a413f002363442a034cb841246a02584a000a000002440800082040200000084257f5d1ab6d1132d3d6de23956bd3709916c0d1880c1110d09246229101d1209116c0d1880c1110d09246229101d120914135002361002203449801046a025008
  | 1 => 0x17002342402801402800044800504afff5ffeffd93f3fff7debfdffbdff79dbec0ffcc9c93d1fcb346bedb91dda795d7f5f9ebfd9333d7f6de279d6bd776997fffd7af6f55fafbdffefbf7fbdbf9df3ec0d78c0c11d0f89346bad391d9a1953ec0d78c0c11d0f89346bad391d9a195280006040000c028010098429008810416cad1880e5518d09a6662b101d128d316c0d1880c1110d09246229101d1209116c0d1880c1110d09246229101d1209100000000000000000000000000000000ff28ae54bdaed73e3f97fd7bb6be8f35e9282e54b1aec72e2d91dd6ab62e8f24ffffffefffd7fbfffffefffffbdfffdfbecaffcc9ed7d9fcbb66fefb91ddafd7
  | 2 => 0x3ef1dfcfbc11f1faf746bbd3d3dfe59d3ec0dfcc9c11d1f8b346bad391dda5953871cf4fb801f16a67069b43d30ee59d1ef1ddcfbc1171f2f6462bd353d7e59916c0d1880c1110d09246229101d1209100000000000000000000000000000000f975ef6ff983f36f679e9f4ffb0ef79de9352e67f182e32f65989d4efa0ed70c1ef1ddcfbc1171f2f6462bd353d7e5991871cd4fb801716266060b435306e5991040c108080110400206020101002091c1352863f18223076498050c6a06560800310843b0002102640001004206440800000000000000000000000000000000e78e32b047fe8e9d99f9f4bcacf91a66e93f2e77f3eeef2f6db9dd6efe2edf6e
  | 3 => 0xe9352e77f1aae72f65999d4efe2ed72ca8002e5490aac52c21019c4a942c8724d7fff9fbffff3fd7feff67bd6ff77efbd7fff9fbffff3fd7feff67bd6ff77efbc13f2873f3ee2f076cb9452c6e265e6ac13f2873f3ee2f076cb9452c6e265e6a800a285092ee0d042821442804240e6296c0f9d89cbb15d4b247269905f526b1c1352873f1aa27076499050c6e2656288000285090aa05042001040804240620280a0614026ccc280921d8629428896616cad1980e7d1cd09a6762b105f128f3413f0033636c2e034cb941246e22586a000a0010026c0c0008214020042008620000001000280400000100000420002000020000024008000020000000000042
  | 4 => 0x1000280400000100000420002016d7d1ab4e5138d1d26e229549d170db00d751ab425128c1c0680284494170ca16c0d1880c1110d09246229101d1209100000000000000000000000000000000fff7ffefffd3fbfff7febfdffbdff7df16d7d1ab4e5138d1d26e229549d170db57ffd1ab6f553ad3defe63b56bd378db16dfd1ab4e5538d1da6e62b549d178db41ff51ab63552ac3ccf843a46b4378ca16d7d1ab4e5138d1d26e229549d170db41f751ab63512ac3c4f803846b4370ca00d751ab425128c1c0680284494170ca00000000000000000000000000000000e93f2e77f3eeef2f6db9dd6efe2edf6ee93f2e77f3eeef2f6db9dd6efe2edf6e
  | 5 => 0xe9352e77f1aae72f65999d4efe2ed72ca8002e5490aac52c21019c4a942c8724a8002e5490aac52c21019c4a942c8724d7fff9fbffff3fd7feff67bd6ff77efb96caf9d89eff1dd4ba6766b905f52ef3c13f2873f3ee2f076cb9452c6e265e6a8000285090aa050420010408042406203ecad79c0e7ddcf89b67faf395f9a9f73ecad79c0e7ddcf89b67faf395f9a9f7280006140028c428010198429428812457ffd1bb6f7d3ed3deff63b56ff378fb57ffd1bb6f7d3ed3deff63b56ff378fb16cad1980e7d1cd09a6762b105f128f3000a0010026c0c00082140200420086216c0d1980c3914d09247229105f120b14135003361282603449901046e225028
  | 6 => 0xffffffffffffffffffffffffffffffffbecaffdc9effddfcbb67fefb95fdaff7e93f2e77f3eeef2f6db9dd6efe2edf6ee93f2e77f3eeef2f6db9dd6efe2edf6ea80a2e5492eecd2c2921dc6a942c8f66bec0ffdc9cbbd5fcb347bedb95fda7b5bec0ffdc9cbbd5fcb347bedb95fda7b5bec0ffdc9cbbd5fcb347bedb95fda7b5e9352e77f1aae72f65999d4efe2ed72c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7ffe2ae55af3b904808809fbccd200007ffe2ae55af3b904808809fbccd2000000000ac04a21a904808808000cd20000000002804800090480080800045200007ffe286512f3b000008001fbc88000007ffe286512f3b000008001fbc88000407ffe213731d21082184111fbc228584000000112210000821841100002285840000001122100008218411000022858407ffe213731d21082184111fbc228584000000112210000821841100002285840000001122100008218411000022858007ffe202510d21000000001fbc00000007ffe202510d21000000001fbc0000000000000000000000000000000000000007ffe202510d21000000001fbc00000
  | 1 => 0x2112422ae15a71bd04c0882c496cd202027ffffeeddefff91582b8c9ffddd385027ffffeeddefff91582b8c9ffddd385020001d688cc0c49158238c804155385427ffffd7fb7fff0931af1d1ffdba9dd027ffffc6d96fff01102b0c1ffd98185020001dc48862de01102b0c004198185020001dc48862de01102b0c004198185420001d51aa50c40931a71d0041329dd027ffff42d94de50110230c1ffd10185020001d408840c40110230c004110185020001d408840c40110230c004110185046dbcc51ea5864209142413b6920d35006dbc000400820000000001b2800000407ffe2bf77bf3b98698c919fbcefa584000000bd26b21a98698c918000efa58
  | 2 => 0xdefffffd7fb7fff3ff3fffdbffdfedfdde8001dd5aa72de3ff3fffda041fedfddec109fd7eb7ffe3ff3fffdb571fedfddec109fd3eb5ff43ff3fffdb5717edfdde8001d51aa50c42fb3f77d204132dfd9e8001d408840c42792736c2041105a5defffe6bf77bf7fbefbfefdbfbcefff9de80004bd26b25ebefbfefda000efff9defffe693731f753ef3fefdbfbc6edf9dec108693631f743ef3fefdb5306edf9de80004112210442eb3f67d200022df9dc8000039269000beebd4f1a00067e78dc80000112210003ee3d4f1a00066c78d880000000000000e229430000002048213ef796c9ce08bc10c01024acf91206217ffe2ae55af3bd04c0882dfbecd202
  | 3 => 0xbdfffe2ae55af3bf6ce58e2ffbecd622bd80000ac04a21af6ce58e2e002cd622fdfffe23b779d21feefd4f3ffbe67e7afd8000039269000feefd4f3e00267e7afdfffe23b779d21feefd4f3ffbe67e7afd8000039269000feefd4f3e00267e7afd8000039269000feefd4f3e00267e7abdfffe22a558d21f6ce50e2ffbe45622bd8000028048000f6ce50e2e00245622bd8000028048000f6ce50e2e00245622fdfffe297733f3b6ea7dc737fbeaac7afd80000112210006ea7d473600222c7afd80000112210006ea7d473600222c7afd80000112210006ea7d473600222c7abd800000000000066865062600200422f980000000000004e26943240020204a
  | 4 => 0xbf8001d408840c46796736e6043105a7ff9243fffbff7dfffffffffe4d7fffffff9243fee9de7dffffefffee4d7df7efff8001dfdaef2deffffffffe043fffffbf8001dec8ce2def7de7beee043dd7a7fbfffffeeddefffdf7ebfbedfffdf3cffb9243fee9de7dfdf7ebfbec4d7df3cffbffff3bf77bfbbdf6fbdbfdfbeffadafb92433bf37b79bdf6fbdbfc496ffadafb92433bf37b79bdf6fbdbfc496ffadafbffff3ae55afbbdf6ebdbedfbedf2cafbffff3ae55afbbdf6ebdbedfbedf2cafb92433ae15a79bdf6ebdbec496df2cabb80011ac04a29ad74e39aec002dd282fdfffe2bf77bf3bfeefdcf3ffbeefe7afd80000bd26b21afeefdcf3e002efe7a
  | 5 => 0xbf8001dec8ce2def7de7beee043dd7a7bffffffeeddeffff7de7beeffffdd7a7bf8001dec8ce2def7de7beee043dd7a7ff8001d79aed0c4fffff7ffe04377fffff8001d79aed0c4fffff7ffe04377fffff8001d79aed0c4fffff7ffe04377fffbf8001d688cc0c4f7de73eee043557a7fffffffd7fb7fff6fb7ff7f7fffbadffff8001dd5aa72de6fb7ff7f6043badffbf8001dc48862de67967b6e6043985a7fffffff53fb5de56fb7f77f7fff32dffff8001d51aa50c46fb7f77f604332dffff8001d51aa50c46fb7f77f604332dffff8001d51aa50c46fb7f77f604332dffbf8001d408840c46796736e6043105a7bffffff42d94de56796736e7fff105a7
  | 6 => 0xff8001dfdaef2deffffffffe043fffffff8001dfdaef2deffffffffe043fffffffffffffffffffffffffffffffffffffff8001dfdaef2deffffffffe043fffffff8001dfdaef2deffffffffe043fffffff8001dfdaef2deffffffffe043fffffbffffffeeddeffff7de7beeffffdd7a7bf8001dec8ce2def7de7beee043dd7a7bffffffeeddeffff7de7beeffffdd7a7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x408000000018420000000c20a000000610400000030808000000840800000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x708180000038408000001c202000000e1000000006881000000344000000018204000000c1000000005082800000284100000014206000000a10200000050800000002440800000122000000008102
  | 2 => 0x460810000023040000000a22020000050101000002688280000134410000009a202000004c10400000260808000012441000000922060000048104000000908080000038420000001c20a000000e104
  | 3 => 0xc2890080006134810000309a402000184c2040000c2490200006120810000101a400000080c20000004049000000202080000001a220200000d0101000004688200000234408000011a200000008c104
  | 4 => 0x14269020000a1308100005092408000284820400014069010000a0348000005018400000280920000014041000000a01881000050044040002802200000120410000006240804000311a408000188c204
  | 5 => 0x1c061000000e0288100007014404000380a2000001c049000000e020800000700c40800038062010001c011010000e008800000681840000034092000001a041000000c024800000511a408000288c204
  | 6 => 0x220310200010234800000801c404000400e20000020051000000e240804000711a408000388c2040001c269020000e130810000709840200038492040001c241020000e034808000701a400000380c201
  | 7 => 0x24269020001213081000090924080004848204000240710080012034808000901a400000480c200000240490000012020800000900c402000448c2020002246100000110388000008814408000440a200
  | 8 => 0x9a2410200049120810000b1a240200058d02010002c2890080016140804000b09a402000584c2010002a07100800150188040009120402000488d20400024469000001223081000091184000004851201
  | 9 => 0xaa0910080055038804002a1a24020015012201000a807100800512308100028898402001440e204000a207101000510388000028814408001408d204000a0071020005002881000268984080013449204
  | 10 => 0x1200690000090018810004800840000240022000011a461020008d230800004689a408002340e2000011a051000008d008800004609a408002300e20000118051000008c024800004600440000154d0201
  | 11 => 0x1a004100000d0018810006800440000254122010012828900800911348100048898408002440e204001220710000091030800004880c4080024402200001202890080090134810004801c408002400e200
  | 12 => 0x1a224902000d11208100068824402003440a204001a205100000d102480000688104000034406204001a201101000d100880000680924080034048204001a007100800d002881000680144000034009200
  | 13 => 0xa1220718000115134804008a898402004540e2010022a0310080114134804008a098402004500e201002280510080114018804006a8a04020035412201001aa03100800d4144804006a0244020035006201
  | 14 => 0xb090269820580d130c082c0481c600153400a3000a9a00318205490038c002a0909a608150284d3040a814071820540a038c002a0501a60015028063040a8140118005406038c102a03014608143440a300
  | 15 => 0x2a81c049801540e018c10aa07004600550284d3042a122071821508d134c10a8088146081a144903010c81c091808640e018c043203024602190180e3010b1a2241820588d008c002c26890608161340a304
  | 16 => 0x4a0240618025011018c11280309a608940080e3004a0040698016514038c04b06a824602580540e3012a9a00518215490038c00aa48004600550484d3042a8240698015410038c00aa07014608550380a300
  | 17 => 0x6a8a00518235448028c11aa2400c608d4244063046a0242418235006028c11326a02460299350063014c8a809180a6412038c05320900c602950400e3004a818071802540c008c012868804600941348d304
  | 18 => 0x2b207008603590180c3018c01407180c600a018c062a0501860114038063048a0140118045002024c01b00a80c602d80100e301
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 105 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 105 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 105 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 105 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 105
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
  | 3 => 2
  | 4 => 16
  | 5 => 363
  | 6 => 1301
  | 7 => 387
  | 8 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x7c1b7a4b282a6851
  | 4, 0 => 0xebe6d076d0af2850c63391fdb91c9f84b6c5331db6b6ebad78ff5c7a761fea985e7b58eb5a21eb7d520d63fc3cc0ced0250390a50fa1f9d00a0e44180852d60e
  | 5, 0 => 0x2b3358c82a51e0df2a46437929ac09ee29689fad28ef4ea9280be89c27b40994276824e2263853b225f87371250a8ff82049681a1fe8461d1f857a611e9bfee71ce596251aaafafe1aa50b6d1a42917919f9ab3a196a6b121900a92018b060c217cfd7d7177ff05b17554dbe16ba44e9167ccd75163ccb5a15f2b0c615e4239515e3352515850cc714f05be0146513a9142c058d135037fa12b7e8b91215cd551189c7b7100007670f3afc800ef6ca8c0e9d29820cfe815b0ca0512e0c56f5860ba699f90b3eea1e08de3b950852d60e07afd5ab0575b31d0501d59604bda6ad04af5f3d02648a6a01ea891c016c7d05012bd5670128a07600e1efa60010adb0
  | 5, 1 => 0x5d9f2ad25d8852aa5d4e693d5d37f8af5cce78e45cb3f5505acfa4d35a3e917a59e898e8599f346c58c745f857b8bf16575ab909570b109756c67fc35599ecf35529d61c535f51a850ab1a105043e7ed4faf44a44fa4da474f56944d4f3543564e7639974dee801b4d7d671c4c9a0fca4bda52a648bc3f3e45ec5a6344c3b1bb435c13d74346e5054306ca91430133b73f41289b3f29abae3ef1ac0a3ea7c6493e7fef583e0c5e6b3e0625973dd684533ce9ae223ae7bb2d3acaa7223967b9e438fdac53379310f036d6ee7736c51bc8366776cc35dcff533324613e329c8fac31e31b97315d789c2e9fb0e72e57105c2d8ec9352cab95622c7531722bc559c7
  | 5, 2 => 0x85865d9585657373837b4522836778518330652783292d2d830fcc4582d14b8b80c70a5a80178a488005c2387ffb38047faf86f27f332b377f2dab897f1120687e8e7d177d9483107d4b7f067ce9eb337c42edc07bbe1cda7ba1ca967b9123ca7b60272b7b5031967ad9bdc97ad43e1b7aaf84c57a350fa978e45fd978c114c57822b3d37706b9bd76aeb7a075ce049d7560110b7467a7577426961e737cbcad731e002972fc043572554a3272027eba718c6dc56fbe09d06fae0d466e8fcdab6d3e0e216c7037ea6b0e92ba6a716c0568c6f49b68704fd7685797c367e0f30266b5254c646d872d63cbab5062fe47aa62078a2e5f6468f35e605c4a5dfb1d2e
  | 5, 3 => 0xb27fb204b0365bb3afb36665af3dc7feaf15f10daef290e5ae9c274cae264496ae05fd32adc60081ac73cc7bac5bb6baabc65d9aaa40392eaa3f902ca9ac8fc4a96c9313a963a985a92e2c45a8af383fa8230cc1a81a5f0da621d6b1a5eaef61a5e6cbc0a5037950a01a613fa005d78c9f6dad4e9f6a05b29e3f49fa9e0785739d43d8869c412f8e9b1098449a9bc4fd9a79cbf39a21fb3c99e5dc8c99a58a57992a54a898c74366984839e0946d008793f6947493a4b9299344f524926756589130875c8ff97fa68fb086138eb953db8d751b478cd719ee8c5a740b8bf03cdf8b226a398a6ed17789221fbe87bfb1da876939b38747950c86e2f5cc86156409
  | 5, 4 => 0xdc1abd99dc08eaeadbb52fafdb6ef1f5dac12e62d9fa6ba8d922d3f1d86d2473d85f177ad82cda23d821b821d72a853dd5c3fd3ad5a0fe3ad55814add50b9ff9d4b3f3edd4924f46d405aa0cd2d9692cd130f3e9d0b2328bcfd54267cf473b59ce01eff1cde71568cdcdfa64cd765cb6cd624482cc7865c3cc53ac6dcbe69df6ca810d1dca353621c7fa3effc7afdc7ac6f7d00ac6e14b53c60bceffc2e29185c1ac1052c1306479c0eadedac0d9e9a2c068ba63c0476a5fc01c85c4be1368d1bdf42fe4bcf677a3bceae874bbdf2fbdbb266848bb1155a9b95240f3b89d0a35b71e07dfb686eb68b5bb0a11b56271bcb48fc921b48f8ae4b3e11b2db3abb1d6
  | 5, 5 => 0xffca6c3efdf9cbf6fb11dcf6f91117d4f8a1a029f7e107fdf7da4e22f6eca12af5fb7528f573ccdff5636d25f533c63ef31f8a13f1a6f1d0f15d0c0ff111d4f6f09eef0fef247ecceee8002eebf628e0eb4d7056eb49b1ffeace7c50eacb115eea8e92c0e9a88fc5e98c343de97a618ee92f2a75e8314443e6f04491e548e0d1e507d908e31a5375e2fb3afae2ebd1cfe18cbdb8e01e1d51de7b4196dced82d0dcc691e1dcbb090edc413f4d
  | 6, 0 => 0xb6672ce0b5305160b281b250ad251220ad1ac940acf711c0a74e7ed0a63b0730a618eb00a57e2d30a3e3c660a2dd8890a1d22d70a1983100a0bd19b09f6139f09d2b51209b7edb4097b8560094007820922086908bfcee108be763c08bca936089421d2082b131007f085a807e55ee8077b7de9074f5b2c072e1bcf06bba1080697e704065543ae062da4e3058574d6053e38e205140e3204fb4809048ef87c047a0984040a921b03d1a5a203ce97cf03bffa3803b3fd23038f5c6c033a3362032a18eb031af4d2028edb4c0287fe740285782e0266ae7002073551015ad97701383cda010d80e800e1cd8e00c00cf800b71e620095226e008f2da300209c16
  | 6, 1 => 0x160b688515e2c4a615c926f4159c156c1563100e1520785714fe54c414f05be014bba2501490a81f147ab70013f8d96e13f5a89613ade295135037fa1344ddcf12fc6f0312d1769c12cfc28312b368bb129a6666128dcdf81279ca901251b7ed1240b43112209ca511eb802811d45eb111c98434117153ad11325d0410f789ec10c530a810a4e756101850140ff968510fd928f90fbfe03c0f9f6c000f8188930f3a9f9d0f39f0240f0327870ef6ca8c0ece555b0e97a9d40e925c3e0e4409420e011d3e0df9bdf80dd9ac3a0dd4f2ce0db24ff00d9974f00d6724f30d5d91aa0ced8f400cb57d510c70fd890c5795960c1eb02c0bc804d10bb1c56c0bacec0b
  | 6, 2 => 0x206719e31ffb1ad41fe80ab81fe155ef1fd9542f1f8870821f7d17881f6261e91f5e0c901f035fa31ed342371ea94faf1e4eabe41d855ffe1d2afb3a1d258c5b1ce342d91c9c76ec1c6979181c5781ee1c4118391c22ad2b1c00563f1bfa63811bb6cfa71b08f47b1af267f61a8c68841a5621a91a5454b31a3c32141a34e58a19df927e19b94aff198c08ec194517dc193db9c9193028e4191407ed18d3f07318cf728118cf59a918c72c1118c006fd18a6a3fb189a3e2c1843097e17c95d6e17c93fbd17c0424b179ef3c817561f481755dc7116fc2a5e16e73b6616d337fe16b19357169c74be169a219f16573483162fece0162b655e1624ee1d160df0ec
  | 6, 3 => 0x2dc6d9272db9ab7a2d249eb42cf87a022cea556f2cadd6d12c9098c12c8346812c477b7a2c43c44e2c097cc02b22c5c42aea06ed2ae72ba42ab83a402aaf6cff2a96366e2a911aef29a1cf9b29273fe1291ba624290f88a228e09e23289452f3289350ed285937a827d384a027c14e9727a7e4fa27711c5d275e099e275344ff271b478126a2beec2674130d265b8c31263cc9002627e25e26052bc825f0f1a825a5ba8f25a445f12533a0bd24adc6e02433fd1f241dc0e72390b62123487b9e232cafa52310d627230eb774228114f5224ff8472249517e2230f836221179d522021ec321b40cf021902bfa214c4d2120ff8e2020e0e3a4209a85a7206b6c93
  | 6, 4 => 0x3aba4fd93a7fa9423a3f1e5f3a34f7cc3a29b1aa3a289cfb3a284f663a164356397a506e397784ce395b65c3394bb93c393e70a7392b1f6b38fdcff538fb4247380e63f4380287ed37bbbc0037a39f50378f0bb0377af61e375c4424374c6ed13732d55836b09239369fbb41363519293605be4b35fcc23c35ededd435caae4c35b7197f354dc23a34cd734c34a46287348f738f3441660734334d01340a31cd33fecd9133c8ac4633b4f6863355c02f3341600f33359e4232c65e3532bee1a3326d1ca4324517e231df050231b26ab3314653173132a758306d39932fb969962f3318fe2f242d1d2f1c09492ed7ab992ea415412ea092cd2e62c0ed2e17824a
  | 6, 5 => 0x46203bde45d97b8d45d3413445be6b8945597773454f91e34526362644eec07a44def417443229484409d1fd43eb01d743da4c7d4383ef6e437dc7f84357a2e9434b197843411736432c39ce4312c0fb430f494642d9e4d542c74d754271ad5b423b6b85422ff1c141f02af141e9b04f41d2283041a26acf4179fed14139f047413436c74128a10e4078f01d403361ad402904fe3ff3f01a3fd8bbda3fcd0bf43fc14d923f9194693f41289b3ed3578b3ea7c6493e92336f3e6cbc1e3df6fecd3d96bd833d9042e13d9025f43d82dd5f3d6bef483ce6a8cb3c46408e3c31467a3c2c62613c2bc6513bdb4ae43b8c42c63b305be53b10cbf23aeefc0a3ae7bb2d
  | 6, 6 => 0x53f13c0153e22b8453afe71153a90bc85395d2f0538a589853361d505292c1de524653f1523ad13d51d9b2b6518d807b51160e9d510ab47250fc341650928200507195ed5065d23b50634d534f85b9324f4a24a84f08d6224ec487ba4e01d89c4dc5de0a4d5e2e2f4d59b8ab4cf92bc74c863cc44c6300254c4d1c9a4c3914924c18287f4c01612a4bce6e714b97dc574b881b2c4b54a4b04b4a27d54b414c7a4b2cfb964af0fa434ac5c2434abed4104ab7bb0a4a801b024a7b53f44a4bf88249b873ac4952a1ec4937535f48ff340548e23e1648b72b154833b9eb482ccf5647d7356647b0950347a28b954775010346fb374246daf05e463748c0462b959e
  | 6, 7 => 0x607d8f895f9d079f5f636a9a5f363a625ee9a0d95ee143285ea39e4d5e605c4a5e29d48c5dec47325de4f3b95d8491d75d54c1165d12200c5cf72cbe5cbd7e855c8a61305c8559d75c7678ca5c75d43c5c7398c45c61d58a5bfed68f5bfc0a7b5b9a3b475b5c155c5b11bf645af0d1dd5ae670225ae42f2a5acfa4d35a87d5ba5a84c6b25a778cdc593e4ae4589dbf505833d61a581d0b5c581c66ce57a29d0d5740cdd95729ea1f5702a7ee56d7152756d43ef156cfd55056b2142a56a220ed567d9fa356588a2f564b499e5633202456105cbe55fff9fe55dec06e55d3795055cd26a6558a618a556421e05559af8f553894015490ee43544d5c69540f9cb1
  | 6, 8 => 0x6ec459af6e67fa026e2c5c266d80abe66d6a51416d06e2256cd6b8946cccdbe96cc9922e6c9077226c65878a6c5312286bdd58ed6b68338a6b5dbdd66b3bc1e26ae93f846ada4b7a6ab785e76a8d07136a8a3d3e6a6081b96a2b2cad69e7ef6e69a9dd5b6972891068d81d7368a052066889ecea6817b782680a94a667e9038067d414886786ec4e67384317672b70bb665e1879661bf51c65e5075765d722b86567941c65639439652dfb85652d2b2e6523d5df64e11e2464a096ab649812196446e49863edb90163dc972563a496c8637eb6d0637aa71a6306a7ed628ab0a4620fafe861e4941861c287ae6184de78614393a860f2864860dec74560bae582
  | 6, 9 => 0x7d3010037d07a8277d07626d7d06ff3e7ced974b7c9eed537c8d98ac7c580a127c32d29b7c24f1c27c0523a17be327ad7b55a34d7aba662e7aa408f27aa1d3507a82afae79c2e36178f6328878e45fd978e2ce1878d93f167804f5027800274f77e0f0a877d2c15776ecb75d76a5bef5767fbbf17611424875f2144b75d43a97759778877583f73f758192a3751a608074e7743074c0612b745eea777444d7d373d1aec473c01aa073a6466b739201a47301602772879666726bb3e771e0e59f71b7d4da7177cf4371671bde7160da85713e0b19712c982a70d4e3da70d05fb9709568f8707d48c17062664f6f2dc0d96f2d515f6f1b76196ee3aaac6ecf2c25
  | 6, 10 => 0x8b20eba38b1f8f4e8b1e78168b0182278a7226e48a4d4de18a477efa8a3163058a0fe77a8990f9728989c93a8976808b89578039894f4cc0894df1cf893e548f88d6fd00889ff0fa8887a02a885d9a28880b9e7487ec20fd87e3d0678795c70b875b412787519040873431ff8718788f86fd2a0286c77e3586a16a3a865f28a986488a2f8613f19085f9908e8591b59f8544ad6a8525351f85210dfa84faf4278422abf483cf72d683cddd7383c9dbdb83593458831568868301d3b982a4caba8289885e81a641d28110f01b80d51fe980c70a5a803783fe8022bb997ff5c8647fbccf0a7fa8f1d87eddb5547eb4b9d97e65849f7e10da8b7d8f9a177d85e3a4
  | 6, 11 => 0x978df74a978aff2f97693c7b975a83f39757d812974f5d339711356e96e8933f96d0bd4b969b2d7d96980ab79655b48d962f16b996259f5395fe88fa95e5c58a95e13ded95a259f295932cc9957e95b994fb4f3d94f128aa9479150e9475c98e9421074793de7d5393a94191939a8d14934692779329f88392ccc8b692b0ae559256c4e692145ab191ce88b59181f4e1917ce382917a036991548767905217748fd6843f8f83a7558f4fd4238ef1d7918eed25098e8ad0738e735b488e20a53b8e16b9e68df0a1378dea66e08de4dcf18dde97778dcfedf98dab76728d79448e8d6f56ff8d002ab38cff7acd8cd065338cbb14628c8be2d58bdceda98b2a39e7
  | 6, 12 => 0xa4c97db2a4b38a28a4a1f5e8a482ac12a441f2dfa41f631ca3f258b0a3d761c4a3cb9ff7a37cdf3ca3581420a3296adca2bbadc4a2b54ab6a271ad70a24c4573a239c0cea15a56eba1033b48a0e08d2aa0cc7e90a0b8091ba0a76870a09cc880a03e3f5aa02a19cfa024aa2f9fa3d5e89f7405279f4327449e4fad2f9e43662c9ddd3c3a9db6bd8e9d9929639ceb7d5c9cea2b5f9ce612369cdb635d9ca40ac39c62fbb89c33ade69bc0f3d19bb9e4259b4e3bf59b4200ad9aec3c7f9a9acc399a8355289a3ad1ac99fc39a699ec9a3799e1518999902a72994a961898d86a6498bc182098ac46c5989ce3b49826a78198098e4a97f40b5397ee8ba597b48872
  | 6, 13 => 0xb40029b0b3c8c688b3865fefb2d5e1dcb2d16d3ab2b4ad09b2b3e5e8b2b26547b2b24e56b2aa4443b29c8cd2b13aba2ab0ef5102afa55dd2af66d8c3af524468aef0fac6aed0ae37ae83d6a4ae65d78badb8aa2fad75d8a2ad25b07aacfc0ee1ac962a6dac7933beac49cbafab93a24aab8ffba8aaf76184aac6ec74aa8f68d1aa5c6641aa3b6521aa0c6a1da9e07cb6a973cbd7a955041ea92bb8b8a8f8a35ca8d4695da89889a2a88d5591a8714fa6a83a7482a8250d65a81a5f0da810a246a7fcb1d7a7ac4850a7a07966a782e816a74693eea726afa5a71ec487a68ccb3ea6067309a5eb8fc6a5b3c459a5a6c9a5a571c605a5532c99a539fa98a4fc75d3
  | 6, 14 => 0xbfff304bbfd083cebf4ff58bbf2367e1bf192eb2beab94bfbe5540a9be1bb894bde8923cbddd60ebbdc10ea7bdbac8b9bd966f8dbd6ec87bbd35d1b5bd2a2db3bd16d476bd01e57ebcf901dabcf3822cbcf1490ebce40b3dbc936cb7bc799bffbc6a417cbc5453babc30cb26bbf93950bbf127a7bbd74e2fbb975fb2bb775de6bb771660bb496798bb10b3ddbae1f47dbaaeef2dba996599ba644779ba0c1f2eb9ef1e93b925fdceb9160839b8c8be0cb869df95b826b21fb7c18392b7848353b752f2fab732a9a8b70d4726b70bbbc4b706b841b7002a16b686eb68b62b4656b5e8b678b5c7b276b584c22fb57b166fb55aeff3b533bdbab499be7bb4748e43
  | 6, 15 => 0xcaba617cca7e8583ca159d76c9ff6c1bc9a2c44cc8b02d0bc8951db6c88bf94cc834a81ac7fa33aac7d5be1dc7b37101c79df5efc78c013cc789ac5dc778623fc76a0548c74f9fddc745ede5c7447930c7230469c71a3838c710f926c7090d52c706f05dc6a08ad0c686e09dc602b4d0c5fa2395c5e91fecc5d17517c5b8d128c566c087c54fa938c54313bec52f1056c51766e3c4f5f9f7c4e35e1ec4cc09e4c4b7c085c4a8cc6fc3d9c833c39502d4c35bfc82c35a2d1cc35162e8c31ef4d1c31bf6ebc30a840dc305022dc301194ac2fa3655c2e232c1c2dc55a6c2bfbe7ac2aeae17c2588c57c17039d7c170185bc10ad4dac0fbb0c1c07353cdc01bbae7
  | 6, 16 => 0xd7d63ec9d7c19e03d7b270dad79a06eed75aa1b4d71e75b8d71a934ed7106cbbd6f4c3dcd6e0e4f7d6aa1a9bd67afa1bd5c6d39cd5b757bfd5a72695d586f413d57a5f15d4fe9744d45de15ad40192e7d3f96eebd3bc3b97d3ab7d0ad39f33b5d331b349d2ededb9d2886d46d27cbf46d23eebb1d2135256d1d9b1fbd16d662ed0bcb3e4d096e1a7d042ea23d00fe548cffddb88cfd7155acfb50233cf9d5ff8cf945f58cf1f6ec4cef65dffce35a74cce352c87ce25cb72ce17ee17cdbe3a41cdb9e4e8cda94b49cd765cb6cce3e376cc73182dcc6c91f2cc634676cc44d66fcbe97cb5cbda79e7cbba6829cb7c71d7cb76c44acb6e90d1cb5b94c5caf84f44
  | 6, 17 => 0xe506edb0e4d5638be490f181e47f9451e434d734e3cd7151e37182eae3261c89e319e55ce3145cace2f456e3e2eb4be7e2c94ff3e2a01b9be2646085e243ee40e2025677e1a70d27e188c019e172efd1e13d68b4dfcfd086dfc8bd09df94c8dfdf890499df4ef348deed2414dee16081dee04a0fdeccaf1bdeb422f3de53a64fde16ad9bde0052f6ddf1f336dde037e2dd9ce3dadd61b7e9dd2fdc55dcce618fdc47bd09dc0dc287dc05209ddc00959adbca4cb9dbb1e6b1db35211adb2f972bdb12b11adb099bdedafe16a1dae0e04ddaa13a00da5a1518da0386cbd9f98489d9e3620bd97fbac8d907d750d8cd46abd8a0965bd874f89ed860a2dcd8035051
  | 6, 18 => 0xf0dc38dbf0626f1af04da160f04588a7efc8d07aef96ffadef6fd42eef44f48beedef1bbeecac21eee4b4173ee3ad97aee02c355edddad33edcc8015ed88f994ed74d409ecc8d450ecb8d025ecb86788ec96043dec3f0664ec3ab9c3ec2bae2eebeba502ebdbf8f8ebcbd3d5eb930fe8eb8bd724eb1e4617ea7c920cea39a31eea10c9f7e9f1d405e9a88fc5e992b34de978cfcde91e1b9fe8725af7e863bd7be80ad3d7e8060fd1e7a79194e79dd465e79a548de7910a16e7828b8ae744b955e722bd61e6fc6213e6e8c1c3e6bfb6f6e693e86ae6750ee2e6296d79e623249ee613292ce5cc5d3fe5b06235e5a0c7e4e582a4fbe53945dfe526fe23e5148c89
  | 6, 19 => 0xfbf7facdfbeec7f6fbce90defbbd1073fb55041ffb33d975fae280dbfae2151cfabc4e46faa9e1e0fa30181ffa2a46c9fa218432f9b07d08f9911135f9506ff8f935f2aff8a70b37f804d7a9f7f6a55bf7f3eb35f781b5cdf75b0c5df71a7fe5f6a24162f6a09d7bf6330dbef626d3baf5e343dcf5d53966f5c816c4f5b32cd4f5ab6f50f53f05fdf52d2ac0f518c99df4f7028af4df34a2f4876df6f45d1f92f438418ff415d518f4021064f3f06d1bf3977fe1f38c0b58f34407fcf32a370df306d3f7f2c6fa59f2559fc4f247300df246da2ff23c4387f21408f0f1ce4177f1cd664cf1861cd4f1718879f15bf7a1f15632a6f120b474f11ff796f0eedcc3
  | 6, 20 => 0xffda0ccaffd36dc9ffae718dffa618a5ff8d46e3fecd6e45feacbb9bfe98e010fe417827fe392a70fe09c0edfde18e72fdd7ae98fdd1f84dfd2ff7eefcf47936fcb8a9aafc5db0f4fc3bb500fc36da34fc2c1baf
  | 7, 0 => 0x2e0b00642dbf34e02d0e79282c1118162ad8df3d2aade09829a1cf9b2883348f284268af27f4ef94277bdc3a275889f026ed3de3267798a9265baf1f250a8ff824e8940424e186f923d8da24239233e223487b9e211c77bc20ebf32c1fdd4e0d1eeda5a01da9d4e91d639a991d5a9f821d54652b1d4edb3c1a9438321979e5c518faf7bd167c611015ba1669143a212e138caa3f133174591211501411bcbe250fd928f90ee7b3d60ee741b50e828a870e08c0c60d7ad8d60bc2085d0b6f21ec0aac97780aa3471e0942487a057b4093053e38e2050176d20343fb3e0328ce2602aa172402875b1e01fb54d70121d32500e1cd8e00cad8d000a80964007484ba
  | 7, 1 => 0x551bb31454ad120954990ea1545ff84252c42b675218ac6251beb01151160e9d4f85b9324f0f45924ec09f054dd8d92b4dbf3ef44d85b6df4d475f364c942bfe4c80d2c14c5d80774c3f98b64b9ac9714b5f4b934b414c7a4ab365e34a85f4c849946c7347fb2bfe4734fb6c45f0e9b34585552a44dae1d34420ac98423fe02741c4988840c305f4409655a43f7bab0a3f639f083e7cf5053e669aab3e5af9113e19393a3dedd4ef3d7448303d531d863cbae0ab3c66a9623b8045083b2db80939de8efd38e4ca8b3823420537e75ad53716469b34e38d473466741e33ecaa5d325ff44931dbabbb31c3dd8731b643be30220766301706cb2fa83da52f94181a
  | 7, 2 => 0x816132228156b3038103dfed800ae8b37fb601947faf86f27f5cc9787d4abb227d06ff3e7cbf73357b01cda4795219697809719c77118fdf76c3a69876aeb7a075d43a977554e253753758e674bcea9773faefcc73d4b29c72554a3272510343723b7227706864946f5fb7bf6ef400406e1f77166d16ca416b65bffd6a849a9568cda17c68949bc2685c91df685c0d116468958f642162d4641584cc63edba16636b9132617d50a15fb6ab5d5f79e3935e605c4a5d9f2ad25d28388c5d23e3335bb245345b1ff6565ae670225aa9985f5a624d8f59e883ce581a2b56580208b757dc613757c56c7957b52c14573fbc6856f5ff8756afec30568d02b4556421e0
  | 7, 3 => 0xa6ffb95ea6bfdabca66628a9a60abd2fa5ab8a2fa599eb2ba54cc2f1a3e1cbbfa38ebfa7a362d7b9a306aa21a2666d4ea16d69aca1557e739f2d501a9f096a4b9ea49de89d03733b9cbe42629ca719cb9abd03619a477ca09a3c4f6d9a3baadf9a396f6799c1e11e996011ea992866a19921ebff98aa05cd981fb9cc97fe8f2296876998960cd26395d8e71093f8f6c793c3e4e59329f88391947a589068842c90211cad8f186fd88e5858a38e376c908c2417748bc7af3f8abf026a8a4c136789ed784689d1a3ad89944514891a7b5387a48ac8876ed5f4870722a386c50aa8859d0c0985915d40858d36f584be352583f16c4183aa1fa081f7ffeb81b0d87a
  | 7, 4 => 0xd10c691ad0bd770ad09f4145d0929f59d07fac33cfcc9be0cf42ba25ceab26e6ce099e8ccdfc31bacdf22f40cd497df8cc50a716cc4cbe6ccbeea6c6cbb03d83cb95c49ccaf64111ca51b978c9da5361c97a9dc1c8e6c246c8e44eb9c867ce40c835c9a3c8040658c7aa3a0ec69cd3a3c534ac97c52117cac40e60d2c3077eadc043c832bf0c5038beccd470be03a363bdfadab4bac7e380ba0034b9b9bf36abb6645d9db5c58a7cb5a6c74bb523dbd4b3e36f7ab3d718ebb3ae0fecb35d4f2ab2ad7a53b2159cc7b214cf77b19a81fcb16c1d0eafcd7d1eafc724b0aef26ecdaca9814fac6a21adab8da8d2ab3d88f8a9a6305fa8f49b7aa8af1627a87d5c8a
  | 7, 5 => 0xfd9bad12fd965a71fcec0009fbae1dd1fba6e7b8fb52bf94fac7bc21f9e1749cf951edb9f8a2f88df849e4b5f75301cbf7528b67f63dbaedf59f3191f59d07e4f4d19267f30e9513f1ea8037f1e569e0f05aa593efa6da6eebd34d37eaebe9a9ea7ece27ea39a31ee903ca3fe8eb6844e8e58db2e6d916aee5eae408e5c2887ae5965522e548beb9e50829a9e4b0be07e4a6fb8ce3ff7cd4e3799afce371dd6fe2ffd13be1f9b9cde110313fe06c514fdffc804bdeff74a3de937cd7dca37187dba312dddb5108c3da28d25bd9e0f4d3d89163ead7b270dad71a934ed6b4be45d631b0e3d5ab0e47d44cf732d3fd8b05d39c2793d24e0b44d16f1834d166a18f
  | 7, 6 => 0xff34ed87fe8d3d5bfe42ee66
  | 8, 0 => 0xf7c60b5cf38b611fe76c0702e485b15fe128ae5cdac949decde6f350ccde467bb4748e439f43274498ac46c58fde83055e605c4a5cb37c435b1a3bce4341173642c74d751dc256ee1161fe360c70fd8908bc17b4062da4e3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x21cee
  | 4, 0 => 0x874143eac829ea0a1590c30062587438e0c7
  | 5, 0 => 0x1114b91e0e15c39077ea58ba6a839720a468840c005e09850185d8d821f3252ec040403049c1f0fa0fbd804020e11a1cf7050112e5e2f1882c0376445be253d111c2ec2cc362b0c
  | 5, 1 => 0x59b7e00fc87415e81701c2a3e468740009021097a10062b1de04e293bec00ea02bb0ae56873802b152239440bc8385dd90c229703906878003c210a0160cf263a5c88134b2b02cf9
  | 5, 2 => 0x784a42a132b834b8455e110da095d91488210485a34002f170392805474ba5c0a072304402878842105171d697709bd0aec2b4192c160dc8814ac7201d2cfe0f39dbe0309ba40259
  | 5, 3 => 0x230860f1683bf5d85e064490d0e22828042089801fefd073d5f2df0f1664c0380031c70e0bc8440fb82b7dcc138043808ac0e4021c162c4381aea0e1ede7020b0324215221101220
  | 5, 4 => 0xd8ace8f109b9006209182811248039dde092b159da212b870081187165f9192b15814084bc283d1112854acdf43815d0067116e0813258240e048a469d81c83c82121e06c388c09
  | 5, 5 => 0x16408002b9161d0990ca43809019702d167ec70880d22bfc12fd2e0862e140bc163e1c7eb1e1671829fc1a750a831f6df
  | 6, 0 => 0x30924384a2817948312fa8c3896018080c504b058d25c3a9b11e07540240e1338210facc042515a1402320004a1f00038ce0b24d2c6c6a24ce26f0384406123880c4688230317267
  | 6, 1 => 0x4a971a60005164707f1719c10445782014592e0019607679a438c92d3288c00062b826ac0197c06590b0e4b8090b148d81e5082410203f81562415791190c9532f95a07042104820
  | 6, 2 => 0x2182866a21f1700ea12caa938840381d582a610ed8287118dc066f652900e0457964880f5c080e25c04165307d5f1b8b2aa031c8c8c82d9c426dc2229c8209049ac6c03262b0ee24
  | 6, 3 => 0x3c37988ba09815a0ce0381192960210c0e00232683a91580009e96398e502810180d82b7018dc14462f2f80ec35080d62943723c86bc018212c033996c40042f02502a40423816b7
  | 6, 4 => 0x18200608389f812132e0115a3e0481c8852233607a08232ad7c722e1c0360c3732d80442881d605c2c80d3e7802258bc07039781091019556c20631c4e0cb6480d7c960000cfeb5
  | 6, 5 => 0x3f9bd260f36158007057110de3c0401c40cf06010066b5eb215a0c082b08c0c3393c12081792810cc4b2d8b89d4b19888035e1101e0a2f0811e0f0193442c004134aa44052c00e5c
  | 6, 6 => 0x562bd24005381cd60a0201cc2794388156441d30408274ab3d1e590b06c0656048092c5c31820786e018e0f20b64059644a098f97caf03af568560e01c061c06055ba662fb196c3e
  | 6, 7 => 0x1b21345939911040140a44061c10044700c0388072402c85970a120030e2ac06158285c0414d705f61184d0a4341c040713e010a8af041780639660a8b8ab0280c18aa042b92451
  | 6, 8 => 0x401c8e95661c158cc0483026cb5a96c9c282b1f88877541e00044022dd6ea638850e2471d1582caa2e0dda40a53b192c985900cac13542f806440898d7ab74701cb6072b2701853
  | 6, 9 => 0x5830172600380d6c130000ca0300323806065023004050001c36042c81160834711806162201c520749a4164030201cb20762b00e2b12f1ed60132e1584877361b1060348add4c9b
  | 6, 10 => 0x1b80cac00190713064231718c644982006072b278347f05370f2132082564bd5a16d2a072b2d11404019c97e08241e59e0804158d2ae0e24808bd5e0117cac042f57e730293c0e09
  | 6, 11 => 0x67a3c320304000a6081301d58200433008084a020b8160f82006083b88888181f01072185723812132b1e4de0904118b814338ecc2da6117088480e0ed2ac25b34582070f158ac5e
  | 6, 12 => 0x588b006471701d22072f22c5cc63faa8bc16659a4e0a85e918a61a2204ce400020100e032b338062e03b1958071cb2040c603b5830b40214c3044392080613000100ed530b0426b5
  | 6, 13 => 0x5890d604f031b0540a54264d8b72b154101c0b1d8943f01a112c830380cd62e022dcde0003b3900074c00d2caa01360ec160a1183c2f2c91cfa56381dd9c7135ae082985b9bd4c4c
  | 6, 14 => 0x388d810cb4c070bc4a5f04c00085a2f406a3248f02813042d56ccd5a000a2b26216006bf2d29d2c5101a587c43378099c080182010536d9582ca6499c026032a8dce0141a1694a04
  | 6, 15 => 0x212194080e1791a08022fc8c964a178080c103189e722f0202600559b16c2823020040865828a2130011d247f0180168032c92590203a80c1283019582c892301d56966a24c0665
  | 6, 16 => 0x4820c0202c8210cd94c2e460721b8018aca5a92158a3478695ccc5601d9c6b01918005b232688813002087ccc003443a032781c00a32f1000a6c04000bc732e085624649820ce4d
  | 6, 17 => 0x4d2442c076290c1009492c40e5e101ac3472620100e5b37b0556561baa9561b040712a044ab30ded7380440859019f8e0726500cac5b0d2f98a2a5632590c839b19ac073881168d3
  | 6, 18 => 0x4710c40160e08192960e34088b92c9b800560e04d229618954062d0316008985b0001286219700a090982038005c0089ec2372dcf646062c1626f38258621c608dc0e7c07070ec76
  | 6, 19 => 0x38954c2cb2e1a48613002d5684e04924fe364f30088c038808b81c020e82c360415438c92a9e4e4db2d3289e1103964000c0f10cf0710a00c0a63272493e092d020008f5f2a8ee07
  | 6, 20 => 0x5001100641263086a954da58aaa903a5806962f0819804
  | 7, 0 => 0x406054130c0443a11000583000150a82616020c05c11040600011060a8061c04844400c0e0800e28088601e2a0b03c4c16098a80030130242c0c020240e130183c3820118003816
  | 7, 1 => 0x98cc000f0c030260212060602410068002e0c0001e330982c62300602410000781c182a1001c2c33088585c041406826331000c5c20140cc5c0007844480f100805c04060cc1200
  | 7, 2 => 0x188a8480c0b010481c098306213140a8260c0b058342e02098401a08880381a198c43816038685c16088583016170305c00008a85c2015058181a130444013040b8300c100a8400c
  | 7, 3 => 0x13024621304090381117024501c0c030341c020244c130c0803430100b860160207026330d080061a1981006240602426240608038000e090501818824381c020a81831150702628
  | 7, 4 => 0x15020301a0b0c43809048240e161300c1e13130243807038443809018a0121c048cc38160e0902c0f18830180913030401a0e0586013098245c3110098261c1884c341c048c43813
  | 7, 5 => 0xe03c6608088c4500f04824220f098c06009188242203180c066311500826240d0c02c20140704c240604466261880c300c048a066130e06834070784c06081403c12130483c2609
  | 7, 6 => 0x802209
  | 8, 0 => 0x804000000000020000804020100204000100000000000000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_183 roots_183 8 s ws hint
  | 1 => checkCutEntry dom_184 roots_184 9 s ws hint
  | 2 => checkCutEntry dom_234 roots_234 7 s ws hint
  | 3 => checkCutEntry dom_241 roots_241 5 s ws hint
  | 4 => checkCutEntry dom_282 roots_282 8 s ws hint
  | 5 => checkCutEntry dom_285 roots_285 6 s ws hint
  | 6 => checkCutEntry dom_298 roots_298 4 s ws hint
  | 7 => checkCutEntry dom_301 roots_301 5 s ws hint
  | 8 => checkCutEntry dom_307 roots_307 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_310 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_183 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_184 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_234 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_241 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_282 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_285 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_298 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_301 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_307 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_310 goalM u ys) : RunD dom_310 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_310 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
private theorem z6_72 : ∀ i, 72 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 72 = true)
private theorem z6_96 : ∀ i, 96 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 96 = true)
private theorem z6_120 : ∀ i, 120 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 120 = true)
private theorem z6_144 : ∀ i, 144 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 144 = true)
private theorem z6_168 : ∀ i, 168 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 168 = true)
private theorem z6_192 : ∀ i, 192 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 192 = true)
private theorem z6_216 : ∀ i, 216 ≤ i → i < 233 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 17 216 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 233 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96))) (range_split (range_split z6_120 z6_144) (range_split z6_168 (range_split z6_192 z6_216))))
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
private theorem z7_48 : ∀ i, 48 ≤ i → i < 72 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 48 = true)
private theorem z7_72 : ∀ i, 72 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 72 = true)
private theorem z7_96 : ∀ i, 96 ≤ i → i < 119 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 23 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 119 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 (range_split z7_72 z7_96)))
private theorem z8 : ∀ i, 0 ≤ i → i < 12 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 0 = true)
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
def RootG (s : Nat) := ((roots_310.map (· &&& dom_310)).sublists.all
  (rootCheck dom_310 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

theorem noCircuit : Lower dom_310 roots_310 goal_310 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_310

theorem low_310 : Lower dom_310 roots_310 goal_310 10 := S_310.noCircuit

def dom_311 : Nat := 0xffffffffffffffff
def goal_311 : Nat := 0xff8aff0085850f0f
def roots_311 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_311 : Lower dom_311 roots_311 goal_311 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 16, 17)] (by decide +kernel) (by decide +kernel) low_310

def target (x : Fin 6 → Bool) : Bool := (18413810404162866959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 8]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_311.testBit r.val = true →
    roots_311.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_311.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_311, Avail mask256 roots_311 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_311 hfan 0 roots_311 roots_311 rfl hsup0
  set out := (execN C.gates roots_311).getD C.output 0
  have hout : out &&& dom_311 = goal_311 &&& dom_311 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_311.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_311 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_311 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_311).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_311)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_311).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_311 &&& mask256 = dom_311 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_311 = goal_311 &&& dom_311 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_311, hd63, hout]
  have hncT : ¬ IsConst dom_311 goal_311 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_311 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_311 roots_311 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_311, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_311 roots_311 0 roots_311 from rfl) hwsD
  have hL := low_311 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126578__k11_aux

theorem PEqualNP.Outside.V_meta_126578__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413810404162866959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413810404162866959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126578__k11_aux.upper, PEqualNP.Outside.V_meta_126578__k11_aux.lower⟩
