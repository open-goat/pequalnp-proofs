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
namespace PEqualNP.Outside.V_meta_127120__k11_aux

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

def dom_31 : Nat := 0x1100110011001100
def goal_31 : Nat := 0x100110011001000
def roots_31 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_31
def pairsG : List (Nat × Nat) := [(8, 40), (8, 12), (8, 24), (60, 56), (60, 28), (60, 44), (8, 44), (8, 56), (8, 28), (60, 24), (60, 40), (60, 12)]
def r1sG : List Nat := [0x8, 0x8, 0x8, 0x3c, 0x3c, 0x3c, 0x8, 0x8, 0x8, 0x3c, 0x3c, 0x3c]
def r2sG : List Nat := [0x28, 0xc, 0x18, 0x38, 0x1c, 0x2c, 0x2c, 0x38, 0x1c, 0x18, 0x28, 0xc]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x3c3c3c0c0c0c, 0x3c3c3c181818, 0x3c3c3c1c1c1c]
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 12
  | 4 => 19
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xba7923b8ba75045eb8b3b9e268d251ac5b6e0b534733b2fa33d326ac153a1b4f1453c07d11aecf660456b06a01fcbba1
  | 4, 0 => 0xc4b50a68ba75045eb8b3b9e2b626dc10a5d5cc8161383fe849959d9e470254704692500a3bfe413f33d326ac307bd0572f6105ca2c77aa33293cd8be27861b471d0c5ea00bb826790716ca10
  | 5, 0 => 0xc4b50a68ba75045e33d326ac
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xabcc727a8e451994613abd26b50ce4f29c9ca389c26a404e6f29c9ec3
  | 4, 0 => 0xb49e54945e5493ca14928a3493ca44941e54929234049e5393d25493d474945ea493543493d404abd41493d424a49ea4
  | 4, 1 => 0x93d454049ea3048a33
  | 5, 0 => 0x93d454049ea3049e53
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800000088000004400000004000002000220020002201000110010001000800088000000000400040004000400200020000000000100000001100000080000000800000004000400440044002000200020002001000000010000000000880000008800000440000000000000000022002200000000011000000
  | 1 => 0x44004400440000022002200200020011001100010001008800880008000004400440000000002200200022002001100010011000100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe38e38fffe38e38e38e38e38e381c71c70001c70001c7000
  | 1 => 0xe38e38fffe38e38e38fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x39c28cd73d73461972060314110f9f68d28cc63461b16314
  | 1 => 0x7fddfb6ed6ed4e9bfe79d
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)], [(0xf0f0f0f0, 28)], [(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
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
def RootG (s : Nat) := ((roots_31.map (· &&& dom_31)).sublists.all
  (rootCheck dom_31 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_31 roots_31 goal_31 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

def dom_32 : Nat := 0x1111111111111111
def goal_32 : Nat := 0x110111011101010
def roots_32 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_32 : Lower dom_32 roots_32 goal_32 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110011001100, 16, 24)] (by decide +kernel) (by decide +kernel) low_31

def dom_41 : Nat := 0x1111000000000000
def goal_41 : Nat := 0x110000000000000
def roots_41 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_41
def pairsG : List (Nat × Nat) := [(48, 52), (48, 56), (60, 56), (60, 52)]
def r1sG : List Nat := [0x30, 0x30, 0x3c, 0x3c]
def r2sG : List Nat := [0x34, 0x38, 0x38, 0x34]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3c3c3c343434, 0x3c3c3c383838]
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x570bc00a1355d27f047e3691
  | 3, 0 => 0x570bc00a3a09b078047e3691
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8242e2
  | 3, 0 => 0x82e4ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8800000000000004040000000000000202000000000000011000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_41 == dom_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_41.map (· &&& dom_41)).sublists.all
  (rootCheck dom_41 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_41 roots_41 goal_41 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 4 := S_41.noCircuit

def dom_42 : Nat := 0x1111000011110000
def goal_42 : Nat := 0x110000011100000
def roots_42 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_42 : Lower dom_42 roots_42 goal_42 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111000000000000, 28, 60)] (by decide +kernel) (by decide +kernel) low_41

def dom_47 : Nat := 0x1111111100000000
def goal_47 : Nat := 0x110111000000000
def roots_47 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_47 : Lower dom_47 roots_47 goal_47 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111000000000000, 44, 60)] (by decide +kernel) (by decide +kernel) low_41

def dom_48 : Nat := 0x1111111111111111
def goal_48 : Nat := 0x110111011101010
def roots_48 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_48
def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (48, 52), (8, 12), (16, 20), (8, 24), (16, 24), (48, 56), (0, 4), (32, 36), (60, 56), (60, 28), (60, 44), (60, 52), (0, 36), (32, 44), (8, 44), (0, 24), (16, 52), (0, 20), (32, 52), (8, 56), (16, 56), (32, 56), (0, 12), (8, 28), (16, 28), (0, 40), (32, 4), (16, 4), (8, 4), (48, 40), (48, 24), (48, 20), (48, 36), (60, 24), (60, 20), (60, 36), (60, 40), (60, 12), (0, 28), (0, 56), (0, 52), (0, 44), (16, 40), (48, 44), (32, 12), (16, 12), (8, 20), (32, 20), (32, 24), (48, 28), (16, 36), (8, 36), (48, 4), (60, 4), (16, 44), (8, 52), (32, 28), (48, 12)]
def r1sG : List Nat := [0x20, 0x8, 0x30, 0x8, 0x10, 0x8, 0x10, 0x30, 0x0, 0x20, 0x3c, 0x3c, 0x3c, 0x3c, 0x0, 0x20, 0x8, 0x0, 0x10, 0x0, 0x20, 0x8, 0x10, 0x20, 0x0, 0x8, 0x10, 0x0, 0x20, 0x10, 0x8, 0x30, 0x30, 0x30, 0x30, 0x3c, 0x3c, 0x3c, 0x3c, 0x3c, 0x0, 0x0, 0x0, 0x0, 0x10, 0x30, 0x20, 0x10, 0x8, 0x20, 0x20, 0x30, 0x10, 0x8, 0x30, 0x3c, 0x10, 0x8, 0x20, 0x30]
def r2sG : List Nat := [0x28, 0x28, 0x34, 0xc, 0x14, 0x18, 0x18, 0x38, 0x4, 0x24, 0x38, 0x1c, 0x2c, 0x34, 0x24, 0x2c, 0x2c, 0x18, 0x34, 0x14, 0x34, 0x38, 0x38, 0x38, 0xc, 0x1c, 0x1c, 0x28, 0x4, 0x4, 0x4, 0x28, 0x18, 0x14, 0x24, 0x18, 0x14, 0x24, 0x28, 0xc, 0x1c, 0x38, 0x34, 0x2c, 0x28, 0x2c, 0xc, 0xc, 0x14, 0x14, 0x18, 0x1c, 0x24, 0x24, 0x4, 0x4, 0x2c, 0x34, 0x1c, 0xc]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x3c3c3c040404, 0x3c3c3c0c0c0c, 0x3c3c3c141414]
def goalM : Nat := goal_48 &&& dom_48
def NN : Nat → Nat
  | 2 => 2
  | 3 => 21
  | 4 => 89
  | 5 => 134
  | 6 => 36
  | 7 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x7621083f14b57b11
  | 3, 0 => 0xed1e90badd64a921dcf88af2d12feef9add6646ca499aeafa1624ef19c7a9604929e47028ac59e107bf91bf375640cbe560d23ef4e8a1de84537edf944c2d51c3e6418201b6161bf18a0a0fd13f87f90030bf8cb
  | 4, 0 => 0x901b0dfd8e16d939890bc466882fb5078594a948849579a482f5688d8096e76179c6d87b78f11ec872949d13725feb646f7bd0e76a7a193c692980c26911cd7668b1b7b168a00d1964328ad263622b7e617066725f07d3805b7604935a5c947b56a4a56c54927b7e51b2077d4cf880b04bd919ed4aced0a149c07ae24744ad3b445909ea442c302742f000323ddcf2e13c32c7663667211336387ab835d9831435884c3a343d8d44321c0c362c568ca42bbab8322abff2e42a4fee7e24291c1a1eb804971db1ebdc1a138259171fa02715cf385912907c520feb00c70e8e9329072e7a8806742582037cff9802905baa0220826201f69e50003be6160004d944
  | 4, 1 => 0xf6cced2eea4b2560e99b4235e8144eded691e09bd4fb93e5d4002a41d052a8e3caeaff76c95465b6c6a47a34be564931b67ce5fdb5cdfe67b463ab2bb124ef24ae7f7399ac1dac92a5c2ed5aa5089854a4449cfda0b4f5349d27230295a91a729504e294
  | 5, 0 => 0x449daf0142c4103b413075603fb900f03f6eba6d3f4dbb853e6571b63da0639f3bbb95d43a8962a8392a78bd38622ac737f917a3378874fc34dd6c49341d2b7132e6be0a316545f5311e030d2fc2b4012ecde55e29de23ec28ce168c2720618526e8133625977abc2576c1ad251fb1ab250e747023bddbf621d0cb2a20bf0d8120a084cc1fc5715e1e32b2011e07e2941d6de39b199acb1b1972b0d51896a5d717a68e901724624916ca8e75155385b71465750e125a1b4212126c3511db5f6311940c6a10feba9e10af03790c28b7980a1dd3cd098a3901092bfd72084713e708328e9106cdd87205d74e8b04ebc5aa04d4d7a4036227a902990aaa01ead7fe
  | 5, 1 => 0xd94c5fcbd2c4c000d294f193c93072b3c09c4acebcb53bdfaf43764ba81eabd3a7c07044a6c99088a42f9d69a3b1b777a37d8249a0b948b3a0683c849d2723029b9229539b43083792d0d3239039728c8890cd1986e24edb83aea36a82c0eb1e82196cf88138d5687dc280b27c142bfd750c576b740141c57346ec91726a47cc723bf8617062599b6e141a796b8960fb69be600a68d73dd6656050ff640497d8618185805f4f38695f3b8e395dead8ee576e68285652747e5565638854e107d253c8b018513f672d502437524f9114564f4e5ac74d40268c4d1222d04ceb2f974cc1ff474aaf69314a03120c49ebfa0748eac08647b00933460164ef455e035a
  | 5, 2 => 0xf639e7ccf1f64634ebd4995ee51a3098e384fa26de4d73c2
  | 6, 0 => 0xfece0fb1fdc3c559de3ec524da06ee80d3febf1ac93072b3b37a2a86b229920cb0ce4300a37d82499b9229539a7e3fd48ea5a9158890cd1986e2dd8a7ddc8d887d0a44c87cd337f67c8bf50e7b30a60267c4e58567b815e164e0a2d659b09d3d5145408c4211f51b356cbc23329b537f321a78e327d51f8727253feb1e32b20113dc62220fa48b7e0c28b798099c5c18
  | 7, 0 => 0xd3febf1a729331ec099c5c18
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
  | 2, 0 => 0x504c94212
  | 3, 0 => 0x629099aa2604e313146c4e933744c39cd5284e032266c4985382c499c9544ce1ae4272159335a9499ad544ce032426b8f133
  | 3, 1 => 0x1058a139aa499c85684c98b126a93933
  | 4, 0 => 0x9ab531347ab909349ac898548cc531348ca899149b0591347abc991400e9893376c899148cc8a9347a989894644c58147ad191347ad99214009898937a847094
  | 4, 1 => 0x2618181474c5093462b531345a9898b48cbd29345a4c70347ac911344c8498945a98d1349309921490c8f1346eb5313490c898347ab498c47ab5593474c90924
  | 4, 2 => 0x70b531349ac921347abd69347ad991347a4c70945a9898d476c9693498b531349ac8e93466c969348c9898948cbc98345a9921346488983468c932148cc13134
  | 4, 3 => 0x5a98f9348cc898448cc4f1345a99091474c899247a4c48048ce531348cd530e49ae898647ae568e48cf54a145a9908c48cf4988492b531348ab5313484c96934
  | 4, 4 => 0x7ab508c45a98981490f49864644c101474b531348ca909149b0592147abd09147ef4986476c909148cc9095498c921347ad19214644c1814930991347ac93934
  | 4, 5 => 0x74c989348cf498745a98991400f571338ec931345a8470348cf549347ac971346eb53214
  | 5, 0 => 0x8cc899106b19eb24235633d644c2ac67ac899057add92d42b19eb2263d63417ac89ac6649921359ae992126b1991e260d5eb25a4c0a807ef591348d0992122b19eb2404d633d6484a2808cc89824
  | 5, 1 => 0x8cf592f26b19ea130396332424c1abd64b4f1357cf591302af59213e455eb2384c0abd645098157ac969306a0243d644d264664989ac67ab5313500c969306919921300d40465a989a467ab508e5
  | 5, 2 => 0x8cf5db226af59211c0562bd644c0a807a4c30148cc932118b2deb23e4d5eb25a4c8ac664789905931992626b1a2b24c4d633d427072c670c931359319e930cb1a2bd2619403d5a4c7246644c8035
  | 5, 3 => 0x8cc932122b19ea12219633d6484cac67add913500f5913128f5d324245634364989a808c9908e400c9083028fdeb2424d633d6484ba808cf579347ac969320b1992126095eb24c4c0ac67aad0935
  | 5, 4 => 0x8cc932120b19eb2262d5eb242440acb7ae9913590f591320b19eb23a4d66c664789ac67ac9193590f592126b19e9f2619592d424c1ac37ac898158cf591a26b196a6424d633d64b09abd6484f015
  | 5, 5 => 0x8ce992626b19eba261940467ac49a3d6ec969358cc909606b1a1b242415ea126180ac67ac8a1358cc919306af59212005633d64909acd7ac969357ab50931cb19eb2624d64bd644c8acb8cc93135
  | 5, 6 => 0x8cf592122b199263c4d5eb226380ac6649898c500f591302919e9c2639633d648492c67af191358d11eb242b19e930c055eba644c0ac67ae191357ac909312b29eb2426d633d5a4c72c67ac898d5
  | 5, 7 => 0x9b19e930cac90930605404d74c89a467ae9913500016a6266f592d2625633d64842ac67ac908f58d05eb242af591e2605633d264432c67ac509358cf591f26af5d3226455eb2260c0a80644c1814
  | 5, 8 => 0x2d4c849a466498d1358cf59213ab19eb2264963447ac89ac67add9215
  | 6, 0 => 0x119eba648566c67ac909360119eb2384d65467ac909c60119eb25a4d40467ac909f500f592d424d633d64849916013633d644d633d6484f1360001eb242050046648498358cf59212639a33d648498160119eb2264140467ac90935
  | 6, 1 => 0x233d644d00467ae991359319eb2424da3457ac909360119ea1261940467ac8f9350119eb24245633d6484e1368cf5921386180007ac898148cf592d424d80498cf5913500023324c4d00467ac908e5011a2bd644d40008cf49864
  | 6, 2 => 0x8cf5d32424d80467ac909850119eb2263940467ac89815
  | 7, 0 => 0x233d644d00467ac90a467ac90935
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000000000000400040004000400200020000000000100000001000000008888880088888804440440044444402200222222222201100111011101100880088008888880440044004400440002222222222220001111101011110000888800008888000440000004400000000022222222000000011001100
  | 1 => 0x8080808000000004040000040400002020000000000001000100010001000800080000000000400000004000000022202222222222211101110111011108880888000000004044444040444442022222000022221010101111111110808080808080808404040404040000202020200000000101000001010000
  | 2 => 0x880088000800080440044000400000220022000000000110010001100100088000800880008044000400440000022000200020002011000100010000008800080000000004400000044000002200000002000001100000000000000808088888080888c040444400000002020202020202021010101010100000
  | 3 => 0x88880808000000044440000444444462220000222200011110000101000008888000008080004444000000000002220222020202021110101011101010880888080808080c4044400040400022020202220202031010101000000008808000008080004400440044004402200220022000001100110010001000
  | 4 => 0x222222222222000111111111100000088888888808080844444444400040022222222020202031111111010100008888888808000004444444400000002222202022222021111101010101010888808088888080c444040444440002222020202020203111010101010000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x84820078000008422100004221002a000000000000000000000000000000f7fff07ffffc3fff7fff07ffffc3fff7fff07ffffc3ffd5eff07bddec3d5f7fff07ffffc3ffd5eff07bddec3d5737df007fffc37b6274f005bbbc32b6274f005bbbc32b22100004221002a3319f006f6f417a22100004221002a
  | 1 => 0x8000f800003c0008000f800003c0008000f800003c0008000f800003c0008000f800003c0008000f800003c00f7fff07ffffc3fff7fff07ffffc3ffc4e600790908285f7fff07ffffc3ffe6f6f07dbbbc3aff7fff07ffffc3fff7fff07ffffc3ffd5ef007b4d482d5c4e600790908285958b007a44400d4
  | 2 => 0x2a100f842213c2a08000f800003c0008000f800003c0008000f800003c002a100f842213c2a08000f800003c002a100f842213c2a08000f800003c0008000f800003c0008000f800003c0008000f800003c0008000f800003c006a74ff85bbbff2b48640f81090be0108000f800003c0008000f800003c00
  | 3 => 0xcce60ff9090be85bf9bfffef6f7dfe9d8b0ffa4443cd48c820ff80003c849d8b0ffa4443cd48c820ff80003c8408000f800003c0008000f800003c00fffffffffffffff9d8b0ffa4443cd4fffffffffffffffcce60ff9090be859d8b0ffa4443cd42a100f842213c2a08000f800003c0008000f800003c00
  | 4 => 0xddef0ffb4d4bed5cce60ff9090be85cce60ff9090be85cce60ff9090be85fffffffffffffffddef0ffb4d4bed5cce60ff9090be85cce60ff9090be859d8b0ffa4443cd48c820ff80003c84fffffffffffffffddef0ffb4d4bed5fffffffffffffffddef0ffb4d4bed5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x20000e00480004124988e204e3000124088e00483004020900e204e0bf3fcf6f91df31fbf3ecb6711df31ceffc5bf771e6b7cefbc5b6771c6b1caf3c4b6711c631c2f30436701c6314dfff9ffff0bdb7bdfbf9f6ff09db1b9f0f8e4f901d30b900f8c08901900bccfc19b770a0978c0cc18907020868
  | 1 => 0x3302c240015f20460b0512061c2814200040000142004d08e98007019808100280000019000408010006000800effd7fffffe6fff2f7167ff8fe67f7230166488f466879f4faedf9e3d7eb9f0fae4f9e1d78bccfd3dbffea0dfb004124988e204e3004124988e204e3000124088e00483004020900e204e0
  | 2 => 0x1043a4988e394e31043a4988e394e31003a4088e19483d0ceb8907e39ce840c13498ee20ce340c13498ee20ce3004124988e204e3004124988e204e3000124088e0048340c030906e20ce0004020900e204e0000020000e00480ffbfdf6ff1dfb1f3303c648815f207ffbedb6771dfb1c73b2d36061dfa14
  | 3 => 0x200164088f42487ecfc79b77fe2dfc60f071b06fe2cf460b071206fc2c94204060900f624e4200060000f42484ffbfff6fffdff9ffffefbf77fffffc1043a4988e394e31043a4988e394e340c13498ee20ce3000124088e00483004020900e204e0d0cfbc98fe39ceb50c3b498ee39ce3d08fbc08fe19c8b
  | 4 => 0x73f3f7f8efffef773c3f6d8ef7fee7ffbfff6fffdff9ff38ffe48ff5fe8f3343e6d88f7f6e73343e6d88f7f6e73343e6d88f7f6e73303e6488f5f687fffefbf77fffffcffbefb677fdff9c60f175b8efe2cf760f175b8efe2cf7204164988f624e7204164988f624e7
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1020400000204000000030818000006101000000c20000000144040000020808000004100000000420600000084080000010808000002100000000000600000000080000000008000000000
  | 1 => 0x289040200021208040004071008000806201000011a2020000230404000024081800004810200000902020000120400000007080800000c101000001420600000284080000050800000009101
  | 2 => 0x542348c3012c24098602008d23080400a046900801400e2010026090402004c028804002426100800380a201000500c402000a0188000014011000001802200
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 78 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 14 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 78 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 78 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 78 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 78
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
  | 3 => 9
  | 4 => 88
  | 5 => 173
  | 6 => 22
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe8144edec09c4aceb9f5d491ad2305fb86a8c1b03024c6832fb4475e2667010e0e8e9329
  | 4, 0 => 0x7d0a44c87b30a60279ceadb67526536d746d4f69729331ec719ca33271296465705762a76e2e73fb6e141a796caa4cf26a05dfd765103a526271d722620a9c5861ea1afa5f7c623c5f30bda05ceabc0359de8205595408c5571f9dd7551158cf4e8229c14e6d51534507c32944f5de5c441aab2d3e34360c3da0639f3c4b3cea3bbb95d438622ac72fc2b4012e5b6ebd2dbb38092d865aed2c2e2de52a9d4e802a6f0aec27253feb26c18b4e23640bf422a62878226a217f21d0cb2a19821b931724624914936dc01465750e140e703b1315e45c11cfacab0ecdb60b0e3981770ca88d4b0914fc60090e8c0e07a6404804ebc5aa02c6fda401ead7fe007e8dcc
  | 4, 1 => 0xf639e7ccf59fc171f539183ee6a0a155e2ed7cbcde032d3fd3febf1ad294f193ce72cbd8c9037dbebb975bf6b8a7f52bb5b8d51bb2f9e7e0abd0bc8faa37e21ca3cbaae5a380387c9d140145985ccb979067ee3c8890cd19820491e97f91726f
  | 5, 0 => 0x310756432f7d8ad62e5b6ebd2df853282a3a46af2994256429868e4a291698bc277d453227253feb25debda4243c2bb0240b12fa24051ede22069533213fb072204c3c811f60c1bd1edfd11c1e6230d61dacc3601d88a7511c94dd661c89854b1c71005a1c56f3841b9eb79a1b2067e019c518d419c24769180b6b9118010e061699c8c214f0386110d06b33106f463b0fd25ac30ef6cc6d0ecdb60b0ec8f1f10dec28840d1101f70cc25c3f0c7a85b50c7973e50c1289be0ba5b3130a0f252f099c5c18072ef68206783cfa0661396f052681b40510f7b60504ca7404700947043d2f2b03bb8e51037515a8035e504003083efd0163d8560088a5270015f852
  | 5, 1 => 0x7c8bf50e7b30a60279f6390b789b6152746a7de7744735b3742c3ac573df39bc729331ec712964656f3bdb976dbf08c769d022d768dbd59c6816b9326802cf6767c4e585667c84e464e0a2d6636f0007606790236057e8986043d7725fbebee55f2f52875f004adf5e4c85bb5de2f8745da7fe275c9030e15b4deae159d9c8ae589b356c552548c1548a59275341449251fbb8f951da01b95145408c4f9484334eb78d7d4e8229c14caf5fd0498a274b49791c394884b4c3484ed6394841606546b0cecc446b53094211f51b40c0986c408286ed3fb162233efcaf563e728be33a80237c39d77b0937fddc4336f1e466361811cd356cbc23326e9b87321a78e3
  | 5, 2 => 0xfdd0010be6ee5668de7841d1de3ec524da06ee80d5865738d3febf1ad0aeebb5cc2fd442cb3bb005c646f298c3a2e742c1c375c6bfdabb61bf631946bf066e2abee0af53bc9c5566b5b8d51bb5455230b384ab33b2f9e7e0b1001161b0ce4300ac1bbe55ab0de6b7aaf5b479a8daa4d3a5624b44a4f5ac41a2d1a1fda1f2c312a11cef519bebb0aa8a8225ea8827143f8570ac0c82ab3da081c3f81a7fcdbe047fa7b5327ddc8d887db68f067d0a44c87cd337f6
  | 6, 0 => 0xd0aeebb5ce11fda8cb3bb005b384ab33990c9d05789b6152729331ec69d022d7651b27d4636f000762fc07aa4a8dd55f2f7d8ad61edfd11c1c71005a1b9eb79a1b2067e019c518d414f03861037515a8020372d900d94d03
  | 7, 0 => 0x69d022d7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x7119b03ad9106
  | 4, 0 => 0x79c8191010aa8461860c39c41049cd3c6862a211c710610790786380719f1151201c61061c4821186107a47658183800
  | 4, 1 => 0x1063e18a51461808120e610618208449d102
  | 5, 0 => 0x4c42c61c48031151041c41031c45d11841c20c35d03062e12c45871d61001021041841041438442cb08b1c2246007102
  | 5, 1 => 0x1840d50840840423872864476a01041c21181130020801041064611061003d10c01021031845041804840082040841c6
  | 5, 2 => 0x161041071056c61063461841032031002c41040841021030841071041c08441c4104
  | 6, 0 => 0x801001030401040841000c0080100004
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 39 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 1 => checkCutEntry dom_32 roots_32 7 s ws hint
  | 2 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_48 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_48 == dom_48) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_48 goalM u ys) : RunD dom_48 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_48 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 21 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 21 0 = true)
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 89 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 89 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 134 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 134 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 36 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_48.map (· &&& dom_48)).sublists.all
  (rootCheck dom_48 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_48 roots_48 goal_48 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_48

theorem low_48 : Lower dom_48 roots_48 goal_48 8 := S_48.noCircuit

def dom_49 : Nat := 0x5555555555555555
def goal_49 : Nat := 0x510151055105410
def roots_49 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_49 : Lower dom_49 roots_49 goal_49 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 4, 6)] (by decide +kernel) (by decide +kernel) low_48

def dom_115 : Nat := 0x505000005050
def goal_115 : Nat := 0x101000005010
def roots_115 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_115
def pairsG : List (Nat × Nat) := [(6, 14), (6, 4), (46, 44), (46, 14), (38, 36), (6, 12), (38, 44), (38, 14), (6, 36), (46, 12), (38, 4), (46, 36), (6, 44), (38, 12), (46, 4)]
def r1sG : List Nat := [0x6, 0x6, 0x2e, 0x2e, 0x26, 0x6, 0x26, 0x26, 0x6, 0x2e, 0x26, 0x2e, 0x6, 0x26, 0x2e]
def r2sG : List Nat := [0xe, 0x4, 0x2c, 0xe, 0x24, 0xc, 0x2c, 0xe, 0x24, 0xc, 0x4, 0x24, 0x2c, 0xc, 0x4]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x60606040404, 0x262626040404, 0x2e2e2e040404]
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc3926942
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141400000000280000002800404000004040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1bb725067fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x65519768089
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_115.map (· &&& dom_115)).sublists.all
  (rootCheck dom_115 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_115 roots_115 goal_115 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 4 := S_115.noCircuit

def dom_123 : Nat := 0x5050000050500000
def goal_123 : Nat := 0x10000050100000
def roots_123 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_123
def pairsG : List (Nat × Nat) := [(22, 30), (54, 52), (62, 30), (60, 28), (60, 52), (22, 20), (54, 30), (22, 52), (22, 28), (60, 30), (62, 52), (60, 20), (62, 28), (54, 20), (54, 28), (62, 20)]
def r1sG : List Nat := [0x16, 0x36, 0x3e, 0x3c, 0x3c, 0x16, 0x36, 0x16, 0x16, 0x3c, 0x3e, 0x3c, 0x3e, 0x36, 0x36, 0x3e]
def r2sG : List Nat := [0x1e, 0x34, 0x1e, 0x1c, 0x34, 0x14, 0x1e, 0x34, 0x1c, 0x1e, 0x34, 0x14, 0x1c, 0x14, 0x1c, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x161616141414, 0x363636141414, 0x3c3c3c141414]
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfd3f2806fa7d3647a6bf2aff90fe5b636e2375f56a247df7
  | 4, 0 => 0x6a247df7
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x2b07633ec9fd4fd47eb3
  | 4, 0 => 0x1eb3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a000000000000141000001410000028000000280000005000000000000000808000008080000040400000404000000280000002800000000000050500000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfe5effff9e1c9e1cf5e70a1861e301a1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x492534d534d00000245fdbaacb2fb6d
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_123.map (· &&& dom_123)).sublists.all
  (rootCheck dom_123 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_123 roots_123 goal_123 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 5 := S_123.noCircuit

def dom_124 : Nat := 0x5050505050505050
def goal_124 : Nat := 0x10101050105010
def roots_124 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000, 44, 60)] (by decide +kernel) (by decide +kernel) low_123

def dom_148 : Nat := 0x5500550055005500
def goal_148 : Nat := 0x500150055005400
def roots_148 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_148 : Lower dom_148 roots_148 goal_148 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 8, 10)] (by decide +kernel) (by decide +kernel) low_31

def dom_155 : Nat := 0x550000005500
def goal_155 : Nat := 0x150000005400
def roots_155 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_155
def pairsG : List (Nat × Nat) := [(8, 40), (8, 12), (8, 10), (46, 44), (46, 14), (46, 42), (8, 44), (8, 42), (8, 14), (46, 12), (46, 40), (46, 10)]
def r1sG : List Nat := [0x8, 0x8, 0x8, 0x2e, 0x2e, 0x2e, 0x8, 0x8, 0x8, 0x2e, 0x2e, 0x2e]
def r2sG : List Nat := [0x28, 0xc, 0xa, 0x2c, 0xe, 0x2a, 0x2c, 0x2a, 0xe, 0xc, 0x28, 0xa]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0x2e2e2e0a0a0a, 0x2e2e2e0c0c0c, 0x2e2e2e0e0e0e]
def goalM : Nat := goal_155 &&& dom_155
def NN : Nat → Nat
  | 3 => 12
  | 4 => 21
  | 5 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6ee9917d56160f3533275b17314ae6a42702bd5126081b0a20baf6e60e5c32860ab36c2509f4def20946d700023794c0
  | 4, 0 => 0x8e2288348743419b5bfa50225bc316db56160f35523677324bc48636372f279136f7ee4a33275b17314ae6a42fba5f5b199ae2c41913137b11d2c18f0f6ad3410cd6537c0954422408d8c17604f5e192001e6825
  | 5, 0 => 0x8743419b56160f35314ae6a4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x72c474728d4511d1c638b947499cd481198a23a39675494dea11c5c63
  | 4, 0 => 0xa28a44839424ad1c64a38e64028a23051c63a29254a4d454a28a34a35454a39404a39414a49ca4a28a249b9424a28c54
  | 4, 1 => 0x731424a39464ad1ca4a39474051ca3
  | 5, 0 => 0xa39464051ca3051c63
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000a8014000000140028000000000044000000550088000000a801100000011002200000000004000000050008000000080004400000044002800000028005000000000008000000080000000001540000000002800000000004400
  | 1 => 0x2a8000002200550000000000a8000000a80144000001440288000000000500000005500
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe38e38e38fffe38e38e38e38e381c71c70000001c7000000
  | 1 => 0xe38e38e38fffe38fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb5e35a048bb6bb69b40a031211064bca54a18a4b16312914
  | 1 => 0xdfd4e9bfe75b449b5e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 22 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 22 0 = true)
def wireS (i : Nat) := if i < 22 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 22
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_155 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)], [(0xcccccccc, 30)], [(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_155 == dom_155) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_155 goalM u ys) : RunD dom_155 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_155 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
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
def RootG (s : Nat) := ((roots_155.map (· &&& dom_155)).sublists.all
  (rootCheck dom_155 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_155 roots_155 goal_155 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_155

theorem low_155 : Lower dom_155 roots_155 goal_155 6 := S_155.noCircuit

def dom_167 : Nat := 0x555500005555
def goal_167 : Nat := 0x151000005410
def roots_167 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_167 : Lower dom_167 roots_167 goal_167 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500, 2, 10)] (by decide +kernel) (by decide +kernel) low_155

def dom_171 : Nat := 0x5555
def goal_171 : Nat := 0x5410
def roots_171 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_171
def pairsG : List (Nat × Nat) := [(2, 10), (8, 12), (6, 14), (8, 10), (0, 4), (6, 4), (2, 14), (0, 10), (0, 12), (8, 14), (6, 12), (8, 4), (6, 10), (2, 4), (0, 14), (2, 12)]
def r1sG : List Nat := [0x2, 0x8, 0x6, 0x8, 0x0, 0x6, 0x2, 0x0, 0x0, 0x8, 0x6, 0x8, 0x6, 0x2, 0x0, 0x2]
def r2sG : List Nat := [0xa, 0xc, 0xe, 0xa, 0x4, 0x4, 0xe, 0xa, 0xc, 0xe, 0xc, 0x4, 0xa, 0x4, 0xe, 0xc]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x60606040404]
def goalM : Nat := goal_171 &&& dom_171
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8773d62f1d70052f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0141422221111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa0a1424b4654b9a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7cfef7652cdad32
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 15 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_171 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_171 goalM u ys) : RunD dom_171 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_171 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_171.map (· &&& dom_171)).sublists.all
  (rootCheck dom_171 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_171 roots_171 goal_171 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_171

theorem low_171 : Lower dom_171 roots_171 goal_171 4 := S_171.noCircuit

def dom_175 : Nat := 0x555500000000
def goal_175 : Nat := 0x151000000000
def roots_175 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_175
def pairsG : List (Nat × Nat) := [(32, 40), (34, 42), (32, 36), (46, 44), (38, 36), (46, 42), (32, 44), (32, 42), (34, 36), (38, 44), (38, 42), (34, 40), (46, 40), (46, 36), (34, 44), (38, 40)]
def r1sG : List Nat := [0x20, 0x22, 0x20, 0x2e, 0x26, 0x2e, 0x20, 0x20, 0x22, 0x26, 0x26, 0x22, 0x2e, 0x2e, 0x22, 0x26]
def r2sG : List Nat := [0x28, 0x2a, 0x24, 0x2c, 0x24, 0x2a, 0x2c, 0x2a, 0x24, 0x2c, 0x2a, 0x28, 0x28, 0x24, 0x2c, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x262626242424, 0x2e2e2e242424, 0x2e2e2e282828]
def goalM : Nat := goal_175 &&& dom_175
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
  | 0 => 0x3028b638ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdeeb635c04a2fb5d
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_175 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_175 goalM u ys) : RunD dom_175 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_175 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_175.map (· &&& dom_175)).sublists.all
  (rootCheck dom_175 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_175 roots_175 goal_175 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_175

theorem low_175 : Lower dom_175 roots_175 goal_175 4 := S_175.noCircuit

def dom_176 : Nat := 0x555500005555
def goal_176 : Nat := 0x151000005410
def roots_176 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_176
def pairsG : List (Nat × Nat) := [(2, 10), (32, 40), (8, 40), (34, 42), (8, 12), (6, 14), (8, 10), (0, 4), (32, 36), (6, 4), (46, 44), (46, 14), (38, 36), (46, 42), (0, 36), (2, 14), (32, 44), (8, 44), (0, 10), (2, 42), (8, 42), (0, 12), (32, 42), (8, 14), (0, 40), (32, 4), (6, 12), (34, 36), (8, 4), (34, 10), (38, 44), (6, 10), (38, 14), (6, 36), (38, 42), (2, 4), (34, 40), (46, 12), (46, 40), (38, 4), (46, 36), (46, 10), (0, 14), (0, 42), (0, 44), (34, 14), (2, 36), (32, 12), (6, 44), (2, 12), (34, 44), (2, 40), (32, 10), (6, 42), (8, 36), (38, 12), (38, 40), (38, 10), (34, 4), (46, 4), (2, 44), (32, 14), (6, 40), (34, 12)]
def r1sG : List Nat := [0x2, 0x20, 0x8, 0x22, 0x8, 0x6, 0x8, 0x0, 0x20, 0x6, 0x2e, 0x2e, 0x26, 0x2e, 0x0, 0x2, 0x20, 0x8, 0x0, 0x2, 0x8, 0x0, 0x20, 0x8, 0x0, 0x20, 0x6, 0x22, 0x8, 0x22, 0x26, 0x6, 0x26, 0x6, 0x26, 0x2, 0x22, 0x2e, 0x2e, 0x26, 0x2e, 0x2e, 0x0, 0x0, 0x0, 0x22, 0x2, 0x20, 0x6, 0x2, 0x22, 0x2, 0x20, 0x6, 0x8, 0x26, 0x26, 0x26, 0x22, 0x2e, 0x2, 0x20, 0x6, 0x22]
def r2sG : List Nat := [0xa, 0x28, 0x28, 0x2a, 0xc, 0xe, 0xa, 0x4, 0x24, 0x4, 0x2c, 0xe, 0x24, 0x2a, 0x24, 0xe, 0x2c, 0x2c, 0xa, 0x2a, 0x2a, 0xc, 0x2a, 0xe, 0x28, 0x4, 0xc, 0x24, 0x4, 0xa, 0x2c, 0xa, 0xe, 0x24, 0x2a, 0x4, 0x28, 0xc, 0x28, 0x4, 0x24, 0xa, 0xe, 0x2a, 0x2c, 0xe, 0x24, 0xc, 0x2c, 0xc, 0x2c, 0x28, 0xa, 0x2a, 0x24, 0xc, 0x28, 0xa, 0x4, 0x4, 0x2c, 0xe, 0x28, 0xc]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x60606040404, 0x262626040404, 0x2e2e2e040404]
def goalM : Nat := goal_176 &&& dom_176
def NN : Nat → Nat
  | 3 => 1
  | 4 => 69
  | 5 => 169
  | 6 => 29
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd76fe305
  | 4, 0 => 0xebdc0284ea866476e72f083fdea290a9da290c97d14f2c6dcd3c776aca0a7970c938df32c57934eac53715e5c507f8afc1c3a3a8b9dbd6c4b99283bbb15e0500ab4a23dcaa438195a9cdcb9aa83b31fca71301b1a5a33d76a002078e9dd34dee95afe9798fefb7ce8d2f09e68c3006b389aac2b38234c6f86dfd860a6dc6a0f0695c7ec660bcde236059f0045ff379bd5416aff250f04e3d4d22e50e4caffc554c9ebfb14c49860e3dd9c5b93c51d1493c26d63539b9480e37e08bd829ff0055248e60ab2140c305209227991f4f5f011c52a9351b53a6021aaa2c4b189f8f9c182f9165131a7b94105881820d0b8bdc08ce69680700389c0320fcfd02c46dd4
  | 4, 1 => 0xff461527f52475b9f36a5d79ef7d8f53ef77094e
  | 5, 0 => 0x6377059f61aa3a8860f1230a5fd4c31359bfb17c576c44145720b1b7559e627c554ff89353c446695281203050ebbd1c50905a8c4fcd11f04f74639e4e0046d94aedceac4ad2b23b4a4463a3476bda56453b665e41f46ecd3f6bd6263d41c96d3ce66bb13bde6171350e895c33c1e6a7333f032632b291a4325e7eab307aa0ad3007bb7c2c79e84a2b9fdc632a8891332a5b232e287ce286265277da25f7efa3223dc72920db406820cb32601c52a9351c26fae81b7639dc1b53a60217f5e8b417552aa11561050a132cfacf1160ddc9112826ac10a5f6ce0d465fda0cc8905f0bc4109f09c760b208a8b5860522ee820261ba3a0159b31600fa74a300477dec
  | 5, 1 => 0xcb1fe8ccc954a2b2c93b3226c7fd1268c74dd4cfc35d80e1c330f281c1821dfac142a8a6c0984fa1c0268f20bc90455fb9d76b1ab7d7d7e7b78f191db34f7c1db33a03d4b1a93e9eaffedfb7ac0bf34cabef454da9cdcb9aa6d62bc1a5792bfca4e4d4aaa0aebb51a01486c99c54ec089b04c193984a042698004df7975a2d78972ed88b96833e5f9623d7eb95717ad99445a1e2939898f79304faba909948f1908932fe8f8db1158f6b1d3b8cb527c88c83a207891d9bea81baddb580873c397c8ce38178d9ae5878b285c77823773d77a7cc1d757a2e407496914d705d0d966cdd488a6a5a76ce6732141a664f8eec662cfb1266248dda651c839a63fdd86e
  | 5, 2 => 0xff71340dfd29cdfafbee22a9fac8b2d7f3ab0b0ff1c9e76eefd671b7ef7d8f53ee1fcb43edd8af04ed698920ecc799e0eb34377fea3df07eea32e74fe6972ac8e6568ef1e588e348e41f9aa0e4083db1df68ac2ade69a8f7de1ff3bfdd77e686dd10009ddc7825fddbd39ba4d96802f2d78a43d0d7095bc3d68f79a5d688f3a0d636cb53d630454ed17cf52ed08a9c1fcde15322ccdd63a7ccd82582cbbeb87bcb390ccc
  | 6, 0 => 0xdd72ead4dabcf561d96802f2d9456f18d68f79a5d2ed3719c2e585f6c28cd7a4c1821dfaba375f73affedfb7aef6d577add82a4b8f6b1d3b7bc1298c757a2e40662cfb1261d03a915720b1b753a1b28f52830763528120304a21cfc93ed72c813743dafd265277da12a8842b0a72a17e03b1bcf7
  | 7, 0 => 0xd9456f18c59b7b69
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 39
  | 5 => 39
  | 6 => 46
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x12da263
  | 4, 0 => 0x129c34428028c868950051a0c90a0094d109b401290930e8028ca648500556884420068845064012a2bd428028ca686900519484a200b52992140145a2b42802ab45221004a7e84ca00a3291934
  | 4, 1 => 0x121a31528025344239003f68844200ab290934a329a211aa0274a5c85005294d10a007ed14884014653446802aca524d004a6484fa009729a2140146434428025447e85004a424c5200a2d10904
  | 4, 2 => 0x1455a92680274a6285005594d10a0094c908740129e344280253f424d004a68683a00a329ea14012a2b2428028ca4249002126203a00a2c908840129629268028b76885004a424c320095158214
  | 4, 3 => 0x156532428022b44219004a68b10a00a32149340152534428028ca6a85004a8cd10a00a2d148940129a21068022b44c65004a74d10a00ab31a2140121a294e8028b44271004a8cd14a00ab31a294
  | 4, 4 => 0x94d108540145a2b528028ca6085004a7ed10a0094fd4994
  | 5, 0 => 0xa3297a132b36545688568ca688432d194d10805a329a2122b46541688568ca427c9ad195114a55a32922126a02545424d004a524c3a55a329a21594d18a10eb46534425968ca76d10a80a2849884
  | 5, 1 => 0xb1465344ab4674a688568ca62849ad194d109d59515a2132a028c868a52d5194d10ad194d10985a32a1b452b45a21322168ca89090a8094849874a329a2e42b5e8ca6485405194c90a5194c54935
  | 5, 2 => 0xb14653442b4653f68856bd1688442d184d10885a329a2118b4653452916bd194d0faca8b09a29594d10990eb2a2b4421d69d194d10ad184d14885a329a2102b46521263d68b442203ad194f9a215
  | 5, 3 => 0x9509a210eb46534425d68ca68890aca88d1487594d108708b2a2b4422968ca6884fad194d12215b34653442b5e545688568ca68849aca8b09a215a329b3442b2a134521d653452943ad194d14975
  | 5, 4 => 0xa329a211eb4653968a568ca52949ad894d18a95a3290930eb46534628568ca68a542d194a53935ab29a2932b29a29421d6d4a68c50ad794d108750129a210e946521324d68ca8a849ad194a49875
  | 5, 5 => 0xb545a2110b2a2b45c85405594d14a519509a195a3296a926b46529424d6dd194d10aca68bd0875a32a3b442b5e8ca424d405194849a5195090935a329cb442b465314265404a6884525594d10995
  | 5, 6 => 0xb529a210eb5a8ca688568ca6884cad195118a95b529a294ea02aca6885274a8ad10ad19511a1959515a213ab6a54568856534421c32d194d14995a33653442b5e8ca686565346284faca6884f075
  | 5, 7 => 0xb55e53442b465343c6568ca688412d16884f885a32909322b45a21262168ca6884aad194d10875a329a3352b465213c4d6534421c0ad194d10a05a3297a126a02534421928cc68a4cad1948498b5
  | 5, 8 => 0xb54652126a0253f68a52bd194d10ad3a329493500d10880e946542688568ca84a4cad194d12a15a3294a532b2a2b4427d6c4a68a53ad194d13a159515a2126b4653442116534524c3ad198d10995
  | 5, 9 => 0x94d11210eb628ca524d65427ed10ad3a3290935a33da3142b46542426568ca88d10ad168c50885a32a4b442b4654068856534427c3aca68849875a329a3242b465345aa5653668843ad194d108a5
  | 5, 10 => 0x5aa3298a15a329a2116b5e534427d68ca68a90aca7ed14a15a329a2d42b2a2b46285404a7ed10a5194d13195
  | 6, 0 => 0x28ca424d0000a329493401465346285400094d10874014653462a5405194d109f500025456885000094d148740146534424d4000a2d108840146534524d4058a329a295016a8ca6885405aa329a29501465344279405194d17a15
  | 6, 1 => 0x5194d14a15a32a13452858057a329a21500028ca688500519509a215014654468a540519509a29501465345295405194d108750146534529d405194d1099501465456885405194d14875
  | 7, 0 => 0xa329a214a329a294
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000a001010000155542020000222204040000040402020000020201540001555402a800008aa80550000005500000000aaaa000000015400000000028a8800000005050000000008a8a00000001111000000000888800000000505
  | 1 => 0x2222000000004400000044008800000000010550000105520200000aaaa4040000044448080000080810100000000020000000200015540000155428280002aaa8505000045450a0a00000a0a14140000040428280000000050000005500
  | 2 => 0xa0000000a0014000000000022a2800022a2c545000000008a0000008a0111100001555622200002222444400004040888800000001100000011002020000020201515000015152a2a0000222244440001555488880000888911100001010
  | 3 => 0xa2a2000000014540000145428a800002828515000000000a2220000a22344440000000288000002880510000000000a0aa000000ab41400001555682800002a2a505000005050a0a00000808141400000404282800000000501000001010
  | 4 => 0xaaa00000aa01554000014142a8880000888d51000005510aa2000002021540000015402a8000002800550000004400aa0000002201540000004002a8000000000545400005454a8a8000088894544000145468a880002828515100001111
  | 5 => 0xaaaa0000a2a3555400014142aaa80002800555500004444aaaa00002223555400004402aaa80000808555500001000aaaa00000a0b555400001012aaa80000000555000005510
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x40000010920054d46f7c1abdbec2fdd42f601aac088229940e60182808800920509c0013f741d6f7fffc9fffffd3fff7fffc9fffffd3fff7bffc9fef6dd3ab506b5c0a95bec2f5004000001092005440611c0295b642f44021000284000220506b5c0a95bec2f5502b400a8408822100401c0011b640d4104a5c0811bec0d5
  | 1 => 0x201080000241010200400000109200540000000000000000f7bffc9fef6dd3ab506b5c0a95bec2f500401c0011b640d4000000000000000000000000000000000000000000000000f7fffc9fffffd3fff47ffc1abfffc3fff47ffc1abfffc3ffb45efc183bffc1dfa454bc103bf741dea414a0102a41010a0040000010920054
  | 2 => 0x800036000002c000800036000002c00ffffffffffffffffaf94a3f56a413d0a0840036010922c54dfef7ffffdbefefddfaf63ffec08be29cfa523f7ec003e288f8423f568003c080800036000002c004ba103e7c4003e20b45efc183bffc1dfa454bc103bf741de707bdc0a97ffc3f720509c0013f741d62010800002410102
  | 3 => 0x2b9083e542413d024be103e7d4923e744ba103e7c4003e200b8003e540003c0028509f6013f76dd62810836002412d020840036010922c540800036000002c00ffbfffffef6dffab5beb5fefd5befef55bab43efc408be214ba103e7c4003e204ba103e7c4003e200b8003e540003c000b8003e540003c000800036000002c00
  | 4 => 0xbc003e550923c544ba103e7c4003e2028509f6013f76dd60840036010922c540800036000002c000840036010922c540800036000002c000800036000002c000840036010922c540800036000002c000800036000002c00dfaf63ffec08be29dfaf63ffec08be296bf19fe7d7f77ff66bb183e7c6413f222bd09fe553f77dd6
  | 5 => 0xeff5bff7fff77ffeefb5a3f7ee413f2aaf94a3f56a413d0affbfe3ffee49bf2bafd4bff57bf77ddeafd4a3f57ad33d5eaf94a3f56a413d0aaf94a3f56a413d0abfdefffd7bfffddfbf9ee3fd6a49bd0baf94a3f56a413d0a0bc003e550923c54
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x43380a54a15c204faeb2aeadb6fcaaf922302e05a0dca86902300a04a05c20494108005001000006aed2e7abbea4dbf18cc2c1aa1e2053900c40418a1a005380ae92a6a9b6a48af1a292a621a4a48871ac82a4a916a08ab0ac82a4a916a08ab022102601a084886122102601a08488618c8280a81620029002100200a0040041
  | 1 => 0x514d515249035506d18f907045230416510d1050410304069cc7d1aa5e235790bed7f7abfea7dff19cc7d1aa5e2357909cc7d1aa5e235790104551024803550090879020442304104f784bdebb5c73cfefbaaefdb7fcaaff63382e55a1dca86f43380a54a15c204f412808540158200e412808540158200ee3baae75a5fca87f
  | 2 => 0xb087b42144a38c30100510004003040063382e55a1dca86f412808540158200e63382e55a1dca86faeb2aeadb6fcaaf922302e05a0dca86920202c0500d8a828002008040058200822302e05a0dca8692000240100808820dfffdbfeff7f77dfddefd9fe5f7b779effdff7fbffa7dff7ddcfd1fa5f235796ddcfd1fa5f235796
  | 3 => 0x514d515249035506fdcff5fb5fa3dfb6fdcff5fb5fa3dfb6514d515249035506fdcff5fb5fa3dfb6514d515249035506f18fb47145a38c36510d1050410304061c45518a5a035780bed7f7abfea7dff1bed7f7abfea7dff1bcc7f5ab5ea3dfb0304575034883dd209cc7d1aa5e23579010455102480355009cc7d1aa5e235790
  | 4 => 0xf3ffff77edfffd7ffdeffdff5ffbffbeddefd9fe5f7b779effffffffffffffffddefd9fe5f7b779ef3bfbe75e5ffac7ff1afbc7545fbac3e733d3e55e1dfac6fd1af9874457b241ed1af9874457b241e512d1854415b240ebef7ffaffefffff932757f07e8dffd69fdcff5fb5fa3dfb6fdcff5fb5fa3dfb6ddcfd1fa5f235796
  | 5 => 0xfdeffdff5ffbffbefdeffdff5ffbffbef1effd774dfbfd3e737d7f57e9dffd6fddefd9fe5f7b779ed1efd9764d7b751eddefd9fe5f7b779ed1efd9764d7b751e537d5b56e95f754f537d5b56e95f754f516d5956495b750effffffffffffffff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840400091010002040400061020001840400051020001440400041020001040400021020000840400000040000000c0000002000000040000000
  | 1 => 0xe00880828062020a01880428022020a008804188c20206008808180220100230408004d10200130408004910100120408004810100038408000a102
  | 2 => 0x2400e2028c008808488c2020e0288083806202
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 92 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 28 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 92 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 92 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 92 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 92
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
  | 4 => 62
  | 5 => 180
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf61d6d03f47f9c2df2973e66f084ebcaec9d8a3deb9c2178e487ce34e0d5a87ede83f0afdbd39ba4daf0bd50d9456f18d8320ed5d7095bc3d3851490ca8a01dac67f18e8c59b7b69c35f6814c2010cc3bf2e8d6cb841a29eb7d7d7e7b58eeb83b5646e80aaa54a50a54ffe4da42de438a2d925fd9623d7eb91f949c78f6b1d3b816728277bc1298c7aa3c163798516376edbdfa46e10ea06662cfb125a53925b53a1b28f528307634e0931564d12ea744a21cfc941d3be9937220a6f32a087b92b5a16a428b43898286d6350260f545f20fea5281b640c2910e46cfc0b89dd0809c760b20908df4908a8b58607a9b253042edf7900477dec
  | 5, 0 => 0x5113f9a94e4f4b854e0931564d497a904d472f5b4b05389d4a21cfc9471eeb6d4615bdcd45909d3943c997ca4376be084278ca713ff7bee03ed72c813d79586a3ce91b1b3ce666dd3c972be73bea649e3b3454bd3a5f3da73a4382033728be8c3677dc1a3493a2ea3369385531af75a2319172af2f3dca0f2b13c024298a2fbc28ed383828346dc227b2434b278a610e2664a5052251dd66216495ad1fd336281f950f771f089df51eb48afc1e0581f318dd0146167c81f915e03c0d155c8d3f1457b6df135909be12a8842b124dfbf41045286e0ddaf1d30d213eb10a72a17e0908df49087d07390748fa3c06c2d9e403b1bcf702d28e4a00cdc13b004c0d93
  | 5, 1 => 0xbfd9ce38be97019cbba96675b9336ff8b92e31d3b5913e77b3a3e120b1a01e74b0b951cdb0acc155afb38d32af86fed2aef6d577add82a4bac5b00f5ac0bb919a87b625aa8203baea62d776ba6130e28a42de438a3640df3a34a57bc9f9010259d0543429b4ce1c89a25421a978275fd935719a08fba1a448fa0640d8d04c7a28c6a931a8912e53c86717dc484cee4f583d8824e8384e4dc7f5b070b7e0e006e7cef55427bc1298c7b4f022f7a71b73d7a0c3593790b3419748e1da874064b227364819968e2efd26780ed10666241e4645e023161d03a915ea1fc755cdf85c957cf2e4b55642ee553a1b28f5388206b5283076351728feb5133951451234c19
  | 5, 2 => 0xffaf160fff830720fdb6ea1afd7e32fdf8657d95f6c8adcff61d6d03f47f9c2df39f068df178fad3f10c0b26f007c948eeb7c68bedc7c8aeedc0c510ed24a999eca219e4ec9d8a3debc7405ee97fda4be932bf97e8362cc0e7d523c5e7b720d2e71ebf28e0d5a87edd72ead4dd621777dc2c7e08d9456f18d91da631d7f5fcc9d693fccfd588cbe8d2ed3719d2ac9b42d2ab4d86d1deef99d1b98483cbb11798cb7fbc56cb48830fc9cdf2d7c8ce324ec5be0f43c59b7b69c47e1340c42b66f7c35f6814c2e585f6c28cd7a4c18ebb72
  | 6, 0 => 0xf007c948ed24a999d97ab5eac59b7b69c44c091a9b4ce1c886717dc47364819972c78a155fba8dea3ff7bee03677dc1a31af75a21b93d660
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6856cb7841411406c611b0c510285b61b6c41181643840196cc61d1627dd8d11437056c115b1401450d8605804618
  | 5, 0 => 0x1451490c51431052431173011c060514124340d1c50053582cf0c134310510b3c11452c51db58324500515260514115b
  | 5, 1 => 0x15b00b10400e1452c31510453ce2c53db60401710500f2d43c01450540053cc14b6c014314b14f15514114514044b3c5
  | 5, 2 => 0x3cf0000c52c52c41530c51453cb0c01416000c11814860054812921142c03870c01021443c0201
  | 6, 0 => 0x45042041145041041141
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 4 s ws hint
  | 1 => checkCutEntry dom_155 roots_155 6 s ws hint
  | 2 => checkCutEntry dom_167 roots_167 7 s ws hint
  | 3 => checkCutEntry dom_171 roots_171 4 s ws hint
  | 4 => checkCutEntry dom_175 roots_175 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_176 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_155 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_167 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_171 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_175 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_176 goalM u ys) : RunD dom_176 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_176 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 69 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 69 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_168 : ∀ i, 168 ≤ i → i < 169 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 168 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 169 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 29 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 29 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_176.map (· &&& dom_176)).sublists.all
  (rootCheck dom_176 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_176 roots_176 goal_176 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_176

theorem low_176 : Lower dom_176 roots_176 goal_176 8 := S_176.noCircuit

def dom_178 : Nat := 0x5555000055550000
def goal_178 : Nat := 0x510000055100000
def roots_178 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_178 : Lower dom_178 roots_178 goal_178 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000, 20, 22)] (by decide +kernel) (by decide +kernel) low_42

def dom_183 : Nat := 0x5555000000000000
def goal_183 : Nat := 0x510000000000000
def roots_183 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_183 : Lower dom_183 roots_183 goal_183 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000000000000, 52, 54)] (by decide +kernel) (by decide +kernel) low_41

def dom_184 : Nat := 0x5555000055550000
def goal_184 : Nat := 0x510000055100000
def roots_184 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_184
def pairsG : List (Nat × Nat) := [(22, 30), (48, 52), (16, 20), (16, 24), (48, 56), (18, 26), (50, 58), (54, 52), (62, 30), (60, 56), (62, 58), (60, 28), (60, 52), (22, 20), (16, 26), (48, 58), (16, 52), (18, 30), (16, 56), (18, 58), (16, 28), (54, 30), (22, 52), (18, 20), (22, 26), (54, 58), (18, 24), (50, 56), (48, 24), (22, 28), (50, 52), (48, 20), (60, 58), (50, 26), (60, 30), (62, 52), (60, 24), (60, 20), (62, 26), (62, 28), (62, 56), (54, 20), (16, 58), (16, 30), (18, 28), (48, 26), (22, 58), (18, 56), (50, 30), (18, 52), (48, 28), (54, 26), (50, 24), (50, 20), (60, 26), (54, 28), (22, 24), (54, 56), (62, 24), (62, 20), (48, 30), (50, 28), (22, 56), (54, 24)]
def r1sG : List Nat := [0x16, 0x30, 0x10, 0x10, 0x30, 0x12, 0x32, 0x36, 0x3e, 0x3c, 0x3e, 0x3c, 0x3c, 0x16, 0x10, 0x30, 0x10, 0x12, 0x10, 0x12, 0x10, 0x36, 0x16, 0x12, 0x16, 0x36, 0x12, 0x32, 0x30, 0x16, 0x32, 0x30, 0x3c, 0x32, 0x3c, 0x3e, 0x3c, 0x3c, 0x3e, 0x3e, 0x3e, 0x36, 0x10, 0x10, 0x12, 0x30, 0x16, 0x12, 0x32, 0x12, 0x30, 0x36, 0x32, 0x32, 0x3c, 0x36, 0x16, 0x36, 0x3e, 0x3e, 0x30, 0x32, 0x16, 0x36]
def r2sG : List Nat := [0x1e, 0x34, 0x14, 0x18, 0x38, 0x1a, 0x3a, 0x34, 0x1e, 0x38, 0x3a, 0x1c, 0x34, 0x14, 0x1a, 0x3a, 0x34, 0x1e, 0x38, 0x3a, 0x1c, 0x1e, 0x34, 0x14, 0x1a, 0x3a, 0x18, 0x38, 0x18, 0x1c, 0x34, 0x14, 0x3a, 0x1a, 0x1e, 0x34, 0x18, 0x14, 0x1a, 0x1c, 0x38, 0x14, 0x3a, 0x1e, 0x1c, 0x1a, 0x3a, 0x38, 0x1e, 0x34, 0x1c, 0x1a, 0x18, 0x14, 0x1a, 0x1c, 0x18, 0x38, 0x18, 0x14, 0x1e, 0x1c, 0x38, 0x18]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x161616141414, 0x363636141414, 0x3c3c3c141414]
def goalM : Nat := goal_184 &&& dom_184
def NN : Nat → Nat
  | 4 => 7
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdccce0e193489996836a64f97be7ac096fd4b8f844437c81237c121a
  | 5, 0 => 0xd4b46e20885bc74249750c3f1b639f59
  | 6, 0 => 0x80435481
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x54314a64046432486544a94149764496544
  | 5, 0 => 0xa4314065434a643150a9644
  | 6, 0 => 0xa6434
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x15554000000000002aa200002aa200005544000044440000aa880000000000015400000154000002a8000000000000050500000505000008888000088880000015400015554000002a8000002a80000011000000110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbefd23ffda209fd2effbd3ff6fea3fe1effbd3ff6fea3fe1aef903ff4a201fc00c4001fd00001f000c4001fd00001f00cfc843fd23603f81efbbd3ca6fea25e1f3bffe02ffffe0fff3bffe02ffffe0ff10042c009015c01e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4202c5094a4d96d2f7ddfdd73f3ecf795249ed470b2ec7714200c5010a0c8650f7ddfdd73f3ecf794200c5010a0c865038a71aace0f3398710496c47032ac561bdff3afef5f379af08220228c0c1308608220228c0c13086
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x12040640800a10312206184043080051010000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 11 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 11 0 = true)
def wireS (i : Nat) := if i < 11 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 11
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
  | 4 => 19
  | 5 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe19d389ea3cc57fe721219ad99d21e8d792037ad0829756b885c8f9b1c12cabadbe36719ac87abc804354817d449d9671d697c067d93e874edaa11c36956c5d2e0e3b872c031d19082b6fe3
  | 5, 0 => 0xf52f55edf196ddbee22452bedba052e9d17892c4c6384ebcbef61b9eb47f0060b3ba5644a9a8b9ea9a7d1ff292b007fb870016488410a05683846e03804354817311dc515b42059b54b408ee352a260a1d657e210c380561
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5a530449a9246176858
  | 5, 0 => 0x1311031030000302110010
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 5 s ws hint
  | 2 => checkCutEntry dom_178 roots_178 6 s ws hint
  | 3 => checkCutEntry dom_183 roots_183 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_184 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_178 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_183 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_184 goalM u ys) : RunD dom_184 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_184 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
def RootG (s : Nat) := ((roots_184.map (· &&& dom_184)).sublists.all
  (rootCheck dom_184 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_184 roots_184 goal_184 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_184

theorem low_184 : Lower dom_184 roots_184 goal_184 7 := S_184.noCircuit

def dom_187 : Nat := 0x55555555
def goal_187 : Nat := 0x55105410
def roots_187 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_187 : Lower dom_187 roots_187 goal_187 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55550000, 8, 24)] (by decide +kernel) (by decide +kernel) low_171

def dom_189 : Nat := 0x5555555500000000
def goal_189 : Nat := 0x510151000000000
def roots_189 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_189 : Lower dom_189 roots_189 goal_189 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444400000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_47

def dom_190 : Nat := 0x5555555555555555
def goal_190 : Nat := 0x510151055105410
def roots_190 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_190
def pairsG : List (Nat × Nat) := [(2, 10), (22, 30), (32, 40), (8, 40), (34, 42), (48, 52), (8, 12), (16, 20), (8, 24), (6, 14), (16, 24), (48, 56), (8, 10), (0, 4), (18, 26), (32, 36), (50, 58), (54, 52), (62, 30), (60, 56), (6, 4), (46, 44), (62, 58), (60, 28), (60, 44), (46, 14), (38, 36), (46, 42), (60, 52), (22, 20), (0, 36), (6, 30), (2, 14), (32, 44), (8, 26), (8, 44), (0, 10), (16, 26), (48, 58), (0, 24), (2, 42), (16, 52), (0, 20), (32, 52), (8, 56), (18, 30), (16, 56), (32, 56), (8, 42), (0, 12), (32, 42), (8, 28), (18, 58), (16, 28), (8, 14), (0, 40), (2, 26), (34, 58), (32, 4), (38, 52), (16, 4), (18, 10), (6, 12), (34, 36), (8, 4), (34, 10), (54, 30), (48, 40), (46, 30), (22, 52), (50, 42), (38, 44), (18, 20), (22, 26), (54, 58), (18, 24), (50, 56), (46, 58), (6, 10), (38, 14), (48, 24), (22, 28), (50, 52), (48, 20), (60, 58), (22, 14), (6, 36), (38, 42), (50, 26), (6, 20), (48, 36), (2, 4), (60, 30), (34, 40), (62, 52), (60, 24), (60, 20), (46, 12), (60, 36), (62, 26), (22, 4), (62, 44), (46, 40), (38, 4), (54, 36), (46, 36), (62, 14), (46, 10), (60, 40), (62, 28), (62, 42), (60, 12), (62, 56), (54, 20), (32, 58), (8, 58), (16, 58), (0, 14), (0, 28), (8, 30), (0, 42), (16, 30), (0, 56), (2, 30), (0, 52), (0, 26), (0, 44), (2, 58)]
def r1sG : List Nat := [0x2, 0x16, 0x20, 0x8, 0x22, 0x30, 0x8, 0x10, 0x8, 0x6, 0x10, 0x30, 0x8, 0x0, 0x12, 0x20, 0x32, 0x36, 0x3e, 0x3c, 0x6, 0x2e, 0x3e, 0x3c, 0x3c, 0x2e, 0x26, 0x2e, 0x3c, 0x16, 0x0, 0x6, 0x2, 0x20, 0x8, 0x8, 0x0, 0x10, 0x30, 0x0, 0x2, 0x10, 0x0, 0x20, 0x8, 0x12, 0x10, 0x20, 0x8, 0x0, 0x20, 0x8, 0x12, 0x10, 0x8, 0x0, 0x2, 0x22, 0x20, 0x26, 0x10, 0x12, 0x6, 0x22, 0x8, 0x22, 0x36, 0x30, 0x2e, 0x16, 0x32, 0x26, 0x12, 0x16, 0x36, 0x12, 0x32, 0x2e, 0x6, 0x26, 0x30, 0x16, 0x32, 0x30, 0x3c, 0x16, 0x6, 0x26, 0x32, 0x6, 0x30, 0x2, 0x3c, 0x22, 0x3e, 0x3c, 0x3c, 0x2e, 0x3c, 0x3e, 0x16, 0x3e, 0x2e, 0x26, 0x36, 0x2e, 0x3e, 0x2e, 0x3c, 0x3e, 0x3e, 0x3c, 0x3e, 0x36, 0x20, 0x8, 0x10, 0x0, 0x0, 0x8, 0x0, 0x10, 0x0, 0x2, 0x0, 0x0, 0x0, 0x2]
def r2sG : List Nat := [0xa, 0x1e, 0x28, 0x28, 0x2a, 0x34, 0xc, 0x14, 0x18, 0xe, 0x18, 0x38, 0xa, 0x4, 0x1a, 0x24, 0x3a, 0x34, 0x1e, 0x38, 0x4, 0x2c, 0x3a, 0x1c, 0x2c, 0xe, 0x24, 0x2a, 0x34, 0x14, 0x24, 0x1e, 0xe, 0x2c, 0x1a, 0x2c, 0xa, 0x1a, 0x3a, 0x18, 0x2a, 0x34, 0x14, 0x34, 0x38, 0x1e, 0x38, 0x38, 0x2a, 0xc, 0x2a, 0x1c, 0x3a, 0x1c, 0xe, 0x28, 0x1a, 0x3a, 0x4, 0x34, 0x4, 0xa, 0xc, 0x24, 0x4, 0xa, 0x1e, 0x28, 0x1e, 0x34, 0x2a, 0x2c, 0x14, 0x1a, 0x3a, 0x18, 0x38, 0x3a, 0xa, 0xe, 0x18, 0x1c, 0x34, 0x14, 0x3a, 0xe, 0x24, 0x2a, 0x1a, 0x14, 0x24, 0x4, 0x1e, 0x28, 0x34, 0x18, 0x14, 0xc, 0x24, 0x1a, 0x4, 0x2c, 0x28, 0x4, 0x24, 0x24, 0xe, 0xa, 0x28, 0x1c, 0x2a, 0xc, 0x38, 0x14, 0x3a, 0x3a, 0x3a, 0xe, 0x1c, 0x1e, 0x2a, 0x1e, 0x38, 0x1e, 0x34, 0x1a, 0x2c, 0x3a]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x60606040404, 0x161616040404, 0x262626040404]
def goalM : Nat := goal_190 &&& dom_190
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 40
  | 7 => 39
  | 8 => 10
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2ea81149
  | 5, 0 => 0xf4a7c461dc003f03d5f5d7fcba47b660a7fa6aa48f52e54689487e3f
  | 6, 0 => 0xfb54ef44e7ef69dddd1515ead8b49307d38d5320c5e99bfec2952537bd7b960bb2bb88e9b1caadcda358806e9e21ffda99c6162d8e9681408e67de357444c898738fd9aa6e90e61e693fc9ea67a26a9a62c562405ec2912a5b34e73455bdd33c559ea9bd4f1cb44d41a9607c36faf50636956fc12df6371828682d621db558461d8bfcc61d48dc5016180883144339ca1397d12f0c7e64e60ac6855104dcb20e
  | 7, 0 => 0xff35a748fc0dce55f36f1f65e1bd88b2d2c4f68cd0f31148ce14dabfccad6bd0cb100c80c79a7315c6330426bea2891abd4a6355b6cffbabb28a5633af3f809faaf9db27a517026295b3f9e78c218fa677aaa1ac719696316fec06cc684a53f466a0421165eb53235520dbb95242a5304696c34b41782dc64082b7d029eee8cc29573de420e937f115384fb30fcbd32f0717cd5806c62254018fa1c0
  | 8, 0 => 0xf9219bcdb9f5ec8eb88e7d9fa92b7524a4e5cfac3460b32e20b8053b1a3d9d9112ad228502274ca8
  | 9, 0 => 0xc99170a
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | 9 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xccdac4
  | 5, 0 => 0x69682055882082bb620815d310602eb376ad7376b04bbcddac5
  | 6, 0 => 0xe6af5621b9a620816d5e0c405b9ac5e2c6d5e2c30db9abc5836e6af161d81a8b0c05d5e2c505b578b100606b376b17dabc5ac6d5d8940581abb1005feaf1619b57a35886
  | 6, 1 => 0xd460c20581abb1065e6a0c411b9abb1066d4a2c205b578bd816eeaf4621bbcd31046d4588205b9abc5856d5e8c405b9abb128606988205758bd22c6d5dcc405b57a45836
  | 6, 2 => 0xd62f4621b59bc5866e6aed621b9a8b1246e6b17621b57a31066d5e2c419b57a41886
  | 7, 0 => 0x6af48b58c0ef35762181abc5880b001abb1015e6af16202fcd5e2e6b1c1cd5d880b039abc5ac607f57a458c0d5e9161981abd23063001abc586507f9a8b08c0d66f48b181cd460c23039abc5866
  | 7, 1 => 0x6af48b02c0e6af162581cd458823001a8b081506af17302c0e6af4621800e698822839a8b0816073577310dcd5e2e605c1abc60c0b039abc188606af28b02dcd5e2e629c1cd5e2c53001abc5805
  | 7, 2 => 0x1cd5e30731c1cd5ed1637359bd22c706af48b10dee6af1731c00d5e8c42f357a45887
  | 8, 0 => 0xe6af1831b9abc588606af160541cd5d885e6af160581abd22c5e6af48b181cd45845e6af1731bfcd5e2c6
  | 9, 0 => 0x1cd5e2c5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000aa00aa0140014001400140028002800000000004444444444444444222222222222222215541554155415542828282aaaaaaaa85050505050505050a000a00aa00aa00015401555555555402a802a82aa82aa805500550055005500a000a0a0a0a0a0000155540001555400000002aaaaaaa8000000055005500
  | 1 => 0xaaaaaaaaa0a0a0a15555555540014002aaaaaaa82828282d555555500000000aaaa8888aaaa88895554000155540002aa82aa8282828285505550505050505aa00aa00aa00aa015401540140014002a802a80028002805500550000000000aa008800aa00880141414141555555568282828282828285050505000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x89fe6fd01020110049100c1bec11480001fe6fd0102010000000001bec00000001fe6fd0102010000000001bec000088036ffa6be6fff6eb102101ae77421377fc90059419000914efdefe5188bdecfffe01902fefdfefffffffffe413fffffffc00102f6f5b6bf7ffffffe011fffffffc00002d0d194bb7ffffff4001fdfd00880000000000010049100c00001148fffe01902fefdfefffffffffe413fffffffe01902fefdfefffffffffe413ffffff7601902fefdfeeffb6eff3e413eeb70002019002e2c6a448000000a4120202fdec0ac22ac0e093cfcf9d9fce30b35dfff800100a624b2171fb77bde01077cb00880000000000010049100c00001148
  | 1 => 0x7fffff7fff6fece048842bfff8a360007ffeff59db4de8e0488421fef8834ffffffeffd9dbddfbfffffff5feffdfd0007ffeff59db4de8e0488421fef88348a13fffffffffffefb306361bfff4eb30213f53dd53f1f6c3030626031cf4ca20003ffffd2f2e6b448000000bffe0202fffdfe6ffd1d395bb7ffffff5bedfdfd0089fe6fd01020110049100c1bec11480001fe6fd0102010000000001bec00000089fe6fd01020110049100c1bec11480001fe6fd0102010000000001bec00000001fe6fd0102010000000001bec0000fffbffffdaf2efb579fb77bdfffe77cb0003ffffd2f2e6b448000000bffe02020003ffefd090a494080000001fee0000
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6ae0ac2a9123ca96616a20bf83a457434ae0a42210228094406a200b83a4024240000020000000800000000a01200000abbc4c0811b0e656235521758a4552135443b3f7ee4f19a9dcaade8a75baadecb51f5bddefdd7f6bbf95dff47c5bfdbdaffffcdbbbbbff5f77fff5f5aadd7fdfa51d5848a1917e4a2395d1f408495d1daffdfc4ab1b3fe5e63fff1f58acd5f5f3ae2af9fdf6fcb37fd6a2eb5f696f7e330020b9dcf4d4b23bd000eb47412f5a1100203954e4c01219c000e007412a0a01ae2a7975e6e8135dc6a2e01f696a2e24120dff62ce0c0cbf4c7011b4f30b25d2ae2ac9b9b2bcb17756a24b5a29477c32ae0ac0a9123ca16616a20b582845743
  | 1 => 0xdffff7f77efeb5fddeffff4bffffaafedffdf76674f6b4fccafffb4bdfef8a7ef51d5b6ce5d57eeaab95dbfe5d6bdd3dd51d536464d434e88a95db4a5d6b883cbfff6c09d3bfff762b7dfff5bacf5fb3bedf2009d31f3f340b38fee4b0cf4da2dffff7f77efeb5fddeffff4bffffaafee51d5868a1917eca2395d1fe09695d1deffdfc6ab1b3fede63fff1ff8bed5f5fcffdf46230b2b4dc42fff14b8bed0a5ee51d5868a1917eca2395d1fe09695d1dc51d5060209034c80295d14a0969081caffd6c0891b3fe56237df1f58acd5f137ae2afbfdf6fcbb7fd6a2ebff7b6f7e35ae2a7b75e6e81b5dc6a2e0bf7b6a2e250000324444400a088000a0a55228020
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x308380000018410000000c206000000610200000030808000001840000000082000000002100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x260820000013040c0000098204000004c1000000024082000001204040000024202000000e104000000708180000038408000001c200000000d10000000060800000002841c0000014208000000a101
  | 2 => 0xc46102000061308100003090408000180c20000004261000000203880000010184000000806200000040210000000240404000011820a000008c104000002888080000140404000009a208000004d103
  | 3 => 0x20261000000e230810000709840800038482040001c061000000e028810000700c40800038062030001c031000000e0108000006898400000340620000014269020000a130810000500c4080002806201
  | 4 => 0x980610000049240804000b12040200058512010002c28100800122308140009118408000484c2040002426100000121208100009018400000480a2010002403100800120108000008898400000440e200
  | 5 => 0x1182610200055240804002a8244020015091201000a84810080054048804002a0144020014490201000a246102000510388100028118408001400e200000a0069000004d2308100026898406001300e200
  | 6 => 0x22a0310080114124804008a090402004500a2010022803100800d101881000688044000034048204001a00210000095048804004a80c4020025012201001280310080090134810004801c4080024006201
  | 7 => 0x2320500c60318254063018c09203180a6012240c05300900c602940488c3044a024261822500e018c10a80909860054038023000b118031820584c008c00008a890402004540a201
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
def wireS (i : Nat) := if i < 32 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 32 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 32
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
  | 5 => 49
  | 6 => 619
  | 7 => 357
  | 8 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf4925ec1e4bf2d89de4c8adbd97019dbd6ab158ad0f31148ca6b69b2c6330426c574222abf6f3454b6cffbabb4b59fdcaf97ba67ab009388a89d1202a2a3cd8e9e60c70796f0350990e5ce028e79fc6585b941a97faedaa27d4bbfbb7adee8f57a185ea576836e0b6fec06cc6e999a2864fff68b575b0a905520dbb94ebbd1e743ad0fee3cddbbc13a3ec2a539bc85cb376bc1b72dd90b982b058a9024fb238923bc8f0a1a22eb6d15384fb30fc5e9700c99170a0c7e64e60a4c3f720902904a06116f74
  | 6, 0 => 0x187edffb1847781e17241abf16e80b8316a637331686284a1667de5415ed061215cbf4fa14bc53df14352e03139ba3231352fa2212ad3b8312ad22851295a8a612686fff12612c2310faba97101518830ffd05e50fd0ae780fa5d8650f5f64480f3428470ef8d5c00eeed6aa0ee07b460ecf98c20e28f44b0de22c090d603d620c99170a0befcb440a9a2de40a0caa5309e0b10209c9375609b254dc095213f908e46fa307f3c53507c11244077a356d07231fcf0667bb34060cb5bb0565f009055c6c6904ef2b3004206e24040f8ba00378f852033a0bce026f5a9002274ca80207034501ce68ed01c0d476019973150192db4400c5ae450071b204005dde9e
  | 6, 1 => 0x31f2a49931d4467731d2fed63190d37a30d5410e307ad911300ad86e2f38fbc72f1584722e8dbe782dbc655d2d7a7f0b2d760fbf2c1480352bc5e5aa2bc532f62a36f6b42a00716729eee8cc29c73b302974a2ed29573de4290dabdd28e1c41028b3edc0287a5d622842a57027965c082759ec6026e8400426e27fed25c4d10b25bacbef252efd7523d56a7923919e25238cb19c230ecf5a22dcd63a22d810bd22c72bd0226ff65b22599ba021218dda20b8053b200097081ecc4edd1e8c3ebb1e51df251e1776901e03f1c71d8222621cd466ac1bcd7ad21b86b2901b4c742c1b4c5b2e1a7efe611a46889e1a3d9d9119e6988f19aa5ef619a226b619116448
  | 6, 2 => 0x4a82b9ea4a2dee0b49b99b61498d43f44921f07948b25dcc482ccf6f477f4a39463f7de1460647aa45f541c145e8489345b3af67446cb854444ae9434423870443ec816f43934ea7437f18d34265bb0d41d4ccb3417d01fd41782dc64121e2c040d54fd84082b7d04006ea253fdde18c3f6de0e93e4a42cb3e40823c3db4a2363da32a103cee3b223cddbbc13cc0757d3bfcca273b7e7b7c3b2fb92e3acae8d13a7cbc833a74d7a73a3f1a5739710a17396379e23870b4583832c1f2381c1c0337dd65dd37936f5337882cec37868d63372806df36fbc46b36f9648336bcf4db3685401835c9918835a9c82d34b5543234758a093460b32e32953c8431f73070
  | 6, 3 => 0x64e2918263f6c8726378b9b26363fc71631877f663118d4862d5736962c09cc362a401bd624458a761ff3aec60c06cd46062937e5f995efd5f4fc9105eb73ad95e8fcdf15e8bc7095cf26ea15c748b8f5c4bbda05c4358d95bf7e2505baced635b5ef81c5b2d49ee5af865755aa387555a5cd8a85a113365597cd536590e81e05909f39e58f064ae584d026e583577ed58156647578ba09056f97eb95669f0b8563be7a555c76c0e55a2865c559d74af5552cecb55482c7854edfe6e548f5ffa53b3bf6353941fb45340f9425325b9b15314d72d5084eb3b5035273d4ff924524f42ab284f2cc5764e273e574d9caefc4cbdcfac4c49e4e84bc103c44aaf1157
  | 6, 4 => 0x81d8cf8980d575de8090e75a8052aa1b8001b3698000ff177f3d29077f3b1cb87d991ba47d908d537d8bc7d67d0fc89c7d02fd497cbe872b7ca02d3b7be28f4e7af2d96f7aca7e837a9cd6fe7a48431479f69810796ac99678a651a6788c05df7835483c7828318377f080747705731576d1c53b7664350b76034a8c7600124775eeda7b759a9bf975644b207548ab18752c2745751c6fcd74c0177c7454483f739fead3735bf56b73137a4b71dfbc76712ddedf704fa6086fec06cc6fea81ab6faace356f3e44116db9e1586d7f859e6c73d81e6ad93ef06a0a0f766943492b68718a5b684a53f467d1f00766a04211666cfa856624993565eb532365007d2a
  | 6, 5 => 0x9c87b3a09adcaa209a95a8c59a69a1a59a2414b499f9bf6b99cb3bf5995e3255992166469904497598fa2f7998d726d198a8847598a02c6f978c849c95f5ecdc95959ff7957c94859515ef0c94cba5689442e2f49419adad93d9543d93d3a2d693a1c48b938d2eb9937203e19313194d930e45b792fd6333928461009283265892585dd990f8d48d8fbdb1968f64bbe48e732c768e495c108df030768db093b28cfc241f8ce77c238cccf0268caae7898c218fa68b9126ce8b4597c98af8c0fc8a03b69889f8edd289c6d71089be5dcb8906aff28868c56f8767d63f86fa538285c73d8685c24068842a263e840af4fd8304813282fc48eb82df977f82707a71
  | 6, 6 => 0xb9eb7105b9bd9493b961ae38b8c070b1b892ab0cb88e7d9fb7076a2eb6de08eab5d61797b4a8a382b3ee5192b3b32d8cb366c638b365bf1bb2fa3c6eb2cb9a12b28a5633afd3cab4aeeebb05aed87ccaadd970caadc4da28ada26d5ead9e12c2ad850855aca7769dac5e3149ac31d9dcaaef82ffaab238f0aa88688aaa748a23a9f29b7ca92e4470a92b7524a80334eaa7ba7c0da7b66f08a7a461b3a71ab1d4a6ef8d17a5cbf150a5b43c6ba560b7c8a5426e99a4e5cfaca4cb1d88a4a7d1e9a403bdbda3aa2b72a3583023a329c58fa304cd06a2921aa7a2330152a204a358a1ae35509fb81c989f13d37a9ebe860b9e9d5b149dac648b9d1f5e889d148258
  | 6, 7 => 0xd446f011d41a98a4d3d2c530d38edc68d35a8fe7d318a8b1d26519f1d1122e91d040244fd00b47e1cf7e0b2cced30339ceb6ec80ce5bb87ccce21dc7ccb0eb11cca8eea7cc470fa1cbf5fd9dcbcb59e1cb2c56d9cb100c80caeee9dcca20aa4dca1827d6ca0ef032ca0de3f7c9e179d8c86d9871c85ee1aac8515175c79a7315c77c1925c693857ec68146e6c67464f6c654ef79c5aacc6ec4bdc68fc4b55678c46fbcb5c285a720c2313dc9c1c77750c0dd1bd4c0cbe599bfc30985bf6ffabebf658436bf21d3b6be6ce4c8be3b8545bce40726bbd14aedbbc139c4bb94e257bb8eaa15bb39a005bb298edcbade4529bab30a89ba2f32a0b9f5ec8eb9eecfd8
  | 6, 8 => 0xedb1f205ec8c8f9cec781e65eb89e088ead69ea0ead2e0b9ead172f4ea9ac4f6e9a5f633e926e38fe916f631e826b1d3e82492e3e7e3eda8e7765d78e7453394e742af5be7033ddae6722318e5922396e58f5743e56670ace4c70bede4b543a1e4aca4ebe4a3214be4905defe443bfeae3e3201be31c7c88e2f1e4e3e2d5dab1e1bd88b2e18530b7e0d2b2b9e05d5bc7e02c2911e025acc1e01f0c36dfdb1ed4df87792adf8163eadf503134df262fe6de9797cfde92d252de3f82b9dd3c44cadb7ac9b0dad01f44da7099d7da51f257da47410ad9d1d6f1d9d0b7cdd9c1d2f0d980993cd91bc8dfd8c18a68d7dfa6e0d7b26a7ed7071cc3d52a7463d5015ac6
  | 6, 9 => 0xffa74304ff5b8902ff520562fed6b6c1fea8ad87fe8377dafdfd34e7fd989407fd5a4d37fcd7e977fcbaf3b4fc616169fc44c8b7fc3f010bfb15fe8dfa2cb615f9638ec2f94a3a3ef9219bcdf8d5b6f3f882a432f879feacf8338ffdf7cdb544f74144bcf704b2b9f5f202e6f582c2c8f53c4eabf51dec03f4bd65a9f4ac8325f4184c1cf2d7a8a4f20a1893f1da8a92f1d5801bf0fad623f091a75bef620f39ef206f5fee358b8cedd0af98
  | 7, 0 => 0x2bbef35b2b6896532a7fdd4329e206dc29c2915f29186e5428b7b11127dd5e9b26cc10b625351936244abdba22dd9ca4226651e72051a90c204ce38f1ee62d651e20ac6f1e19899d1dec13431c5beae01c004cf21a9e1ee919b565d919a66dcb1943b97d185a2a2b18164568175bf37816463ad9163958e91619e36c15e07c8a15ae8ff1156fc06112777e3312461eb0118c6b4311327c0e11100f440fc70db20f9f7bc20ec7ac510df60a700de22c090d603d620d4089fe0c99170a0c8f8ce20b281df30b12039908ce59ae08579eff083b58230838bf6e080f00b607715fa306c15cd705ae739b059b0b8a03b345850381888d02587f5e022c27f101ad06c9
  | 7, 1 => 0x5719467856f90c6b54c0ecfc54a1a601547c4b6f5468780952feffc1528e114551a32d725157cf37511f93eb509a8c835089a9ff4f6fd5cb4f6c36f74e0866dc4df35b904d54d3a94c8498174bd84eaf4bbb3c214b4bde274a70dfc049656ec4490f2e314822e58747fdffd544fabd9644f41d0b420539b5420074384014b6a64003d4223ea55e613e55aa113d76e5f83c2f2c4e3b4d48c63b0dd7453a7cbc833a74bea93a5fb8e9389af75a370f05cb36fe234736fc7e4e36c831cd36864a9734ab6a4a346e472e345551e23430462c3429a5a13330c95131c95a622f6c03422eb68aad2e5c8bc22e57c6452d8b32a72d4f1bbe2d26624a2d0b3c932bcc8390
  | 7, 2 => 0x879923f1876dc0a487271ee186fa53828634cdb685fd3e0485dd984184dfda7984a4a2648337133a8239f0c381b7988c818518767e7f6fcb7deca0477db42a847d543a757d1800dc7cb5547f7b62296b7a55ad69793996e07878e1b3776ab97b76e7eac775cfcb6c7589c4fe7557c26474685c7d7351a58f72b13d5d728c1fc3725c7890724e1d2c723d3aa86e9142d06de239ec6db4f8616d4e52e86c5211896b2eb42a6a90c1b569ab8c82696f52e967f61572677ee24866acff7666a7adb46546c2d96505540265007d2a6314e4ea616ad6cd60bfae8a5ea56f395e948cb55e1f4b135d844b105cb7dc245c4358d95aa8de4d5a72549f582b078f581a250b
  | 7, 3 => 0xaf57cabfae1cb33dadf05bd0ad9b8ff1ad39bea2ac1fffb2aaca5296a9ad1fc7a962e3a7a921514da904a889a8270bc2a79128eaa67e7151a650ab2da62ee4aba4eaa3e3a4e5cfaca48f84a6a403bdbda2c7f440a21ca4bba1958652a02e17639eb9aac29e8d53559d4afa529cf12cd89bfd17b49b89bde99a74054a9a47addd99ffdb2c99f2e1fe97a135e5979de81296c7b56e95ba35b495aa51e39578a35a9560467f9409aec993e87af793787a54928f593e9196cede916e546f9141f5f090f8d48d90cb0ee88f166cc68e9b850a8d6e134d8ce244d38c8569708c7b4dc38c26b56e8be7ff488b32a04a8b03fdee8ac78e46893272f188911e0387e10ff6
  | 7, 4 => 0xe797c824e718df22e707fc9ee5418878e5228cf2e36f554fe2d339aae2c25726e106bd8ae0c13591e02c2911df503134def91588dde55a01dc91e419dc1cdc17db726faadaaf8c40da3f6721d9d1d6f1d88a11b3d7c1ea25d736a5c2d72cca32d70f1a9dd6b4cd4bd5f364add54d5e5cd49b80c5d4204ce7cf600c8fce870163ccb0eb11ca0de3f7c9da9c6bc795ad98c6b0cfe5c643154fc62e3ea9c5ea55e1c4e163c0c4193c32c3d03564c1a4b069c009f809be012b86bdab1f0abc7c23c6b9f5ec8eb9d7929eb90b1695b904bdddb7989143b6d6810ab6cb362eb6ae9b28b631ee78b4fb7aabb4ce3527b29a675cb28590b6b0278771afb786ceaf84222c
  | 7, 5 => 0xfdfd34e7fd89ce1bfd676151fd38dddbfbc51578fb3ca939fafa2682fa4cbc49f9b78f6ff8ea366bf8a8b3abf7e3568cf7d27408f7892ad9f77f7000f70f6671f67be79df66b0519f5a862cff525abbbf490117bf2fbb2b0f1b6fdf6f19c03f3f03a920cef7eeb65eeafd16beea04230ee8379feed2bffb1ec3ce714ead57825e9f601d5e9c6e66ce84d7c5fe7de3c41e7d99207
  | 8, 0 => 0xfd6d7d12f438b0ceef945754e96adfead1229a47c872f5e8b0c2758fa21300479e7b792b9c08994085d3f3cd8159b5297fc98cc67d2307bf651aa8af616ad6cd5f32b75e4a8681084a759e843ee011902957f7c71a38d8140c99170a01faf53b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1df7f0797c0be27d70c077530bc774f1d58f6e81be374b928f6950c2f2f4e3bba49cf9517134e81f3cc304
  | 6, 0 => 0x2aede2fb2ece005e824d76808d0f8e0152f18b17a42e7172b5e36d44020e392731d01e52756a052fa3e1ad71bba84ac323a15031d7074b97
  | 6, 1 => 0x7219b4772ad8831a781186a82a3a0ca2c185f356f02cb562962e8e8d6ef90481a78bc9549cb174c197c77a3a00792349062e386905ce4e83
  | 6, 2 => 0x54bcee70ca3747506153e5ede42b8ea83cf50be1a763b605075aa29c04583aa933c628c67578a6ef2b2a78833ba545ddba5f8439ec298047
  | 6, 3 => 0x2e0c0622d255b96e373d4575dfc5a05e28707915ba1b257df392540840446406f5350f92c9b8d3a095e23c7144792d823890acf04c2c4316
  | 6, 4 => 0x9239b5762c920d105f09d1a0838275269c1597c397581c20654083973c4526206363aa56a522a4f5325fd34e4bd2a34b8f2b6cbef5e1e1e6
  | 6, 5 => 0x8e0cae8bee540d2fa20a858094020ebdf0a733dbb962623c254e58839fad23a92369a02a9d5d4ba44b322f25f8d671d54e2d247172cd1fd2
  | 6, 6 => 0x75a0b9d5665b8372a95e72e355cf883ce08a8bdcc02ebc628852588f70dc58770194476e1d22b50647c7ca774d27526a5568906a9185da8e
  | 6, 7 => 0x2d15d2854373c72e2031704e43f1c25c30d012c68a8c5f7b9c22153024eceb956e4be8625eaab1b5630d57a9c951ad49371f1cbb3721c584
  | 6, 8 => 0x57143122faa3398f854172edc620a0a8b41a8de12ec35951c1b51b86c154182baa9b6ad80af391abcf487e1dd9709334c92ca86ab24343d2
  | 6, 9 => 0xaea401a08c307b5a38340281037e09c221fa5bc754617b16244b2862f4349041c6831a3970c
  | 7, 0 => 0x2a4c7183860f1106701831c0cd94300c708384c7183024a9c0e60e130c607003890c2114348872e1808d2e28e1c041c4833e50c1c120898e
  | 7, 1 => 0x2681006060ce043e5ce093638e183c345083c10a882e7ca88120d214423811c067040206604133e28a833e50a881238c091c0d2023020300
  | 7, 2 => 0x366c0032a3848e406d21808382033e60a21489038242201942a0d0953e712243e38c13364cf98080d21c0620b9c2054e241a84b874290511
  | 7, 3 => 0x101caa4422840a2a9099b3809007486448d42244150420f08105439510910881c547243050e1136503a4042019f1490a9b106c413220c995
  | 7, 4 => 0x8207242844a98004c102421ce131024a820654d950420f95127c1090e1d20e4270c080654e150450f80161c1870c0c70a484c69c3070882
  | 7, 5 => 0xd486050d2828497483840e285c8953024e07280c11c36080130620a932838702
  | 8, 0 => 0x408001840000204001020306002000010080
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_48 roots_48 8 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 9 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_148 roots_148 7 s ws hint
  | 4 => checkCutEntry dom_176 roots_176 8 s ws hint
  | 5 => checkCutEntry dom_184 roots_184 7 s ws hint
  | 6 => checkCutEntry dom_187 roots_187 5 s ws hint
  | 7 => checkCutEntry dom_189 roots_189 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_190 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_148 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_176 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_184 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_187 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_189 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_190 goalM u ys) : RunD dom_190 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_190 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 40 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 40 → Z 6 i = true := (range_split z6_0 z6_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 39 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 39 → Z 7 i = true := (range_split z7_0 z7_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 10 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 0 = true)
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
def RootG (s : Nat) := ((roots_190.map (· &&& dom_190)).sublists.all
  (rootCheck dom_190 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_190 roots_190 goal_190 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_190

theorem low_190 : Lower dom_190 roots_190 goal_190 10 := S_190.noCircuit

def dom_191 : Nat := 0xffffffffffffffff
def goal_191 : Nat := 0xf3a3f3affb8fcb8
def roots_191 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_191 : Lower dom_191 roots_191 goal_191 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_190

def target (x : Fin 6 → Bool) : Bool := (1097258981849103544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_191.testBit r.val = true →
    roots_191.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_191.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_191, Avail mask256 roots_191 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_191 hfan 0 roots_191 roots_191 rfl hsup0
  set out := (execN C.gates roots_191).getD C.output 0
  have hout : out &&& dom_191 = goal_191 &&& dom_191 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_191.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_191 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_191 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_191).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_191)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_191).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_191 &&& mask256 = dom_191 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_191 = goal_191 &&& dom_191 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_191, hd63, hout]
  have hncT : ¬ IsConst dom_191 goal_191 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_191 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_191 roots_191 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_191, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_191 roots_191 0 roots_191 from rfl) hwsD
  have hL := low_191 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127120__k11_aux

theorem PEqualNP.Outside.V_meta_127120__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1097258981849103544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1097258981849103544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127120__k11_aux.upper, PEqualNP.Outside.V_meta_127120__k11_aux.lower⟩
