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
namespace PEqualNP.Outside.V_meta_126767__k10_aux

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

def dom_33 : Nat := 0x111100001111
def goal_33 : Nat := 0x101100000001
def roots_33 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_33
def pairsG : List (Nat × Nat) := [(40, 44), (4, 36), (12, 44), (4, 0), (8, 0), (40, 32), (8, 44), (4, 44), (4, 32), (12, 36), (8, 32), (40, 36), (12, 0), (40, 0), (8, 36), (12, 32)]
def r1sG : List Nat := [0x28, 0x4, 0xc, 0x4, 0x8, 0x28, 0x8, 0x4, 0x4, 0xc, 0x8, 0x28, 0xc, 0x28, 0x8, 0xc]
def r2sG : List Nat := [0x2c, 0x24, 0x2c, 0x0, 0x0, 0x20, 0x2c, 0x2c, 0x20, 0x24, 0x20, 0x24, 0x0, 0x0, 0x24, 0x20]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x40404000000, 0x80808000000, 0xc0c0c000000]
def goalM : Nat := goal_33 &&& dom_33
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd2ecd3e785c1e5a4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800000004400000044020200000202010100000101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2821fe75938e6c71
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe700c54ac7b538
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 45 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_33 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_33 goalM u ys) : RunD dom_33 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_33 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_33.map (· &&& dom_33)).sublists.all
  (rootCheck dom_33 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_33 roots_33 goal_33 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_33

theorem low_33 : Lower dom_33 roots_33 goal_33 4 := S_33.noCircuit

def dom_46 : Nat := 0x1111111111111111
def goal_46 : Nat := 0x1011101100010001
def roots_46 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_46
def pairsG : List (Nat × Nat) := [(40, 44), (28, 60), (4, 36), (56, 60), (12, 44), (20, 52), (24, 16), (56, 48), (4, 0), (8, 0), (40, 32), (20, 16), (12, 60), (20, 60), (8, 44), (40, 60), (4, 44), (24, 60), (4, 52), (56, 44), (24, 48), (4, 32), (56, 52), (8, 16), (20, 36), (40, 48), (12, 36), (28, 44), (8, 32), (20, 48), (40, 36), (4, 16), (28, 52), (56, 16), (20, 0), (12, 0), (40, 0), (24, 0), (56, 32), (28, 16), (4, 60), (8, 60), (24, 44), (8, 48), (40, 52), (24, 52), (20, 44), (4, 48), (12, 52), (8, 36), (40, 16), (20, 32), (12, 32), (28, 36), (24, 32), (56, 36), (28, 48), (12, 16), (28, 0), (56, 0), (8, 52), (12, 48), (24, 36), (28, 32)]
def r1sG : List Nat := [0x28, 0x1c, 0x4, 0x38, 0xc, 0x14, 0x18, 0x38, 0x4, 0x8, 0x28, 0x14, 0xc, 0x14, 0x8, 0x28, 0x4, 0x18, 0x4, 0x38, 0x18, 0x4, 0x38, 0x8, 0x14, 0x28, 0xc, 0x1c, 0x8, 0x14, 0x28, 0x4, 0x1c, 0x38, 0x14, 0xc, 0x28, 0x18, 0x38, 0x1c, 0x4, 0x8, 0x18, 0x8, 0x28, 0x18, 0x14, 0x4, 0xc, 0x8, 0x28, 0x14, 0xc, 0x1c, 0x18, 0x38, 0x1c, 0xc, 0x1c, 0x38, 0x8, 0xc, 0x18, 0x1c]
def r2sG : List Nat := [0x2c, 0x3c, 0x24, 0x3c, 0x2c, 0x34, 0x10, 0x30, 0x0, 0x0, 0x20, 0x10, 0x3c, 0x3c, 0x2c, 0x3c, 0x2c, 0x3c, 0x34, 0x2c, 0x30, 0x20, 0x34, 0x10, 0x24, 0x30, 0x24, 0x2c, 0x20, 0x30, 0x24, 0x10, 0x34, 0x10, 0x0, 0x0, 0x0, 0x0, 0x20, 0x10, 0x3c, 0x3c, 0x2c, 0x30, 0x34, 0x34, 0x2c, 0x30, 0x34, 0x24, 0x10, 0x20, 0x20, 0x24, 0x20, 0x24, 0x30, 0x10, 0x0, 0x0, 0x34, 0x30, 0x24, 0x20]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x40404000000, 0x80808000000, 0xc0c0c000000]
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd0bda598
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4444444400000002200220022002200101010101010101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x884105242488489fff73efb5edad6db58c63e7252dac6c9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf1fbff417f7ff4bf00004700080bf01baf5c88feb2b00fc0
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
  | 3, 0 => 0x6f52186a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_33 roots_33 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_46.map (· &&& dom_46)).sublists.all
  (rootCheck dom_46 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_46 roots_46 goal_46 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 4 := S_46.noCircuit

def dom_86 : Nat := 0x4444000044440000
def goal_86 : Nat := 0x4044000000040000
def roots_86 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_86
def pairsG : List (Nat × Nat) := [(30, 62), (22, 54), (58, 62), (26, 18), (58, 50), (22, 18), (22, 62), (26, 62), (58, 54), (26, 50), (22, 50), (30, 54), (58, 18), (30, 18), (26, 54), (30, 50)]
def r1sG : List Nat := [0x1e, 0x16, 0x3a, 0x1a, 0x3a, 0x16, 0x16, 0x1a, 0x3a, 0x1a, 0x16, 0x1e, 0x3a, 0x1e, 0x1a, 0x1e]
def r2sG : List Nat := [0x3e, 0x36, 0x3e, 0x12, 0x32, 0x12, 0x3e, 0x3e, 0x36, 0x32, 0x32, 0x36, 0x12, 0x12, 0x36, 0x32]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x161616121212, 0x1a1a1a121212, 0x1e1e1e121212]
def goalM : Nat := goal_86 &&& dom_86
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x722bcb7b06d9bae4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800000000000110000001100000020200000202000000404000004040000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1114fb9dac63539c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd700c549c7b638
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_86 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_86 goalM u ys) : RunD dom_86 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_86 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_86.map (· &&& dom_86)).sublists.all
  (rootCheck dom_86 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_86 roots_86 goal_86 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_86

theorem low_86 : Lower dom_86 roots_86 goal_86 4 := S_86.noCircuit

def dom_135 : Nat := 0x5555555555555555
def goal_135 : Nat := 0x5055505500050005
def roots_135 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_135
def pairsG : List (Nat × Nat) := [(40, 44), (42, 46), (28, 60), (30, 62), (4, 36), (14, 46), (56, 60), (22, 54), (12, 44), (58, 62), (6, 38), (20, 52), (26, 18), (58, 50), (10, 2), (24, 16), (56, 48), (4, 0), (42, 34), (22, 18), (6, 2), (8, 0), (40, 32), (20, 16), (56, 62), (10, 46), (4, 38), (12, 60), (20, 60), (8, 44), (12, 46), (22, 62), (20, 54), (14, 62), (6, 46), (40, 60), (28, 62), (4, 44), (24, 60), (6, 54), (42, 62), (40, 46), (4, 52), (26, 62), (58, 54), (26, 50), (56, 44), (4, 2), (6, 34), (10, 18), (42, 50), (58, 46), (22, 52), (40, 34), (24, 48), (58, 60), (4, 32), (56, 52), (42, 38), (8, 16), (20, 36), (40, 48), (20, 18), (12, 36), (14, 44), (22, 50), (8, 2), (30, 46), (10, 34), (30, 54), (28, 44), (6, 18), (6, 36), (14, 38), (8, 32), (42, 44), (20, 48), (22, 38), (40, 36), (24, 18), (56, 50), (4, 16), (28, 52), (30, 60), (58, 18), (10, 0), (42, 32), (22, 16), (26, 2), (56, 16), (42, 2), (20, 0), (12, 0), (58, 34), (30, 18), (26, 16), (58, 48), (6, 0), (14, 2), (22, 2), (40, 0), (24, 0), (56, 32), (28, 16), (40, 62), (4, 60), (24, 62), (4, 46), (6, 62), (4, 54), (20, 62), (8, 60), (12, 62), (8, 46), (10, 62), (12, 38), (42, 54), (10, 50), (26, 46), (20, 38), (26, 54), (24, 44), (6, 52), (10, 38), (8, 48), (42, 60), (40, 52), (20, 50)]
def r1sG : List Nat := [0x28, 0x2a, 0x1c, 0x1e, 0x4, 0xe, 0x38, 0x16, 0xc, 0x3a, 0x6, 0x14, 0x1a, 0x3a, 0xa, 0x18, 0x38, 0x4, 0x2a, 0x16, 0x6, 0x8, 0x28, 0x14, 0x38, 0xa, 0x4, 0xc, 0x14, 0x8, 0xc, 0x16, 0x14, 0xe, 0x6, 0x28, 0x1c, 0x4, 0x18, 0x6, 0x2a, 0x28, 0x4, 0x1a, 0x3a, 0x1a, 0x38, 0x4, 0x6, 0xa, 0x2a, 0x3a, 0x16, 0x28, 0x18, 0x3a, 0x4, 0x38, 0x2a, 0x8, 0x14, 0x28, 0x14, 0xc, 0xe, 0x16, 0x8, 0x1e, 0xa, 0x1e, 0x1c, 0x6, 0x6, 0xe, 0x8, 0x2a, 0x14, 0x16, 0x28, 0x18, 0x38, 0x4, 0x1c, 0x1e, 0x3a, 0xa, 0x2a, 0x16, 0x1a, 0x38, 0x2a, 0x14, 0xc, 0x3a, 0x1e, 0x1a, 0x3a, 0x6, 0xe, 0x16, 0x28, 0x18, 0x38, 0x1c, 0x28, 0x4, 0x18, 0x4, 0x6, 0x4, 0x14, 0x8, 0xc, 0x8, 0xa, 0xc, 0x2a, 0xa, 0x1a, 0x14, 0x1a, 0x18, 0x6, 0xa, 0x8, 0x2a, 0x28, 0x14]
def r2sG : List Nat := [0x2c, 0x2e, 0x3c, 0x3e, 0x24, 0x2e, 0x3c, 0x36, 0x2c, 0x3e, 0x26, 0x34, 0x12, 0x32, 0x2, 0x10, 0x30, 0x0, 0x22, 0x12, 0x2, 0x0, 0x20, 0x10, 0x3e, 0x2e, 0x26, 0x3c, 0x3c, 0x2c, 0x2e, 0x3e, 0x36, 0x3e, 0x2e, 0x3c, 0x3e, 0x2c, 0x3c, 0x36, 0x3e, 0x2e, 0x34, 0x3e, 0x36, 0x32, 0x2c, 0x2, 0x22, 0x12, 0x32, 0x2e, 0x34, 0x22, 0x30, 0x3c, 0x20, 0x34, 0x26, 0x10, 0x24, 0x30, 0x12, 0x24, 0x2c, 0x32, 0x2, 0x2e, 0x22, 0x36, 0x2c, 0x12, 0x24, 0x26, 0x20, 0x2c, 0x30, 0x26, 0x24, 0x12, 0x32, 0x10, 0x34, 0x3c, 0x12, 0x0, 0x20, 0x10, 0x2, 0x10, 0x2, 0x0, 0x0, 0x22, 0x12, 0x10, 0x30, 0x0, 0x2, 0x2, 0x0, 0x0, 0x20, 0x10, 0x3e, 0x3c, 0x3e, 0x2e, 0x3e, 0x36, 0x3e, 0x3c, 0x3e, 0x2e, 0x3e, 0x26, 0x36, 0x32, 0x2e, 0x26, 0x36, 0x2c, 0x34, 0x26, 0x30, 0x3c, 0x34, 0x32]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x40404000000, 0x60606000000, 0x80808000000]
def goalM : Nat := goal_135 &&& dom_135
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0e160cd
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x15555555400000002a802a802a802a800505050505050505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x601001512651480026ac5308014522437b7f85f5f77dce7daeee7b5a6b65f36f7b768571a771cc142eee7b482365f243
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffffff41204d7f7bb7fd7fffff452fff2247df000008084900884b7efb00036f902000fffff394966967a00000fff000
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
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
  | 3, 0 => 0x444f02b3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_135 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_135 == dom_135) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_135 goalM u ys) : RunD dom_135 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_135 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_135.map (· &&& dom_135)).sublists.all
  (rootCheck dom_135 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_135 roots_135 goal_135 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_135

theorem low_135 : Lower dom_135 roots_135 goal_135 4 := S_135.noCircuit

def dom_177 : Nat := 0x222200002222
def goal_177 : Nat := 0x202200000002
def roots_177 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_177
def pairsG : List (Nat × Nat) := [(13, 45), (5, 37), (41, 45), (9, 1), (5, 1), (41, 33), (9, 45), (5, 45), (9, 33), (13, 37), (5, 33), (41, 37), (13, 1), (41, 1), (9, 37), (13, 33)]
def r1sG : List Nat := [0xd, 0x5, 0x29, 0x9, 0x5, 0x29, 0x9, 0x5, 0x9, 0xd, 0x5, 0x29, 0xd, 0x29, 0x9, 0xd]
def r2sG : List Nat := [0x2d, 0x25, 0x2d, 0x1, 0x1, 0x21, 0x2d, 0x2d, 0x21, 0x25, 0x21, 0x25, 0x1, 0x1, 0x25, 0x21]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x50505010101, 0x90909010101, 0xd0d0d010101]
def goalM : Nat := goal_177 &&& dom_177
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
  | 0 => 0x2824fb6d9693696c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe700c54ac7b538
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_177 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_177 goalM u ys) : RunD dom_177 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_177 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_177.map (· &&& dom_177)).sublists.all
  (rootCheck dom_177 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_177 roots_177 goal_177 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_177

theorem low_177 : Lower dom_177 roots_177 goal_177 4 := S_177.noCircuit

def dom_178 : Nat := 0x2222222222222222
def goal_178 : Nat := 0x2022202200220002
def roots_178 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_178 : Lower dom_178 roots_178 goal_178 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222000022220000, 5, 21)] (by decide +kernel) (by decide +kernel) low_177

def dom_188 : Nat := 0x22222222
def goal_188 : Nat := 0x220002
def roots_188 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_188
def pairsG : List (Nat × Nat) := [(5, 21), (9, 1), (29, 21), (5, 1), (25, 17), (13, 21), (5, 17), (25, 21), (9, 17), (25, 1), (29, 17), (13, 1), (9, 21), (13, 17), (29, 1)]
def r1sG : List Nat := [0x5, 0x9, 0x1d, 0x5, 0x19, 0xd, 0x5, 0x19, 0x9, 0x19, 0x1d, 0xd, 0x9, 0xd, 0x1d]
def r2sG : List Nat := [0x15, 0x1, 0x15, 0x1, 0x11, 0x15, 0x11, 0x15, 0x11, 0x1, 0x11, 0x1, 0x15, 0x11, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x50505010101, 0x90909010101, 0xd0d0d010101]
def goalM : Nat := goal_188 &&& dom_188
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x109c70e2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x22220000880088020202020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x11a53fdb6c6d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7d400010a5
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_188 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_188 goalM u ys) : RunD dom_188 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_188 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_188.map (· &&& dom_188)).sublists.all
  (rootCheck dom_188 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_188 roots_188 goal_188 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_188

theorem low_188 : Lower dom_188 roots_188 goal_188 4 := S_188.noCircuit

def dom_191 : Nat := 0x2222222222222222
def goal_191 : Nat := 0x2022202200220002
def roots_191 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_191
def pairsG : List (Nat × Nat) := [(29, 61), (5, 21), (57, 61), (13, 45), (5, 37), (41, 45), (57, 49), (9, 1), (29, 21), (5, 1), (41, 33), (25, 17), (13, 61), (9, 45), (5, 53), (41, 61), (25, 61), (5, 45), (41, 49), (57, 53), (13, 21), (9, 33), (29, 53), (5, 17), (29, 45), (25, 21), (13, 37), (5, 33), (41, 37), (9, 17), (57, 45), (25, 49), (57, 17), (25, 1), (29, 17), (13, 1), (57, 33), (41, 1), (5, 61), (9, 61), (25, 45), (9, 37), (41, 53), (13, 53), (5, 49), (9, 21), (25, 53), (9, 49), (41, 17), (57, 21), (13, 17), (25, 33), (29, 49), (29, 37), (13, 33), (57, 37), (29, 1), (57, 1), (9, 53), (25, 37), (41, 21), (13, 49), (29, 33)]
def r1sG : List Nat := [0x1d, 0x5, 0x39, 0xd, 0x5, 0x29, 0x39, 0x9, 0x1d, 0x5, 0x29, 0x19, 0xd, 0x9, 0x5, 0x29, 0x19, 0x5, 0x29, 0x39, 0xd, 0x9, 0x1d, 0x5, 0x1d, 0x19, 0xd, 0x5, 0x29, 0x9, 0x39, 0x19, 0x39, 0x19, 0x1d, 0xd, 0x39, 0x29, 0x5, 0x9, 0x19, 0x9, 0x29, 0xd, 0x5, 0x9, 0x19, 0x9, 0x29, 0x39, 0xd, 0x19, 0x1d, 0x1d, 0xd, 0x39, 0x1d, 0x39, 0x9, 0x19, 0x29, 0xd, 0x1d]
def r2sG : List Nat := [0x3d, 0x15, 0x3d, 0x2d, 0x25, 0x2d, 0x31, 0x1, 0x15, 0x1, 0x21, 0x11, 0x3d, 0x2d, 0x35, 0x3d, 0x3d, 0x2d, 0x31, 0x35, 0x15, 0x21, 0x35, 0x11, 0x2d, 0x15, 0x25, 0x21, 0x25, 0x11, 0x2d, 0x31, 0x11, 0x1, 0x11, 0x1, 0x21, 0x1, 0x3d, 0x3d, 0x2d, 0x25, 0x35, 0x35, 0x31, 0x15, 0x35, 0x31, 0x11, 0x15, 0x11, 0x21, 0x31, 0x25, 0x21, 0x25, 0x1, 0x1, 0x35, 0x25, 0x15, 0x31, 0x21]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x50505010101, 0x90909010101, 0xd0d0d010101]
def goalM : Nat := goal_191 &&& dom_191
def NN : Nat → Nat
  | 4 => 10
  | 5 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf3c347ccea74d876c1b2b25079baace877824e137462e3ca6a16bcf23f25b10a22d1757f05837f0b
  | 5, 0 => 0x6a16bcf21565e45e
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x953149642465304b95349853497534965349632498544a6534
  | 5, 0 => 0x9653496544
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88888888888800022222222020202028888888800000002222220022222200888808088888080a222000022220000880088008800880202020202020202008080808080808080220022002200220000888800008888000000022222222
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb7768a6fa69b1aca7a2f9ecfc8b6b3909418218a80642327fffefbff77dbdedbf77cf6fe6db5bcb2ee9045f0d242517ffff7dffbbedef6e174184c0dd2531b3d17cf67e45b59c80000410022090849a22df741e5b7b5d6d7cfbceaff37b9b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf9ffffabfffffaffbff77ffff7bffbf767c6fe86eb7fa3eb417fdc5e3dff96feebff9ff55fbbf8ed05ff3168b77651c00000e02081d8169ca26fc0575bf13fc6bb207f51481d81fffff8fefbf13f4a5f4019d2e91135c1307202f22900b82
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc8dd7b099f126f387f0415606d01d9bc2509d4541565e45e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x829
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_177 roots_177 4 s ws hint
  | 1 => checkCutEntry dom_178 roots_178 5 s ws hint
  | 2 => checkCutEntry dom_188 roots_188 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_191 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_177 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_178 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_188 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_191 goalM u ys) : RunD dom_191 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_191 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
def RootG (s : Nat) := ((roots_191.map (· &&& dom_191)).sublists.all
  (rootCheck dom_191 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_191 roots_191 goal_191 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_191

theorem low_191 : Lower dom_191 roots_191 goal_191 6 := S_191.noCircuit

def dom_192 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_192 : Nat := 0xa022a0a200220002
def roots_192 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_192 : Lower dom_192 roots_192 goal_192 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 1, 3)] (by decide +kernel) (by decide +kernel) low_191

def dom_256 : Nat := 0xa000a000a000a0
def goal_256 : Nat := 0x2000a000200000
def roots_256 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_256
def pairsG : List (Nat × Nat) := [(5, 21), (7, 39), (5, 37), (55, 39), (23, 21), (55, 53), (5, 39), (5, 53), (23, 53), (23, 39), (7, 21), (7, 37), (55, 21), (55, 37), (7, 53), (23, 37)]
def r1sG : List Nat := [0x5, 0x7, 0x5, 0x37, 0x17, 0x37, 0x5, 0x5, 0x17, 0x17, 0x7, 0x7, 0x37, 0x37, 0x7, 0x17]
def r2sG : List Nat := [0x15, 0x27, 0x25, 0x27, 0x15, 0x35, 0x27, 0x35, 0x35, 0x27, 0x15, 0x25, 0x15, 0x25, 0x35, 0x25]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x171717151515, 0x373737151515, 0x373737252525]
def goalM : Nat := goal_256 &&& dom_256
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x369f9b980597458d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000000000a0000000a000008000800080008020002000200020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3028b338ff3a00c5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xebee55b1024afdb5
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

def dom_257 : Nat := 0xa0a0a0a0a0a0a0a0
def goal_257 : Nat := 0xa020a0a000200000
def roots_257 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_257 : Lower dom_257 roots_257 goal_257 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000, 21, 29)] (by decide +kernel) (by decide +kernel) low_256

def dom_264 : Nat := 0xa0a00000a0a00000
def goal_264 : Nat := 0xa020000000200000
def roots_264 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_264
def pairsG : List (Nat × Nat) := [(29, 61), (55, 63), (31, 63), (29, 21), (23, 21), (55, 53), (29, 63), (23, 63), (23, 53), (55, 61), (29, 53), (31, 61), (55, 21), (31, 21), (23, 61), (31, 53)]
def r1sG : List Nat := [0x1d, 0x37, 0x1f, 0x1d, 0x17, 0x37, 0x1d, 0x17, 0x17, 0x37, 0x1d, 0x1f, 0x37, 0x1f, 0x17, 0x1f]
def r2sG : List Nat := [0x3d, 0x3f, 0x3f, 0x15, 0x15, 0x35, 0x3f, 0x3f, 0x35, 0x3d, 0x35, 0x3d, 0x15, 0x15, 0x3d, 0x35]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x171717151515, 0x1d1d1d151515, 0x1f1f1f151515]
def goalM : Nat := goal_264 &&& dom_264
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5ab874773b3ba753
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000000000000a0000000a000000080800000808000002020000020200000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1222ac4dfbb60449
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe74ac700c6ff39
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

def dom_269 : Nat := 0xa0a0a0a0a0a0a0a0
def goal_269 : Nat := 0xa020a0a000200000
def roots_269 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_269
def pairsG : List (Nat × Nat) := [(29, 61), (5, 21), (7, 39), (13, 45), (5, 37), (15, 47), (55, 63), (31, 63), (55, 39), (29, 21), (23, 21), (55, 53), (13, 61), (5, 39), (5, 53), (29, 63), (5, 45), (7, 47), (23, 63), (15, 63), (13, 47), (23, 53), (55, 61), (13, 21), (29, 53), (31, 61), (23, 39), (7, 21), (15, 39), (29, 45), (13, 37), (31, 47), (15, 45), (55, 47), (7, 37), (55, 21), (31, 21), (55, 37), (5, 61), (13, 63), (7, 63), (5, 47), (7, 53), (13, 39), (15, 61), (23, 61), (13, 53), (23, 47), (7, 45), (29, 47), (31, 53), (31, 39), (15, 21), (55, 45), (29, 37), (31, 45), (15, 37), (23, 37), (5, 63), (7, 61), (15, 53), (29, 39), (23, 45), (31, 37)]
def r1sG : List Nat := [0x1d, 0x5, 0x7, 0xd, 0x5, 0xf, 0x37, 0x1f, 0x37, 0x1d, 0x17, 0x37, 0xd, 0x5, 0x5, 0x1d, 0x5, 0x7, 0x17, 0xf, 0xd, 0x17, 0x37, 0xd, 0x1d, 0x1f, 0x17, 0x7, 0xf, 0x1d, 0xd, 0x1f, 0xf, 0x37, 0x7, 0x37, 0x1f, 0x37, 0x5, 0xd, 0x7, 0x5, 0x7, 0xd, 0xf, 0x17, 0xd, 0x17, 0x7, 0x1d, 0x1f, 0x1f, 0xf, 0x37, 0x1d, 0x1f, 0xf, 0x17, 0x5, 0x7, 0xf, 0x1d, 0x17, 0x1f]
def r2sG : List Nat := [0x3d, 0x15, 0x27, 0x2d, 0x25, 0x2f, 0x3f, 0x3f, 0x27, 0x15, 0x15, 0x35, 0x3d, 0x27, 0x35, 0x3f, 0x2d, 0x2f, 0x3f, 0x3f, 0x2f, 0x35, 0x3d, 0x15, 0x35, 0x3d, 0x27, 0x15, 0x27, 0x2d, 0x25, 0x2f, 0x2d, 0x2f, 0x25, 0x15, 0x15, 0x25, 0x3d, 0x3f, 0x3f, 0x2f, 0x35, 0x27, 0x3d, 0x3d, 0x35, 0x2f, 0x2d, 0x2f, 0x35, 0x27, 0x15, 0x2d, 0x25, 0x2d, 0x25, 0x25, 0x3f, 0x3d, 0x35, 0x27, 0x2d, 0x25]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x171717151515, 0x1d1d1d151515, 0x1f1f1f151515]
def goalM : Nat := goal_269 &&& dom_269
def NN : Nat → Nat
  | 3 => 6
  | 4 => 17
  | 5 => 9
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfa0421a8eeb25bf2cc03cb74b73e132dad38491b088aa1ef
  | 4, 0 => 0xf820de27f725e8c2e098a418d820e15ecffe5f16cc7302bab762a3f2ad38491b5a63b9c6508e5029496d6ce94207cfe23d20b1ce3ae6eca22f9526ec088aa1ef05ac6909
  | 5, 0 => 0xfb23a7d2cc35befbbdaf3eb480e1b5ae7747772e496d6ce93ae6eca2270f5eef03aa07c0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 24
  | 4 => 24
  | 5 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x5945305a6f3b51c34059e83b51c44059053
  | 4, 0 => 0xa39404b524e4b520e4b55c84b51c24a39804b51c94b51c74b51064b51c84b51464a4dc04b522e4b4dc14b51a84a39004
  | 4, 1 => 0xb39014
  | 5, 0 => 0xb51cc4b51cc42da8e629416a4dc97b51cc505a8e4202d47292d47316b6a4dcc5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a0a0a000a0a0a000a000a000a000a0000000a00000008080808080808080808080800000000080800000808000002020a0a02020a0a02020202020202020202000002020000000a000a000a000a000a0000000a000000020a0a00020a0a0002000a0002000a000200020002000200000a0a00000a0a000000000a0a0a0a0
  | 1 => 0xa0a0a0a080808080a0a0a0a000000000a0a0a000a0a0a000a0a00000a0a00000a080a080a080a080a080a000a080a000a0800000a0800000a020a020a020a020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbddf5fd5fb9bf2bfb1de5891f39892a9a0ce0010a3008281dbbdb53f9e6e0de40020002a00400940c2aca03a86640dc03d535fc5799bf23f24424ac06191f21b20420000210082014e21a76e0c676d564220a02a04640d401d115fc5589b703e0c0107440803601604000240000160121d115fc5589b703effdfffd5ffbff6bf
  | 1 => 0xdbbdb53f9e6e0de40020002a00400940f3fef8bbf7fc9fe9e2eea03aa7648fc1fbfffdbffffe9fedf3fef8bbf7fc9fe9e2eea03aa7648fc1b5de5ad1f399f2bb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xefebbbe7f65fb1fd4ca3b3c3a25f90e90c0031c0024c90c1240a8b82941ea1e4240a8b82941ea1e404000180000c80c0fbfffe7ffff37f3fdbf5747d6be15e1b181474580be05e03b35c4c3c5da06f161014441809a04e02f3ffce3ffdb36f3eb35c4c3c5da06f169354443c49a04e12e3eb8a27f413213c0010001808800602
  | 1 => 0xffefffe7f77ff9fdffefffe7f77ff9fd5cb7f7dbabffdeeb1c1475d80becdec36cabbbc3b65fb1ed4ca3b3c3a25f90e90c0031c0024c90c1dff7f7ffebffdefb
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  | 3 => 1
  | 4 => 16
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x68f44e16
  | 4, 0 => 0xfb23a7d2fa0421a8e99a5de0c177decfba40dcd8a9d71910880298ee81b499ff80e1b5ae3ffeeab43ae6eca22b2e3f641354d2280772a7db049c3c0502448b12
  | 5, 0 => 0xe21f4c1e8a7c36f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2
  | 4, 0 => 0x6a200a00
  | 5, 0 => 0x8
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_256 roots_256 4 s ws hint
  | 1 => checkCutEntry dom_257 roots_257 5 s ws hint
  | 2 => checkCutEntry dom_264 roots_264 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_269 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_256 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_257 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_264 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_269 goalM u ys) : RunD dom_269 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_269 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_269.map (· &&& dom_269)).sublists.all
  (rootCheck dom_269 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_269 roots_269 goal_269 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_269

theorem low_269 : Lower dom_269 roots_269 goal_269 6 := S_269.noCircuit

def dom_272 : Nat := 0xaa00aa00aa00aa
def goal_272 : Nat := 0x2200a200220002
def roots_272 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_272 : Lower dom_272 roots_272 goal_272 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 1, 5)] (by decide +kernel) (by decide +kernel) low_256

def dom_279 : Nat := 0xaa000000aa
def goal_279 : Nat := 0xa200000002
def roots_279 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_279
def pairsG : List (Nat × Nat) := [(7, 39), (35, 39), (5, 37), (3, 1), (35, 33), (5, 1), (5, 39), (3, 39), (35, 37), (3, 33), (5, 33), (7, 37), (35, 1), (7, 1), (3, 37), (7, 33)]
def r1sG : List Nat := [0x7, 0x23, 0x5, 0x3, 0x23, 0x5, 0x5, 0x3, 0x23, 0x3, 0x5, 0x7, 0x23, 0x7, 0x3, 0x7]
def r2sG : List Nat := [0x27, 0x27, 0x25, 0x1, 0x21, 0x1, 0x27, 0x27, 0x25, 0x21, 0x21, 0x25, 0x1, 0x1, 0x25, 0x21]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303010101, 0x50505010101, 0x70707010101]
def goalM : Nat := goal_279 &&& dom_279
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
  | 0 => 0x1112ac65fb9b0464
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd749c700c3ff3c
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_279 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_279 goalM u ys) : RunD dom_279 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_279 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_279.map (· &&& dom_279)).sublists.all
  (rootCheck dom_279 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_279 roots_279 goal_279 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_279

theorem low_279 : Lower dom_279 roots_279 goal_279 4 := S_279.noCircuit

def dom_285 : Nat := 0xaa00aa
def goal_285 : Nat := 0x220002
def roots_285 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_285
def pairsG : List (Nat × Nat) := [(5, 21), (3, 1), (23, 21), (19, 17), (5, 1), (5, 17), (7, 21), (3, 17), (19, 21), (23, 17), (19, 1), (7, 1), (3, 21), (7, 17), (23, 1)]
def r1sG : List Nat := [0x5, 0x3, 0x17, 0x13, 0x5, 0x5, 0x7, 0x3, 0x13, 0x17, 0x13, 0x7, 0x3, 0x7, 0x17]
def r2sG : List Nat := [0x15, 0x1, 0x15, 0x11, 0x1, 0x11, 0x15, 0x11, 0x15, 0x11, 0x1, 0x1, 0x15, 0x11, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x30303010101, 0x50505010101, 0x70707010101]
def goalM : Nat := goal_285 &&& dom_285
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7218e5bf
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000a000a0880088
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x11c3353affce
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfb48a28000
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_285 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_285 goalM u ys) : RunD dom_285 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_285 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_285.map (· &&& dom_285)).sublists.all
  (rootCheck dom_285 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_285 roots_285 goal_285 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_285

theorem low_285 : Lower dom_285 roots_285 goal_285 4 := S_285.noCircuit

def dom_288 : Nat := 0xaa00aa00000000
def goal_288 : Nat := 0x2200a200000000
def roots_288 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_288
def pairsG : List (Nat × Nat) := [(35, 39), (55, 39), (35, 33), (55, 53), (51, 49), (35, 37), (51, 39), (35, 49), (51, 53), (55, 49), (51, 33), (55, 37), (35, 53), (51, 37), (55, 33)]
def r1sG : List Nat := [0x23, 0x37, 0x23, 0x37, 0x33, 0x23, 0x33, 0x23, 0x33, 0x37, 0x33, 0x37, 0x23, 0x33, 0x37]
def r2sG : List Nat := [0x27, 0x27, 0x21, 0x35, 0x31, 0x25, 0x27, 0x31, 0x35, 0x31, 0x21, 0x25, 0x35, 0x25, 0x21]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x232323212121, 0x333333212121, 0x373737212121]
def goalM : Nat := goal_288 &&& dom_288
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaf4e9558
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000000a000a00000000088008800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1bd6a5057fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4e61cb58043
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_288 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_288 goalM u ys) : RunD dom_288 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_288 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_288.map (· &&& dom_288)).sublists.all
  (rootCheck dom_288 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_288 roots_288 goal_288 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_288

theorem low_288 : Lower dom_288 roots_288 goal_288 4 := S_288.noCircuit

def dom_289 : Nat := 0xaa00aa00aa00aa
def goal_289 : Nat := 0x2200a200220002
def roots_289 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_289
def pairsG : List (Nat × Nat) := [(5, 21), (7, 39), (35, 39), (5, 37), (55, 39), (3, 1), (23, 21), (35, 33), (55, 53), (19, 17), (5, 1), (51, 49), (5, 39), (5, 53), (3, 39), (35, 37), (3, 33), (23, 53), (5, 17), (23, 39), (7, 21), (51, 39), (3, 17), (19, 49), (5, 33), (35, 49), (19, 21), (51, 53), (7, 37), (23, 17), (35, 1), (55, 21), (55, 49), (19, 1), (51, 33), (55, 37), (7, 1), (51, 17), (7, 53), (3, 37), (5, 49), (19, 53), (3, 49), (19, 39), (3, 21), (35, 53), (7, 17), (51, 37), (19, 33), (23, 49), (7, 33), (51, 21), (23, 37), (35, 17), (51, 1), (55, 17), (23, 1), (55, 33), (3, 53), (7, 49), (19, 37), (35, 21), (23, 33), (55, 1)]
def r1sG : List Nat := [0x5, 0x7, 0x23, 0x5, 0x37, 0x3, 0x17, 0x23, 0x37, 0x13, 0x5, 0x33, 0x5, 0x5, 0x3, 0x23, 0x3, 0x17, 0x5, 0x17, 0x7, 0x33, 0x3, 0x13, 0x5, 0x23, 0x13, 0x33, 0x7, 0x17, 0x23, 0x37, 0x37, 0x13, 0x33, 0x37, 0x7, 0x33, 0x7, 0x3, 0x5, 0x13, 0x3, 0x13, 0x3, 0x23, 0x7, 0x33, 0x13, 0x17, 0x7, 0x33, 0x17, 0x23, 0x33, 0x37, 0x17, 0x37, 0x3, 0x7, 0x13, 0x23, 0x17, 0x37]
def r2sG : List Nat := [0x15, 0x27, 0x27, 0x25, 0x27, 0x1, 0x15, 0x21, 0x35, 0x11, 0x1, 0x31, 0x27, 0x35, 0x27, 0x25, 0x21, 0x35, 0x11, 0x27, 0x15, 0x27, 0x11, 0x31, 0x21, 0x31, 0x15, 0x35, 0x25, 0x11, 0x1, 0x15, 0x31, 0x1, 0x21, 0x25, 0x1, 0x11, 0x35, 0x25, 0x31, 0x35, 0x31, 0x27, 0x15, 0x35, 0x11, 0x25, 0x21, 0x31, 0x21, 0x15, 0x25, 0x11, 0x1, 0x11, 0x1, 0x21, 0x35, 0x31, 0x25, 0x15, 0x21, 0x1]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x50505010101, 0x70707010101]
def goalM : Nat := goal_289 &&& dom_289
def NN : Nat → Nat
  | 3 => 2
  | 4 => 8
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x53ff824907f52858
  | 4, 0 => 0xc411f14db4da88ffa36d3d3e8d728df9856698cd80ff6da115a5ea5d13ea3358
  | 5, 0 => 0x97468df28d728df97747b4e655b1298312268aed
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xeb43e413
  | 4, 0 => 0xea434a9844fa944ea944eda44a9404e9744e9424
  | 5, 0 => 0xea96550ea944eca965ea96450ea964
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa00aa0000aa00aa00000000aa00a000aa00a0aa008800aa0088aa000a00aa000aaa000000aa0000a000a000a000a0a000a000000000a0000000a000008800880088008880008000800080220022002200220a000a000a000a0000aa000000aa0000a0000000a000000000aa00aa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf3fbaa2feeaa8bd4a2e8a02dca208994dbdfcb7fbdbe3f5bfffffefffefbcbf6f7fbbeafeeebcbf4d3db8a2facaa0b50cb964159b11e355b8280000980000110c3920009a00a0150fffffefffefbcbf6cb964059b01a015200000100010434093469bea64ee1caa42c2475d05355f4af080441501114340b5d175fd235df766b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7ebfffedbffffbdf5e17afcd1babf99e3cbaffe9befefb5f2caa7f61aefe7b57efef7777efd72fe12caa7761aed62b413418bac89c3af15f1410aac8182af11e240832408c12214100000800002850160000080000285016fffff7ffffd7afe9cbe7453763c50ea0d355889e5129d4be101088881028d01ea1e85032e4540661
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x4688
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 4 => 8
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9a59e751989e304c48c5ee41398e85f328213a3212268aed0a1a95c105b36a95
  | 5, 0 => 0xa26cb4ef6aed3cf7434be8bf0d7f2d9b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80443
  | 5, 0 => 0x503
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 3 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_256 roots_256 4 s ws hint
  | 1 => checkCutEntry dom_272 roots_272 5 s ws hint
  | 2 => checkCutEntry dom_279 roots_279 4 s ws hint
  | 3 => checkCutEntry dom_285 roots_285 4 s ws hint
  | 4 => checkCutEntry dom_288 roots_288 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_289 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_256 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_272 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_279 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_285 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_288 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_289 goalM u ys) : RunD dom_289 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_289 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_289.map (· &&& dom_289)).sublists.all
  (rootCheck dom_289 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_289 roots_289 goal_289 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_289

theorem low_289 : Lower dom_289 roots_289 goal_289 6 := S_289.noCircuit

def dom_294 : Nat := 0xaaaa0000aaaa
def goal_294 : Nat := 0xa0a200000002
def roots_294 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_294 : Lower dom_294 roots_294 goal_294 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800008888, 1, 3)] (by decide +kernel) (by decide +kernel) low_177

def dom_306 : Nat := 0xaaaa000000000000
def goal_306 : Nat := 0xa022000000000000
def roots_306 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_306
def pairsG : List (Nat × Nat) := [(59, 63), (57, 61), (55, 63), (57, 49), (55, 53), (51, 49), (51, 63), (57, 63), (57, 53), (55, 61), (59, 61), (51, 53), (55, 49), (59, 49), (51, 61), (59, 53)]
def r1sG : List Nat := [0x3b, 0x39, 0x37, 0x39, 0x37, 0x33, 0x33, 0x39, 0x39, 0x37, 0x3b, 0x33, 0x37, 0x3b, 0x33, 0x3b]
def r2sG : List Nat := [0x3f, 0x3d, 0x3f, 0x31, 0x35, 0x31, 0x3f, 0x3f, 0x35, 0x3d, 0x3d, 0x35, 0x31, 0x31, 0x3d, 0x35]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x333333313131, 0x373737313131, 0x393939313131]
def goalM : Nat := goal_306 &&& dom_306
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x660a677e5b5ece95
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000000000000a0a000000000000088880000000000002222000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa58b1214fe75018a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x46c7cfd700c5ff3a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_306 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_306 goalM u ys) : RunD dom_306 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_306 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_306.map (· &&& dom_306)).sublists.all
  (rootCheck dom_306 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_306 roots_306 goal_306 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_306

theorem low_306 : Lower dom_306 roots_306 goal_306 4 := S_306.noCircuit

def dom_312 : Nat := 0xaaaaaaaa00000000
def goal_312 : Nat := 0xa022a0a200000000
def roots_312 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_312 : Lower dom_312 roots_312 goal_312 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa0000000000, 33, 41)] (by decide +kernel) (by decide +kernel) low_288

def dom_313 : Nat := 0xaaaaaaaa00000000
def goal_313 : Nat := 0xa022a0a200000000
def roots_313 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_313
def pairsG : List (Nat × Nat) := [(59, 63), (43, 47), (57, 61), (35, 39), (55, 63), (41, 45), (55, 39), (57, 49), (35, 33), (55, 53), (41, 33), (51, 49), (51, 63), (43, 63), (35, 47), (41, 61), (41, 47), (57, 63), (35, 37), (41, 49), (57, 53), (43, 45), (55, 61), (59, 47), (51, 39), (43, 39), (59, 61), (41, 37), (35, 49), (55, 47), (51, 53), (57, 45), (55, 49), (43, 33), (51, 33), (55, 37), (57, 33), (59, 49), (35, 63), (41, 63), (35, 45), (41, 53), (41, 39), (51, 47), (57, 47), (43, 61), (51, 61), (35, 53), (43, 37), (51, 37), (59, 45), (59, 39), (55, 45), (57, 37), (43, 49), (59, 53), (59, 33), (55, 33), (35, 61), (51, 45), (57, 39), (43, 53), (59, 37)]
def r1sG : List Nat := [0x3b, 0x2b, 0x39, 0x23, 0x37, 0x29, 0x37, 0x39, 0x23, 0x37, 0x29, 0x33, 0x33, 0x2b, 0x23, 0x29, 0x29, 0x39, 0x23, 0x29, 0x39, 0x2b, 0x37, 0x3b, 0x33, 0x2b, 0x3b, 0x29, 0x23, 0x37, 0x33, 0x39, 0x37, 0x2b, 0x33, 0x37, 0x39, 0x3b, 0x23, 0x29, 0x23, 0x29, 0x29, 0x33, 0x39, 0x2b, 0x33, 0x23, 0x2b, 0x33, 0x3b, 0x3b, 0x37, 0x39, 0x2b, 0x3b, 0x3b, 0x37, 0x23, 0x33, 0x39, 0x2b, 0x3b]
def r2sG : List Nat := [0x3f, 0x2f, 0x3d, 0x27, 0x3f, 0x2d, 0x27, 0x31, 0x21, 0x35, 0x21, 0x31, 0x3f, 0x3f, 0x2f, 0x3d, 0x2f, 0x3f, 0x25, 0x31, 0x35, 0x2d, 0x3d, 0x2f, 0x27, 0x27, 0x3d, 0x25, 0x31, 0x2f, 0x35, 0x2d, 0x31, 0x21, 0x21, 0x25, 0x21, 0x31, 0x3f, 0x3f, 0x2d, 0x35, 0x27, 0x2f, 0x2f, 0x3d, 0x3d, 0x35, 0x25, 0x25, 0x2d, 0x27, 0x2d, 0x25, 0x31, 0x35, 0x21, 0x21, 0x3d, 0x2d, 0x27, 0x35, 0x25]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x232323212121, 0x292929212121, 0x2b2b2b212121]
def goalM : Nat := goal_313 &&& dom_313
def NN : Nat → Nat
  | 4 => 18
  | 5 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf599509df42a47a1ece9e03aece9a86ae613b25fe18b7741d374e1ffb5b2311da67035cb9e96956893adf1df8bf7c50879b5894d6f0633896a4248406086fc8c1ba118b20b45e356
  | 5, 0 => 0xebc1b196bfd5fa796a4248401d43ea2c0e01eeda
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x6a86046ad47483da246a92747b54946a8c346b14648346248286146a923483da848b5434835434935434839aa46a8e64
  | 4, 1 => 0x6a8e44834e24
  | 5, 0 => 0x106a8e55041aa3a020d50d20d51c6b06b1475
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa88aa8800000000aa22aa2200000000aa00aa0000000000a8a8a8a800000000a8a8000000000000a0a0a0a000000000a0a0000000000000a080a08000000000888888880000000088880000000000008080808000000000808000000000000022222222000000000a0a0a0a0000000000aa00aa000000000000aaaa00000000
  | 1 => 0xaaaaaa0000000000aaaa222200000000aaaa000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffffffffffffffc7b4daca3aee929f8f69b59475dd253efdfe96f77e47b5b973c905acb8034a208400024810009401080004902001280210000920400250dfbfd2deefc8f6b72e7920b597006944108000490200128021000092040025020402d2110370949f7bfffdb7efff6bc70964a6b8a22dac2441a7c21a2de52a
  | 1 => 0x1effdfaffbfeefbdeddf2f5ef6edcf7adbbe583de5d21ad5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3838fb814fc7e0ffbfdfeffff3fffedc60a3ce05271f81bfcbfffc8eff7f27f4901c58088a5642bf2ffff23bfdfc9fd24071602229590a9c1c7dc0a7e3f07f201039804706e0b6000003000008c0448040e6011c1b82d800000c000023011dfefc67fb8f91f480d0000dc402036039f5c31fad8e07e45b3f1d1eaba5456a
  | 1 => 0xb353ef87d3efeadf7fbf1ffee3f5fdaa4c0e2e1545aba95
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
  | 4 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe941a418db2b0ed6c499e5c2bfd5fa79b61aaec5b1bf6537a8041983827d0fcf427d9273158eb5a5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6004
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_288 roots_288 4 s ws hint
  | 1 => checkCutEntry dom_306 roots_306 4 s ws hint
  | 2 => checkCutEntry dom_312 roots_312 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_313 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_288 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_306 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_312 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_313 goalM u ys) : RunD dom_313 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_313 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_313.map (· &&& dom_313)).sublists.all
  (rootCheck dom_313 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_313 roots_313 goal_313 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_313

theorem low_313 : Lower dom_313 roots_313 goal_313 6 := S_313.noCircuit

def dom_314 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_314 : Nat := 0xa022a0a200220002
def roots_314 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_314
def pairsG : List (Nat × Nat) := [(29, 61), (59, 63), (5, 21), (43, 47), (57, 61), (7, 39), (35, 39), (13, 45), (5, 37), (15, 47), (55, 63), (31, 63), (41, 45), (55, 39), (57, 49), (9, 1), (29, 21), (3, 1), (23, 21), (35, 33), (55, 53), (19, 17), (5, 1), (41, 33), (51, 49), (25, 17), (13, 61), (9, 45), (11, 47), (51, 63), (43, 63), (5, 39), (27, 63), (35, 47), (5, 53), (41, 61), (41, 47), (29, 63), (25, 61), (5, 45), (7, 47), (23, 63), (15, 63), (57, 63), (13, 47), (3, 39), (35, 37), (3, 33), (23, 53), (41, 49), (57, 53), (43, 45), (55, 61), (13, 21), (9, 33), (29, 53), (5, 17), (59, 47), (31, 61), (23, 39), (7, 21), (15, 39), (51, 39), (29, 45), (3, 17), (43, 39), (19, 49), (25, 21), (13, 37), (59, 61), (31, 47), (5, 33), (41, 37), (15, 45), (35, 49), (9, 17), (55, 47), (19, 21), (51, 53), (57, 45), (7, 37), (25, 49), (23, 17), (35, 1), (55, 21), (57, 17), (25, 1), (55, 49), (29, 17), (11, 1), (31, 21), (43, 33), (19, 1), (51, 33), (27, 17), (55, 37), (13, 1), (57, 33), (59, 49), (41, 1), (7, 1), (51, 17), (25, 63), (5, 61), (3, 47), (35, 63), (19, 63), (11, 63), (9, 47), (9, 61), (13, 63), (7, 63), (5, 47), (41, 63), (25, 45), (7, 53), (9, 37), (27, 47), (35, 45), (41, 53), (13, 39), (15, 61), (11, 45), (41, 39), (51, 47), (23, 61), (13, 53), (3, 37)]
def r1sG : List Nat := [0x1d, 0x3b, 0x5, 0x2b, 0x39, 0x7, 0x23, 0xd, 0x5, 0xf, 0x37, 0x1f, 0x29, 0x37, 0x39, 0x9, 0x1d, 0x3, 0x17, 0x23, 0x37, 0x13, 0x5, 0x29, 0x33, 0x19, 0xd, 0x9, 0xb, 0x33, 0x2b, 0x5, 0x1b, 0x23, 0x5, 0x29, 0x29, 0x1d, 0x19, 0x5, 0x7, 0x17, 0xf, 0x39, 0xd, 0x3, 0x23, 0x3, 0x17, 0x29, 0x39, 0x2b, 0x37, 0xd, 0x9, 0x1d, 0x5, 0x3b, 0x1f, 0x17, 0x7, 0xf, 0x33, 0x1d, 0x3, 0x2b, 0x13, 0x19, 0xd, 0x3b, 0x1f, 0x5, 0x29, 0xf, 0x23, 0x9, 0x37, 0x13, 0x33, 0x39, 0x7, 0x19, 0x17, 0x23, 0x37, 0x39, 0x19, 0x37, 0x1d, 0xb, 0x1f, 0x2b, 0x13, 0x33, 0x1b, 0x37, 0xd, 0x39, 0x3b, 0x29, 0x7, 0x33, 0x19, 0x5, 0x3, 0x23, 0x13, 0xb, 0x9, 0x9, 0xd, 0x7, 0x5, 0x29, 0x19, 0x7, 0x9, 0x1b, 0x23, 0x29, 0xd, 0xf, 0xb, 0x29, 0x33, 0x17, 0xd, 0x3]
def r2sG : List Nat := [0x3d, 0x3f, 0x15, 0x2f, 0x3d, 0x27, 0x27, 0x2d, 0x25, 0x2f, 0x3f, 0x3f, 0x2d, 0x27, 0x31, 0x1, 0x15, 0x1, 0x15, 0x21, 0x35, 0x11, 0x1, 0x21, 0x31, 0x11, 0x3d, 0x2d, 0x2f, 0x3f, 0x3f, 0x27, 0x3f, 0x2f, 0x35, 0x3d, 0x2f, 0x3f, 0x3d, 0x2d, 0x2f, 0x3f, 0x3f, 0x3f, 0x2f, 0x27, 0x25, 0x21, 0x35, 0x31, 0x35, 0x2d, 0x3d, 0x15, 0x21, 0x35, 0x11, 0x2f, 0x3d, 0x27, 0x15, 0x27, 0x27, 0x2d, 0x11, 0x27, 0x31, 0x15, 0x25, 0x3d, 0x2f, 0x21, 0x25, 0x2d, 0x31, 0x11, 0x2f, 0x15, 0x35, 0x2d, 0x25, 0x31, 0x11, 0x1, 0x15, 0x11, 0x1, 0x31, 0x11, 0x1, 0x15, 0x21, 0x1, 0x21, 0x11, 0x25, 0x1, 0x21, 0x31, 0x1, 0x1, 0x11, 0x3f, 0x3d, 0x2f, 0x3f, 0x3f, 0x3f, 0x2f, 0x3d, 0x3f, 0x3f, 0x2f, 0x3f, 0x2d, 0x35, 0x25, 0x2f, 0x2d, 0x35, 0x27, 0x3d, 0x2d, 0x27, 0x2f, 0x3d, 0x35, 0x25]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303010101, 0x50505010101, 0x70707010101]
def goalM : Nat := goal_314 &&& dom_314
def NN : Nat → Nat
  | 3 => 4
  | 4 => 8
  | 5 => 32
  | 6 => 24
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe2e5db88c80422116652f2ea28fb0e0a
  | 4, 0 => 0xfc584095f1ef5c54e5300b12bf005bb584a85a3e69c6a0c75d4de32c2f474134
  | 5, 0 => 0xff1061e2e9e231bee588c450e3340374d78581bcd479d990c7d37167c54c8edfc317b144c2e232c1be21f3adb2ef5d67983e0a169721f4b08a7b8c87895a80ea892a1ac487f4a9ff85bfcc6484d0ad5675977887713e0b195fd22aee5d69dcb35267ac9343bbb4483f6246da3785f31c28a269f017f2ec1f150fc7b3003a17a1
  | 6, 0 => 0xe1d1aadedc2cfc87d94138c1cef65dffc6eff167c6726033c3a9d0ebbd01a317b35d4f2aa479c5fe99c1e11e891a7b5388a5924381818aeb71448f3d5abb425242595bb233ecaa5d27a80861250a3eff16991da10e08c0c6050176d200a80964
  | 7, 0 => 0x5e605c4a42c74d75
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xb3d67c590ed279c9e93
  | 4, 0 => 0xb45e24e4a094e5a6648bd224b4e0f4e4e044e45694e5a504
  | 5, 0 => 0xe662622f230489731824eb98c0805e45261ac6091817918392bc8c1a45b460f1af3514997518240bc8c0835cc60f22f2f18256307a46b9b44c05
  | 5, 1 => 0xe4e304af3293157304940ba8c1e95e46090ada306817968c10bcb46025cda303ae6293017906a4abcb44c35e41251ac60d4817918250b983d255
  | 6, 0 => 0x723048d4198c1e95e6711825b998c1e96e66d183181cd46095e66d1835b99b52306073368997998c1a9607330495799b56306072d18357998c1236073314994198c1205
  | 6, 1 => 0x66d183d79acc6096072306a541c8c143507331811799b460f6e66d1811b9bcda306
  | 7, 0 => 0x3998c14bccc6095
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a0a000000000a0a0a000a0a0a000a0a00000a0a00000a080a080a080a080a000a0a0a000a0a0888888888888888822222222222222220a0aaaaa0a0aaaaa0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a00aa00aa00aa00aa00220022002200220000aaaa0000aaaa0000a0a00000a0a0000000aa000000aa00000000aaaaaaaa
  | 1 => 0xaaaaaaaa00000000aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaa0000aaaa0000aaaa000000000000aaa0aa00aaa0aa00aa88aa88aa88aa88aa88aa8800000000aa880000aa880000aa00aaaaaa00aaaaaa00aaa0aa00aaa0aa00aa00aa00aa00a0a0a0a0a0a0a0a0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8090100000100000001024006300400185941250acb1162004152e8120000000859410408c91022000152c016308c01185951250bcb1172004152ea14309c091050102d0b5a015a484410ba5b6688f34fe9d76677e19e703713e2e6a499770cb0162899881e618fc8ec1d195dfffffff7a6befbf736efddfffead3feffffffff7f6fefffffefffffffefdbff9cf63f6e7a6aed2f424ee85b7baad05ab04987b0b09d74855911e386a17e256400010080000000800100008480400104cfdbfb990a090f93316af59edcca93ec4309c0910001029031201584844003a480498390000904811100e186804a0164e73dfdd157472addbde1b7e59e678ba5
  | 1 => 0x18c2022ea8b8d522421e481a6198745afffeff7fffffff7ffeffff7b7fbffefb7fb67c6ffff6fb7eeeff1e797fb5fe9b30240466f5f6f06cce950a6123356c1310000026a0b0d02042140800211064126fb6784fcff69b7aaeff1e795e95fe9bfffeff7fffffff7ffeffff7b7fbffefb18c2022ea8b8d522421e481a6198745a30240466f5f6f06cce950a6123356c13cffffbdf4f6b8ffbb7eefdffdecbdbff4fbff8df4f638bfab7ee1dfddec1dbbf4fb6784f4f628b7aa6ee1c795e81da9b6309c091859512d0bdb117a484552fa5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xffffffc08001d372ee9d7ffffc103ffb76efffc00410f26896bd1fff7c151e9f628aeec00410602814b50e6d64150c173f67ffc000009262ee183ffbfc003efbbf77ffc080019372ee187ffbfc003ffb1923df40000010426a003f33f0002e6ae6dc20bfffffefbd95ffc0cc0fffd1959d75113ffbef9fd7eb4af1929beaf3e80000003f7ffe2c8d1162800003efc0040000003f7bee0c850142800003eac000c998003fffff6d9f79e7e00483ffe164c098003fffff6d9d11e7c00403ffc1049d75111bba4993d2ea48f19298cab3e89d75110080019352ea087192980033e88910001bba4901926840e00080caa16000000039577c28091120000002678004
  | 1 => 0xffffffc6a883d7f6eedffffffd987ffb7fefffe445b6fe6fffbf3fffff357eff76efffe445b6fe6d97bf1fff7f355e9f628aeee445b66c2d15b70e6d67354c17628aeec40082442404970e6d65104c1376efffc00410f26896bd1fff7c151e9f3f67ffc000009262ee183ffbfc003efb3f67ffc000009262ee183ffbfc003efb2202eec00000002004100e6964000c13bf77ffdbba4993f2ee58fffbfccabffbbf77ffc080019372ee187ffbfc003ffb3667ffc00000926086181ffb7c001e9bffffffc08411f37afebd7ffffc153fff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2040000061030001840400061000001440800021050000840c00021020000840400021000000001400000040000000c0000002000000040000000
  | 1 => 0x13040c004c10100124400004810300048404000e10500038404000e10000030400000a10300028408000a101000284000009105000244100009101
  | 2 => 0x9101880d400a203002344040050101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 29 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 29 0 = true)
def wireS (i : Nat) := if i < 29 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 29 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 29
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
  | 3 => 2
  | 4 => 2
  | 5 => 73
  | 6 => 71
  | 7 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x98c35f83813362ff
  | 4, 0 => 0xc2162df9ae610c5a
  | 5, 0 => 0xd633644ed185153acef65dffce4c1a64c6b265cac012d4d3b7192ed0b3d718ebb35d4f2aae8cda27abd0ac53a78f9842a40bd43ba38db8d4a0f8b7c39f16b4c09d1a99c09bb52d459b7b621e99ead63a986d8dab9130875c90f435848cd719ee81139928801f3255784b962a6fd29cb16cad4f9a66b3ef5b66accd48666245d76332e12061becfe060b8c21e5e605c4a554ad0ff531a17284c55e8e04ae516544341173642c74d753e09838e3af3b14a3a02b4bc37e5dcd73772a30f35ee9749320cc60e30a8d6882dd667f22db358a0273a169e21c656c3209a85a7208be8541d0423601c4118391aa970b70efe0400094210cb064c87fd05aa2edd02ab304c
  | 5, 1 => 0xfd26b894fb79d88df4da4796f47113b0f0b5340aee605754e7c976d5e0689e66d8d346fe
  | 6, 0 => 0xe76c0702e548beb9e485b15fe2ffd13be128ae5cdac949ded7f2524ad633644ed5887aedd0929f59cde6f350ccde467bc101fd4fc012d4d3bed96fcbbdde3017bb318079ba6b1cd0b55aeff3b24de47bb19d5910b142f7f3a78f9842a4b38a28a0f8b7c3a0353d289f4327449d1a99c098ac46c5974068ae8fde830583aa186f801f32557e72524e7d1337f0758192a3744574306fd29cb16d00228564ffed415e605c4a5cb37c435b1a3bce59e883ce505536cc4f85b9324b414c7a4341173642c74d75411a6d6e2fa83da52f34975529a1cf9b209a85a71dc256ee1c4118391984e167154a372a13d9649e1161fe360dea843908bc17b403e7dec100e1cd8e
  | 6, 1 => 0xfe98e010f7c60b5cf6cab63cf4da4796f38b611fefa5c95bec2bae2e
  | 7, 0 => 0xe128ae5cdac949de1dc256ee
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x8e2
  | 4, 0 => 0x891
  | 5, 0 => 0xd764b7e02164dd24b2d50cb85f20c39521a3902c07080c93882817002d75072c80df7091952d838b35f25b5882cf25f
  | 5, 1 => 0x1c71e2d62494cb
  | 6, 0 => 0xa00a0002034880c00c20c00031490c00c20c00830cb0c90c32422802c30430080020830092001020050cb0002c0005
  | 6, 1 => 0x50cb0820c2
  | 7, 0 => 0x80
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_191 roots_191 6 s ws hint
  | 1 => checkCutEntry dom_192 roots_192 7 s ws hint
  | 2 => checkCutEntry dom_269 roots_269 6 s ws hint
  | 3 => checkCutEntry dom_289 roots_289 6 s ws hint
  | 4 => checkCutEntry dom_294 roots_294 5 s ws hint
  | 5 => checkCutEntry dom_313 roots_313 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_314 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_191 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_192 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_269 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_289 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_294 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_313 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_314 goalM u ys) : RunD dom_314 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_314 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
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
def RootG (s : Nat) := ((roots_314.map (· &&& dom_314)).sublists.all
  (rootCheck dom_314 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_314 roots_314 goal_314 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_314

theorem low_314 : Lower dom_314 roots_314 goal_314 8 := S_314.noCircuit

def dom_315 : Nat := 0xffffffffffffffff
def goal_315 : Nat := 0xf077f0f700270007
def roots_315 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_315 : Lower dom_315 roots_315 goal_315 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_314

def dom_318 : Nat := 0x3333333333333333
def goal_318 : Nat := 0x3033303300230003
def roots_318 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_318 : Lower dom_318 roots_318 goal_318 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 20, 21)] (by decide +kernel) (by decide +kernel) low_191

def dom_431 : Nat := 0xcc000000cc
def goal_431 : Nat := 0xc400000004
def roots_431 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_431
def pairsG : List (Nat × Nat) := [(7, 39), (35, 39), (6, 38), (3, 2), (35, 34), (6, 2), (6, 39), (3, 39), (6, 34), (35, 38), (7, 38), (3, 34), (35, 2), (7, 2), (3, 38), (7, 34)]
def r1sG : List Nat := [0x7, 0x23, 0x6, 0x3, 0x23, 0x6, 0x6, 0x3, 0x6, 0x23, 0x7, 0x3, 0x23, 0x7, 0x3, 0x7]
def r2sG : List Nat := [0x27, 0x27, 0x26, 0x2, 0x22, 0x2, 0x27, 0x27, 0x22, 0x26, 0x26, 0x22, 0x2, 0x2, 0x26, 0x22]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303020202, 0x60606020202, 0x70707020202]
def goalM : Nat := goal_431 &&& dom_431
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb27a08dcb1abef80
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00000000c0000000c088000000884400000044
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1212a565fe9b0164
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd746c700c3ff3c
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_431 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_431 goalM u ys) : RunD dom_431 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_431 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_431.map (· &&& dom_431)).sublists.all
  (rootCheck dom_431 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_431 roots_431 goal_431 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_431

theorem low_431 : Lower dom_431 roots_431 goal_431 4 := S_431.noCircuit

def dom_432 : Nat := 0xcc00cc00cc00cc
def goal_432 : Nat := 0x4400c400040004
def roots_432 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_432 : Lower dom_432 roots_432 goal_432 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc0000, 39, 55)] (by decide +kernel) (by decide +kernel) low_431

def dom_438 : Nat := 0xcc000000cc0000
def goal_438 : Nat := 0x44000000040000
def roots_438 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_438
def pairsG : List (Nat × Nat) := [(22, 54), (51, 50), (19, 18), (22, 18), (55, 54), (51, 54), (19, 50), (22, 50), (23, 54), (51, 18), (55, 50), (23, 18), (19, 54), (23, 50), (55, 18)]
def r1sG : List Nat := [0x16, 0x33, 0x13, 0x16, 0x37, 0x33, 0x13, 0x16, 0x17, 0x33, 0x37, 0x17, 0x13, 0x17, 0x37]
def r2sG : List Nat := [0x36, 0x32, 0x12, 0x12, 0x36, 0x36, 0x32, 0x32, 0x36, 0x12, 0x32, 0x12, 0x36, 0x32, 0x12]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x131313121212, 0x161616121212, 0x171717121212]
def goalM : Nat := goal_438 &&& dom_438
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xada99462
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000c0000000c0000088000000880000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x118cb6ccff76
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7cc8988000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_438 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_438 goalM u ys) : RunD dom_438 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_438 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_438.map (· &&& dom_438)).sublists.all
  (rootCheck dom_438 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_438 roots_438 goal_438 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_438

theorem low_438 : Lower dom_438 roots_438 goal_438 4 := S_438.noCircuit

def dom_443 : Nat := 0xcc00cc00000000
def goal_443 : Nat := 0x4400c400000000
def roots_443 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_443
def pairsG : List (Nat × Nat) := [(35, 39), (55, 39), (51, 50), (35, 34), (55, 54), (35, 50), (51, 54), (35, 38), (51, 39), (55, 50), (51, 34), (55, 38), (35, 54), (51, 38), (55, 34)]
def r1sG : List Nat := [0x23, 0x37, 0x33, 0x23, 0x37, 0x23, 0x33, 0x23, 0x33, 0x37, 0x33, 0x37, 0x23, 0x33, 0x37]
def r2sG : List Nat := [0x27, 0x27, 0x32, 0x22, 0x36, 0x32, 0x36, 0x26, 0x27, 0x32, 0x22, 0x26, 0x36, 0x26, 0x22]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x232323222222, 0x333333222222, 0x373737222222]
def goalM : Nat := goal_443 &&& dom_443
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4bae933
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000c000c00000000088008800000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1bd5a5097fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x49d1ce98103
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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

def dom_444 : Nat := 0xcc00cc00cc00cc
def goal_444 : Nat := 0x4400c400040004
def roots_444 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_444
def pairsG : List (Nat × Nat) := [(7, 39), (35, 39), (22, 54), (6, 38), (55, 39), (51, 50), (3, 2), (19, 18), (22, 18), (35, 34), (55, 54), (6, 2), (6, 39), (6, 54), (3, 39), (35, 50), (6, 34), (51, 54), (35, 38), (3, 18), (23, 39), (19, 50), (51, 39), (22, 50), (7, 38), (6, 18), (3, 34), (23, 54), (22, 38), (51, 18), (19, 2), (35, 2), (55, 50), (7, 2), (51, 34), (23, 18), (22, 2), (55, 38), (22, 39), (3, 38), (35, 54), (19, 54), (3, 50), (6, 50), (7, 54), (19, 39), (22, 34), (35, 18), (7, 34), (51, 38), (23, 38), (7, 18), (19, 34), (23, 50), (55, 34), (51, 2), (55, 18), (23, 2), (3, 54), (19, 38), (7, 50), (23, 34), (55, 2)]
def r1sG : List Nat := [0x7, 0x23, 0x16, 0x6, 0x37, 0x33, 0x3, 0x13, 0x16, 0x23, 0x37, 0x6, 0x6, 0x6, 0x3, 0x23, 0x6, 0x33, 0x23, 0x3, 0x17, 0x13, 0x33, 0x16, 0x7, 0x6, 0x3, 0x17, 0x16, 0x33, 0x13, 0x23, 0x37, 0x7, 0x33, 0x17, 0x16, 0x37, 0x16, 0x3, 0x23, 0x13, 0x3, 0x6, 0x7, 0x13, 0x16, 0x23, 0x7, 0x33, 0x17, 0x7, 0x13, 0x17, 0x37, 0x33, 0x37, 0x17, 0x3, 0x13, 0x7, 0x17, 0x37]
def r2sG : List Nat := [0x27, 0x27, 0x36, 0x26, 0x27, 0x32, 0x2, 0x12, 0x12, 0x22, 0x36, 0x2, 0x27, 0x36, 0x27, 0x32, 0x22, 0x36, 0x26, 0x12, 0x27, 0x32, 0x27, 0x32, 0x26, 0x12, 0x22, 0x36, 0x26, 0x12, 0x2, 0x2, 0x32, 0x2, 0x22, 0x12, 0x2, 0x26, 0x27, 0x26, 0x36, 0x36, 0x32, 0x32, 0x36, 0x27, 0x22, 0x12, 0x22, 0x26, 0x26, 0x12, 0x22, 0x32, 0x22, 0x2, 0x12, 0x2, 0x36, 0x26, 0x32, 0x22, 0x2]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x30303020202, 0x60606020202, 0x70707020202]
def goalM : Nat := goal_444 &&& dom_444
def NN : Nat → Nat
  | 3 => 3
  | 4 => 17
  | 5 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf96f9bf35f07f14c56c35235
  | 4, 0 => 0xf2325082da295200cc838001bebc56efb30ac47ea028d1a991c17c788ff750278b043a32800577fe619093e84b1eb468370aec413535e5901cb7f82917a8bcf10ab03de9
  | 5, 0 => 0xb7c0ca069b0ebcbc777962c04b1eb46832a0c7012df969af135d4ff2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x124a0d8831b9653
  | 4, 0 => 0x839684620a04930614945834830604931434930a3493d834835884920a2494183462d054940624941024939854831634
  | 4, 1 => 0x831684
  | 5, 0 => 0x4a0c4116507310a093105404a0c1a0250621250620eb2831035
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000000000c800c800c800c8c800c800000000c000c000c000c0c000c000000000c0000000c000008c000c008c000c880088008800888800880000000088000000cc00cc8800000088000080008000800080440044004400440c000c000c000c0000cc000000cc00000000cc00cc
  | 1 => 0xcc00cc00000000cc004400cc0044cc000000cc0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8384004a40840861fffffffffffffffe0e14092d0234319736d587b1b913d1d82800042000008218d9101e4624014537fb53d6f63f63797fffb7afed7ec6f38385024b408d0c65fffdfbfdffedf7f75fb1116b4390258736d102b09100411000090a025027218324a9e1391bb0b88a04cec14386fd25be3d7eda5fb979cd
  | 1 => 0x1070a0496811a18cb5fb353ebd799ede6bf6627d78f205b4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x28403e02114548483018cf806559d07c60319f00cab3a0f8c0633e01956741f180c67c032ace83e10004c00200890139fce60ff354c5f000002040005050130000408000a0a0270e22006b882027000000000000000000000204000505013ffffbf7fff5f5fd9cfe7307f9aa62f8356bb07b6aaaad2dc388801ae20809c0
  | 1 => 0xf1ddff9477dfd8fffffefdfffd7d7f615289f092aaaa5a4
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
  | 4 => 13
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf9255f1dba347db1a9becfa0a63e69889f9a74349a8cd71787aae44279438f11777962c07386412072864ccb3f20d66f32a0c701
  | 5, 0 => 0xc2e6f10335d0b83d12fab91d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb001
  | 5, 0 => 0xe
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_431 roots_431 4 s ws hint
  | 1 => checkCutEntry dom_432 roots_432 5 s ws hint
  | 2 => checkCutEntry dom_438 roots_438 4 s ws hint
  | 3 => checkCutEntry dom_443 roots_443 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_444 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_431 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_432 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_438 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_443 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_444 goalM u ys) : RunD dom_444 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_444 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 17 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_444.map (· &&& dom_444)).sublists.all
  (rootCheck dom_444 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_444 roots_444 goal_444 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_444

theorem low_444 : Lower dom_444 roots_444 goal_444 6 := S_444.noCircuit

def dom_456 : Nat := 0xcccc0000cccc0000
def goal_456 : Nat := 0xc044000000040000
def roots_456 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_456 : Lower dom_456 roots_456 goal_456 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888000088880000, 18, 19)] (by decide +kernel) (by decide +kernel) low_86

def dom_461 : Nat := 0xcccc000000000000
def goal_461 : Nat := 0xc044000000000000
def roots_461 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_461
def pairsG : List (Nat × Nat) := [(59, 63), (55, 63), (58, 62), (51, 50), (58, 50), (55, 54), (58, 63), (51, 63), (58, 54), (51, 54), (55, 62), (59, 62), (59, 50), (55, 50), (51, 62), (59, 54)]
def r1sG : List Nat := [0x3b, 0x37, 0x3a, 0x33, 0x3a, 0x37, 0x3a, 0x33, 0x3a, 0x33, 0x37, 0x3b, 0x3b, 0x37, 0x33, 0x3b]
def r2sG : List Nat := [0x3f, 0x3f, 0x3e, 0x32, 0x32, 0x36, 0x3f, 0x3f, 0x36, 0x36, 0x3e, 0x3e, 0x32, 0x32, 0x3e, 0x36]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x333333323232, 0x373737323232, 0x3a3a3a323232]
def goalM : Nat := goal_461 &&& dom_461
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb66e16c76538d884
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00000000000000c0c000000000000088880000000000004444000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x99552422feab0154
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4cc7cfe700c3ff3c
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_461 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_461 goalM u ys) : RunD dom_461 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_461 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_461.map (· &&& dom_461)).sublists.all
  (rootCheck dom_461 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_461 roots_461 goal_461 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_461

theorem low_461 : Lower dom_461 roots_461 goal_461 4 := S_461.noCircuit

def dom_462 : Nat := 0xcccc0000cccc0000
def goal_462 : Nat := 0xc044000000040000
def roots_462 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_462
def pairsG : List (Nat × Nat) := [(59, 63), (30, 62), (22, 54), (55, 63), (31, 63), (58, 62), (51, 50), (26, 18), (58, 50), (19, 18), (22, 18), (55, 54), (58, 63), (51, 63), (27, 63), (22, 62), (30, 63), (23, 63), (26, 62), (58, 54), (26, 50), (31, 62), (51, 54), (55, 62), (19, 50), (22, 50), (30, 54), (23, 54), (59, 62), (58, 18), (59, 50), (51, 18), (27, 18), (55, 50), (30, 18), (23, 18), (26, 63), (19, 63), (22, 63), (23, 62), (26, 54), (19, 54), (27, 62), (51, 62), (59, 54), (27, 50), (30, 50), (31, 54), (23, 50), (59, 18), (55, 18), (31, 18), (19, 62), (27, 54), (31, 50)]
def r1sG : List Nat := [0x3b, 0x1e, 0x16, 0x37, 0x1f, 0x3a, 0x33, 0x1a, 0x3a, 0x13, 0x16, 0x37, 0x3a, 0x33, 0x1b, 0x16, 0x1e, 0x17, 0x1a, 0x3a, 0x1a, 0x1f, 0x33, 0x37, 0x13, 0x16, 0x1e, 0x17, 0x3b, 0x3a, 0x3b, 0x33, 0x1b, 0x37, 0x1e, 0x17, 0x1a, 0x13, 0x16, 0x17, 0x1a, 0x13, 0x1b, 0x33, 0x3b, 0x1b, 0x1e, 0x1f, 0x17, 0x3b, 0x37, 0x1f, 0x13, 0x1b, 0x1f]
def r2sG : List Nat := [0x3f, 0x3e, 0x36, 0x3f, 0x3f, 0x3e, 0x32, 0x12, 0x32, 0x12, 0x12, 0x36, 0x3f, 0x3f, 0x3f, 0x3e, 0x3f, 0x3f, 0x3e, 0x36, 0x32, 0x3e, 0x36, 0x3e, 0x32, 0x32, 0x36, 0x36, 0x3e, 0x12, 0x32, 0x12, 0x12, 0x32, 0x12, 0x12, 0x3f, 0x3f, 0x3f, 0x3e, 0x36, 0x36, 0x3e, 0x3e, 0x36, 0x32, 0x32, 0x36, 0x32, 0x12, 0x12, 0x12, 0x3e, 0x36, 0x32]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x131313121212, 0x161616121212, 0x171717121212]
def goalM : Nat := goal_462 &&& dom_462
def NN : Nat → Nat
  | 3 => 1
  | 4 => 24
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7d721133
  | 4, 0 => 0xfde8908bd7af0f74cf277f6ac9f4985fc6db06f2b3b1ed49b015dc1bafe74015a525b34289adbefe732eeed0659d3d20623febca4bfd40b4481e84c53fbd587e3f39695f3810b5333035113625c3bf9d255663bf21e503ae179becaa14554ef4
  | 5, 0 => 0xf6db2179bd8da86fb3f55a01afd3315a9f229de694ae035089c6236a6f8c57f9481e84c521e503ae0ba2589807c39ca901cb4a52
  | 6, 0 => 0x7c39ca9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x35063
  | 4, 0 => 0x8b1074930c3483127449c404620e347b12846250746292749b0e34620c54624e4493d834924c24930e34624c04939834
  | 4, 1 => 0x4a0e2491c62493526461c6049312147b120462d074625064
  | 5, 0 => 0x128b12750492712498938d40c49c09262507593d893ac989315412624c80625074049871a024f625012624e9262d275
  | 6, 0 => 0x931274
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc880000cc880000cc440000cc440000cc400000cc400000cc000000cc000000c8c80000c8c80000c8c8000000000000c0c00000c0c00000c0c00000000000008888000088880000444400004444000040400000404000000c0c0000cccc00000c0c00000c0c000000cc000000cc0000004400000044000000000000cccc0000
  | 1 => 0xcccc00000c0c0000cccc000000000000ccc00000ccc00000ccc0000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffff7ffbfef7f7abd555d8f756df57aaabb1eeadbeaf515743d51b3fffddfbfc7dcbe18600b4300a1266e0670751c60f04000200800808ff7d57b3c4d4b201055098765698020220300c2037bfffdff7ff7f7647e63e2b8e7c2542baa2f0ab930000200100420279e7fd0f37c696
  | 1 => 0x6c7e67e3b8f7d218600bc320e5a77faefbf5feedf86100270881929
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2019e0214fe077fffffffffffffd84ff80e77fc1f900cf010a7f03b613fe039dff07ec27fc073bfe0fd84ff80e77fc1fb09ff01ceff83f0000e00006e033fffe3ffff23f9984fc00e7644134f600fe31007c09ec01fc6200f81bfcc3fbd603f137f987f7ac07e20e000da0000680
  | 1 => 0xffffffffffffffc7ffc97fffe5fd84ff80e77fc1fb09ff01ceff83f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xe4
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 20 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 0 = true)
def wireS (i : Nat) := if i < 20 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 20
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
  | 4 => 12
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa33e7eff7824ee1f2a36f1fc4c827b9c16c645ebd8da86fafd3315a75fed61b6f8c57f92518025a0ba2589807c39ca9
  | 5, 0 => 0xf89802b1ca4f338baa2e192f89459d5f87a7e2c8846835ad53b4d12b53312aec532ba4e3149dd1a407c39ca906d74a7b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x355d36
  | 5, 0 => 0xdd37
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_86 roots_86 4 s ws hint
  | 1 => checkCutEntry dom_438 roots_438 4 s ws hint
  | 2 => checkCutEntry dom_456 roots_456 5 s ws hint
  | 3 => checkCutEntry dom_461 roots_461 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_462 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_86 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_438 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_456 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_461 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_462 goalM u ys) : RunD dom_462 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_462 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
def RootG (s : Nat) := ((roots_462.map (· &&& dom_462)).sublists.all
  (rootCheck dom_462 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_462 roots_462 goal_462 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_462

theorem low_462 : Lower dom_462 roots_462 goal_462 7 := S_462.noCircuit

def dom_463 : Nat := 0xcccccccccccccccc
def goal_463 : Nat := 0xc044c0c400040004
def roots_463 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_463 : Lower dom_463 roots_463 goal_463 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 39, 55)] (by decide +kernel) (by decide +kernel) low_462

def dom_517 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_517 : Nat := 0xf070f0f000200000
def roots_517 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_517 : Lower dom_517 roots_517 goal_517 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0, 20, 21)] (by decide +kernel) (by decide +kernel) low_269

def dom_519 : Nat := 0xf000f000f000f0
def goal_519 : Nat := 0x7000f000200000
def roots_519 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_519 : Lower dom_519 roots_519 goal_519 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a0, 20, 21)] (by decide +kernel) (by decide +kernel) low_256

def dom_545 : Nat := 0xff00ff00ff00ff
def goal_545 : Nat := 0x7700f700270007
def roots_545 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_545 : Lower dom_545 roots_545 goal_545 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_289

def dom_548 : Nat := 0xff000000ff
def goal_548 : Nat := 0xf700000007
def roots_548 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_548 : Lower dom_548 roots_548 goal_548 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_279

def dom_561 : Nat := 0xff0000
def goal_561 : Nat := 0x270000
def roots_561 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_561
def pairsG : List (Nat × Nat) := [(20, 21), (19, 18), (23, 21), (19, 17), (22, 18), (20, 16), (22, 21), (20, 18), (20, 17), (19, 21), (23, 17), (22, 16), (23, 18), (19, 16), (22, 17), (23, 16)]
def r1sG : List Nat := [0x14, 0x13, 0x17, 0x13, 0x16, 0x14, 0x16, 0x14, 0x14, 0x13, 0x17, 0x16, 0x17, 0x13, 0x16, 0x17]
def r2sG : List Nat := [0x15, 0x12, 0x15, 0x11, 0x12, 0x10, 0x15, 0x12, 0x11, 0x15, 0x11, 0x10, 0x12, 0x10, 0x11, 0x10]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313101010, 0x141414101010, 0x161616101010]
def goalM : Nat := goal_561 &&& dom_561
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xde9914c498d1949194e7e8ea942e590f8c13e2e1823f8c277581da77312882fb2a539ab31a967a91
  | 4, 0 => 0x312882fb1a967a91
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8733831396538543630385136503863363238653
  | 4, 0 => 0x86338653
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfa0000f00000dd0000cc0000aa00008800005500005000003300000f0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffddf5fffffe5eb60eb60e49f149f101a1220a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x474d0245b8b21092474d0000b8b20000ef6dfdba
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 16 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 16 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def cutHitH (_ _ : Nat) (_ : List Nat) : Bool := false
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_561 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_561 goalM u ys) : RunD dom_561 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_561 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_561.map (· &&& dom_561)).sublists.all
  (rootCheck dom_561 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_561 roots_561 goal_561 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_561

theorem low_561 : Lower dom_561 roots_561 goal_561 5 := S_561.noCircuit

def dom_562 : Nat := 0xff000000ff0000
def goal_562 : Nat := 0x77000000270000
def roots_562 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_562 : Lower dom_562 roots_562 goal_562 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000000000, 20, 52)] (by decide +kernel) (by decide +kernel) low_561

def dom_568 : Nat := 0xff00ff
def goal_568 : Nat := 0x270007
def roots_568 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_568 : Lower dom_568 roots_568 goal_568 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000, 5, 21)] (by decide +kernel) (by decide +kernel) low_561

def dom_570 : Nat := 0xff00ff00000000
def goal_570 : Nat := 0x7700f700000000
def roots_570 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_570 : Lower dom_570 roots_570 goal_570 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00000000, 34, 35)] (by decide +kernel) (by decide +kernel) low_288

def dom_571 : Nat := 0xff00ff00ff00ff
def goal_571 : Nat := 0x7700f700270007
def roots_571 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_571
def pairsG : List (Nat × Nat) := [(5, 21), (7, 39), (4, 36), (35, 39), (5, 37), (22, 54), (20, 21), (6, 38), (20, 52), (55, 39), (51, 50), (3, 2), (19, 18), (3, 1), (23, 21), (35, 33), (55, 53), (4, 0), (19, 17), (5, 1), (22, 18), (35, 34), (55, 54), (51, 49), (6, 2), (20, 16), (4, 38), (6, 39), (5, 39), (4, 37), (5, 53), (20, 54), (20, 53), (6, 54), (4, 21), (4, 52), (3, 39), (35, 37), (3, 33), (23, 53), (22, 21), (4, 2), (35, 50), (6, 34), (51, 54), (22, 52), (4, 1), (35, 38), (5, 17), (4, 32), (3, 18), (23, 39), (20, 36), (20, 18), (19, 50), (7, 21), (51, 39), (22, 50), (3, 17), (5, 36), (19, 49), (20, 17), (7, 38), (6, 18), (6, 36), (5, 33), (3, 34), (23, 54), (35, 49), (20, 48), (22, 38), (19, 21), (51, 53), (7, 37), (4, 16), (23, 17), (35, 1), (55, 21), (35, 32), (51, 18), (22, 16), (55, 52), (19, 2), (55, 49), (35, 2), (3, 0), (20, 0), (19, 1), (51, 33), (55, 50), (55, 37), (5, 0), (51, 48), (7, 2), (6, 0), (51, 34), (23, 18), (22, 2), (19, 16), (55, 38), (7, 1), (51, 17), (4, 54), (4, 53), (4, 39), (22, 39), (5, 52), (7, 53), (6, 21), (20, 38), (4, 33), (3, 38), (6, 52), (35, 54), (19, 54), (20, 50), (20, 37), (3, 37), (22, 53), (5, 49), (4, 18), (3, 50), (19, 53), (20, 49), (6, 37), (6, 50), (3, 49), (4, 17)]
def r1sG : List Nat := [0x5, 0x7, 0x4, 0x23, 0x5, 0x16, 0x14, 0x6, 0x14, 0x37, 0x33, 0x3, 0x13, 0x3, 0x17, 0x23, 0x37, 0x4, 0x13, 0x5, 0x16, 0x23, 0x37, 0x33, 0x6, 0x14, 0x4, 0x6, 0x5, 0x4, 0x5, 0x14, 0x14, 0x6, 0x4, 0x4, 0x3, 0x23, 0x3, 0x17, 0x16, 0x4, 0x23, 0x6, 0x33, 0x16, 0x4, 0x23, 0x5, 0x4, 0x3, 0x17, 0x14, 0x14, 0x13, 0x7, 0x33, 0x16, 0x3, 0x5, 0x13, 0x14, 0x7, 0x6, 0x6, 0x5, 0x3, 0x17, 0x23, 0x14, 0x16, 0x13, 0x33, 0x7, 0x4, 0x17, 0x23, 0x37, 0x23, 0x33, 0x16, 0x37, 0x13, 0x37, 0x23, 0x3, 0x14, 0x13, 0x33, 0x37, 0x37, 0x5, 0x33, 0x7, 0x6, 0x33, 0x17, 0x16, 0x13, 0x37, 0x7, 0x33, 0x4, 0x4, 0x4, 0x16, 0x5, 0x7, 0x6, 0x14, 0x4, 0x3, 0x6, 0x23, 0x13, 0x14, 0x14, 0x3, 0x16, 0x5, 0x4, 0x3, 0x13, 0x14, 0x6, 0x6, 0x3, 0x4]
def r2sG : List Nat := [0x15, 0x27, 0x24, 0x27, 0x25, 0x36, 0x15, 0x26, 0x34, 0x27, 0x32, 0x2, 0x12, 0x1, 0x15, 0x21, 0x35, 0x0, 0x11, 0x1, 0x12, 0x22, 0x36, 0x31, 0x2, 0x10, 0x26, 0x27, 0x27, 0x25, 0x35, 0x36, 0x35, 0x36, 0x15, 0x34, 0x27, 0x25, 0x21, 0x35, 0x15, 0x2, 0x32, 0x22, 0x36, 0x34, 0x1, 0x26, 0x11, 0x20, 0x12, 0x27, 0x24, 0x12, 0x32, 0x15, 0x27, 0x32, 0x11, 0x24, 0x31, 0x11, 0x26, 0x12, 0x24, 0x21, 0x22, 0x36, 0x31, 0x30, 0x26, 0x15, 0x35, 0x25, 0x10, 0x11, 0x1, 0x15, 0x20, 0x12, 0x10, 0x34, 0x2, 0x31, 0x2, 0x0, 0x0, 0x1, 0x21, 0x32, 0x25, 0x0, 0x30, 0x2, 0x0, 0x22, 0x12, 0x2, 0x10, 0x26, 0x1, 0x11, 0x36, 0x35, 0x27, 0x27, 0x34, 0x35, 0x15, 0x26, 0x21, 0x26, 0x34, 0x36, 0x36, 0x32, 0x25, 0x25, 0x35, 0x31, 0x12, 0x32, 0x35, 0x31, 0x25, 0x32, 0x31, 0x11]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_571 &&& dom_571
def NN : Nat → Nat
  | 3 => 2
  | 4 => 15
  | 5 => 46
  | 6 => 20
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8c327f41648fda86
  | 4, 0 => 0xffe10c58efccef24dc31a6d3d7e6d060b8cdbf20b104620cacddbe958b154af384b70992806c331f79dc3dca249362c715be289f0e2a7511087eff4d
  | 5, 0 => 0xfbc0e648fba6b2a3faf4079df75bdc30f1f0cc3ff1d8bda1eda5f5cce9e6352ee59b5ebbe5812b16e4e2c678dd4f12eadbcb44b2d8b3c86bd0ea6b57cd694bbccb208a19a2603a0a8a7cb80d836265637da00efb626d0b085a5c8bd0574932714e541fb13ddeee853d25ada7390a903a374a5965355c509334d4eecf2cc065d42c912aec280e3ec227f40b1d2206c7371e3e24b91dbbf0c41da1bd1f16338da813ebd6bb090ef8190636f04204c421a604a9ee0102e1ee8f
  | 6, 0 => 0xece08e9de6c747f5dba120f8b118545baa83fa32a031ac348739dd167e36a1b87cd87af279ebcb4579d197a0701bb13c68111a2b5f12804e59a155e64f7878a047cf14f8236d2b7b199d117201f7fd82
  | 7, 0 => 0xfc6186b5a5e2e6eb
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x85328e12863
  | 4, 0 => 0x95f64a485d40a464e341484e343471840d465840a4859288485938a46502814850283495940a48a0587489f3cd47cf340465838d4
  | 5, 0 => 0x85f64d256485940d58605870d5f6161c35658587095f64f34156585d61d617cf34358593cd095f6581c558595cf355f652281585a65235617d2283585948a094085940a4
  | 5, 1 => 0x85f64f29637d948d585940d296164f38d59a17cf3561799587585c65035627d61c3502164e352165034b57d960f35617db48d57dc61235616561c45859450355f65848a5
  | 5, 2 => 0x7d61c3055958708158595d229615870c2565758705617d940a58575870d5f647141585f1c50d61647142589f6561d5f6561c058595c715617dc3cd5
  | 6, 0 => 0x1f65858750217d93cd50217d948a501f6561c1585f65650760217d61c350216561c2502165758750217d91c5585f65758769a17d9587685f65234a685f65654760217d64835021657592585f71948d6
  | 6, 1 => 0x85f6561c3685f65234c685f65234b69217d948d6
  | 7, 0 => 0x85f6561d617d95925
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a000a0a0000000a00000880088008800888800000088000080008000800080770077007700775f005f005f005f5500ff005500ff550055005500555000f0005000f0330033003300330f00ff000f00ff0f000f000f000f0000ff000000ff00000000ff00ff00000000f000f0
  | 1 => 0xff000000ff0000ff000000f00000fa00f000fa00f0f800f800f800f8f800f000f800f0f8000000f80000f000f000f000f0f000f000000000f0000000f00000cc00cc00cc00cccc000000cc0000c000c000c000c0af000f00af000faa00aa00aa00aaaa008800aa0088aa000000aa0000
  | 2 => 0xff00ff00f000f0ff00ff00aa0000ff00ff00880088ff00ff00880000ff00ff000f000fff00ff00000000ff000f00ff000f
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x800c192e0a2a0a488900805049421300000009060a280800080080004142004626883db7befb9c55cc94f000e5fe0a0404002d978ea9881148108000c5560000000819260a2a084088008000414202b9d977c248410463aa336b0fff1a01f5ff7ff3e6d1f5d5f5b776ff7fafb6bdecfbfbffd268715677eeb7ef7fff3aa9ffb95973c240410461a2326b0faf1201e4b9d97fd268410663eab36b0fff1a01f7899865c0084004222833420df60a0155f7a7ddf4f9b4d797ddc7de7e7daebc9f4626802491b4d1941544947000a4bc08f3a3ddd068305617cc87ce7e7d2aa89ffffdffd768e50eeffeff6bdfff1e79f7b9d97fd368410e6beabb6b8fff1a41f7
  | 1 => 0xc5c222f97cfa9e83378318182d557600858222b974ba9682338318182d14760bddd7fffffcfafebfbfb7b8fffdf57f7ffffffffffffffffffffffffffffffffbddd7fffffcfafebfbfb7b8fffdf57f70c5c222f97cfa9e83378318182d55760b9d97fdb6e4b2e6beabb6b8fff5b43f700000008060a200000000000004102000858220b064b2868223821818251436076679a3ff7bffbddd7ccbdf209f5feaa0444022f978fa9c81348318000d5562030411a1b660b2a49c2882982095142a24626802d97bef99c154c94f000e5fe0846a68c3dbfbefb9e5dcd94f050edfe1b4626883db7befb9c55cc94f000e5fe0a0404002d978ea9881148108000c55600
  | 2 => 0xb9db7ffbff5bff7bebbbffaffffbc7ff0406002d979ef998114894a000e5d6084626883db7befb9c55cc94f000e5fe0a0406002d979ef998114894a000e5d6084626802c97bef1941544947000e5be0800020028971af1100100942000e186084e7ea22f97fff9fc377cb5f182f5ff68
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x14701b8004002380018801b57801425b044018800000218000800185400140410000030000000000010800101800020a000000000000000000000000000000000000030000000000010800101800020afffffcfffffffffffef7ffefe7fffdf5eb8fe47ffbffdc7ffe77fe4a87febda4333fe75ffff7d66fcb7efe7abf7abfbe230fa44ffa77c46dca76be0a87721da41037a748040202494918b03abc4003bedcf15cb45deb7fb33c9361ed628fe155fbb8e33ffffdde77ff7fce703fbebe9eeb884037fbfddc36b6674e4003bebc001030e31aedf45247491aca703d2aaa9e8100103768f5bc80a4a54304031e784100001000000020800080010400004041
  | 1 => 0xefcf1ce5120badb8b6e5358fc2d555616ecf1cc0120a21b812c0358fc0c14561dcf7bfe8040a2bd97d99b1bffcc543ff1477bfc8040223c94998b1bffc4143ff1477bfc8040223c94998b1bffc4143ff04471cc0000221880080318fc04141611477bfc8040223c94998b1bffc4143ff1477afc8040203494918b0bbfc4103be04471cc0000221880080318fc0414161230ea34ba214804cc36c9e129d701eaa230e00410200800882641402805014200006a34800000048410890129c4002aaefc858b7fbfdfdb6b6e74fc543bffc41dcf05bb005883b92358941f5788de25bccc01ba000082990358901955885424bccc018a0000829903481018540854041
  | 2 => 0x7effffc8970a63ff5bdabdfffce1c7fffeffffe8970a6bff7fdbbdfffce5c7ff7effefc8970a437f5b5abcfbfce187be7effefc8970a437f5b5abcfbfce187beffffefffffffdf7fff7ffefbffffbfbe7effefc8970a437f5b5abcfbfce187beefcf5cf7fbfffdbeb6e77fcfc3fffd61
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1041800041050001041000041030000841800021050000840c00021010000840000000060000001400000040000000c0000002000000040000000
  | 1 => 0x23040c004c1000012040400481000004840c000e10300038400000a10600028414000a1030002840000081010001840c0006101000184000004107
  | 2 => 0x2440620004030818100c2030024040c008c106
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 39 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 7 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 39 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 39 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 39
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
  | 4 => 8
  | 5 => 52
  | 6 => 61
  | 7 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x5b79c01e
  | 4, 0 => 0xe726fff0d2292f6cb986fffe8c02406e8804fba25a5c8bd049115d3543260e91
  | 5, 0 => 0xfc6186b5e9341ae9e28bf070ddb87ce0da5ae199d6128b22d40b6283d1cd20ffcd81d21acd81068ccc715bb3ca3b487ac7bf84efc77dfd18b49569eeaf06e65ca9a22276a81174c1a5e2e6eba542467ea0dd3c669d685ced9bf75a599bb89c909b722c75972756028f1cbef189535bcc854ca4e8846a38f079ebcb45701bb13c626f596e60a3d157581ce07656811df354055a6853d20a0349535ae241f758e9345678dd300ba26a2ff16ec527b801ee263b8861236d2b7b2352f7d62058882d199d117211927a610bee6b3e01350e88
  | 6, 0 => 0xfc6186b5fab4a6aef7570b67f150752eede69525e0ba0062dd1e0fa6d8f9f269d887ca38d647c573d1cd36f1cf4fe8d5ca21c25cc5933e73c53e9485bf98b147bef1a836be4f6e8cba2e0454b2815ddab0da472bacffbdbdac3a71beab52ddb6a5e2e6eba3f876e69e84cc2d9adf2fac9661eed3963660d182092a6e7fb17ead6e2182756ddf7d2468c866b267d0cec256811df355bbd1f454055a6851d9c0a146d497d944608fe23ed527902f7892332932dee3284bd6bb27b801ee2659db282352f7d61fde185d16175111157048001249c6e811927a6110aca41e0ed4e76f0893e0840778d18a066ea6de0322b61c003c1023
  | 7, 0 => 0xfab4a6aea3f876e6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x24
  | 4, 0 => 0x52234d35c363
  | 5, 0 => 0x24a1071d74478dc21c80f40a01c0d85d12c180248175e45c35e64c85134765155b7166957d3087
  | 6, 0 => 0x4000004b00100000004528500000b0030002c200620000a1401863c004020120604500828504b005380180
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_289 roots_289 6 s ws hint
  | 1 => checkCutEntry dom_444 roots_444 6 s ws hint
  | 2 => checkCutEntry dom_519 roots_519 5 s ws hint
  | 3 => checkCutEntry dom_545 roots_545 7 s ws hint
  | 4 => checkCutEntry dom_548 roots_548 5 s ws hint
  | 5 => checkCutEntry dom_562 roots_562 6 s ws hint
  | 6 => checkCutEntry dom_568 roots_568 6 s ws hint
  | 7 => checkCutEntry dom_570 roots_570 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_571 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_289 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_444 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_519 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_548 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_562 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_568 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_570 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_571 goalM u ys) : RunD dom_571 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_571 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 46 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 22 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 20 0 = true)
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
def RootG (s : Nat) := ((roots_571.map (· &&& dom_571)).sublists.all
  (rootCheck dom_571 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_571 roots_571 goal_571 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_571

theorem low_571 : Lower dom_571 roots_571 goal_571 8 := S_571.noCircuit

def dom_577 : Nat := 0xffff0000ffff
def goal_577 : Nat := 0xf0f700000007
def roots_577 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_577 : Lower dom_577 roots_577 goal_577 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_294

def dom_588 : Nat := 0xffff0000ffff0000
def goal_588 : Nat := 0xf077000000270000
def roots_588 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_588 : Lower dom_588 roots_588 goal_588 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 17, 19)] (by decide +kernel) (by decide +kernel) low_462

def dom_599 : Nat := 0xffffffff
def goal_599 : Nat := 0x270007
def roots_599 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_599 : Lower dom_599 roots_599 goal_599 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_568

def dom_602 : Nat := 0xffffffff00000000
def goal_602 : Nat := 0xf077f0f700000000
def roots_602 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_602 : Lower dom_602 roots_602 goal_602 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000, 34, 35)] (by decide +kernel) (by decide +kernel) low_313

def dom_603 : Nat := 0xffffffffffffffff
def goal_603 : Nat := 0xf077f0f700270007
def roots_603 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_603
def pairsG : List (Nat × Nat) := [(40, 44), (29, 61), (59, 63), (42, 46), (5, 21), (28, 60), (43, 47), (30, 62), (57, 61), (7, 39), (4, 36), (14, 46), (35, 39), (56, 60), (13, 45), (5, 37), (15, 47), (22, 54), (55, 63), (12, 44), (20, 21), (31, 63), (58, 62), (6, 38), (41, 45), (20, 52), (55, 39), (57, 49), (51, 50), (26, 18), (58, 50), (9, 1), (29, 21), (3, 2), (10, 2), (19, 18), (3, 1), (23, 21), (35, 33), (55, 53), (24, 16), (56, 48), (4, 0), (19, 17), (42, 34), (5, 1), (22, 18), (41, 33), (35, 34), (55, 54), (51, 49), (6, 2), (25, 17), (8, 0), (40, 32), (20, 16), (58, 63), (13, 61), (56, 62), (10, 46), (4, 38), (9, 45), (6, 39), (11, 47), (12, 60), (51, 63), (20, 60), (43, 63), (5, 39), (8, 44), (4, 37), (27, 63), (12, 46), (35, 47), (5, 53), (56, 61), (42, 47), (41, 61), (22, 62), (20, 54), (12, 45), (14, 62), (41, 47), (6, 46), (29, 63), (40, 60), (25, 61), (5, 45), (20, 53), (30, 63), (28, 62), (7, 47), (4, 44), (24, 60), (6, 54), (14, 47), (23, 63), (4, 21), (15, 63), (42, 62), (40, 45), (57, 63), (13, 47), (40, 46), (4, 52), (26, 62), (28, 61), (3, 39), (35, 37), (58, 54), (3, 33), (23, 53), (26, 50), (56, 44), (22, 21), (43, 46), (4, 2), (31, 62), (41, 49), (35, 50), (24, 17), (56, 49), (6, 34), (57, 53), (51, 54), (43, 45), (10, 18), (42, 50)]
def r1sG : List Nat := [0x28, 0x1d, 0x3b, 0x2a, 0x5, 0x1c, 0x2b, 0x1e, 0x39, 0x7, 0x4, 0xe, 0x23, 0x38, 0xd, 0x5, 0xf, 0x16, 0x37, 0xc, 0x14, 0x1f, 0x3a, 0x6, 0x29, 0x14, 0x37, 0x39, 0x33, 0x1a, 0x3a, 0x9, 0x1d, 0x3, 0xa, 0x13, 0x3, 0x17, 0x23, 0x37, 0x18, 0x38, 0x4, 0x13, 0x2a, 0x5, 0x16, 0x29, 0x23, 0x37, 0x33, 0x6, 0x19, 0x8, 0x28, 0x14, 0x3a, 0xd, 0x38, 0xa, 0x4, 0x9, 0x6, 0xb, 0xc, 0x33, 0x14, 0x2b, 0x5, 0x8, 0x4, 0x1b, 0xc, 0x23, 0x5, 0x38, 0x2a, 0x29, 0x16, 0x14, 0xc, 0xe, 0x29, 0x6, 0x1d, 0x28, 0x19, 0x5, 0x14, 0x1e, 0x1c, 0x7, 0x4, 0x18, 0x6, 0xe, 0x17, 0x4, 0xf, 0x2a, 0x28, 0x39, 0xd, 0x28, 0x4, 0x1a, 0x1c, 0x3, 0x23, 0x3a, 0x3, 0x17, 0x1a, 0x38, 0x16, 0x2b, 0x4, 0x1f, 0x29, 0x23, 0x18, 0x38, 0x6, 0x39, 0x33, 0x2b, 0xa, 0x2a]
def r2sG : List Nat := [0x2c, 0x3d, 0x3f, 0x2e, 0x15, 0x3c, 0x2f, 0x3e, 0x3d, 0x27, 0x24, 0x2e, 0x27, 0x3c, 0x2d, 0x25, 0x2f, 0x36, 0x3f, 0x2c, 0x15, 0x3f, 0x3e, 0x26, 0x2d, 0x34, 0x27, 0x31, 0x32, 0x12, 0x32, 0x1, 0x15, 0x2, 0x2, 0x12, 0x1, 0x15, 0x21, 0x35, 0x10, 0x30, 0x0, 0x11, 0x22, 0x1, 0x12, 0x21, 0x22, 0x36, 0x31, 0x2, 0x11, 0x0, 0x20, 0x10, 0x3f, 0x3d, 0x3e, 0x2e, 0x26, 0x2d, 0x27, 0x2f, 0x3c, 0x3f, 0x3c, 0x3f, 0x27, 0x2c, 0x25, 0x3f, 0x2e, 0x2f, 0x35, 0x3d, 0x2f, 0x3d, 0x3e, 0x36, 0x2d, 0x3e, 0x2f, 0x2e, 0x3f, 0x3c, 0x3d, 0x2d, 0x35, 0x3f, 0x3e, 0x2f, 0x2c, 0x3c, 0x36, 0x2f, 0x3f, 0x15, 0x3f, 0x3e, 0x2d, 0x3f, 0x2f, 0x2e, 0x34, 0x3e, 0x3d, 0x27, 0x25, 0x36, 0x21, 0x35, 0x32, 0x2c, 0x15, 0x2e, 0x2, 0x3e, 0x31, 0x32, 0x11, 0x31, 0x22, 0x35, 0x36, 0x2d, 0x12, 0x32]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_603 &&& dom_603
def NN : Nat → Nat
  | 3 => 4
  | 4 => 9
  | 5 => 72
  | 6 => 268
  | 7 => 183
  | 8 => 27
  | 9 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9ee9bd01862b75b01c36abc6188f4302
  | 4, 0 => 0xcb774984bf204a5a81557b67603206ff5d4fcf0a59a8664648c43849451ccf85446ab479
  | 5, 0 => 0xdd4ff3afcc8851f8c470d8a9c3e89461c3d6a59ac18465b3b980e11fb7036342b5d9785baf8cf0ebade307eaa28c2dbfa1208d469fa8a2719e52bebb9c0139ad9744061095b4b23d8db12da98cbf938289dd5b8d88d93a8b872f3b348635f2c9803275857f2511737b0e0586713ea4606d973b9c674ab42c66f3732f665d2ae465ec1033654cd2c562b25cee61c1334956c6de3d55890398532473154c31d025485c2130480e401547e8f49b456ef0ea426e96cf40109a773ab8354736e2d4b434477b1d2e92cc372e3601672b555670291261de200899fe197ef68a188d3fc016dbce1e1611eec413ce73fd0c2f7909074924950347fcaf030c876500939344
  | 5, 1 => 0xffcc0356ff92660dff45a001f057eb61efe548d7e56d6153e55d044bdd8998ce
  | 6, 0 => 0x32f5f61732e126cb32200322315701d72ff59bfc2f2c513c2c1e47902be73d6c2b0a7a6729cf694f2921c645291ded7528e6e35126935ba62439e7b22306f5d3228b2f0c22041fc6210bb71c1ed09e981e373b2d1ce577e41c36631e1c19d1641b6e41da1ae6f38e195a53cc18bb4096187e683f17c6d91617c2dd2715934ec9154222dd150b18b914e1f3501475ed20123b9fa71204ad161204354111ea90ce1103ae0910eb2ea0107cdaed0f7fec460ef68bd70ebba0420d5c45450b9cfd680b63f12009a36db3092eb72508c1d8ed081edd5006b87cd8064990ab051a70290512fb1603ae37140343d3130209839601ce043e01bd31e001a93b8100c2532b
  | 6, 1 => 0x6db97ab26d0a65c46c9e26fa6b5daa556a465c8568f919d266e1cc2b66aac20764ae075363d1f0496268c7cf61496f5c60e63aad5f3c4d2a5bfdc8aa5b6786c85ae6463b59ce09a75945eac858bf17ac58649ea35738c896559e820454fd59b754d1b959545fc3a052e29919516cca445099387a506e1dd750611a0f4fb8f3ee4f91ba844e8bcd6a4e4b38974dfa0ad24dc300ae4d5361564d0c818a4ce64d9149048fea47400353467bb2cf465ba8fa410858d240d5f86d3f6dac1a3f47b2463ee6d8fe3d6089e83d42ef0a3bc64356397b39cb38d273d938bd058c380ca82238056af637e7ff553688db6135dd40bb34fe6a9b34b38ebc338b4b38337d6c42
  | 6, 2 => 0xb0038a3aad18accdacc00208aaab048eaa97eb07aa60e0e3a95fca9ea912cbeda6f101bca47b790fa42571a1a2afa2cca261922aa02ba48c9f5ea92b9ecf5b589e43d83e9d9eef069d76eacb9d13f6189c9b15ea9b420a5999c7a866979aa19597022c14963c479196053d6d95c3676394e8f0b391cf1022914e1a25914187ef912c148590d2c5e0903f685c8f3fe9718a1523d38a005027894a959188713ab0841c5199833bb76a8328a1a08216901b81998c298013cc767c6408e37c2cfebf7bcd87f77b3832d67ac3297d78bf5ca8788703ab75c83e267460844f74297a2b73e2144b71fc7d6d71c26aee6fe41cbc6f7256e36ed598656ec210d36dde91da
  | 6, 3 => 0xea56a691e8fb7974e7c7aa71e560dab6e4dd52a9e2916389e25321fde106c93bdf4468d3de05a422dd3ebcc5db82aadedac4b914da19ac6ad8b6fc03d7074207d5e9551cd1df4d7cd118170dd0b3776fcf19ba42ce17bcf2cdc5547acc7fa221cc297f94cb0513fbcae04b3ecad6f8dcca159007c9dbc8e8c73daf87c56c2a25c5554ed3c52479d1c4ed9b7cc42d6574c3ff4a55c3d19293c3c84031c38bc991c35ac0a9c34b3617c0c9406abe91f949bc98826dbb019654ba3bf25aba0f5725ba04a7adb98bc77fb8013c39b78ee168b6db38c1b68b6d64b566c70eb4276578b3b56fbfb39fe714b337a89eb32d7ce1b3009e7ab2f44e29b2ae8922b16f998e
  | 6, 4 => 0xfc69a237fbedb488fb31d50ffaa29aeff5a7ad98f55ae98cf1c4bebaf03c0e65ef42ecffeefebad1eda42904eb5ff07a
  | 7, 0 => 0x5f83829a5f6eb34e5dd0ab795ac1f24f5a9cf1fb59832d9e58c2ef5958bcfd2358abd4135874c9ef55f1982d52996d675166de985096c19f50575e7e4f5a6fd74ee18fa94c91aa374c3100eb4b5e2b1b4a8146ef49f28eb048ee74cf473a6d9245595264429e32f03e0301fa3c46c9e63bd23dc43ab7b46f3a8040e638c12eb935c8b3763582312934fa8f3d34aeaf24304cf6a42f1d70902e1d68462d7eac952726dd4726288e0a225d24ad211250651ffff4711e99e7201a3aa1de1a0397ba18917f9411b9d10d1182c6e9108dfb000a5730a809b64c79097f4255086df8bb0776ae1a07183318058d059f04c81f0d0394ce8a0229321f01964a34015f4010
  | 7, 1 => 0xbc4e049dbac6ac71b9f29e1ab44ffd55b274a0a9aeb01bf6ae3e33f2ae3841bcab9cf222a91df0a2a82101fba7a821cda69019b1a6375980a347d913a0fb542d9e847f4f9e4ff7719e33d4ec9be65e189a47073598999b3d97b3ec9a9723cc68964c72dd94d7dd48937e4693936f58ae93384e8a9087d0fd907998f8905f7ccc8f08bc468f03ca238e3c73528c6c2dc88afd75c2871a86e486453eb9857eb1fe845b963e82f9f12e7ec15c8f7d4b8dba7d26c4fd7d1d729b7a9eb29b78c6869577e72bb370d8730870cbec126c55d0e469548d246921b280666ddf3765dd7ad363b6134d627cde9d6245d479617ede3e605c2bfe605adc255fdec53c5fa62453
  | 7, 2 => 0xff99db15fdf78c58fda5a390fb9149f6fa33b007f6b5bc52f6a31c8af3733036f1602d61f1411580f0727313f05897d3efea5e8cefde0dcbefa703a7ee00b611eadc87a5ea5321e1e93d90ece78f22d7e6195402e5c3e601e53c6fd6e23c15bbe04d6edddbc08352d9f45ebad9d6dad7d6827ea1d4c37444d451e8cfd43ca128d2b65212d11c0b80d10ff778d07c43bacfaad01acf73c5f6cf65523eceaec75ace604b23cbdea38bca0956e6ca04774ec8c8f4e6c84bbe41c7d9c888c5a94d80c5093225c4821966c3ddde01c1740fbac13d0596bf34715bbdb9a108
  | 8, 0 => 0xfe777aaaee18b783ee12c54dd43a869fd358ca24ce16f6e3cad7f953c2d474bfbab4727aa8fc3611a5d0888e8c0b847c88c8f8608533d5f584fccbd17a923800770ed37275a3370764bb1a684c8d80f42a2da57229b5cb381b9b06e319b15e68141724b912a155e411c9fc59
  | 9, 0 => 0x69904ec93e51fe3b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 53
  | 9 => 46
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x84c4c1e7923ce0b12e7260b13
  | 4, 0 => 0xcf099984cf25411478c5097478c4c12478c4b91492f18914cf059974cf260b34cf2630b4
  | 5, 0 => 0xcf159a708ba1e1c2e2d73cd785c5ab86670c095ce9c98b10b9ebc5609d5e336278bae77884b8b5cf25e332cb9f0498ecd73c97accd2e6af158a75ceccb9412b9de34669d73bc66b0babc74cce175
  | 5, 1 => 0xcef0e9716b9ea454e2d6bbd629c9abc6678b815cef19970cb82bd28ac570578a9c62c978e589c5cf522b320b35e332e0573bc3c5c5abc6270b8b578cce1700af1cb1305173bc6accc2d48acd8a75
  | 5, 2 => 0xaf158a704b9ce1716255e1c2e2c0ae778ccc125cef199722b35e39626164bc70cce2e792f19915aef189c2eb522b34e055e386660a2bc66c4c97592f19b132acd89c2e2573bc66643abc7270c0c5
  | 5, 3 => 0x78cce1718b55e33385d73cb78ccbae878cce1759af1c3330b9d9992e255e33325c0abc66c4b94592f199902acce17120573bc6684babc72c4f185cf15e2b4eb9de192e2d70578ac482e792f0c8b5
  | 5, 4 => 0x9af19b12eb9ea528acd5e332e500ab96270c095cf29e332eb9de17282d5e3b6270babc70ccf185
  | 6, 0 => 0xcef19af405db0334e4c6096019de1c2e2d73e078ccb95678cd8a02e09b3e078ccd076a8f19b14e4db3e092f19956c0f1c333861b3bc669c9846c145e131605b3e1784c80b6caf13931605b3bc6ecd0186c15e2b34e059e3362bd3936
  | 6, 1 => 0xd181e202e2db43c4e4c582678e599c3005b3dc78cd0186cef19af2641b0386680c096cf15e334e39b3bc76cce176c0f19b1345db3d478cd0176a2f19b15c4d99ae4e4c481678cd8932009b3de78cd0176c125e336269b04078cc9816
  | 6, 2 => 0xc15de272631b34578cd8a76cf522b35c9db2bc72c50186cf35e33385db3b96670c09678d99a03005b460784c80b6cef199a2e09b5e778cce176c115e271605b3c68af19a76d4f19ad4e4db3c978ccd026cf51e332641b3de78cc9906
  | 6, 3 => 0xc0f1893202db04978e58a06cf95e393461806792f19995c0f19932001b3bc5e9c98b6c0f18a02e2d9e314e4c5826019d99c2e2573e09af19976cf82dbc549db03c6680b80678cd3930401a2bc66c57276ced99a03025803c6670b815
  | 6, 4 => 0xcf45e2e262db3bc2640582678cd7272631b3e092f0d0b6d1828bc664db0bc4e4c5816cf9abc5669db3c578cd7106d195e334e4db3e078ccf976cef10171609b3c578cd8276019de33325d73d4789c98b6cef19b1385db3e68af19906
  | 6, 5 => 0xd1822bc669daa3c669c9816cf75e33385db0336280b89666c53931209b3d378cc9906c0f1ca03031b03c4e4c580678cd7a72605b3c078cd7136cf4de33405db3e278cd3936c0f19b1385db3e14e4c5896cf81e1a2e2db3e078ccd976
  | 6, 6 => 0xd1813931625b2bc70cd0186c0f199a2e05a8bc66b89816cecd01712099e3326401016c125e333405b3c578b938b6c0cd8932025b3de669c9896c145e332631b2bc669c98c60182bc5629d73e68af138b678cd0170405b3bc6680c0a6
  | 6, 7 => 0xc15de312641b3bc6680b8e6cef1cb33051b0528af19b16cd15e334e05b04578cd38c6c15de31405dabbc629c9826cf662bc669d803c72c4e18578cd8a72639b3e06668b896cf82a45669db3b326404826cf25e333465b3bc66b8c976
  | 6, 8 => 0xcef199c2e05b03c26405816019de332e5173c978e599c67af19b14e4db3d28af19826c0f101716059e27262c1016cef19932039b3bc6670b8b6c0c53931625b4e778cce176cf81e1c2e2da2bc66b93816c0cd3931201b04978e19a06
  | 6, 9 => 0x78e58a03009b3bc4e4c70b6cf82b45669db3d77acd3936cf868bc262db3bd78cc9906c0f199c2e059e3362b89906a6f19a72605b3e026405896cef5e33405db3e0af4a2b3678cd8ae405db3c978d99a06cf810171625b3a7262c4826
  | 6, 10 => 0xcf622bc669db3dea2f19936c0f9e314e4db03326404816caf19b12641b3e078ccc976cf82945782db3e092f19996a2f19b12609b033405c4816669c9890405b2bc66c50176cef19ae345db3e078e4c156cf8199c2e25b3c978cd71a6
  | 6, 11 => 0xcef17202e2da2bc66c53826cf5de33385d9e334e4c7016d181e33405db43c669c9826cf82bc5629db3e578ccd176cef5e27262db3bc7268c026d1828bc262db465789c98b678cd7272601b3e18af138b6cf8244578cd803c70cce185
  | 6, 12 => 0xc09c98b1205b2bc629c98b6c145e332601b3e098f19976cef1713202db2bc669c9806cf35e396661b04578cd8906cf7a2bc669db0528af19816c155e33405db3bc669c98d6aaf19a72609b3e0af155276cecd3931c25b46078cc9906
  | 6, 13 => 0xcef19a7260db05a8af19a76cef19ae385db3e57880b8b6c0f19a02e31b3d78acd382678cd393180980679af19975c101e33624db3e478cd39367af19a72605b3c578cc8026cef1cb13861b05178c498b6d1822bc4e2db05578cc9906
  | 6, 14 => 0x78cd3a01c05b3b35c80b896c115e314e2d9e335c4c8016cef1cb33c61b04578cd3806cf01e332609b0568acd8a7678e19a03009b3e5784c80b6cf82bc56641b03c664c80c6c0f1cb138619e335c80b81666c57272625b3d1784c5826
  | 6, 15 => 0xcf81c9a3025b66778cce176c0f1393182db3bf78cd3936caf19932005b3e08af080b6c0f1c9a3005b3e078ccb946a2f19930405b2bc6680b816019de333c5d73c5789c582600f19b1385d73bc66a53936cecd7132025b0396280c096
  | 6, 16 => 0xc115e332005b3d178cc98e6cf85e202e2d8067a9159a75ceb93931625a2bc669c1016cf8203c262db460669c9896cf4a2bc66b9b3bc669c985678b93931605b3e09d159a76
  | 7, 0 => 0x19f03326404b00cf819a02e258067669c98904c0303c664c8016c0f19b14e949b80c0f19a02e05803c669c98202daf3e078cc9907cf822bc669c0b80c0cd8a72625b3e08af19a746e033e078cce176cf81cb340604be7c0cd3a62625f5e7c0f19a02efaf3bc669c9827
  | 7, 1 => 0xcef19ae4e989b80cf813931625b3e0baf19a02ef9f03e789c98b7cf82a3c669c9b80cf8294578cdb3e0bcf19a726e0303c4e4c5816d19f03c4e4c5b80cef19a72639b6e7c115e334ef9f03c66c499070182bbc629c9b67c141e334e4df3e078cd8a02ef9de33629c9827
  | 7, 2 => 0x195e33629c9b6778cd7272639c06778cd71320d9f2bc72cd01870181e396280c367caf19a74c4df66778cd72726faf3e0669c9897019de335c80bb67c11623c669df3e078c539316e033bd78cd3936cf82ebc664c838078cd8ae4e4db3e0a2f19ae26f9f03c4e9498b7
  | 7, 3 => 0xcf81e3326405be7c125e396681c067c0f1c9a30c033d178cc9826cf819a74a4c4b80cf95e33405db3e0baf139316e0303c4e805816cf81e33405c5be778cd3931609f03c66c53a326f81e334e949817019de334e807367c115e335c9dc060a2f19b126c030334e4c4816
  | 7, 4 => 0x19f04578cc8300cf15e334e09b3e078cd92726e0305578cd3936cf81e3326400b80cef1727262d80608af19b14ed9f05378cd393701a303c669c9b67c0f19a02e05f3bc669c98202f9f04578cd3a67cef19a7464c1380cf95e332641b3e066c539312f9f05678cd3937
  | 7, 5 => 0xcf82dc578cd3bebcf95e334e4df3bc66b93a526f9f03c669c98e7019d9ae4e4c4b00cf8203c664db3e0789c98b02e0303c70cd0186cf81e27464c5b8078cd72726058067c145e1316c033e5789c98b6019f0578acd3b00c0f19a72631b3e0bacd39312f9f05778c53937
  | 7, 6 => 0x33bc6670bae7c0cd3931625f03c669d19302f82b3c66c53937cf82bbc664c8380c145e332605806778d99a030c032bc669c9816c0f19a7262c0b80cf822bc4e2db3bc66c572726f9f05778cd0177cf5de334e4c13e778cd727444df5e7c145e3326e033bc72cce186
  | 7, 7 => 0xcef19a74c4c13e7c139e334e4df3e08af19a74ae033e1789c98b6cf81e335c4c8380c115e334e05b3dd78cd72726e01e335c9d0016cf81e335c80bbe7c145e33624df3e0669c98902f9f2bc66c53937d79f04578cd3be7c0cd3a32625f3e078e58a030f81e3362b93937
  | 7, 8 => 0xcf822bc669d2380d181e27262d806778cd01704c033d478cd3936cf81f3c669c9be7c115e33549dc06078cd89320c033de78cd3936d59de335c9c9becc0f19b14e4dc06778cd7a726d9f05da2f199370181e336280bb0078cd8a72609b3e08af19b14ef9de396680c027
  | 7, 9 => 0x181e334e4c0367c0f13a6262df3bc66b939302f9f05d8af19a77cef19ae4e8c9beccf81e332641c067c0f199a2ed9f04586f19a77019e8bc66b89b00cef199320098067c125e3334d82bbc669c9817cef19ae5a9c9beccf81e33405df66778cd39304f9f03c5c9c98b7
  | 7, 10 => 0xd99f03c4e4c5be7c145e332605f3e066b939312f9ea3c66b93937cf8f03c669c9be7caf19a72605c067c0f101716c033bc4e4c5826cf95e334e8c9be7c17de334e4dc0678af19ae4ed81e335c9c9817cf828bc664c5be7caf19a7262dc067cd15e334ec0303c629c98b6
  | 7, 11 => 0xcf4de334e4db3e078d99a030f9f04578cd38b7c0f1cb340600be7c13de334e4dc067c0f099016d9f03c72cce187
  | 8, 0 => 0x19f03c664c836ccf81e334e4dc067c0f19a02ec033bc669c98260181e33629c9b67c0f1cb34061f3e078cd3a626f9f03c66b93937cf82bbc669c9b80cf822bc669d806778cd72740d9f03c669c9817cf81e334e8c9b80cf828bc664d8067caf19a726d9f03c669c98b7
  | 8, 1 => 0xcef19ae4e4db3e0baf19a726e0303c669d0016019f03c4e805b67c0f19b14e4df3e078cd3a526e033e0669c98960181e334e4c0b6bcf81e334e4dc067c0f139316c0303c66c53a06
  | 9, 0 => 0xcf81e334e81b3e078cd3936
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfaf0f0f0faf0f0f0f0fffff0f0fffff0f0f0fff0f0f0fff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0707ffff0707ffff00ff00ff00ff00ff00ff000f00ff000f0077007700770077005500ff005500ff000fffff000fffff000f00ff000f00ff0000ffff0f0fffff0000ffff0000ffff00000000ffffffff00000000f0f0f0f0
  | 1 => 0xaaaaaaaaa0a0a0a0aaaaaa00aaaaaa00aaaa0a0aaaaa0a0aaaaa0000aaaa0000aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0a0a00000a0a00000888888888888888877777777777777775f5fffff5f5fffff5f5f5f5f5f5f5f5f5555ffff5555ffff55555555555555555050f8f85050f8f85050f0f05050f0f03333333333333333
  | 2 => 0xf0f0f000f0f0f000f0f00000f0f00000f0f0000000000000f0a0f000f0a0f000f050f0f0f050f0f0f050f050f050f050f000f0f0f000f0f0f000f000f000f000cccccccccccccccccccccccc00000000cccc0000cccc0000cc44cc44cc44cc44c0c0c0c0c0c0c0c0c0c00000c0c00000afaf0f0fafaf0f0faaaaaaaaaaaaaaaa
  | 3 => 0xff0fffffff0fffffff0fff0fff0fff0fff00ffffff00ffffff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f000000000f8f8f8f8f8f8f8f8f8f8f8f800000000f8f8f800f8f8f800f8f80000f8f80000f8a8f800f8a8f800f555f5f5f555f5f5f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f000000000f0f0f050f0f0f050
  | 4 => 0xffccff00ffccff00ffc0ffc0ffc0ffc0ffaaff00ffaaff00ffa0ffa0ffa0ffa0ffa0ff00ffa0ff00ffa00000ffa00000ff88ff88ff88ff88ff77ff77ff77ff77ff5fff5fff5fff5fff55ffffff55ffffff55ff55ff55ff55ff55ff5500000000ff550000ff550000ff50fff8ff50fff8ff50fff0ff50fff0ff33ff33ff33ff33
  | 5 => 0xffff0000ff000000ffff0000f0f00000ffff000000000000fff8ff00fff8ff00fff5fff5fff5fff5fff5fff500000000fff5ff55fff5ff55fff50000fff50000fff0fff0fff0fff0fff0fff0ff00ff00fff0fff000000000fff0ff00fff0ff00fff00000fff00000ffddffddffddffddffccffccffccffccffccffccff00ff00
  | 6 => 0xffffffffff55ff55ffffffffff00ff00fffffffff0f0f0f0fffffffff0f00000ffffffffaaaa0000ffffffff0f0f0f0fffffffff00000000ffffff55ffffff55ffffff00ffffff00ffffff00fff0ff00ffffff00ff00ff00ffffff00f0f0f000ffff0f0fffff0f0fffff0000ffff0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfbcbfab920643aaaad779bfefd44314dffdb7bfef8ef3ffbff7dbf5ef9c9ff5dffdb7bba78ec3efafd7dbf5ef9c0b75dfffffffffffffffffffdff7ffbfbfffffbcb7ab820643aaaad759b5ef940314defdb7bfef8ef3f79ff79b756e9c9ff591494d9035988c656508f6cfa169696101084d8010100c206008748fa16161000041401025188c4545088640002928410049459025988c6545089645202929610f4d859ded8af377bfa6dbc5e9189de591490590258880652500d2c5a10809610e5d95bdef8ef37f9fa79bd5ea189de59e4d859ded8af3779fa69b4568189de594535cf47ffdbc5f5fab86d3fa2bbceb204348547df9bc5555288642102bbceb2
  | 1 => 0x38e890650894261a0207a0e11d25d356386880650054208aa21688a99d25414638e8d8210054228aa01788fb9d2411461820802100500082001608a91c2401062868806508d42498a212a0a18d25c3560020804508900410020220a10425c2120020800100100000000200a10424000230a8d8050800028a800708fa14251244cf5727faf7fffd757ff8f705ebdaedbbffdf7ffeffeffffffffdff5efbdbfffdffdf7fbaf76ffbeffdfddf5efbda3dede7df7fdeffafff7dffe9f756e3dbfef9c717279af72bd9655de8570462da2ca9249c5d46df8bc75dd2896452029bdef004140546df8bc55552886400029bceb00b5205f235f5ad7536f0a7018b18e533
  | 2 => 0x2484458713c105028240a1063f48a2002484010710c004008240a1063600a2000000000000000000020080040400000020844586130101020200a1042d48a204340546df9bc5555288640102bbceb204340546d71bc1455288440102bb4ca204300546de9b05515208240100a9ceb2002004448613010102000001002948a2f4adfa0dca0a528ac90f58fe74e71accb08830080000120a010710c05444104c1025a20102004082010648a874660084e42d220cc20a5088c908500460e308cc04248005ca0a4000400a40a004a70a800024800102004000000240a004260080fbebfab920743aaaad779bfffd64314f38e8d86508d4269aa217a8fb9d25d356
  | 3 => 0xfffb7ffefeff3ffbff7dbf5ff9e9fffffbeb7efca6773babaf759b5ff96979efeffb7ffefeff3ff9ff79b757e9e9ffffeb6b26fca67739a9af709305e96969ef1c348567dfdbc5d7529e6ca91ebfcfb61800002000000002000600801c04010434bcdd47df9bc7dfd28f6cfb16bfdef6308810000000020a000700c014041044302c84458713c18f828648a9163f48e6102484010710c086008648a9163600a6302884458613018b820608a9142d48e6c73727deffbbdd755fe8770562fbeebb04348547df9bc555528a64a106bfceb2002004448613010102020081042d48a20000000000000000000200800404000004348547d71bc145528a44a106bf4ca2
  | 4 => 0xfb6fa6fda67779abaf76dbadfd6f69efef6fa6fdee7f79a9ef7ad3a5edef6beffb6ba6fda67739abaf769badfd6d69efeb6ba6fdaef73db9af72b3a5ed6debffeb6ba6fda67739a9af7293a5ed6d69ef0b23a62126500880051203a16c6421a6fbebfefdae773babaf779bfffd6d7befef7f27fef7fffdfdfff8f705ebfbedffffff7ffef77ffbeffffddf5ffbfb7defefff7ffefffffffdfff9f757ebfbffffef7f27fef77ff9edfff8d705ebfb6defaa4a20b800243808054092004940214d0b2726202750c884059043016a7221a6efff7ffefffffffdfff9f757ebfbffffef7f27fefffffdfdfff8f705ebfbefffeb7b27feb7f7bdfdbff0b705eb79edff
  | 5 => 0x1b23262026500882051603817c6421a61a26a4210710c806058642a15e7621a61a02202000000802050602805c442104fb6fa6fda777f9afaff6dbadff7f69efef7fa7fffffffdfdfffaf7a5efffefffaa4a20b800243808054292804d44214def7fa7fff77ff9edfffad7a5efff6def0b27a6212750c884059243a16e7621a6ef7fa7fffffffdfdfffaf7a5efffefffeb6b26fca67739a9af729385ed6d69efaa4a20b800243808054292804d44214deb6fa6fda777f9adaff2d3a5ef7f69ef0b27a6212750c884059243a16e7621a6ffffffffff7ffbefffffdfffffff7fefffeffefdee7f7babef7fdbfffdef7beffbeb36fca6773babaf7793c5fd6d79ef
  | 6 => 0xffff37fef77ffbefffffd7c5ffff7deffbeb36fca6773babaf7793c5fd6d79efbefeb5ffdfbfff5f57cff6e15fffffffbaeeb4b90734fa0e05c7d2e15f7631efbaeab0b900743a8a05579ae95d64314ffbcb7ab820643aaaad779bdefd44314dbaca30b800243a0a054792c05d44314dff7fa7fff77ff9effffedfadffff6deffb6fa6fda777f9afaff6dbadff7f69effb6fa6fda777f9afaff6d3a5ff7f69effb6b26fca67739abaf769385fd6d69efba6ea4fd8737f90f07c6d2a15f7f69effbeffeb92774faaeadf7dbffff7631ef1b27a6212750c88605964ba97e7621a6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd5c0020100040000fdfffff8100010e7db58d0988d1370f8fdff5efd89de49c7d158000000005050fdff5efc809600c7d540020000000000fdff7ff8100010c7d140000000000000fdff5ef8000000e7db58d0988d1370f8fdff5efd89de49dfd5f9024100845050fffffffe929610dfd5e1024100840000fffffffa120010dfd5f1024100844010fffffffa928410d49179004000805050ebf75ef6829600e7db58d0988d1370f8fdff5efd89de49c7d158000000005050fdff5efc809600651a58d0988d1370f8f9fd5ea589de49241a58d0988d1370f869b4568589de49411400020000000000b86d3fa010001000040002000000000000002100100010
  | 1 => 0x2a44dc778bd53edae30480e10d35d3562b4484778bd53e8aa31408a1093541560b44c42703502c8a0314a8f1883401160b44842703502c8a031408a10834011628049c778bd53edae30000a10535d35628049c778bd53edae30000a10535d3560804842703502c8a030000a100340116000008658a14129ac100000004251244fffff79a75ebed653efffffffbdaedbbf7fb7bd8fcafd375fcffff5effcbfee9d7fb6388742ac1251cffff5efaca2ca9f4bb7bd8fcafd375fcebf75ef7cbfee9d4bb2388742ac1251ceb570e72ca2ca9302a3bd8fcafd375fc02000007cbfee9302a3bd8fcafd375fc02000007cbfee92b46d51231e12c6522f4aff18b18e533
  | 2 => 0x382ea7ffffffffafaf0200a1037f69ff1824a72f6772ec8f070200a1027621b61820a72d6772ec8f07020080026621a6282e86ffbfff7fafaf0000a1017d69ff302a3ffdfefffbffff02000007efffef302a27fdfefffbafbf02000003ef6def202a1efdbeff7bffff00000005edffef202a06fdbeff7bafaf000000016d69efd4b92aedce1ed39add0b500e74e71acc94a92aedce1ed39add03100054e71accd0a1222d4612c08a0502400870660084d4b922edce1ed38a9d0b500e70e708cc10282aedce1ed39add02000004e71acc1020222d4612c08a0502000000660084cfd5c42703502c8a03fdfffff83401162b44dc778bd53edae314a8f18d35d356
  | 3 => 0xe7fb5efdbeff7bfffffdff5efdedffefe7fb46fdbeff7bafaffdff5ef96d69ef243a5efdbeff7bffff69b45685edffef202a06fdbeff7bafaf000000016d69ef3b6ebfffffffffffff1608a10fffffff3a6abffdffffffffff0600800fefffef382ebfffffffffffff0200a107ffffff382abffdffffffffff02008007efffef382ea7ffffffffafaf0200a1037f69ff1824a72f6772ec8f070200a1027621b6282e86ffbfff7fafaf0000a1017d69fff4bb3ffdfefffbffffeb570e77efffef382ebfffffffffffff0200a107ffffff382abffdffffffffff02008007efffef382abffdffffffffff02008007efffef382ea7ffffffffafbf0200a103ff6dff
  | 4 => 0xf0ab26fdfefffbafaf024008716f69ef302a2efdfefffbbfff02000005ef7bef2b6e86ffbfff7fafaf1408a1097d69ff282e9effbfff7fffef0000a1057dfbff282e86ffbfff7fafaf0000a1017d69ff0824862f27726c8f070000a1007421b6202a0efdbeff7bbfef000000056d7beffffff7ffffffffefbffffffffbffedfff7fb67fdfefffbafbfffff5efbef6deff4bb7ffdfefffbffffebf75ef7efffeff4bb27fdfefffbafbfeb570e73ef6defb4ab27fdfefffbafbf43120053ef6defd0a1272d6672e88f07824308726621a6302a3ffdfefffbffff02000007efffef302a3ffdfefffbffff02000007efffef2b6ed7ffbfff7fefaff4aff18b7dedff
  | 5 => 0x9ae1a72d6772ec8f070602805a6621a69ae5a72f6772ec8f070602a15a7621b69ae1a72d6772ec8f070602805a6621a6382ea7ffffffffafaf0200a1037f69fffcbfbfffffffffffffeb57af77ffffffbcabbffdffffffffff43128057efffeffcbfa7ffffffffafbfeb57af73ff6dffd8a5a72f6772ec8f078243a9727621b6382ebfffffffffffff0200a107ffffff382abffdffffffffff02008007efffef382abffdffffffffff02008007efffef382ea7ffffffffafaf0200a1037f69ff1824a72f6772ec8f070200a1027621b6f4bb2ffdfefffbbfffeb570e77ef7feff4bb2efdfefffbbfff0b500e75ef7befb4ab2efdfefffbbfff03100055ef7bef
  | 6 => 0xfefbfffdffffffffffefd7ce7fefffefbeebfffdffffffffff4792c05fefffefbeefffffffffffffff4792e15fffffffbeefffffffffffffff4792e15fffffffbfefffffffffffffff579ae15ffffffffffbfffdffffffffffffffdeffefffefbeebfffdffffffffff4792c05fefffefffffa7ffffffffafbfff5faf7bff6dfffbefa7ffffffffafaf964ba97b7f69ffbaefa7ffffffffafaf0602a15b7f69ffbaeba7fdffffffafaf0602805b6f69efbaefa7ffffffffafaf0602a15b7f69ffdff5e72f6772ec8f07fffffffa7621b6dbe5a72f6772ec8f07964ba97a7621b6
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1082800000084100000004206000000210200000010808000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x308100000018404000000a202000000410a000000208480000010420000000820e000000410600000020828000001040c0000008204000000410100000010850000000842400000042100000002106
  | 2 => 0x708180000038408000001c202000000c1040000006081800000304040000014212000000a1080000005083000000284100000014204000000a101000000488200000024404000000c2080000006103
  | 3 => 0x260818000013040400000922020000048102000000b08100000048420000002420c000001210500000090820000004840c00000242040000012101000000808080000038418000001c20a000000e104
  | 4 => 0x4808480000240420000012020c0000090102000004688200000234408000011a202000008c106000002a0810000014440400000a02080000050103000002808100000140404000009a204000004c104
  | 5 => 0x40b101000020488180001024404000080e206000040710100002030810000100c40c0000806202000008a0810000035440800001a220400000d0101000004a881000002504080000122202000009010a
  | 6 => 0x848101000040408240002020404000100c20600008041030000402080800011a240400008d0204000044a101000022408180001120404000088d2040000446103000021408100001098408000084c201
  | 7 => 0xc68901000062508080003120404000188d2010000c2810080006130804000302c40400018122020000c071010000603080c000301240200018022080000c011020000600880400021a24040001094202
  | 8 => 0x14261008000a058808000502440c000281220200014071010000a030810000500c404000280620100014021010000a008820000500440c000280220400014011010000a0088040004898402000240c204
  | 9 => 0x20021050000e250808000712040400038502010001c051008000e024804000700c40200038042020001c011040000e0088100007004402000300420500014689010000a25080800051204040002850201
  | 10 => 0x2446103000121308100009098402000480e2020002407100800120308100009018406000480a208000240510080012024804000900c408000480620100024021010001200882000090044080004802201
  | 11 => 0x2c2810080016130810000b09840200058122020002c071010001603080c000b00841400058042080002c0210300016010808000a890402000508d2040002805102000140288040009128404000488d201
  | 12 => 0xa00490080050014804002800440200134942020009a481010004d0588080026824404001340a2020009a011040004d008808000d1284040006890202000340210100016344808000b120404000588c206
  | 13 => 0x12a0110280095008810004a80440200250d120200128481010009000882000469284040023402201000aa0110300054234804002a024402001500e201000a046900800501308040028092402001400c203
  | 14 => 0x1b201101000d5018804006a8084140035404207001aa01104000d5008818006a0a24020035049201001a805100800d4014804006a00840600260d1202001300b10100098048808004a898402002540e201
  | 15 => 0x4c8a80718087810010c083c020206041c344043020d008061830015902880800ac11a404004640a202002304a90100118234808008a80c40200450492010022802900800d9240808006c8244040036406202
  | 16 => 0x8e0100218137410010c09ba02020604d802004306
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 110 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 14 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 110 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 110 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 110 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 110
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
  | 3 => 1
  | 4 => 1
  | 5 => 70
  | 6 => 538
  | 7 => 744
  | 8 => 74
  | 9 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x6225c953
  | 4, 0 => 0x5b996af0
  | 5, 0 => 0xd4247720d38d2586d30f1fb0c38bc991c0c96fe5bfea3766bfbdeb56bddcfcefbb8f5cc8b6f769a3b337d946a8a8fcad9e847f4f9add168b98aa48958ebbe0dd8e8be7288e2512ee8ad6a3f87c94726076149ea973b01df9719dd66b6eaabd126cf958396c38d24469c4b7dd62bc33b25fec7af95d413bbb5cff82fb5099387a5011c4a94fd938e94ccf17e94b5db8c048f721fb44cb93553f96b5d23f0331c73c07684f3951094f36ffad3336cc3952354946a434fe6a9b345235a132dcbda9315701d72e6a90652428d5801d276e851d1cbde41d19461e1c1c027b1a8336e2136caca511e2918811e1155411a4f17610beb4e90f37612f0f345bc50979932e
  | 5, 1 => 0xfa27541cf1377425eed6e7e6eebd7074d78480f1d450a60a
  | 6, 0 => 0x1ba1c3411b6e77e51b6474691b018c471af48e6d1ae554351a1b01d619fdd94d1994af0f18e2799218c0d66d1876820317d1b42c174835b2171b791416eeb25316597d23153cb6161515dac8147a27d0141724b913a081fc1305faff12d1c81a12c81e8f12a155e4129a037012899525120bf064114ebcc2113f302811373ccb110055f7109f2b44107ac0641015931f0f01ae1f0ecdaa0e0e2146200d7a66490bdb9ba80b4757a70a19799809d188d20936379607411b640621a2eb046d26cb041a024d03d6c52b03cc148a036cc839036745c802a1de2f025e2470024379a00215f50401d261b9017169eb01185d4d00b3288c00b203a3009679ff00721070
  | 6, 1 => 0x3d4c416c3cc117773c562e773c3305b53bda14da3bcc4b8e3b6954113b36170e3abe3cd43abd36e03909f642382cc56537ea134b36888f8f36415f863628788f35816cb6357a01ef34f5c88234bd92e33284005e325683a62ff65d8f2e8223a12e50f0d12e44dd102d7eac952d0c54cc2cdf995f2ca05d3d2c7b4d532ad82ba32a2da57229b5cb3829a424842882113c2822711d272c051626d96818268cbc8f26288e0a25c76fe925b2886d256c2018251f965525141bd424a6b62723faed9623db8fbc23a9c78022de324122b6bef5228ed1902286e07521f40ce021d430bd215dd860207a06971ffff4711fe40c9d1f6aebfd1f42f6611e5d01b71daf03d9
  | 6, 2 => 0x5cedf8dc5cb200885c580abe5c2702705c1e8dd05b69de8d5ab4e8475a40617059feaa3b59617a58595209c458bcfd235831781b5760718656bc734c56b9966b568f51fe555a13b85310b4385283650b51e2d629517cefdb5166de985108147e508009b14fb9d9364d24cf014cf1c2ad4c9e1eb54c98b6264c5c3f0c4c36835c4c34a7da4be9cbd14b72eca34b3e44ff4b38b40c4a6b3ac04a22d02249d7f41949cc8e2a49aa4a6749a5c57f496b8a584908a6344863baab486286cd4802fd7947a1c50b469d998645a42e6d442a1f5b43cfd02243aed9a1421af762417e230240f90d5c40a5288d407b06a43ee918cd3e701e0b3e6ea1d73dcdffbe3db8faef
  | 6, 3 => 0x7f82031e7f1c7c6d7e6ab54e7de43f4e7dc4607e7db2add67d1d729b7cb1a1757c7b8e117c66c56c7b95af0c7b7c4ade7b2ec49a7af53b177ab900ab7a98c0657a9238007a1fe03779e683dc79ca1df879a2b21d797f88c878f4827778d2601c77b8a690776f517976d91cf97586d0077359ccad73522f2f72f62e1b72d429597249e1197185fa9e6e1900c96d7be4fe6d76f23f6ce8f2e66c759c0c6c55d0e46bc174bf6b40b1d56a9d03c66a4412eb69efd5d769904ec9692734f167851a7465f604fd652c24f3649276a06410c46763dcdbf863b6134d6343c90662f63c5760c29c4060c081b75fa5316e5f85e7bb5f6a4a2c5e559b9a5da206985d56595d
  | 6, 4 => 0xa1c3cabea1c2b12ea144aee8a0a052fda00cc2939fce7d649f67cab99f2064d99efbd32a9ee6cef19e2b62ee9c94c3ed9b7e755f9b6045559ac5a1ca9a6d00619a473fe499bf2c9a97942172975f4bc09635bf2c95166bea9460030e93962304937af0cb922ec4bb91bc115c90cefc5d90879d398fef18ee8fcb626c8fa9dc378ef463db8eb0c8ad8e85c7928da7185d8d2793998c7e68938c6e87938c1fd62d8c0b847c8b992cb38b57163489ec96ef889bf9bc88593baf882a059686fec009860042dd8533d5f58523947c84fccbd18475427483fd683a83bb353a83b2f52482ff739f82f9f12e821cd68881291ffb81031d2480ed631c80b5783f7fe6edec
  | 6, 5 => 0xbce05b23bcdb2a8fbcc6b0adbc7c9cd1bc11166ebba51edfbba36ba8bb9c096cbb890c7fbad3cdc6bab29f71b9d3b845b966fec2b870ebcdb855e549b67baeb6b63bc650b5e4fe1db5dbe198b57c8546b571e646b44ffd55b3e778a4b38301f4b353ab97b310aa2bb27d36afb25c1cdcb258d772b05dc09db02975abaf1f7650aeb887acae3841bcadec012fad6e61b2ac85ef89ac111ae5abe1d143ab2a97a6ab24b2f2aa9397d0aa7b72e5aa5a0896a9ffad1da95f3928a915b5dea8fc3611a889de48a85bc329a6ff57bea6998e0ca6768364a6098b4aa5bee1daa5ac5fb9a56b6329a561ec45a5351dcfa3f899caa3f6d802a2c9265ea258203ea2185d21
  | 6, 6 => 0xd80d9f2bd70008bad68b16c3d668a7b5d62bc097d5863e8cd56e9b19d56cc71ad55f0193d50e504dd43a869fd428dfebd3f4265fd37713d4d2d80bfbd26297dbd1c35abbd1209539d0fb3992d0344544cf82a2becf54d149ce604b23ce283c03ce174064cd9fe2b8cc9fb691cb3afc6acafec1fecad7f953ca5f1347ca2f7d24ca0956e6c90c8003c8f7b4fec8ccc4fec87d22c2c849c06fc7d9c888c7c43fddc745532ec7052d8fc7044d7dc55f201dc49fbd3dc4821966c43e4c16c42cd1ebc3eddf29c3d7ebcbc33777d6c2fb3d6ac2db7f9ec2d474bfc2621cf6c259791bc0491cd1c018485fbf144df5bf00c8e9be35607dbdf3bfc3bd8a6761bcf17a23
  | 6, 7 => 0xf57f12f8f547a774f51ca264f45357a4f44f4c1af38a0ecff3181916f2f3da4ff11144b6f0bdc5cbf090371af028e9d4efc069f4ee9494f4ee12c54dee011e99ed37c530ece0d73dec7b5624ec4582deec3ad689ebd30bffeb75824ceb01dc94eab3b11fea31a988e8d5a316e8bc2ba4e8b268a3e83db656e7d0fcd3e747ed67e7438ae9e6dae9dee67b807fe64cdd95e60928b6e542f83be4d700ace4bda0c5e45e207ee445dfa9e23c15bbe216df17e147d14be0c61aede02b8ab4e02570e0dfd75aebdfc565c9df8e4de3de77fbebddecd9b0ddd48048dd58c5a3dcdd5996db678ac1da85cc7fda7b18f6da583a10d9b41267d91776b6d8d069cad85a1451
  | 6, 8 => 0xff99db15ff7af1b6fe9e4355fe777aaafe1e1e57fdf4a2a0fd5e6e20fc813e75fbfd062cfbf1c7fdfb7f0056fb09b4a2fa9e599bfa891f5bf99e9bb1f932a422f8dbcbfcf891e82ef811fbdcf795ed7cf7767e14f73f0f57f6405877f604a32df5e3b26bf5c51aef
  | 7, 0 => 0x1646b72d16432b4615bf0bfb15957ae915613a26154ef378153cb61614c1c479149a4ea1147be17a140ddc3213d9ce5212e4a74a12839db912243e841221f70f11c9fc5910c7913810ac283a107ac0641056c74b104dd56b100ec8d50fab0ce90f5e8c8c0f41f2140ef87a470ecd7e060e56808d0dd55dce0d7a66490d4e01930d4b6ee40cf973980cb2fd630bb9a7120bb355150b8bbf6b0b236e970b1fc7dc0a9cd3050a2fbad00a01adfb07a1618d07852a5a06fed3e00674bcee0620bd3c0612866c05f6b7180583d11105152b6504de96e804b0d4b103d6c52b03afd08102cb0995021dce8b0213cb0f019b811a007bfa2a006e76c6004405b5001528ba
  | 7, 1 => 0x2780a55426f479f926c74c06269d3fdd26144d3625a95f122597e269255eaa50254ab6f8251f74b124f1d90e24e19c2323d4e823236bcd4e2345f6a022ce1c6622b0f35f2252a77221f40ce021ea3496218ea7d921701c68214d3e8520dcd89d20d1d0a420b2a74b20b14afe204cfb9c1ff874121fcef5c61fa9b9161edc1c0b1eb180c41e4589351daf03d91d9ed5fa1d64beba1d26fbc01d1dc39d1ca711891c54452b1c02e4e51bd07d241bb5a1481bb0c3a11b9b06e31b23c71b1ae554351adb28201ab687241a93f4c61a939d131a795ca61a76b50e19ed6768196c97d41957081118f4e10a18b98c201860988217729eb21769b970173b2b29169ead13
  | 7, 2 => 0x3f36e8fe3eca17bc3eb501523e9bf4f73e78c6e63e51fe3b3ddfa6723dccbcab3d628f123d35d18c3d084ce73c5fea2a3c2693483bcc4b8e3b02a7df3a7e52653a1fbb53390a721138f9f1d038f267cf38e7d3fd3899b8e13869282b37f14df1376a4f6937344fe1372e116b371992e836817d7635db239335958136356e0b5e350cadeb34c3851934bd92e3348ee9a3347b363133e033d933addc9633480ccc325683a63222434931b30d7c316545273107d3ae3059a10d305631332f2664432ee5f83b2ed106232cff9cf32b5379482aff1c0f2afbe5a92ada82fe2abf74ef2a58f1482a20277c29b5cb3828ebeb2e28a66ed728a5bcb42880c56b27c003a9
  | 7, 3 => 0x55906d53555e780a550f9dbf55073dee54c8576f545c920b53e4bf6553a071c8538b28a7537cb1a6530f681b530dd69552bef5e2528577355271f78f52652dd551330b9b510440115031034f4ff4b2674fb0e21d4ebdb7684eaa1c204e0a361e4cfebf194cccf8674c9701104c0785bf4bd082e44b685d854b3e44ff4b0d465449a5c57f48be36e948a98b884860daab479da6ee479295b946d95771463fd8f045dc9cc345d1eda145a4b3e6452bb7f644efaef644b0b53e44aae8624495d09944753e7a443c3cc74433319843f8662a43a70ae54341c9594328304542a809fe41588a4440ba3bb340b04b7940811af03fcdfc0c3f5f549d3f5575473f52d66c
  | 7, 4 => 0x6edf7c9c6e3433cd6e0baf856e0368886dae16af6b76a5506af75d956aaf47ce6a161b4269d48b4a69ba488d69904ec9697ea81568d55af967f6e09467b86005676ae4a96722ad00671abcc3670425a966e98a0d66c18c7966a3ea2065f604fd651e1d7f64c09cd963ff7f47639387b86360f81b63161c12610a6b9f6107040460c081b7606aaea560548a28602edf6e6013f4555fecffb25fb4db715e8e1ede5e88f3ec5d37922c5d1850095bf001875bdf82ff5b71fbb15b445df55b212d615b10def85a757c235a69b42a59f5856759ce8f20595209c45851059457db40a85794d92c5747da8c57106ce856df208056590b95564e1ca355eaa36555a96084
  | 7, 5 => 0x80cb920780c5c887806943d18032d8127f9b6c157f0835e17e5eb0787e464cb57e151cff7dd7bdf57db63e707db0481d7d937e807d4e9b737d4a419d7cf9986b7cba6ad97ca027e27c30b2087c2e85b57bac4d1a7b95af0c7b3302f57ad9eee97a98c0657a9238007a91539d7a6d1da77a1fe037799ba7d3794886ac789d0a5678894944786dfc597862d68977e48d2577d5519e77cffac577cbd18277c666a7776f517976e30130761be317759632b77588598474a49f97742cc55d73aa892e73637c16729b2e0771f603b871afb552718fab96717e297e71541dde7111a5c070e8ab96703930d67019dcc16fee165b6fd0e1206fc2e2136f9bd6eb6f36b6b8
  | 7, 6 => 0x9cd5fbe69ccd64a19c6d66999c26fc249b2c66e99b0132a19afed23e9a43ff869a385a6c9a2bf9d7992c8d559836ef2697d1cea797671cb196d1ba5096d1447a96305e1095c7433b955beb7b9556175c9553881e954a07bc953310fb94726a869460030e93f40b7f93c5474f91d7069f91095f3c90eb9e8f909436918ff96af68f2f8aec8ed4acb68e14fd7a8d7aed198ccc463e8cbb13f68cb8e1f08c3afb688bc5ca3f8b5caf6a8af91e358aa2abe88a1656d288cdbab987a62c4f872e52158728267986b04c3f865fd91e861a5c81860c2be684d2c17584135e9584013fe78395485883079e27824ebd76819b4b088146981b812fe8bb8128f3f380cebde1
  | 7, 7 => 0xb00c731fafe9653dafda9cc8afcba3e6af7e5c2daf7c994caf37dfacaf359018af2def3daf2bc6ccaf2022c0aeaa630bae55d511acbf819aac8bb181ac333404ac203c81aba7945fab65e7feab5196ddab2eecdaaad9bca3aa828287a9ffad1da99d0106a8fc3611a8aceb64a889de48a85bc329a84a90f6a81de6b9a78974f5a7878416a7468d2ea73369e3a7070867a64e8b36a6183f77a5ef21d7a5d0888ea5c3a49ba4f8a110a3dc1d61a3a0d0c9a39c9fa5a32d150fa32bf377a2664e8ca23ed8b4a214873fa0e18795a09d1fd1a03a73baa039bc459f56ae149f2750fc9ee8d9bc9ea63b029ea1cca49deb9d439dabcbb79d3f16bb9cf729b79cee05e0
  | 7, 8 => 0xc3d7ebcbc3aa5cb7c3753fb4c35cbd48c35a0575c2d474bfc2680f2cc2621cf6c25a9646c2491e4dc22b5b90c22b236ac1bf713cc18ac36bc11b76cfc105920dc0df4715c088584ac026c9e4bfc6cd5cbf851e63bf42ed9bbf27a43abf1361a9bebc9721beac5dc1be4929dbbdb59ca2bc7ca571bbecc5edbbe6e79bbbc6218bbb6d93c2baeb6360ba601c8cba2fc850b9cec865b9cb2842b9c6ad7bb9534e08b8db3bf4b87b6d95b749d50ab737b8cab72f4b60b6b3a08ab691c51ab645a547b63bc650b5e0fc76b5252f67b40c0b47b40748eeb34f0d37b33dffa7b3156a73b255aec6b1e370ccb19e29acb1838f47b11cca9ab11797b8b0f78b6bb03b1c5f
  | 7, 9 => 0xdb49438adabcacbbda7c3b7dda61dd2cd98ea32ed95b6233d9137c0cd841dc49d80abeddd808765ed7c09b5cd799948dd78cb907d72ad921d71c12c6d69eb6ddd5e404bfd56cc71ad4f0f799d475a5e5d43a869fd40806fed3f580b8d3d9f511d3d3e2c2d39eec29d338bdb8d271ba71d1ef78c8d1ab2aa9d1967357d12a5b15d0774f61d06fa9abd062548ecff10397cedaf033cdfbffc3cd52d7cdcd1efd67ccfc343bccc52a17cc39a4bbcc2a050dcbcb9f73cb3762b2c9f8ee7ac972257ac90dcec6c8e2cba9c8c635bdc8a2587dc88c5676c7abb727c724aea6c69e7be3c69e71c1c5f87b2fc5d82793c53b428bc532c1fdc51c6308c465bac4c3f04a81
  | 7, 10 => 0xf0e79e0ef0c49457f071128bf0296f4def7684e6ef55a438ef2e4d3dee459ecdee2ae944ee12c54dedb87e68edacebaced98e6d4ed2d3eceed0525e3ec7b5624ec23b66cebaed3bfeb605c85eb44c916eb406b8feaceccb7eac36ef1e9d791d3e9840b59e96de7a6e935373ae9060583e8667c62e7deeac6e7615a49e72b167be71705cde6ed781be5f2c308e54e6e14e50fa160e3ade435e38f2d78e2ac5cd2e2a3a791e27b5cc0e27a972be2785dd5e27552aee22e56fce20fb105e20a11c9e1f74cd8e1f35799e1b90b48e0637ff5dfdf4791dfbc6f10df8e4de3df138139dec15282de9849e3de454422ddff65f2dc15be7adc0b8b92dbcbf90adba270bd
  | 7, 11 => 0xfff2cbf0ff945926ff901fd9ff7af1b6ff1510cdfef8a7f1fe971ab2fe7cfd1bfe777aaafdf0164bfd676c26fd2dc956fce97b37fc824d00fc68aba3fc4e4806fbc9cfcffbba9448fbb6296bfb88fb78fa37ab3dfa25ad8bf9e83ecaf99e9bb1f9554771f938ebcbf8dbc959f81aa65df78fcbd8f713d73ff6f4ac3ff69beb92f687dafdf61649e1f5b500def547a774f4720bf3f38a0ecff280ddebf1e8ab32
  | 8, 0 => 0xda067d68d3ce8f10cdef810bc708d5a6c68acfd0c43bc065c0a94172c02871debf75efa6bc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959bca85189b4c7f42992c8d55956af0e494ea21509437159c90dec3a28ff96af68f8b65ae861a5c81857f37778302b3d67f2d59fd78e4f5a277cbd18269904ec962a89ff7608d2adc602edf6e5df820a75d017f515a910ab54f85907a4f1c75a54e31041e46d9577144efaef6448b5842417604ab3f5575473ef2c9303e51fe3b3ddfa6723d084ce73c5cd0913ba45360376a4f69358f846f31c32ec32aa95048242a74e01bf4df67196926bf1957081117a485a0167ebc1d13b478a2
  | 8, 1 => 0xfe971ab2f9554771f92dd199f61649e1ec663512eb406b8feab44034ea5d0618e5f2c308db3264ed
  | 9, 0 => 0xba47a138196926bf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xec
  | 4, 0 => 0xec
  | 5, 0 => 0x4a40200d8802d40100004009a807ec0400fe72a51a0a980001289f5a2e5f67605921f6d17db41140081aa80024373ec68fb4a181a0df40bfe001e4a3ec000000341be0b6fb84d894
  | 5, 1 => 0x168fc6810a04ba
  | 6, 0 => 0x3aa50564416230c0bf158e0daad5c0642e5a50b51d6816316470663e1a57e2b2e0e4ccce0930124607592d2ee33321504857a045045907a1c2ed740a082e0f503d034eb50251ead1
  | 6, 1 => 0x6fab0c066079e59c5e57999dc2b6f110c0d375a996ebc07a791ea50b361488d702c01ef677930c2da2e2f9282c5e8a1302f2f064ccdd07978461b6f039121142a3da20f63b3908b6
  | 6, 2 => 0x4b2542ede5c16416f36b044de8e3331cd69c318710a626c36988636c29148485cbec26597982d70d94e3602e1677251dc200baf5d4856c1702ed63badcccce33199c4ce15b7cc860
  | 6, 3 => 0x67b5560eb2e3797e94798ad98b907348f6bb33b71e6af4c82d5ae16a9f4c6de331acb26b75111f67175979ccf431bd50a0f318090af16db34f8a87abd46c7431a2c00e16f8acd6e9
  | 6, 4 => 0x42a5cb2950718d50be558fd28904db9942b731a89f27466ba12272559d166b95c04ccc007d3981e3176a18c0632c1fd709a732919a2b64b0d325d2f2b87e632f2b4f6305e9cdb486
  | 6, 5 => 0x6898d2ab8142f5ae5e7505d28cd6fb35b09b4e98d9ad1413b8d6dd75adcdacd7818d2c865eb04eaa033241d2df432c9c22b641e8cc8349b1536b5528acc4bd3583d5a9073210c211
  | 6, 6 => 0x2f03c16614b91000703185c4a730b8c82288702e4b8d2099d1eaa2310e1288f4416d480170935445c5c219d2a631b9c4c72393592a1235b295aa44a97d84de1618c563742991041a
  | 6, 7 => 0x3c970a7331f9ee665c2541e177202c76a16796562865385cc6c7002542c6a001c9be5c0b9c904fb5ba354e9a699c9aa6c079c9dc0f51819f0a0602b42066332cd10e807ae1f623
  | 6, 8 => 0x1d0cb3d19540782e1cdf6ae7da5140867d3d4cc44159b84e6309a103066
  | 7, 0 => 0x210381e1d5104022114b0e86842068cc24220f048920509038843e088f85a271f03c1440098f81e64120841a332f188681e1a13d0a96322142640088f83c342685c063e210880685
  | 7, 1 => 0x6d114504208144240f1100c3c2224925bc4008040420e3125c0210098f85a5e0697848031394468de4b9001e845089c1c0e240d002281f0f89c86168b4bca22ba886817212144445
  | 7, 2 => 0x98d07c0f0f030aa10048384a0e110dc26042c844e80f0e9cc20480585c1e10288e48a450584474342480420b726ae04e221685c44010f03c7a21080340211091cc980b330e4200b
  | 7, 3 => 0x31884221e5b8f89a22081241c0b270454205058448c621f170200f1a11424eb0e8389a39088d0a811210dc76630f0a07c371e078740b0883c74a1070887c27080401e0e05840823e
  | 7, 4 => 0x1a0443a620187454c70782c2002071083a240702c840e210458e051f040422a0b80c224013908480b1689c68101a1a020630818c443400a10200b248f868122302d0a0e0f0890c42
  | 7, 5 => 0x213ac1e0e30844e6224b0dc8437058381c0d758381601089148a0f1c9081e3e2682c0a421125816422701c9497200901617078409062318482013081205a102f1082066122882037
  | 7, 6 => 0x5908e639268e84411210f82aa1070381c42168b4c80d0f0481c11028f8c80e01804684c05878c21003044060e21108a80f0583c204808120e624080783c282a0b44e11081145040
  | 7, 7 => 0x1a044162209850221e0a0d01a1e24840c6220f01422de059007c211087868270482c920e11078bc1e0f0144852018f81c1a078f57011321cc8e104207820102282c90341502c3c3a
  | 7, 8 => 0x1b8346e0e120d02239330382011210e03cc71a0e468b809908024602925080e09a845a4021088221e083783c400f0d03e0f1204028a124085b44d2b05c2011070484229080d04435
  | 7, 9 => 0x1f0ddbc111f038201033041704233125d601091081c0e128d020612c8d016390799820da210381a221409042da5b9709c2d2107816371a090301e078849a740b8d05a1e090484484
  | 7, 10 => 0x28214701e073684410098ec921e2684c664e210042413168f8121e2c8f42259080442e3712048a60e1a0450cb73a00468102e2dcc23d2e0342e4d058885034019d0360f2e0917024
  | 7, 11 => 0x8219bc4008924a4101f0394405228f89c391f13cc4861f04892052180c200e308441e0d210b87c481f1152c61
  | 8, 0 => 0x8041c06030040808070200204030181006020402001080440211040042001008042206010100203008100201008041204008040804008180a0100838020e00804060104018100e
  | 8, 1 => 0x1204020182011020040a01
  | 9, 0 => 0x201
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_135 roots_135 4 s ws hint
  | 1 => checkCutEntry dom_314 roots_314 8 s ws hint
  | 2 => checkCutEntry dom_315 roots_315 9 s ws hint
  | 3 => checkCutEntry dom_318 roots_318 7 s ws hint
  | 4 => checkCutEntry dom_463 roots_463 8 s ws hint
  | 5 => checkCutEntry dom_517 roots_517 7 s ws hint
  | 6 => checkCutEntry dom_571 roots_571 8 s ws hint
  | 7 => checkCutEntry dom_577 roots_577 6 s ws hint
  | 8 => checkCutEntry dom_588 roots_588 8 s ws hint
  | 9 => checkCutEntry dom_599 roots_599 7 s ws hint
  | 10 => checkCutEntry dom_602 roots_602 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_603 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_135 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_314 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_315 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_318 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_463 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_517 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_571 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_577 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_588 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_599 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_602 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_603 goalM u ys) : RunD dom_603 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_603 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 72 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
private theorem z6_264 : ∀ i, 264 ≤ i → i < 268 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 268 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120))) (range_split (range_split z6_144 (range_split z6_168 z6_192)) (range_split z6_216 (range_split z6_240 z6_264))))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_120 : ∀ i, 120 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_168 : ∀ i, 168 ≤ i → i < 183 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 168 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 183 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72)) (range_split (range_split z7_96 z7_120) (range_split z7_144 z7_168)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 27 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → Z 8 i = true := (range_split z8_0 z8_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 2 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 0 = true)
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
def RootG (s : Nat) := ((roots_603.map (· &&& dom_603)).sublists.all
  (rootCheck dom_603 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_603 roots_603 goal_603 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_603

theorem low_603 : Lower dom_603 roots_603 goal_603 10 := S_603.noCircuit

def target (x : Fin 6 → Bool) : Bool := (17327583034981416967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 12]⟩], 15⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 10 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_603.testBit r.val = true →
    roots_603.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_603.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 10 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_603, Avail mask256 roots_603 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_603 hfan 0 roots_603 roots_603 rfl hsup0
  set out := (execN C.gates roots_603).getD C.output 0
  have hout : out &&& dom_603 = goal_603 &&& dom_603 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_603.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_603 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_603 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_603).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_603)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_603).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_603 &&& mask256 = dom_603 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_603 = goal_603 &&& dom_603 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_603, hd63, hout]
  have hncT : ¬ IsConst dom_603 goal_603 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_603 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_603 roots_603 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_603, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_603 roots_603 0 roots_603 from rfl) hwsD
  have hL := low_603 q next hq (avail_of_eq houtm hav_q)
  show 10 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126767__k10_aux

theorem PEqualNP.Outside.V_meta_126767__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17327583034981416967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17327583034981416967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126767__k10_aux.upper, PEqualNP.Outside.V_meta_126767__k10_aux.lower⟩
