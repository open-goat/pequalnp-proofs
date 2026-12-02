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
namespace PEqualNP.Outside.V_meta_126517__k11_aux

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

def dom_8 : Nat := 0x400040004000400
def goal_8 : Nat := 0x40004000000
def roots_8 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_8
def pairsG : List (Nat × Nat) := [(10, 42), (10, 26), (58, 42), (58, 26)]
def r1sG : List Nat := [0xa, 0xa, 0x3a, 0x3a]
def r2sG : List Nat := [0x2a, 0x1a, 0x2a, 0x1a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3a3a3a1a1a1a, 0x3a3a3a2a2a2a]
def goalM : Nat := goal_8 &&& dom_8
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd4211dc86ac23ce1275d20ec
  | 3, 0 => 0x717efea86ac23ce1275d20ec
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0x393348e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80008000000000100000001000000000020000000200000000004000400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_8 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_8 == dom_8) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_8 goalM u ys) : RunD dom_8 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_8 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_8.map (· &&& dom_8)).sublists.all
  (rootCheck dom_8 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_8 roots_8 goal_8 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_8

theorem low_8 : Lower dom_8 roots_8 goal_8 4 := S_8.noCircuit

def dom_9 : Nat := 0x404040404040404
def goal_9 : Nat := 0x4040404040004
def roots_9 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_9 : Lower dom_9 roots_9 goal_9 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x400040004000400, 2, 10)] (by decide +kernel) (by decide +kernel) low_8

def dom_20 : Nat := 0x404040404040404
def goal_20 : Nat := 0x4040404040004
def roots_20 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_20
def pairsG : List (Nat × Nat) := [(10, 42), (10, 26), (58, 50), (10, 2), (58, 42), (58, 26), (10, 18), (10, 34), (58, 18), (58, 34), (10, 50), (58, 2)]
def r1sG : List Nat := [0xa, 0xa, 0x3a, 0xa, 0x3a, 0x3a, 0xa, 0xa, 0x3a, 0x3a, 0xa, 0x3a]
def r2sG : List Nat := [0x2a, 0x1a, 0x32, 0x2, 0x2a, 0x1a, 0x12, 0x22, 0x12, 0x22, 0x32, 0x2]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0xa0a0a020202, 0x3a3a3a020202, 0x3a3a3a121212]
def goalM : Nat := goal_20 &&& dom_20
def NN : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaad0cbcb191b3c030049e2af
  | 4, 0 => 0xedc28f5fb3426d21a24161a9433ba6433216c93b2a467b5f
  | 5, 0 => 0x364b6a63
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x320fc66883
  | 4, 0 => 0x1583d634d5941503fab4d504
  | 5, 0 => 0x1ab3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808080800010101010000000020200000202000040400000000000080008000800080001000100010001000020200000202000000004040404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb34b34b34b34fff0004cb4cb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7f7695566404033fcca9996a
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa10161002101210000010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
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
def CN : Nat → Nat
  | 3 => 8
  | 4 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xedc28f5fd1858d459fa5d16b8bc481476ff3b08a433ba643364b6a632cef30d8
  | 4, 0 => 0xc9a26a1b8bc481476fe0f46c58fe7b80485956273d082c2a364b6a6333353eaf2c1d5bb4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xa9390a
  | 4, 0 => 0x40
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 16 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_8 roots_8 4 s ws hint
  | 1 => checkCutEntry dom_9 roots_9 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_20 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_9 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_20 == dom_20) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_20 goalM u ys) : RunD dom_20 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_20 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
def RootG (s : Nat) := ((roots_20.map (· &&& dom_20)).sublists.all
  (rootCheck dom_20 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_20 roots_20 goal_20 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_20

theorem low_20 : Lower dom_20 roots_20 goal_20 6 := S_20.noCircuit

def dom_26 : Nat := 0x4000400040004000
def goal_26 : Nat := 0x400040000000
def roots_26 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_26
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (62, 30), (62, 46)]
def r1sG : List Nat := [0xe, 0xe, 0x3e, 0x3e]
def r2sG : List Nat := [0x1e, 0x2e, 0x1e, 0x2e]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3e3e3e1e1e1e, 0x3e3e3e2e2e2e]
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf8d342522ba92d2025fc257a
  | 3, 0 => 0x2ba92d2025fc257a19226026
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42d2e2
  | 3, 0 => 0xd238b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x800080000000000100000001000000000002000000020000000000040004000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_26 == dom_26) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_26.map (· &&& dom_26)).sublists.all
  (rootCheck dom_26 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_26 roots_26 goal_26 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 4 := S_26.noCircuit

def dom_43 : Nat := 0x4400440044004400
def goal_43 : Nat := 0x440044000000
def roots_43 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_43
def pairsG : List (Nat × Nat) := [(14, 30), (10, 42), (14, 46), (10, 26), (62, 30), (58, 42), (62, 46), (58, 26), (10, 46), (10, 30), (58, 46), (14, 26), (58, 30), (14, 42), (62, 26), (62, 42)]
def r1sG : List Nat := [0xe, 0xa, 0xe, 0xa, 0x3e, 0x3a, 0x3e, 0x3a, 0xa, 0xa, 0x3a, 0xe, 0x3a, 0xe, 0x3e, 0x3e]
def r2sG : List Nat := [0x1e, 0x2a, 0x2e, 0x1a, 0x1e, 0x2a, 0x2e, 0x1a, 0x2e, 0x1e, 0x2e, 0x1a, 0x1e, 0x2a, 0x1a, 0x2a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a1a1a1a, 0x3e3e3e1a1a1a, 0x3e3e3e1e1e1e]
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcb9bab6e
  | 3, 0 => 0x3122c33e2a660177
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
  | 0 => 0x880088000000000110000001100000000002200000022000000000044004400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd4f0d4f02b0f2b0f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5665a99a5665a99
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xdb2a6847
  | 3, 0 => 0xe0d76feddb2a6847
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
  | 0 => checkCutEntry dom_8 roots_8 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_8 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_43.map (· &&& dom_43)).sublists.all
  (rootCheck dom_43 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_43 roots_43 goal_43 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 4 := S_43.noCircuit

def dom_55 : Nat := 0x4444444444444444
def goal_55 : Nat := 0x44444444440044
def roots_55 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_55
def pairsG : List (Nat × Nat) := [(14, 30), (10, 42), (14, 46), (10, 26), (58, 50), (62, 30), (10, 2), (58, 42), (62, 54), (62, 46), (58, 26), (14, 6), (10, 46), (10, 30), (58, 54), (10, 18), (58, 46), (14, 22), (10, 6), (14, 26), (10, 34), (58, 30), (14, 38), (14, 42), (58, 18), (62, 26), (62, 22), (58, 34), (62, 50), (14, 2), (62, 42), (62, 38), (10, 50), (10, 38), (14, 54), (10, 22), (14, 34), (58, 38), (14, 18), (58, 22), (62, 34), (58, 2), (62, 18), (62, 6), (10, 54), (14, 50), (58, 6), (62, 2)]
def r1sG : List Nat := [0xe, 0xa, 0xe, 0xa, 0x3a, 0x3e, 0xa, 0x3a, 0x3e, 0x3e, 0x3a, 0xe, 0xa, 0xa, 0x3a, 0xa, 0x3a, 0xe, 0xa, 0xe, 0xa, 0x3a, 0xe, 0xe, 0x3a, 0x3e, 0x3e, 0x3a, 0x3e, 0xe, 0x3e, 0x3e, 0xa, 0xa, 0xe, 0xa, 0xe, 0x3a, 0xe, 0x3a, 0x3e, 0x3a, 0x3e, 0x3e, 0xa, 0xe, 0x3a, 0x3e]
def r2sG : List Nat := [0x1e, 0x2a, 0x2e, 0x1a, 0x32, 0x1e, 0x2, 0x2a, 0x36, 0x2e, 0x1a, 0x6, 0x2e, 0x1e, 0x36, 0x12, 0x2e, 0x16, 0x6, 0x1a, 0x22, 0x1e, 0x26, 0x2a, 0x12, 0x1a, 0x16, 0x22, 0x32, 0x2, 0x2a, 0x26, 0x32, 0x26, 0x36, 0x16, 0x22, 0x26, 0x12, 0x16, 0x22, 0x2, 0x12, 0x6, 0x36, 0x32, 0x6, 0x2]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [0xa0a0a020202, 0xe0e0e020202, 0x3a3a3a020202]
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x41d7133
  | 4, 0 => 0xc7e544f7b8b9aaff
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x883
  | 4, 0 => 0x11138d14
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4444444400000000888800008888000001100110011001100002222000022220000000044444444
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcfa0df2147b0cfa0df2147b0000000000000305f20deb84f305f20deb84f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3137d8d1539634cd172ae539ffffbd56c950cb32e8d51ac6cec8272eac69
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6101c20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 48 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 48 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 5 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 0 = true)
def wireS (i : Nat) := if i < 5 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 5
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
  | 3 => 5
  | 4 => 6
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xcec855cabb6f4016b48c2f43b22ff9d15154cadf
  | 4, 0 => 0xd82e20d3bb6f40169ed6e41d9c2bc90781d224673f3b2e84
  | 5, 0 => 0xd82e20d3bb6f4016
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x30a4
  | 4, 0 => 0x289
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_20 roots_20 6 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_55.map (· &&& dom_55)).sublists.all
  (rootCheck dom_55 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_55 roots_55 goal_55 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

def dom_60 : Nat := 0x500050005000500
def goal_60 : Nat := 0x40004000000
def roots_60 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x400040004000400, 24, 26)] (by decide +kernel) (by decide +kernel) low_8

def dom_83 : Nat := 0x5000500050005000
def goal_83 : Nat := 0x1000500050001000
def roots_83 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_83 : Lower dom_83 roots_83 goal_83 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4000400040004000, 12, 14)] (by decide +kernel) (by decide +kernel) low_26

def dom_94 : Nat := 0x5000500050005000
def goal_94 : Nat := 0x1000500050001000
def roots_94 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_94
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (14, 12), (62, 30), (62, 46), (62, 60), (14, 44), (14, 28), (62, 44), (62, 28), (14, 60), (62, 12)]
def r1sG : List Nat := [0xe, 0xe, 0xe, 0x3e, 0x3e, 0x3e, 0xe, 0xe, 0x3e, 0x3e, 0xe, 0x3e]
def r2sG : List Nat := [0x1e, 0x2e, 0xc, 0x1e, 0x2e, 0x3c, 0x2c, 0x1c, 0x2c, 0x1c, 0x3c, 0xc]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0x3e3e3e0c0c0c, 0x3e3e3e1c1c1c]
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 3 => 3
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xddaf711b68e44d311c7aff74
  | 4, 0 => 0xb36400beae82a9d86423d3cd5c18c56e59f9383c282f24a819da1342
  | 5, 0 => 0xae82a9d8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x410321038543
  | 4, 0 => 0x6203764347621476404876440640376544
  | 5, 0 => 0x7643
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5000500050000000a000a0000000000140000001400000028000000000000004000400040004000800000008000000040004000400040000002800000028000000000050005000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb38b38b38b38fffb380004c74c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7fb5726a942001b009fe4956a8d
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa10161002101210000010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 9 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 0 = true)
def wireS (i : Nat) := if i < 9 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 9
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
  | 3 => 8
  | 4 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xc983a599b36400beae82a9d8a9e580a156157aff3f43b01239b785ee282f24a8
  | 4, 0 => 0xae82a9d847ecf9ec3f648d9439b785ee3996a86c36602f99140359260b955937
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x50c49d
  | 4, 0 => 0x200000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 16 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 1 => checkCutEntry dom_83 roots_83 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_83 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
def RootG (s : Nat) := ((roots_94.map (· &&& dom_94)).sublists.all
  (rootCheck dom_94 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_94 roots_94 goal_94 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

def dom_119 : Nat := 0x5500550055005500
def goal_119 : Nat := 0x1000540054001000
def roots_119 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000, 8, 12)] (by decide +kernel) (by decide +kernel) low_94

def dom_126 : Nat := 0x550000005500
def goal_126 : Nat := 0x540000001000
def roots_126 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_126
def pairsG : List (Nat × Nat) := [(40, 44), (8, 12), (10, 42), (40, 42), (14, 46), (14, 12), (10, 46), (8, 44), (8, 42), (40, 46), (40, 12), (14, 44), (10, 12), (14, 42), (8, 46), (10, 44)]
def r1sG : List Nat := [0x28, 0x8, 0xa, 0x28, 0xe, 0xe, 0xa, 0x8, 0x8, 0x28, 0x28, 0xe, 0xa, 0xe, 0x8, 0xa]
def r2sG : List Nat := [0x2c, 0xc, 0x2a, 0x2a, 0x2e, 0xc, 0x2e, 0x2c, 0x2a, 0x2e, 0xc, 0x2c, 0xc, 0x2a, 0x2e, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e0c0c0c]
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x56160f35314ae6a4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000000140000001400220000002200110000001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6092830b874478b
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xebdddef3635c9ca3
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_126.map (· &&& dom_126)).sublists.all
  (rootCheck dom_126 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_126 roots_126 goal_126 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 4 := S_126.noCircuit

def dom_133 : Nat := 0x5500000055000000
def goal_133 : Nat := 0x1000000054000000
def roots_133 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_133
def pairsG : List (Nat × Nat) := [(24, 26), (56, 60), (24, 28), (62, 30), (58, 26), (62, 60), (24, 30), (24, 60), (56, 26), (58, 60), (58, 30), (56, 28), (62, 26), (62, 28), (56, 30), (58, 28)]
def r1sG : List Nat := [0x18, 0x38, 0x18, 0x3e, 0x3a, 0x3e, 0x18, 0x18, 0x38, 0x3a, 0x3a, 0x38, 0x3e, 0x3e, 0x38, 0x3a]
def r2sG : List Nat := [0x1a, 0x3c, 0x1c, 0x1e, 0x1a, 0x3c, 0x1e, 0x3c, 0x1a, 0x3c, 0x1e, 0x1c, 0x1a, 0x1c, 0x1e, 0x1c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a1a1a1a, 0x3e3e3e1a1a1a, 0x3e3e3e1c1c1c]
def goalM : Nat := goal_133 &&& dom_133
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc19dbd6e672d9ad7
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000000140000001400000022000000220000001100000011000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3a3028b63849c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2a2eeee5559aaa6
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_133 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_133 goalM u ys) : RunD dom_133 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_133 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_133.map (· &&& dom_133)).sublists.all
  (rootCheck dom_133 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_133 roots_133 goal_133 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_133

theorem low_133 : Lower dom_133 roots_133 goal_133 4 := S_133.noCircuit

def dom_137 : Nat := 0x55005500
def goal_137 : Nat := 0x54001000
def roots_137 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_137
def pairsG : List (Nat × Nat) := [(14, 30), (24, 26), (8, 12), (24, 28), (10, 26), (14, 12), (8, 26), (24, 30), (10, 30), (8, 28), (24, 12), (14, 26), (14, 28), (10, 12), (8, 30), (10, 28)]
def r1sG : List Nat := [0xe, 0x18, 0x8, 0x18, 0xa, 0xe, 0x8, 0x18, 0xa, 0x8, 0x18, 0xe, 0xe, 0xa, 0x8, 0xa]
def r2sG : List Nat := [0x1e, 0x1a, 0xc, 0x1c, 0x1a, 0xc, 0x1a, 0x1e, 0x1e, 0x1c, 0xc, 0x1a, 0x1c, 0xc, 0x1e, 0x1c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e0c0c0c]
def goalM : Nat := goal_137 &&& dom_137
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe916f6c9a0d8bf8e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000140014002200220011001100
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x48a1821b93146ce
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbdbf7ad49d3b62c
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_137 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_137 goalM u ys) : RunD dom_137 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_137 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_137.map (· &&& dom_137)).sublists.all
  (rootCheck dom_137 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_137 roots_137 goal_137 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_137

theorem low_137 : Lower dom_137 roots_137 goal_137 4 := S_137.noCircuit

def dom_141 : Nat := 0x5500550000000000
def goal_141 : Nat := 0x1000540000000000
def roots_141 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_141
def pairsG : List (Nat × Nat) := [(40, 44), (40, 42), (56, 60), (58, 42), (62, 46), (62, 60), (40, 60), (40, 46), (56, 44), (58, 46), (58, 60), (56, 42), (62, 44), (62, 42), (56, 46), (58, 44)]
def r1sG : List Nat := [0x28, 0x28, 0x38, 0x3a, 0x3e, 0x3e, 0x28, 0x28, 0x38, 0x3a, 0x3a, 0x38, 0x3e, 0x3e, 0x38, 0x3a]
def r2sG : List Nat := [0x2c, 0x2a, 0x3c, 0x2a, 0x2e, 0x3c, 0x3c, 0x2e, 0x2c, 0x2e, 0x3c, 0x2a, 0x2c, 0x2a, 0x2e, 0x2c]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a2a2a2a, 0x3e3e3e2a2a2a, 0x3e3e3e2c2c2c]
def goalM : Nat := goal_141 &&& dom_141
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf7251c734e4c4181
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000000140014000000000022002200000000001100110000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3c3030b63849c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x464d7f56a9a9565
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_141 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_141 goalM u ys) : RunD dom_141 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_141 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_141.map (· &&& dom_141)).sublists.all
  (rootCheck dom_141 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_141 roots_141 goal_141 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_141

theorem low_141 : Lower dom_141 roots_141 goal_141 4 := S_141.noCircuit

def dom_142 : Nat := 0x5500550055005500
def goal_142 : Nat := 0x1000540054001000
def roots_142 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_142
def pairsG : List (Nat × Nat) := [(40, 44), (14, 30), (24, 26), (8, 12), (10, 42), (40, 42), (14, 46), (56, 60), (24, 28), (10, 26), (14, 12), (62, 30), (58, 42), (62, 46), (58, 26), (62, 60), (10, 46), (8, 26), (8, 44), (24, 30), (40, 60), (10, 30), (8, 42), (24, 60), (8, 28), (40, 46), (56, 26), (56, 44), (58, 46), (24, 12), (58, 60), (40, 12), (14, 26), (14, 44), (14, 28), (56, 42), (10, 12), (58, 30), (14, 42), (56, 28), (62, 26), (62, 44), (62, 28), (62, 42), (8, 30), (8, 60), (8, 46), (10, 28), (40, 26), (24, 44), (56, 30), (24, 42), (40, 28), (14, 60), (56, 46), (10, 44), (58, 28), (56, 12), (58, 44), (62, 12), (10, 60), (40, 30), (24, 46), (58, 12)]
def r1sG : List Nat := [0x28, 0xe, 0x18, 0x8, 0xa, 0x28, 0xe, 0x38, 0x18, 0xa, 0xe, 0x3e, 0x3a, 0x3e, 0x3a, 0x3e, 0xa, 0x8, 0x8, 0x18, 0x28, 0xa, 0x8, 0x18, 0x8, 0x28, 0x38, 0x38, 0x3a, 0x18, 0x3a, 0x28, 0xe, 0xe, 0xe, 0x38, 0xa, 0x3a, 0xe, 0x38, 0x3e, 0x3e, 0x3e, 0x3e, 0x8, 0x8, 0x8, 0xa, 0x28, 0x18, 0x38, 0x18, 0x28, 0xe, 0x38, 0xa, 0x3a, 0x38, 0x3a, 0x3e, 0xa, 0x28, 0x18, 0x3a]
def r2sG : List Nat := [0x2c, 0x1e, 0x1a, 0xc, 0x2a, 0x2a, 0x2e, 0x3c, 0x1c, 0x1a, 0xc, 0x1e, 0x2a, 0x2e, 0x1a, 0x3c, 0x2e, 0x1a, 0x2c, 0x1e, 0x3c, 0x1e, 0x2a, 0x3c, 0x1c, 0x2e, 0x1a, 0x2c, 0x2e, 0xc, 0x3c, 0xc, 0x1a, 0x2c, 0x1c, 0x2a, 0xc, 0x1e, 0x2a, 0x1c, 0x1a, 0x2c, 0x1c, 0x2a, 0x1e, 0x3c, 0x2e, 0x1c, 0x1a, 0x2c, 0x1e, 0x2a, 0x1c, 0x3c, 0x2e, 0x2c, 0x1c, 0xc, 0x2c, 0xc, 0x3c, 0x1e, 0x2e, 0xc]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xe0e0e0c0c0c, 0x3e3e3e0c0c0c, 0x3a3a3a1a1a1a]
def goalM : Nat := goal_142 &&& dom_142
def NN : Nat → Nat
  | 4 => 15
  | 5 => 28
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xea3b62d3e0ff811fbf012257887a50c07209ec126bcd59605869aea844b969163937cc1d38990bdc1819a6b611767eb410d7be730e50041b0659cf86
  | 5, 0 => 0xe9d01b7ee99ca292e060c0dec8de0d86be83584fbd26ec0ba8aded88a80f2d47a5742d818d13c745794313c07693318f726d169e643f86415839970657caee6755215efd51aa0be04b9f9850441aa8d53d9eaba5304205c22e1ad3a92d25f4e81a34cba010d7be73092e157801ebb46c
  | 6, 0 => 0xbc882bcaaf0357c5a4d56d407731f1d05ed18b944b00d80f2c8734a719960b5f088f5537
  | 7, 0 => 0x7693318f
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | 7 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xcc1e6479861483dac4b4dc647b5474310614b3cc247a8c149bcc149bda147b5624b3d064b350547b4e347b4604
  | 5, 0 => 0xb4e4f32d24f6ad6cf6a82a0b3da2493da30ada462056d27acca07b541493dab5282c620d2b27b42b9b49e65b49e61a82cf6a10167a8c9693dac5
  | 5, 1 => 0x5a2f6a03307b500f68c2807b56a4cd9ed52da5079941793cc80bc9ed4059e61a59ed30d6cf6ac6b693da95
  | 6, 0 => 0x16941ed5c5a4f6a82cf68d01693cc9693da65b49ed5ae6d27b56d27b46a0b3daa4
  | 7, 0 => 0xb49ed4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000a000a0014000400140004002200220022002200440044004400000088008800000000011000000110000002000000020000000110055001100550022002200aa00aa00440044004400440080028000800280010001000100010000000aa000000aa00000110000001100000000002a802a800000000044004400
  | 1 => 0x2a802a802a8000005500550044004400aa00aa00220022015401540000000002a8022002a8022005500440055000000aa002200aa0022015400000154000002a800000220000005500000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8200f470000ac4208000f000000a8009da08f775021fe528d000f205000f8008d000f205000f8008d000f205000f80008000f000000a80072fff0dfafff07ff72fff0dfafff07ff625f7088afde01ad0020004700000442000000000000000030b1f0578377067b10a080570021065250aaf05721ef075e10a0805700210652
  | 1 => 0xef5f0fa8fe98f9a5bff58fffde31fef3ef5f7fa8ffdef9adaf550fa8de10f8a1dfee8fff7ca9ffd6cf4e0fa87c88f984ef5f7fa8ffdef9adcf4e0fa87c88f9848f440fa85c00f8808f440fa85c00f880
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfff6f6b6fbbdadcbbfb6b6b6e9bc8d8b604d5969166b7a76604d5969166b7a76404848481241307020051121042a4a062004102000280802dffaeedefbd5b5f9bfb7b7b7edbecf8f9fb2a696e9948589dff2e696fb95a5c99fb2a696e9948589ceca4a5aba4534794048484812413070ab1595b5a52a4f0e20051121042a4a06
  | 1 => 0x75ffffef5ffffbf774ef7b6b5efffaf7dffaeedefbd5b5f954ea6a4a5ad5b0f1717dfded57fbfbf6717dfded57fbfbf6bfb7b7b7edbecf8f3135b5a545bacb863025312144baca861020200040908080
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3081000001840400000c200000005102000002081000000840c000004204000002101000000003800000001800000000a0000000040000000018000000008000000002000000000
  | 1 => 0x1803101000a0188080050084040020062020010021010008008808003004404001002202000024881000012040800001420600000a1020000050800000024408000010206000008102
  | 2 => 0x2003010604034402203011a01101004d008808026012404012448202002404101801002880c00701040400300a202
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 3 => 1
  | 4 => 64
  | 5 => 106
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x1e1023d7
  | 4, 0 => 0xf0ada784ed3f0c67ea6edbbfe6eb7b68d7663263d732b977cdf6d7c3cda3df4fcd43c77fc97ccdc7bc48eb3ab674246bb1769c91a8aded88a80f2d47a4d56d409c15257095a5442c93fbedb9930a44668a8e147487db907f7f9a88657e9c6fce7da8c44b7ca56f967731f1d07693318f6e117f1d6d902b316bea42d36b7a60ec61be017a5a93cf8857caee674561054c3aaa11303a1493e53a0b50ef337bc5c931b0bfba30fdaf7630566fe8304205c22fa345812f2874372cf05418265e689d257c127d255b6f1c24dd523c2426dffe22d4db151c2ae0411ae287d7119fb57c116c3c9010d7be730a1ca704088f553708305adc07dd626807b6d45d01ffca11
  | 5, 0 => 0x71ce565d6f5210146adc14306acb8aa464c808b560550ced5fb4a0c35ed18b945e5d40b15ac970585456cea552e4dac950944d834e844f724e6333e54c67a2794c0ab9934a021fdb479ab3fa4351f1854165a55d40ff7b6d3e3f79213c78f5fd3c70bc4b3896eef438025fcc3672fab0337bc5c932659f52305eef353050212f2c5193d72a8c0c3e27c1d5a4270a86992656a129247800c324294d25237e910022dfd0bf224041b42209bff320d1bbbc1f2043e31a5f1a091a1d4b8c19c16eac19960b5f1794803a11aca80e10e305d20e3c5cdd0cb0defd0bbab1a109c0241b09b9698d088f55370813d58c0775154b072c224401ffca11016109d000bf3a57
  | 5, 1 => 0xf7126936f2b457a1eca04c26eaca677be99f63d5e457c5c8e1ea9af9df4517a1db772ddcd2b912b9cca5073ecc8b8c86b07abd46afa21806abb9c506ab1b9296aa8274e6aa1e42afa5159749a3f84acb9f018bce9c996eaa9a224bdb987f8fa094ae1920926b842590892b59904d874c8fea6b1886f74cf086a12592868c2bad85985c927f464b837cdef97679edc12079ae350378445b8c77fc0fe976ebcb7d7693318f72d0720d
  | 6, 0 => 0xaa7cd255a476d7089e62cb8d90892b597c4039357693318f6a3d53ef642948744b6bf952
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x29
  | 4, 0 => 0x6da01b9647a164009b128a150270190057db10d28318575334f89f0200007584cd3802509879841857259234d17a1148
  | 5, 0 => 0x14025024750a1055c01040092420003c030b11010b0022c20901d44105000005c500c5cf5441062c640410b2493c0050
  | 5, 1 => 0x11040401658800f3c51400093d624025208f00f2400942461002423cf1c80d0
  | 6, 0 => 0x20822420c2082
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 37 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 4 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 4 s ws hint
  | 5 => checkCutEntry dom_133 roots_133 4 s ws hint
  | 6 => checkCutEntry dom_137 roots_137 4 s ws hint
  | 7 => checkCutEntry dom_141 roots_141 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_142 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_133 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_137 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_141 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_142 == dom_142) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_142 goalM u ys) : RunD dom_142 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_142 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
def RootG (s : Nat) := ((roots_142.map (· &&& dom_142)).sublists.all
  (rootCheck dom_142 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_142 roots_142 goal_142 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_142

theorem low_142 : Lower dom_142 roots_142 goal_142 8 := S_142.noCircuit

def dom_143 : Nat := 0x5555555555555555
def goal_143 : Nat := 0x1054545454541054
def roots_143 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_143 : Lower dom_143 roots_143 goal_143 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 2, 10)] (by decide +kernel) (by decide +kernel) low_142

def dom_147 : Nat := 0x555500005555
def goal_147 : Nat := 0x545400001054
def roots_147 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_147 : Lower dom_147 roots_147 goal_147 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500, 2, 10)] (by decide +kernel) (by decide +kernel) low_126

def dom_151 : Nat := 0x5555
def goal_151 : Nat := 0x1054
def roots_151 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_151
def pairsG : List (Nat × Nat) := [(8, 12), (0, 2), (0, 4), (14, 12), (10, 2), (14, 6), (0, 6), (0, 12), (8, 4), (10, 6), (8, 2), (10, 12), (14, 4), (14, 2), (8, 6), (10, 4)]
def r1sG : List Nat := [0x8, 0x0, 0x0, 0xe, 0xa, 0xe, 0x0, 0x0, 0x8, 0xa, 0x8, 0xa, 0xe, 0xe, 0x8, 0xa]
def r2sG : List Nat := [0xc, 0x2, 0x4, 0xc, 0x2, 0x6, 0x6, 0xc, 0x4, 0x6, 0x2, 0xc, 0x4, 0x2, 0x6, 0x4]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xa0a0a020202, 0xe0e0e020202, 0xe0e0e040404]
def goalM : Nat := goal_151 &&& dom_151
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
  | 0 => 0xff393028ba3845c7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x889dbed6672998d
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_151 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_151 goalM u ys) : RunD dom_151 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_151 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_151.map (· &&& dom_151)).sublists.all
  (rootCheck dom_151 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_151 roots_151 goal_151 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_151

theorem low_151 : Lower dom_151 roots_151 goal_151 4 := S_151.noCircuit

def dom_156 : Nat := 0x5555000055550000
def goal_156 : Nat := 0x1054000054540000
def roots_156 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_156 : Lower dom_156 roots_156 goal_156 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500000055000000, 50, 58)] (by decide +kernel) (by decide +kernel) low_133

def dom_161 : Nat := 0x5555000000000000
def goal_161 : Nat := 0x1054000000000000
def roots_161 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_161
def pairsG : List (Nat × Nat) := [(48, 52), (56, 60), (48, 50), (58, 50), (62, 54), (62, 60), (48, 60), (48, 54), (58, 54), (58, 60), (56, 52), (56, 50), (62, 52), (62, 50), (56, 54), (58, 52)]
def r1sG : List Nat := [0x30, 0x38, 0x30, 0x3a, 0x3e, 0x3e, 0x30, 0x30, 0x3a, 0x3a, 0x38, 0x38, 0x3e, 0x3e, 0x38, 0x3a]
def r2sG : List Nat := [0x34, 0x3c, 0x32, 0x32, 0x36, 0x3c, 0x3c, 0x36, 0x36, 0x3c, 0x34, 0x32, 0x34, 0x32, 0x36, 0x34]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a323232, 0x3e3e3e323232, 0x3e3e3e343434]
def goalM : Nat := goal_161 &&& dom_161
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7228e99816255eee
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa0000000000000141400000000000022220000000000001111000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff3a3030b3384cc7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x262d7f3699c9663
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_161 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_161 goalM u ys) : RunD dom_161 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_161 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_161.map (· &&& dom_161)).sublists.all
  (rootCheck dom_161 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_161 roots_161 goal_161 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_161

theorem low_161 : Lower dom_161 roots_161 goal_161 4 := S_161.noCircuit

def dom_169 : Nat := 0x5555555500000000
def goal_169 : Nat := 0x1054545400000000
def roots_169 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_169 : Lower dom_169 roots_169 goal_169 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550000000000, 50, 58)] (by decide +kernel) (by decide +kernel) low_141

def dom_170 : Nat := 0xffffffffffffffff
def goal_170 : Nat := 0x1054fc54fc541054
def roots_170 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_170 : Lower dom_170 roots_170 goal_170 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_143

def dom_178 : Nat := 0x2000200020002000
def goal_178 : Nat := 0x200020000000
def roots_178 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_178
def pairsG : List (Nat × Nat) := [(13, 45), (13, 29), (61, 29), (61, 45)]
def r1sG : List Nat := [0xd, 0xd, 0x3d, 0x3d]
def r2sG : List Nat := [0x2d, 0x1d, 0x1d, 0x2d]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3d3d3d1d1d1d, 0x3d3d3d2d2d2d]
def goalM : Nat := goal_178 &&& dom_178
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x79931d56355da1292dec0193
  | 3, 0 => 0xa77f1ee979931d562dec0193
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8242e2
  | 3, 0 => 0x383208e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80008000000000020000000200000000000800000008000000000020002000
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_178 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_178 == dom_178) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_178 goalM u ys) : RunD dom_178 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_178 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_178.map (· &&& dom_178)).sublists.all
  (rootCheck dom_178 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_178 roots_178 goal_178 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_178

theorem low_178 : Lower dom_178 roots_178 goal_178 4 := S_178.noCircuit

def dom_212 : Nat := 0x800080008000800
def goal_212 : Nat := 0x80008000000
def roots_212 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_212
def pairsG : List (Nat × Nat) := [(11, 27), (11, 43), (59, 27), (59, 43)]
def r1sG : List Nat := [0xb, 0xb, 0x3b, 0x3b]
def r2sG : List Nat := [0x1b, 0x2b, 0x1b, 0x2b]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3b3b3b1b1b1b, 0x3b3b3b2b2b2b]
def goalM : Nat := goal_212 &&& dom_212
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
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_212 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_212 == dom_212) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_212 goalM u ys) : RunD dom_212 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_212 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_212.map (· &&& dom_212)).sublists.all
  (rootCheck dom_212 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_212 roots_212 goal_212 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_212

theorem low_212 : Lower dom_212 roots_212 goal_212 4 := S_212.noCircuit

def dom_213 : Nat := 0x808080808080808
def goal_213 : Nat := 0x80008000000
def roots_213 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_213 : Lower dom_213 roots_213 goal_213 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x800080008000800, 19, 27)] (by decide +kernel) (by decide +kernel) low_212

def dom_237 : Nat := 0x8800880088008800
def goal_237 : Nat := 0x880088000000
def roots_237 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_237
def pairsG : List (Nat × Nat) := [(15, 31), (11, 27), (15, 47), (11, 43), (59, 27), (63, 31), (59, 43), (63, 47), (11, 47), (11, 31), (15, 43), (59, 47), (59, 31), (15, 27), (63, 43), (63, 27)]
def r1sG : List Nat := [0xf, 0xb, 0xf, 0xb, 0x3b, 0x3f, 0x3b, 0x3f, 0xb, 0xb, 0xf, 0x3b, 0x3b, 0xf, 0x3f, 0x3f]
def r2sG : List Nat := [0x1f, 0x1b, 0x2f, 0x2b, 0x1b, 0x1f, 0x2b, 0x2f, 0x2f, 0x1f, 0x2b, 0x2f, 0x1f, 0x1b, 0x2b, 0x1b]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3b3b3b1b1b1b, 0x3f3f3f1b1b1b, 0x3f3f3f1f1f1f]
def goalM : Nat := goal_237 &&& dom_237
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe241b4a5
  | 3, 0 => 0x26c5829c18c4452d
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
  | 0 => 0x8800880000000000880000008800000000008800000088000000000088008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd8f0d8f0270f270f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4dccb2334dccb233
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xdbc6126e
  | 3, 0 => 0xdbc6126e6b1ea192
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
  | 0 => checkCutEntry dom_212 roots_212 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_237 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_212 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_237 == dom_237) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_237 goalM u ys) : RunD dom_237 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_237 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_237.map (· &&& dom_237)).sublists.all
  (rootCheck dom_237 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_237 roots_237 goal_237 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_237

theorem low_237 : Lower dom_237 roots_237 goal_237 4 := S_237.noCircuit

def dom_238 : Nat := 0x8888888888888888
def goal_238 : Nat := 0x880088000000
def roots_238 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_238 : Lower dom_238 roots_238 goal_238 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8800880088008800, 19, 27)] (by decide +kernel) (by decide +kernel) low_237

def dom_316 : Nat := 0x3000300030003000
def goal_316 : Nat := 0x1000300030001000
def roots_316 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_316 : Lower dom_316 roots_316 goal_316 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2000200020002000, 12, 13)] (by decide +kernel) (by decide +kernel) low_178

def dom_327 : Nat := 0x3000300030003000
def goal_327 : Nat := 0x1000300030001000
def roots_327 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_327
def pairsG : List (Nat × Nat) := [(13, 45), (13, 29), (61, 29), (13, 12), (61, 60), (61, 45), (13, 44), (13, 28), (61, 28), (61, 44), (13, 60), (61, 12)]
def r1sG : List Nat := [0xd, 0xd, 0x3d, 0xd, 0x3d, 0x3d, 0xd, 0xd, 0x3d, 0x3d, 0xd, 0x3d]
def r2sG : List Nat := [0x2d, 0x1d, 0x1d, 0xc, 0x3c, 0x2d, 0x2c, 0x1c, 0x1c, 0x2c, 0x3c, 0xc]
def mpG : Nat := 0xfff
def pool6G : List Nat := [0xd0d0d0c0c0c, 0x3d3d3d0c0c0c, 0x3d3d3d1c1c1c]
def goalM : Nat := goal_327 &&& dom_327
def NN : Nat → Nat
  | 3 => 3
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf1106e4abf4ed7121bf90e61
  | 4, 0 => 0x86f3256783515d016c7fdbed5868bcea5590e5b240f0e3fb160843e4
  | 5, 0 => 0x6c7fdbed
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x210385434103
  | 4, 0 => 0x87644764047643476204765440741307213
  | 5, 0 => 0x7643
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3000300030000000c000c00000000003000000030000000c00000000000000200020002000200080000000800000010001000100010000000c0000000c000000000030003000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb34b34b34b34fffb340004cb4cb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7f7671596410027006fd8a6998e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x3080e100420284000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 12 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 12 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 9 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 9 0 = true)
def wireS (i : Nat) := if i < 9 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 9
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
  | 3 => 8
  | 4 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xaa49a2956c7fdbed41973bd640f0e3fb3895488c35e2168b33138ee0160843e4
  | 4, 0 => 0xfd61bfa9ac18518f6c7fdbed5ea286d25d8d1e2641973bd63e3fe5812bd48bac
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x85d912
  | 4, 0 => 0x8000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_178 roots_178 4 s ws hint
  | 1 => checkCutEntry dom_316 roots_316 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_327 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_178 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_316 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_327 == dom_327) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_327 goalM u ys) : RunD dom_327 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_327 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
def RootG (s : Nat) := ((roots_327.map (· &&& dom_327)).sublists.all
  (rootCheck dom_327 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_327 roots_327 goal_327 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_327

theorem low_327 : Lower dom_327 roots_327 goal_327 6 := S_327.noCircuit

def dom_328 : Nat := 0x3030303030303030
def goal_328 : Nat := 0x1010301030101010
def roots_328 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_328 : Lower dom_328 roots_328 goal_328 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000, 21, 29)] (by decide +kernel) (by decide +kernel) low_327

def dom_340 : Nat := 0x3030000030300000
def goal_340 : Nat := 0x1010000030100000
def roots_340 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_340
def pairsG : List (Nat × Nat) := [(21, 29), (61, 29), (61, 60), (21, 20), (53, 52), (53, 29), (21, 52), (53, 60), (21, 28), (53, 20), (61, 28), (61, 52), (21, 60), (53, 28), (61, 20)]
def r1sG : List Nat := [0x15, 0x3d, 0x3d, 0x15, 0x35, 0x35, 0x15, 0x35, 0x15, 0x35, 0x3d, 0x3d, 0x15, 0x35, 0x3d]
def r2sG : List Nat := [0x1d, 0x1d, 0x3c, 0x14, 0x34, 0x1d, 0x34, 0x3c, 0x1c, 0x14, 0x1c, 0x34, 0x3c, 0x1c, 0x14]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x151515141414, 0x353535141414, 0x3d3d3d141414]
def goalM : Nat := goal_340 &&& dom_340
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdffd4828
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3030000000000000c0000000c0000002020000020200000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1bada6037fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6351ad38023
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_340 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_340 goalM u ys) : RunD dom_340 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_340 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_340.map (· &&& dom_340)).sublists.all
  (rootCheck dom_340 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_340 roots_340 goal_340 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_340

theorem low_340 : Lower dom_340 roots_340 goal_340 4 := S_340.noCircuit

def dom_346 : Nat := 0x3030303000000000
def goal_346 : Nat := 0x1010301000000000
def roots_346 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_346
def pairsG : List (Nat × Nat) := [(37, 45), (61, 60), (61, 45), (37, 36), (53, 52), (53, 60), (53, 45), (37, 44), (37, 52), (53, 36), (61, 44), (61, 52), (37, 60), (53, 44), (61, 36)]
def r1sG : List Nat := [0x25, 0x3d, 0x3d, 0x25, 0x35, 0x35, 0x35, 0x25, 0x25, 0x35, 0x3d, 0x3d, 0x25, 0x35, 0x3d]
def r2sG : List Nat := [0x2d, 0x3c, 0x2d, 0x24, 0x34, 0x3c, 0x2d, 0x2c, 0x34, 0x24, 0x2c, 0x34, 0x3c, 0x2c, 0x24]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x252525242424, 0x353535242424, 0x3d3d3d242424]
def goalM : Nat := goal_346 &&& dom_346
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd5b7bfc2
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3030000000000000c000c00000000002020202000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1b9da6037fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x64c9a738045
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_346 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_346 goalM u ys) : RunD dom_346 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_346 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_346.map (· &&& dom_346)).sublists.all
  (rootCheck dom_346 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_346 roots_346 goal_346 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_346

theorem low_346 : Lower dom_346 roots_346 goal_346 4 := S_346.noCircuit

def dom_347 : Nat := 0x3333333333333333
def goal_347 : Nat := 0x1010301030101010
def roots_347 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_347 : Lower dom_347 roots_347 goal_347 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 0, 4)] (by decide +kernel) (by decide +kernel) low_328

def dom_393 : Nat := 0x3333000033330000
def goal_393 : Nat := 0x1010000030100000
def roots_393 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_393 : Lower dom_393 roots_393 goal_393 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 16, 20)] (by decide +kernel) (by decide +kernel) low_340

def dom_404 : Nat := 0x3333333300000000
def goal_404 : Nat := 0x1010301000000000
def roots_404 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_404 : Lower dom_404 roots_404 goal_404 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303000000000, 32, 36)] (by decide +kernel) (by decide +kernel) low_346

def dom_408 : Nat := 0xc0c0c0c0c0c0c0c
def goal_408 : Nat := 0x40c040c040004
def roots_408 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_408 : Lower dom_408 roots_408 goal_408 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 2, 3)] (by decide +kernel) (by decide +kernel) low_20

def dom_422 : Nat := 0xc000c000c000c00
def goal_422 : Nat := 0xc000c000000
def roots_422 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_422
def pairsG : List (Nat × Nat) := [(11, 27), (10, 42), (11, 43), (10, 26), (59, 27), (58, 42), (59, 43), (58, 26), (10, 27), (10, 43), (58, 27), (11, 42), (58, 43), (11, 26), (59, 42), (59, 26)]
def r1sG : List Nat := [0xb, 0xa, 0xb, 0xa, 0x3b, 0x3a, 0x3b, 0x3a, 0xa, 0xa, 0x3a, 0xb, 0x3a, 0xb, 0x3b, 0x3b]
def r2sG : List Nat := [0x1b, 0x2a, 0x2b, 0x1a, 0x1b, 0x2a, 0x2b, 0x1a, 0x1b, 0x2b, 0x1b, 0x2a, 0x2b, 0x1a, 0x2a, 0x1a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a1a1a1a, 0x3b3b3b1a1a1a, 0x3b3b3b1b1b1b]
def goalM : Nat := goal_422 &&& dom_422
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x32ff58c4
  | 3, 0 => 0xc4069f322e631cb5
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
  | 0 => 0xc000c0000000000c0000000c0000000000c0000000c0000000000c000c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd4f0d4f02b0f2b0f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a66a5995a66a599
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x41cc101d
  | 3, 0 => 0x41cc101d0a3d01fb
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
  | 0 => checkCutEntry dom_8 roots_8 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_422 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_8 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_422 == dom_422) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_422 goalM u ys) : RunD dom_422 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_422 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_422.map (· &&& dom_422)).sublists.all
  (rootCheck dom_422 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_422 roots_422 goal_422 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_422

theorem low_422 : Lower dom_422 roots_422 goal_422 4 := S_422.noCircuit

def dom_429 : Nat := 0xc0c00000c0c
def goal_429 : Nat := 0xc0400000004
def roots_429 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_429
def pairsG : List (Nat × Nat) := [(10, 42), (35, 43), (11, 43), (3, 2), (10, 2), (35, 34), (10, 43), (3, 43), (11, 42), (35, 42), (10, 34), (3, 34), (11, 2), (35, 2), (3, 42), (11, 34)]
def r1sG : List Nat := [0xa, 0x23, 0xb, 0x3, 0xa, 0x23, 0xa, 0x3, 0xb, 0x23, 0xa, 0x3, 0xb, 0x23, 0x3, 0xb]
def r2sG : List Nat := [0x2a, 0x2b, 0x2b, 0x2, 0x2, 0x22, 0x2b, 0x2b, 0x2a, 0x2a, 0x22, 0x22, 0x2, 0x2, 0x2a, 0x22]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303020202, 0xa0a0a020202, 0xb0b0b020202]
def goalM : Nat := goal_429 &&& dom_429
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb1e229df93d4bff4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c00000000c0000000c008080000080840400000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x22229555fbae0451
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe743c700c6ff39
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_429 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_429 goalM u ys) : RunD dom_429 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_429 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_429.map (· &&& dom_429)).sublists.all
  (rootCheck dom_429 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_429 roots_429 goal_429 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_429

theorem low_429 : Lower dom_429 roots_429 goal_429 4 := S_429.noCircuit

def dom_436 : Nat := 0xc0c00000c0c0000
def goal_436 : Nat := 0x400000c040000
def roots_436 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_436
def pairsG : List (Nat × Nat) := [(19, 27), (51, 50), (58, 50), (59, 27), (19, 18), (58, 26), (58, 27), (51, 27), (19, 50), (19, 26), (58, 18), (59, 50), (51, 18), (59, 26), (51, 26), (59, 18)]
def r1sG : List Nat := [0x13, 0x33, 0x3a, 0x3b, 0x13, 0x3a, 0x3a, 0x33, 0x13, 0x13, 0x3a, 0x3b, 0x33, 0x3b, 0x33, 0x3b]
def r2sG : List Nat := [0x1b, 0x32, 0x32, 0x1b, 0x12, 0x1a, 0x1b, 0x1b, 0x32, 0x1a, 0x12, 0x32, 0x12, 0x1a, 0x1a, 0x12]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313121212, 0x333333121212, 0x3a3a3a121212]
def goalM : Nat := goal_436 &&& dom_436
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc5741ee6c3e88d647d436ea53d3a0c3a0e60f094092e45db
  | 4, 0 => 0x7d436ea5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3d47633f59d60fea7d93
  | 4, 0 => 0x1eb3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c000000000000c0800000c080000c0000000c000000c0000000000000080800000808000040400000404000000c0000000c000000000000c0c0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfceeffffac6cac6cfb9b046453930311
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x90662e962e9000000c9ff369d16f6f9
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_436 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_436 goalM u ys) : RunD dom_436 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_436 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_436.map (· &&& dom_436)).sublists.all
  (rootCheck dom_436 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_436 roots_436 goal_436 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_436

theorem low_436 : Lower dom_436 roots_436 goal_436 5 := S_436.noCircuit

def dom_439 : Nat := 0xc0c0c0c
def goal_439 : Nat := 0xc040004
def roots_439 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_439
def pairsG : List (Nat × Nat) := [(19, 27), (11, 27), (10, 26), (3, 2), (10, 2), (19, 18), (10, 27), (3, 27), (10, 18), (3, 18), (19, 26), (11, 26), (11, 2), (19, 2), (3, 26), (11, 18)]
def r1sG : List Nat := [0x13, 0xb, 0xa, 0x3, 0xa, 0x13, 0xa, 0x3, 0xa, 0x3, 0x13, 0xb, 0xb, 0x13, 0x3, 0xb]
def r2sG : List Nat := [0x1b, 0x1b, 0x1a, 0x2, 0x2, 0x12, 0x1b, 0x1b, 0x12, 0x12, 0x1a, 0x1a, 0x2, 0x2, 0x1a, 0x12]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303020202, 0xa0a0a020202, 0xb0b0b020202]
def goalM : Nat := goal_439 &&& dom_439
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x902642eb5a4cf9db
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000c000c0080808084040404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x24219956feab0154
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfe74cc700c3ff3c
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_439 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_439 goalM u ys) : RunD dom_439 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_439 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_439.map (· &&& dom_439)).sublists.all
  (rootCheck dom_439 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_439 roots_439 goal_439 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_439

theorem low_439 : Lower dom_439 roots_439 goal_439 4 := S_439.noCircuit

def dom_442 : Nat := 0xc0c0c0c00000000
def goal_442 : Nat := 0x40c0400000000
def roots_442 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_442
def pairsG : List (Nat × Nat) := [(35, 43), (51, 50), (58, 50), (58, 42), (35, 34), (59, 43), (35, 50), (35, 42), (58, 43), (51, 43), (59, 50), (59, 42), (58, 34), (51, 34), (51, 42), (59, 34)]
def r1sG : List Nat := [0x23, 0x33, 0x3a, 0x3a, 0x23, 0x3b, 0x23, 0x23, 0x3a, 0x33, 0x3b, 0x3b, 0x3a, 0x33, 0x33, 0x3b]
def r2sG : List Nat := [0x2b, 0x32, 0x32, 0x2a, 0x22, 0x2b, 0x32, 0x2a, 0x2b, 0x2b, 0x32, 0x2a, 0x22, 0x22, 0x2a, 0x22]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x232323222222, 0x333333222222, 0x3a3a3a222222]
def goalM : Nat := goal_442 &&& dom_442
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf3213607e36e1fbbc18459069cc900fc652a4008141c444b
  | 4, 0 => 0x9cc900fc
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3ea7633ac1facfb27ea3
  | 4, 0 => 0x1eb3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c000000000000c080c0800000000c000c0000000000c0000000000000080808080000000040404040000000000c000c000000000000c0c00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff2effff9d2c9d2ceef3110c62d300d1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4464ba94ba900000321fcdeb456fbb9
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_442 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_442 goalM u ys) : RunD dom_442 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_442 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_442.map (· &&& dom_442)).sublists.all
  (rootCheck dom_442 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_442 roots_442 goal_442 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_442

theorem low_442 : Lower dom_442 roots_442 goal_442 5 := S_442.noCircuit

def dom_443 : Nat := 0xc0c0c0c0c0c0c0c
def goal_443 : Nat := 0x40c040c040004
def roots_443 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_443
def pairsG : List (Nat × Nat) := [(19, 27), (11, 27), (10, 42), (35, 43), (11, 43), (10, 26), (51, 50), (58, 50), (59, 27), (3, 2), (10, 2), (19, 18), (58, 42), (35, 34), (59, 43), (58, 26), (10, 27), (3, 27), (10, 43), (3, 43), (58, 27), (11, 42), (35, 50), (51, 27), (10, 18), (3, 18), (35, 42), (19, 50), (19, 26), (58, 43), (11, 26), (10, 34), (51, 43), (3, 34), (58, 18), (59, 50), (11, 2), (51, 18), (19, 2), (35, 2), (59, 42), (58, 34), (51, 34), (59, 26), (3, 42), (10, 50), (35, 27), (3, 50), (3, 26), (19, 43), (35, 18), (11, 18), (51, 42), (11, 34), (19, 34), (51, 26), (59, 18), (51, 2), (58, 2), (59, 34), (19, 42), (11, 50), (35, 26), (59, 2)]
def r1sG : List Nat := [0x13, 0xb, 0xa, 0x23, 0xb, 0xa, 0x33, 0x3a, 0x3b, 0x3, 0xa, 0x13, 0x3a, 0x23, 0x3b, 0x3a, 0xa, 0x3, 0xa, 0x3, 0x3a, 0xb, 0x23, 0x33, 0xa, 0x3, 0x23, 0x13, 0x13, 0x3a, 0xb, 0xa, 0x33, 0x3, 0x3a, 0x3b, 0xb, 0x33, 0x13, 0x23, 0x3b, 0x3a, 0x33, 0x3b, 0x3, 0xa, 0x23, 0x3, 0x3, 0x13, 0x23, 0xb, 0x33, 0xb, 0x13, 0x33, 0x3b, 0x33, 0x3a, 0x3b, 0x13, 0xb, 0x23, 0x3b]
def r2sG : List Nat := [0x1b, 0x1b, 0x2a, 0x2b, 0x2b, 0x1a, 0x32, 0x32, 0x1b, 0x2, 0x2, 0x12, 0x2a, 0x22, 0x2b, 0x1a, 0x1b, 0x1b, 0x2b, 0x2b, 0x1b, 0x2a, 0x32, 0x1b, 0x12, 0x12, 0x2a, 0x32, 0x1a, 0x2b, 0x1a, 0x22, 0x2b, 0x22, 0x12, 0x32, 0x2, 0x12, 0x2, 0x2, 0x2a, 0x22, 0x22, 0x1a, 0x2a, 0x32, 0x1b, 0x32, 0x1a, 0x2b, 0x12, 0x12, 0x2a, 0x22, 0x22, 0x1a, 0x12, 0x2, 0x2, 0x22, 0x2a, 0x32, 0x1a, 0x2]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x30303020202, 0xa0a0a020202, 0xb0b0b020202]
def goalM : Nat := goal_443 &&& dom_443
def NN : Nat → Nat
  | 2 => 1
  | 3 => 10
  | 4 => 62
  | 5 => 81
  | 6 => 19
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x21aca128
  | 3, 0 => 0xcde70059bccdcd29a263d3b399d1372a8d0d2938878fb58968f65ac932f9874d28e9038d1156ee4d
  | 4, 0 => 0xff3f4e12feacc48df7e98ca0e61a8757e587fdd2e38c3cf0c5da3f7ab98edcfbb30ab89cb2a63513b0e27ebfaee6bdddad6942dba5c14136a511456ba467f3a69ba0c82b9305d8128e6160a881da56a27e6539897d84a7547b8af6c579e28b5677927c816f03ecbf6959046969082c5a68751b9c67eaf71066fb491861be56e05b164197595675165601ef42554eff554d34d78f4756f8f43e7cb6ee3c46c6b63b0e05c93838526e33301e5d305b30e4235900c421b09555213d73581ca1e3821539e9b21530b9fa14bc9eea0f3d0e3c0ebc12fd0c7f5e3909ca973609380db10869d6ce0738766d053ce91d04aa5f9804a73f71001f50b0
  | 5, 0 => 0x9cd78dd39c3351b09af6dbe49a64525f99939183997a7f0f9868917d960218258ef3ea2d8b13beef826ce0277ff14d9d7bf51869732b05516f71123f6ede88ba6d10255669f59c47678dd29d65f7398165bed34c63c3126a6250e0655dca5e8d5ad6f5c15a4e6b1a52f4f6d54fc809244fbcc0274dc761144ade6cb24789293f45ac3c6744f15deb44a597d23f4037433b25a7853a0ce90738a7e79936c1f42c368edb8231d6d42d2ea9e67c2e9e9d7f266b069725933e2323eb8a4922431eda2000a0a71e22149b19e3fc911570b8da153ad8f511c3f3231089728c10104a6d0e0fd54908b3ceef068028720585014903894067021c7519014f025100b1da35
  | 5, 1 => 0xefe9bcc3ef57333ee41ec675e2f3b184dc51f845d0f5c155cee3c154ce391096bdf5b07bbd517458ba193daab986b425af794762ae4e3271acc5e12da70d319ea10f7045
  | 6, 0 => 0xe3863b09cecb9a1bb870ddf1aee0bbf69a261b0898fb1b0283cb5ede8083d7226f00db346e6e51af6689c30664559bef5872a0594d502f074538215737547db118aaaff404a45db102aefe9e
  | 7, 0 => 0x4de2b88c193d3979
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
  | 2, 0 => 0x3892
  | 3, 0 => 0x6ce34c04c926d648eb7db34cd24d7405355324d7281395528e54c93
  | 4, 0 => 0xadc6cc46d6553479b4cd46d54cd45d03444790340479734946d54d24817550481540c46d738148db55346d710146cc10145d44014adc40c4
  | 4, 1 => 0x95138c49594cc47974024a5b5d2479b54e495738844d13014ad7490401e5c936d54c449603cc4a57490479b595479b3404950303495d40c4
  | 4, 2 => 0xad740649de40c495038c495e5c9455340c44d030145d344d49574ca45d540347575504adb55345d00c14697553401b4cd3adb5d2495f79b4
  | 4, 3 => 0xa205d04a2040c45c71014a174044a10304440c101471b553495751045d340d45d13814a11304444c10146574c147175904
  | 5, 0 => 0x95b5d3496579740d579c5d00565797490591e5d541406d75444957551115e5d540c595e6cc05647974015797553456879740c579740c054095344c495e5c70540adc5d04
  | 5, 1 => 0x95e6d54d4001b553395e40c116579b5cd5797553416585e5d05957404054095340c495e6d749655d340e59574d0115e5d3401579c5d5416579759050255d00d0095d5d04
  | 5, 2 => 0x797552416b9574d050255d1392a95e40c5028791310079130140256574d2581e40c5a655d341405d54d1495b5d339656d74c4579b5d305405d3441495e617415e71b5d55
  | 5, 3 => 0x797550114095740e40287974100a1e40c495e711314095b553401e40c05256174045017553412b95b5d350174d0052b95e40c5a656d74d65797406595e5d02d6579030b5
  | 5, 4 => 0x95e71b31405d0101495e4d0316589e5d059a55d0115e5d1301595e710315e6d754450256d7390079b5c1401e6cc05005d1101495e4d131407971c149645d3416b95e6cc5
  | 5, 5 => 0x2579c6d75
  | 6, 0 => 0x95e5d3456579c5d1501e5d0052579744c5ae5797414095e6d7402579b312a95e5d0501e5d1050095b5d34025790312579740450255d3410095e44c495e6d74d409574d14
  | 6, 1 => 0x257974d0595e717416579740c5
  | 7, 0 => 0x95e5d0495e5d14
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x40400040404000400c0c0c000c0c0c00c000c0c0c0c0c00c000c000c000c00c0000000c00000080c0800080c0800800080c080c080040404000404040040004000400040000c0c0c0c0c0c0000c0c0c0c00000000c0c00000c0c0000c0000000c00000000c0c0c0c0c00000000c0c0c0c00000000c000c00
  | 1 => 0xc0c000c000c000cc0c00000c0c0000c0c00000c000000c0c000000000000c080c080c080c08c080c0808080808c0808080c080808c000c0c0c000c0cc000c000c000c00c000c000c000000c000c0000000000c0000000c0c0000c0000000c000000c00000000000000808080808080808404040404040404
  | 2 => 0xc0c0c0c0c0c0000c0c0c0c0c000c00c0c0c0c0c000000c0c0c0c000c000cc0c0c0c000c0000c0c0c0c00000c0cc0c0c0c00000000c0c0c000c0c0c00c0c0c000c0c0000c0c0c000c000c00c0c0c0000000000c0c000c0c0c000c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x40002042010908072fff4f3dfef2e7f72fff4f3dfef2e7f52d7d4e31eca2a4912d204611880084172fff4f3dfef2e7f72fff4f3dfef2e7f00002000810504240000000000000000706ff0d2df6f2e3f504640c01c402809602df092c76f263e20282010c1250436706ff0d2df6f2e3f306bb052db2f0e3720282010c1250436
  | 1 => 0xdfd7dfef3edafbc99fd20f6d3890d9c18f900f2d2090d1c08f900f2d2090d1c0ffffffffffffffffffffdfff7efafbdbffffdfff7efafbdbed2dfb9ee77ff7bead282b1ce135d5b68d000b0c2010d1808d000b0c2010d1809d420b4c3810d9818d000b0c2010d1808d000b0c2010d180fbffddfb5eea6b5b04002204a11594a4
  | 2 => 0xdfd64fed3cd0f9c9efbc6fbde5f5f5fecf944fad24d0f1c8dfd7dfef3edafbc9dfd64fed3cd0f9c9efbdffbfe7fff7fecf944fad24d0f1c8bffa2f7df9b5ddf79fd20f6d3890d9c1afb82f3de1b5d5f68f900f2d2090d1c0dfd7dfef3edafbc9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xefedaefedb40aee0bf7eb7ffaf6c7edcefedeefedbd3afe3af6ca6fe8b402ec0210ca02c0b4008c010121101242c501c4081480050938123bf7cb7fe8f603ec4af6ca6fe8b402ec0dfff5ff7f7bfff3f59ff5f27f7bff93f9e7217d3a42c761c10121101242c501ccfed4ef6d393af23c78d48f453938f234081480050938123
  | 1 => 0xaf6ca6fe8b402ec0618de82c5bd389e36081e80858d381e32000a008084000c05093590174bfd13f1012510124bf511f40834801709fc13bdef35fd3f4bff73f5093590174bfd13f5093590174bfd13f10121101242c501c418d4824539389234081480050938123000000000000000000024001209f411bfffdbffedf60bee4
  | 2 => 0x79ffff2ffffff9ff78f3ff0bfcfff1ff78f3ff0bfcfff1ffbf7eb7ffaf6c7edc397eb72faf6c78dcbe72b7dbac6c76dc3872b70bac6c70dc719ff92d7fffd9ff719ff92d7fffd9ff7093f9097cffd1ff3012b1092c6c50dcefedeefedbd3afe3
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x5100000000410100000041000000002107000000210500000021020000002101000000210000000000070000000006000000000500000000040000000003000000000200000000010000000000
  | 1 => 0xa103000000a102000000a101000000a100000000910000000081010000008100000000610700000061050000006103000000610200000061010000006100000000510700000051050000005102
  | 2 => 0x18052020001802202000144820200008482020000804200000008d102000008c102000004d10200000491000000048107000004810500000481020000048100000000e102000000a107000000a105
  | 3 => 0x380a20200038082000003806202000380520200038042000003802202000300a200000300620000028062000002804200000280220000024042000002004201000200420000018482020001808200
  | 4 => 0x91008043005100808300100180830000344062020034049202002348c20200234022000023005200001400e202001304820200130092000012448200000484820200048052020003848202
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 12
  | 4 => 138
  | 5 => 197
  | 6 => 17
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xe1bd58ec
  | 3, 0 => 0xbff31af7a7e965536cc69d3269082c5a5bbeb4f45bb4cfdd46d9ff7144f15deb3dfc552d3dea2d69379e016e27ee7c13
  | 4, 0 => 0x632c0ec361ad7eb75a4e6b1a59bbe195587b4cec5872a059517d979b513e6abb4f3098714e6e5ddc4dc761144d502f074c9dd3e84b1f43dc4a8cba5746e577b24509acf144f2ca7944f15deb41a204bc3ba08f4e3ac34f3c3a5e6dac37b65074379e016e37547db136c1f42c335efb8e3271552030a773562ed81a0c2e43e7872abb70ff27b54943274a807424b0dfc623f3f1a323eb8a492361681e22431eda21cffcdd20c054371e37ddcd193d397918aaaff414f0e0d41315d53512b15657126ce69311c3f32311b997ed11b0d3c71131699e0eb52e700c4462750b0124c306fe663106a6207a06a1ea8b05bc0cda05298355047096a602aefe9e021c7519
  | 4, 1 => 0xca07457ac9c55f02c888e936c7f65fb1c68d2854c5fa9ecfc42c15b0bd517458bcbeead3bc85f77fba193daab986b425b1750844b0de48d0b0120cd5affe17dbaf794762aec1a20fae2f188aacc5e12dac3357a8a9489cfda926ecb5a7593b87a4fa7d2ba3fe0db39ca9196d9c3351b09af6dbe49a64525f997a7f0f98fb1b0298d059129868917d96bd11e09291302d924f6c039057d4218ff835048ef3ea2d8eb4fe418c27229282a7f870826ce0277f09e7897ea7b2c87ce5be2a7b935e1f7578e20474e6587f736b7e3b71a9e8f2706714be705bcbc16f00db346e6e51af69330a69678dd29d66549aec66515cd165bed34c64559bef6454017e63c3126a
  | 4, 2 => 0xf25309fef1ec1e00e64a56a3e4e11f46e44e95c1e41ec675dbfeba9adb90b1e1cc0c5b22cb79d19d
  | 5, 0 => 0x394d97d3386aa64337547db13658fb9d35501d343510a20c347e1887345b042333f1851331e443f331cd5bb43151ba6e3147f3b6312e6d152cc68dcd29b768ff2924df7a2847d2c826863d7f2640c753263176ae2543694b20957c461ef877ba1e8267311e5f52cd1bcffdc21b5609181b40f3141b164978193d397918aaaff415f8b039151a659e13bf8ff5124316e01118485b1092a244107e298f1029d10e100b962b100018bf0fb28c780ea25ece0e829dbd0dd60c570d3d234e0a051e85093c62b4091e3c1f08fcc66408bf17ec074a94710626084505d44c6c04fc5b4504a45db1049b2df90457c9950456e2350411d42c0402688602aefe9e02829468
  | 5, 1 => 0x7095c9a9700f3c666f00db346e6e51af6d3d24036aaeacb26966093768320ec0677ae9bd66cc380466515cd164e68b0364d2cc8564559bef6440430061ad7eb7615c9912611af5325e5ce8125ce9677f5872a059585585c457e016d4553afb59549f7a5352e3d11b5159fdbd50c7743850472ce14e4491aa4de2b88c4d502f074c5fcf8e4c01aac44bde580f4b4bce8a4b1f43dc49ae176447ee1ed947e2d5dc472a68e346edb6294697df5e465cc71545daff7545cdf0bf453b673a4538215743b4a9dd43222058411c02043fe40e853fd8c5883f783be03eaa9d983e85863e3e113f783cbfb1893bd9b0a63aea29543acbc2e23acb932c3a3909a73953f56f
  | 5, 2 => 0xe602eb43e5e91edde53e7d7ee3863b09e11ba1d2e0cb39c7de322837d98f0099d5dded32d16bf6ebd0df8236d01d47a1cecb9a1bccfe4cf7cc3ba41ccc0c5b22cb9c3998cb0ca688cad9bb4ac82b5446c68d2854bb827507baa3aa64ba1120dfb9d8afd2b870ddf1b0120cd5aee0bbf6ae15e474a894537aa7ac7932a791a1bca4aaf783a1a1f9ca9c5b81199c5042429a261b0899c8bcd09936334b98fb1b02941bd0588ffcab628ec237b08c8cfa248b3976d487a7e5ae860b7b5185d215e28430ff5483cb5ede8397e02d7f61ba8d7d07ef667b74c5de7ae23c597a548931762c8a307578e20472ec22a97267b28b7266906b71c1c85271be1aed7146b72f
  | 5, 3 => 0xfc5da76dfab1db1aeda90974ead8afebea462666
  | 6, 0 => 0xfb44649fee3b92f9e1ae2b57d98f009987a7e5ae869e04d67ff444127b74c5de5d7bf1044de2b88c4bde580f34ed8da831e443f31f8b013f1c628747193d39791092a244
  | 7, 0 => 0xfb44649f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x4d
  | 3, 0 => 0x3e0e41f227e732987d99f
  | 4, 0 => 0x10628306b5c35062e02e1a381a5227c19f16cd01606b15ab722cb43162598828e0b4422318022a5a39268587372c34903025889d3e59231
  | 4, 1 => 0x6ee44838d59162cc9e1f43281967e0c19d3e0c4871818b3b91201ba76d5f00062ca32340d5b66c5ce168c60a14267082f910994b96895bd
  | 4, 2 => 0x190b9071ab71846497
  | 5, 0 => 0x32186830a041881aa0018220ce052e0408d4c00288063442616701151a1c2031a7838b065c692080c005220468b0020693060ce08068520b
  | 5, 1 => 0x1e38803064c6a5380c38d02884810a0c588067018c1a6408906385083235517069c99c003441c3200413102031338045841a1c00c1c0c19c
  | 5, 2 => 0x100038d1010683006418b46701851871183380c08326201a44e7018c0044405520041c360c619464840c1a542084200403161c3851a00588
  | 5, 3 => 0x231020408
  | 6, 0 => 0x183000000000140070000105
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_20 roots_20 6 s ws hint
  | 1 => checkCutEntry dom_213 roots_213 5 s ws hint
  | 2 => checkCutEntry dom_408 roots_408 7 s ws hint
  | 3 => checkCutEntry dom_422 roots_422 4 s ws hint
  | 4 => checkCutEntry dom_429 roots_429 4 s ws hint
  | 5 => checkCutEntry dom_436 roots_436 5 s ws hint
  | 6 => checkCutEntry dom_439 roots_439 4 s ws hint
  | 7 => checkCutEntry dom_442 roots_442 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_443 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_213 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_408 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_422 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_429 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_436 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_439 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_442 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_443 == dom_443) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_443 goalM u ys) : RunD dom_443 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_443 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 81 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 81 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 19 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 0 = true)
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
def RootG (s : Nat) := ((roots_443.map (· &&& dom_443)).sublists.all
  (rootCheck dom_443 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_443 roots_443 goal_443 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_443

theorem low_443 : Lower dom_443 roots_443 goal_443 8 := S_443.noCircuit

def dom_466 : Nat := 0xc0c00000c0c0
def goal_466 : Nat := 0xc04000000040
def roots_466 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_466
def pairsG : List (Nat × Nat) := [(14, 46), (15, 47), (39, 47), (7, 6), (39, 38), (14, 6), (7, 47), (14, 47), (39, 46), (7, 38), (14, 38), (15, 46), (15, 6), (39, 6), (7, 46), (15, 38)]
def r1sG : List Nat := [0xe, 0xf, 0x27, 0x7, 0x27, 0xe, 0x7, 0xe, 0x27, 0x7, 0xe, 0xf, 0xf, 0x27, 0x7, 0xf]
def r2sG : List Nat := [0x2e, 0x2f, 0x2f, 0x6, 0x26, 0x6, 0x2f, 0x2f, 0x2e, 0x26, 0x26, 0x2e, 0x6, 0x6, 0x2e, 0x26]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x70707060606, 0xe0e0e060606, 0xf0f0f060606]
def goalM : Nat := goal_466 &&& dom_466
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xddec8adec05b754b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c000000000c0000000c000808000008080404000004040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x21149ca3fb5e04a1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd749c700c6ff39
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_466 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_466 goalM u ys) : RunD dom_466 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_466 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_466.map (· &&& dom_466)).sublists.all
  (rootCheck dom_466 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_466 roots_466 goal_466 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_466

theorem low_466 : Lower dom_466 roots_466 goal_466 4 := S_466.noCircuit

def dom_478 : Nat := 0xc0c0c0c000000000
def goal_478 : Nat := 0x40c04000000000
def roots_478 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_478
def pairsG : List (Nat × Nat) := [(39, 47), (62, 54), (55, 54), (62, 46), (39, 38), (63, 47), (39, 46), (39, 54), (55, 47), (62, 47), (63, 46), (63, 54), (55, 38), (62, 38), (55, 46), (63, 38)]
def r1sG : List Nat := [0x27, 0x3e, 0x37, 0x3e, 0x27, 0x3f, 0x27, 0x27, 0x37, 0x3e, 0x3f, 0x3f, 0x37, 0x3e, 0x37, 0x3f]
def r2sG : List Nat := [0x2f, 0x36, 0x36, 0x2e, 0x26, 0x2f, 0x2e, 0x36, 0x2f, 0x2f, 0x2e, 0x36, 0x26, 0x26, 0x2e, 0x26]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x272727262626, 0x373737262626, 0x3e3e3e262626]
def goalM : Nat := goal_478 &&& dom_478
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc50046ddaf23465683a971067e40925148f79c7c2159ead2
  | 4, 0 => 0xc50046dd
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3d67633fa9d60fd47d93
  | 4, 0 => 0x1eb3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000000000c080c08000000000c000c00000000000c0000000000000008080808000000000404040400000000000c000c0000000000000c0c000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff2effffae2aae2addf5220a51d500d1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8864769476900000321fcdeb896f779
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_478 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_478 goalM u ys) : RunD dom_478 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_478 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_478.map (· &&& dom_478)).sublists.all
  (rootCheck dom_478 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_478 roots_478 goal_478 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_478

theorem low_478 : Lower dom_478 roots_478 goal_478 5 := S_478.noCircuit

def dom_492 : Nat := 0xcc00cc00cc00cc00
def goal_492 : Nat := 0xcc00cc000000
def roots_492 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_492
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (11, 27), (10, 42), (14, 46), (15, 47), (11, 43), (10, 26), (59, 27), (62, 30), (63, 31), (58, 42), (59, 43), (62, 46), (58, 26), (63, 47), (10, 46), (11, 47), (10, 27), (14, 31), (10, 30), (10, 43), (11, 31), (14, 47), (58, 27), (11, 42), (58, 46), (15, 43), (59, 47), (62, 31), (14, 26), (15, 30), (58, 43), (11, 26), (58, 30), (59, 31), (15, 27), (14, 42), (15, 46), (62, 47), (63, 30), (63, 43), (62, 26), (59, 42), (63, 46), (63, 27), (62, 42), (59, 26), (10, 47), (10, 31), (14, 43), (11, 46), (58, 47), (14, 27), (58, 31), (11, 30), (62, 43), (15, 26), (59, 46), (62, 27), (15, 42), (59, 30), (63, 26), (63, 42)]
def r1sG : List Nat := [0xe, 0xf, 0xb, 0xa, 0xe, 0xf, 0xb, 0xa, 0x3b, 0x3e, 0x3f, 0x3a, 0x3b, 0x3e, 0x3a, 0x3f, 0xa, 0xb, 0xa, 0xe, 0xa, 0xa, 0xb, 0xe, 0x3a, 0xb, 0x3a, 0xf, 0x3b, 0x3e, 0xe, 0xf, 0x3a, 0xb, 0x3a, 0x3b, 0xf, 0xe, 0xf, 0x3e, 0x3f, 0x3f, 0x3e, 0x3b, 0x3f, 0x3f, 0x3e, 0x3b, 0xa, 0xa, 0xe, 0xb, 0x3a, 0xe, 0x3a, 0xb, 0x3e, 0xf, 0x3b, 0x3e, 0xf, 0x3b, 0x3f, 0x3f]
def r2sG : List Nat := [0x1e, 0x1f, 0x1b, 0x2a, 0x2e, 0x2f, 0x2b, 0x1a, 0x1b, 0x1e, 0x1f, 0x2a, 0x2b, 0x2e, 0x1a, 0x2f, 0x2e, 0x2f, 0x1b, 0x1f, 0x1e, 0x2b, 0x1f, 0x2f, 0x1b, 0x2a, 0x2e, 0x2b, 0x2f, 0x1f, 0x1a, 0x1e, 0x2b, 0x1a, 0x1e, 0x1f, 0x1b, 0x2a, 0x2e, 0x2f, 0x1e, 0x2b, 0x1a, 0x2a, 0x2e, 0x1b, 0x2a, 0x1a, 0x2f, 0x1f, 0x2b, 0x2e, 0x2f, 0x1b, 0x1f, 0x1e, 0x2b, 0x1a, 0x2e, 0x1b, 0x2a, 0x1e, 0x1a, 0x2a]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x3a3a3a1a1a1a, 0x3b3b3b1a1a1a, 0x3e3e3e1a1a1a]
def goalM : Nat := goal_492 &&& dom_492
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9aeadc65
  | 3, 0 => 0x4b8d764c145ae336
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00cc0000000000cc000000cc0000000000cc000000cc0000000000cc00cc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xed50ff8d3500ff00ed50ff8d3500ff0012af0072caff00ff12af0072caff00ff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x951d5ae11ea3b8786ae2a51ee15c4787951d5ae11ea3b8786ae2a51ee15c4787
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 2, 0 => 0x2f59faa0
  | 3, 0 => 0xa224c6ff2f59faa0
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
  | 0 => checkCutEntry dom_43 roots_43 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_492 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a, 3)], [(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_492 == dom_492) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_492 goalM u ys) : RunD dom_492 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_492 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_492.map (· &&& dom_492)).sublists.all
  (rootCheck dom_492 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_492 roots_492 goal_492 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_492

theorem low_492 : Lower dom_492 roots_492 goal_492 4 := S_492.noCircuit

def dom_499 : Nat := 0xcccc0000cccc
def goal_499 : Nat := 0xcc4400000044
def roots_499 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_499
def pairsG : List (Nat × Nat) := [(10, 42), (14, 46), (15, 47), (35, 43), (11, 43), (39, 47), (3, 2), (10, 2), (7, 6), (35, 34), (39, 38), (14, 6), (10, 46), (11, 47), (35, 47), (10, 43), (7, 47), (14, 47), (3, 43), (3, 6), (11, 42), (39, 43), (15, 43), (35, 38), (10, 6), (35, 42), (39, 46), (10, 34), (7, 38), (14, 38), (3, 34), (14, 42), (15, 46), (11, 2), (39, 34), (35, 2), (15, 6), (7, 2), (14, 2), (39, 6), (3, 47), (10, 47), (35, 46), (3, 42), (14, 43), (3, 38), (10, 38), (7, 43), (11, 46), (7, 46), (11, 6), (14, 34), (7, 34), (35, 6), (15, 42), (15, 38), (11, 34), (39, 42), (15, 2), (39, 2), (3, 46), (11, 38), (7, 42), (15, 34)]
def r1sG : List Nat := [0xa, 0xe, 0xf, 0x23, 0xb, 0x27, 0x3, 0xa, 0x7, 0x23, 0x27, 0xe, 0xa, 0xb, 0x23, 0xa, 0x7, 0xe, 0x3, 0x3, 0xb, 0x27, 0xf, 0x23, 0xa, 0x23, 0x27, 0xa, 0x7, 0xe, 0x3, 0xe, 0xf, 0xb, 0x27, 0x23, 0xf, 0x7, 0xe, 0x27, 0x3, 0xa, 0x23, 0x3, 0xe, 0x3, 0xa, 0x7, 0xb, 0x7, 0xb, 0xe, 0x7, 0x23, 0xf, 0xf, 0xb, 0x27, 0xf, 0x27, 0x3, 0xb, 0x7, 0xf]
def r2sG : List Nat := [0x2a, 0x2e, 0x2f, 0x2b, 0x2b, 0x2f, 0x2, 0x2, 0x6, 0x22, 0x26, 0x6, 0x2e, 0x2f, 0x2f, 0x2b, 0x2f, 0x2f, 0x2b, 0x6, 0x2a, 0x2b, 0x2b, 0x26, 0x6, 0x2a, 0x2e, 0x22, 0x26, 0x26, 0x22, 0x2a, 0x2e, 0x2, 0x22, 0x2, 0x6, 0x2, 0x2, 0x6, 0x2f, 0x2f, 0x2e, 0x2a, 0x2b, 0x26, 0x26, 0x2b, 0x2e, 0x2e, 0x6, 0x22, 0x22, 0x6, 0x2a, 0x26, 0x22, 0x2a, 0x2, 0x2, 0x2e, 0x26, 0x2a, 0x22]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x30303020202, 0x70707020202, 0xa0a0a020202]
def goalM : Nat := goal_499 &&& dom_499
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb8846e64
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccc00000000cc000000cc00444400004444
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa20048c06a04628a5cd5253a952b89700085240a9029883
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3dbff05fef7f63f52439f018677f03fffff6cffff981fc3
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
  | 3, 0 => 0x8dddf133
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_429 roots_429 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_499 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_429 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_499 goalM u ys) : RunD dom_499 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_499 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_499.map (· &&& dom_499)).sublists.all
  (rootCheck dom_499 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_499 roots_499 goal_499 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_499

theorem low_499 : Lower dom_499 roots_499 goal_499 4 := S_499.noCircuit

def dom_506 : Nat := 0xcccc0000cccc0000
def goal_506 : Nat := 0x440000cc440000
def roots_506 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_506
def pairsG : List (Nat × Nat) := [(23, 31), (19, 27), (51, 50), (58, 50), (59, 27), (62, 30), (23, 22), (63, 31), (19, 18), (62, 54), (55, 54), (58, 26), (19, 31), (58, 54), (58, 27), (51, 54), (51, 27), (55, 31), (62, 31), (23, 30), (19, 50), (19, 26), (58, 30), (19, 22), (59, 31), (23, 27), (23, 54), (58, 18), (59, 50), (63, 30), (51, 18), (62, 26), (55, 22), (62, 22), (55, 50), (62, 50), (63, 27), (63, 54), (23, 18), (59, 26), (19, 54), (51, 31), (58, 31), (19, 30), (23, 26), (55, 30), (59, 54), (62, 27), (59, 30), (55, 27), (51, 22), (58, 22), (51, 26), (23, 50), (59, 18), (63, 22), (63, 26), (62, 18), (63, 50), (55, 18), (51, 30), (55, 26), (59, 22), (63, 18)]
def r1sG : List Nat := [0x17, 0x13, 0x33, 0x3a, 0x3b, 0x3e, 0x17, 0x3f, 0x13, 0x3e, 0x37, 0x3a, 0x13, 0x3a, 0x3a, 0x33, 0x33, 0x37, 0x3e, 0x17, 0x13, 0x13, 0x3a, 0x13, 0x3b, 0x17, 0x17, 0x3a, 0x3b, 0x3f, 0x33, 0x3e, 0x37, 0x3e, 0x37, 0x3e, 0x3f, 0x3f, 0x17, 0x3b, 0x13, 0x33, 0x3a, 0x13, 0x17, 0x37, 0x3b, 0x3e, 0x3b, 0x37, 0x33, 0x3a, 0x33, 0x17, 0x3b, 0x3f, 0x3f, 0x3e, 0x3f, 0x37, 0x33, 0x37, 0x3b, 0x3f]
def r2sG : List Nat := [0x1f, 0x1b, 0x32, 0x32, 0x1b, 0x1e, 0x16, 0x1f, 0x12, 0x36, 0x36, 0x1a, 0x1f, 0x36, 0x1b, 0x36, 0x1b, 0x1f, 0x1f, 0x1e, 0x32, 0x1a, 0x1e, 0x16, 0x1f, 0x1b, 0x36, 0x12, 0x32, 0x1e, 0x12, 0x1a, 0x16, 0x16, 0x32, 0x32, 0x1b, 0x36, 0x12, 0x1a, 0x36, 0x1f, 0x1f, 0x1e, 0x1a, 0x1e, 0x36, 0x1b, 0x1e, 0x1b, 0x16, 0x16, 0x1a, 0x32, 0x12, 0x16, 0x1a, 0x12, 0x32, 0x12, 0x1e, 0x1a, 0x16, 0x12]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x131313121212, 0x171717121212, 0x333333121212]
def goalM : Nat := goal_506 &&& dom_506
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
  | 3, 0 => 0x75b34656
  | 4, 0 => 0x75b3465607c39ca9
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
  | 0 => checkCutEntry dom_436 roots_436 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_506 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_436 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_506 goalM u ys) : RunD dom_506 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_506 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_506.map (· &&& dom_506)).sublists.all
  (rootCheck dom_506 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_506 roots_506 goal_506 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_506

theorem low_506 : Lower dom_506 roots_506 goal_506 5 := S_506.noCircuit

def dom_512 : Nat := 0xcccccccc00000000
def goal_512 : Nat := 0x44cc4400000000
def roots_512 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_512
def pairsG : List (Nat × Nat) := [(35, 43), (39, 47), (51, 50), (58, 50), (58, 42), (62, 54), (35, 34), (55, 54), (59, 43), (62, 46), (39, 38), (63, 47), (35, 47), (58, 54), (35, 50), (39, 43), (51, 54), (58, 46), (35, 38), (59, 47), (35, 42), (39, 46), (58, 43), (51, 43), (39, 54), (55, 47), (62, 47), (59, 50), (39, 34), (63, 43), (59, 42), (55, 50), (58, 34), (63, 46), (62, 50), (63, 54), (51, 34), (62, 42), (55, 38), (62, 38), (35, 46), (35, 54), (51, 47), (58, 47), (62, 43), (59, 46), (59, 54), (55, 43), (51, 38), (58, 38), (51, 42), (55, 46), (39, 50), (39, 42), (62, 34), (55, 34), (63, 50), (59, 34), (63, 38), (63, 42), (51, 46), (59, 38), (55, 42), (63, 34)]
def r1sG : List Nat := [0x23, 0x27, 0x33, 0x3a, 0x3a, 0x3e, 0x23, 0x37, 0x3b, 0x3e, 0x27, 0x3f, 0x23, 0x3a, 0x23, 0x27, 0x33, 0x3a, 0x23, 0x3b, 0x23, 0x27, 0x3a, 0x33, 0x27, 0x37, 0x3e, 0x3b, 0x27, 0x3f, 0x3b, 0x37, 0x3a, 0x3f, 0x3e, 0x3f, 0x33, 0x3e, 0x37, 0x3e, 0x23, 0x23, 0x33, 0x3a, 0x3e, 0x3b, 0x3b, 0x37, 0x33, 0x3a, 0x33, 0x37, 0x27, 0x27, 0x3e, 0x37, 0x3f, 0x3b, 0x3f, 0x3f, 0x33, 0x3b, 0x37, 0x3f]
def r2sG : List Nat := [0x2b, 0x2f, 0x32, 0x32, 0x2a, 0x36, 0x22, 0x36, 0x2b, 0x2e, 0x26, 0x2f, 0x2f, 0x36, 0x32, 0x2b, 0x36, 0x2e, 0x26, 0x2f, 0x2a, 0x2e, 0x2b, 0x2b, 0x36, 0x2f, 0x2f, 0x32, 0x22, 0x2b, 0x2a, 0x32, 0x22, 0x2e, 0x32, 0x36, 0x22, 0x2a, 0x26, 0x26, 0x2e, 0x36, 0x2f, 0x2f, 0x2b, 0x2e, 0x36, 0x2b, 0x26, 0x26, 0x2a, 0x2e, 0x32, 0x2a, 0x22, 0x22, 0x32, 0x22, 0x26, 0x2a, 0x2e, 0x26, 0x2a, 0x22]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x232323222222, 0x272727222222, 0x333333222222]
def goalM : Nat := goal_512 &&& dom_512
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
  | 3, 0 => 0xa3bc3330
  | 4, 0 => 0xa3bc3330148a57b5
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
  | 0 => checkCutEntry dom_442 roots_442 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_512 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_442 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_512 goalM u ys) : RunD dom_512 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_512 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_512.map (· &&& dom_512)).sublists.all
  (rootCheck dom_512 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_512 roots_512 goal_512 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_512

theorem low_512 : Lower dom_512 roots_512 goal_512 5 := S_512.noCircuit

def dom_513 : Nat := 0xcccccccccccccccc
def goal_513 : Nat := 0x44cc44cc440044
def roots_513 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_513
def pairsG : List (Nat × Nat) := [(14, 30), (23, 31), (15, 31), (19, 27), (11, 27), (10, 42), (14, 46), (15, 47), (35, 43), (11, 43), (39, 47), (10, 26), (51, 50), (58, 50), (59, 27), (62, 30), (3, 2), (23, 22), (10, 2), (63, 31), (19, 18), (58, 42), (62, 54), (7, 6), (35, 34), (55, 54), (59, 43), (62, 46), (58, 26), (39, 38), (63, 47), (14, 6), (10, 46), (11, 47), (10, 27), (7, 31), (35, 47), (14, 31), (3, 27), (10, 30), (10, 43), (19, 31), (7, 47), (11, 31), (14, 47), (3, 43), (58, 54), (58, 27), (3, 6), (11, 42), (35, 50), (39, 43), (51, 54), (51, 27), (10, 18), (58, 46), (7, 22), (15, 43), (35, 38), (55, 31), (59, 47), (14, 22), (3, 18), (10, 6), (62, 31), (23, 30), (35, 42), (19, 50), (14, 26), (15, 30), (19, 26), (39, 46), (58, 43), (11, 26), (10, 34), (58, 30), (19, 22), (7, 38), (51, 43), (39, 54), (59, 31), (14, 38), (23, 27), (3, 34), (23, 54), (15, 27), (55, 47), (14, 42), (15, 46), (62, 47), (58, 18), (59, 50), (63, 30), (11, 2), (39, 34), (51, 18), (63, 43), (19, 2), (62, 26), (35, 2), (55, 22), (62, 22), (59, 42), (15, 6), (55, 50), (58, 34), (23, 6), (63, 46), (62, 50), (63, 27), (63, 54), (7, 2), (51, 34), (14, 2), (23, 18), (62, 42), (55, 38), (39, 6), (59, 26), (62, 38), (3, 47), (10, 47), (3, 31), (10, 31), (35, 46), (3, 42), (10, 50), (14, 43)]
def r1sG : List Nat := [0xe, 0x17, 0xf, 0x13, 0xb, 0xa, 0xe, 0xf, 0x23, 0xb, 0x27, 0xa, 0x33, 0x3a, 0x3b, 0x3e, 0x3, 0x17, 0xa, 0x3f, 0x13, 0x3a, 0x3e, 0x7, 0x23, 0x37, 0x3b, 0x3e, 0x3a, 0x27, 0x3f, 0xe, 0xa, 0xb, 0xa, 0x7, 0x23, 0xe, 0x3, 0xa, 0xa, 0x13, 0x7, 0xb, 0xe, 0x3, 0x3a, 0x3a, 0x3, 0xb, 0x23, 0x27, 0x33, 0x33, 0xa, 0x3a, 0x7, 0xf, 0x23, 0x37, 0x3b, 0xe, 0x3, 0xa, 0x3e, 0x17, 0x23, 0x13, 0xe, 0xf, 0x13, 0x27, 0x3a, 0xb, 0xa, 0x3a, 0x13, 0x7, 0x33, 0x27, 0x3b, 0xe, 0x17, 0x3, 0x17, 0xf, 0x37, 0xe, 0xf, 0x3e, 0x3a, 0x3b, 0x3f, 0xb, 0x27, 0x33, 0x3f, 0x13, 0x3e, 0x23, 0x37, 0x3e, 0x3b, 0xf, 0x37, 0x3a, 0x17, 0x3f, 0x3e, 0x3f, 0x3f, 0x7, 0x33, 0xe, 0x17, 0x3e, 0x37, 0x27, 0x3b, 0x3e, 0x3, 0xa, 0x3, 0xa, 0x23, 0x3, 0xa, 0xe]
def r2sG : List Nat := [0x1e, 0x1f, 0x1f, 0x1b, 0x1b, 0x2a, 0x2e, 0x2f, 0x2b, 0x2b, 0x2f, 0x1a, 0x32, 0x32, 0x1b, 0x1e, 0x2, 0x16, 0x2, 0x1f, 0x12, 0x2a, 0x36, 0x6, 0x22, 0x36, 0x2b, 0x2e, 0x1a, 0x26, 0x2f, 0x6, 0x2e, 0x2f, 0x1b, 0x1f, 0x2f, 0x1f, 0x1b, 0x1e, 0x2b, 0x1f, 0x2f, 0x1f, 0x2f, 0x2b, 0x36, 0x1b, 0x6, 0x2a, 0x32, 0x2b, 0x36, 0x1b, 0x12, 0x2e, 0x16, 0x2b, 0x26, 0x1f, 0x2f, 0x16, 0x12, 0x6, 0x1f, 0x1e, 0x2a, 0x32, 0x1a, 0x1e, 0x1a, 0x2e, 0x2b, 0x1a, 0x22, 0x1e, 0x16, 0x26, 0x2b, 0x36, 0x1f, 0x26, 0x1b, 0x22, 0x36, 0x1b, 0x2f, 0x2a, 0x2e, 0x2f, 0x12, 0x32, 0x1e, 0x2, 0x22, 0x12, 0x2b, 0x2, 0x1a, 0x2, 0x16, 0x16, 0x2a, 0x6, 0x32, 0x22, 0x6, 0x2e, 0x32, 0x1b, 0x36, 0x2, 0x22, 0x2, 0x12, 0x2a, 0x26, 0x6, 0x1a, 0x26, 0x2f, 0x2f, 0x1f, 0x1f, 0x2e, 0x2a, 0x32, 0x2b]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303020202, 0x70707020202, 0xa0a0a020202]
def goalM : Nat := goal_513 &&& dom_513
def NN : Nat → Nat
  | 2 => 1
  | 3 => 10
  | 4 => 52
  | 5 => 66
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x78a9b4a0
  | 3, 0 => 0xfea3f32bbbe6e913b63459789e329ef656ab759d4bd7dbf54bbffbfb45f952202bdd20bf23125040
  | 4, 0 => 0xfeb79b11fc0b9a95fae06e94f30566ffe7e371e2e5893b8bde92825bc2967d54bf6d180eaad58699a2a03dd4a1b18a229e7a529f8d8b19f28936869383c8b14e831def2d7c2d430477908f2473b962a763d0a91b62f807375ff97c9e5be0c7fe5ac0ee38597e6708585feb9d5066010f4e128bcb4cb354174c5dada44b577a91408b8f473b6802453aad05723640481b30c2c6b7268b092822b3dcab21e997df20c5f35c1da0ef3b1a8a61061820e5c9177eddbc173020d716b3348910ed72e80c015da00b65a18b078e750e0271e110
  | 5, 0 => 0xea4e14c0e59ce371e2f0e2f5e1c5b6f4df3c2efac9907f5bc47bbecac24fbbe8c099c9babcc29d3db4909e24b331f0ceb2adb6efa652606ea4ab5ede9b0d526d90a027a883c8c3ba7ff1973d6ec9b3646af286e769cf2df26415ae00603e81835d197d625bb5c3d05b94c44657de975354dd5b4d51fcd92a50947b504e25acad4cbd4ed34ab5f17b46dec4fe443fcfd343f178f242f6e976401a4c753a58fcbb328ac340327df5262af3fb6d2a3d2bc2293f46ca28fff5152758279b271ccef02665ff45206520501d207f3c1c296464194952bf190d8996168d67c6162b607c15a7ba3d1579a6ae15365d1911a053e710a780e20cd0546505b13f3701321460
  | 5, 1 => 0xf2e7567cee25413d
  | 6, 0 => 0xe1da907caa6b150e8e98ca508d9e3ad48ac19dd37f92da9c66d0b5c263b4daf45fddae77307697ce2c9f6b51213e451b
  | 7, 0 => 0xca3a2bfa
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
  | 2, 0 => 0x38a2
  | 3, 0 => 0xae06cdb3ce30152897445379324d54ca35c90cde54a36d648d33893
  | 4, 0 => 0x9db54f46d738345d1383495b553455134348de44d479b380401e5c935d344049d13424791380489134145d10814a5b5d24a5749149d75114
  | 4, 1 => 0xadb5d248d74d14ad749146d54d249d73ca471759149e144d48974414a2244d45d544f479738849d744449d74ca46d54ce49de5ca471b5534
  | 4, 2 => 0x5c70c149e079b46d65534a174d14adb55349d13cd46d54c3401b4ce3a1e40d4a225d1479b54f46574434a1344d49db59346cd0c1444d0c14
  | 4, 3 => 0xadc6cd4ad74464adc44d455344d4
  | 5, 0 => 0x9de5d1396779344d579b5d505667974415797551055e6d74c150276d54d2779d5d159de5d12d675d134357974d105407974404ade6d7556b79755157de5d1056a7975515
  | 5, 1 => 0x9d74d2456779b5d259de5d2455e5d544d501e6cd051e5d10c1501e44d0500adc5d140275c70d005d54d149dc6d74d6779b5ce59de44d316769744359e679135677174d15
  | 5, 2 => 0x274d135276d74cf59d74d13d6b9de6cd5ae779135675d54d1501b5d50d005d5443402379745299db5d3502789135299d74d159dc5d10d6779b34359db5d349677913435
  | 5, 3 => 0x275d13d2779c6cd59de5d1196779c44d50006d54ce779759159de61745677971c359db5d305675d34415a2779135405d10c149e25d1356779b5535aa75d345409e25d14
  | 5, 4 => 0x9e479745409db5cf4
  | 6, 0 => 0x9de5d1356b9de5d1502779b35277974435027791350079744149e6797456779b5d359de5d3454079b5d5401e5d5452779c5d15
  | 7, 0 => 0x9de5d14
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccccc00cccccc00cc00cccccccccc00cc00cc00cc00cc00cc00cc0000000000cc000000cc00000088cc880088cc8800880088cc88cc88004400444444444400440044004400440000cccccccccccc0000cccccccc00000000cccc00cccccc0000cccc0000cccc0000cc000000cc0000000000cccccccc00000000cc00cc00
  | 1 => 0xcccc0000cccccccccccc0000cccc0000cccc0000cc000000cccc000000000000cc88cc88cc88cc88cc00cccccc00cccccc00cccc00000000cc00cc00cccccccccc00cc00cc00cc00cc00cc00cc000000cc00cc0000000000cc000000cccc0000cc000000cc000000cc0000000000000044444444444444444444444400440044
  | 2 => 0xcccccccccccc0000cccccccccc00cc00cccccccccc000000cccccccc00cc00cccccccccc00000000cccccc00cccccc00cccccc00cccc0000cccccc00cc00cc00cccccc0000000000cccc00cccccc00cccccc00cccccc0000cccc00cc00cc00cc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff37859ae1fef6feef7f3fffa3971fffff37859ae1fef6feef7f3fffa3971fff3535851ac05cf0ce4d3d26582393150a10310118c040c0840c3c001023001500001505128054504a083002000212100aff37859ae1fef6feef7f3fffa3971fffff37859ae1fef6feef7f3fffa3971fffca02000000820410a04011a58004086100000000000000000000000000000000ff26848a61beb6fee74f3fffa1970fff1024040a401490ce040c02102112050aff26848a61beb6fee74f3fffa1970fffff22808861aaa6b4e74f3dffa1850ff5ca02008021a20630a24219a780040af5ef06848221be367ae3433fef80970affca02008021a20630a24219a780040af5
  | 1 => 0xefdffff7bfff7f7bfbf3ffefdefffaff00dd7f779e55594b18b0c2005e7af00a00d97b759e41490118b0c0005e68f00000d97b759e41490118b0c0005e68f000ffffffffffffffffffffffffffffffffffeafaed7fabafb5f7cffdfffdedeff510e87a6d5e018985148cc0107d68e500efcefee73fbf3f7bf3c3ffefdcffeaffcaca7ae53fa30f31b2c2d9a7dc6ceaf500c87a651e0109011080c0005c68e00000c87a651e0109011080c0005c68e00000cc7e671e15194b1080c2005c7ae00a00c87a651e0109011080c0005c68e00000c87a651e0109011080c0005c68e000ca8a122406820d11a0c0d1a59864a86100881224060009010080c0001860a000
  | 2 => 0x10fd7f7fde55d9cf1cbcc2107f7af50adafb7bfdffe3cfb5befed9b7ff6cfff510f97b7dde41c9851cbcc0107f68f50035fdff7fde5df9cf5dbde6587ffbf50a10f97b7dde41c9851cbcc0107f68f500cadf7ff7bff75f7bbaf2dba7de7efaff00dd7f779e55594b18b0c2005e7af00acadb7bf5bfe34f31baf2d9a7de6cfaf500d97b759e41490118b0c0005e68f00035fdff7fde5df9cf5dbde6587ffbf50a10fd7f7fde55d9cf1cbcc2107f7af50a35fdff7fde5df9cf5dbde6587ffbf50a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3bfdffbefdaf58cf7df7513eff737e04cf7f7befc3fbe7bed75caecb3dff81f40b7d7baec1ab408e5554000a3d7300040915300481aa4080414400023403000400451308c1090086154400002523000b308084103c04184128a35134c2007e00c40200410250a7308208aec1008c81f40f7d7befc1abe7ae5554080b3d7b80140b7d7baec1ab408e5554000a3d73000bfffaefff7ef7ff7ffebbffffdbfcfffbfdd2a75d7ef7ff77feabfff7d3acfffb3bf8efbe7ca7584f7cb3513edb707e0b3bb8ecb63ca6584968b3513eda507e0b308084103c04184128a35134c2007e00c66a4beb4251a73e9618aec909fc81f0c40200410250a7308208aec1008c81f
  | 1 => 0x4c66f5bebc359a7be975caec92dff81f4c4471349c359a7b6974caec125af81f4c40710418358a7b0834caec1248f81f40005100081080080014400002403000bf48284513e54bf71aaabfff5c28cfffbffbaecf73ef6ff79eabbffffdadcfffb3990a4143ca6584168a35136d2007e0bf6eacffb7e55bf7fbebbfffdcbfcfffbf48284513e54bf71aaabfff5c28cfffbf48284513e54bf71aaabfff5c28cfffb308084103c04184128a35134c2007e00c44203494251a7369608aec101ac81f0c40200410250a7308208aec1008c81f0000000000000000000000000000000070ffdffefd9abefee5d74081bbf7b86170bfdffaed9ab48ce5d74001abf73060
  | 2 => 0xffdd7b75dfffffff7ffeffff7f7affffffd97b455bffefff1ebeffff7f68ffffffd97b455bffefff1ebeffff7f68fffff3bfdffbefdaf58cf7df7513eff737e0f3995b414bdae58c169e75136f6037e0ff4c79759ff5dbff7bfeffff5e7affffff4c79759ff5dbff7bfeffff5e7affffff4879451bf5cbff1abeffff5e68fffff30859410bd0c18c129e75134e6037e04cf7f7befc3fbe7bed75caecb3dff81f4cd57334dc3fbe7b6d74caec335af81f40b7d7baec1ab408e5554000a3d73000
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa103000000a102000000a1000000009105000000910400000061020000006101000000610000000051020000002105000000210400000021020000000003000000000200000000010000000000
  | 1 => 0x84c202000008d102000008d100000008c102000008c100000004c102000004c101000004c10000000491020000049100000004810200000481010000048100000000e103000000e101000000e100
  | 2 => 0x3848200000380a202000380a200000380620200038062000003802202000284c202000284c20000028052020002802202000184c202000184c200000184820000018052020001802202000144c202
  | 3 => 0x244062020024406200002348c202002348c2000014402202001400e202001400e200001400a20000134482000013048202001304820100130482000004848202000484820000048052020004006202
  | 4 => 0xd412405302d4124023029501802302550080e302542340530254038053025403802302540284c3001612002302160444c3021601448302160140a302140180e302003440620000340492020034049200
  | 5 => 0xd501848300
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
def idxH (s h : Nat) := bsr (htAt s) h 8 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 100
  | 5 => 119
  | 6 => 10
  | 7 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xf1aaa7
  | 3, 0 => 0xdf3c2efa6b6f7ea36b23a85d66168dd263f3a4b65a6b15b7522c137b2a4be282101683910d4d4c21063ca0dc
  | 4, 0 => 0x7808f4a7777463ac764eb92f74cbcd8972d6178a6f0a4e116c2695a16948fe5768e33e0d616df6c260f0a9df6026029a5ef8a25a5d197d625c4de0225b94c4465aca412458b49b8e581505de558f976d543dd961540ade515140a751508a80944e5f608a4b4ab59c4767bc5d4651d4fb460886404116e6f1409055833bbf16763890668032cf16c6328ac340307697ce2f4483462c9f6b512c7131152af40f3129cb1c94279489f327831325249d1fd921d85e3e1eff95d41c16dec61b8dba951b560a391aceea9e193e165c1577806414c49f6511a053e7101683910fa027670a8922fb0a166df204ca36e304aa99260484580e0355af7201b06ea901ac8aef
  | 4, 1 => 0xfeebad0ef92a2d96ea4e14c0e2c42ecbe221f26addf2e0c6d997e241cfbed381ca67d2f7c9fd5409c3049c41bff8b7ebaeacb316abfc8b1aaba80ad9a0aca9099cd57c8c9b0d526d97d879c494f0029793836c789307682a90a027a89046455a8f2e831f8e98ca508de68ef78c097efe8ac19dd38a84c5e289e8527c891641b388560cf3880810837f92da9c7d3429f5
  | 5, 0 => 0x6a7aad7168b7bff96732746065bca74c64ed3e99628e1ae6625da2f65fc3c3b05f6bf0c35f46cfcd5d7644b25b8f6ced5af910e35a8de4155853c88256d765da555d8d1c542583ab502e46b74c53dc4d48f18cb34816fc50470ec20f3f3701583cba21143964ec60379e7e35365521a32f42bfbb2d9c05cd2d1673472cc943c82ad24b15287b9996279d00bf2515855c243c4ccd2413fc841e7ecfe61d73d1591ce56f871b8330f71b6f6a3d1a0cbdd819b45f26168c1190150f2455143f0515113320bf10ca921810bec15c0f9aab9b0f309a800ce794df0a806281079a74ca065280a2050940dd04ca36e30319807d0266d2b70206bde801aa9fe0010d11d1
  | 5, 1 => 0xff689dcefeebad0ef92a2d96ee63b0a4e5b1bcf9e245e8c3e1da907cda50aa87d95b16aad4898dc3d0730f5bce67a7b6ce115877ca3a2bfac2b04605bf731ee7bc8e3c70b9b19f6fb867caa1b7b67951aecde168addbf6deaaf6b4eba9d16f89a9327213a8828b5ba6f53180a55b4596a523ea5ea4d41cfda36ccef6a2e12f199ea7d27a9b8236d695c0b75e948f2f8b947754258ecdb0138d9e3ad489455cc486f53c20861454df8337b7de7ea6886e7b0585687808f4a777170c5c7499d7b77261379771aa3587706740a46f5553416dbcde1d6da65a6f6b7e26c4
  | 6, 0 => 0xf92a2d96e5b1bcf9d4898dc3c2b04605b1d9c5bead356c44a53535736ebb4de26aa7e23f21be76ea
  | 7, 0 => 0xf92a2d96d4898dc3a5353573
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x50
  | 3, 0 => 0xd07831f424421ed478b
  | 4, 0 => 0x98d25921ab01bd0cda793233a1cd1ea06400cf818f00481926e49d0656f2220647c9346ae230f063d29124219ca252419026e6280063d3ab
  | 4, 1 => 0x620a3b25c182835efda351e2568b0b3428f7c1518352886c142fe3230c3d524
  | 5, 0 => 0x1a608210640286065809a0ca89881a18e080c0c0802604403100c18e0a0c9980640a180c0cd85360c99832285980014b1f000c1850a34198
  | 5, 1 => 0x75882008842110781001a1c23b063850300c4808122c1b00a0c9883a60197060caa60a006880c6480026203101220188
  | 6, 0 => 0x10304000000800180
  | 7, 0 => 0x8100
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 1 => checkCutEntry dom_238 roots_238 5 s ws hint
  | 2 => checkCutEntry dom_443 roots_443 8 s ws hint
  | 3 => checkCutEntry dom_492 roots_492 4 s ws hint
  | 4 => checkCutEntry dom_506 roots_506 5 s ws hint
  | 5 => checkCutEntry dom_512 roots_512 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_513 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_238 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_443 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_492 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_506 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_512 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_513 == dom_513) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_513 goalM u ys) : RunD dom_513 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_513 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 52 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 52 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 66 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 66 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
def RootG (s : Nat) := ((roots_513.map (· &&& dom_513)).sublists.all
  (rootCheck dom_513 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_513 roots_513 goal_513 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_513

theorem low_513 : Lower dom_513 roots_513 goal_513 8 := S_513.noCircuit

def dom_516 : Nat := 0xf0f0f0f0f0f0f0f
def goal_516 : Nat := 0x40c040c040004
def roots_516 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_516 : Lower dom_516 roots_516 goal_516 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 0, 2)] (by decide +kernel) (by decide +kernel) low_443

def dom_545 : Nat := 0xf0f00000f0f
def goal_545 : Nat := 0xc0400000004
def roots_545 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_545 : Lower dom_545 roots_545 goal_545 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c, 0, 2)] (by decide +kernel) (by decide +kernel) low_429

def dom_553 : Nat := 0xf0f00000f0f0000
def goal_553 : Nat := 0x400000c040000
def roots_553 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_553 : Lower dom_553 roots_553 goal_553 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c0000, 16, 18)] (by decide +kernel) (by decide +kernel) low_436

def dom_564 : Nat := 0xf0f0f0f00000000
def goal_564 : Nat := 0x40c0400000000
def roots_564 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_564 : Lower dom_564 roots_564 goal_564 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c00000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_442

def dom_592 : Nat := 0xf0f00000f0f0
def goal_592 : Nat := 0xf05000001050
def roots_592 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_592 : Lower dom_592 roots_592 goal_592 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c0, 12, 14)] (by decide +kernel) (by decide +kernel) low_466

def dom_599 : Nat := 0xf0f00000f0f00000
def goal_599 : Nat := 0x10500000f0500000
def roots_599 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_599 : Lower dom_599 roots_599 goal_599 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c00000, 60, 62)] (by decide +kernel) (by decide +kernel) low_340

def dom_610 : Nat := 0xf0f0f0f000000000
def goal_610 : Nat := 0x1050f05000000000
def roots_610 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_610 : Lower dom_610 roots_610 goal_610 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c000000000, 60, 62)] (by decide +kernel) (by decide +kernel) low_478

def dom_639 : Nat := 0xff00ff00ff00ff00
def goal_639 : Nat := 0x1000fc00fc001000
def roots_639 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_639 : Lower dom_639 roots_639 goal_639 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 12, 13)] (by decide +kernel) (by decide +kernel) low_142

def dom_641 : Nat := 0xff000000ff00
def goal_641 : Nat := 0xfc0000001000
def roots_641 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_641 : Lower dom_641 roots_641 goal_641 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa00, 12, 13)] (by decide +kernel) (by decide +kernel) low_126

def dom_646 : Nat := 0xff000000ff000000
def goal_646 : Nat := 0x10000000fc000000
def roots_646 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_646 : Lower dom_646 roots_646 goal_646 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000, 60, 61)] (by decide +kernel) (by decide +kernel) low_133

def dom_653 : Nat := 0xff00ff0000000000
def goal_653 : Nat := 0x1000fc0000000000
def roots_653 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_653 : Lower dom_653 roots_653 goal_653 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa0000000000, 60, 61)] (by decide +kernel) (by decide +kernel) low_141

def dom_655 : Nat := 0xffff0000ffff
def goal_655 : Nat := 0xfc5400001054
def roots_655 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_655 : Lower dom_655 roots_655 goal_655 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_147

def dom_657 : Nat := 0xffff
def goal_657 : Nat := 0x1054
def roots_657 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_657 : Lower dom_657 roots_657 goal_657 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_151

def dom_662 : Nat := 0xffff0000ffff
def goal_662 : Nat := 0xfc5400001054
def roots_662 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_662
def pairsG : List (Nat × Nat) := [(40, 44), (8, 12), (41, 43), (10, 42), (0, 2), (32, 34), (37, 45), (40, 42), (14, 46), (13, 45), (15, 47), (35, 43), (11, 43), (39, 47), (0, 4), (32, 36), (41, 45), (14, 12), (3, 2), (13, 12), (10, 2), (5, 4), (37, 36), (7, 6), (35, 34), (39, 38), (14, 6), (0, 36), (10, 46), (37, 47), (9, 45), (11, 47), (32, 44), (8, 44), (35, 47), (40, 43), (0, 6), (33, 43), (41, 47), (9, 43), (0, 34), (32, 38), (5, 45), (8, 42), (10, 43), (0, 12), (7, 47), (32, 42), (14, 47), (3, 43), (40, 45), (13, 47), (40, 46), (33, 45), (32, 4), (3, 6), (37, 38), (11, 42), (8, 4), (39, 43), (5, 12), (41, 44), (15, 43), (40, 34), (35, 38), (13, 44), (10, 6), (35, 42), (1, 2), (33, 34), (40, 12), (14, 44), (39, 46), (8, 2), (32, 2), (10, 12), (5, 36), (10, 34), (41, 42), (7, 38), (37, 44), (9, 12), (39, 45), (14, 38), (5, 6), (3, 34), (15, 45), (40, 36), (14, 42), (15, 46), (1, 4), (33, 36), (11, 2), (39, 34), (7, 4), (35, 2), (14, 4), (13, 4), (15, 12), (15, 6), (37, 4), (7, 2), (39, 36), (14, 2), (39, 6), (1, 45), (3, 47), (10, 47), (0, 42), (9, 47), (8, 43), (32, 43), (0, 38), (33, 47), (1, 43), (40, 47), (8, 46), (0, 44), (32, 46), (32, 45), (5, 47), (8, 45), (13, 43), (35, 46), (3, 42), (1, 36), (14, 43), (3, 38)]
def r1sG : List Nat := [0x28, 0x8, 0x29, 0xa, 0x0, 0x20, 0x25, 0x28, 0xe, 0xd, 0xf, 0x23, 0xb, 0x27, 0x0, 0x20, 0x29, 0xe, 0x3, 0xd, 0xa, 0x5, 0x25, 0x7, 0x23, 0x27, 0xe, 0x0, 0xa, 0x25, 0x9, 0xb, 0x20, 0x8, 0x23, 0x28, 0x0, 0x21, 0x29, 0x9, 0x0, 0x20, 0x5, 0x8, 0xa, 0x0, 0x7, 0x20, 0xe, 0x3, 0x28, 0xd, 0x28, 0x21, 0x20, 0x3, 0x25, 0xb, 0x8, 0x27, 0x5, 0x29, 0xf, 0x28, 0x23, 0xd, 0xa, 0x23, 0x1, 0x21, 0x28, 0xe, 0x27, 0x8, 0x20, 0xa, 0x5, 0xa, 0x29, 0x7, 0x25, 0x9, 0x27, 0xe, 0x5, 0x3, 0xf, 0x28, 0xe, 0xf, 0x1, 0x21, 0xb, 0x27, 0x7, 0x23, 0xe, 0xd, 0xf, 0xf, 0x25, 0x7, 0x27, 0xe, 0x27, 0x1, 0x3, 0xa, 0x0, 0x9, 0x8, 0x20, 0x0, 0x21, 0x1, 0x28, 0x8, 0x0, 0x20, 0x20, 0x5, 0x8, 0xd, 0x23, 0x3, 0x1, 0xe, 0x3]
def r2sG : List Nat := [0x2c, 0xc, 0x2b, 0x2a, 0x2, 0x22, 0x2d, 0x2a, 0x2e, 0x2d, 0x2f, 0x2b, 0x2b, 0x2f, 0x4, 0x24, 0x2d, 0xc, 0x2, 0xc, 0x2, 0x4, 0x24, 0x6, 0x22, 0x26, 0x6, 0x24, 0x2e, 0x2f, 0x2d, 0x2f, 0x2c, 0x2c, 0x2f, 0x2b, 0x6, 0x2b, 0x2f, 0x2b, 0x22, 0x26, 0x2d, 0x2a, 0x2b, 0xc, 0x2f, 0x2a, 0x2f, 0x2b, 0x2d, 0x2f, 0x2e, 0x2d, 0x4, 0x6, 0x26, 0x2a, 0x4, 0x2b, 0xc, 0x2c, 0x2b, 0x22, 0x26, 0x2c, 0x6, 0x2a, 0x2, 0x22, 0xc, 0x2c, 0x2e, 0x2, 0x2, 0xc, 0x24, 0x22, 0x2a, 0x26, 0x2c, 0xc, 0x2d, 0x26, 0x6, 0x22, 0x2d, 0x24, 0x2a, 0x2e, 0x4, 0x24, 0x2, 0x22, 0x4, 0x2, 0x4, 0x4, 0xc, 0x6, 0x4, 0x2, 0x24, 0x2, 0x6, 0x2d, 0x2f, 0x2f, 0x2a, 0x2f, 0x2b, 0x2b, 0x26, 0x2f, 0x2b, 0x2f, 0x2e, 0x2c, 0x2e, 0x2d, 0x2f, 0x2d, 0x2b, 0x2e, 0x2a, 0x24, 0x2b, 0x26]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303020202, 0x70707020202, 0xa0a0a020202]
def goalM : Nat := goal_662 &&& dom_662
def NN : Nat → Nat
  | 5 => 12
  | 6 => 6
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc7510272c4efad0fa835d8cba3ae237098fa57c17bde9db2586113594617139e3d9fbbbf1e84921819fcdcbd0f49110e
  | 6, 0 => 0x8151f4be7bde9db26bca2ef03f42ac8c3b576e79058fe465
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0xcb9645d97655d96415c96405dc6425dc9535dca645dc9435cb9535d95315c95305dc5325
  | 6, 0 => 0xdc986560dc9535edc9656dc965360dc96550dc9645
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xffff0000aaaaffff00000000ff000000ff00ff0000000000fcfc0000fcfcf0f00000f0f0eeee0000eeeeee000000ee00cccc0000ccccaaaa0000aaaa5555000055553333000033330f0f00000f0f00ff000000ff00000000ffff
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbdcea77efef7d57bfbfec6ede3edbee508ca8150a8854569a974826d2341a8e54618688f13ca6ac6e61d18cad41b178f0008000000804040a014004800010085dd000dfff37db98f5b8b5404b7fe3f48450001ff635d91825909440026ea2740fd062fffff7ff9bf7bab54e4f7ff3f4c4400288f134a6886620910c0d41b170cd8000dedf36ca98d4a83500497963d08bd06277efe77d13b7baa44e4e3ed3e4442f9d88101882ec48455bb1b1c12c1bb27fff2120c935672b57caffb6869c2f7bafffe009ca26e7da6f6bbffd915d8bfb9e79770ec35953919e2e7352be4e870f7357eaf577aba96568b7d92dcbe571a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffffe402bedf1abeb3fdfeffb41bfedfffffe402bedf1abeb3fdfeffb41bfed5ffefe04034749ca7a3ffceff00b3fcf5ffefe000345418a6a3fdceff0013fcdffffffffffffffffffffffffffffffffabfb2f5f4edf99c735fd6657feebe743dfdfffa8b37ce73dcbbfdffcf7953ffc5fdefe00034441084a3fdcecf0013fccdd5ffda8b338e73dcb9bdbfcb7943dbc478eee0000440000482f54ece0013e44b87111ffffbbffffb7d0ab131ffec1bb22a002574cc718c234642403486bc2435404d0a0b1206638ca0299a8011418bca00101fbfcb8b63585c003100ff4c030000001bfd4120e5414c0201004be4012
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1ac688
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 15 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 15 0 = true)
def wireS (i : Nat) := if i < 15 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 15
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
  | 4 => 1
  | 5 => 13
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x545ccd29
  | 5, 0 => 0xfd188c86deaa2c1dddfd62dfd975ad84cec1e1d5ceafcca69e22fce48e289d6d6ba2a17c3b576e7910bf14d80af1ee9b058fe465
  | 6, 0 => 0xe2354b11db303c9fd0d157b69836724167219c7014f99a1c14de6d04
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | 5, 0 => 0x433229ba70
  | 6, 0 => 0x700
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 3 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_147 roots_147 5 s ws hint
  | 1 => checkCutEntry dom_499 roots_499 4 s ws hint
  | 2 => checkCutEntry dom_545 roots_545 5 s ws hint
  | 3 => checkCutEntry dom_592 roots_592 5 s ws hint
  | 4 => checkCutEntry dom_641 roots_641 5 s ws hint
  | 5 => checkCutEntry dom_655 roots_655 6 s ws hint
  | 6 => checkCutEntry dom_657 roots_657 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_662 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_147 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_499 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_592 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_641 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_655 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_657 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_662 goalM u ys) : RunD dom_662 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_662 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_662.map (· &&& dom_662)).sublists.all
  (rootCheck dom_662 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_662 roots_662 goal_662 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_662

theorem low_662 : Lower dom_662 roots_662 goal_662 7 := S_662.noCircuit

def dom_665 : Nat := 0xffff0000ffff0000
def goal_665 : Nat := 0x10540000fc540000
def roots_665 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_665 : Lower dom_665 roots_665 goal_665 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 16, 20)] (by decide +kernel) (by decide +kernel) low_553

def dom_671 : Nat := 0xffff000000000000
def goal_671 : Nat := 0x1054000000000000
def roots_671 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_671 : Lower dom_671 roots_671 goal_671 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa000000000000, 50, 51)] (by decide +kernel) (by decide +kernel) low_161

def dom_672 : Nat := 0xffff0000ffff0000
def goal_672 : Nat := 0x10540000fc540000
def roots_672 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_672
def pairsG : List (Nat × Nat) := [(25, 27), (24, 26), (23, 31), (48, 52), (19, 27), (25, 29), (16, 20), (56, 60), (24, 28), (16, 18), (48, 50), (21, 29), (51, 50), (61, 29), (58, 50), (59, 27), (62, 30), (23, 22), (61, 60), (63, 31), (19, 18), (62, 54), (55, 54), (58, 26), (62, 60), (21, 20), (53, 52), (17, 27), (16, 22), (16, 26), (24, 30), (16, 52), (21, 31), (17, 29), (48, 60), (24, 29), (19, 31), (24, 60), (16, 28), (16, 50), (48, 54), (25, 31), (24, 27), (58, 54), (56, 26), (58, 27), (17, 18), (53, 29), (21, 52), (51, 54), (51, 27), (53, 60), (25, 28), (55, 31), (58, 60), (56, 52), (62, 31), (23, 30), (21, 22), (53, 54), (19, 50), (17, 20), (49, 52), (61, 31), (19, 26), (57, 29), (24, 20), (48, 20), (58, 30), (19, 22), (21, 28), (57, 60), (23, 29), (59, 31), (23, 27), (25, 26), (49, 50), (23, 54), (48, 18), (57, 27), (24, 18), (56, 50), (56, 28), (58, 18), (59, 50), (63, 30), (62, 52), (53, 20), (51, 18), (55, 52), (62, 26), (55, 22), (61, 28), (62, 22), (55, 50), (62, 50), (63, 27), (63, 54), (23, 20), (62, 28), (23, 18), (63, 29), (59, 26), (61, 52), (63, 60), (24, 31), (16, 30), (16, 29), (16, 60), (17, 31), (16, 27), (16, 54), (57, 31), (24, 22), (48, 26), (21, 30), (17, 50), (17, 28), (48, 22), (19, 29), (19, 54), (25, 60), (56, 30), (24, 52), (21, 27), (53, 31), (21, 54), (49, 29)]
def r1sG : List Nat := [0x19, 0x18, 0x17, 0x30, 0x13, 0x19, 0x10, 0x38, 0x18, 0x10, 0x30, 0x15, 0x33, 0x3d, 0x3a, 0x3b, 0x3e, 0x17, 0x3d, 0x3f, 0x13, 0x3e, 0x37, 0x3a, 0x3e, 0x15, 0x35, 0x11, 0x10, 0x10, 0x18, 0x10, 0x15, 0x11, 0x30, 0x18, 0x13, 0x18, 0x10, 0x10, 0x30, 0x19, 0x18, 0x3a, 0x38, 0x3a, 0x11, 0x35, 0x15, 0x33, 0x33, 0x35, 0x19, 0x37, 0x3a, 0x38, 0x3e, 0x17, 0x15, 0x35, 0x13, 0x11, 0x31, 0x3d, 0x13, 0x39, 0x18, 0x30, 0x3a, 0x13, 0x15, 0x39, 0x17, 0x3b, 0x17, 0x19, 0x31, 0x17, 0x30, 0x39, 0x18, 0x38, 0x38, 0x3a, 0x3b, 0x3f, 0x3e, 0x35, 0x33, 0x37, 0x3e, 0x37, 0x3d, 0x3e, 0x37, 0x3e, 0x3f, 0x3f, 0x17, 0x3e, 0x17, 0x3f, 0x3b, 0x3d, 0x3f, 0x18, 0x10, 0x10, 0x10, 0x11, 0x10, 0x10, 0x39, 0x18, 0x30, 0x15, 0x11, 0x11, 0x30, 0x13, 0x13, 0x19, 0x38, 0x18, 0x15, 0x35, 0x15, 0x31]
def r2sG : List Nat := [0x1b, 0x1a, 0x1f, 0x34, 0x1b, 0x1d, 0x14, 0x3c, 0x1c, 0x12, 0x32, 0x1d, 0x32, 0x1d, 0x32, 0x1b, 0x1e, 0x16, 0x3c, 0x1f, 0x12, 0x36, 0x36, 0x1a, 0x3c, 0x14, 0x34, 0x1b, 0x16, 0x1a, 0x1e, 0x34, 0x1f, 0x1d, 0x3c, 0x1d, 0x1f, 0x3c, 0x1c, 0x32, 0x36, 0x1f, 0x1b, 0x36, 0x1a, 0x1b, 0x12, 0x1d, 0x34, 0x36, 0x1b, 0x3c, 0x1c, 0x1f, 0x3c, 0x34, 0x1f, 0x1e, 0x16, 0x36, 0x32, 0x14, 0x34, 0x1f, 0x1a, 0x1d, 0x14, 0x14, 0x1e, 0x16, 0x1c, 0x3c, 0x1d, 0x1f, 0x1b, 0x1a, 0x32, 0x36, 0x12, 0x1b, 0x12, 0x32, 0x1c, 0x12, 0x32, 0x1e, 0x34, 0x14, 0x12, 0x34, 0x1a, 0x16, 0x1c, 0x16, 0x32, 0x32, 0x1b, 0x36, 0x14, 0x1c, 0x12, 0x1d, 0x1a, 0x34, 0x3c, 0x1f, 0x1e, 0x1d, 0x3c, 0x1f, 0x1b, 0x36, 0x1f, 0x16, 0x1a, 0x1e, 0x32, 0x1c, 0x16, 0x1d, 0x36, 0x3c, 0x1e, 0x34, 0x1b, 0x1f, 0x36, 0x1d]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x131313121212, 0x171717121212, 0x333333121212]
def goalM : Nat := goal_672 &&& dom_672
def NN : Nat → Nat
  | 5 => 99
  | 6 => 108
  | 7 => 12
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xac2ae0b1a64a1161a2cff6009d068f3f9566d4f593d3ddfe9117bc2c902c43778d7d5ba88705655782a6cec2828e2ab480c217df80616e2c7fe3314e7e4a077a7cb91ada76c7f832712aa9a970e55f59703f30f46eb476906ded4d466c2874556bb94cd767d541d8654f09935ff61ecb5e7ddbe55e544ff75911e42055318f4f54f9654651a97e1d4beabe4e4844b0d34561f7104255b2bd40d208e83c7bf68a39fc4d6d3742c2e736d6dc26330433402f5c98b92b0c306e2601cd44250d946c2268a03a21ca3a94207c1bd21e280ddb1d32ce3f16aa0701153f5840119ebca61066b9890f93d5a10f7b40d40cf9cb8306be66980393e62002616cf4002ef68a
  | 5, 1 => 0xf69d5ad6f497ce1eeea565d0edf8f1a1ed8b4401e49e06f0e18607ffdf9016fedf20ef80dd359fb4dd2d9dd2dba5f89bd8831ba5d67ed2c7d4dbf611d4808cacd1fa5467d0517d21ceb13d66ce98a899ccec6475cc7d3cf7c7da7110c1a4b01ac10df4edbf3be6e4bc96c028b8bd0439b5bd5566b0d826efb087e166b068ff71b0236c13aecfe581aeab9616
  | 6, 0 => 0x914cc1479117bc2c908facb18a3a3d1a8a080a55874c2a8f80c217df7e5f61e17d37ae727c0eaab879e498cd77b370e776ed00ca712aa9a96eb476906e2498e86dc8fddb6dbb9f9f6cec6a126c927be06b2e679165e97d9f5f2ad0715eff313d5e5da1415bf0da0d5a3e579c57d38e064e7fbe634c5b7eb44364adb93d676f3f3c31799b3c05da673bc714633b94e19e38cf7c6038a2b9833380675d3088d1273072e0623048116e3047412e2f5c98b92bf7a92328689132267eb4f725063d8f211c777620dcb4d420137b791ff26d211f3ee0801f1386901812ece510b7a7ba108710871066b9890b58c9970ae9a21909d00bc909893a770691a274047f5ed5
  | 6, 1 => 0xfe13f531fc308af3f70f9de6f6d4a893ebc32dc8eb978e94e9e2f946e37514afe1ffb7abe18607ffdf235201dcd29ad8da0bdffad5c76ec6cfb92669cf84214ece98a899ce852c11cbf76eafcbd61b45cbaa7c11c7bb2987c7a4a112c5eb93ebc4c39184bf4f8b59be7af060bab05b61b96d006eb163fdb0af970ecbad165966ac90fe0aac2a20c5a8fe17d9a814e856a7b78e8fa508af8da3bb6eb5a02bb2319d5005119cddefa399e657a0939df471
  | 7, 0 => 0xf7c02148cf84214ec8a6a23cc5af0a39a900610b8af3830a8ac7e3d66eb4769066d4f6545f4919f63c805a533048116e
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0xb1f5ce0d75b9f4c95ddf6da5d6e9174c15df1a974d77a973835b9f5d30977b9d4c65ddf4c90d787d738357d3243056c7d34495cae7dc5d6e5ce1815cee7d739776974c65
  | 5, 1 => 0xbac4c9196ca974d15df15d31977b9f5cb5dd73860d6eb1f3895c2c7d7456e7dd4c157da6574d6e7d73805deea8e296e7d74c55b9f5ce055f6974c15bab7174d777d74c45
  | 5, 2 => 0xb9f6574d717d74c15ddf5ce0d6c89f5d357d73830577b9f6135e2e7d32577b5f4c95bee7d3256e7174c65dee38919779174c35ba87d7396eb215d35b9f5d31d6e7dc5ce5
  | 5, 3 => 0xba15d30577a954d15b932460577baa58e5c9f5d3016e7d32455dee7ce256e7ce2415de67d7396eb2a5ce5baa5934975b9f5ce5bac7d3256c5d34465dee91325777dd4c35
  | 5, 4 => 0xb9f4c90577b5f5ce5bee7d739777d74c85b1f4c90d77ba05ce57d74d1156db1f5d35dee9de4d6eb173865deda974d77cae7dd5beea974d77ba75ce5e1f4c90d5f5d30c15
  | 5, 5 => 0xde15d30d777da5ce5dd32460d6eb1f5ce5ded5d3196fb974c65b1f6974d77ba95ce5deea953977c5f4c95b9f4c9016ea9738157dc5d30d777ce2435bac9174d78b9f5ce5
  | 5, 6 => 0x377d75135b9f5ce156eb1f7535
  | 6, 0 => 0xdee7d738a6dee7d73896ef7b9f5ce602eb1f5d35dee7d73836037ba45d35bac95f5d36df2b974c66bac7d74c960377d32435037b5f5d3502fb9f5d35dee7d34496ddf7974c36ddf5d34836037b973865
  | 6, 1 => 0xbac7d74ce6e6eb1f5d36df2b9f7976cae7d74c16df2b9f5d26ddf5d33c36dee5d32466deeb1f4c96deea974ce6037b9f5ce5e77baa5d3602e7d738150377da5d35dee95f5ce6dee7d34896eb7b9f5ce6
  | 6, 2 => 0x2e7d74c15dee89f5d36b9f5d64d26dee8df5d36deea974d26ba57d74c16dee5d33866e77b974c66b9f5d32416dec7d74d16bac7d74d16df6b9f5ce6deea974d16e77b9f5ce6dee7dc5d36037b9f7535
  | 6, 3 => 0xdeeb1f5ce6037b9f3895ddf5d54d16dee7de5ce6b9f5d33816dee7d758e602eb1f4c95dee7d32416dee5d34466f37b9f4c96bac7de5d36037c5f5d35bac7d74d260377d73835dee7d74d06dee7d738d6
  | 6, 4 => 0xdeeb5f5d36df4b9f5ce60377d74c35037ba15d35dee7d74cd602c7d74d15bac7d74cf6b9f5d34416de57d74c36dee7d738c6037b932465ddf5d32436df2b9f4c96dee7974c66dee5d3486602e7dc5d35
  | 6, 5 => 0xdee7da5d36037baa5ce5deeb1f5d36037b9f4c9502e7d32415dee7de5536dee5d33c66ddf5d33836e777d74c36b9f7974c16dee95f4c96dee7d754e6b9f5d34816ef7b9f4c96dee7d32436defb9f5d36
  | 6, 6 => 0xdf2b9f5ce6deea9f5ce6df6b9f4c96b9f5d33c16dee7d33896e77b9f4c96ddf5d34436dee7d74cc6df2baa5d3602eb1f5ce5dee7d73816f37b9f5ce6
  | 7, 0 => 0xdee7d74cf6037b9f4c95dee7de5d36dee7d74d26dee7d74d16dee7d74ce6e77b9f5d36037b9f5d35dee95f5d36dee7d74c96df2b9f5d36037b9f5ce5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x888800008888000055550000555500005555000000000000550000005500000054540000545400004444000044440000333300003333000011ff000011ff000011110000ffff00000f0f00000f0f000000ff0000ffff000000ff000055ff000000ff000000ff000000550000ffff000000000000ffff000000000000ff000000
  | 1 => 0xf0f00000f0f00000eeee0000eeee0000eeee0000cccc0000eeee000000000000eeaa0000eeaa0000ee000000ee000000ee00000000000000eccc0000eccc0000cccc0000cccc0000cccc000000000000cc000000cc000000aaff000000ff0000aaaa0000aaaa0000aaaa000000000000aa000000aa000000a0000000a0000000
  | 2 => 0xffaa000000000000ff000000ff000000ff000000aa000000ff00000000000000fefe0000f0f00000fcfc0000fcfc0000fcfc0000f0f00000fcfc000000000000fcf00000fcf00000fc000000fc000000fafa0000fafa0000fafa0000f0f00000fafa000000000000fa000000fa000000f8f80000f8f80000f4f40000f4f40000
  | 3 => 0xffff0000ff000000ffff0000f0f00000ffff0000cccc0000ffff0000aaaa0000ffff000000ff0000ffff000000000000fff00000fff00000fff0000000000000ffcc0000ffcc0000ffcc000000000000ffaa0000ffaa0000ffaa0000ff000000ffaa0000aaaa0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x18001774b30272112260010005a90140c46de08a44f401c01c03decf1a147ca04440008a44e401801c0390401a144880c020208a44f001401c03c2841a1418200000008a44800100140280001a1400000000008a44800100140280001a14000fe7ffe801087d8ceec99d7effe042febfdfefe144b87756d7eafd5fffe521fde5ffefe1400076d6d369157fffa120fff8ff7fe40011fdabf70d67ffef890d7fbfbfefe144b817d6d7e3fc7fffe521f7ff9fefe144b81756d7e2fc5fffe521f5ef1fcfc144b8075697e2fc1d7be521e5c5bfefe1400016d6d361147fffa120f7f5bbafe1400012d65361146fbfa120b770a020200000108040010062840000123
  | 1 => 0x700801bffee025408f298001076f2804f3b921fffff8bff3ff7fea130ffff835a18101fffff8b7b3db6ea81005fff014a00101ebfff89292c96ea80005edf000f3b921fffff8bff3ff7fea130ffff835020101ebb4788a9281502a0001ade021000101ebb47882928140280001ade000018001ffff7827319366281001fff0140180017fef7827311366281001fbd0140000016bef7802100166280001e9d0000000016ba47802100140280001a9c000f1fdfdf75bb0f7ebfe2fc1d7be5ebe5cf3b921f75bb0bfe3fe3fc2130e5eb835a00101e35bb09282c82e8000044cb000020101e310308a8280100200000ca021000001a31020000080000000000c2000
  | 2 => 0xa40101ebfffe9292c9eeb80005edf0800e0303ebb47f8a9681d03e2841ade1a3060101ebb47e8a9281d03a0001ade0a1040101ebb47e829281c0380001ade080f00901fffff8b7d2cf6fa80107eff804718801fffff827719f6fa81107fff814700801fffff827508f6fa80107eff804200001ebfff80210896ea80005edf000700801fffef827508f69a80107efe804000001ebb47802108140280001ade000f3b921fffff0bfe3ff3fc2130f7fb835f00901fffff0b7c2cf2f8001076fb804a00101ebfff09282c92e8000056db000020101ebb4708a8281100200012da021718801fffff027619f2f8011077fb814700801bffee825508f69a80107ef6804
  | 3 => 0xae4703ebffffda9ec9febf2c45edf5abf44d01fffffef7dacfefb90507effc8ca5c501fffffef7bbdbeeb91405fff49cf7fd21fffffefffbfffffb170ffffcbdf5fdfdfffffef7fbffeff9d7bffffedca44501ebfffed29ac9eeb90405edf4887e0b03fffeffafd68ff9be2947efe9a7240101ebfefe829289e8b80005ede0800f8303ffff7fafb793f63e3841fff1b7040101ebff7e829281e6380001edf080ffbb23ffffffbff7fffffe3b4ffff9b7ae0303ebffff9a96c9febe2845edf1a3f7b921fffffebff3fffffa130ffff8b5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x300162010000860081242611080880154f7e95deffff78fd7edb59e4f7f757ca4b109182c252308058cb09a485645488062c1548142408d102581064618501824f7e95deffff78fd7edb59e4f7f757ca455e8452ed3b78311e02598070f356028aa019ac12c401ce60d9806e870429e84b72919efbdf70ec7cdb49e4977657c8beef7ffd3fedcfffe7fdf67fff9fabff10144051c51bdc01100474802890d613fdffeeffffffff7fffb7ffdbfefbff7f4d7e84deffff787d7e9359c0f6f3574a49528096ebdb702c7c83498096725648fdffeeffffffff7fffb7ffdbfefbff7fb4ef6e7d3dadcf7fa734f65b7a9bab77b4ad6e6914248f538334b65b6889a937
  | 1 => 0xefebbfae3ae423feeffb8b7fd76f29ecf5dfee73ed3bff339f26ff9b78fbfe37755fe653ed3bfe319f267f9178fbd61741108002c01230001802098000605400b48d6e6104208f138324b61b6889a837b48d6e6104208f138324b61b6889a83700000000000000000000000000000000f5dfee73ed3bff339f26ff9b78fbfe37755fe653ed3bfe319f267f9178fbd61741108002c01230001802098000605400340d664104208e11832436116889801749528096ebdb702c7c83498096725648b0816a21000087028124a61b0808a83500000000000000000000000000000000b0816a21000087028124a61b0808a835a0812a20000003028120821b00082824
  | 2 => 0x2001100000000800048002401040080b6ad7f6914248fd3837cb67f698da9b7b2817b2100008782816ca63f090ca8b502001100000000800048002401040080effbbfaefaf633fefffb8bffd76f7decffffffffffffffffffffffffffffffffeffbbfaefaf633fefffb8bffd76f7dec4b109182c252308058cb09a485645488ffefffef3ee4afffefffbf7fffefa9ffb6ad7f6914248fd3837cb67f698da9b7ffebffaf3ae4a7feefffaf7fdf6fa9fdefebbfae3ae423feeffb8b7fd76f29ec4b0091820240208048cb092485640088b6a97f29102487d2837ca67f490da9b5ffebffaf3ae4a7feefffaf7fdf6fa9fdefffbffeffff7bfffffbdbfff7ff7fee
  | 3 => 0xffbdffebd676bfd3dbffbfffededfdbfeffbbfaefaf633fefffb8bffd76f7dec7f5ff7d3ef7bfeb1dfef7fb5fdffd69ffb91fba3c252b782d9efafbf8d6cfcbd4b529196ebdb70ac7ccb49a4977656c84b109182c252308058cb09a485645488ffefffef3ee4afffefffbf7fffefa9ff4b0091820240208048cb092485640088f7ffff7bfd3ffff39f7effff79ffffb743109102c0123080184a09a401645480b6ad7f6914248fd3837cb67f698da9b7b6ad7f6914248fd3837cb67f698da9b7b2817b2100008782816ca63f090ca8b5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x9103091020610606103041030210602103021020000700006000050000400003000020000100000
  | 1 => 0xd01068c1038c1028c10049106121060e1060e1030e1020a1060a1030a102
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 61 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 29 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 61 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 61 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 61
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
  | 4 => 14
  | 5 => 103
  | 6 => 147
  | 7 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf2f00464ea3af15cdd94d5c0b4685e75a958592192737f8a6ecc48d06aebf3ff4fb6b21d41b20dd340c6951e363680821c78cb480345a8b1
  | 5, 0 => 0x8cc753e18bf9e3898abf963b83ce5c3282fda8dc781b45f777b370e777438c6a75af280975434148741805f17273d12c6eb476906ea9f4446dc8fddb6dbdbba36c40439c681b2a006338e93f6250ed2060d5055c5bea9f4f591f1269572b119c55166c23518179134e003ac34bcc3a54494e921948f1854b42ebc3f742004b4241b20dd34163eace3d676f3f39470bc5391d51c936971984363481ad32fcb9003048116e2bf7a923264175372500fba91ff26d211f43d93c1f439f271f1386901c0279a717cd3a121433d3e813e89c7013485b3312cc2de5115941e70de604240b7098de0b58c9970ae9a2190a6d50e2095ff4ac047f5ed503fd393d01184f63
  | 5, 1 => 0xfefb0a1dfb1af491f46d9f2ff429ba88efc644aaedf6d1ebedc40e2beb8f40f9e970d2ede37bca9ee2e6cc97e0a7216edd961485dd758e37d5c76ec6d564d6efd177067bcfc1754ecf84214ec571ca79bae23f88b5e616e1b28ca3f8b2083dc5af970ecbac2a20c5aaaca8bea9c13009a9585921a3bb6eb59ff4a1ca9d47968d9d38fb20972155bd96f871cd939df4719149103b8f9efd7d8dfa7ff2
  | 6, 0 => 0x66d4f6546527a3cb6372a2b16244e089619477a15fd9d3785f88dc985f4919f65eb394915e7fe09b5dab45a2588fcc065744af7f50a00d904cbcd1494b863f7049dcfe0047ee5452457ca2bd447022ba42ec513542ebc3f740b93fa03c805a533b0c43bb3af6ace63a9cf0153a71a16637e62e4e36e1d7643622041e3405431431fbbe3731c067973191370f31400d72303744322d9fd5b52ae87b0229764cfa276c36dd26883a6f25c7a7be21ffba0a216d6e5620dc8a531d8fb7231c20d3321b3efffa18d8b9ed18d84a5d187423561433d3e811d03f7e111ef31610a1c8870d19da4e0c5453ac04ca231904c8774e0457f90d024cda7e017535cb00c4cce3
  | 6, 1 => 0xde6106ecdd2ee2f1da6c54cbd8b585dcd3b66e3dd37f7593d2fa459fd115c4ebceae0490cd2c67e7ca248ae2c8b80df7c8a6a23cc65be7abc5b88fb1c5af0a39c4424d6fc25867c1c1ed544cc0a97e36b953bc26b557db93afd21dc9aef8b82ead8c7c07ad673dadaaaca8bea900610ba899d0fca6a44f08a53bb6d8a53412daa188ea5e9d3f7ea09b6c9ad39a0f3b66967dadc2963ff328954fc02a946202e88e3a0c948af3830a8ac7e3d689dc6b218742a517871705e385e9d4cf7ff0467f7d62f28e7cab2ba67b8eab8b7943ce14760e1a3975037ea67491372671f5901270461a2d6eb476906ea2960c6e25ff946c7db2be6a93fbe96954e02468bc2439
  | 6, 2 => 0xfd4ee1a0fb9edd37f7c02148f74d5880f706db58f0367746efd062d2edbe50e4ed90201debe57138ea660528e7648701e71ea994e510b42ae3a81bfae3a077fce2b98c66e0bff13de007ffcd
  | 7, 0 => 0x5fd9d378
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x330808599a3229b9c8
  | 5, 0 => 0x112310900038665302d8408222e440838a52d25411c001204850b23d8a00c0ae59a42149ca72a504
  | 5, 1 => 0x342d0848808a2062681084dc82186570c989881e30810727
  | 6, 0 => 0x1844160c2128ca1008431888c10c65194612900200c6320922384a2488e52800111c01490410a423
  | 6, 1 => 0x11405111ec00980108201240c00c2011040200096044010c40580e701c4128821008621986238061
  | 6, 2 => 0xc2010402288801800018027
  | 7, 0 => 0x3
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 20 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_156 roots_156 5 s ws hint
  | 1 => checkCutEntry dom_393 roots_393 5 s ws hint
  | 2 => checkCutEntry dom_506 roots_506 5 s ws hint
  | 3 => checkCutEntry dom_553 roots_553 6 s ws hint
  | 4 => checkCutEntry dom_599 roots_599 5 s ws hint
  | 5 => checkCutEntry dom_646 roots_646 5 s ws hint
  | 6 => checkCutEntry dom_665 roots_665 7 s ws hint
  | 7 => checkCutEntry dom_671 roots_671 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_672 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_156 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_393 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_506 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_553 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_599 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_646 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_665 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_671 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_672 goalM u ys) : RunD dom_672 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_672 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 99 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 99 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96)))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 108 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 108 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 0 = true)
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
def RootG (s : Nat) := ((roots_672.map (· &&& dom_672)).sublists.all
  (rootCheck dom_672 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_672 roots_672 goal_672 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_672

theorem low_672 : Lower dom_672 roots_672 goal_672 8 := S_672.noCircuit

def dom_678 : Nat := 0xffffffff00000000
def goal_678 : Nat := 0x1054fc5400000000
def roots_678 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_678 : Lower dom_678 roots_678 goal_678 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000, 32, 36)] (by decide +kernel) (by decide +kernel) low_564

def dom_679 : Nat := 0xffffffff00000000
def goal_679 : Nat := 0x1054fc5400000000
def roots_679 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_679
def pairsG : List (Nat × Nat) := [(40, 44), (48, 52), (41, 43), (32, 34), (37, 45), (40, 42), (56, 60), (35, 43), (39, 47), (32, 36), (41, 45), (48, 50), (51, 50), (58, 50), (61, 60), (58, 42), (61, 45), (37, 36), (62, 54), (35, 34), (55, 54), (59, 43), (62, 46), (39, 38), (63, 47), (62, 60), (53, 52), (37, 47), (32, 44), (35, 47), (40, 43), (33, 43), (32, 52), (41, 47), (40, 60), (48, 60), (32, 38), (32, 42), (32, 50), (48, 54), (40, 45), (40, 46), (33, 45), (58, 54), (56, 44), (37, 38), (61, 47), (35, 50), (39, 43), (51, 54), (53, 60), (58, 46), (41, 44), (48, 34), (40, 34), (35, 38), (59, 47), (58, 60), (56, 52), (35, 42), (33, 34), (53, 54), (53, 45), (57, 43), (49, 52), (39, 46), (56, 42), (58, 43), (41, 42), (37, 44), (57, 60), (39, 45), (51, 43), (39, 54), (49, 50), (48, 36), (40, 36), (55, 47), (57, 45), (56, 50), (37, 52), (62, 47), (33, 36), (59, 50), (62, 52), (39, 34), (63, 43), (55, 52), (62, 44), (53, 36), (59, 42), (55, 50), (58, 34), (63, 46), (62, 50), (63, 45), (63, 54), (61, 44), (39, 36), (51, 34), (62, 42), (55, 38), (62, 38), (61, 52), (63, 60), (32, 43), (33, 47), (40, 47), (32, 60), (32, 46), (32, 45), (32, 54), (35, 46), (48, 44), (53, 47), (37, 60), (33, 44), (35, 45), (35, 54), (37, 46), (40, 52), (51, 47), (56, 43), (33, 52), (58, 47), (49, 43), (37, 54), (33, 38)]
def r1sG : List Nat := [0x28, 0x30, 0x29, 0x20, 0x25, 0x28, 0x38, 0x23, 0x27, 0x20, 0x29, 0x30, 0x33, 0x3a, 0x3d, 0x3a, 0x3d, 0x25, 0x3e, 0x23, 0x37, 0x3b, 0x3e, 0x27, 0x3f, 0x3e, 0x35, 0x25, 0x20, 0x23, 0x28, 0x21, 0x20, 0x29, 0x28, 0x30, 0x20, 0x20, 0x20, 0x30, 0x28, 0x28, 0x21, 0x3a, 0x38, 0x25, 0x3d, 0x23, 0x27, 0x33, 0x35, 0x3a, 0x29, 0x30, 0x28, 0x23, 0x3b, 0x3a, 0x38, 0x23, 0x21, 0x35, 0x35, 0x39, 0x31, 0x27, 0x38, 0x3a, 0x29, 0x25, 0x39, 0x27, 0x33, 0x27, 0x31, 0x30, 0x28, 0x37, 0x39, 0x38, 0x25, 0x3e, 0x21, 0x3b, 0x3e, 0x27, 0x3f, 0x37, 0x3e, 0x35, 0x3b, 0x37, 0x3a, 0x3f, 0x3e, 0x3f, 0x3f, 0x3d, 0x27, 0x33, 0x3e, 0x37, 0x3e, 0x3d, 0x3f, 0x20, 0x21, 0x28, 0x20, 0x20, 0x20, 0x20, 0x23, 0x30, 0x35, 0x25, 0x21, 0x23, 0x23, 0x25, 0x28, 0x33, 0x38, 0x21, 0x3a, 0x31, 0x25, 0x21]
def r2sG : List Nat := [0x2c, 0x34, 0x2b, 0x22, 0x2d, 0x2a, 0x3c, 0x2b, 0x2f, 0x24, 0x2d, 0x32, 0x32, 0x32, 0x3c, 0x2a, 0x2d, 0x24, 0x36, 0x22, 0x36, 0x2b, 0x2e, 0x26, 0x2f, 0x3c, 0x34, 0x2f, 0x2c, 0x2f, 0x2b, 0x2b, 0x34, 0x2f, 0x3c, 0x3c, 0x26, 0x2a, 0x32, 0x36, 0x2d, 0x2e, 0x2d, 0x36, 0x2c, 0x26, 0x2f, 0x32, 0x2b, 0x36, 0x3c, 0x2e, 0x2c, 0x22, 0x22, 0x26, 0x2f, 0x3c, 0x34, 0x2a, 0x22, 0x36, 0x2d, 0x2b, 0x34, 0x2e, 0x2a, 0x2b, 0x2a, 0x2c, 0x3c, 0x2d, 0x2b, 0x36, 0x32, 0x24, 0x24, 0x2f, 0x2d, 0x32, 0x34, 0x2f, 0x24, 0x32, 0x34, 0x22, 0x2b, 0x34, 0x2c, 0x24, 0x2a, 0x32, 0x22, 0x2e, 0x32, 0x2d, 0x36, 0x2c, 0x24, 0x22, 0x2a, 0x26, 0x26, 0x34, 0x3c, 0x2b, 0x2f, 0x2f, 0x3c, 0x2e, 0x2d, 0x36, 0x2e, 0x2c, 0x2f, 0x3c, 0x2c, 0x2d, 0x36, 0x2e, 0x34, 0x2f, 0x2b, 0x34, 0x2f, 0x2b, 0x36, 0x26]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x232323222222, 0x272727222222, 0x333333222222]
def goalM : Nat := goal_679 &&& dom_679
def NN : Nat → Nat
  | 5 => 81
  | 6 => 93
  | 7 => 11
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbbea86bdb992cf4fb884feedb3acc139b093746eac7884fba4c1e8439cd3678f9abdd8199807f26d9782a5d49679e010965dbef38fa0e0918f4a42428d2b32638c75cfe68c1d62018bf3acfd8888359687586917857495ab84bf332e842bd7828367d455815e8f2a7daba4ca7c0a3da97a402d63791060e477d73ba3772c8d7875e3cf4f7159c42c706bcaa36c1aacec6223c2705bede87d59137ebf55ffded452534d2a4f86a2b84acb768c47b7d6a146ac62aa43759e1640e5765e3d2796843ca095e52ce2a67d2b6ce9a22587b9e71f6b29281e537da91b877b5217ecc75617db22540d9553e50c98d0c70c878383080164d206cdb5ba0495f904015b77c7
  | 5, 1 => 0xfe50c894f0d5ec25ead814c8e75fb94de7282a1ae6aef05ddbed3bd2d8e021e7d1e92ba8d09cdc2bcdc8e12bcc3c9e79ca328ef0c914101cc7dad782c3ea42c0bebc9cab
  | 6, 0 => 0xb82bd7ebb61d8631b433ea05b39fddf2aecd8d79ab9b5445a8e9d731a4c1e843a08b3c129d12e0979679e0109452730992e980a992e831588ec343588b629f54857495ab818400e97b1a95657a4f19fe79f94838772c8d78761ebd16750520717024d30c6f75f0c06e2d32976bb1400569fc827b67358bf15fa50f0a5c575d545bcd42cd5a6d25b85798cfaf4dee19bd4de77d1243bd362041c4e54440f812a93f9f74df3d7fb72e3570f9cc353b4ef3314aba312b3132c326f346c0262c693723ba810b227792ac1f3caa081cf2b0081970cf15169ce0f1133e749e0b2e7dae0a33df0008b692ae087421500854d8be062d6bb703cb1e61023a6f200183c7bc
  | 6, 1 => 0xfe49da5efc1481a9f3f266edecf58e13e97d3298e926ceb8e5bdd701e3217810defc87c6dc13210fdbed3bd2da0d8518d4369f1ad256e860ce519e94cba5b974cb7dc698ca328ef0c8056b1dc673e01ec6708469c5ee96e7c42757a2c08df127bd1595acbcc5ce77bc6fedb1bbea86bdb9c319b6
  | 7, 0 => 0xd4369f1ac5ee96e7c3c729e0be37fa2faa8f4c3ca716f0c171399c1b37e8d8272dbe913515328dd80b87d7e6
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0x85f71a456875534357175510561655446581f715456884d246585d511415f75544f585c5511d617dd54d5851246056891d5515a2174d29687154445a2075545657154405
  | 5, 1 => 0xa20715356171544558a1711256471544158a1715356871a4435a5c4490d5f711243585d54d05617995515a5c54d0d5f7153435a1c617555c5d65515a1c551216871754d5
  | 5, 2 => 0x715343056891c449585c449016985c449585c44915617dc4495715443056881c449571544f156171a441585c54d016885d50d5a6171535617153455a1755119617dc54d5
  | 5, 3 => 0x85c54d05617d53465a24551195c6554435a20551196870d2435a1c4490d628554465711243056685c54d57dc44f25687153435a1c552456896171a58df7153d617dc3495
  | 5, 4 => 0x8a1755456171954d5961719556844918357dc5d5456885c3495a153460d6170d241585c551096885a446585c59545617112415a1d4d13d617d124657d544f196885d4cd5
  | 5, 5 => 0x2154d1815
  | 6, 0 => 0x85c5513c1685f71544e6a217dc5516a2171550d6a2585c55060288512465a21715349685c5514016a2285c5516a2785c54d6aa871544360288553465a216d54466a2171534c6a21711243685c5512416
  | 6, 1 => 0x85f71544d602285c5515a215514066a215512466aa885c4496a217113c96a1c5513836a2175544d6aa885c54d6a2585d55160287175515a217dc4496a1f71544f6a217114096a217dc54d6a2171b4d16
  | 6, 2 => 0x217dc449501f71544f5a1c5513436aa88554466a2171124160217dc54d502891c551585f71b5516a215513c660217dc551502881c5515a217153416a1c55344f685c5513816a217154cd602885d54d5
  | 6, 3 => 0xb2885c54d6ae885c54d60217154415a215513866a2585c54d6a217554506a2171534a6028711243585c551341696171544160287153435a1c6d54436a217175516a217195516028715443502885c6915
  | 6, 4 => 0xa2171544b6aa885d5516a2181c5516a2171b54d60217112415a2585c6d56b2885c449685f715450602885c54d5a2175544f6a217113496a2585c449685f715449685c5544506021715341585c6d54416
  | 6, 5 => 0xa1c5513c36a2171544c6a217153436a215513466a258554466aa17dc5516a1c5514036021719551585f71544f6a1c551243602885c3495a2171534b602885c4495
  | 7, 0 => 0x2885c449502885c54d5a2171b551602885c5515a2171544d6a2585c5516a2171544e6aa885c5516a2171544f6a217154506a217154496
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00aa000000000088888888000000005555555500000000555500000000000055005500000000004444444400000000333333330000000011ff11ff000000001111ffff000000000f0f0f0f0000000000ffffff0000000000ff55ff0000000000ff00ff000000000055ffff000000000000ffff000000000000ff0000000000
  | 1 => 0xff00000000000000fefef0f000000000fcfcfcfc00000000f0f0f0f000000000eeeeeeee00000000eeeecccc00000000eeee000000000000eeaaeeaa00000000ee00ee0000000000ee00000000000000cccccccc00000000cccc000000000000cc00cc0000000000aaff00ff00000000aaaaaaaa00000000aaaa000000000000
  | 2 => 0xffffff0000000000ffffcccc00000000ffffaaaa00000000ffff00ff00000000ffff000000000000ffccffcc00000000ffcc000000000000ffaaffaa00000000ffaaff0000000000ffaaaaaa00000000ffaa000000000000ff00ff0000000000ff00aa0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x183a448405081104002012144040261012dace823820983800021b811801502fa505112980c06681bfd5244aa6b140200505112880c062818880244a842150008505112900c06481b044244a0611000005051120008020808000244a000ed9efe820205dc75f47477ffdc034e7feffffe2c0aa5bfa77ce7b7fdfc9a1bfbcdfbfe0400259ab61cf1b7fff88a0fffbf73fe08140cdd5d9ffa9ffff028beefebfffe2c0aa53fb378f7a7fffc9a1fbfebfffe2c0aa53fa378e7a7fdfc9a1bbbeafff62c0aa52fa378a7a4f9bc9a1b9ac9fbfe0400251ab218f1a7fff88a0fbfc9f9fe04002512b218d1a777f88a07bd01000800000010100050030640000425
  | 1 => 0x140001d3f55ac04c870858000365e040728c01fffffb67ebe30f68000ff7f11052ed01fffffb23aa6b8fe8002ffff190408c01f7ebf322a2600560000fd74110fafd05ffffff67fbfb9fec02affff594326501fffffa67cbeb8fc80027fdf180320401fbffda6549e30e48000775f000fafd05ffffff67fbfb9fec02affff594100001d3f55a4058831848020365e404100001d3f55a4048830848000365e0001261017dfdfa238a0b8b880023fcb18012000179fdda2108030a08000374b00010000151f55a0008030808000364a000eafff7afaeed6fe3f9a7e4f9bdbb5b9aeafd05afaeed67f3f997e402adbb5594220401abaec86541e106400005315000
  | 2 => 0x370609fbffdafd5de77e5b8e4775fc67366701fffffaefcfefafd88827fdf9c2feff05ffffffefffffbffc8aaffffdd6fefff7ffffffefefffaffcf9bffffbda360601fbffdaed4de72e58880775f842176109fffdfaf3de8fdbdb0663fdf5e5160001fbfddae14c870a58000375f040fffd0dfffffff7ffffdfff06effff5f5370409fbffdaf55de75e5b064775f465fefd05ffffffe7ffff9ffc02affff5d4360401fbffdae54de70e58000775f040150009d3f55ad05c87585b064365e465140001d3f55ac05c871858020365e444
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x36244e0080426188c1014502e921059436040e000042210881014002e9200184c9dbb1ff7fbd9e773efebafd16defa6b4948918148998641260688cd06147842009b3112250000760a1c122c1240c061c0c1a0797c28861638eaaaf000dcb828093a5186839558e14614150d16034653c95a91ef5bbd9e6136f6b8dd169e7a4bbfbf7ffeb7f779ffdffd773fffebc7ff240002185c68851c98618060c028b8acfff7eeffffffffbffdfbfff3fdffbfbfc9d3a0ff7fbd9e373cfabaf114deba2bc94080ed5abd9e0134e2a8d1049e3a0afff7eeffffffffbffdfbfff3fdffbfbfb6b76e7eb76679bed9f97732f9eb87bd36b76e12a54261bec9195722f96185b5
  | 1 => 0x81100000000400204000c02004040dbfffde7eb9ffee3679effdf3fd77f53ffffffffffffffffffffffffffffffffdbfffde7a3977ae3679e7f9f3fd74753f6e5ee79fc6ae79ef9ebeff2e9fdbdbcf6c5ae797c6aa71eb9ebeaf2e9fcb9ac4040800148088600200288c00014380036a56e10a442619ec9094722e96185b436a56e10a442619ec9094722e96185b400000000000000000000000000000000f6c5ae797c6aa71eb9ebeaf2e9fcb9ac4040800148088600200288c00014380036852e102442211e89094222e96081a4c94080ed5abd9e0134e2a8d1049e3a0a36244e0080426188c1014502e921059400000000000000000000000000000000
  | 2 => 0x7fffff93eddbe7ffef1fdfefff75fdf7ffcdbff97cfba75fbfefeaffeffcf9ee7f6cdf81c8dbe7c9e707cdcfef357dd6c94891ed5abd9e4136e6a8dd069e7a4a4948918148998641260688cd06147842f6ffff7bfd6ae7fefbfffffefbfdfdfd4048910148088640220688cc0214784036bf7f12a54261fecb1d572efb61c5f536bf7f12a54261fecb1d572efb61c5f5362c5f00804261c8c305450eeb2145d400081100000000400204000c0200404036bf7f12a54261fecb1d572efb61c5f5362c5f00804261c8c305450eeb2145d4
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1841000061030001441000041030000841c00021040000840c00021020000001c00000060000001400000040000000c0000002000000040000000
  | 1 => 0x23040c008c1020023040000491070004841c000e10700038410000e10300038408000a10700028410000a103000284080009103000244080006107
  | 2 => 0xd001481240052040034041c008c104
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
  | 4 => 14
  | 5 => 106
  | 6 => 149
  | 7 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8760332a5c3f04ba28d2bb79ffd03ff9c3f24259488876d8a84774376f2aff549efa269467746ee45c67dfe423905b12b542c1a12c44eda
  | 5, 0 => 0x9c2fb73f96234de89544caf09488876d93193c0c90049ac68ec343588d9a7f9a8b629f548a8d27cb893a9da1873516ca8667d2ab862e89d883ce6a27818400e97f5277677dd559ce798a3e7d779bdaaf761ebd1675f508127256023f6f75f0c06e2d32976c7b35e16a97ad136979befa6445d4e96429226d609b555d5c575d545a6d25b854a0c09c4b6f9eb74a9cb0724314d9d4423905b1400139e93ed52e3c3b2aaeb03570f9cc322494192af86ee12a9d24d72a9554392a6df761298f5356271cf8be252c09c521cb65c11f87dba41ea8afe61bdd5c1818daa757169ce0f115610cf81253e89f0addbe1d0854d8be05deb72d037157b7009e3c06004ac81a
  | 5, 1 => 0xfd1337c5fc7be5d8fa05794af9201cfbf73781e6f69a2bdcf4c54920f36a00aaf2010e4af1ffbef9ef4a784eef31dfdfee838fe2eac138f6e67d40ede3217810e287a6e7e1e5f630dd65ceb7dbfd7523da02c435d8086342d73fd19ad4c2940bd4369f1ad41cae12d129852fcf73630dcdb56cf0cbd9c039c5ee96e7c5509249be37fa2fb5d1d27bb4921d88b433ea05b1dc3297b04c1d35af51ed5ea80d610fa6c80496a6033fb1
  | 6, 0 => 0x6ded173d6a9f658763faa34d60a276b55b0103e75a2ff04d5854e75257ee725254a0c09c51d767954efe62244cb8fbb4455c4e624504c39f45025efc438f5f62434c1c4a425dde343f7793003bdbaae83bd8c2aa3b0168083b00297d37e8d82736e80aa036bcbb6c35752ded31fcd27231a48ecd2f5da9772f061eb42de4c7fd2dbe91352c1681ec2b3ab83b2750450a2627820a237a152322deb781214b86ff20a0e8e51f8422301d6280541ce92a901ba5e9e21a89ccf8198d1d17187c0be716fe9ae1153c135015328dd8137071a30fae1b960d7b70380c41c4c50b87d7e60a62315909857d4508c9694a07a26288048b280d0350b0fc00fff5f6009e3c06
  | 6, 1 => 0xd2ec14a4d124f02bcf7fb46ecd1950bfc9927d75c96e5373c4658e64c3c729e0c2b3d820c2358451be37fa2fbe2bffa8bbaad95dbb4a7542b9810f83b92500eab7e5836ab3f43ca5b393d88ab2771baab23ef9d3b0753b33ae66e979ad4bb647aba3acdaaac07ef2aa8f4c3caa42b67ba716f0c1a7047a4ea6b23ae9a63b682aa2ccb4fda1f09e53a1333a799d5ba4a79cfa0b859c61a0f89c4054e897f35ff79768bc6395a507ef9249d67292281677918de1a391265c4f903cc33f8fa8ebf48f6c02418b01ad9d8a38227889cc150987384106834b10e58160e3c17ca4e05e7a45e98279aa4709790da04878f038d377a239ea73cd701e71399c1b6e49e513
  | 6, 2 => 0xffa63170fe7c3bcdf8500e8ff5860797f4c54920f15e293df08a6485ec3bca35ea23b14ce9a78c85e8b0a7c1e7de108fe406d45fe25d32fddf1cb288dec6a435de5f2465d9c5cecbd834293cd6a887add39743f3
  | 7, 0 => 0x3bd8c2aa048b280d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8d17932225d72117a3793
  | 5, 0 => 0x1d80201f68f00a74308119d28008400622119d1416465ca15c0991421554c27451087624550a015e5ce74510980a581
  | 5, 1 => 0x2883c209839308228505724214328e6428d841e5012422d31cd55b7c250a19e
  | 6, 0 => 0x421803c214110f0ca04e0ca1400050c00860c90050810c600104214208010110000e1800810050822410414810c4083
  | 6, 1 => 0x3000403800820841c40090403400c908508638300614200e1010491030890830810c50cf04a10e044282103100143004
  | 6, 2 => 0xf0031822801430c21840000c008f005
  | 7, 0 => 0x103
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_169 roots_169 5 s ws hint
  | 1 => checkCutEntry dom_404 roots_404 5 s ws hint
  | 2 => checkCutEntry dom_512 roots_512 5 s ws hint
  | 3 => checkCutEntry dom_564 roots_564 6 s ws hint
  | 4 => checkCutEntry dom_610 roots_610 6 s ws hint
  | 5 => checkCutEntry dom_653 roots_653 5 s ws hint
  | 6 => checkCutEntry dom_671 roots_671 5 s ws hint
  | 7 => checkCutEntry dom_678 roots_678 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_679 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_169 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_404 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_512 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_564 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_610 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_653 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_671 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_678 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_679 goalM u ys) : RunD dom_679 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_679 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_72 : ∀ i, 72 ≤ i → i < 93 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 21 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 93 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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
def RootG (s : Nat) := ((roots_679.map (· &&& dom_679)).sublists.all
  (rootCheck dom_679 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_679 roots_679 goal_679 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_679

theorem low_679 : Lower dom_679 roots_679 goal_679 8 := S_679.noCircuit

def dom_680 : Nat := 0xffffffffffffffff
def goal_680 : Nat := 0x1054fc54fc541054
def roots_680 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_680
def pairsG : List (Nat × Nat) := [(25, 27), (40, 44), (14, 30), (24, 26), (23, 31), (15, 31), (48, 52), (19, 27), (8, 12), (11, 27), (41, 43), (10, 42), (0, 2), (25, 29), (32, 34), (37, 45), (40, 42), (16, 20), (14, 46), (56, 60), (13, 45), (15, 47), (35, 43), (11, 43), (39, 47), (24, 28), (0, 4), (32, 36), (13, 29), (16, 18), (41, 45), (48, 50), (10, 26), (21, 29), (51, 50), (61, 29), (14, 12), (58, 50), (59, 27), (62, 30), (3, 2), (23, 22), (13, 12), (61, 60), (10, 2), (63, 31), (19, 18), (58, 42), (61, 45), (5, 4), (37, 36), (62, 54), (7, 6), (35, 34), (55, 54), (59, 43), (62, 46), (58, 26), (39, 38), (63, 47), (62, 60), (14, 6), (21, 20), (53, 52), (0, 18), (0, 36), (10, 46), (17, 27), (37, 47), (9, 45), (9, 27), (16, 22), (11, 47), (32, 44), (8, 26), (8, 44), (10, 27), (16, 26), (7, 31), (24, 30), (35, 47), (40, 43), (14, 31), (0, 6), (3, 27), (9, 29), (16, 52), (21, 31), (33, 43), (0, 20), (13, 31), (32, 52), (17, 29), (41, 47), (9, 43), (40, 60), (48, 60), (0, 34), (32, 38), (10, 30), (24, 29), (5, 45), (8, 42), (10, 43), (19, 31), (0, 12), (7, 47), (11, 31), (24, 60), (32, 42), (32, 50), (8, 28), (14, 47), (16, 28), (3, 43), (16, 50), (48, 54), (40, 45), (25, 31), (13, 47), (40, 46), (24, 27), (5, 29), (33, 45), (58, 54), (56, 26), (32, 4), (56, 44)]
def r1sG : List Nat := [0x19, 0x28, 0xe, 0x18, 0x17, 0xf, 0x30, 0x13, 0x8, 0xb, 0x29, 0xa, 0x0, 0x19, 0x20, 0x25, 0x28, 0x10, 0xe, 0x38, 0xd, 0xf, 0x23, 0xb, 0x27, 0x18, 0x0, 0x20, 0xd, 0x10, 0x29, 0x30, 0xa, 0x15, 0x33, 0x3d, 0xe, 0x3a, 0x3b, 0x3e, 0x3, 0x17, 0xd, 0x3d, 0xa, 0x3f, 0x13, 0x3a, 0x3d, 0x5, 0x25, 0x3e, 0x7, 0x23, 0x37, 0x3b, 0x3e, 0x3a, 0x27, 0x3f, 0x3e, 0xe, 0x15, 0x35, 0x0, 0x0, 0xa, 0x11, 0x25, 0x9, 0x9, 0x10, 0xb, 0x20, 0x8, 0x8, 0xa, 0x10, 0x7, 0x18, 0x23, 0x28, 0xe, 0x0, 0x3, 0x9, 0x10, 0x15, 0x21, 0x0, 0xd, 0x20, 0x11, 0x29, 0x9, 0x28, 0x30, 0x0, 0x20, 0xa, 0x18, 0x5, 0x8, 0xa, 0x13, 0x0, 0x7, 0xb, 0x18, 0x20, 0x20, 0x8, 0xe, 0x10, 0x3, 0x10, 0x30, 0x28, 0x19, 0xd, 0x28, 0x18, 0x5, 0x21, 0x3a, 0x38, 0x20, 0x38]
def r2sG : List Nat := [0x1b, 0x2c, 0x1e, 0x1a, 0x1f, 0x1f, 0x34, 0x1b, 0xc, 0x1b, 0x2b, 0x2a, 0x2, 0x1d, 0x22, 0x2d, 0x2a, 0x14, 0x2e, 0x3c, 0x2d, 0x2f, 0x2b, 0x2b, 0x2f, 0x1c, 0x4, 0x24, 0x1d, 0x12, 0x2d, 0x32, 0x1a, 0x1d, 0x32, 0x1d, 0xc, 0x32, 0x1b, 0x1e, 0x2, 0x16, 0xc, 0x3c, 0x2, 0x1f, 0x12, 0x2a, 0x2d, 0x4, 0x24, 0x36, 0x6, 0x22, 0x36, 0x2b, 0x2e, 0x1a, 0x26, 0x2f, 0x3c, 0x6, 0x14, 0x34, 0x12, 0x24, 0x2e, 0x1b, 0x2f, 0x2d, 0x1b, 0x16, 0x2f, 0x2c, 0x1a, 0x2c, 0x1b, 0x1a, 0x1f, 0x1e, 0x2f, 0x2b, 0x1f, 0x6, 0x1b, 0x1d, 0x34, 0x1f, 0x2b, 0x14, 0x1f, 0x34, 0x1d, 0x2f, 0x2b, 0x3c, 0x3c, 0x22, 0x26, 0x1e, 0x1d, 0x2d, 0x2a, 0x2b, 0x1f, 0xc, 0x2f, 0x1f, 0x3c, 0x2a, 0x32, 0x1c, 0x2f, 0x1c, 0x2b, 0x32, 0x36, 0x2d, 0x1f, 0x2f, 0x2e, 0x1b, 0x1d, 0x2d, 0x36, 0x1a, 0x4, 0x2c]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303020202, 0x70707020202, 0xa0a0a020202]
def goalM : Nat := goal_680 &&& dom_680
def NN : Nat → Nat
  | 6 => 3
  | 7 => 1
  | 8 => 3
  | 9 => 3
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xed2150fa5738c8960efd143c
  | 7, 0 => 0x82771924
  | 8, 0 => 0x67108e523bcc4b8e34bd92e3
  | 9, 0 => 0xb749d50ab03b1c5f19570811
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | 8 => 32
  | 9 => 32
  | 10 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 6, 0 => 0x964310698541068642106
  | 7, 0 => 0x9864106
  | 8, 0 => 0xcba986470b98640609876106
  | 9, 0 => 0xcb986460c987616cba98767
  | 10, 0 => 0xcb98766
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xffffffff00000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa555555555555555533333333333333330f0f0f0f0f0f0f0f00ff00ff00ff00ff0000ffff0000ffff00000000ffffffff
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf9306005a90302109feda8ecc949c442b25a111110c0a088dbc9eaeea20a20d9b0100001000000009bc9a8ec80080040b3e198d8e4269d643b89bcf952bd2f2f0481042004844010fd5f2e9a1134803410050d88001551043ff8f3f501e40ab40cc40d2075b14178ccf76f4e51f0a6b1f33bf2df8a4ebe87330890b1ae0f594eeffaf277ffeaaefbc0070c0afe1bf54bfb7efbdffb7bbfef02a0d165eecb7fcb4c1e67271bd9629bc4764306ad42d0d04da5eeeeef3f5f77243615115df5df2606cf9ffa56fcfdef6012571336b63bbd
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x99bd74e7e9430b369ded8824c9fdcc42365ad9199ef4f4c9d2486aefb20a22fd10185001884000009048082480080040afe7bff9f5b7ff7c1b81acdb53fdafbfddf39f3dbeedcbb6fd5f2e9a5f3ea17633dd6dce659ff5dd2ff8f3e5a1e55ebd0ee50db075b751780881204a51f0a6b1f11af24f8a48ae87f77edfb5ae0f594ecc2292319a600a22d0070c1a5e1aa142220c60c24112344902a0d165a0c15e89501840060a480083e47e5324ac025040c9a526e6610b0b362db795104df5dd0266428b1816bcf4c9621277db360233bd
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x38408000e1000001841c00061060001841400061040001840400021000000001c00000060000001400000040000000c0000002000000040000000
  | 1 => 0x34041400d01040034040c00d01020034040000121080004841c001210500048410001210300048408001210100048400000e10500038410000e103
  | 2 => 0x1203880c480e2021203880048062081201881c48062051200880038122040e0188143802200063408101816201060488101812201060388100114101
  | 3 => 0xd0018817400220016048804480e205
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 13 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 13 0 = true)
def wireS (i : Nat) := if i < 13 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 13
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
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def CN : Nat → Nat
  | 6 => 5
  | 7 => 95
  | 8 => 126
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc9fdb88a898d05a069904ec93bcc4b8e34bd92e3
  | 7, 0 => 0x8e3d634f8d8425078bd6858c8a7a9db8894e9e1a8574e5527c85f1297a5716df789e7b0c6bc2830b69904ec969506ea2689eda766438425e623567bb5f6459b65b8d4f6b5b6d297d5aef23a75ab8a9c856f73cc15359b3fb4e2ff7f0486b9cc546da15bd45bd00e6457b420642f9159c3e2a98cc3bd37f5f3bd23dc4387cf53234b3dda7316e3c872ff39f242dd5e4112c60eef42ae3339f289b697323efb98521677a51202b40b21c0377111ac720e319570811191c8807184e84e3176707ad16c4ecbb1682538b108dfb00101cf3100fb89c5c0f4449ac0e4468b30e41de8b0de050250c302559097f425508359101073325e006d1977a02a6975901dfe0b3
  | 7, 1 => 0xfa9321d7f396896ae4966ad9e3b83e5cdb3dab48d73f0427d1bac628c9f3d846c93615f1c45b15b3c1438dfbbd569d44b7da88b1b749d50ab63e8ff7b5e1844eb5902909b03b1c5fae972db8ae49084eadcd7a96adbb5be8a9536d8da3b74bbe9f67cab99e8fb9389ab8455a9677bd2a95522fc391ecb7d991b813ea
  | 8, 0 => 0x6ee55b736be3cd786a0e5a8069904ec9679e3ab86722ad006438425e62a89ff7611f66576013f4556001d5a755fdc57d53e9ff7850d632f750a840dd4cfebf194c50a0f348be36e945c571634433319843fdcee443cfd0224026c4993fd89f2f3fc0243e3f521ef63cc117773b9517d935e35c6635db239332c96d1e315f0dca2c9d909e28a5bcb427928aca21f40ce01e08fcca1dbf2e791b96e8611ae5543518b98c20167ebc1d14e281d514c25be7147be17a147387c814445611140ddc32126f593f11f546a60de1f81f0db3a33c0d359d660cc8389909d69a71093db68007852a5a07540f0805a02dba0499b2c101c0cf2f00f26ece009cec3f002f4827
  | 8, 1 => 0xffb3f673ff123350fed07470f4b6683ef452118aee18b783eccf062feb6b0ca8eb5bd121eac36ef1e4386609e1f09bdddd44ebefd3f12e28d0bc3a17cd0d9aa2cb5da1a9ca94fea2c92fe007c6457565c58557c3c09467eac08ae272be769f18bbfbc9c3b9046fc8af7aafbbacd99b96ab7128a0a9536d8da8f48ae1a5dd0329a3ac4ce79a7af97c95feb81b9242763791ffdd078d8425078c0b847c8b9a7c8c8b3625d88ac1d328895dd9a184fccbd184013fe783b31a7d824f20f67dd7bdf57c3a52057b7c8fb07a5bb7ea79fc07f676cf8eee76abcfae76518918740279ad739f2b3971e3fb21706ffaba705b213270519bba6fef2b26
  | 9, 0 => 0xf92dd199f61649e1eab44034d43a869fc68acfd0c0a94172c02871debc1d1430ba47a138b158ad0fa4234630a0e187959437159c90600b518ff96af68f8b65ae8302b3d677cbd1826e42438269904ec962a89ff74e31041e44efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360242a74e0196926bf17a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2eb01931
  | 7, 0 => 0xbf1c272adc2167304b8628edbe786d94db673e78688f0ca3b68aae5669a6baa667830ce68e8a68b6322aa61b68c2d9cf
  | 7, 1 => 0xdcedcacb659a6a3098224fc27525866362368329a5cae8
  | 8, 0 => 0x2c76c12883497ce1c77c67132936d96cb75179b4846186d245878a7d01514d458b5d229370829245d35e4d21c22ce182
  | 8, 1 => 0xcb29e6db79b79720821b2127df6c72820112de7472cf79f41f6ca45a21138a20e79139538e7d27c879b3c87dc6de
  | 9, 0 => 0x1051441051070051420031000041410801000c0100000147
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_143 roots_143 9 s ws hint
  | 1 => checkCutEntry dom_170 roots_170 10 s ws hint
  | 2 => checkCutEntry dom_347 roots_347 8 s ws hint
  | 3 => checkCutEntry dom_513 roots_513 8 s ws hint
  | 4 => checkCutEntry dom_516 roots_516 9 s ws hint
  | 5 => checkCutEntry dom_639 roots_639 9 s ws hint
  | 6 => checkCutEntry dom_662 roots_662 7 s ws hint
  | 7 => checkCutEntry dom_672 roots_672 8 s ws hint
  | 8 => checkCutEntry dom_679 roots_679 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_680 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_143 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_170 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_347 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_513 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_516 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_639 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_662 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_672 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_679 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_680 == dom_680) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_680 goalM u ys) : RunD dom_680 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_680 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 3 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 0 = true)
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
def RootG (s : Nat) := ((roots_680.map (· &&& dom_680)).sublists.all
  (rootCheck dom_680 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_680 roots_680 goal_680 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_680

theorem low_680 : Lower dom_680 roots_680 goal_680 11 := S_680.noCircuit

def target (x : Fin 6 → Bool) : Bool := (1176842844591362132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_680.testBit r.val = true →
    roots_680.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_680.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_680, Avail mask256 roots_680 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_680 hfan 0 roots_680 roots_680 rfl hsup0
  set out := (execN C.gates roots_680).getD C.output 0
  have hout : out &&& dom_680 = goal_680 &&& dom_680 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_680.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_680 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_680 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_680).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_680)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_680).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_680 &&& mask256 = dom_680 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_680 = goal_680 &&& dom_680 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_680, hd63, hout]
  have hncT : ¬ IsConst dom_680 goal_680 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_680 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_680 roots_680 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_680, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_680 roots_680 0 roots_680 from rfl) hwsD
  have hL := low_680 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126517__k11_aux

theorem PEqualNP.Outside.V_meta_126517__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1176842844591362132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1176842844591362132 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126517__k11_aux.upper, PEqualNP.Outside.V_meta_126517__k11_aux.lower⟩
