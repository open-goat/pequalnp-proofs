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
namespace PEqualNP.Outside.V_meta_126548__k11_aux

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

def dom_41 : Nat := 0x11111111
def goal_41 : Nat := 0x1110100
def roots_41 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_41
def pairsG : List (Nat × Nat) := [(4, 20), (0, 16), (0, 8), (28, 20), (28, 24), (12, 8), (0, 24), (0, 20), (12, 20), (12, 24), (4, 8), (4, 16), (28, 8), (28, 16), (4, 24), (12, 16)]
def r1sG : List Nat := [0x4, 0x0, 0x0, 0x1c, 0x1c, 0xc, 0x0, 0x0, 0xc, 0xc, 0x4, 0x4, 0x1c, 0x1c, 0x4, 0xc]
def r2sG : List Nat := [0x14, 0x10, 0x8, 0x14, 0x18, 0x8, 0x18, 0x14, 0x14, 0x18, 0x8, 0x10, 0x8, 0x10, 0x18, 0x10]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xc0c0c080808, 0x1c1c1c080808, 0x1c1c1c101010]
def goalM : Nat := goal_41 &&& dom_41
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
  | 0 => 0x3018b338ff3900c6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xebdb56740189fe76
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_45 : Nat := 0x1111111100000000
def goal_45 : Nat := 0x111010000000000
def roots_45 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_45
def pairsG : List (Nat × Nat) := [(32, 40), (32, 48), (36, 52), (60, 56), (44, 40), (60, 52), (32, 52), (32, 56), (44, 56), (36, 40), (44, 52), (36, 48), (60, 40), (60, 48), (36, 56), (44, 48)]
def r1sG : List Nat := [0x20, 0x20, 0x24, 0x3c, 0x2c, 0x3c, 0x20, 0x20, 0x2c, 0x24, 0x2c, 0x24, 0x3c, 0x3c, 0x24, 0x2c]
def r2sG : List Nat := [0x28, 0x30, 0x34, 0x38, 0x28, 0x34, 0x34, 0x38, 0x38, 0x28, 0x34, 0x30, 0x28, 0x30, 0x38, 0x30]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c282828, 0x3c3c3c282828, 0x3c3c3c303030]
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9b772c7241f6f83a
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000000000004400440000000002020202000000000101010100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3028b538ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xedee53990464fb9b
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_45.map (· &&& dom_45)).sublists.all
  (rootCheck dom_45 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_45 roots_45 goal_45 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 4 := S_45.noCircuit

def dom_46 : Nat := 0x1111111111111111
def goal_46 : Nat := 0x111010001110100
def roots_46 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_46
def pairsG : List (Nat × Nat) := [(4, 20), (32, 40), (32, 48), (0, 16), (0, 8), (36, 52), (28, 20), (28, 24), (60, 56), (12, 8), (44, 40), (60, 52), (0, 24), (0, 20), (32, 52), (32, 56), (0, 48), (0, 40), (4, 52), (12, 20), (28, 56), (32, 8), (36, 20), (12, 24), (44, 56), (32, 16), (12, 40), (4, 8), (36, 40), (44, 52), (4, 16), (36, 48), (28, 52), (60, 24), (60, 20), (44, 8), (28, 8), (60, 40), (28, 16), (60, 48), (0, 56), (0, 52), (12, 56), (4, 24), (36, 56), (4, 40), (32, 20), (32, 24), (4, 48), (12, 52), (44, 24), (44, 20), (28, 40), (36, 8), (36, 16), (28, 48), (12, 16), (44, 48), (60, 8), (60, 16), (4, 56), (36, 24), (12, 48), (44, 16)]
def r1sG : List Nat := [0x4, 0x20, 0x20, 0x0, 0x0, 0x24, 0x1c, 0x1c, 0x3c, 0xc, 0x2c, 0x3c, 0x0, 0x0, 0x20, 0x20, 0x0, 0x0, 0x4, 0xc, 0x1c, 0x20, 0x24, 0xc, 0x2c, 0x20, 0xc, 0x4, 0x24, 0x2c, 0x4, 0x24, 0x1c, 0x3c, 0x3c, 0x2c, 0x1c, 0x3c, 0x1c, 0x3c, 0x0, 0x0, 0xc, 0x4, 0x24, 0x4, 0x20, 0x20, 0x4, 0xc, 0x2c, 0x2c, 0x1c, 0x24, 0x24, 0x1c, 0xc, 0x2c, 0x3c, 0x3c, 0x4, 0x24, 0xc, 0x2c]
def r2sG : List Nat := [0x14, 0x28, 0x30, 0x10, 0x8, 0x34, 0x14, 0x18, 0x38, 0x8, 0x28, 0x34, 0x18, 0x14, 0x34, 0x38, 0x30, 0x28, 0x34, 0x14, 0x38, 0x8, 0x14, 0x18, 0x38, 0x10, 0x28, 0x8, 0x28, 0x34, 0x10, 0x30, 0x34, 0x18, 0x14, 0x8, 0x8, 0x28, 0x10, 0x30, 0x38, 0x34, 0x38, 0x18, 0x38, 0x28, 0x14, 0x18, 0x30, 0x34, 0x18, 0x14, 0x28, 0x8, 0x10, 0x30, 0x10, 0x30, 0x8, 0x10, 0x38, 0x18, 0x30, 0x10]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0xc0c0c080808, 0x1c1c1c080808, 0x2c2c2c080808]
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x82889db3
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4444000044440002200220022002200101010101010101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xc9000f7001009c0cf9e04ff25980fc00000c3000223f01e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfbcfdfc7e3ddf9ed3434bd3a1db29792fff5bdfadfb3979e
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
  | 3, 0 => 0x211d1085
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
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

def dom_71 : Nat := 0x4040000040400000
def goal_71 : Nat := 0x4000000000400000
def roots_71 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_71
def pairsG : List (Nat × Nat) := [(54, 62), (30, 62), (30, 22), (54, 22)]
def r1sG : List Nat := [0x36, 0x1e, 0x1e, 0x36]
def r2sG : List Nat := [0x3e, 0x3e, 0x16, 0x16]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1e1e1e161616, 0x363636161616]
def goalM : Nat := goal_71 &&& dom_71
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe5059dc873706c355936a0c4
  | 3, 0 => 0xe5059dc85936a0c43e3c3e8c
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
  | 0 => 0x808000000000000100000001000000000200000002000000000000040400000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_71 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_71 == dom_71) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_71 goalM u ys) : RunD dom_71 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_71 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_71.map (· &&& dom_71)).sublists.all
  (rootCheck dom_71 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_71 roots_71 goal_71 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_71

theorem low_71 : Lower dom_71 roots_71 goal_71 4 := S_71.noCircuit

def dom_72 : Nat := 0x4040404040404040
def goal_72 : Nat := 0x4000400000400000
def roots_72 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_72 : Lower dom_72 roots_72 goal_72 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040000040400000, 6, 22)] (by decide +kernel) (by decide +kernel) low_71

def dom_84 : Nat := 0x440000004400
def goal_84 : Nat := 0x400000000400
def roots_84 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_84
def pairsG : List (Nat × Nat) := [(42, 46), (14, 46), (42, 10), (14, 10)]
def r1sG : List Nat := [0x2a, 0xe, 0x2a, 0xe]
def r2sG : List Nat := [0x2e, 0x2e, 0xa, 0xa]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xe0e0e0a0a0a, 0x2a2a2a0a0a0a]
def goalM : Nat := goal_84 &&& dom_84
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xaaeb0758667631420376a1c8
  | 3, 0 => 0xaaeb0758667631421fcaf54e
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd2e242
  | 3, 0 => 0xd238b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88000000000100000001000020000000200000000004400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_84 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_84 == dom_84) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_84 goalM u ys) : RunD dom_84 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_84 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_84.map (· &&& dom_84)).sublists.all
  (rootCheck dom_84 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_84 roots_84 goal_84 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_84

theorem low_84 : Lower dom_84 roots_84 goal_84 4 := S_84.noCircuit

def dom_161 : Nat := 0x5050000000000000
def goal_161 : Nat := 0x4010000000000000
def roots_161 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_161
def pairsG : List (Nat × Nat) := [(54, 62), (60, 62), (54, 52), (60, 52)]
def r1sG : List Nat := [0x36, 0x3c, 0x36, 0x3c]
def r2sG : List Nat := [0x3e, 0x3e, 0x34, 0x34]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x363636343434, 0x3c3c3c343434]
def goalM : Nat := goal_161 &&& dom_161
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x965cf6c2505d073202212d18
  | 3, 0 => 0x6d789682505d073202212d18
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0x38338882
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa00000000000000101000000000000008080000000000000050000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_161 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_161 == dom_161) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_161 goalM u ys) : RunD dom_161 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_161 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_166 : Nat := 0x5050505000000000
def goal_166 : Nat := 0x4010400000000000
def roots_166 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_166 : Lower dom_166 roots_166 goal_166 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000000000000, 36, 52)] (by decide +kernel) (by decide +kernel) low_161

def dom_179 : Nat := 0x550000005500
def goal_179 : Nat := 0x410000000500
def roots_179 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_179 : Lower dom_179 roots_179 goal_179 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440000004400, 40, 42)] (by decide +kernel) (by decide +kernel) low_84

def dom_183 : Nat := 0x550000000000
def goal_183 : Nat := 0x410000000000
def roots_183 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_183
def pairsG : List (Nat × Nat) := [(42, 46), (44, 46), (44, 40), (42, 40)]
def r1sG : List Nat := [0x2a, 0x2c, 0x2c, 0x2a]
def r2sG : List Nat := [0x2e, 0x2e, 0x28, 0x28]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2a2a2a282828, 0x2c2c2c282828]
def goalM : Nat := goal_183 &&& dom_183
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd488638ea3aab56c9424adeb
  | 3, 0 => 0xa3aab56c9424adeb26eff6df
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe234b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0000000000110000000000088000000000050000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_183 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_183 == dom_183) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_183 goalM u ys) : RunD dom_183 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_183 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_183.map (· &&& dom_183)).sublists.all
  (rootCheck dom_183 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_183 roots_183 goal_183 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_183

theorem low_183 : Lower dom_183 roots_183 goal_183 4 := S_183.noCircuit

def dom_190 : Nat := 0x5500000000000000
def goal_190 : Nat := 0x4100000000000000
def roots_190 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_190
def pairsG : List (Nat × Nat) := [(60, 62), (58, 62), (60, 56), (58, 56)]
def r1sG : List Nat := [0x3c, 0x3a, 0x3c, 0x3a]
def r2sG : List Nat := [0x3e, 0x3e, 0x38, 0x38]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3a3a3a383838, 0x3c3c3c383838]
def goalM : Nat := goal_190 &&& dom_190
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc78da48878c957b34558855e
  | 3, 0 => 0xc78da4884558855e32e50df2
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8242e2
  | 3, 0 => 0x8238b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa00000000000000110000000000000008800000000000000500000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_190 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_190 == dom_190) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_190 goalM u ys) : RunD dom_190 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_190 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_190.map (· &&& dom_190)).sublists.all
  (rootCheck dom_190 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_190 roots_190 goal_190 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_190

theorem low_190 : Lower dom_190 roots_190 goal_190 4 := S_190.noCircuit

def dom_194 : Nat := 0x5500550000000000
def goal_194 : Nat := 0x4100410000000000
def roots_194 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_194
def pairsG : List (Nat × Nat) := [(42, 46), (44, 46), (60, 62), (58, 62), (60, 56), (58, 56), (44, 40), (42, 40), (44, 62), (42, 62), (44, 56), (58, 46), (42, 56), (60, 46), (60, 40), (58, 40)]
def r1sG : List Nat := [0x2a, 0x2c, 0x3c, 0x3a, 0x3c, 0x3a, 0x2c, 0x2a, 0x2c, 0x2a, 0x2c, 0x3a, 0x2a, 0x3c, 0x3c, 0x3a]
def r2sG : List Nat := [0x2e, 0x2e, 0x3e, 0x3e, 0x38, 0x38, 0x28, 0x28, 0x3e, 0x3e, 0x38, 0x2e, 0x38, 0x2e, 0x28, 0x28]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2a2a2a282828, 0x2c2c2c282828, 0x3a3a3a282828]
def goalM : Nat := goal_194 &&& dom_194
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc5f596e0
  | 3, 0 => 0x51065cb41d1cbbee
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
  | 0 => 0xa000a0000000000110011000000000008800880000000000500050000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x65569aa965569aa9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2b0f2b0fd4f0d4f0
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
  | 2, 0 => 0x8574746
  | 3, 0 => 0x4e4c418108574746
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
  | 0 => checkCutEntry dom_183 roots_183 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_194 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_183 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_194 == dom_194) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_194 goalM u ys) : RunD dom_194 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_194 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_194.map (· &&& dom_194)).sublists.all
  (rootCheck dom_194 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_194 roots_194 goal_194 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_194

theorem low_194 : Lower dom_194 roots_194 goal_194 4 := S_194.noCircuit

def dom_202 : Nat := 0x555500000000
def goal_202 : Nat := 0x410000000000
def roots_202 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_202 : Lower dom_202 roots_202 goal_202 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000000000, 32, 40)] (by decide +kernel) (by decide +kernel) low_183

def dom_210 : Nat := 0x5555000000000000
def goal_210 : Nat := 0x4111000000000000
def roots_210 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_210 : Lower dom_210 roots_210 goal_210 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000000000000, 56, 60)] (by decide +kernel) (by decide +kernel) low_161

def dom_217 : Nat := 0x5555555500000000
def goal_217 : Nat := 0x4111410000000000
def roots_217 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_217 : Lower dom_217 roots_217 goal_217 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505000000000, 40, 44)] (by decide +kernel) (by decide +kernel) low_166

def dom_218 : Nat := 0x5555555500000000
def goal_218 : Nat := 0x4111410000000000
def roots_218 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_218
def pairsG : List (Nat × Nat) := [(32, 40), (42, 46), (54, 62), (32, 48), (44, 46), (60, 62), (38, 46), (36, 52), (58, 62), (54, 52), (60, 56), (58, 56), (44, 40), (50, 48), (60, 52), (42, 40), (34, 46), (38, 62), (36, 46), (32, 52), (32, 56), (44, 62), (50, 62), (42, 62), (38, 52), (44, 56), (58, 46), (42, 56), (50, 56), (60, 46), (50, 52), (34, 48), (36, 40), (54, 46), (44, 52), (36, 48), (34, 40), (54, 48), (60, 40), (58, 48), (58, 40), (60, 48), (36, 62), (34, 62), (32, 46), (36, 56), (50, 46), (34, 56), (34, 52), (38, 48), (38, 40), (58, 52), (42, 48), (44, 48), (50, 40), (54, 56), (32, 62), (42, 52), (38, 56), (54, 40)]
def r1sG : List Nat := [0x20, 0x2a, 0x36, 0x20, 0x2c, 0x3c, 0x26, 0x24, 0x3a, 0x36, 0x3c, 0x3a, 0x2c, 0x32, 0x3c, 0x2a, 0x22, 0x26, 0x24, 0x20, 0x20, 0x2c, 0x32, 0x2a, 0x26, 0x2c, 0x3a, 0x2a, 0x32, 0x3c, 0x32, 0x22, 0x24, 0x36, 0x2c, 0x24, 0x22, 0x36, 0x3c, 0x3a, 0x3a, 0x3c, 0x24, 0x22, 0x20, 0x24, 0x32, 0x22, 0x22, 0x26, 0x26, 0x3a, 0x2a, 0x2c, 0x32, 0x36, 0x20, 0x2a, 0x26, 0x36]
def r2sG : List Nat := [0x28, 0x2e, 0x3e, 0x30, 0x2e, 0x3e, 0x2e, 0x34, 0x3e, 0x34, 0x38, 0x38, 0x28, 0x30, 0x34, 0x28, 0x2e, 0x3e, 0x2e, 0x34, 0x38, 0x3e, 0x3e, 0x3e, 0x34, 0x38, 0x2e, 0x38, 0x38, 0x2e, 0x34, 0x30, 0x28, 0x2e, 0x34, 0x30, 0x28, 0x30, 0x28, 0x30, 0x28, 0x30, 0x3e, 0x3e, 0x2e, 0x38, 0x2e, 0x38, 0x34, 0x30, 0x28, 0x34, 0x30, 0x30, 0x28, 0x38, 0x3e, 0x34, 0x38, 0x28]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x2a2a2a282828, 0x2c2c2c282828, 0x3a3a3a282828]
def goalM : Nat := goal_218 &&& dom_218
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 45
  | 5 => 46
  | 6 => 8
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x68700b96
  | 3, 0 => 0xd2e2a7a1c875c938c1c6ca90aea7e109a661d5d15d31bfa249ba4465402cffec
  | 4, 0 => 0xfda38a4df4d3d346eb693ad3e6a0c884e29983cce278b1c4df2680b4d9a8fabdd75b37d8d207e9fcc9477570c7a45badc538d3edc077be69b42ce070aa9f9bf79def7371962aabc7959e82d590dcbf108eb063f7833ef3367b65b337741ea2af731fa7ff6f52b1186c422b3261426df85d3b29404ec98fc44ea5cffc4549f0034082cb1937e6165532ee169e2c39669b29ef91d025c07085234dcdfd163b199c10eddb2610cc513b0cead21a090c874c061ebbe3
  | 5, 0 => 0xf0fdfde7eedae2e2e04eaea7e02aeedfdd8a2369d75b37d8d6cf0ee6d5ca597accb373a2ca615c7bc96b3538c3e3bc9bbdbe857eba567822b4bc5527ad72b743a7c0387fa272fa099ec5bc2a9605479e94622ddb9448bd42906df78d9031bb638ffa1bd58dc419f88c44d5987916a2667825e767775d6e2568e056bb62e87df55f78df0451fcdd4c4ec98fc4474f47f444bff9cd3e85620f3d4dfd3b31c4d00e27d154951b63a22a18c3637713657ca60d409d470acc94df
  | 6, 0 => 0xf5ece138d1624774b9567378ace8c10d8ffa1bd572f55c1f217f3ab80a9bc149
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 14
  | 3 => 24
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x1252
  | 3, 0 => 0x65453acd62404d233039493039073001c92041c93039a93
  | 4, 0 => 0xac1414ad1ca49a8604ab9474b41414ab4a14ccd43404e093acda44ac5414acdea4b4d434b39a149c1a94cb9ab4829014
  | 4, 1 => 0xb4dca4cc1ca4cb9aa4b45a14ab941468c204b4ded49b9484c4ded49c1494acda549c1074ace4b4828204b34614b4da54
  | 4, 2 => 0xa39a049b9404ad1a54aa8614acd454bd1cd49a9034bcdca4acdca4ab9a74b51cd4065ca39bda04
  | 5, 0 => 0x566e6a56705056b3828ca0b4dcd40560a0a02705212b49b46b69c1cd5acdcd62d60d5054159a8695a4e0a5acdcd5ace0d6016b3828eb59b5435
  | 5, 1 => 0xac1ac0a82705010159bda80b4da34ace0d3ada938354199c14959c1ed59c1aa02d60d5854159c14959b5835acda30a82d382901568c2999c1aa5
  | 5, 2 => 0x2b3834cb38356050560d0a02b47352d38342a0acdca404da30266706ad6b4839ab49c1a0505a0d0a56707294199b46959b9aa5
  | 6, 0 => 0xace0d62d6706ad4159b4695a4e0d5056705256706a94159c1a80b4e0d4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa080a0800000000140014000000000022222222000000004400440000000000808080800000000044444444000000008888880000000001111000000000000220022000000000040404040000000002aa82aa8000000005150515000000000a0a0a0a00000000044404440000000002a802a800000000000555500000000
  | 1 => 0x2aaaaa80000000005555504000000000aaaaa000000000015555111000000002aaa8000000000005544554400000000aa00aa0000000001511151100000000282aa82a800000005050505000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xca6026623225674020024422205430edfc9b2ddc3ab4621801800c808902c86002201020244120364d223c54b9020024422205430000024020004420020024422205430020264d222454b0fdffdbbdddfabcf359fd99dcdda98b359d990dcd9a90b1003409001c0089dc7fc3bd15f22cd737bc1d8bbf90db
  | 1 => 0xaf843e67ee0ff36cee43e677627f748e843e676607f34edfcbf2fdc3ef668c843e274406f24effcbf6ffe3ff7623803c42ea0dd32effcbf6ffe3ff76de7fe7ff37f76fdca6266f232656f4
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1005c0224e701761005c0224e701761005c0224e701761005c0224e701761005c0224e70176effa3fddb18fe89effa3fddb18fe896bba2acdb186e88cc4a1511a109c01209000441084280effa3fddb18fe89effa3fddb18fe89cf6a3f99a10bc09effa3fddb18fe8923b02acc1086288844515324059053
  | 1 => 0xfffffffffffffff7bbfeaeffff6ffe7bbfeaeffff6ffe7bbfeaeffff6ffe7bbaeacdbfa6facdc4fd533ef79d77dc4fd533ef79d771005c0224e7017633b5eaee5ef63fe3095c0665ef43f6
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1841400061040001840c00061020001840400021050000841000021030000840800021010000001400000040000000c0000002000000040000000
  | 1 => 0x8d12081520022040e120810008d10500124404004810500120410004810300038414000d10500028414000a1040002840c000a101000244040008103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 2 => 2
  | 3 => 17
  | 4 => 97
  | 5 => 97
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xe5a00e3f5d31bfa2
  | 3, 0 => 0xec87061ee8bf05bfe148ba2acf01331fc7a45badb25de06db187203a9f7659229614c97e76c72cac7150add36467c68459297a90509a7fa34fc39b4729ef91d020020157
  | 4, 0 => 0x9706020a95c74dff94622ddb93ee705f9247deba8ffa1bd587154c688658f229847aa778820ddd697e44f2687cd309477c8df96d7825e76777c7667576c9dbe270ab9f976d4868c16cd600476cb2407f6c342b506b2e19a06a9218bc68e056bb67aa5d2b66c251f4668fac6e647e5a0e62d29bac617df5dd59297a905331a1ca52bde44e51fcdd4c485aecaa474f47f446b4a97445ddc5184384feda3ef7d6263c753f523416e7b830c3e50a2d97211029618cab27d1549527afcaaa25e74cbe2337dbd12309dec1217f3ab8204d69cc203582da1f2541a41d5851d11cd234981c816d750e9be3170aba90150a9bc1490841c8350580e32704adfac10221b73b
  | 4, 1 => 0xfdc74a15fcfdf56ffbe8ff64f9db842ef9552e9df567a85bf481cff3ef35be61ecbfd385ec20ac80e33c0145e148ba2ae04eaea7e02aeedfdf1fff82dbc349ded8d466d7d4f0c435cff8d6facdd13eedcd6b5706c96b3538bae6ab8eb9567378b4d2ece0ae068c58ad72b743ad20b3f0ac284a85a8df11e0a7c0387f9b1e66d197a3dac6
  | 5, 0 => 0xace8c10da5def83ba0b96eb7a06148949f1208129e5b274397aeedc78efb7ecc887703e8883b9f5a852bcf6e814c2cca7da5cb637cd45da07b7a33a87af612ef7761395676cd5b4e72f55c1f72b478fb71ecef2f6e42d1ec6d37795c6bb834fc6af8ccef693980346924dd44677434f36467c2556426df3163c3d438617df5dd5c11e2b05568db7e53d31e96532772cd496a452a487848c3477b60323fdd28913ef7d6263d198b75397012ad3614eb763329bed43286cbbb30664a722a4a883e27850b8d25e74cbe217f3ab81d0d485316b0ee5114f2229d14ab96601459d958118731f50d8ce92f0a9bc1490a8bb1bb08d5bfca08527a310684d880020588e6
  | 5, 1 => 0xff9dd867ff4b6db3fc7debd2fb9b0cf8fb8056acfa54f33ef5ece138f46d9cd8f449dd10efc7b0efebe313d2eb4f3ebde47a086ee12f5a18e04f8183e049572edf0967c9d8d466d7d79fbe61d5ef1610d4ff9a63d23eb555d1624774cd385422ca04acd8c1a253eaba7ece05b9567378b7e52647b6f329e0b150d313ae926736ae068c58
  | 6, 0 => 0xae926736a5def83b72b478fb496a452a487848c3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x33e
  | 3, 0 => 0x1d3e45e267c7c9fbff793e
  | 4, 0 => 0xc0d2d4a858cec9062f236e6824e51adc44639327665c8738975b4623985c688b4c652348916cf921
  | 4, 1 => 0x132510ece68936f35144e372722a4deb22082c8a53
  | 5, 0 => 0x1048108a3120d0108c240a4030900240423040640044008c001904014480890a6185a60188d01061
  | 5, 1 => 0x4685c310042111014380019904484210002648824
  | 6, 0 => 0x108c24
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 4 s ws hint
  | 1 => checkCutEntry dom_166 roots_166 5 s ws hint
  | 2 => checkCutEntry dom_194 roots_194 4 s ws hint
  | 3 => checkCutEntry dom_202 roots_202 5 s ws hint
  | 4 => checkCutEntry dom_210 roots_210 5 s ws hint
  | 5 => checkCutEntry dom_217 roots_217 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_218 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_166 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_194 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_202 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_210 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_217 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_218 goalM u ys) : RunD dom_218 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_218 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 45 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 45 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 46 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 22 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_218.map (· &&& dom_218)).sublists.all
  (rootCheck dom_218 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_218 roots_218 goal_218 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_218

theorem low_218 : Lower dom_218 roots_218 goal_218 7 := S_218.noCircuit

def dom_219 : Nat := 0x5555555555555555
def goal_219 : Nat := 0x4111410005550500
def roots_219 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_219 : Lower dom_219 roots_219 goal_219 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555555500000000, 10, 42)] (by decide +kernel) (by decide +kernel) low_218

def dom_276 : Nat := 0x8080000080800000
def goal_276 : Nat := 0x8000000000800000
def roots_276 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_276
def pairsG : List (Nat × Nat) := [(55, 63), (31, 63), (55, 23), (31, 23)]
def r1sG : List Nat := [0x37, 0x1f, 0x37, 0x1f]
def r2sG : List Nat := [0x3f, 0x3f, 0x17, 0x17]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1f1f1f171717, 0x373737171717]
def goalM : Nat := goal_276 &&& dom_276
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8cbde9cd4f4980af45ca43cf
  | 3, 0 => 0x8cbde9cd4f4980af0ffc96ba
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe234b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080000000000000800000008000000000800000008000000000000080800000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_276 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_276 == dom_276) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_276 goalM u ys) : RunD dom_276 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_276 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_276.map (· &&& dom_276)).sublists.all
  (rootCheck dom_276 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_276 roots_276 goal_276 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_276

theorem low_276 : Lower dom_276 roots_276 goal_276 4 := S_276.noCircuit

def dom_277 : Nat := 0x8080808080808080
def goal_277 : Nat := 0x8000800000800000
def roots_277 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_277 : Lower dom_277 roots_277 goal_277 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080000080800000, 7, 23)] (by decide +kernel) (by decide +kernel) low_276

def dom_280 : Nat := 0x8888888888888888
def goal_280 : Nat := 0x8000800008880800
def roots_280 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_280 : Lower dom_280 roots_280 goal_280 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080, 11, 15)] (by decide +kernel) (by decide +kernel) low_277

def dom_289 : Nat := 0x880000008800
def goal_289 : Nat := 0x800000000800
def roots_289 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_289
def pairsG : List (Nat × Nat) := [(43, 47), (15, 47), (43, 11), (15, 11)]
def r1sG : List Nat := [0x2b, 0xf, 0x2b, 0xf]
def r2sG : List Nat := [0x2f, 0x2f, 0xb, 0xb]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xf0f0f0b0b0b, 0x2b2b2b0b0b0b]
def goalM : Nat := goal_289 &&& dom_289
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x94467d284cf52e17181b5783
  | 3, 0 => 0xdc4dbd3b4cf52e17181b5783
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
  | 0 => 0x880000000000800000008000080000000800000000008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_289 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_289 == dom_289) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_289 goalM u ys) : RunD dom_289 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_289 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_289.map (· &&& dom_289)).sublists.all
  (rootCheck dom_289 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_289 roots_289 goal_289 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_289

theorem low_289 : Lower dom_289 roots_289 goal_289 4 := S_289.noCircuit

def dom_313 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_313 : Nat := 0x822280000aaa0800
def roots_313 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_313 : Lower dom_313 roots_313 goal_313 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 9, 11)] (by decide +kernel) (by decide +kernel) low_280

def dom_368 : Nat := 0xa0a0000000000000
def goal_368 : Nat := 0x8020000000000000
def roots_368 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_368
def pairsG : List (Nat × Nat) := [(61, 63), (55, 63), (55, 53), (61, 53)]
def r1sG : List Nat := [0x3d, 0x37, 0x37, 0x3d]
def r2sG : List Nat := [0x3f, 0x3f, 0x35, 0x35]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x373737353535, 0x3d3d3d353535]
def goalM : Nat := goal_368 &&& dom_368
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xbad1ed8498076ade550d086d
  | 3, 0 => 0x98076ade6056897e550d086d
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
  | 0 => 0xa0000000000000008080000000000000202000000000000000a0000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_368 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_368 == dom_368) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_368 goalM u ys) : RunD dom_368 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_368 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_368.map (· &&& dom_368)).sublists.all
  (rootCheck dom_368 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_368 roots_368 goal_368 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_368

theorem low_368 : Lower dom_368 roots_368 goal_368 4 := S_368.noCircuit

def dom_373 : Nat := 0xa0a0a0a000000000
def goal_373 : Nat := 0x8020800000000000
def roots_373 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_373 : Lower dom_373 roots_373 goal_373 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0000000000000, 37, 53)] (by decide +kernel) (by decide +kernel) low_368

def dom_385 : Nat := 0xaa000000aa00
def goal_385 : Nat := 0x800000000800
def roots_385 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_385 : Lower dom_385 roots_385 goal_385 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x880000008800, 9, 11)] (by decide +kernel) (by decide +kernel) low_289

def dom_396 : Nat := 0xaa00000000000000
def goal_396 : Nat := 0x8200000000000000
def roots_396 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_396
def pairsG : List (Nat × Nat) := [(59, 63), (61, 63), (59, 57), (61, 57)]
def r1sG : List Nat := [0x3b, 0x3d, 0x3b, 0x3d]
def r2sG : List Nat := [0x3f, 0x3f, 0x39, 0x39]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3b3b3b393939, 0x3d3d3d393939]
def goalM : Nat := goal_396 &&& dom_396
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x78f9b6210b7bf47506c25acb
  | 3, 0 => 0x78f9b62116c575860b7bf475
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe2e0c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000000000000000880000000000000022000000000000000a00000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_396 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_396 == dom_396) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_396 goalM u ys) : RunD dom_396 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_396 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_396.map (· &&& dom_396)).sublists.all
  (rootCheck dom_396 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_396 roots_396 goal_396 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_396

theorem low_396 : Lower dom_396 roots_396 goal_396 4 := S_396.noCircuit

def dom_401 : Nat := 0xaa00aa0000000000
def goal_401 : Nat := 0x8200800000000000
def roots_401 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_401 : Lower dom_401 roots_401 goal_401 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00000000000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_396

def dom_421 : Nat := 0xaaaaaaaa00000000
def goal_421 : Nat := 0x8222800000000000
def roots_421 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_421 : Lower dom_421 roots_421 goal_421 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000, 43, 47)] (by decide +kernel) (by decide +kernel) low_373

def dom_472 : Nat := 0x33003300
def goal_472 : Nat := 0x3000100
def roots_472 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_472
def pairsG : List (Nat × Nat) := [(9, 25), (29, 25), (28, 24), (12, 8), (9, 8), (13, 25), (12, 24), (9, 24), (28, 25), (13, 8), (28, 8), (29, 24), (12, 25), (13, 24), (29, 8)]
def r1sG : List Nat := [0x9, 0x1d, 0x1c, 0xc, 0x9, 0xd, 0xc, 0x9, 0x1c, 0xd, 0x1c, 0x1d, 0xc, 0xd, 0x1d]
def r2sG : List Nat := [0x19, 0x19, 0x18, 0x8, 0x8, 0x19, 0x18, 0x18, 0x19, 0x8, 0x8, 0x18, 0x19, 0x18, 0x8]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x90909080808, 0xc0c0c080808, 0xd0d0d080808]
def goalM : Nat := goal_472 &&& dom_472
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa3e95fe9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x33000000c000c0022002200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1341bfb76ab3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe79c0001123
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_472 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_472 goalM u ys) : RunD dom_472 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_472 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_472.map (· &&& dom_472)).sublists.all
  (rootCheck dom_472 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_472 roots_472 goal_472 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_472

theorem low_472 : Lower dom_472 roots_472 goal_472 4 := S_472.noCircuit

def dom_476 : Nat := 0x3300330000000000
def goal_476 : Nat := 0x300010000000000
def roots_476 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_476
def pairsG : List (Nat × Nat) := [(41, 57), (41, 40), (60, 56), (44, 40), (61, 57), (44, 56), (41, 56), (45, 57), (60, 57), (61, 56), (45, 40), (60, 40), (44, 57), (45, 56), (61, 40)]
def r1sG : List Nat := [0x29, 0x29, 0x3c, 0x2c, 0x3d, 0x2c, 0x29, 0x2d, 0x3c, 0x3d, 0x2d, 0x3c, 0x2c, 0x2d, 0x3d]
def r2sG : List Nat := [0x39, 0x28, 0x38, 0x28, 0x39, 0x38, 0x38, 0x39, 0x39, 0x38, 0x28, 0x28, 0x39, 0x38, 0x28]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x292929282828, 0x2c2c2c282828, 0x2d2d2d282828]
def goalM : Nat := goal_476 &&& dom_476
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe580895f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3300000000000000c000c00000000002200220000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x12c53fde66d3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfd40001191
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_476 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_476 goalM u ys) : RunD dom_476 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_476 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_476.map (· &&& dom_476)).sublists.all
  (rootCheck dom_476 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_476 roots_476 goal_476 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_476

theorem low_476 : Lower dom_476 roots_476 goal_476 4 := S_476.noCircuit

def dom_491 : Nat := 0x33333333
def goal_491 : Nat := 0x3330100
def roots_491 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_491 : Lower dom_491 roots_491 goal_491 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 8, 9)] (by decide +kernel) (by decide +kernel) low_41

def dom_492 : Nat := 0x33333333
def goal_492 : Nat := 0x3330100
def roots_492 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_492
def pairsG : List (Nat × Nat) := [(4, 20), (5, 21), (9, 25), (0, 16), (0, 8), (1, 17), (28, 20), (29, 25), (29, 21), (28, 24), (12, 8), (9, 8), (0, 24), (0, 20), (1, 25), (1, 21), (0, 17), (4, 21), (12, 20), (13, 25), (12, 24), (13, 21), (9, 24), (5, 17), (1, 16), (4, 8), (28, 21), (1, 8), (9, 17), (4, 16), (5, 20), (28, 25), (29, 17), (13, 8), (28, 8), (29, 24), (28, 16), (29, 20), (0, 25), (0, 21), (5, 25), (4, 24), (1, 24), (1, 20), (4, 17), (9, 21), (12, 21), (12, 25), (5, 16), (5, 8), (13, 17), (9, 16), (28, 17), (13, 24), (12, 16), (13, 20), (29, 16), (29, 8), (4, 25), (9, 20), (12, 17), (5, 24), (13, 16)]
def r1sG : List Nat := [0x4, 0x5, 0x9, 0x0, 0x0, 0x1, 0x1c, 0x1d, 0x1d, 0x1c, 0xc, 0x9, 0x0, 0x0, 0x1, 0x1, 0x0, 0x4, 0xc, 0xd, 0xc, 0xd, 0x9, 0x5, 0x1, 0x4, 0x1c, 0x1, 0x9, 0x4, 0x5, 0x1c, 0x1d, 0xd, 0x1c, 0x1d, 0x1c, 0x1d, 0x0, 0x0, 0x5, 0x4, 0x1, 0x1, 0x4, 0x9, 0xc, 0xc, 0x5, 0x5, 0xd, 0x9, 0x1c, 0xd, 0xc, 0xd, 0x1d, 0x1d, 0x4, 0x9, 0xc, 0x5, 0xd]
def r2sG : List Nat := [0x14, 0x15, 0x19, 0x10, 0x8, 0x11, 0x14, 0x19, 0x15, 0x18, 0x8, 0x8, 0x18, 0x14, 0x19, 0x15, 0x11, 0x15, 0x14, 0x19, 0x18, 0x15, 0x18, 0x11, 0x10, 0x8, 0x15, 0x8, 0x11, 0x10, 0x14, 0x19, 0x11, 0x8, 0x8, 0x18, 0x10, 0x14, 0x19, 0x15, 0x19, 0x18, 0x18, 0x14, 0x11, 0x15, 0x15, 0x19, 0x10, 0x8, 0x11, 0x10, 0x11, 0x18, 0x10, 0x14, 0x10, 0x8, 0x19, 0x14, 0x11, 0x18, 0x10]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x90909080808, 0xc0c0c080808, 0xd0d0d080808]
def goalM : Nat := goal_492 &&& dom_492
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdae65235ca30864857a08a914ea4f45b
  | 5, 0 => 0x86580566
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xd634fab4ad04d514
  | 5, 0 => 0xd5a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccc888b3330000cc00cc032323232c0c0c0c222222220c0c0c0c0003333
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd77e5a7fbbd197cc0c4000f610000f02dfe701fca3e07e27fffff3ffffecfe7efefa67fcd7c0f87aebcb4ad67a3269840416600ca0fc1e7cefffc27bfffc3f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfbfbfff3ebffe7dff7f7ffe7d7ffcfbd31143a7452c2f4a1c94f9e1d4afe1e71100d140884d42865053c70652af069bbbfcbafddecaf5e020200060a000c10
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf24be5a2dc9a0b92d7564fbb865805667940bfa564a36d5b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x121
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 1 => checkCutEntry dom_472 roots_472 4 s ws hint
  | 2 => checkCutEntry dom_491 roots_491 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_492 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_472 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_491 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_492 goalM u ys) : RunD dom_492 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_492 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) := ((roots_492.map (· &&& dom_492)).sublists.all
  (rootCheck dom_492 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_492 roots_492 goal_492 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_492

theorem low_492 : Lower dom_492 roots_492 goal_492 6 := S_492.noCircuit

def dom_494 : Nat := 0x3333333300000000
def goal_494 : Nat := 0x333010000000000
def roots_494 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_494 : Lower dom_494 roots_494 goal_494 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 40, 41)] (by decide +kernel) (by decide +kernel) low_45

def dom_495 : Nat := 0x3333333300000000
def goal_495 : Nat := 0x333010000000000
def roots_495 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_495
def pairsG : List (Nat × Nat) := [(32, 40), (33, 49), (41, 57), (32, 48), (37, 53), (36, 52), (41, 40), (60, 56), (61, 53), (44, 40), (60, 52), (61, 57), (32, 49), (33, 53), (33, 57), (32, 52), (36, 53), (32, 56), (33, 40), (41, 49), (44, 56), (33, 48), (60, 53), (41, 56), (37, 49), (36, 40), (45, 53), (44, 52), (45, 57), (36, 48), (37, 52), (60, 57), (61, 56), (61, 49), (45, 40), (60, 40), (60, 48), (61, 52), (32, 53), (32, 57), (36, 56), (41, 53), (33, 52), (33, 56), (44, 53), (36, 49), (37, 57), (44, 57), (45, 56), (41, 48), (37, 40), (45, 49), (60, 49), (37, 48), (44, 48), (45, 52), (61, 40), (61, 48), (36, 57), (37, 56), (41, 52), (44, 49), (45, 48)]
def r1sG : List Nat := [0x20, 0x21, 0x29, 0x20, 0x25, 0x24, 0x29, 0x3c, 0x3d, 0x2c, 0x3c, 0x3d, 0x20, 0x21, 0x21, 0x20, 0x24, 0x20, 0x21, 0x29, 0x2c, 0x21, 0x3c, 0x29, 0x25, 0x24, 0x2d, 0x2c, 0x2d, 0x24, 0x25, 0x3c, 0x3d, 0x3d, 0x2d, 0x3c, 0x3c, 0x3d, 0x20, 0x20, 0x24, 0x29, 0x21, 0x21, 0x2c, 0x24, 0x25, 0x2c, 0x2d, 0x29, 0x25, 0x2d, 0x3c, 0x25, 0x2c, 0x2d, 0x3d, 0x3d, 0x24, 0x25, 0x29, 0x2c, 0x2d]
def r2sG : List Nat := [0x28, 0x31, 0x39, 0x30, 0x35, 0x34, 0x28, 0x38, 0x35, 0x28, 0x34, 0x39, 0x31, 0x35, 0x39, 0x34, 0x35, 0x38, 0x28, 0x31, 0x38, 0x30, 0x35, 0x38, 0x31, 0x28, 0x35, 0x34, 0x39, 0x30, 0x34, 0x39, 0x38, 0x31, 0x28, 0x28, 0x30, 0x34, 0x35, 0x39, 0x38, 0x35, 0x34, 0x38, 0x35, 0x31, 0x39, 0x39, 0x38, 0x30, 0x28, 0x31, 0x31, 0x30, 0x30, 0x34, 0x28, 0x30, 0x39, 0x38, 0x34, 0x31, 0x30]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x292929282828, 0x2c2c2c282828, 0x2d2d2d282828]
def goalM : Nat := goal_495 &&& dom_495
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd9246cdeb92afdde51b2e97e0f9a7601
  | 5, 0 => 0x404f3664
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xd514fab4ad04d634
  | 5, 0 => 0xd5a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccc888800000003333000000000000cc00cc0000000003232323200000000c0c0c0c0000000022222222000000000c0c0c0c00000000000333300000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb77e9c7fabd8dbac0c4000ee010036039edc91fce6c07e27fffff3ffffd6ff6dffbe27ffea21f616ebd389d56b1a558801076000577827fcefffc47fbff27f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfdf7ffe7fbf7fb7dfbefffcff7eff6f8682e4c6c94b2562b498f6e2dd49fd3621002cc098834a609063cb0a5525e45b7bff4cfd9df2d678104000c02040241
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
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdaa29e0ed08e5bf5c683172378815db5404f366434576818
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x448
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 4 s ws hint
  | 1 => checkCutEntry dom_476 roots_476 4 s ws hint
  | 2 => checkCutEntry dom_494 roots_494 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_495 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_476 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_494 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_495 goalM u ys) : RunD dom_495 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_495 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
def RootG (s : Nat) := ((roots_495.map (· &&& dom_495)).sublists.all
  (rootCheck dom_495 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_495 roots_495 goal_495 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_495

theorem low_495 : Lower dom_495 roots_495 goal_495 6 := S_495.noCircuit

def dom_496 : Nat := 0x3333333333333333
def goal_496 : Nat := 0x333010003330100
def roots_496 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_496
def pairsG : List (Nat × Nat) := [(4, 20), (32, 40), (33, 49), (5, 21), (41, 57), (32, 48), (9, 25), (0, 16), (37, 53), (0, 8), (36, 52), (1, 17), (28, 20), (29, 25), (41, 40), (29, 21), (28, 24), (60, 56), (61, 53), (12, 8), (44, 40), (60, 52), (61, 57), (9, 8), (32, 49), (33, 53), (33, 57), (5, 53), (0, 24), (0, 20), (32, 52), (1, 25), (36, 53), (32, 56), (9, 57), (0, 48), (1, 21), (0, 17), (4, 21), (0, 40), (4, 52), (1, 49), (12, 20), (13, 25), (33, 40), (28, 56), (41, 49), (32, 8), (36, 20), (12, 24), (44, 56), (29, 57), (33, 17), (13, 21), (29, 53), (9, 24), (33, 48), (5, 17), (41, 25), (32, 16), (60, 53), (1, 16), (41, 56), (37, 49), (12, 40), (4, 8), (36, 40), (45, 53), (44, 52), (45, 57), (28, 21), (37, 21), (1, 8), (9, 17), (4, 16), (36, 48), (5, 20), (37, 52), (28, 52), (28, 25), (60, 57), (9, 40), (61, 56), (60, 24), (60, 20), (41, 8), (29, 17), (13, 8), (61, 49), (45, 40), (44, 8), (28, 8), (60, 40), (61, 21), (29, 24), (61, 25), (28, 16), (60, 48), (29, 20), (61, 52), (32, 53), (32, 57), (0, 56), (0, 25), (0, 52), (0, 21), (1, 57), (4, 53), (1, 53), (0, 49), (5, 25), (12, 56), (5, 52), (13, 57), (4, 24), (36, 56), (32, 17), (41, 53), (1, 24), (33, 21), (13, 53), (1, 20), (33, 52), (33, 25), (9, 56), (5, 49), (33, 56), (4, 40)]
def r1sG : List Nat := [0x4, 0x20, 0x21, 0x5, 0x29, 0x20, 0x9, 0x0, 0x25, 0x0, 0x24, 0x1, 0x1c, 0x1d, 0x29, 0x1d, 0x1c, 0x3c, 0x3d, 0xc, 0x2c, 0x3c, 0x3d, 0x9, 0x20, 0x21, 0x21, 0x5, 0x0, 0x0, 0x20, 0x1, 0x24, 0x20, 0x9, 0x0, 0x1, 0x0, 0x4, 0x0, 0x4, 0x1, 0xc, 0xd, 0x21, 0x1c, 0x29, 0x20, 0x24, 0xc, 0x2c, 0x1d, 0x21, 0xd, 0x1d, 0x9, 0x21, 0x5, 0x29, 0x20, 0x3c, 0x1, 0x29, 0x25, 0xc, 0x4, 0x24, 0x2d, 0x2c, 0x2d, 0x1c, 0x25, 0x1, 0x9, 0x4, 0x24, 0x5, 0x25, 0x1c, 0x1c, 0x3c, 0x9, 0x3d, 0x3c, 0x3c, 0x29, 0x1d, 0xd, 0x3d, 0x2d, 0x2c, 0x1c, 0x3c, 0x3d, 0x1d, 0x3d, 0x1c, 0x3c, 0x1d, 0x3d, 0x20, 0x20, 0x0, 0x0, 0x0, 0x0, 0x1, 0x4, 0x1, 0x0, 0x5, 0xc, 0x5, 0xd, 0x4, 0x24, 0x20, 0x29, 0x1, 0x21, 0xd, 0x1, 0x21, 0x21, 0x9, 0x5, 0x21, 0x4]
def r2sG : List Nat := [0x14, 0x28, 0x31, 0x15, 0x39, 0x30, 0x19, 0x10, 0x35, 0x8, 0x34, 0x11, 0x14, 0x19, 0x28, 0x15, 0x18, 0x38, 0x35, 0x8, 0x28, 0x34, 0x39, 0x8, 0x31, 0x35, 0x39, 0x35, 0x18, 0x14, 0x34, 0x19, 0x35, 0x38, 0x39, 0x30, 0x15, 0x11, 0x15, 0x28, 0x34, 0x31, 0x14, 0x19, 0x28, 0x38, 0x31, 0x8, 0x14, 0x18, 0x38, 0x39, 0x11, 0x15, 0x35, 0x18, 0x30, 0x11, 0x19, 0x10, 0x35, 0x10, 0x38, 0x31, 0x28, 0x8, 0x28, 0x35, 0x34, 0x39, 0x15, 0x15, 0x8, 0x11, 0x10, 0x30, 0x14, 0x34, 0x34, 0x19, 0x39, 0x28, 0x38, 0x18, 0x14, 0x8, 0x11, 0x8, 0x31, 0x28, 0x8, 0x8, 0x28, 0x15, 0x18, 0x19, 0x10, 0x30, 0x14, 0x34, 0x35, 0x39, 0x38, 0x19, 0x34, 0x15, 0x39, 0x35, 0x35, 0x31, 0x19, 0x38, 0x34, 0x39, 0x18, 0x38, 0x11, 0x35, 0x18, 0x15, 0x35, 0x14, 0x34, 0x19, 0x38, 0x31, 0x38, 0x28]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x90909080808, 0xc0c0c080808, 0xd0d0d080808]
def goalM : Nat := goal_496 &&& dom_496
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
  | 0 => 0x2
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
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
  | 4 => 2
  | 5 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5fb6a8f817e68a21
  | 5, 0 => 0x653667d817e68a21
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1
  | 5, 0 => 0x3
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 3 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 4 s ws hint
  | 1 => checkCutEntry dom_492 roots_492 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_496 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_492 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_496 goalM u ys) : RunD dom_496 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_496 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_496.map (· &&& dom_496)).sublists.all
  (rootCheck dom_496 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_496 roots_496 goal_496 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_496

theorem low_496 : Lower dom_496 roots_496 goal_496 6 := S_496.noCircuit

def dom_522 : Nat := 0xc0c0c0c0c0c0c0c0
def goal_522 : Nat := 0xc000c00000c00000
def roots_522 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_522
def pairsG : List (Nat × Nat) := [(54, 62), (6, 22), (30, 62), (14, 46), (38, 46), (15, 47), (55, 63), (7, 23), (31, 63), (39, 47), (30, 22), (54, 22), (55, 23), (31, 23), (38, 62), (14, 62), (6, 46), (54, 63), (6, 23), (30, 63), (7, 47), (39, 63), (14, 47), (15, 63), (38, 47), (31, 62), (7, 22), (14, 22), (55, 62), (38, 22), (39, 46), (54, 23), (30, 46), (39, 23), (54, 46), (31, 47), (30, 23), (15, 23), (55, 47), (15, 46), (31, 22), (55, 22), (6, 62), (38, 63), (14, 63), (6, 47), (7, 63), (15, 62), (39, 62), (38, 23), (14, 23), (30, 47), (7, 46), (54, 47), (15, 22), (39, 22), (55, 46), (31, 46), (6, 63), (7, 62)]
def r1sG : List Nat := [0x36, 0x6, 0x1e, 0xe, 0x26, 0xf, 0x37, 0x7, 0x1f, 0x27, 0x1e, 0x36, 0x37, 0x1f, 0x26, 0xe, 0x6, 0x36, 0x6, 0x1e, 0x7, 0x27, 0xe, 0xf, 0x26, 0x1f, 0x7, 0xe, 0x37, 0x26, 0x27, 0x36, 0x1e, 0x27, 0x36, 0x1f, 0x1e, 0xf, 0x37, 0xf, 0x1f, 0x37, 0x6, 0x26, 0xe, 0x6, 0x7, 0xf, 0x27, 0x26, 0xe, 0x1e, 0x7, 0x36, 0xf, 0x27, 0x37, 0x1f, 0x6, 0x7]
def r2sG : List Nat := [0x3e, 0x16, 0x3e, 0x2e, 0x2e, 0x2f, 0x3f, 0x17, 0x3f, 0x2f, 0x16, 0x16, 0x17, 0x17, 0x3e, 0x3e, 0x2e, 0x3f, 0x17, 0x3f, 0x2f, 0x3f, 0x2f, 0x3f, 0x2f, 0x3e, 0x16, 0x16, 0x3e, 0x16, 0x2e, 0x17, 0x2e, 0x17, 0x2e, 0x2f, 0x17, 0x17, 0x2f, 0x2e, 0x16, 0x16, 0x3e, 0x3f, 0x3f, 0x2f, 0x3f, 0x3e, 0x3e, 0x17, 0x17, 0x2f, 0x2e, 0x2f, 0x16, 0x16, 0x2e, 0x2e, 0x3f, 0x3e]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x1e1e1e161616, 0x1f1f1f161616, 0x363636161616]
def goalM : Nat := goal_522 &&& dom_522
def NN : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd053ba0424cf19b9
  | 3, 0 => 0xf3f9c6b7b7525d49a20756e583a4cee75e58aa71525523c531583a3b2c53bd412a5bbc3d0d12a9fa
  | 4, 0 => 0x83556f156b2612194fa7e0b31a7459f00d084874
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xc72612
  | 3, 0 => 0xec639523c543b6236203a963c633ba63c603d623
  | 4, 0 => 0xc953dc9640cb63c9624c9864
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0c0c0c0c000c0c0c0c0c0c00000c0c0c0c000000000c0c0c000c0c0c000c0c0c00000000000c0c00000c0c00000c0c0000000000000c000c000c000c0c0c000c000c000c00000c000c000c000c00000c0c00000c0c0000000c0000000c000000000c0c0c0c000000000c0c0c00000000000c0c00000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3ef9bfffbeaff7d3ab0b5ff32a7f551a30a46f1225a5136c93fd9acabd6d120024490021841328035d920a3d45120024490021841e5cf5b90edda5ae24c91b90ac8a52cdb36e46f5375ad3cd7fca26df5c2bac936c0265354292e5cf5b90edda5ae24c91b90ac8a52c208011902082504
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffffffffffffffffffffffffffffff39fccd53fbc37dffffffffffffffff39fccd53fbc37dcc7df32beaefdc7c01dc0012aac145f39fccd53fbc37df39fccd53fbc37d0c60332ac043c8233820cd415102380000000000000000c60332ac043c820c60332ac043c820c60332ac043c82
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
  | 3 => 1
  | 4 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x75a94737
  | 4, 0 => 0xf871994975a94737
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
  | 0 => checkCutEntry dom_72 roots_72 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_522 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_72 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_522 == dom_522) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_522 goalM u ys) : RunD dom_522 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_522 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_522.map (· &&& dom_522)).sublists.all
  (rootCheck dom_522 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_522 roots_522 goal_522 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_522

theorem low_522 : Lower dom_522 roots_522 goal_522 5 := S_522.noCircuit

def dom_523 : Nat := 0xcccccccccccccccc
def goal_523 : Nat := 0xc000c0000ccc0c00
def roots_523 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_523 : Lower dom_523 roots_523 goal_523 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 10, 14)] (by decide +kernel) (by decide +kernel) low_522

def dom_532 : Nat := 0xcc000000cc00
def goal_532 : Nat := 0xc00000000c00
def roots_532 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_532
def pairsG : List (Nat × Nat) := [(42, 46), (43, 47), (14, 46), (15, 47), (42, 10), (43, 11), (14, 10), (15, 11), (42, 47), (14, 47), (43, 46), (42, 11), (14, 11), (15, 46), (43, 10), (15, 10)]
def r1sG : List Nat := [0x2a, 0x2b, 0xe, 0xf, 0x2a, 0x2b, 0xe, 0xf, 0x2a, 0xe, 0x2b, 0x2a, 0xe, 0xf, 0x2b, 0xf]
def r2sG : List Nat := [0x2e, 0x2f, 0x2e, 0x2f, 0xa, 0xb, 0xa, 0xb, 0x2f, 0x2f, 0x2e, 0xb, 0xb, 0x2e, 0xa, 0xa]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xe0e0e0a0a0a, 0xf0f0f0a0a0a, 0x2a2a2a0a0a0a]
def goalM : Nat := goal_532 &&& dom_532
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1982e8ed
  | 3, 0 => 0x5573d2000a132637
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
  | 0 => 0xcc0000000000c0000000c0000c0000000c0000000000cc00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4d33b2cc4d33b2cc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x270f270fd8f0d8f0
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
  | 2, 0 => 0xd33942eb
  | 3, 0 => 0xd33942eb103775aa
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
  | 0 => checkCutEntry dom_84 roots_84 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_532 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_84 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_532 == dom_532) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_532 goalM u ys) : RunD dom_532 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_532 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_532.map (· &&& dom_532)).sublists.all
  (rootCheck dom_532 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_532 roots_532 goal_532 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_532

theorem low_532 : Lower dom_532 roots_532 goal_532 4 := S_532.noCircuit

def dom_574 : Nat := 0xf0000000f00
def goal_574 : Nat := 0x10000000d00
def roots_574 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_574
def pairsG : List (Nat × Nat) := [(9, 11), (41, 40), (42, 10), (43, 11), (9, 8), (42, 40), (9, 10), (42, 11), (41, 11), (9, 40), (43, 10), (41, 8), (43, 40), (42, 8), (41, 10), (43, 8)]
def r1sG : List Nat := [0x9, 0x29, 0x2a, 0x2b, 0x9, 0x2a, 0x9, 0x2a, 0x29, 0x9, 0x2b, 0x29, 0x2b, 0x2a, 0x29, 0x2b]
def r2sG : List Nat := [0xb, 0x28, 0xa, 0xb, 0x8, 0x28, 0xa, 0xb, 0xb, 0x28, 0xa, 0x8, 0x28, 0x8, 0xa, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909080808, 0x292929080808, 0x2a2a2a080808]
def goalM : Nat := goal_574 &&& dom_574
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe9050263e377bddfd1f35d69955b3c3a63effa97398f92ea
  | 4, 0 => 0xe377bddf
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3b27eb3fa9d60ec67ea3
  | 4, 0 => 0x1eb3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000e0000000e00c0000000c00c0000000000a0000000a00500000005003000000030000000000f00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfdaeffffb4acb4acdf5b20a44b530251
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x122245cd45cd00000189fe76ba32eddd
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_574 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_574 goalM u ys) : RunD dom_574 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_574 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_574.map (· &&& dom_574)).sublists.all
  (rootCheck dom_574 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_574 roots_574 goal_574 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_574

theorem low_574 : Lower dom_574 roots_574 goal_574 5 := S_574.noCircuit

def dom_575 : Nat := 0xf000f000f000f00
def goal_575 : Nat := 0x30001000f000d00
def roots_575 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_575 : Lower dom_575 roots_575 goal_575 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f000000, 9, 25)] (by decide +kernel) (by decide +kernel) low_574

def dom_585 : Nat := 0xf000f0000000000
def goal_585 : Nat := 0x300010000000000
def roots_585 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_585
def pairsG : List (Nat × Nat) := [(41, 57), (41, 40), (58, 56), (59, 57), (42, 40), (42, 56), (43, 57), (41, 56), (58, 57), (59, 56), (43, 40), (58, 40), (42, 57), (43, 56), (59, 40)]
def r1sG : List Nat := [0x29, 0x29, 0x3a, 0x3b, 0x2a, 0x2a, 0x2b, 0x29, 0x3a, 0x3b, 0x2b, 0x3a, 0x2a, 0x2b, 0x3b]
def r2sG : List Nat := [0x39, 0x28, 0x38, 0x39, 0x28, 0x38, 0x39, 0x38, 0x39, 0x38, 0x28, 0x28, 0x39, 0x38, 0x28]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x292929282828, 0x2a2a2a282828, 0x2b2b2b282828]
def goalM : Nat := goal_585 &&& dom_585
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
  | 0 => 0x12c33fbe66cb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfb40001149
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_585 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_585 goalM u ys) : RunD dom_585 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_585 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_585.map (· &&& dom_585)).sublists.all
  (rootCheck dom_585 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_585 roots_585 goal_585 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_585

theorem low_585 : Lower dom_585 roots_585 goal_585 4 := S_585.noCircuit

def dom_586 : Nat := 0xf0f0f0f0f0f0f0f
def goal_586 : Nat := 0x30301000f0f0d00
def roots_586 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_586 : Lower dom_586 roots_586 goal_586 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_575

def dom_604 : Nat := 0xf0f0f0f00000000
def goal_604 : Nat := 0x303010000000000
def roots_604 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_604 : Lower dom_604 roots_604 goal_604 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0000000000, 32, 40)] (by decide +kernel) (by decide +kernel) low_585

def dom_607 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_607 : Nat := 0xc030c00000f00000
def roots_607 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_607 : Lower dom_607 roots_607 goal_607 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 44, 46)] (by decide +kernel) (by decide +kernel) low_522

def dom_627 : Nat := 0xf0f0000000000000
def goal_627 : Nat := 0xc030000000000000
def roots_627 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_627
def pairsG : List (Nat × Nat) := [(54, 62), (61, 63), (60, 62), (55, 63), (54, 52), (55, 53), (61, 53), (60, 52), (60, 63), (54, 63), (54, 53), (55, 62), (60, 53), (61, 62), (55, 52), (61, 52)]
def r1sG : List Nat := [0x36, 0x3d, 0x3c, 0x37, 0x36, 0x37, 0x3d, 0x3c, 0x3c, 0x36, 0x36, 0x37, 0x3c, 0x3d, 0x37, 0x3d]
def r2sG : List Nat := [0x3e, 0x3f, 0x3e, 0x3f, 0x34, 0x35, 0x35, 0x34, 0x3f, 0x3f, 0x35, 0x3e, 0x35, 0x3e, 0x34, 0x34]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x363636343434, 0x373737343434, 0x3c3c3c343434]
def goalM : Nat := goal_627 &&& dom_627
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3a4879a6
  | 3, 0 => 0x5ab3ce6e489e982d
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
  | 0 => 0xf000000000000000c0c0000000000000303000000000000000f0000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb1c64e39b1c64e39
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2b0f2b0fd4f0d4f0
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
  | 2, 0 => 0xd1aaebb8
  | 3, 0 => 0xd1aaebb84a5afc29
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
  | 0 => checkCutEntry dom_161 roots_161 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_627 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_161 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_627 == dom_627) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_627 goalM u ys) : RunD dom_627 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_627 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_627.map (· &&& dom_627)).sublists.all
  (rootCheck dom_627 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_627 roots_627 goal_627 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_627

theorem low_627 : Lower dom_627 roots_627 goal_627 4 := S_627.noCircuit

def dom_628 : Nat := 0xf0f00000f0f00000
def goal_628 : Nat := 0xc030000000f00000
def roots_628 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_628 : Lower dom_628 roots_628 goal_628 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 22, 54)] (by decide +kernel) (by decide +kernel) low_627

def dom_633 : Nat := 0xf0f0f0f000000000
def goal_633 : Nat := 0xc030c00000000000
def roots_633 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_633 : Lower dom_633 roots_633 goal_633 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 36, 52)] (by decide +kernel) (by decide +kernel) low_627

def dom_645 : Nat := 0xff000000ff00
def goal_645 : Nat := 0xc10000000d00
def roots_645 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_645 : Lower dom_645 roots_645 goal_645 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa00, 8, 9)] (by decide +kernel) (by decide +kernel) low_179

def dom_649 : Nat := 0xff00
def goal_649 : Nat := 0xd00
def roots_649 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_649
def pairsG : List (Nat × Nat) := [(9, 11), (14, 10), (15, 11), (12, 8), (9, 8), (9, 10), (12, 10), (14, 11), (13, 11), (13, 8), (14, 8), (15, 10), (12, 11), (13, 10), (15, 8)]
def r1sG : List Nat := [0x9, 0xe, 0xf, 0xc, 0x9, 0x9, 0xc, 0xe, 0xd, 0xd, 0xe, 0xf, 0xc, 0xd, 0xf]
def r2sG : List Nat := [0xb, 0xa, 0xb, 0x8, 0x8, 0xa, 0xa, 0xb, 0xb, 0x8, 0x8, 0xa, 0xb, 0xa, 0x8]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x90909080808, 0xc0c0c080808, 0xd0d0d080808]
def goalM : Nat := goal_649 &&& dom_649
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd8484119
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000cc00aa00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ff3a6436b35
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1cf39185
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_649 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_649 goalM u ys) : RunD dom_649 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_649 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_649.map (· &&& dom_649)).sublists.all
  (rootCheck dom_649 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_649 roots_649 goal_649 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_649

theorem low_649 : Lower dom_649 roots_649 goal_649 4 := S_649.noCircuit

def dom_651 : Nat := 0xff0000000000
def goal_651 : Nat := 0xc10000000000
def roots_651 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
theorem low_651 : Lower dom_651 roots_651 goal_651 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa0000000000, 40, 41)] (by decide +kernel) (by decide +kernel) low_183

def dom_652 : Nat := 0xff000000ff00
def goal_652 : Nat := 0xc10000000d00
def roots_652 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_652
def pairsG : List (Nat × Nat) := [(45, 47), (42, 46), (43, 47), (9, 11), (44, 46), (14, 46), (15, 47), (41, 40), (42, 10), (43, 11), (14, 10), (15, 11), (12, 8), (44, 40), (9, 8), (42, 40), (44, 47), (12, 46), (42, 47), (41, 47), (14, 47), (13, 47), (43, 46), (9, 10), (45, 46), (12, 10), (42, 11), (41, 11), (12, 40), (14, 11), (13, 11), (15, 46), (9, 40), (43, 10), (41, 8), (13, 8), (14, 8), (45, 40), (44, 8), (43, 40), (42, 8), (15, 10), (12, 47), (9, 47), (12, 11), (13, 46), (41, 46), (45, 11), (14, 40), (44, 10), (13, 40), (13, 10), (41, 10), (15, 8), (45, 8), (43, 8), (9, 46), (44, 11), (15, 40), (45, 10)]
def r1sG : List Nat := [0x2d, 0x2a, 0x2b, 0x9, 0x2c, 0xe, 0xf, 0x29, 0x2a, 0x2b, 0xe, 0xf, 0xc, 0x2c, 0x9, 0x2a, 0x2c, 0xc, 0x2a, 0x29, 0xe, 0xd, 0x2b, 0x9, 0x2d, 0xc, 0x2a, 0x29, 0xc, 0xe, 0xd, 0xf, 0x9, 0x2b, 0x29, 0xd, 0xe, 0x2d, 0x2c, 0x2b, 0x2a, 0xf, 0xc, 0x9, 0xc, 0xd, 0x29, 0x2d, 0xe, 0x2c, 0xd, 0xd, 0x29, 0xf, 0x2d, 0x2b, 0x9, 0x2c, 0xf, 0x2d]
def r2sG : List Nat := [0x2f, 0x2e, 0x2f, 0xb, 0x2e, 0x2e, 0x2f, 0x28, 0xa, 0xb, 0xa, 0xb, 0x8, 0x28, 0x8, 0x28, 0x2f, 0x2e, 0x2f, 0x2f, 0x2f, 0x2f, 0x2e, 0xa, 0x2e, 0xa, 0xb, 0xb, 0x28, 0xb, 0xb, 0x2e, 0x28, 0xa, 0x8, 0x8, 0x8, 0x28, 0x8, 0x28, 0x8, 0xa, 0x2f, 0x2f, 0xb, 0x2e, 0x2e, 0xb, 0x28, 0xa, 0x28, 0xa, 0xa, 0x8, 0x8, 0x8, 0x2e, 0xb, 0x28, 0xa]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x90909080808, 0xc0c0c080808, 0xd0d0d080808]
def goalM : Nat := goal_652 &&& dom_652
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 28
  | 5 => 36
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x89078047
  | 3, 0 => 0xe8713e8e780506185ecab21207799c21
  | 4, 0 => 0xfe3e2d0fe310d244d2752605ccf84f4acacd47c8be2c86ebbb340bb1b972d2bcb1caf47faa6419819b4dd26394fdfcef82cb76627f06a8d27e707c527e0b348e7be02d0c6c46f0f56baac2d162096a274dc0cb0d3d640b28279c05b62461b7df2236b05d131c4f6b129d74460b3c4c45
  | 5, 0 => 0xf4cfac24f0411b95edb0a823e9d5a55bd7e8a2b1d65028cdd40d9fe9d0d35212cea84a90c4106d80bf0f0e79bcfb1ce1b846c93ab35dc660ae3f1c49a8c2d51ba15400d99b6973299ae88a9f8520852d8217e89b7ee6c0386a9e211e699cf70265e46cef51596c8647aa842a44795bc7413f0df03857193d2ff9a57c2f3d10952b77087e2186f95a026c51ca02192fd7
  | 6, 0 => 0xf4c5f8c2f41c1e5df0eaf5faedb0a823d7e8a2b1a1fddb3ea141465782c1c30055346f4e48545e8f2561fc22
  | 7, 0 => 0xf4c5f8c2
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
  | 2, 0 => 0xa12
  | 3, 0 => 0x69466f720d4511b5033
  | 4, 0 => 0x6244049356849bdc447b50447b5254a3da446a90546988046ad0444a0c2499882441c82449ca247b4804a1c824035453
  | 4, 1 => 0x935064934e544984046a0c446a4c545a5024a34c4439040469ca448352649bdc94735074
  | 5, 0 => 0x6a4e40281a930100d5a5093935075034e4024da94196693904a09a4c2402507124da839140f6a40806b120404ce4124e4d49966f6a50a0935074
  | 5, 1 => 0x4da72201271010136988806a0e44035272a4e2d49d41469c8916a50759b9a93ac9a93814106a4e934a0e259bda922cdcd39140f6a50809bda44
  | 5, 2 => 0x4d89124da931140d4a0e806a5064
  | 6, 0 => 0x26d49d26d49c8a09b5264035283a026d3910137b52809b589403527024da941d41349c493935275
  | 7, 0 => 0x9b5274
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfa000000fa00f3000000f300f0000000f000ee000000ee00ee000000aa00dd000000dd00cc000000cc00cc0000000000aa000000aa0055000000550033000000ff0033000000330011000000dd000f0000000f000d0000000d0000000000ff00
  | 1 => 0xff0000003300ff0000000000fc000000fc00fc000000f000fc0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffefffbfb7efdf7ffe7dfbbb7cf9e6fb678f3333c71dfdebbfedfccfefdfcebafcdeccbcf6a317d2b657bf764a10392a4548f66080018204448306dfceaafc9e84acd20315503617b532f7ffe7dfbbb7cf9b5efc6d5bab70996231650b2133c7019049870cccc38e08001820444830652d3e19f2b25c68
  | 1 => 0xbdefdef5feff39fad2c1e60d4da397eefb7faf777bf77eefb7faf777bf77ac281e20545a317
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x300fc00ed7f0a7f5e56dfd917ff0f71006c00817f0077b1afe02efff0f7f300fc00ed7f0a7ffffffffffffffffb1afe02efff0f7f1006c00817f00772009c006c3d0a4ddff63ff93c2f5b2eff93ff7e80ff884e501fd1000f080eff93ff7e80ff88eff93ff7e80ff88eff93ff7e80ff88afa935e6e805f08
  | 1 => 0x5e56dfd917ff0f75056ca1917fa0f7b1afe02efff0f7f1006c00817f00771006c00817f0077
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840000510600144100051030008418002104000840c00210100084000000060000014000004000000c0000020000004000000
  | 1 => 0x3841000a106002841000a103002840800a10100284000091060024410008101002040000610600184100061030018408006101
  | 2 => 0xe0208020062000130410048103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 14
  | 4 => 116
  | 5 => 170
  | 6 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x44dc47a4
  | 3, 0 => 0xf94f4c78ee15ed76da46eee5a77a8b72a6b07f8e9f8491457dd30fa5682513ef4bf62b784b47bdde37c9ee672cedcde52a44a9d80b3c4c45
  | 4, 0 => 0x9ae88a9f9a2bf5b891c871039161c6388a101640892447068520852d83880b4982c1c30080ad4af97f2b5ad17f154e907ca1eb937b2398257818f13c778d2c3d74bcdd296a9e211e65e46cef6237f87f6209c5035f4c6b8f5b76fec55b12bab25aba69de5945001055a795a454d61bac5261a1b24cab5d6e4bf62b784b95c38b4b4c51134af9b7f049bd28bc48545e8f4678258444bdf66043827dab428427ee413f0df03e3564a139880d7a388b90b73176401830b020122f7aca572dba78392b77087e2a44a9d8248a8b6f20af88a720275f6a1ea73d571c9818c3125fba84115eb9c110b322c80e7b5f360d1118ce07ad355e02192fd701cd82160004b7d0
  | 4, 1 => 0xfd3ac201f4c5f8c2f48163b0f2d40810f0eaf5faef7301a3ee76f06cedba5b85edb0a823eb9c301cea1a3ff4e9d5a55be790d0b6e05d6bf0dd21c0dfdbec648adb894061d8aeeafad8939888d84affc9d81161c2d7f25613d7e8a2b1d5d42aaad4523a82d40d9fe9d2a3b45dd1c8cb44d1c26debd135af2ad11e19f8d105d904d0d35212cea84a90cd4783a8c541d78ac2cd5d90bff631d5bf0f0e79bece6b30b79a4291b379f2a3af511253ae3f1c49a99ef3f0a7462159a5f0077fa520ce05a1fddb3ea1d23d1fa1414657a11bdbf0
  | 5, 0 => 0x52c8b9ef5261a1b25226362a520c25085169a1434f9790374d8d76234ce39bbe4ab36f104a97ce4a48dbb7d648545e8f481f22ef46e350f146c73fcf460aaae845454fa743fa90a943702bb541c667374109d2503ecb67b43e23023c3dd3eff83c3a56363af064ec37b61715362c11bb35a8c3bc31c42b8130b020122f16c11c2e93731d2d6f35f42bfe61c52b41ccde2aaedae228e85c602692d5a425c49cd02561fc22248a8b6f234d841b21ee11a32145ac2b1e4cab831cfa93981b5743d91a0a1cd818cb6dab18914e55161cd45b15c2e37414e6d57014c8a79d140c12b6128537e2117bfdb60fdb90d00eaa351a0e7b5f360b6fe7430884a61101afbce3
  | 5, 1 => 0xca8eeda4c96c2dcbc69c5c59c3a48dfac256dd2cc1b6974fc0584282bfbff5bfbfbd1a5ebf008577beaf9330baa146b0ac8ed7baac8df567a590d773a4ee53aea1fddb3ea1b5d4aba1414657a11350e6a0976bf2a08102209e7b86d49dd9030f9bad88bc9b60142d9a2bf5b8998f5d539805a97497c8d292977d6ca796c0d7c09583fded94d6a8fc90b381f39057ac1a88b381628810fd9d8552914e8463f04682c1c3007f154e907e82be1c7e2979837d88c1217c8dcc5b7bf94cd57aeb7c817a1d942078f061ef7673708275ff266172bdd57771b371bd6f3ef7c36e951d5e6b4005636790c52163b5c25961b26d00607b74825c61edfb5767a50f55346f4e
  | 5, 2 => 0xfe5854d4f93f7e4af91f3d40f5a7e1d1f58c8f5ff58c410bf4c5f8c2f41c1e5df2fe3abff2b180bbf1cf80a7f12f9093f0eaf5faf0904ff3ef1bc832eea62155ed06cdbeec034a30eb57385feb46b549ea458a2be9cbd253e8abf069e66a8763e330398ce1969fcadfd63247dedb1fa9dbec648adb428a25d6d78214d61aed2dd5ac3827d2c3cc8ed299de9ed26e78bdd221e849d1dd49b7cdfbef2ecd68341acce7c03bcbce9a58
  | 6, 0 => 0xea458a2be8abf069c96c2dcba590d773a4ee53ae97c8d2926790c52148dbb7d6481f22ef3ecb67b435a8c3bc31c42b81128537e2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x15
  | 3, 0 => 0x5558e38e28805470a3563
  | 4, 0 => 0x59654219821c7da68171b7855565088a08020828081d954508551d55082080208054779249518b19601b01655a520802
  | 4, 1 => 0x6441d52a381185659581b3066527012d14c820741261668e0855503d45105558205a04455c734f
  | 5, 0 => 0x6020ce3060024830030000410411965830de3cb1850000855462085505190c60944824001870401470cc0d6049560082
  | 5, 1 => 0xc00195830990cc02020118304b04909c1a040208100060e3da5435123c21810820020c7043555001002043240803706
  | 5, 2 => 0x877927031022011810006430833ce18600b1950c218269a0410c11420d4047
  | 6, 0 => 0x6001183003041180003
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_179 roots_179 5 s ws hint
  | 1 => checkCutEntry dom_385 roots_385 5 s ws hint
  | 2 => checkCutEntry dom_532 roots_532 4 s ws hint
  | 3 => checkCutEntry dom_574 roots_574 5 s ws hint
  | 4 => checkCutEntry dom_645 roots_645 6 s ws hint
  | 5 => checkCutEntry dom_649 roots_649 4 s ws hint
  | 6 => checkCutEntry dom_651 roots_651 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_652 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_179 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_385 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_532 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_574 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_645 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_649 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_651 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_652 goalM u ys) : RunD dom_652 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_652 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_652.map (· &&& dom_652)).sublists.all
  (rootCheck dom_652 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_652 roots_652 goal_652 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_652

theorem low_652 : Lower dom_652 roots_652 goal_652 8 := S_652.noCircuit

def dom_653 : Nat := 0xff00ff00ff00ff00
def goal_653 : Nat := 0xc300c1000f000d00
def roots_653 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_653 : Lower dom_653 roots_653 goal_653 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000, 9, 25)] (by decide +kernel) (by decide +kernel) low_652

def dom_660 : Nat := 0xff00000000000000
def goal_660 : Nat := 0xc300000000000000
def roots_660 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_660
def pairsG : List (Nat × Nat) := [(59, 63), (61, 63), (60, 62), (58, 62), (60, 56), (58, 56), (59, 57), (61, 57), (58, 63), (60, 63), (61, 62), (58, 57), (59, 62), (60, 57), (61, 56), (59, 56)]
def r1sG : List Nat := [0x3b, 0x3d, 0x3c, 0x3a, 0x3c, 0x3a, 0x3b, 0x3d, 0x3a, 0x3c, 0x3d, 0x3a, 0x3b, 0x3c, 0x3d, 0x3b]
def r2sG : List Nat := [0x3f, 0x3f, 0x3e, 0x3e, 0x38, 0x38, 0x39, 0x39, 0x3f, 0x3f, 0x3e, 0x39, 0x3e, 0x39, 0x38, 0x38]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x3a3a3a383838, 0x3b3b3b383838, 0x3c3c3c383838]
def goalM : Nat := goal_660 &&& dom_660
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1c1633a6
  | 3, 0 => 0xbeef9b784e630628
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42
  | 3, 0 => 0xe0cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000000000000cc0000000000000033000000000000000f00000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6696996966969969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x170f170fe8f0e8f0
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
  | 2, 0 => 0xb6f0837f
  | 3, 0 => 0xf734c51db6f0837f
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
  | 0 => checkCutEntry dom_190 roots_190 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_660 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_190 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_660 == dom_660) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_660 goalM u ys) : RunD dom_660 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_660 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_660.map (· &&& dom_660)).sublists.all
  (rootCheck dom_660 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_660 roots_660 goal_660 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_660

theorem low_660 : Lower dom_660 roots_660 goal_660 4 := S_660.noCircuit

def dom_668 : Nat := 0xff00ff0000000000
def goal_668 : Nat := 0xc300c10000000000
def roots_668 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_668 : Lower dom_668 roots_668 goal_668 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa0000000000, 40, 41)] (by decide +kernel) (by decide +kernel) low_401

def dom_669 : Nat := 0xff00ff0000000000
def goal_669 : Nat := 0xc300c10000000000
def roots_669 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_669
def pairsG : List (Nat × Nat) := [(45, 47), (59, 63), (42, 46), (43, 47), (41, 57), (61, 63), (44, 46), (60, 62), (58, 62), (41, 40), (60, 56), (58, 56), (59, 57), (44, 40), (61, 57), (42, 40), (58, 63), (44, 47), (43, 63), (60, 63), (42, 47), (45, 63), (41, 47), (44, 62), (42, 62), (43, 46), (61, 47), (44, 56), (58, 46), (45, 46), (59, 47), (42, 56), (60, 46), (43, 57), (41, 56), (61, 62), (58, 57), (45, 57), (59, 62), (60, 57), (61, 56), (59, 56), (45, 40), (60, 40), (43, 40), (58, 40), (42, 63), (44, 63), (41, 63), (60, 47), (58, 47), (42, 57), (45, 62), (41, 46), (44, 57), (43, 62), (45, 56), (59, 46), (43, 56), (61, 46), (61, 40), (59, 40), (41, 62)]
def r1sG : List Nat := [0x2d, 0x3b, 0x2a, 0x2b, 0x29, 0x3d, 0x2c, 0x3c, 0x3a, 0x29, 0x3c, 0x3a, 0x3b, 0x2c, 0x3d, 0x2a, 0x3a, 0x2c, 0x2b, 0x3c, 0x2a, 0x2d, 0x29, 0x2c, 0x2a, 0x2b, 0x3d, 0x2c, 0x3a, 0x2d, 0x3b, 0x2a, 0x3c, 0x2b, 0x29, 0x3d, 0x3a, 0x2d, 0x3b, 0x3c, 0x3d, 0x3b, 0x2d, 0x3c, 0x2b, 0x3a, 0x2a, 0x2c, 0x29, 0x3c, 0x3a, 0x2a, 0x2d, 0x29, 0x2c, 0x2b, 0x2d, 0x3b, 0x2b, 0x3d, 0x3d, 0x3b, 0x29]
def r2sG : List Nat := [0x2f, 0x3f, 0x2e, 0x2f, 0x39, 0x3f, 0x2e, 0x3e, 0x3e, 0x28, 0x38, 0x38, 0x39, 0x28, 0x39, 0x28, 0x3f, 0x2f, 0x3f, 0x3f, 0x2f, 0x3f, 0x2f, 0x3e, 0x3e, 0x2e, 0x2f, 0x38, 0x2e, 0x2e, 0x2f, 0x38, 0x2e, 0x39, 0x38, 0x3e, 0x39, 0x39, 0x3e, 0x39, 0x38, 0x38, 0x28, 0x28, 0x28, 0x28, 0x3f, 0x3f, 0x3f, 0x2f, 0x2f, 0x39, 0x3e, 0x2e, 0x39, 0x3e, 0x38, 0x2e, 0x38, 0x2e, 0x28, 0x28, 0x3e]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x292929282828, 0x2a2a2a282828, 0x2b2b2b282828]
def goalM : Nat := goal_669 &&& dom_669
def NN : Nat → Nat
  | 3 => 3
  | 4 => 9
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd49f247a82537bc03a66c343
  | 4, 0 => 0xb3b556b07d7f38765cd92514598c0c9a578e24d01d55bffc19fede8d0c53abe708a9b6b6
  | 5, 0 => 0xb50122c964301e9d152a9b43022a9f64
  | 6, 0 => 0x5f9d9d5d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x6213c4238633
  | 4, 0 => 0xc8644b5424e8764b9844d8764d65240c843b962487604
  | 5, 0 => 0xd8654ba86550b85440b8764
  | 6, 0 => 0xb8654
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xff00f00000000000ff00cc0000000000ff00550000000000ff00000000000000fc00fc0000000000f500f50000000000f000f00000000000dd00dd0000000000cc00cc0000000000aa00aa0000000000330033000000000033001100000000000f000f00000000000f000500000000000000ff0000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xed5abfe5f2adf78df473dedeb8eeed73a4eebd9dd9bfde6740c57b2a812bb44ff7bffeffefff7bccaf76dcdeddf6f299528da92caa64e14d9df5a7b73f7b9c9a31c94b4c56643bfd88bb73332291dd9738dad2cea66f1308513121914c9c19ab5c95b4d566c7910631286888cc8345f9d426abf6a25d
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x13fff0ffffffd77fe7ffe1ffffffaefffff9ffffbbadfff68bb387fd135abb652adf0125dffc07bffdbffa6ffffd7f7cab7c04977ff01efff6ffe9bffff5fdf2adf0125dffc07bc027e059223fa81db5483fb68800fe106a907f6d1001fc20d520feda2003f841aa41fdb44007f083a263c017652a24d
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xd100881800491010002841000091010001841000061010001840000021010000840000000060000001400000040000000c0000002000000040000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
  | 3 => 6
  | 4 => 23
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x65894b706471e0a738854c0b22dce71d1850eabd08a68fbd
  | 4, 0 => 0xd6d356a2c20fe697bda4db1ba731cc556eeca2b06c8a91bb6b751c7c65d962cf5f9d9d5d599979f4564d9785537d92dc3b441b4122dce71d22a0c0401f7712811ba9b2951b8818781a2c123d18a15c4212a67cf011ee2e0b1100fd63
  | 5, 0 => 0xfd84c59cc7216488aee113669fe1defb99e987d873bc8b8e6d0b5ca2661cb4af63145e5c61532be05f9d9d5d3edd2f22381f954e344f23d732f384d116498d951605d2a20435f488
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x7fbe90
  | 4, 0 => 0x200ada5a6cc1203ebec8500
  | 5, 0 => 0x142141141261111141
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_194 roots_194 4 s ws hint
  | 1 => checkCutEntry dom_401 roots_401 5 s ws hint
  | 2 => checkCutEntry dom_476 roots_476 4 s ws hint
  | 3 => checkCutEntry dom_585 roots_585 4 s ws hint
  | 4 => checkCutEntry dom_651 roots_651 5 s ws hint
  | 5 => checkCutEntry dom_660 roots_660 4 s ws hint
  | 6 => checkCutEntry dom_668 roots_668 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_669 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_194 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_401 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_476 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_585 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_651 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_660 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_668 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c, 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_669 == dom_669) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_669 goalM u ys) : RunD dom_669 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_669 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
def RootG (s : Nat) := ((roots_669.map (· &&& dom_669)).sublists.all
  (rootCheck dom_669 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_669 roots_669 goal_669 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_669

theorem low_669 : Lower dom_669 roots_669 goal_669 7 := S_669.noCircuit

def dom_670 : Nat := 0xffffffffffffffff
def goal_670 : Nat := 0xc333c1000fff0d00
def roots_670 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_670 : Lower dom_670 roots_670 goal_670 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_653

def dom_673 : Nat := 0xffff0000ffff
def goal_673 : Nat := 0xc10000000d00
def roots_673 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_673 : Lower dom_673 roots_673 goal_673 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_652

def dom_679 : Nat := 0xffff00000000
def goal_679 : Nat := 0xc10000000000
def roots_679 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_679 : Lower dom_679 roots_679 goal_679 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa00000000, 40, 41)] (by decide +kernel) (by decide +kernel) low_202

def dom_683 : Nat := 0xffff0000ffff0000
def goal_683 : Nat := 0xc33300000fff0000
def roots_683 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_683 : Lower dom_683 roots_683 goal_683 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f00000, 24, 28)] (by decide +kernel) (by decide +kernel) low_628

def dom_688 : Nat := 0xffff000000000000
def goal_688 : Nat := 0xc333000000000000
def roots_688 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_688 : Lower dom_688 roots_688 goal_688 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0000000000000, 56, 60)] (by decide +kernel) (by decide +kernel) low_627

def dom_692 : Nat := 0xffffffff
def goal_692 : Nat := 0xfff0d00
def roots_692 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_692 : Lower dom_692 roots_692 goal_692 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 9, 11)] (by decide +kernel) (by decide +kernel) low_492

def dom_694 : Nat := 0xffffffff00000000
def goal_694 : Nat := 0xc333c10000000000
def roots_694 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_694 : Lower dom_694 roots_694 goal_694 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000, 40, 41)] (by decide +kernel) (by decide +kernel) low_218

def dom_695 : Nat := 0xffffffff00000000
def goal_695 : Nat := 0xc333c10000000000
def roots_695 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_695
def pairsG : List (Nat × Nat) := [(45, 47), (32, 40), (33, 49), (59, 63), (42, 46), (43, 47), (54, 62), (41, 57), (32, 48), (61, 63), (44, 46), (60, 62), (38, 46), (55, 63), (37, 53), (36, 52), (58, 62), (39, 47), (54, 52), (41, 40), (60, 56), (55, 53), (58, 56), (59, 57), (61, 53), (44, 40), (50, 48), (51, 49), (60, 52), (61, 57), (42, 40), (58, 63), (32, 49), (37, 47), (34, 46), (44, 47), (51, 63), (33, 53), (43, 63), (60, 63), (35, 47), (33, 57), (38, 62), (42, 47), (36, 46), (32, 52), (45, 63), (41, 47), (54, 63), (36, 53), (32, 56), (44, 62), (39, 63), (50, 62), (42, 62), (38, 47), (43, 46), (38, 52), (61, 47), (33, 40), (41, 49), (44, 56), (58, 46), (54, 53), (45, 46), (33, 48), (59, 47), (55, 62), (42, 56), (39, 53), (50, 56), (60, 46), (43, 57), (39, 46), (60, 53), (41, 56), (37, 49), (50, 52), (51, 57), (61, 62), (34, 48), (36, 40), (54, 46), (58, 57), (45, 53), (44, 52), (45, 57), (35, 49), (55, 47), (51, 53), (50, 49), (59, 62), (36, 48), (37, 52), (60, 57), (34, 40), (61, 56), (54, 48), (55, 52), (55, 49), (59, 56), (61, 49), (45, 40), (51, 48), (60, 40), (58, 48), (59, 49), (43, 40), (58, 40), (60, 48), (61, 52), (50, 63), (42, 63), (36, 47), (32, 53), (35, 63), (32, 57), (44, 63), (34, 47), (37, 63), (33, 47), (36, 62), (38, 63), (34, 62), (32, 46), (41, 63), (35, 46), (36, 56)]
def r1sG : List Nat := [0x2d, 0x20, 0x21, 0x3b, 0x2a, 0x2b, 0x36, 0x29, 0x20, 0x3d, 0x2c, 0x3c, 0x26, 0x37, 0x25, 0x24, 0x3a, 0x27, 0x36, 0x29, 0x3c, 0x37, 0x3a, 0x3b, 0x3d, 0x2c, 0x32, 0x33, 0x3c, 0x3d, 0x2a, 0x3a, 0x20, 0x25, 0x22, 0x2c, 0x33, 0x21, 0x2b, 0x3c, 0x23, 0x21, 0x26, 0x2a, 0x24, 0x20, 0x2d, 0x29, 0x36, 0x24, 0x20, 0x2c, 0x27, 0x32, 0x2a, 0x26, 0x2b, 0x26, 0x3d, 0x21, 0x29, 0x2c, 0x3a, 0x36, 0x2d, 0x21, 0x3b, 0x37, 0x2a, 0x27, 0x32, 0x3c, 0x2b, 0x27, 0x3c, 0x29, 0x25, 0x32, 0x33, 0x3d, 0x22, 0x24, 0x36, 0x3a, 0x2d, 0x2c, 0x2d, 0x23, 0x37, 0x33, 0x32, 0x3b, 0x24, 0x25, 0x3c, 0x22, 0x3d, 0x36, 0x37, 0x37, 0x3b, 0x3d, 0x2d, 0x33, 0x3c, 0x3a, 0x3b, 0x2b, 0x3a, 0x3c, 0x3d, 0x32, 0x2a, 0x24, 0x20, 0x23, 0x20, 0x2c, 0x22, 0x25, 0x21, 0x24, 0x26, 0x22, 0x20, 0x29, 0x23, 0x24]
def r2sG : List Nat := [0x2f, 0x28, 0x31, 0x3f, 0x2e, 0x2f, 0x3e, 0x39, 0x30, 0x3f, 0x2e, 0x3e, 0x2e, 0x3f, 0x35, 0x34, 0x3e, 0x2f, 0x34, 0x28, 0x38, 0x35, 0x38, 0x39, 0x35, 0x28, 0x30, 0x31, 0x34, 0x39, 0x28, 0x3f, 0x31, 0x2f, 0x2e, 0x2f, 0x3f, 0x35, 0x3f, 0x3f, 0x2f, 0x39, 0x3e, 0x2f, 0x2e, 0x34, 0x3f, 0x2f, 0x3f, 0x35, 0x38, 0x3e, 0x3f, 0x3e, 0x3e, 0x2f, 0x2e, 0x34, 0x2f, 0x28, 0x31, 0x38, 0x2e, 0x35, 0x2e, 0x30, 0x2f, 0x3e, 0x38, 0x35, 0x38, 0x2e, 0x39, 0x2e, 0x35, 0x38, 0x31, 0x34, 0x39, 0x3e, 0x30, 0x28, 0x2e, 0x39, 0x35, 0x34, 0x39, 0x31, 0x2f, 0x35, 0x31, 0x3e, 0x30, 0x34, 0x39, 0x28, 0x38, 0x30, 0x34, 0x31, 0x38, 0x31, 0x28, 0x30, 0x28, 0x30, 0x31, 0x28, 0x28, 0x30, 0x34, 0x3f, 0x3f, 0x2f, 0x35, 0x3f, 0x39, 0x3f, 0x2f, 0x3f, 0x2f, 0x3e, 0x3f, 0x3e, 0x2e, 0x3f, 0x2e, 0x38]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x292929282828, 0x2a2a2a282828, 0x2b2b2b282828]
def goalM : Nat := goal_695 &&& dom_695
def NN : Nat → Nat
  | 3 => 3
  | 4 => 16
  | 5 => 20
  | 6 => 25
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf5932fb9ca1b946cb41cef81
  | 4, 0 => 0xfd51f9cbfc352cf9cfcd900dc9058e07c73f08d7c222758ab14063ec959643be7a507a667468f61e73e114747217fcf05037b18f47be3ff73ac6c4241d54aee0
  | 5, 0 => 0xfa756e36f958a164abad09949c5cd5de96dd61e092b9b829710488df6f3b715b6b26a0816451d57b6332a2164d5b25fa46dfc03744e1b4624043909137ea388f1a78234b1788a6380c98d0c7075609f5
  | 6, 0 => 0xfddd4ebaf69a2bdcf0cd2b50dfa37c5bd60d3df1d5226461ca328ef0b693824baba3acda9a98c16597a0435795ae64a98fa8ebf48ba0f7c57eb7b5286d36b2406946c7bd672d59444d33fd2b4766fc9f410672082ab53092218cb662169ce0f104797e60
  | 7, 0 => 0xfea03031e9a78c85df26748bd4369f1ab433ea05ae66e97995a507ef79aa470957380d55534822d2009e3c06
  | 8, 0 => 0xbe37fa2f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | 8 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1328cd6521ad043
  | 4, 0 => 0x5a50149ad0249b56549bda848b4a449250348b50449ad0749c4a24bad284b2d2849ad0549c1684aad28404d65392d254
  | 5, 0 => 0x8b9a802ce2d41d6d16a50b38b5055ac5cc42827140922e6942b38c1a859452812d62d4a16283080a09c5a54945a92ac5481056262882a092d284
  | 5, 1 => 0x8b5280ace2d4096928944b26ad285
  | 6, 0 => 0xc4a2d5218158b9a85052514097128b4c568b506105a928c1a8604a2e695414945a55ac5ac419811735015aca2e6a18158a0c25a4a2d4098128a902504a262894128b5285
  | 6, 1 => 0x116a0c05045061056b28a0c268c1a8305ab16a0c26045aa405411698a15945aa409a51698a26
  | 7, 0 => 0x158b50659460d4198128b548504a2d3154116a0c15aca2d419a516a0c26c4a2d4198128b9a85052516a14128a0c25
  | 8, 0 => 0x128b5065
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xfc00fc0000000000fafafafa00000000f0f0f0f000000000f0f0c0c000000000f000f00000000000eeeeeeee00000000ddccddcc00000000cccccccc00000000c0c0c0c000000000aaaaaaaa00000000333333330000000033331100000000000fff0fff000000000f0f0f0f000000000000ffff000000000000333300000000
  | 1 => 0xfffff0f000000000fffff00000000000ffffddcc00000000ffffcccc00000000ffffaaaa00000000ffff550000000000ffff000000000000ff00ff0000000000fcfcfcfc00000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x217f7148788595654848c8f3d10e39e7aa6dff7bf6dfafbf9bd7fa3bbefeed86a2616f717696a9a69b548a3336fe410400612f410486a88691048031363a4000206161407084812408408833100e016dc9deffafddfb7fdff1cf76edef72fd4c69bf9ecfad67fce3f90ddcdef73c784c499e9e8f8d637cc3f10d54cce730780400000e01040228829104000026304061884cfd2bd0db2f1d10c37229aa62adb3b6616170729c833c0ef2ab3318cf8700206121402084802408008833100e00ffdf9e9ebf8f7b7edbf7bf77cceff1fe795d9e908e8969565964ab75ccc901beffff0840b0f31b333bdeff6f420ad5b7b3b6004030721803380ef22b0208c587
  | 1 => 0x86a2f7ff7f7ef6ede6bb549abff7fe490020f7ff4f7ce4cde4294098bff52e494c69ffbfcfade7fce7f90ddcfff73e784c49ffbfcf8de7fcc7f10dd4fdf73a786188ffff6fdcffefdd31c3f2bdff6aed0021f7bf4f2ce4dce4690898fff52e580000f7bf4f0ce4ccc4210090bdf52a4820217f7148788d957548c8c8f3d90eb9ceebfffffffff7fde7fb5ddefff7fe79
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7feb80000904828d45f9ddde80033e797fffc42c6ffcf7add7fbffffb9a7fefd7fefc0042b34a6adc7fbfdfe9127fe797fefc0042b34a6adc7fbfdfe9127fe797feb80000904828d45f9ddde80033e797fff84284fdcd7add5fbdfffa9a37efdffeb995189068add6dfddddec25b3e7b7feb80000904828d45f9ddde80033e797feb80000904828d45f9ddde80033e7925ff842847d855249493cbfba9a262ad80147ffff6fb7d72ba0622217ffcc18680147ffff6fb7d72ba0622217ffcc18680147ffff6fb7d72ba0622217ffcc18680103ffbd4cb5952380402016ed8018651421940810602854d80990e420a143300001940800200000800000042080002
  | 1 => 0xffffe6bf7ffdfffff7ffffffbdf7fffdffffe6bf7ffdfffff7ffffffbdf7fffdffffffffffffffffffffffffffffffffffffe6bf7ffdfffff7ffffffbdf7fffdafffe6bf7ff9fd7eb6ffeffbbdf7ebedfebdfffffefffffbfb7f76f5fffdffdeaebde6bf7ef9fd7ab27f66f1bdf5ebccfffb9951c94ecbdd6dfddfdee2db3efb7fefc0042b34a6adc7fbfdfe9127fe79
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x288300000014414000000a204000000510000000010828000000840400000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x50840000002841c000001420c000000a105000000488400000024418000001220a0000006108000000308380000018418000000c20a0000006104000000308100000018404000000c2000000005108
  | 2 => 0x2888400000134414000009a208000004d1000000024882800000484200000022210000000e105000000708200000038408000001c202000000e100000000688280000034408000001a202000000d100
  | 3 => 0x20031028000e028814000701240a00038062050001c031000000e0148140007004400000340a2050001a031028000d018800000500c40a0002805205000120310280006008800000011a20a000008c107
  | 4 => 0x6a80405182b5402018c14280701460a1403806305001a204900000d100881400468904000023006207000aa0910400051008814002681440a001340920500090049000001223081c000909a40a000480d200
  | 5 => 0x2326a004610d502448300
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 64 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 25 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 25 0 = true)
def wireS (i : Nat) := if i < 25 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 25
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
  | 3 => 8
  | 4 => 18
  | 5 => 122
  | 6 => 278
  | 7 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x9aeaffce771a23fc5efd7fd948fedaee2b13277d24c81f391cdd670b03cb4683
  | 4, 0 => 0xf8c59436ea954349de05a6d7bcce18a6a0a53553983f4b01980e74398888913074ffe0cc743d98675c20f4445528877a48fedaee46224f5934dd1ea432999ef521eb93a4087581b8
  | 5, 0 => 0x94a6f5e291bce4938f9a3f028f6a1b4f8cfcd2e18ca0f18d8baa547f88c3306b86c5ca7b8340f92681800d8d7cdd99aa7c69d69e79885aa97752a99973f5a7486d73a8186a3d64cb682b8c8066debdb76639add264ce90d264b38f6b63992f02629341ca61f4ec645f42b7935e32612c57380d55570516f3551870a153f2f233534822d24aeb0cad4a3aafb648bd0ec046224f5944f05df044de826242ffc94e42908cb53e3d576b3dc1fb6939d210e6378b5b4d357776d331b8b06f31a32fb0307798f62abe6a7f2a87a162296b45f6210956171f41a36d1ecbc9161e537da91dbf46541c4f19151bf1d27713dbf3a512886dcf1191bb310593eb72009e3c06
  | 5, 1 => 0xfea03031fe50c894fd03a90afabf9807f8c18c32f7f555c9f5e908a1f217ff8bf0af0d2bf00f62f4ef526e98ebaadde7eb9ba22aeb21094ce7fdaefae7282a1ae5ffa325df26748bded96d6bda06852ed70d37b9d6169aabd504c789d4369f1ad1e92ba8cfaf0208ce6897e3ce57fb1bcd8bc4b2cbec53b9c99bda2fc749dfd6c7257505c5dfa0f2c5a73afdbf34053ebe37fa2fbbee9c80bba20bc7b9f18d11b433ea05af9cf417ad9ee842ad890f9daca3a6a2a8b5f871a7d02430a5adad8aa444bb2aa182c2a2a149a83d9e5f385f9ce04ebf9b935cf99b7853b19abdd8199a76d5059788692e
  | 6, 0 => 0x394ccb2a38df7535362a8dac35fa1eab353b4ef334ec67c2348bb18c320a342831d4b28031a48ecd309c95f22ea51b152ea20c0c2ca400372c7652422c5e8c5d2c0dce5c2babcda02b3132c32b0d66412a0fc287293cd6652826c38f27c3567e2759ff1526c52342254cebe225020e8a23d36bfb23ba810b237a15232338359e2324783e21ee7052219fd3d1208ae9a01f8eaa8d1f8422301f4b03c71be875bd1bb7b1301a89ccf818986c911885aa2f149ed51c1488fc7712c11b5312aa5a2f0ebbfbeb0eba6fac0d2a44910ca2a6980c63ee900b87d7e60a9606e10854d8be0656cce9062d6bb7049028ba0466bbfe042f5fe20278408b023a6f200183c7bc
  | 6, 1 => 0x78dcecae78510e2974a02f74748d6e3673cba30a716c608b7024d30c6fecdc806fa636df6f6e54b66ec4ce346e26c7376c684b976a8d056667358bf166c085396630511865f0d95863faa34d61a2ebdf60b5e2175fa4e00a5f1c80cb5ef542a35e4eb7945df7025d5b059c215b0103e757a255275798cfaf55a44952559ac3da55275d2a551612a5543ebfe051d767954ff499104dee19bd4dea62284de77d124d03d9784c949cdf4c93ebb04c5761014c4466bb4bf00de84a35903249fc9ef749754e59494412a848a4012d46f169e4458563d6455c4e6244f35e0f43bd36204377121c436637cd41682bf8402b24643f7b86fd3f19cbb63e68ca9d3afe4ed2
  | 6, 2 => 0xae3c2676ada9211dada40802ab269cd4aa4c3bf3a98fc860a9356053a660e524a63b682aa5976d23a54359cda4c1e843a487eb0ca462d94fa0980089a08b3c129f7259fc9dd810679d6bddf89d5ba4a79d12e0979cfa0b859c347dee9be856d19a54b4299a00091c999e4f2c9856a85496a501b796101e9995a507ef93b058d49350484592cc950e9249d6728dd615a88d6037328cac9cbd8b841db78a4dddb28a38227889cc1509898611e28768a0d386e1a9d4856a94fe853bdd5b84e91da984bf332e83db9f6d82a79fab8160e3c1814bf2d8808739c87ef232a27e3f04817d2d85b37c40f8ac7c2f5f037b45b70c7a4f19fe79f9483879eb2fb879885aa9
  | 6, 3 => 0xeaf7823ee97d3298e77f26c3e705041fe237ba0bde027222dbed3bd2db97cad8da12879fd9ff597bd834293cd48252e6d2b20c74d2a30516d163b58fd129852fd106ff79d0a4f941cf7fb46ecf5563d5cf2b795ace19c9ceca35655ac9927d75c80631dac7f2f4aac673e01ec56ee521c4658e64c443d56fc4164757c2ca7b6fc223d98bc08df127be95a0dabe37fa2fbd1595acbc20cec5bc1088e0bbea86bdbb37aaadba32d5aeba127d0bb9c319b6b8595630b83cbd2eb78d1fc7b6a84430b662937ab61d8631b5086576b44cd2abb3d7fb05b3d6abb4b39fddf2b39d3544b33850ceb23ef9d3b1a1d21db12b3d9bafb1bdb4aee4ab0bae9d45baae48cb54
  | 6, 4 => 0xffa63170fcfab673fc0288c6fa8717e3f90acbf0f79a9562f6fbe5ccf5fa1a61f5251976f3fc0e8cf2de5bacf2db7d0af15e293df0ee8578f0dd7135ef4ce10dee476d15ee11571fee0c3e04edf84320ecfe9af5ecf58e13
  | 7, 0 => 0xec3bca35e4cd9e1ede5f2465d124f02bc5ee96e7c3c729e0be37fa2fb393d88ab2771baab0753b33aa8f4c3ca8e9d731a716f0c19eaa5b90903cc33f8ec343588b01ad9d71399c1b63faa34d57ee7252491ddbe045025efc3bd8c2aa37e8d8272f061eb42dbe91351f3caa081e8d0ca1153c135015328dd80b87d7e6048b280d00fff5f6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x61324509126842
  | 4, 0 => 0x184f60fe6ce0e7a7cc2f0d84b9f2a8ce
  | 5, 0 => 0x40693b288ecec00e11dbe051c90a2426246711a521664cb41364dca552292360e3c9b97a1d9b726e82163c0de384a853327a35c26351601f
  | 5, 1 => 0x17bb6e490c40ed1a120801da624d509002b5b1e8c61cc082299b66f15f2208e441d94fd5141af594a68e9d320885aa51af1322
  | 6, 0 => 0x40001012a04a81482408338b810508444810468319020c3264690a810438091040831c502408104a01045c18704006011140456044008aa6
  | 6, 1 => 0x1c8170c084c8810c08e200a75205383951c46b84ae380419526441202604009044d4091264ca608098ab321919146550090c7170e1c901a8
  | 6, 2 => 0x1a0438144a121d2c043151a19124021c19148b0306386422e228cf870c09024021c881180901c38b8c8f500022c462d71108808912259886
  | 6, 3 => 0x4045023506448146c410e407471c08184825c08c951a38a82048112b022488812c422446ac3a40264c8632817231c048a3020900f1c1408e
  | 6, 4 => 0x11a0690324507012e0a706195cb94070e01191
  | 7, 0 => 0x5000000000202800a00000001828000182800a0000200142820008005
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_218 roots_218 7 s ws hint
  | 1 => checkCutEntry dom_421 roots_421 6 s ws hint
  | 2 => checkCutEntry dom_495 roots_495 6 s ws hint
  | 3 => checkCutEntry dom_604 roots_604 5 s ws hint
  | 4 => checkCutEntry dom_633 roots_633 5 s ws hint
  | 5 => checkCutEntry dom_669 roots_669 7 s ws hint
  | 6 => checkCutEntry dom_679 roots_679 6 s ws hint
  | 7 => checkCutEntry dom_688 roots_688 5 s ws hint
  | 8 => checkCutEntry dom_694 roots_694 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_695 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_218 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_421 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_495 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_604 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_633 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_669 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_679 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_688 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_694 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_695 goalM u ys) : RunD dom_695 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_695 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 20 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 25 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 25 → Z 6 i = true := (range_split z6_0 z6_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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
def RootG (s : Nat) := ((roots_695.map (· &&& dom_695)).sublists.all
  (rootCheck dom_695 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 9 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_695 roots_695 goal_695 9 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_695

theorem low_695 : Lower dom_695 roots_695 goal_695 9 := S_695.noCircuit

def dom_696 : Nat := 0xffffffffffffffff
def goal_696 : Nat := 0xc333c1000fff0d00
def roots_696 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_696
def pairsG : List (Nat × Nat) := [(2, 10), (45, 47), (4, 20), (32, 40), (33, 49), (59, 63), (42, 46), (3, 11), (5, 21), (2, 18), (43, 47), (54, 62), (41, 57), (32, 48), (6, 22), (9, 11), (61, 63), (3, 19), (44, 46), (30, 62), (9, 25), (60, 62), (14, 46), (0, 16), (38, 46), (15, 47), (55, 63), (37, 53), (7, 23), (31, 63), (0, 8), (36, 52), (58, 62), (39, 47), (1, 17), (50, 18), (28, 20), (29, 25), (51, 19), (54, 52), (41, 40), (59, 27), (42, 10), (29, 21), (28, 24), (60, 56), (30, 22), (43, 11), (55, 53), (30, 26), (54, 22), (58, 56), (14, 10), (59, 57), (15, 11), (61, 53), (55, 23), (12, 8), (44, 40), (50, 48), (31, 27), (51, 49), (58, 26), (60, 52), (61, 57), (31, 23), (9, 8), (42, 40), (58, 63), (0, 18), (2, 19), (32, 49), (37, 47), (9, 27), (34, 46), (44, 47), (1, 19), (51, 63), (33, 53), (43, 63), (0, 10), (3, 23), (60, 63), (12, 46), (35, 47), (2, 11), (33, 57), (38, 62), (5, 53), (0, 24), (3, 27), (42, 47), (36, 46), (1, 11), (0, 20), (32, 52), (45, 63), (14, 62), (41, 47), (5, 23), (6, 46), (29, 63), (54, 63), (1, 25), (36, 53), (32, 56), (4, 22), (44, 62), (6, 23), (30, 63), (9, 57), (28, 62), (7, 47), (0, 48), (1, 21), (39, 63), (50, 62), (14, 47), (0, 17), (4, 21), (15, 63), (2, 22), (42, 62), (13, 47), (0, 40), (4, 52), (38, 47), (2, 26)]
def r1sG : List Nat := [0x2, 0x2d, 0x4, 0x20, 0x21, 0x3b, 0x2a, 0x3, 0x5, 0x2, 0x2b, 0x36, 0x29, 0x20, 0x6, 0x9, 0x3d, 0x3, 0x2c, 0x1e, 0x9, 0x3c, 0xe, 0x0, 0x26, 0xf, 0x37, 0x25, 0x7, 0x1f, 0x0, 0x24, 0x3a, 0x27, 0x1, 0x32, 0x1c, 0x1d, 0x33, 0x36, 0x29, 0x3b, 0x2a, 0x1d, 0x1c, 0x3c, 0x1e, 0x2b, 0x37, 0x1e, 0x36, 0x3a, 0xe, 0x3b, 0xf, 0x3d, 0x37, 0xc, 0x2c, 0x32, 0x1f, 0x33, 0x3a, 0x3c, 0x3d, 0x1f, 0x9, 0x2a, 0x3a, 0x0, 0x2, 0x20, 0x25, 0x9, 0x22, 0x2c, 0x1, 0x33, 0x21, 0x2b, 0x0, 0x3, 0x3c, 0xc, 0x23, 0x2, 0x21, 0x26, 0x5, 0x0, 0x3, 0x2a, 0x24, 0x1, 0x0, 0x20, 0x2d, 0xe, 0x29, 0x5, 0x6, 0x1d, 0x36, 0x1, 0x24, 0x20, 0x4, 0x2c, 0x6, 0x1e, 0x9, 0x1c, 0x7, 0x0, 0x1, 0x27, 0x32, 0xe, 0x0, 0x4, 0xf, 0x2, 0x2a, 0xd, 0x0, 0x4, 0x26, 0x2]
def r2sG : List Nat := [0xa, 0x2f, 0x14, 0x28, 0x31, 0x3f, 0x2e, 0xb, 0x15, 0x12, 0x2f, 0x3e, 0x39, 0x30, 0x16, 0xb, 0x3f, 0x13, 0x2e, 0x3e, 0x19, 0x3e, 0x2e, 0x10, 0x2e, 0x2f, 0x3f, 0x35, 0x17, 0x3f, 0x8, 0x34, 0x3e, 0x2f, 0x11, 0x12, 0x14, 0x19, 0x13, 0x34, 0x28, 0x1b, 0xa, 0x15, 0x18, 0x38, 0x16, 0xb, 0x35, 0x1a, 0x16, 0x38, 0xa, 0x39, 0xb, 0x35, 0x17, 0x8, 0x28, 0x30, 0x1b, 0x31, 0x1a, 0x34, 0x39, 0x17, 0x8, 0x28, 0x3f, 0x12, 0x13, 0x31, 0x2f, 0x1b, 0x2e, 0x2f, 0x13, 0x3f, 0x35, 0x3f, 0xa, 0x17, 0x3f, 0x2e, 0x2f, 0xb, 0x39, 0x3e, 0x35, 0x18, 0x1b, 0x2f, 0x2e, 0xb, 0x14, 0x34, 0x3f, 0x3e, 0x2f, 0x17, 0x2e, 0x3f, 0x3f, 0x19, 0x35, 0x38, 0x16, 0x3e, 0x17, 0x3f, 0x39, 0x3e, 0x2f, 0x30, 0x15, 0x3f, 0x3e, 0x2f, 0x11, 0x15, 0x3f, 0x16, 0x3e, 0x2f, 0x28, 0x34, 0x2f, 0x1a]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x90909080808, 0xc0c0c080808, 0xd0d0d080808]
def goalM : Nat := goal_696 &&& dom_696
def NN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 112
  | 7 => 112
  | 8 => 64
  | 9 => 12
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6265c393
  | 5, 0 => 0xf9b090b0d2c9b237bc12c2a5b3d5632eae774f5badb5ccd293d7ad0491869dc678372f92439e5536325c0210280bcf681da62ef409f9ebf3
  | 6, 0 => 0x8e2d8ac78e0a1d988da157de8d04aea08ca03c838c56b9e18a2f16c0833bb76a82c13d117ba536437b3832d67686e2bd6f1024c86e39658a6d3e652b6bc5949c6867c821681a28b267cb503562be5fcf60a27afe5ec2e5e35eb484ae5cf6dc3a575012125125728d4f2282764bb041584b62a1e9499a16ff47c62a5c4729811e45be9c244542a12544de27224453e93e3ed9f0113d6089e839ae205f33d88edc334104753289bc0c2ee599f72c76b1492919605f27accb22276337a9241a31e32389e042227c61fa21a84b1b1f6891861edb3dff1d27da481c16ad4f19a4c687191711dd154e359114ba7e18140cd7d112961aa312487b3401ea8c6a003728b3
  | 6, 1 => 0xf95df659f71c263cf6b7b41ff5481785f49d0d12f15a71c5ea32ab67e6d49d4be69d1e8ce50b0adae3ff3845e001b11bde3f0461ddaeb2c0dbcd1d99d7e394e4d58e0269d58b7cf0d55f21b3d54062fad4e524d2d43ad502cebcaa6dce31aa4fcb49a715cab9f29ac747b17cc35adc73bf531c31bf01e8c3bdce87a3b8c8f698b55119eab4eb524ab382c8d7b18a8c33b140f8baa9634364a65ce006a4585835a17f75ed9fd19b9f9f3b9f4e9b7438c9986fbe0c958ad07594ae820191ab4193
  | 7, 0 => 0x8672c07c836650848103242c7d4c0a557c63c31b7b9a96c57a8917a67a60d30475e7a58472ab5f4f6f0ca5486cd7fb416ca5bfe46b38251d6ae3ca936a962b24699a193f694c79d0676ae4a9670425a964127297609f6f3f5f83829a5f71145f5f16df6a5c9d79a65047ce894ee29ddf4d87af204aa6e21448470d1747ef23c54262b01740811af03c5fea2a3bb697c33899b8e137b4a22a3710c81936d53e1734ee4cf733bdd48c331d43ed2f9284142b8126612865573227f8358b260e84521ff874121d269b9f1ba9074c1a60a271194a9f681836c62e11ec669b10fafe6d0cd40863063edf00039a82b7037c7fb6011b5cc600cc52f7007eb3880061fd13
  | 7, 1 => 0xfda91ba8fcecae0df6b5bc52f6a34e17f5f84328f1b84c83f054a301e9d0ea74e90cd831e74263fce67b3ab7e5318963e31903d0e1060982e0b86a13df1c9f79dd9cd541db14644eda98694fd8c0442ccb0fec2dca53a6a9c794af50c48ef4f3bd40be0abc1d3206bbcf9297bb8e6e19b30f2403b1918fb0b1598d50b051914dac7a27b3a6e386d1a214873fa098813d9fde8e619857e68e979436cb9703e52a96cbe2ca952250039309a0c391331d7a8aa2abe889f2d53c898f820a8786dcb9
  | 8, 0 => 0xfa359d84e6044e4be4386609dd44ebefd7b87841cdef810bcd52d7cdcc669043cbd6d1cbca5b3b4dc060a091bf1a8222bdbb1f5cba8fd8e1b5e0fc76b2c52d47b2a876d2ad8c8e58a8fc36119b94a72a98d247e097e4107296221b2195d47bb295a7016592fee3d292a93537924276378dbf9f568c0b847c8bf916418ac1d32888a3b6dc6e160c566bbf6b7e679e3ab863d8096f63a0070f529686344b36c4a049dab08a4864ec2d46e757da4488eff63c394efb3bd5fbc939086759376a4f6936209e152dadaeb82ce9fef52c59ad5424f1d90e21f40ce01f1e75001cdca4e31b92f38f19b15e6818bc18ae1658ec5611c9fc5911b98b4508012779022dc36b
  | 9, 0 => 0xf92dd199df3078b4d43a869fba47a138b749d50ab4743d2a8f8b65ae62a89ff7481af57144efaef63e51fe3b3d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x82dd8a24
  | 5, 0 => 0x202744301ac06ec511859705fba3eafd3a2180960bf468862c87ec5119586fd11918b05fb14455602220301ac87e88d8c57e8880c04b05fba628965c17e5462c37ed910c5
  | 6, 0 => 0x80e911b180da03f4688c8b69701d1f320d9fb14688c81680fd1a23031a03f688d10c680fd7151801a03f747cc80680fd89b2c11a5c07e70a8c680fddba707da0234464603680fd1961821a03f4454608680fd8a23055a03f68c51156
  | 6, 1 => 0x80fd1a21c31a03f5c8c78c68d11fba62899fb64688602680fd11a2a31a5bf3254602680fd8ac4629a5c07e7cc84680fd1213231a5c07eb8a8b67ee98a23605a5c07ee8f98680fd8a23251a2c07ed910c67ed98a22a09a5c05c546036
  | 6, 2 => 0x80fd8a32c1da03f6288a87680fdd383e65a03f6cc5113688fdd223631a03f5e88c95680fdc313255a6407ed8a8c680fdd313649a23f4688c8c680fdd313259a03f6c8cb0c680fdb222a31a03f568d10c67ee98a232099fa236546026
  | 6, 3 => 0x88fd1a21821a5c07e60a8c680e98a2320da0223654603680fdba23631a5c07ed0a8c680d91a2180da5c03254603680fdd1f3619a03f708cc8c680fcc951801a1407ee910c67eb91a21809a3c07ec5115680d98a22a0da03f7488c8c6
  | 6, 4 => 0x7e8d11b1805a02e4688603696fdb151809a2c07e88c8c67ec51192a09a03f6c8908c692fd823446da03f588c60a680fdd2d4431a03f6288c84680fdb314451a03f446ca8b680fdd3144619fb6628d101688fd8a23611a5c07e64a8b6
  | 6, 5 => 0x80fd1992c31a03f62b5104680fdd223431a03f4464a8c680fdb2f4455a03f4a8d10c680fd61b2a319fa3446460268d11fa34431a23f74c5119688fdb234431a03f5c8d10b680fdd314439a03f446ca0c680fd1191825a5c07eaca8c6
  | 6, 6 => 0x9701b15180da0314464a83680fdbb14465a03f74bd119680fdc1b2a31a03f6c54600680fd8a44689a6407e64a8c688fdab14689a03f746cb0c688fd8a3441da1407e88a8c696fd71518099fba446c602696fdd1f3209a5407ec51196
  | 7, 0 => 0x9701fb146644bc07ee58a34465e5c07ee98992ae0203f628d10769701fb3628ccbcb80fdb232a31e03f74c56a236e0203f70c51996012e03f62a8ab009701f952031a5c07e6ca8c12f01fae4688d8c70101fba6288cb0080fd19b2c3180407e88d9518d2e03f62b8a8c7
  | 7, 1 => 0x80fdd23446c63cb80fdd233e65e5c07ec4c9522f1a23f628d11b79701fba466463c47ed98a3446dc04b80fd18d18c0203f74c56a269701fb146543b809701f951821a03f78c572c46f2e03f6cc519379701fae46304b8080fd7234431a03f62b542344f01fb15a8d10c7
  | 7, 2 => 0x80fd8a3365863c07ec511b2a31e5c07ec4f992af2e03f66c4c9570101fb1586cab008d11fb14689a5c07ec4c9518f01fb15cb118c7012e03f3e6c230088fdb314689a5c07e6ca8c08f2e03f3c6ca8c780fddba70c51b807ec51a23605a5c07eb918c14f2e03f6c6ca8c7
  | 7, 3 => 0x9311fb14688dbcb80fd1a03631c0407eb119b18d2e03f6cc4a9370111fa3446c630080fdeb14689a23f628d11b02e0203f74c4d966012e03f64c4ab4b80fd71b2a31e5c07ec4a9018e025c07ed8a8c69701fb1466423809701fb13a5580407ec51992cc0203f6288c956
  | 7, 4 => 0x80fdd314688cb8080fdc233631a5c07e8cc9518f01fba70c519979701fb1463463c07eb51a23631c04b80fd71518c0203f7488d8c60101fb6628903009701fba3e6580407ee9c1f36d01fb15c8d10c79701fa332304b8080fdc313655804b80fd8950ec0203f4688c8c6
  | 7, 5 => 0x9701fb15c8c538080fd8a3443980407ec57231ed01fb64688d8c70101fb1446c23447ec5823446dc04b80fd19c18c0203f468860860101fad468863407ed98a33659e03f6cc511b2af01fba628cd86780fdca3446c63cb80fdd1b2a31e5c07ed98a02af01fb14688d857
  | 7, 6 => 0x101fb64688634b80fd99b2a31c04b80fcc9518c0203f5cb118c60111fba6288db407ec56233e6de03f628d11918f01fb1588cd8c70101fa236304b4b80fdb31465dc0447ec51a232d11fb14688d8c7012e03f4c8c630080fdb31465980407ed98a22ad2e03f46546087
  | 8, 0 => 0x9701fb1466ca8c80101fb15a8d11b700025c07ec57156000203f74c511b6012e03f5c8cd8c700025c07e6ca8c600025c07ed918c6000203f628d11960101fb14688d8c7012e03f628cf997012e03f628d01b7000203f62b119b6012e03f628cc8c7000223f628d11b6012e03f62b8d95700025c07ed98956
  | 8, 1 => 0x9701fb6628cd9580101fb6628d11b7012e03f748cf9b7012e03f626ca917012e03f748cd8c7012e03f6cc51a07000203f62b51a26012e03f628cd89700025c07eb918c60101fb9628d11b7012e03f74c4d957012e03f66c519b7000203f70c519b600025c07ec5187600025c07ef98a36012e03f628cc957
  | 8, 2 => 0x12e03f62b918c7012e03f6cc5195700025c07e8cc8c600025c07ec4a9060101fb15c8d11b7012e03f628cd847000203f628cd966000203f6288d9569701fb15c8cf9b8000203f6cc51a26012e03f627cd957012e03f66c4d9579701fb15c8cd8c800025c07ec4c956000203f62b96236012e03f626ca8c7
  | 8, 3 => 0x12e03f6c8cd8c700025c07e8c6086012e03f6278d957012e03f6cc4d9570101fba628d11b7012e03f74c51997012e03f466ca8c700025c07ec518d60101fba70c519b7012e03f62b94a3700025c07ee8f9b600025c07ec55236000203f62b91a26012e03f62b919f7012e03f466c6097000203f4688d8c6
  | 9, 0 => 0x9701fba628cdb809701fb15c8d804b80fd19b18d2e03f62b919b7012e03f626cab009701fb6628da5c07ed98a336f2e03f628cd9570101fb14688db4b80fd8a33e6dc04b80fd8a332d2e03f628cd8c7
  | 10, 0 => 0x25c07ec519b6
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x11111111ffffffff111111115555555511111111111111110f0f0f0f0f0f0f0f0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a050505050505050503030303ffffffff030303030f0f0f0f030303030303030300ff00ff00ff00ff0000ffff0000ffff000033330000ffff00000000ffffffff
  | 1 => 0xc0c0c0c0c0c0c0c0bbbbbbbbbbbbbbbbbabababababababaaeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaa00aa00aa00aa0055555555555555555500550055005500373737373737373733333333ffffffff33333333333333333300330033003300323232323232323230303030fcfcfcfc30303030303030302222222222222222
  | 2 => 0xf000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeee00000000ee00ee00ee00ee00eaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0e0e0e0e0a0a0a0a0ddddddddddddddddcececececececececececece0a0a0a0acdcdcdcd05050505cccccccccccccccccccccccc00000000cc00cc00cc00cc00c8c8c8c8c8c8c8c8
  | 3 => 0xff00ff00ff00ff00fefefefefefefefefefefefefafafafafefefefef0f0f0f0fefefefeaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfc00000000fc00fc00fc00fc00fafafafafafafafafafaeaeafafaaaaafa00fa00fa00fa00f3f3f3f3f3f3f3f3f2f2f2f2f2f2f2f2f0f0f0f0f0f0f0f0f0f0c0c0f0f00000
  | 4 => 0xffffffff33333333ffffffff00000000fffffcfcfffffcfcfffffcfcfffff0f0fffffc00fffffc00fffffafafffffafaffffeeeeffffaaaaffffccccffffccccffffccccffff0000ffffcc00ffffcc00ffffaaaaffffaaaaffff5500ffff5500ffff0000ffff0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xbbe7ffbaf72f1ae696527834f2fee38db2e2bf12d22d08e086127010c0ec620d30c28f00d20d08a086003010c0a4200c96564284ee73f6fc6828874d4092b6f9040040040800821c4028870100109460861440842c72f65c6828874d001296f1861000000c32a45868288649000206e1000440842452f20420208344001294b096520200ca2104f84808040940802249bbe7f6bee76b52e61252593472daf39d92464284e66352e4000001044092b29910464284e24152a4000001044090b018f2df17d8f7f375e0290500cedd826b9dffef5f9ffffbdfec06508506dbd6f7dfbbe75f9ff76b5be406500104dad6f39fbbe7f4ba672b12661252583472dac385
  | 1 => 0x4129305200800002115740823748480039cfcfadf75ffba7b7e1bb76feb7b5be298dcdad355efb07b7e1bb76be3795b68f1d40ad2d72f75f79e98f6f3e1397f3090d40ad2552f30731e18b663e1395b2090040250000820710e08b2022119422f6f2bf52daad0cf8ce1e7499c1ec6a4d0420a802080c0818c61a7411006c0040bed6cfadfb6d5ffdce883d3dc8b5b35fbbe7ffbff76f5be796d27934fafff39f38c6cfadf34d5ba586803934c8b5b11e0800c825000c0a0586803930003590022884cdad314c5b058680393488359116aba1bd3b152e094396d27830ba6f438728808d29110c09018680383088250106080440ad214053050080092408119112
  | 2 => 0x920a823000c080396d27830226d0002cf3d70ff2df2f75f79ffcfef3f5bdff34d1d40ed2dd2f71f79ed8fef3f139df24418004508d0e51969ad87cb0d011c720d2060270800821f50facf2122599462492d70ff25d2f30731f7cbe63f5bddb24929307b0180010311d748a23f494902490900690180010311c508a23f010902f7fbbf52debfacfaff7ff6dbf7ee6eedc73d70d62cf2f65e797fc7cf375adef1441c40c42cd2f61c692d87cf05129cf0d65a0240cab1a4f8692d86cb45802e69c73930520cb2a45a797fc6cb374a4ee1441800400890a418692d86cb05000c60052020020800801a507ac60122480460412930520492a0023177c2c2374a4ca0
  | 3 => 0xd20e827080c8a1fd6faff31227d9462efbdfdff3dfeff5fffffffffbf7fdff76dbdfdff3ddeff1fffffffffbf7fddf66db9bd7f19dced1bfffffffbbf6d5d764d1d49ed3dd6ff1ffdedafefbf379df2efb9bd7b1dbead5bfffffefbbf6f4fe76db9bd7b199cad1bfffffefbbf6d4d66441809411894ad19edada6cb8d250c620d20a823080c881bd6fafe31226d046269adfdff35defb07b7f7fbf6bf7fddb6490de0ed25d6f307b1e7fbf63f3b9db20920e827000c8a0796f2fb30227d942279effffff3cd5ba797d779b6fffdf91e69adfdff31cc5b0797d779b6bf7dd91669a9bd7b118c090397d778b2bf6d49064008a06000840003918778b225290800
  | 4 => 0x7cdecfedfbddffbdefadbfffcdb5bd7e44180b4598d4ed99edada7cb8d253c7aefb9bd7b1dbead5bfffffefbbf6f4fe76db9bd7b199cad1bfffffefbbf6d4d660d30a863080ca81bfffffef9266d0c6269bdfdff35defb17fffffbffbf7fddb64d1de0ed2dd6f71ff9efffff3f3b9df2c739b0720cb6a45bf9fffefb376b4ee14418a0600894a41bf9affefb25290c600530a0620804a01bf9fffef926690c60091de0ed2556f317f9effbff3e3b9db20430a862080c281bffbf7ef9246d08600010a06000042013f9af7af924290820
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb2c61688e623126edf5efffcd092e38db2020600c201002cce1e7598c080620d30020200c200000c8e083190c080200c90424280266112ed7e7ab76c4092b299900042802661020d567ab7204010908980404080246112e17072866c001292918000000024211260505286480002828100404080246012c13060826400129090900202000201002c4e1a35084080220992c65688666312ef7f7eff7c5092f39d90424280266112ed7e7ab76c4092b299104242800240008d2e2831244090301822c61508c10250e2a98548dc988263145821001438390d0c06508502434484cb100000002021000c065085004000808982c41488662312665356de7c5092c385
  | 1 => 0x4f39bc7f189ead1201044003376d4c6279ef73edef76fbdfbfe9bbf6fe93b5be69ed71eded76fbd3b1e18af6be1395b6c9ed71ed2d77fbf371f38e6e3e1397b349ed71ed2d76fbd331e18a663e1395b2492960e52c74ab1110608222261194a2b6128e12d289042cce1e7599c1ec6a4d94108a121289040c461a3501416c0849b0c64380c34140adeebb3dbcc890331db2c65788e76352effffffffcd892f39d30c64380c340408daea939b4c890311c100042800240000d062831204010100820c44180c1404081a0a108b488101114a2841508e5235262d1d7ced89802c38520840100c1004000808108908800010400c441800140408120a1082408101110
  | 2 => 0x4d39a877189cad1000000003276d0c62cffdfdff3dfffff371f7ce6f3f7fdff34dfdf9ff3dfeffd331e18a673f7f9df24d39e97719dced9120a100032f6d1c72cd39e8f73cfdaf1150728623277d9ce34ffdfdff3dfeffd331e5ca673f7fddf24fbdbd7f199eed12018548033f6d4d624dbdb97f199eed12018108033f6d0d62ff3bbe7ffebfbf7edf5ef7dbf7efeeefcf79fcff3cffbff37176c66f377fdef34d79e8f73cfcbfd130608267277f9cf2dd3baa771a9dad3c4e1a350b67ed2e6bcf39bc7f3cbfbf725156c64b376fcee34d39a877189cad1000000003276d0c62cd39a8773cbdaf1050528603276d8ce34f39bc7f3cbebf521144c243376fcce2
  | 3 => 0xdd39eaf73efdaf1d567ab723677d9cebeffdfdfffdfffff3f1f7ceffbf7fdff76ffdfdfffdfeffd3b1e5caf7bf7fddf66fbdfd7fd9deed93a1a54893bf6d5d766dfdf9ffbdfeffd3b1e18ae7bf7f9df2efbdbd7ffdbfff72d1d7cedbbf6fcfe76fbdbd7fd99eed1281854893bf6d4d666d39a977999ced1080810083af6d0c62cd39a8773cbdaf1050528603276d8ce36ffdfdfffdfeffd3b1e5caf7bf7fddf66ffdfdfffdfeffd3b1e5caf7bf7fddf64d39e8f73cfcaf1110608223277d9ce27fffffffdbdeed9fafad79b7fffd7d7e6ffdfdffd9deed93a1a548b7bf7d5d766fbdbd7fd99eed1281854893bf6d4d666fbdbd7fd99eed1281854893bf6d4d66
  | 4 => 0x7dffebf7dbdced9daea939b7effd3d7e7d3beb7799dced99aca92183af6d3c7aeffffffffffffff3f9fffeffbffffff7efffffffdfdefff3f9af7affbfff7f76effffffffffffff3f9fffeffbffffff7effffffffffefff3f9effaffbffffff6effffffffffefff3f9effaffbffffff6effffffffffffff3f9fffeffbffffff7efffffffdfdefff3f9af7affbfff7f76effffffffffffff3f9fffeffbffffff7efffffefeff6fbf3f9effaffbebbffb6b7defffbd7cff6ffffbf7ffdfdff7b7da7deffebc7c6f2f3f9af7afdbcbb7b34
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1083000000084100000004204000000210100000010800000000002c00000000140000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x308080000018400000000a216000000510a00000028840000001441c000000a20c0000005104000000288100000014400000000820e000000410000000010858000000842800000042100000002107
  | 2 => 0x50830000002840c0000012216000000910a00000048840000002441c000001220c000000610b000000308500000018420000000c20e0000006106000000308280000018410000000c2060000006102
  | 3 => 0x24083800001204180000090206000001210a0000009081800000484040000022214000001010100000080800000003840c000001c204000000d1020000005085800000284280000014210000000a107
  | 4 => 0x4031038000034440c00000a820e000005110b00000280848000014042000000a020c000005010500000280820000012442c0000092214000004910800000248838000012441800000902160000048108
  | 5 => 0xc0490380006014820000300a40e000180220b0000c0110300006008800000289041000014482070000a03105800050188180002808400000085420700004281040000212482000010904100000806208
  | 6 => 0x14029038000a0148180005004416000280220800014011038000a008818000489040e000240a20b00012051030000901882c000480c40c00018542070000c281040000612482000030904100001809208
  | 7 => 0x20031000001001480000080044000003810200000142a1038000a1408200005092410000281020000014049040000a02481c000500c416000280620800014031038000a018818000500a4160002805208
  | 8 => 0x2a2810400015140818000a892416000544820b0002a2410400015120818000a80c41600054062080002a031030001402882c000a014410000500a206000280310580014018820000a00c40c0004048200
  | 9 => 0x30031038001614482c000b0a041000058502060002c281028001612482c000b09241000058492060002c081000001602482c000b01241000058092060002c0290580016014820000b00a40c000545120b
  | 10 => 0x900310580048018818002400a4160012005206000900110580048008818000d0a840e000684920700034241038001a02481c000d00a40e000645420700032249038001912081c000c80c40e000600a207
  | 11 => 0xa00310300050014820002800a40c0014002206000922a10380049140820002489041600124482080009224103800491208180024814416001240a20600092031058004901881800248044160012402206
  | 12 => 0xaa081000005502882c002a812410001540820b000a80510580054028820002a01440c001500920b000a8049040005402481c002a01240c0015005207000a0249030005002881800280124100014009206
  | 13 => 0x12a0310580095018820004a80c40c002540520b0012a029030009401882c004a00c4100025006206001280290580094014820004a00a40c001640a207000b2011038005805881c002c01440e0016009207
  | 14 => 0x2b0029038011915081c008a0924100045049206002280290400114014818008a00a4000035450206001aa28102800d5040800004c80c40e002640420700132011038009801881c004a8a04100025450206
  | 15 => 0xc8a00518406450028c18322400c61619120063080c8900318306016124c2c30050a061018028503060c014031858600a018c20300500c60c180180a30b0c00c0518406006028c1800ac80c40e0056049207
  | 16 => 0xd0122818306809018c2c340480c6101a024063060d00a0518586805028c20340281460c19354503060c9280318586494018c20324a00c60c191500a30b0c8a80518406454028c1832280926101914049306
  | 17 => 0xd0a02498306850028c20342801460c1a140093080d0a00498306850008c20342800460c1a124503080d0922818306849120c2c34248906101a124483060d02a2818406815140c18340800c6001a02450308
  | 18 => 0xf0902498387809150c1c3c0480c60e1e0140a3070e9300318387458028c1c3a248a860e1d1200a3070e0142a1838700a018c1c380301460e1a450053080d22802983068d5140c18346a8206001a14049308
  | 19 => 0x2e02c0518397016024c1cb80b00a60e5c058023072e0142a18396416024c2cb20a014616590500a3082c8280518316402028c2cb0050a061058028503062c0122818416009140c183c2c81260e1e12454307
  | 20 => 0x6c8a00518336450024c19b22800460cd9040063004e83003183a7406150c1d3a028a860e9d008543074e80403183a6414018c2d320a00c61099050063064c00c0818017418028c1cba010a860e5d0080a307
  | 21 => 0xac8a00498456450024c1ab22480461718124483088c0922418346049028c22302481460d18124063088c0920318346049008c22302480460d180140a3088c00a0518346005018c22300280c60cd914049306
  | 22 => 0x33a090a860f9d00854307ce02c24983e7016014c1f380500a60f9c01809307ae80c05183d7406024c1eba0300460f5c0140a307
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 77 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 13 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 77 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 77 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 77 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 77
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
  | 4 => 1
  | 5 => 40
  | 6 => 631
  | 7 => 1909
  | 8 => 606
  | 9 => 37
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe5467f2a
  | 5, 0 => 0xfcdafc5bf9f9f297f9014f07ee26ad56e767f1bdd183a743d0fa5571cc91f82dc9494402c398886bbb31bb48b9ef2b5fb1068791a76d80c0a4e00d779acae45492789f0386a6b9bb867fedaf836e16806d2a95986c535e966c26a6366c09dbf464a42a6d5562e54d521229934801184740a4c02d3c9dae9237d0049236c92b6c356f176d30f003a91937a6ec0a1523d008201ad9075bbf9d050c4a650027cf8f
  | 6, 0 => 0x15f3da8e15ded0cf15bbb366159b6ec115868a3d14879d1d13ca4a051212edd911bab9c311b98b4510bfcac910a2480e107eea310f3d55f90e9f8b700e8d5d300e3f7ce60e11f88e0deec1ef0d9d76350d891f440ca40f150c77a0fc0c5996fb0bb1678b0ba3b2910b6304830b47e3ba0b39c2890b09b8fc0afa444b0a1651ff09976d2f096b28b608e9be3308c7e3560857a162082091dd07cd808207c253a6075bbf9d06e865fe06e6ce1c063edf000527b92c051813c803f4014903eb8ba002ca547e02c7cbc402805dc2026da09c02382bd9022dc36b01f59c4301ab114101761aa0011b5cc60100c32200b29abb0084c8220073d3eb00605b6800557796
  | 6, 1 => 0x2c7195702c59ad542c043e142bf4dcc22b01f8d62ad002712a5c1c0d29c4b9f829c3d166291b89fe28cdea8f28946426286557322851ef90282e1f432822b402281dead727b0d718276814ba2754be812624d3cf25825071244cde4123dcb58523a8da9423a0a8db238869a0238352f12351dde22251260321f40ce021e96a2321bf31e4214336e51f8f9bdb1f1e75001ee64dd81e767a311e2da1691d9e68a41d7e9edc1d7c74c71d036d8e1cdca4e31caa5f3d1c83b0bc1bf8a96d1bb6f4951a6e3fb71a60a2711960aeba19542ae21889608517e2f9a817da716e17d80de417930e011759485c17120dba169df24f1678d0541658ec5616157d2215f51c06
  | 6, 2 => 0x485792744801362f47d5f5004777208d45fb452c454940e945392c99446451eb445cd45843ff68d84395702a42176f7841d90c1240dc31893f278f803efc49983ed39cd33e99dcfd3d4e1bad3d3ac7123ce158183cc348ea3c5dae1e3c394efb3bd5fbc93af777873a7af62a39feb9dd38f1272a38d4220938d3a31e38802c0f376c351d3713fde13710c8193647f72935db9a1835ba24033489d4df34826067347057f4346c6fec34537fb1345015503434c0f83423c9ca33f0c69233bdd48c3382fb69336981e932530d6131f96a6b31f54e0131bfdf9c31784eb230d28a1130858c02306891832fb7a5c72f1171a62ebf8fc32e35843c2d455a342ce9fef5
  | 6, 3 => 0x628a34916281b9536276170f610b7007608621bf606a789e60427e805fd94ea85f847a345f64dfdc5f4cc3485f1085525ead021c5ddde0415cea777a5c5238f25b5706165a766b8959e4bd1d59e3d097583f2d565836434b5810769b580195be57a5cc035795e7455750f3705674131e55c4d39e5586b5e9552272d754cc29fe547efac254668b40541aaa68537ed5f953244fcd5317ee90529686345276532a526906ac51290b225114f00b50e0c6c250ca346550878372507b3cbc504bd5774f44f3894e85d9384da7af824d5d47974d0aedbe4ce9ac964c767b234c1e03564c1725d44bca87894a00eacc49f2f6b349dab08a49d8eb9449c6b922485d44b7
  | 6, 4 => 0x7c2a65757c1c38467bf7cb8c7ba680957b3f914e7a68a2227a4320a079ae630379aa718a786ecbfa7824dadd77b4cbb1777e4039777dbe83766c7ce2761edd737592d34974adaa8d74aa918e7441a50573acf6ab733bd6b27313cdfe730135cf728c9e56728711447255b8b670c4a6de7090f52370491caf6ffd2a5d6fc751846f9efee86e8e035a6e8d8dc36e8704f96e3da75c6dcc1d486d8d9c7c6d8c049a6d2a95986d293e1e6c9fd4196be31faf6b70297a6b4a1b4a6a14604369904ec96975d2cf69707ad668fae5c668777d3f681ddbe9679b7a54679a5f6667377d8e672c3dc86722db0b671e6467667bfdba6606867d659a33b164462ce7640d3160
  | 6, 5 => 0x986068559703e52a96da37c496a3e8ac969b231f96221b2195d47bb294e77a0d937e32dd92fee3d292ccebd892c4da189278ec5b92356273921de0929198d35891567ee7903badcb902c88478d53e5f18d524e0f8cc0313e8c39b8328c31c60d8c0b847c8bf916418b7eb4ef8b2a171f8af89d898ac155848aa31eb989977567898f820a89021e9d88fcfe5588de311e88a5f81c88347c6b87b8401e87b317c486df53de86ce8c0a86a129208666846486612c6b8640ed53850ada4784dc63c784ca4e5a84025d7283cf4fee8329492f827e3e40823d45d78100b6be7f6795bd7e62a05b7e375f2c7e1f8ffb7e0e89117dcf9bfd7dbc3cc97dbb95af7d800bad
  | 6, 6 => 0xb1e2f2b3b18e9829b10d0f80b09f62b8b05332cdaef660f8aea694efae58f580ae0a8aa9addf28afac867ab3ac2ee714ac0001a7abe71bb6aabd402daaa49f56aa92e9c0aa56ffe7a9d2ca8da9d008e2a9c2a6a3a8fc3611a8cdacd6a84f5fb3a7ebe2cda79e435ea768b603a7021389a6e69d89a69b14b6a6677295a61f55f8a5c1ad00a59e463fa564a905a558bd84a5325ce3a5252e00a4b2fa22a3b8b478a2df0a0da2916a9ea26daf20a1fdaa98a1fd8239a1346441a023f7f29f807a5b9f3a14db9ed2aeaa9d80f9859d721bf39bc1d8389b94a72a9ae918429ae7726699ef1a1999ae8e6b998cc60e9977170e995a037b991b170a98ae07c4989ea0e9
  | 6, 7 => 0xc9541d06c9139cb6c8fd15aec88fd5c4c84e11c5c7ce80dec7adf1c2c6c85cfec691d619c61aca2dc610c3c4c5825f02c5705bb8c544c165c4abc1dac48ef4f3c396c331c35b392fc2d10b52c2c66e68c298ba12c27f1a41c25f196dc245645bc1fb2b46c1f3c6fec1a3aa78c10ba09ac077c33ec060a091c0470bffc043cfa4bfe2920dbf5e60b5bf3ca6ecbf1a8222be4e16b3be2ef90dbde1599ebdbb1f5cbd6e44eabc92731abb933e9dbabeffa4ba634d13b8bc0f8db8ad4e7db89d50d4b88558bfb8404b10b6922c3fb64aa16ab5e1ff25b5588edab4c80e6db4b89521b4a51ff0b4a112c3b3e7017db2c52d47b2ba8a8ab2b1c5a5b2ab6e05b285a737
  | 6, 8 => 0xe7446d84e6bce6fce6b0062fe644ce9be6044e4be5d104e6e5558a69e53ec35ae4d3087ae4c985a8e3d965a6e39955eee3498518e2c3adece25f0387e161b820e131a3d5e0cbd512e091dd5ae04f508add76b060dc6700e2dc100ee7dad20b33daa7f576da9f0913d9b46e59d8276baad72cdd2cd6232f44d61a6150d5f85be0d5e25cf3d532c441d4d6c39dd43bdc84d41f7eeed2355385d2064d5ad164dd4cd0fa81bdd09ebbf6d09da2d2d03a4fa0d01f4f31cfa2773acf411f0dcec5240eceb359cdcea6fd9eccc07b46cc8d58eecc69c60bcc669043cc3e84dccc1ef396cbf0e56dcbe7128dcb0fec2dca6ae8cbca1f320dca1d495cc9a1bc75c97991f4
  | 6, 9 => 0xfff5ac78fe9f5a54fcf2e95cfbe64e5ffbd1c5e4fbcd291cfb6903d9fad69fddfa6a1c08fa58f6b8f9f9f297f8aabd2cf86a8a06f7be2035f78fbaa8f76b5d8df769c5abf73026d1f6a34e17f67e384df66109d0f65dbff9f651dac6f4a28b72f439b9e0f402ca46f38868f4f24ca464f203ed06f16c2570f0986dafefba9ba1eee2fd32eeab46bbee92a46dedd5c110ed8e5467ed663ec5ed256a57ecdcfc96ebb1347aeb9cda82eb949a81eb4765d5eb0c2f1dea9d51f9ea24fde7e92374bee90cd831e8e19702e893d41ce86d7e7de82e7fd4e803160be767f1bd
  | 7, 0 => 0xa3a77c00a33079d0a320e540a1051a80a0eeb5709de1ff009c9466809976d2f09917c47099008e709646595095d505c08f33f2a086df8bb08495f220828fed70821c88007e79afc07e2a02207b90d8107a1618d0754b6cd074e4e6b070b6e2706f987aa06e2e06806a2a03706a08edc0694c235068ecdb50674bcee063e63f905f6b71805e6460405dba0bf05c54fb805a7c7630598282005837da2055450540532d23705088fa20474d6a10465ecf203cd085703bf2a5503b7c90f032ad7b00321e57202afbe5d028e484802805dc2026f5e2a02042d4101c41ae101bc27bb018e690b01770a73013aa6770129179e00c4ead700aabd0b0058a110001528ba
  | 7, 1 => 0x14036ef613feda2e13fda56313f93ccf139e8f96139b6a841332ca0113115dd912ed65f812e220cf12cf6971128fa5881288b04612819f611227f09d1212edd91203820111c9fc5911a74789119bc962118ab44a113c00b611387630112b78ad1117f30011095fa2110608e310a58657108dfb00106946240fd1d4910fbfae4e0fb14d190f713d840f4df9e70f4449ac0ed4fd100e6ae1c00e4d53920e499dbe0dde19270d843a5d0d709ee30d41ec050d30ac4b0d2f75e70d1d07ac0ce8d36d0ca196390c8065770c3118350c1cb6190bff65300bdcaae70bc2450c0bb1678b0bae14560b74a59d0ad79ab60ad431d30ad1dc730a85a7150a75aa570a56f05a
  | 7, 2 => 0x1b699e021b2cda2e1b0c122d1ad576b71acdea841ab5a0631a96ef781a939d131a35d2ba1a20168419e4b47719d0341219bede9419b45c241990580c1929eff619251818191f04711914119e189eabce18917f94188c8d0c187f1159186690f81857424e1814c18e17f71b6917ad4b081798af2817930e011779933a1769b9701747ce4017460c8c173ef4c417355bf617345874172babbb16f1fadc16dd8a6816c4ecbb16bac02c165f706a1653ab1f16517001163374cb161b60761613b4ca15f4f61115ead3ea15d9e63015d199b315c20c2115bf0bfb15b2a53715653d6814d4120514bf387d149a4ea11467c78614534271142eee891425a5261422d53d
  | 7, 3 => 0x2313969e22feb35822c3dc7a22a9ae1b22a81639229c66a22293a292225a76ca222383cc21f604ad21da697721bc88db21ac820b218a645621531f072147be4a213aaf852132b0a62125b1672116b9b4211250652111528b20d47d1920d1d0a4209745b220866813207fdf4920171dae2000ab531ff50dfe1f84deea1f3d2af11f2f304f1ef355aa1ec8714f1e6345d71ddd26ef1ddcb1aa1dd9276e1dd812e41daf8ff81d7ea25b1d7ca4c81d5587171d1ff9bc1d1de2b21d0e08481d08dfee1cbf7e361c9476741c9308ff1c6686f61c351c081c1503291beeb5211bd07d241bbe0ee91bbc4c8e1bb6f4951bb5a1481ba028781b9699111b92f38f1b8c8acb
  | 7, 4 => 0x2d918fad2d7eac952d5cbb3b2d3522182d272de02cd48a3e2cb55bf52caf1be12ca3a4102c7997e12c59ad542bf0eb492b970a282b3229fa2b2bf0522b18279c2ae3339f2ab9c2332a6bb0532a20277c2a14a16929df172029c4b9f829c16b482961114a2935e74628e13c0c28c3a7c32896df98281aa2422817f98f27f9009b27e7e9c027c003a927893062273e53972726dd472723b93226c65b7f266a556d25e713c925bf9df125b7586925825071257e987e2571fe82255eaa50255842f8253a10b724d5ba0324aa8acb24946f0f246a0b8a245c9449243329f2240bed8923efb98523e4105723d67e5123a8da9423a2b87c239351cc237f82ec235fe5c2
  | 7, 5 => 0x38876712381d8bc338168c5938019ffe376a4f69372aed56370638d336dee19f36bba0ba36885755368109a13600ca7c3582312935747c403551a0293549a0283505732334fbe5a134ea9d8534d143a234aeaf2433e91eb233be834033b2c29e335021ff3345b80a332b6cf032de6f19327951d132792ea632681bf43260b7ac324230553220b887320f04dc312ec516311656bb30e9ee64309b7313307b4870306609ba303ee06c302f8f993002b6882fef0ce12fcb51632fa731982f956b1a2f8af3d52f4a3b542f472c512f2a334b2f1c546a2ee6a1a12ed45b9f2e8943e12e7b65df2e70df342e2cb24b2e1037222df5e6612decfa542dccac912da71c4d
  | 7, 6 => 0x40e06b1a40d4c1ec40cbd03b405bb95640509757403e738d403b75353fed51263f637f5f3f5b35893f4b285f3f2e71ea3f124f653edf10c73eb90b8e3e9d33a03e90ed513e77a65a3e686bb03e51fe3b3e0301fa3d8e24e63d4be1123d1d40f43d084ce73cd566513cd54ec73cc98e253cc208833cc0bad23c91a6ec3c83af333c8345b73c6052183c54033b3bd5fbc93bd23dc43bbd3abf3b7cf6613b6671ed3b37840e3b2581ae3b1412993b0d89cf3aba712f3aa0418d3a95300d3a6372fa3a1fbb533a1289703a12271c3a0d4d1839feb9dd39a206c8397efc37391bb15d390e7ca238f9f1d038f267cf38e7839538c12eb938b5aab5389113b23890da0d
  | 7, 7 => 0x485d290d481af57147debef247a798f0477294e64743ea124721384b4715d3f946f506fc46f3f1d646f3721746e0545d46c340f346bc259e4691e89a467af62e4662d7aa465c6402464f4da14628e1604626ec01462698db460085be45faf31745f52ae245cc126145ad53a8459a7aba4596a30944efaef644e3171544b0b53e448c6f9c448b58424488eff6447b1a1e443651f843f1bb5243e8b28943a70ae5439cf8a6437cd528435b07024345c1104328f2a343137dd84310887542fc4e1d42f301b842d7bbc842c2e90642bb5f05429bb670428a25ef4266f78e422aadb741dc42dd41d36a55418491fc4176fbb64155c9d14133469f41131aa940ffb329
  | 7, 8 => 0x51da9e7951d54e5150ebe3bd50e906c750d681b750c7dfb650bc413850a37433506ea1c950654a6a502599395014c7ce4ffe9d394f7da1224f69e03b4f47ef4c4edf7aca4eddb1d14ed214934eb804f24eabf50f4e1ebec24ddb20e94dbab2884daa25224d9dfc134d9909e94d91a8854d8a81ae4d8018044d70021b4d58a22c4d098e084ce69ba94cbeda754cb8f4624ca4bd904c9ad3b34c7ba56a4be90cd84be7f4694baed7624ba07d3a4b5b60724b4269114b36c4a04b2f321b4b1336884aae57044a74d1b44a4a12264a411a744a117e8249f621b149a8de01497e8ab7496f5b49495a2b5d48d8910148d61d9e48cf74c148c9048248b7e8114883147e
  | 7, 9 => 0x5a757c2359ee301859e4bd1d59e1eeea59d8d2e559d88ff459b16c675981e98b597460c85946b614594545ac58ec8b5b58e18e7558c5e68058c2ef595874c9ef585ccce35816334358039e4a57ccc1ce57c93faa57bd1bb157b15e32579bb54d5790c5c85771977f576f9c4a57607d9f5750f37057498f285717553757106ce85700742756e1366556b1bf49566fadcc566b99ac56590b95562c126855ff2e3755eaa36555abb408558258035536765655073dee54d7e45d54ba88d254b428df548e179a5471d1aa5457b0ed544853f654214e0b53531b2253302d93530dd69552e515da52e07cf052c2c9815271f78f5270f6e45254c43951fb451351db4f1a
  | 7, 10 => 0x63a0070f6397fc7263877279635d681d6354dce7634d159762d07d3662a89ff762a26b28629e053d6270ddb46242c715623f17f6623dc125623465e061f8cac661e3211861d9161e61d112ae61c76273616dfee3616d5c2c615bc2d7615b90a8613cdab7612d500c610981d060d9641e60d208ed60abc95160aa9cbb60a94d6a609ba710605d80f0605c2bfe604f49695fc0b0f55fb39a9b5fa64a485f7311865f7183865f66e6445f4fede05f2844725ef204d75e7f55035e2d95755e214a9c5db800a55d915def5d5b1fea5d49ed445d03b9ec5cea777a5cd935075c8704475c3be2e65c2b88eb5c1e25285c0413135bcaf5775ba526ea5b10def85aad6efd
  | 7, 11 => 0x6bcf56336b9ca6a46b8495886b58ac7e6b51f0b66b0f70576aefe1a56ae8dddb6ae2f1c76ad97ffd6ad768f36ac5e7666ab4e9dd6aa98cb06a8d10a46a876f156a86c4cf6a44d0bb69cb7ea369cae70769c1909169bc6b2669b9a14269956f2569904ec96975471869548d2469273a4168d27dee68badc8d689eda7668615e39684a607068485d0e68361fb867fcab5667e8804967e20fe0679e3ab8679d177f677cf65c6758766e67283fb66722ad0067103ec566eca4bb66e6d34666e015ce6676e1f066759eef6658320f65c9429665c6cf336543e25165152ad36512e86964f83f6464c8a2d864a6aa8e64a5032964984a85643e7359642ef5816409de1f
  | 7, 12 => 0x74220b9a73f5978c73e0be0473d637ce73a95a60739b5ec07394cc8b738a87c77374c7f873536d5d7346ccb7732734957324b6a27308541b73047aea728a496372689ba7722c32ca721801ef7206812871e30b4e71c573ca71b6c75e71ab3a6771817b4e714e24247140cf07711d249a71045df270cd1cdf70be612170bcc1487098f8c17059a0257043ccb7703978877027d35d702759d9700bae0e6ff6e0a96fd5c76f6f658ee36f43ea976ee13b6a6eb40c4c6e74d7686e5e43ff6e464c076df9ed4b6d93f7526d8dd8eb6d71deff6d5f535e6d4f0de56d2eb8f96cfc8ce26cf10f6b6cdf4af96ca6be536c6b07056c42b8326c0fc3936c08ef766c08eb41
  | 7, 13 => 0x7c9392b27c3f68397c2d498b7c2a65757be48d817bb4d4687b6734f97b5a16757b3759e07b31925d7b30c5ce7b0c18b17afac6a87ae0b4217a948b847a88c2e67a831aff7a7ac71a7a39dcac7a1f4dd279d725ea79c9e69c7976ef167954fd97792f2dd07922799579137768790cff8978ffa26178ddafd278919d19788c2ff57862d689785978f07855457378012ab977b4cbb177670e057760f91a773d9bb57723d8da76f4075776cc466276b7804a76abcfae76a6eed2768d4857766eb71a7668f330763767a9761c649775cf721275c946f375a518b475a1d11b757b5f077557794574f44fdf74b25d3b748985367481775d7480d247747267a374587c4e
  | 7, 14 => 0x8485f529846da7f1845b963e8438c55c84135e958401ad4184010ee5839e5a0f8382220a837f617e83729ffd835dc6758351b4d683324e8f831ec5af82f1d06982e42c7f82e41c9182cc028f82c8163082b6236a828ac9e38287afca8280c95f8278bbc6826157308232c4c081e1d7e6819c32b281975c23818cb966812be9568106fca480f9d38c80d0c59f806c43f7806943d18061f74780383f3b8032d8128025d1007fce8be67fb334ef7faa46a77f7cb5047f76c45c7f6c93bd7eee8de77ec9c7b37eb814087e9037aa7e62a05b7e5eb0787e375f2c7e151cff7df065657d4a419d7d3d4d077d10ffc37cf9986b7ca027e27c9f7e7c7c9a35ae7c96fbdd
  | 7, 15 => 0x8d94caf68d9225708d8bf85f8d297d9b8cff029f8cf0a16a8ce582d28c85eefb8c839dfd8c5fd6378c491a168c3afb688c294a908c1735008c10cb318bf916418be51f988bd60d088bb388238ba1dbf28b952cc08b33bd8c8b1f63968ac1d3288ab57de38a65435c8a6285d28a4ed5e08a1656d28a01367189fbcf4889e47ffc89c5cf118992012989542e5b88ed4dd9885bec338827a7ae87ec3b4887c81a8887b698fb879570918759b53087377158872b9e91871d3d5c871338d387051ef086dc2aa186d5eff686c1ed9a86c028b686bb989c86b039ef866f30f686691f18865fd91e864cf5ee86453eb986085f6f854294638511676f84d931de848eec4d
  | 7, 16 => 0x95cb079395c31af8958ffed79563fa099553881e952b22c594ad781794872291947cfc89946ba31e9451aaaf94188522939c8143938b73e29365fa5e935241a49348da8e931d99c3930d162c92f2bb9f92eeee7292dd7cb092d1721092bf6842929280409274a528926e1ede9256834792482ada9242763791f2bc1391e1923691cb463b91a30ed090b5dc0290857e209075a0a29061903f9028d05490215a028fd8b9218fd39d578fcf23f38fc8b38a8fc161e98fbbfac08faebee28fa08a6e8f98755c8f8b65ae8f6cde578f533e868f3a6c4f8f2f8aec8f0fb9c38ecef1528eb6e2ca8eb3ee738eb3be838e62c1308e5c42998e248d748dc036c08daac968
  | 7, 17 => 0x9e33d4ec9e0308419e00964e9db24ae29dab6f519da9a9399da528ca9d491c369d3f16bb9d3e8f329d27d1d99cf729b79cd5fbe69cbf3d7b9ca61f269ca416959c8b9ad49c6d66999c6775f19c638aca9c5e759b9b94a72a9b5baa0a9b4eea5b9b1ee4639afd8f8d9ae110bf9ac04df89a79e24f9a5ee47a9a4707359a3498fa9a31aaa699c9a773994e82a6994153ca9933d002991a7f89990154d498f04ae198d247e098d07cd098c58d0f98c509b298b628d5982427d2981d93ee9819bbd097f251b897e41072977cddc197348f549711e9c19700d96b96e4c0979680ee36967edfc8966c11dd9651bc71964c72dd961e726e961ab3019602e86095dce18f
  | 7, 18 => 0xa6d53191a6b680a6a680339fa6768364a6375980a61de4fea5f97741a5f66f26a5988990a54213c6a508e090a50155e6a4f6c58da4ca5d36a4b7b929a4ae868da4931e23a4862226a45d9ddaa42ac53aa40ffe6ba3ccdc36a3b29f2fa3a0eb84a39c9fa5a34dd8a3a317fe4ba2e78caba2e072faa2dee76ea2cc8025a2abd7d4a29f09e9a27497a3a235035fa23345f8a20d211da1f9d73fa1f6e937a1c90aaaa1b94917a195adaaa1570e15a13a668ba11000c9a0f3a333a09dabe4a072d39fa0500c75a042666ba0230024a01eb4169fe39e249facb8849fa61d779f2969ce9f1dec7a9eeb47399ed611319ece90c49e5912e49e56811f9e4ff7719e3f865d
  | 7, 19 => 0xaf6a54ceaf46e0bfaf3327ccaf2022c0af1c30bfaee36da8aebc93a0ae80b05fae7bead3ae7a07f8ae49084eae43e66caddf28afada685f3ad8c8e58ad7d9ebfad6596dbad41f7d0ad2dd60eacd5d560acbf819aacbd047faca19d8bac9f7077ac7148dfac41fd7eac203c81abdd7e75aba47018ab700368ab59cf5eaaf136ebaad0ee13aab3e234aaadf602aa82d705aa820f7faa4ad4a5aa4544bbaa1aa807a9d029e3a9af98eba9af78dda99a9f55a9744f92a9629ffba95e17d8a94c7334a93b2527a92ea949a91e5d9fa8e5e1f5a8d0e661a8c29ae8a89b90c0a84a90f6a837e8f9a818eea7a7c5f070a768b603a7533767a73090d1a71f544ba7070867
  | 7, 20 => 0xb8a23c8fb8912410b88558bfb84833e9b83be05bb8387008b832d350b7fafb32b79152dcb749d50ab73b75d4b737b8cab6fad8c9b6d3708ab6c05949b69d8674b6931d06b68878d0b657f013b64bda05b62b8cd2b5e0fc76b5a9d5c7b58b1f69b56adb98b4c9c506b4c0d9ecb4a4ea48b4743d2ab43c1602b4348ac2b4310629b3d1d119b3842a74b3473ce1b2a876d2b292ea5eb28bb2aab2822919b27da272b274a0a9b26a3914b262326eb25935b8b2069b61b1f47cb3b1ea3e9eb1e7da1bb1d978e6b1b90588b1b20bd0b19da9edb193877db177d426b16c7579b11cca9ab11ba0c9b105bfaeb041fa42afe9653daf94802eaf91073baf8a98efaf7c994c
  | 7, 21 => 0xbfcca165bfc1787dbf654938bf1a8222bf0f8534beccf47fbe87f60cbe7a6ab7be4f6145be196fedbe14a030be051618bdea2c50bdbb1f5cbda5aaa5bd8addddbd7d1a02bd73b301bd71b8c6bd715c0bbd5d4066bd02934cbcf9ed34bce99221bcd904bbbcd42aa8bcc7e982bc941bc1bc8b374ebc7ca571bc5ccbbebc3d97dfbc1ea5fcbbecc5edbbc6c2c6bbbca07bbbaadf54bb72178cbb66c8b2bb6563aabb49c479bb475f2cbaf68612bac6d6c8bac6ac71ba8fd8e1ba47a138ba33a9d0ba2fc850ba2c58c4ba2919e1ba13fa41ba0707adb9c949d4b9c6ad7bb9b25c73b978f1bfb96ffa0db967ffffb91232bfb8fa157bb8dfa86cb8db78a7b8a2641c
  | 7, 22 => 0xc80557c0c7eb7b10c7e4a5b2c7aac422c74d1b4bc6ce16dcc6b4568ec69e7be3c68c0da8c6478a4cc63d24c9c631c44cc6315ab4c614b42fc6102577c5c197f6c5be59adc5b6b144c58e6271c57ee171c53b428bc4cf2a05c4bb2d31c483e305c4794af6c46d232dc4596798c406c3f6c3f04a81c3cc4233c3bb639cc38bd864c367f158c364aab9c35cbd48c34d56f3c34a4f0dc34759aac2e11964c2d5f75ac2c30cb1c29b225ec21c3bcac1fdc357c1f0cadec1b04b1dc192633bc18fbe0fc1732924c1499ed7c11b76cfc100b000c0d6ee8bc0c8e1f4c0a71d95c0934b02c07b4285c058724dc035b94cc025ca9bc0038c8abfe75e4fbfd83e40bfd7c0cb
  | 7, 23 => 0xcfa7a9c5cf65523ecf548207cf07a581cef74cf6cee52e48cee27a34cebeb0afce5d270ece4ad0efce4a3ee5ce47d2f6ce46ef54ce38db95ce2cf911ce0f3342cd91db39cd7353edcd63cce8cd5604dbcd54cf9acd52d7cdcd32abd7cd0b4cf8cce6e03ecc7b4a84cc669043cc5b0663cc379254cc34a9c9cc1168e4cc0ce254cbfe47a3cbf6a215cbe53300cbd6d1cbcb9af471cb981474cb8fcc8bcb737e99cb69ce5ecb349801cafea1f5caf0dbbaca04774ec9f8ee7ac9e8e892c9e6803fc9df9d09c9cb1237c9adb614c91d0fb1c9139cb6c90b667ac8e7acc0c8cd6001c8bf4a13c8a5ea29c896cc9fc8833829c86e866cc86cd335c861da35c85bf6e1
  | 7, 24 => 0xd7bcbfb8d7b87841d7ad4458d7903dd2d7794009d76d37a2d72d8469d729327fd6e8ee68d6827ea1d67fb8fad660aba2d63f4cfbd6279e91d5a5c189d58d299dd4f0f799d4eae745d4b0fdb3d4a4b803d47d57aad4574702d441c802d43a869fd42fe3e2d42fb83bd3dd369fd3d3e2c2d3cd6e84d3c17487d3ba779fd3a7d019d36d52f2d36c2b26d338bdb8d2b65212d2a6e32cd2a3e3d7d29a875cd28c47b6d248728ed210ee89d1cce4d6d1bac628d1ba769bd171a6aed16ca0bed1401ae4d10eeb0ed10471c0d0f3126dd0dcc7b2d0b51288d09db2c0d07b5dd5d06fa9abd0677319d062548ed0119185d00843b7cff9f400cfcdd1cdcfb93b24cfb6afd6
  | 7, 25 => 0xe0279900dff8cc59df7d1576df76cc13df5b4f40df56b2f6df3078b4df1c814cdeefdf29dee17c73deb9eecfde9849e3de8ede08de0db03bddea7967dd9cd9f8dd8d2398dd6bf41add3e64a3dd28cce4dd266498dccce8b7dcc8dcc1dcc7a109dcc2d6ebdcb0b83ddc8e32f7dc7f4948dc7002ecdc32854adbc498aedb9dab59db73afb5db032183dafe35ccdac74218daa212fcda6de42bda38a0e1da2fd49dd9d86c49d9d3059ed9d0e248d9c9b650d9c9159dd9b89b17d9b29c82d9a9b168d99fa932d98f9349d978335ad9757ed3d967d674d95b6233d95402cdd9481aa8d92e4974d8ed43cdd8de50f9d878b957d86520c8d848c9e2d7f17e9ad7eee4b0
  | 7, 26 => 0xe834313ee8336890e8227d93e7eb30e7e7e5d496e7beced6e78a0d87e784250ce71c9e30e71c05ace6f3d36be6d96d90e6ce78c0e6c8900fe68bce21e67a02c0e6368eece6193c1ce60ba14fe6044e4be5f6d4ade5eb41ede5d104e6e5a19da1e59d96b3e5839e4fe5159907e50d394ae4d035cbe4ae95b3e4a7316be488aa14e485855ee47a1a47e43bc7c0e4243b89e3dba162e3cd8fdce3b63641e38f2d78e35d0570e335bed4e3247725e31208eae2fd77ace2c7fed3e2b96760e2a762d9e2a3a791e2913956e28fd7abe2616bd3e25b7edce244b55ee23f74c0e2340904e1baad30e162ce29e15f9569e157eb65e1560784e1204fb3e0a4b7dfe04d6edd
  | 7, 27 => 0xf0cd8cbdf0c49457f07fed4ef05e0487f041e202f0296f4df0260227eff964d9efcc33b3efca774eefa703a7ef9274eeeeb49d42eeb4623aeea663e9ee216c91edf34286edaa556eed9d54eeed7dc820ed663ec5ed5824aeed575de8ed3b0dcaed18eb72ecd894d3ecba3e36ecb494beec6c9ec7ec4cfe57ec4bf999ec20b13cec1226f1ebd032e7ebbc4ecfebbb66bdebaed3bfeb9cb511eb8ffb1aeb307b1ceb1daaa6eb1b88f2eb1a9bc8eb0a72d0eb09237feb01c5aeea4d85d2ea2c176dea17d67bea02fcf3e9ea32a0e9d791d3e99706e7e9840b59e927bc4fe9060583e8f39748e8e484e1e8d4e65de8cf20a1e8c4691de86cf0ede861e62fe85a7ff3
  | 7, 28 => 0xf90296ddf8e9349bf8d86259f8b33047f88f2831f8677c43f84e16c3f8456696f84226d9f83f1641f83c0510f8200872f7f3cd67f7eee761f7b1d95df78fbaa8f7568747f74c448cf746bf56f737e08af713d73ff6d37512f6c91ddef6a9cb55f68b82c0f66bbaeef65a7e2af6551701f642186cf5f16f3af5ed84a4f5dbe9e9f59ef3f3f577caf5f5373f08f4e9491bf480ef67f469f19ef43c38fff4375beef42435d0f41f13e9f4081177f3b4d4c2f3733036f333a86bf31c9c28f2cfac70f2cefcb9f2c266d1f2aa3685f24ca464f23f1f4af22cca3ff21fec0bf201742af1ea7459f1a8011cf153f5cff1327997f12af7d5f1210286f12069d0f101fc6e
  | 7, 29 => 0xffd7e52dffd1ab72ffaa18f5ffa3c156ff945926ff84f388ff58e3f3ff57afedff3d1588ff083ac1fefe038cfecd8eb0febbdd1afe6db1ebfe50adf0fe236c5afdf0164bfde5287dfd73a413fd59b047fd536d0dfd248dc8fcfad091fcef1659fcc3aa8ffc8bca0cfc82180dfc677da8fc47648bfc2de238fbeba59dfbd7670bfbd1c5e4fba8895afb9707cdfb88fb78fb15f122faf9a1abfaf397f8fa9c076efa8d8b8dfa72eb60fa4e432ffa197e79f9b38880f9ad7989f9a169d2f96ffaddf9611aa0f9534468f93c1476f92dd199f90d2e07
  | 8, 0 => 0x1a2efa081a28899f19e4b47719c3701b196926bf1867ad141803566017c028151742223f172371541703b38d16ed244d1681b18014f312d414c25be714755aa7144456111439cce4141f8fdd140ddc3213b478a212fd05a512a036a61295c328128177ed126f593f126ac74e11f546a611ecc407116ebe31116093e110eee49c10dfc44d10bcd6ce10af57190f970d4b0f1faec60f1c517e0ecd7e060eccb7400e62c7b30de1f81f0d2c2e290cd4669f0bedd9ed0b8d2fd30b8bbf6b0b0c603f0a4a180909d73f8709d69a710907828d0769545207010291059994e1052b8f9904be9b5d0499b2c102b51b88020fff7e01c0cf2f00f26ece00653881002f4827
  | 8, 1 => 0x35c89bc935982e953578c84e34bca48e33c0c90033ac4949327eb8fa321505a531c32ec331bd3e1b31b30d7c313507a630d6b169307f0a6530797d6f30452eee2ee5f83b2ea7d59d2c33b3742b5379482ad2a9b42aa9504829e93d1729a772d92990644b292e66d928f2496d2862de56279df30427819342276f815f26f8d6fa26c74c0625db464a249d63ef249231972472ac8923d4986c237a559e2315feea225227cd2238b79e220a9a9b21a9023c212bd5321feab86f1f96edc61f505e561f28e87e1eb180c41eaec2be1d7d6fd81d42c60e1d1de2b21d0c61251c8b4a7a1c1160c61c02e4e51b9b06e31ae554351a6beff41a52295d1a51558f1a442660
  | 8, 2 => 0x4ed214934ddb20e94c8d80f44c50a0f34c1021324bba97004b43cfa04a258bc54a0c99e049e52408497b09134749554c4716cec6470ecdb246f3f1d646f3721746cd9c5045d1eda1443935d24411bffa43cfd02243a4cbbe4307780a42a809fe422b9d8a41f538a1417604ab4133469f40fd5c8940fa384240f62fdf3ff1a89f3fd89f2f3f643da43f521ef63eca17bc3eb72f933e0800243da3a9703da141243d9f9c853d084ce73ce83b323ca8ff913c79d3023c5cd0913c47b0303c2af9bb3c0c48d03bcc4b8e3b6b92a33a1aa6c239dbea503922a460391c69b538f6b3ae386dc6753860df7e382614fb380b1a5e37a8b67b37890e2236aa157736496b5d
  | 8, 3 => 0x67af13ba67360e8c6722ad0067108e5267103ec5655e0be164ede01564d6e24c64bb1a68644d1520643af6726438425e6430b85d63ff7f4763b2ef3863716914630363cc62a89ff76288740161d112ae61b0ce8d619f6a45618d5a7e6162aa7e60c081b7608a602b60546a1f5fecffb25f938c875f037e3e5e6214035db7a25f5b92ecf35b8a9b545b1760205a910ab55a24f22f59af2fc258bcfd2356d55ab656cff38d56a65876567ab1f456713ef95656782a562852a05619d07f555e780a552e066a54bb116253d94335533d435d532b31af52c780f052652dd551646639511c8af0509f8ca3509cfade5046c4424fc5f4ae4f85907a4f4e6d214f1c75a5
  | 8, 4 => 0x857f377785203f7884fccbd184d2c17584d0ab2d84135e9584013fe783b8206d83b31a7d83974926834aeb7f83490ab082fc963682adecd8824ebd768128f3f381127705807372d07f82a65d7f2d59fd7e67abc27db0481d7c40e7c27c1b05047b6389707b5a16757a51c30478e4f5a277fd2b0377b733fd779b444e76abcfae764d3db575a337077596bf2d75910ad3759045d874e1c74f745985b37437449d742c1b0372c1bc44721ea4eb71e3fb2170e422b06f9675c96f300be06f1f7e7a6f0e63416ef5715c6ee55b736ecdfb846e84119e6cd46e566bb673cc6b58cb236aeac5db6a866f276a20792e6a0e5a8069904ec969415288685bd80f67f04f86
  | 8, 5 => 0x9eb318869dc6e8679d3b975e9c08a19f9bea8a5f9bca85189b87d20b9b4c7f429a80d3c49a79e24f9a31aaa69a02cdee99f9d8c399ca9ecb9914f27f97b3be839790a9e0977c745d96ccd29d967edfc8956af0e49542aab194ffe11f94ea21509492ddb294213f9093a06ffc9244de8391bd45d2919d2cb590dec3a28fe353b78fd39d578faa1b9f8f9730f68f95124e8f6f46a38f66a91b8f0950aa8ef731fc8ed4acb68ec5c3078e349d828d4f66ca8d44af8b8cb80d3c8cac4f718c5ba5cf8c1ee6088b9a7c8c89d6b79189bfb9c8895dd9a18911bc2488f2ca4188c8f86087ec3b4887abe572877f470c868841c1867631fa8646d6de861a5c8185b3ccb1
  | 8, 6 => 0xb7ba7b55b7794bf6b6e02c80b5f481dbb5bdd37bb535655eb492f31bb3c7f7b0b3bd8432b35ff266b275c1e6b19e29acb1838f47b1447d4bb141b29aaff87daeaf99e6ccaf359018af0a244eae9fb3e9ae745bf7adf473f8adb8d1c0ad1f9a1cac94bceeaba7945fab8e1314ab768fc9ab75d046ab7128a0ab2fae5aaabb0592aa70fe3da99d0106a9536d8da906a98fa8fdcabba8f48ae1a8a0f7e9a888922ba837e8f9a7e56db2a7de7870a77db8c7a768b603a7420870a70cc526a64e8b36a61c3eeda5fb4e81a57263d1a5157678a3bd12ada2c6670da26835d3a1ea2ffda156df12a103dc80a039bc459facb8849f9b20929f33e81a9f1f0e929ee8568d
  | 8, 7 => 0xd5053b33d4b4a79ed4a0f089d48d31c6d428db12d3f2fbcad3ba0645d35d3373d358ca24d2a1a93cd20f18d0d175aa0ed0bc3a17cff609b7cf548207cedaf033ce904c00ce16f6e3cde6a237cd7353edcccd458fcca5cfb7cb41d630cad7f953ca1e5d15c98e47ffc972257ac93ee6dcc8bac5fac8a5ea29c88323f1c7b80108c7abb727c6dc9e7ac66c1ee5c63fb68ec613a061c58557c3c52d073fc5164b1ec3d12e09c3827a75c2d474bfc2afbfe3c18ac36bc1645d2cc1522335c11b76cfc02126d4bfd6d0e9bfa320febf75efa6be2c3e52bd541193bc79815cbb32f41dbab4727aba322c81ba2b822db9c192a0b96ac126b940c30cb8e919f6b8db3bf4
  | 8, 8 => 0xf1dccc71f198da04ef2e9b0fef073491eeca28f2ee9b0dd6ee18b783edacebaceda087bded6bfb6ded5a8c58ed03ec8bece124ddeccf062fec9f0221ec85e6b5ec663512ec58a0dbebc575f6eb54f661eb406b8feb1c83beea5d0618ea36d74ae9f6ba3be9e3dfc4e7baf5ffe7311744e72b167be6a45857e62388c3e604fcffe5f93c5de4ee680be4bfa865e3cc9162e2760958e2182b15e1f09bdde1d16d94e0b0bd65e042b81ddf1b03fddf0b1436ddce86eeddb2f137dc5b1b28db7c6105db27b5cbdadd5957da5e734eda067d68da025fd3d9f67adfd8b0cf2cd848c9e2d7fdd228d7dfee19d753c3f4d7000549d676da41d6363344d62a8a16d5a65f81
  | 8, 9 => 0xff89d50dff123350feeb374ffee14d72fdf4a2a0fdb187fafc3c9b70fbadfa39fba0a51cfb1f0ac0fb1c975dfaa3a2ccf9ee12aff8a2ddc1f8350b36f7f3cd67f7af6be0f7a272fef62f2c48f5a51193f542c7dcf50962c5f4da989ff4c886ecf4b6683ef3d51d2df303e5cdf26d989ff24622c7f1de1c4a
  | 9, 0 => 0xfe971ab2f9554771f61649e1ee12c54deab44034e5f2c308c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b40748eeb158ad0fb03b1c5fa7eb8b52a4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec95dbd09885d017f514e31041e49134c5c46d95771448b58423ef2c9303ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x37
  | 5, 0 => 0x245746e807d0849c031739a227f73084fe7f3fd0cf0369b120fe233f8ecfe973e00c074c4b8f49037a1cea4221
  | 6, 0 => 0x2400806210102ccd638c3b99c97299a2310f81c39d301a9885f1084689ed2327cc70410cb245e9e0ca7578460301c823f25aac4c94ff67d5283448c97c16ff242c5f6128d9152e21
  | 6, 1 => 0x802ec2e96804786f289c0481a32388ee9637a7c72695e2acc666f7978de06e699198e60389c92b6760f3987055958b0fe541b886a7680bcb831383fa400753a4d3c6f19abbbe1875
  | 6, 2 => 0x9f009cd1e9908c591010916a475acb9e3b1391456a8204e80c14f05300c03403f9f66a378808259440b92042121d0dea15e069208f26a2d6426482d00c3c2116c466af633398fe5d
  | 6, 3 => 0x8100cfd10aa05c968d7c4143d191007a550a83bd24f20a8bf8b47fab45ec8553f87079083f9fa04fc06c59489710c81f0f3a725c3e331b9d43e0b6d3cc1a0b82080b44a378edfc7d
  | 6, 4 => 0xb0d39ccf580bda430e13d09274a1139840209a5993a21068327b4dae4d1d2454bbe23f5e9b95e3f1c01922391b3f80cb401240868807ac1f5fd009fce6240c4b92e4621a305eacfb
  | 6, 5 => 0x1aad4675f192a4c91a5f318fef20fd34fd537eb983f1e8ec6dcd0827bbce248993d11e7e96c8ace02ad830b42019449835a3f82c904510cd0ff53a808464389dd22af37a6c321501
  | 6, 6 => 0x83469e87f06030723446d063a5ca63f2a42c8c05c6e38019ac8f554b9f5e23787c34f4208ad7ce2370107c24214b9f6a33774bca0a232639aab148ea7c670f0111c96e97d9b53a48
  | 6, 7 => 0xbc989935aba4ea87f3fc3c5a372726db92784c02047f0b8dc455f109684320062dc6af57cd4e2ea225c68fac401d16174f09c7c8e5c92bdc413206bc8fe388308a8a7b0189c407e
  | 6, 8 => 0x7fc922e4850371cd590b8803f160639841090bb30471e998805a7fa688eb89e91218907f1146c4733104f2135b1b922b10d730ca25237a87d745a012952ee63e87e6032a30805848
  | 6, 9 => 0x1f890fd4bca6463b23d1846370683a0b658d46465602e489e8470008c0420b1080435183bfa16f90956a8f083f9fe29501b8162550a74ecfe472a8e04437
  | 7, 0 => 0x895dd88101b08f40345000187a0017004b67687404470f1f864b848a284e2d3a804d495353a00c8b650dd7a0014370e0be239a126b65d00c0a371b804ccba051d0b21f02238946a
  | 7, 1 => 0x25208e856003545e925c0118a683a3b43e75049ad16ed2b8992a2901af1ac672e19402c22380c1c752d335d8b95500cf40b4796dd4c561861b6010f2e80403390096c8f013a8061e
  | 7, 2 => 0x250a170eb422f57c6c7680dc4c03b99c06011ba5812742da51d4be1600d06be2380d6c6a39270ee0e74abc00916f814068a6e228e4c306810e21d041b516755eaf8a4185f244bcc0
  | 7, 3 => 0x1249829d4e1210ebf19b0d1c28329d43c712930848562e1583a134230d828329ba1807057249baba00a4d6c18311788e8619a9416570e1d1149a04a28dc5075bb46e0e3280cf622
  | 7, 4 => 0x1b9b48edb1982d80852337176092d80dd0bc44328666a57244080248958e8cb302055e8f7096cb818369c570624e808e40123808dabd0c0791cea4c1e802de3015d34046691d225b
  | 7, 5 => 0xc81601279c566470f0040a03350a0060b0c0dcccde35308480b1091d6c8e0795c060b0100cccb9381b9068476028e4941bba97a925f8592c4906045381c3884c6237012110837
  | 7, 6 => 0x3b9c5d8383522894c164b25846e56af58067013080610368e0e284180056c5575995c0b2233986ea62812918720195964600e9e586cb2d99416ea0f124cc532f14022eb363750a67
  | 7, 7 => 0x3a1340a657236db2ac453513e53473b4c0c14195818021b9b86e971bb0cfab63d0fd726a5e855ca704e1a97e5b46210f2532a8713a24108dcc64a0f9e992174e32d6c03731918037
  | 7, 8 => 0x239d5d493649c13a1e3182570e856998e22845b5d40042f1593ec20e9b9820148af97e020f2d8a68a3296984030100914825c344fe6640bb004bd4a19502220e898c07d7424c5e82
  | 7, 9 => 0x583086eb139030cee85a194ea914a980d86c761b850c5233691e8505af578090182d8a6a3f35470680b0798e70363b1107d0f0dcc0ea0f2117e0c46179020b0602574b15c1215868
  | 7, 10 => 0x68020a647059b80225769fc04c04a9e80a00058314c662824d6ceb008e04cc247219d4eb11060a272049e8ca0266b1d1c650b30916ea1b8283a3775804c0725d2486e036c0642803
  | 7, 11 => 0x5e9c13a02619b806dd0c9d4186061af80609431d11c65589c9286703af4b82474224e8c11c1c938055f831c4972b00d084f77b0ccee923808e8773fac0d8c00481018bc33b0d0cbc
  | 7, 12 => 0x61af0a60024b6cbc4629ba980960f3a97484709851e021c3790877011783697758090e370b370e05529ae0c2d70f82cea8b742d88e011b8ddbeea3d2e1145175b6816726c995168e
  | 7, 13 => 0x4782d245c2402404a0023b012145c1d5d89514244ae025e1dc3c9200ae19a7247a0c70742e3617ccf01264ac4800809d8914f80004034a19d7e5742a7408ea318ccac220f1d0168f
  | 7, 14 => 0x601b81c8e35bb126942f36d86ba328998aba6ebb450af28378129547b7c6e470f07802711ba11b63136814b65b751999a2d2e178e4720f9a0cc02360dca09d078dc060e281d11e67
  | 7, 15 => 0x60188ce8e5e80c0a092bae570134105d30ef4d1c9065c66b798273283a4ac9c2e2fd7e562f325869d059e8ec1f3b97804136001492ba2f2b806e033999ba6307250da385900d8404
  | 7, 16 => 0x42ae002ca3699c445645880dc840f1d03cec242f984854a3a1daba022d92a003d394c0ca119b8ee70759c88edb019a57a0140a04c0cd110a80a0014141c28b3aa30ca950091cfe12
  | 7, 17 => 0x55af57837332e4046805b208e00059a19009111b4e08c0127caa0359b29228c51238b6ea510a1288f76008120262251160b1ba11d6c12caa1d46604a3ddadb50825b66d01011b604
  | 7, 18 => 0x371c00a75553adb0034131456b95f2f4a4c8169c1380b5f9c00a6836074e4665cba83c1f7688824b42500c1292328e004c0639b812700119c62755c38cfe8305808ac18121d4d4e8
  | 7, 19 => 0x132fc0aab301dd58ba159c9b2281b9c8bec33d23dd47435030a67760004d82033ba1da0333850107905b1c02b640a4d1c8f38af06e5702a3cd403121f8525053b0806f13700c126d
  | 7, 20 => 0x74af03c6e0fa58049a00895746a3a809b6715e30814dc1c344c0246e0318291150010abc5ca61146f44a3044c0282e1d637059804cbd019d08a21619b8aeaa732a8ca6c4e2381800
  | 7, 21 => 0x202808a20e9c1aae000b2c280204b106edc04ba0ea867630528722bb84c0184e84d28635d170dc0a009c10a0117b7c048707960348e0f36c04675e9943c7a01159820205b0c4cdd
  | 7, 22 => 0x38b14440461000b25b75018e237008b1862f4b98db603360c5cc3740ba8660b2d92510b002024b8860ebad82be010dd60822b875cc0b7601140c20125c70913ea592c9d761b8d093
  | 7, 23 => 0x491b1a6040f1dce85b388000a8e1ba14ccdc602a4cc8a619ccce650587d4a316111c007776af586f04ab586e05598ccdcbc0782c44015f14c3e7205b7c6ecd7628d780b1b82c5e94
  | 7, 24 => 0x64aec5060060a17acb0196dac6e4c204446e2e38192864e224ca3001afcdc5b24ba91c0959018b65002bacee2211368b4740f994e8466eab9d6964e375be505f84402720f271961f
  | 7, 25 => 0xe2097c663f140348e5e9c450504c81938bf111fc060b11a74f49305978e863059f9580a4c850acc048b0cc6222f2d83671011dc06c1381c8428647170c2ba3d379d0c0439740209
  | 7, 26 => 0x889900c022f9905e6d92974023300c04df4107502a066bac020a01a2c021b3700c00022b20c3cbe143a0706a40918b6ea00815667a283ac067f4787904020480404852d18d0a6d
  | 7, 27 => 0x4e9a8c6b45c9a98ac041ad4d8c84b00c1c823ab057c1405b086e9c0118d3ae631a3816da74ae414eb0f255aacd343a86eea75805d81460305281e6096dda5b7520dd6cd4aba86eb5
  | 7, 28 => 0x4195cc038408997ab65d31c1a572a1b972053a024041e28bb4e00834230ca6512088b6eb330e016183b87d92606c380e4653500138925f980706629a0832e8252486e6701b1d8404
  | 7, 29 => 0x3723ad4006c47ad844750215968b661a38080e753485a225e014b46565010d06c2b0748e031c304d87a0ead980c20f9803c1e451c0f475383b08681
  | 8, 0 => 0x248040819080103c190c86c7c010e86c48331206c022d0880c842f058986226148a432410d8905226158bc5e00120985a1b168a4662b050004c33210ac36010c8a094191206c3228
  | 8, 1 => 0xd8a41024210a01e2d0986c5e2f16918662d188a0322f1884c3c192081000492500c82191886c8c2d20058043720104163312050882b028bc084a130045631148bc2631021006624
  | 8, 2 => 0x20001e28051105e2b0d80c5a282309808030c8c4560512108562f130ac2202198a4842822000561d008081602148c002191584c92190d8a032010d86c7c2d121048426189083a19
  | 8, 3 => 0xf06c1626008905601088005626040c43a31020945201040a4922b17828322f220047c060e8b40c11040286624121085e0024908502f1681088261f0a066000c8186642220003a00
  | 8, 4 => 0x79182204178786229188107c28169245e31148b47c0021118822417800840f250dc5e0b0004c2c042306c661d168dc9426120505e1d1586c4803250b4324002000001b038cc322b
  | 8, 5 => 0x250a4483e1403c800f17810022f1406c5a310e9004c01078008c11140bc620b1684422490206c0431000f8001b189288c0b0c8f84c190d900560112098880f020ac5e29248741e42
  | 8, 6 => 0x1f028502b2089836441880c1404198643a280207852310c8983a24158cc5024178903a28120c44c16149105206020b44c01141084c2f220a40249019287c3e0c890660020124941d
  | 8, 7 => 0x1490092040b0a4321909874663e12110003122044520918810840f148bc82491780c3214198b436191f0908c440e8202629198f8821e12074480f178983a33098000024198981233
  | 8, 8 => 0x120744829210a0222f0206484290f0c48c29078005a1b088bc002b18800142d140a45606000003a24178ac16490d8000028230987c19188ac820f149048803179285240230ac3a0f
  | 8, 9 => 0x8024148784c4014898102b1b8c45219008dc5031248900c4a0c85080491f0980640
  | 9, 0 => 0xa040181406050180c08030201006030200c060500010060301c0c0a050201400040181408000200c08
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_219 roots_219 8 s ws hint
  | 1 => checkCutEntry dom_313 roots_313 7 s ws hint
  | 2 => checkCutEntry dom_496 roots_496 6 s ws hint
  | 3 => checkCutEntry dom_523 roots_523 6 s ws hint
  | 4 => checkCutEntry dom_586 roots_586 7 s ws hint
  | 5 => checkCutEntry dom_607 roots_607 6 s ws hint
  | 6 => checkCutEntry dom_653 roots_653 9 s ws hint
  | 7 => checkCutEntry dom_670 roots_670 10 s ws hint
  | 8 => checkCutEntry dom_673 roots_673 9 s ws hint
  | 9 => checkCutEntry dom_683 roots_683 6 s ws hint
  | 10 => checkCutEntry dom_692 roots_692 7 s ws hint
  | 11 => checkCutEntry dom_695 roots_695 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_696 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_219 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_313 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_496 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_523 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_586 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_607 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_653 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_670 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_673 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_683 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_692 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_695 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_696 goalM u ys) : RunD dom_696 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_696 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 112 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96)))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 112 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 (range_split z7_72 z7_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 64 → Z 8 i = true := (range_split z8_0 (range_split z8_24 z8_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 12 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 0 = true)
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
def RootG (s : Nat) := ((roots_696.map (· &&& dom_696)).sublists.all
  (rootCheck dom_696 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_696 roots_696 goal_696 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_696

theorem low_696 : Lower dom_696 roots_696 goal_696 11 := S_696.noCircuit

def target (x : Fin 6 → Bool) : Bool := (14065798267220724992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_696.testBit r.val = true →
    roots_696.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_696.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_696, Avail mask256 roots_696 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_696 hfan 0 roots_696 roots_696 rfl hsup0
  set out := (execN C.gates roots_696).getD C.output 0
  have hout : out &&& dom_696 = goal_696 &&& dom_696 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_696.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_696 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_696 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_696).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_696)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_696).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_696 &&& mask256 = dom_696 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_696 = goal_696 &&& dom_696 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_696, hd63, hout]
  have hncT : ¬ IsConst dom_696 goal_696 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_696 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_696 roots_696 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_696, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_696 roots_696 0 roots_696 from rfl) hwsD
  have hL := low_696 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126548__k11_aux

theorem PEqualNP.Outside.V_meta_126548__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14065798267220724992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14065798267220724992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126548__k11_aux.upper, PEqualNP.Outside.V_meta_126548__k11_aux.lower⟩
