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
namespace PEqualNP.Outside.V_meta_126808__k11_aux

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

def dom_125 : Nat := 0x50505050
def goal_125 : Nat := 0x10501010
def roots_125 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_125
def pairsG : List (Nat × Nat) := [(6, 22), (14, 12), (30, 22), (6, 4), (30, 28), (6, 12), (14, 22), (14, 28), (6, 20), (30, 12), (14, 4), (30, 20), (6, 28), (14, 20), (30, 4)]
def r1sG : List Nat := [0x6, 0xe, 0x1e, 0x6, 0x1e, 0x6, 0xe, 0xe, 0x6, 0x1e, 0xe, 0x1e, 0x6, 0xe, 0x1e]
def r2sG : List Nat := [0x16, 0xc, 0x16, 0x4, 0x1c, 0xc, 0x16, 0x1c, 0x14, 0xc, 0x4, 0x14, 0x1c, 0x14, 0x4]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x60606040404, 0xe0e0e040404, 0x1e1e1e040404]
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x70442728
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141400002800280040404040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1285376b7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe7549590045
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_125.map (· &&& dom_125)).sublists.all
  (rootCheck dom_125 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_125 roots_125 goal_125 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 4 := S_125.noCircuit

def dom_169 : Nat := 0x55550000
def goal_169 : Nat := 0x11500000
def roots_169 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_169
def pairsG : List (Nat × Nat) := [(16, 20), (16, 24), (18, 22), (30, 22), (26, 24), (30, 28), (16, 22), (16, 28), (26, 28), (18, 20), (18, 24), (26, 22), (30, 20), (30, 24), (18, 28), (26, 20)]
def r1sG : List Nat := [0x10, 0x10, 0x12, 0x1e, 0x1a, 0x1e, 0x10, 0x10, 0x1a, 0x12, 0x12, 0x1a, 0x1e, 0x1e, 0x12, 0x1a]
def r2sG : List Nat := [0x14, 0x18, 0x16, 0x16, 0x18, 0x1c, 0x16, 0x1c, 0x1c, 0x14, 0x18, 0x16, 0x14, 0x18, 0x1c, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x1e1e1e141414, 0x1e1e1e161616, 0x1a1a1a181818]
def goalM : Nat := goal_169 &&& dom_169
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbbd55f07a1e221b5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00000141400002222000011110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb9383028ff3c00c3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x65b2dbed084cf7b3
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_169 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_169 goalM u ys) : RunD dom_169 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_169 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_169.map (· &&& dom_169)).sublists.all
  (rootCheck dom_169 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_169 roots_169 goal_169 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_169

theorem low_169 : Lower dom_169 roots_169 goal_169 4 := S_169.noCircuit

def dom_175 : Nat := 0x55555555
def goal_175 : Nat := 0x11501110
def roots_175 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_175 : Lower dom_175 roots_175 goal_175 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050, 0, 4)] (by decide +kernel) (by decide +kernel) low_125

def dom_176 : Nat := 0x55555555
def goal_176 : Nat := 0x11501110
def roots_176 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_176
def pairsG : List (Nat × Nat) := [(6, 22), (16, 20), (16, 24), (0, 8), (18, 22), (0, 4), (14, 12), (30, 22), (6, 4), (26, 24), (30, 28), (10, 8), (16, 22), (0, 24), (0, 20), (0, 12), (16, 28), (2, 22), (16, 4), (6, 12), (26, 28), (16, 8), (14, 22), (18, 20), (10, 24), (18, 24), (14, 28), (10, 12), (26, 22), (6, 20), (2, 4), (2, 8), (30, 12), (14, 4), (14, 8), (30, 20), (26, 8), (30, 24), (0, 28), (0, 22), (10, 28), (18, 28), (2, 20), (16, 12), (2, 24), (6, 28), (2, 12), (10, 22), (26, 20), (6, 8), (26, 12), (14, 20), (18, 4), (10, 4), (18, 8), (14, 24), (30, 4), (30, 8), (2, 28), (10, 20), (18, 12), (6, 24), (26, 4)]
def r1sG : List Nat := [0x6, 0x10, 0x10, 0x0, 0x12, 0x0, 0xe, 0x1e, 0x6, 0x1a, 0x1e, 0xa, 0x10, 0x0, 0x0, 0x0, 0x10, 0x2, 0x10, 0x6, 0x1a, 0x10, 0xe, 0x12, 0xa, 0x12, 0xe, 0xa, 0x1a, 0x6, 0x2, 0x2, 0x1e, 0xe, 0xe, 0x1e, 0x1a, 0x1e, 0x0, 0x0, 0xa, 0x12, 0x2, 0x10, 0x2, 0x6, 0x2, 0xa, 0x1a, 0x6, 0x1a, 0xe, 0x12, 0xa, 0x12, 0xe, 0x1e, 0x1e, 0x2, 0xa, 0x12, 0x6, 0x1a]
def r2sG : List Nat := [0x16, 0x14, 0x18, 0x8, 0x16, 0x4, 0xc, 0x16, 0x4, 0x18, 0x1c, 0x8, 0x16, 0x18, 0x14, 0xc, 0x1c, 0x16, 0x4, 0xc, 0x1c, 0x8, 0x16, 0x14, 0x18, 0x18, 0x1c, 0xc, 0x16, 0x14, 0x4, 0x8, 0xc, 0x4, 0x8, 0x14, 0x8, 0x18, 0x1c, 0x16, 0x1c, 0x1c, 0x14, 0xc, 0x18, 0x1c, 0xc, 0x16, 0x14, 0x8, 0xc, 0x14, 0x4, 0x4, 0x8, 0x18, 0x4, 0x8, 0x1c, 0x14, 0xc, 0x18, 0x4]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x60606040404, 0xe0e0e040404, 0x1e1e1e040404]
def goalM : Nat := goal_176 &&& dom_176
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x73af6115
  | 4, 0 => 0xecbe9476de11ff24c84f0f71943eba5919039664
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x7523
  | 4, 0 => 0x8640476434876248721497624
  | 5, 0 => 0x87644
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2aaa8888d5550000aa00aa01414141428280808444444448888000044444444282828280550055
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x29aa857c895afb5f53550a3912b51696975b027e3aa01d808e2880bc912017041800014800002407ffff73fffda0fd1a6aa047225200d20000023000097c0bae3aefe86ddbfd1f34527ec0e2aff13f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3fffffffffffffffac89b7e837d376976d8cf6eb1e735c9974f7bf2df37f57cee9ef7e5be6feaf980008080104210910001010020842123fffdfdffbef7bdb9161081a419015064939848a70c651b3
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x24
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91de401e7dc593c6b8bb1a8375ad69f77958637236
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x841
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 2 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 4 s ws hint
  | 1 => checkCutEntry dom_169 roots_169 4 s ws hint
  | 2 => checkCutEntry dom_175 roots_175 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_176 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_169 _ hc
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
def RootG (s : Nat) := ((roots_176.map (· &&& dom_176)).sublists.all
  (rootCheck dom_176 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_176 roots_176 goal_176 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_176

theorem low_176 : Lower dom_176 roots_176 goal_176 6 := S_176.noCircuit

def dom_195 : Nat := 0x2020202
def goal_195 : Nat := 0x20200
def roots_195 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_195
def pairsG : List (Nat × Nat) := [(1, 9), (1, 17), (25, 9), (25, 17)]
def r1sG : List Nat := [0x1, 0x1, 0x19, 0x19]
def r2sG : List Nat := [0x9, 0x11, 0x9, 0x11]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x191919090909, 0x191919111111]
def goalM : Nat := goal_195 &&& dom_195
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb9f41d5c68aaddde4becf9c8
  | 3, 0 => 0xb9f41d5c4becf9c825c34426
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xd242e2
  | 3, 0 => 0xd238b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800020002000080008000202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 26 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_195 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_195 == dom_195) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_195 goalM u ys) : RunD dom_195 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_195 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_195.map (· &&& dom_195)).sublists.all
  (rootCheck dom_195 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_195 roots_195 goal_195 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_195

theorem low_195 : Lower dom_195 roots_195 goal_195 4 := S_195.noCircuit

def dom_236 : Nat := 0x22222222
def goal_236 : Nat := 0x220200
def roots_236 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_236 : Lower dom_236 roots_236 goal_236 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x20202020, 9, 13)] (by decide +kernel) (by decide +kernel) low_195

def dom_298 : Nat := 0xa0a0a0a
def goal_298 : Nat := 0xa0200
def roots_298 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_298 : Lower dom_298 roots_298 goal_298 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808, 9, 11)] (by decide +kernel) (by decide +kernel) low_195

def dom_342 : Nat := 0xaaaaaaaa
def goal_342 : Nat := 0xaa0200
def roots_342 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_342 : Lower dom_342 roots_342 goal_342 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888, 9, 11)] (by decide +kernel) (by decide +kernel) low_236

def dom_370 : Nat := 0x3030000
def goal_370 : Nat := 0x1020000
def roots_370 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00]
namespace S_370
def pairsG : List (Nat × Nat) := [(16, 17), (16, 24), (25, 24), (25, 17)]
def r1sG : List Nat := [0x10, 0x10, 0x19, 0x19]
def r2sG : List Nat := [0x11, 0x18, 0x18, 0x11]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x191919111111, 0x191919181818]
def goalM : Nat := goal_370 &&& dom_370
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x81d3735d2ad65cdc24cef6b7
  | 3, 0 => 0x81d3735d2ad65cdc188a6a14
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
  | 0 => 0xc0000020200004040000030000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 26 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_370 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa, 7)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_370 == dom_370) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_370 goalM u ys) : RunD dom_370 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_370 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_370.map (· &&& dom_370)).sublists.all
  (rootCheck dom_370 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_370 roots_370 goal_370 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_370

theorem low_370 : Lower dom_370 roots_370 goal_370 4 := S_370.noCircuit

def dom_375 : Nat := 0x3030303
def goal_375 : Nat := 0x1020300
def roots_375 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_375 : Lower dom_375 roots_375 goal_375 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202, 16, 17)] (by decide +kernel) (by decide +kernel) low_195

def dom_409 : Nat := 0x30303030
def goal_409 : Nat := 0x10301010
def roots_409 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_409
def pairsG : List (Nat × Nat) := [(5, 21), (29, 21), (13, 12), (5, 4), (29, 28), (5, 12), (13, 21), (13, 28), (5, 20), (29, 12), (13, 4), (29, 20), (5, 28), (13, 20), (29, 4)]
def r1sG : List Nat := [0x5, 0x1d, 0xd, 0x5, 0x1d, 0x5, 0xd, 0xd, 0x5, 0x1d, 0xd, 0x1d, 0x5, 0xd, 0x1d]
def r2sG : List Nat := [0x15, 0x15, 0xc, 0x4, 0x1c, 0xc, 0x15, 0x1c, 0x14, 0xc, 0x4, 0x14, 0x1c, 0x14, 0x4]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x50505040404, 0xd0d0d040404, 0x1d1d1d040404]
def goalM : Nat := goal_409 &&& dom_409
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe44c8971
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x30300000c000c0020202020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1284b76b7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xe74c95a0043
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_409 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_409 goalM u ys) : RunD dom_409 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_409 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_409.map (· &&& dom_409)).sublists.all
  (rootCheck dom_409 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_409 roots_409 goal_409 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_409

theorem low_409 : Lower dom_409 roots_409 goal_409 4 := S_409.noCircuit

def dom_432 : Nat := 0x330033
def goal_432 : Nat := 0x320010
def roots_432 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_432
def pairsG : List (Nat × Nat) := [(5, 21), (16, 17), (16, 20), (1, 17), (0, 4), (5, 4), (16, 21), (0, 20), (1, 21), (0, 17), (16, 4), (5, 17), (5, 20), (1, 4), (0, 21), (1, 20)]
def r1sG : List Nat := [0x5, 0x10, 0x10, 0x1, 0x0, 0x5, 0x10, 0x0, 0x1, 0x0, 0x10, 0x5, 0x5, 0x1, 0x0, 0x1]
def r2sG : List Nat := [0x15, 0x11, 0x14, 0x11, 0x4, 0x4, 0x15, 0x14, 0x15, 0x11, 0x4, 0x11, 0x14, 0x4, 0x15, 0x14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x50505040404]
def goalM : Nat := goal_432 &&& dom_432
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e05711d50d73
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00030003088008910011
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4461821b92946d6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdbcff5f54b4bb4b4
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 22 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_432 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_432 goalM u ys) : RunD dom_432 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_432 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_432.map (· &&& dom_432)).sublists.all
  (rootCheck dom_432 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_432 roots_432 goal_432 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_432

theorem low_432 : Lower dom_432 roots_432 goal_432 4 := S_432.noCircuit

def dom_458 : Nat := 0x3333
def goal_458 : Nat := 0x1310
def roots_458 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_458
def pairsG : List (Nat × Nat) := [(1, 9), (0, 8), (0, 4), (13, 12), (5, 4), (13, 9), (0, 9), (0, 12), (5, 12), (5, 9), (1, 8), (1, 4), (13, 8), (13, 4), (1, 12), (5, 8)]
def r1sG : List Nat := [0x1, 0x0, 0x0, 0xd, 0x5, 0xd, 0x0, 0x0, 0x5, 0x5, 0x1, 0x1, 0xd, 0xd, 0x1, 0x5]
def r2sG : List Nat := [0x9, 0x8, 0x4, 0xc, 0x4, 0x9, 0x9, 0xc, 0xc, 0x9, 0x8, 0x4, 0x8, 0x4, 0xc, 0x8]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x50505040404, 0xd0d0d040404, 0xd0d0d080808]
def goalM : Nat := goal_458 &&& dom_458
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f69373d64
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc030308889111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3028b338ff3900c6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xd7eb699c0261fd9e
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 14 (i % 16)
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

def dom_466 : Nat := 0x33330000
def goal_466 : Nat := 0x11320000
def roots_466 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_466 : Lower dom_466 roots_466 goal_466 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30300000, 16, 20)] (by decide +kernel) (by decide +kernel) low_370

def dom_471 : Nat := 0x33333333
def goal_471 : Nat := 0x11321310
def roots_471 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_471 : Lower dom_471 roots_471 goal_471 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 4, 5)] (by decide +kernel) (by decide +kernel) low_236

def dom_472 : Nat := 0x33333333
def goal_472 : Nat := 0x11321310
def roots_472 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_472
def pairsG : List (Nat × Nat) := [(1, 9), (5, 21), (16, 17), (16, 20), (16, 24), (0, 8), (1, 17), (0, 4), (25, 9), (29, 21), (13, 12), (25, 24), (5, 4), (13, 9), (29, 28), (25, 17), (0, 9), (0, 24), (16, 21), (0, 20), (0, 12), (1, 21), (0, 17), (16, 28), (16, 4), (5, 12), (16, 8), (25, 28), (13, 21), (5, 17), (5, 9), (25, 21), (13, 28), (1, 8), (5, 20), (1, 4), (29, 12), (29, 17), (13, 8), (13, 4), (29, 9), (25, 8), (29, 24), (29, 20), (0, 28), (0, 21), (1, 24), (16, 12), (1, 20), (5, 28), (1, 12), (16, 9), (5, 8), (13, 17), (25, 20), (25, 12), (13, 24), (13, 20), (29, 8), (29, 4), (1, 28), (5, 24), (25, 4)]
def r1sG : List Nat := [0x1, 0x5, 0x10, 0x10, 0x10, 0x0, 0x1, 0x0, 0x19, 0x1d, 0xd, 0x19, 0x5, 0xd, 0x1d, 0x19, 0x0, 0x0, 0x10, 0x0, 0x0, 0x1, 0x0, 0x10, 0x10, 0x5, 0x10, 0x19, 0xd, 0x5, 0x5, 0x19, 0xd, 0x1, 0x5, 0x1, 0x1d, 0x1d, 0xd, 0xd, 0x1d, 0x19, 0x1d, 0x1d, 0x0, 0x0, 0x1, 0x10, 0x1, 0x5, 0x1, 0x10, 0x5, 0xd, 0x19, 0x19, 0xd, 0xd, 0x1d, 0x1d, 0x1, 0x5, 0x19]
def r2sG : List Nat := [0x9, 0x15, 0x11, 0x14, 0x18, 0x8, 0x11, 0x4, 0x9, 0x15, 0xc, 0x18, 0x4, 0x9, 0x1c, 0x11, 0x9, 0x18, 0x15, 0x14, 0xc, 0x15, 0x11, 0x1c, 0x4, 0xc, 0x8, 0x1c, 0x15, 0x11, 0x9, 0x15, 0x1c, 0x8, 0x14, 0x4, 0xc, 0x11, 0x8, 0x4, 0x9, 0x8, 0x18, 0x14, 0x1c, 0x15, 0x18, 0xc, 0x14, 0x1c, 0xc, 0x9, 0x8, 0x11, 0x14, 0xc, 0x18, 0x14, 0x8, 0x4, 0x1c, 0x18, 0x4]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x50505040404, 0xd0d0d040404, 0x1d1d1d040404]
def goalM : Nat := goal_472 &&& dom_472
def NN : Nat → Nat
  | 3 => 1
  | 4 => 163
  | 5 => 442
  | 6 => 142
  | 7 => 10
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe46be6e7
  | 4, 0 => 0x59fed9db5853811c5801155b56dadfa2523a6109501fb0124fea0b504f7964124e096e96498a964347e843bc472de26343ee0734436a4b8142836d96427ccc8a4151a23e3ef0c01d3eca89da3e268faa3e0a57ca3d3910b33d14489f3ad0500639bb910839aeb3cc3986ce03382d7ffe35718aff34e544f5329b930b328918d0302dcf282ea2336a2e25b0672dd802f72d9f0b3c2cef8af229f3c120295e77932894472027c790b425821dbd23c25d9d21499fd420e8b9222027dee31d4592111cdc8837194219fc18bc12ce18813fbd16c21e910ee3fc8f0e8c6e0d0e6c71320b5f64a30a5b30fc0682c38804f38ee2034cddf6033db8fe013c16b40002c8f4
  | 4, 1 => 0xbe58542bbd8e23b8bbcb481eba1afa8cba1448d4ba06159fb9149854b5e1ce31b50cbc32b402db7fb26442fbb0154093ad9473ebacfbb2d2acdbbc86a9b6a1ffa4b735c8a2c3e16da162629ba0b88e379ae799fb98504833976851a494668bfd935b1a048fa8d7548df7e02b8d4337728b44f47c87a264c7854ab9e78051a2577ee7d1457eb650717d1e9f0379a4156e778cb210769c1999762f7fb27548a1c775112efb7406b2ee7221c6567216ee27718ec0ca71585dc270ebc3db7091c8f06efe18fa6e1d41e06d772c806bc87933696c2c0766f7e59964ae775e64287030609d37285f42e9bd5e0abd845d5a7f185c84a59d5c3db21d5b9701c75b597b51
  | 4, 2 => 0xfee0db12fa211c90f96a8cf3f75f684ff7106f28f5e544dcf3bd6dd1f3436438f1ccb351f05357e9ec3ac65eead7a8deea0497f9e94e9288e92e95ade88883aee72f35a9e3853d9ee1eb79d2dd0393d9dc598cdfdb9a5913da90325cda4968bcd97f310cd8527e00d589159ed30ec229d210134bcf26bc9acb095fd6ca5ad60ec72dca07c5680152c32010ab
  | 5, 0 => 0x25ae5e7424c0df7d23d7dc4f2395b531235ccb08215fea2b210e9ccd205a136d1fed79861eaa43e11c1c2e541bfc90a71bf778a51bdfc02a1bace44c1aff9de11a7c99c318d0ab6d18bc12ce179ba416174c4a1816993a81166aa3b41575063014561d5b1368ad6b1344c5ca132a25db12bd956c11dcbe5211ba5d2511ab1eb91126e7dd10fd46c910f90c7710e6465d101c15ea0f3ebcdc0e8119150e6c71320dc7844f0d3c26a90d2ba8790c214e2c0ba39b6b0b4077120a5b30fc0938cdf70900e391086966db07e7eca206a0b56b068f6139048c4765048521aa03bcd3af03b56082034cc8f002edfb4602475a6301ef9f92014ba56200d184c2005be8c8
  | 5, 1 => 0x42e14a1b420e4207420ce6fd4203f10d416503aa4135542a407f69253fb0874c3f8424663ed7ea083ebbebd43ea2e0893d9556fd3d70e2153d23c3e83cda637d3cc92b263cbf363b3aed7c3239942e31397d3c57396a24d93929fee138ef27bf3826086f38036a0a37faa2a837b5d9ff3791d6f5375a27d036a41a723642910f3621971a3546dc0e347e73fc34754bdf33ca33e033c6106b3380887232b1413e324e1b1e31ae0ee33189c12f30dddb433086a3f930727cc7306e8ea32eaf64232e6b5dfb2e5e919a2dee9b7f2d9a86872d9855e72bdcc1402b4bee502985ab6628d9710828b278ad28a5cb19288e2af9280668f4261b9b042611000425f5a8ec
  | 5, 2 => 0x6cde0a7f69a4723269524ec968727522682ca03c681f25a068164dff679784d6674c1d8c672bf89266b7fa8f66b21d7d661cdc2d6519e31a649d07c2640464c8630801786303dee462a9690e620597e3612be43861260d9c60413c045f87f6275cbca4185c14c01058dfc31b5860cf895699b65a55d5300d55b0584c54a1b95653d5c43d520b431d5199b00851422bed509174364f5dfd7f4f21bde44eb510f14e961b344e752f9c4cd999d74c81db414c5a4a214bb03efa4b89469f4b205c6f4a7cecfc4a370d9649c8cba1497944e74915b7d4486406d647fe7592479ed3f04795de0046f28a5146bdfcd644a520a344850fca4469d6fb43ffa7ab4336d9e9
  | 5, 3 => 0x98504833973b0732972df26a972de52e9535290393d0643893cdf39c936ad2f4930c8c5c93013c67925edb7b9039f8138e0779708dc4146b8c87828c8b8b27b88a686f2e89ed721489d0a3ad89c566928966ea2b88758c7d885fc6888740db648645266384c87e3583a6758e839703c682f984f9821077d4816cd8f881529b957f470f727f3691427e2c36f57e1d9ea07e0c84087cac47387bdaec057a9b6d907a2f24bb7906e3e97904b34978e4b66e789e4fde789a4a02787a97157809f8e177491ea276d78b8d7637d25b74c759aa74a001d27427f79373fa885b733be47e7337da857221c656719584a17137a83a70ebc3db70ab39886fa88e366ee43bbc
  | 5, 4 => 0xba3c25ecb9a9bcb9b92d562db91fea03b8c6b8c0b8a1f663b89bd5fcb84a67e1b82a42e7b794ba4cb77ac29db76118b6b6834230b51d5e77b502af1db417cfc6b3eac023b38dfd10b24e7e9bb1676c22b149100eb143d732b13f8659b1281619af2eacb1ae7f2c67ade290bdacfbb2d2abad9966aafa1088aaef29edaaa7df75aa41d126a99cbfbea971dcfaa89ed4e6a84d79d8a751c4d7a6974cc7a590bb4da564239ea4e6fa87a3b8f7aca35918b7a1055fd4a0ce68fca04cff769fd236ab9fa33eb09ea60d029e6310b59dc9607a9d015e0c9cd9eb839cccf4259cbfdf5d9c105f139bff705e9ac715f69aabf8849a1151bd99a4ee8e9962512b98c3bac5
  | 5, 5 => 0xe1a8d690e14fd0c9e040b464df2f84d3dc9a0b92d91573a6d8c474bfd86d5df7d8602d3ed80bdd81d7bac98fd795fccbd6ad84c6d58af537d56af85cd4aa1e1dd33287ccd2e94522d1a3cf6dd1009e86d0afd0f2cff90844cfb9cdb1cf7facabcf5969eace54c2f6ce19b8bdcdc5f7dfcbbbaea5cace96d2ca4adc02c99c9a33c9419a2fc818a49ac7e018d6c7d86868c7bdc879c6f806c7c58adafbc5592cc0c5348976c52d25b1c47da567c476bbdbc3d25f7ac39c618ac3765643c30013d0c23f3991c145934dc0a103fdbf9b38bebf7055fabf0626aabe58a5b3be4e0979bddf91d3bd8e23b8bd26a73fbcf305a9bc8720d3bc7b8f40ba9690f3ba489a41
  | 5, 6 => 0xff9329e1fee0db12fde15253fdbadbfdfda95a72fd97d0dffd93cb03fcd3c984fcabe3bbfc4a9c22fbf85addf97ea2a7f97b3978f94bc42df8500f2cf6dcb312f69793abf6143cd7f5e544dcf5c8f6c8f5ae2e88f457630cf3f5076af2388f94f1f46213f14ac61ff129732ff0fd18aff0edfeb0f0d08100f05357e9f02c36cfefa45757ef811ed0ef2e7692ee631a77eda37796ed284555ecbfbf10ec6ff7edec3ac65eec257993ebb95cd8eba9b9fdeb165d2eeb0f9c12ea126a64ea00e157e88883aee7c8519ee6e1bdbce6cbc8fbe655e6c0e617cd0ae584703be55ad396e4cc3df1e38029a7
  | 6, 0 => 0x82d36d7a800d736d7fb1869d7f48ef0b7b7a46017ac46f8c79b70218781ea0c4751576cb74ddfec1748c90a671b9d18e718574516e792f8b6e3b9f3b6e29cf146d5a5b5e6c285cea6b7d44eb6ae92d1168219fae679d8ba7674c1d8c6611a2a56138bc71610405a1606589b860413c045da8b9f7583d263b57a08a9154ad23c15465d9494f4eb5214ea4f45b49de3c13485122bf47875a4e45ce58e7420e420740ebdf023e47a5cc3dd612b739f7f1e73546dc0e33ab6be830fed538300320372f1dacca2e4aa4b62d9855e72cb77ecd280668f4242a019522c2ad1d20f504a01de5f1671caedf761bdfc02a19aef18d10ca54530cd39cfb0af68ba005ccc9c8
  | 6, 1 => 0xebed1dd4ebcae0d1ebc8abfde8ac7bd1e895e3dce75350d1e6e1bdbce6323d72e2ad2193e2a23af8e1c163dee14fd0c9e0008ae3dfdf90eedfd7ddf6df04d5e2dc9a0b92db6c08b7d82957cfd7564fbbd57c7185d2976adcd2707281d1c462c8cb1de3ffc7a18ad3c5ba8a7bc43a9397c0ce702ac0289d88bc7b8f40b91fea03b8ee0c80b6fa207db6e9a24db5df4800b38dfd10b24e7e9bb05b8485b04d5b0dad12a9c5abad9966a9f6b54fa89ed4e6a755cab3a751c4d7a666b2d5a331b5e09fd236ab9fa33eb09beba2cd9abb12839a1151bd960bec6d95e3736795b040cf94d457029013e0948f426a0f8ec5d95a8d333ce086f7753286580566848caae2
  | 6, 2 => 0xff9329e1fe5fb32afd0c3dcbf887be4cf8541508f69793abf5d656f6f15ccdc4ef48c311ef01d6f8ee9043e3ee27d0cfedbda17fec970ca8
  | 7, 0 => 0xdf04d5e2d7564fbbd1c462c89655067c8ff037468c6034cc865805667f3a6b592e4aa4b60a23838c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1454a43
  | 4, 0 => 0xa2e149d4d72958e4d78e89c494a510e4a2b8c864d7a170e494a4e0e4a3295a94d16d70e4a2b8f194b945c2e4bd297264bd4632e470a540e4dab8c8e4a278c804
  | 4, 1 => 0xa2c549c45c78d0e4a32972c494b8f0e4e19a89c4e13170e4b745c2b4a278e1a4a328f1c4d5455a94e58e89c4a8e171e4a3296a94d7995a64cca53224a2e141e4
  | 4, 2 => 0x5270c8e4a270d014bd2970e4a328e01470b888e4a2a4e104a270c804c7454a74ad45c29494b87084bd4651c4d6ece0e462b948e4d6e970e476b948e4a32911e4
  | 4, 3 => 0xcca510e4bf45c2a4d34652e4bd41c2e4da70c8e4a3297054cd455a94a2c571e4d7457244bd2a12e4a2c94904a2a51104d744e17494b87014a3294a845ca480e4
  | 4, 4 => 0xd78ce0e4c7454a24bd457104a2e149f4c6b948e4d74651d494ad48e4c74549c45c78c8e4d6d4e0e4b745c284cd354a24a2b8f104d16e8ab4a31d4a24a278e194
  | 4, 5 => 0xe52970e4a32959e4d744e044e54651c4a2b9484488e170e45c647014a2a54194db8e89c4cd4511e4d72970e4a2b88014cca52a24a311c1c4a270c814a2e1a1c4
  | 4, 6 => 0x70b87064952170e4b6b8c8e4b7457024a2a5103470b8f0e4d79289c4c77a8ae4a2ad4904bd4652b470787004a2e14a3470c17084d74631c4d17a8ae474b948e4
  | 4, 7 => 0x5ca4d0e494b948e4a2e17134a2b8d004a8b8f1a4a32a4ae4a2a4e1a4a32a22e4a301c294bd09c2e4a32949d4a2b8c914e5457104a2e14a84e0e0e0e4a3194a74
  | 4, 8 => 0xa3194a24a2ed7294d5454a24a2e151c4a2d4e014a2c571048cb948e490b8c8e4a31949c494b870c470ad48e470707004c16e8ae438647014e5a28ae4d728e0e4
  | 4, 9 => 0xcd4622e4d6b880e4d670c8e4db9289c47088f0e4d744e1045ca4c8e4a2b94904a2b94924c744e0147078e0e4a2e159e4bd4652e4d6ed70e470a518e4d745d9c4
  | 4, 10 => 0x70707014bd45c2b4a2e14a74
  | 5, 0 => 0x1ae8b5389ae8ca84b968cd70a4e2dea2e14a2570b948e02b45c29383975d15c881a80cd454a24d799c2e4abaf3384c7168b85ca4dad7a2e0e015bce17291cb45c29380575d170b112e9a321c2e5
  | 5, 1 => 0xe345c2938baf351528968b970700ad170b8f1a5a329c2e3cb4652e529968b852887280a3295a94db45c3738a024385c3926b85ca472eb70707015e145c2e38b45c29440540515c78ca6dd744e195
  | 5, 2 => 0xd721c2e1cbb68cd7071406bc744e26ba2b8f195d9adc1c1cbae8b85ca178b85ca472eda2e0e0e5d74673838badc20383968b85ca42a80c7457294d735c1c1cb466b8528976385ca472ebaf45aae5
  | 5, 3 => 0xa329c2e02b45c2e524168b85c7872d170a4e195d745c1c30ae17294a396f5194e17280a311c2e40145719029ae8c070b968b85294e2f1d6e0e0e5bd45c2e3ca035d194b935d194ad4ad170bd1015
  | 5, 4 => 0xd6e0e191cbae8c35c6568b85cad4aeba311c2e501adc1c1c9ae8ca5c896d5170b94ad198b8c81570b94991cbaefae32394072a329726bbd45719500e17291c9ae9d15c6568b8529512d15c70c815
  | 5, 5 => 0xd769c2e1cbadc2e523976d17070caeba2b90195d7466ae32b45c2e440175d170ace2eba3299ae5cd45c2938b7dc2e1c056f5170b80aebb545c1c5d6b93192cbc68b85c7975d15c6472eb70b870d5
  | 5, 6 => 0xe545c2938bae8b85c2d734d70b94ad170cd49c5d76a6b85cb45c2e1c0568c770b94a80dae170e4bd466b85cae17294439695170700a80a2e0f004cce17291cb461b85c05406ba319726baee170e5
  | 5, 7 => 0xa2e171e32a028b85c7939385ca472d15ca53195e37a8b85cb7a8ca5ca575e69ae0e2eba2e5c1c5a3319ae02ae19ae523975d18ee0e2e6a2b91015d6e111c1cb45c2e400575e6707072ebc345c1c5
  | 5, 8 => 0xdb45c3338bade38383975b85c3862eb70b93035a3297291cbae8b85c2575d15c94caf2d6e0e0e5d74531c32b4653856a5795170a512bc70b948e5d745c1c18badc33383975c770b872edcd45c1c5
  | 5, 9 => 0xa32a12e52b45c2e4479735170b8f2ebc745c1c5a2e131c02b45c29427173385ca52aeaa3297295d705c1c1ca028b85c1935ae4c647280a32a42e4bd45c2e4ab8e8b85ca575e3bf457280b7457194
  | 5, 10 => 0xa2b949e32bae8b8383d75d7a2d4e2d170b94a85e5465385cb468385ca575dea2e172d15ca4c965bd6e8b85cbca8b85c7968b866b8f2ebb745719501c28b8388e17261c0578d194b94ab85ca508e5
  | 5, 11 => 0x1ae8ca389ae8b85c1d68ae5264aaebcf45c1c5e3af32e4cb4652e526540515ca4d26ba2e141c5014652e5299a8b85c0575d1a0e0e2eba545c1c5a2e1b1c02bae89c32596dd170b872ebcd5dc2e5
  | 5, 12 => 0xa32972944b9a8ca5ca575e2a2e17280a2e0e004d77e8b858bad7192a396f515ca4caebab45c1c5a2e171e36a035ca5c3928b83c700af1b745c2e50144e19029b68ce707175d180e0e2eba270c955
  | 5, 13 => 0x14642e329466ae526575d138640ad194cd7295d745c1c06baef385c9968ae526472ebccb93195a2b949928b462385ca5403852707200a2e15a94a305c2e02b45729320568b85ca41aeba32972b5
  | 5, 14 => 0xa2e0e0e02a036b8383935e69ee172ebccb93225e17e8b85cbc68ae526575e570b932ebaee0e0e5d6e149c1cbae8cd38656dd170b8cae670b9301500e14a21c8028c65ca535d1386472f2a3297295
  | 5, 15 => 0xe171e1c945c2e525978e6a2b94aedd6e0e0e570b948e18b45c2e522575d17ce172d15ca529950145c1e389adc2e1c2d735ba2e172eb70a510e5e3ae89c32b466b8380575d190b8caf2d77dc265
  | 5, 16 => 0x1ae89c329adc2e1c2575dda2e172efd6b8c8e50145c223c9cadd170b975d17070b2f1d79a89c5e3ae62e1cbae8cb70b975b8383862d170c1729501457293296e8b866b975d170704ad190e170e5
  | 5, 17 => 0xd745c223cb9a8ae526568b838640a80a2e0e014d75e8ae32bae8ae526575d17070aaeb70b8f0e5d74653838a035ae32392fd15c640aebad45c2e5a2e17292aa035d15c4135d17078e2d194e17295
  | 5, 18 => 0x70b8e0e02b45c2e523975e670b932eb70b87085af45c2e02baefd170ad75dea2e0e2daa2e17015d79a89c32bae62e323940385c380a00a2e14a84bd45c2e52a036d15c6535ae386472eb94e170e5
  | 5, 19 => 0xd745c2950bcb5d13865755170b94aeba2e0e0e5cd4572944a035e8a2b928b844700a80a32949c4cd45c1c02b45c2e528166385c380ae5a2e17295d779c2e1ca0345ba2b935e6aee0e2f2a2b94995
  | 5, 20 => 0x146529449ae8c570b975d18270cae6a2cd7295a2e199c02b463b85c0575e6a288e2d184e1729570b910e02a0252e523935d17080e2ebcb45c1c5cd45c2950bae8cd707168c670b94ad194b94905
  | 5, 21 => 0xe5466b838b79c2e529968ae4c640aeba2e1705501af1d15c9af34d5c8975d194a4e2ebbf453195d7463ae44baf351667175cc66b872eda2e170e5d74652e4cbaf32e443968ca5cad4a80d74652b4
  | 5, 22 => 0x70b948e14baebd1709975d8a2e172f2a321c2e5d745c2538ae17294c3975e9a2e172eba3294a25d79a8c138b7e8b84c0575d19eb8caebc74571c5a2e172600bae52e523975cc78b872d182e0e015
  | 5, 23 => 0xd745eb838b9a8b85ca568b86ca4e280a2c5729401adc2e1c802db85c3935b8383852eba2e170d5014571e349668b85ca575e3a2b91280a32971e401c28cc5c9adc26383975d170ad32d170a53225
  | 5, 24 => 0xa2e149e38bae89c326175b86c707280a2a4e19470b948e12b45c2e4c79405ea3297200a2e17114d79a8b838bae8d098b975db70b872d15ca4c98570d97291cbaefd170a175d17ce0e2eda2e17195
  | 5, 25 => 0xdb45c3638ae17293c395c305ca472d194e149c500b94991c9af3385c8175b838384aebcd35c2e5a2b8c9502b45e385ca5745ba2e17280a3297014a2e171e00bae8b15ca540515ca4826bcce170e5
  | 5, 26 => 0x1b689c329b68b866b975d15ca482ebaf44e195d74549c32bae8b8587175d15c98caca70b948e501ace191c9aef5194b968b85288f2ebad45c1c5d745e3838bb735170b975d17ee0e2d170b96295
  | 5, 27 => 0x28b85c980a8070707014d78e8cd38b99c2e529975d194b872eb82e170e5d6b94991cae17291c216f5170a4e2ebb4e17265
  | 6, 0 => 0xd745c2e4c65806ba2e1726500035b838390000a2e14a240001c2e5239396bbf45c2e600028b8527135dfa2e19ae601ae8ae325578eba2e1726600035d194b935e6bf45c2e6ddae8b85c99b5d170b93016d77e8b85c65806ba33dc2e5
  | 6, 1 => 0x1ae8ca70b9406ba2e171e500035d15c6535d170d971c6e5ae8b85c99806fd745719501c75d198b94000a2e171e401b75d1707175d170b93226d79a8b85c99806ba2e14a2501adc2e52394000db45c1c401aebd17071406ba2e149c5
  | 6, 2 => 0x1af3515c89406ba2e1720501ae8cd70b975d170b8e01601ae8b85c39405170b9101500028ca5ca5006ba30dc2e501466385c0577eba2e170e601aefb85c39406bbd45c2e50145c2e3805406ba331719500028b85c05006ba2b8e195
  | 6, 3 => 0x2dd170b937eba2e1719601ae8b85c95406ba2e131c5d7466b85c89b8eba2e171c60145c2e529975d170b910e6d7466cc70b9b5d170b9101601ae8ca5ca575d198e170e6d7466b85c71b5d198e1701601ae8cc66b975d170b8e0e6
  | 6, 4 => 0x1465385ca54000d744e194d79a8b85c71805170b949e500028ae526537eba2e19ae601af35170b975d18ee1726601ae8b86c71406bb745c2e50145c365ca577ebcd45c2e6d745c2e3865b5d170b94a6600035d170b9006b70b930e5
  | 6, 5 => 0xd77a8b85ca58000a321c2e401466b85ca5406ba2e0e0150145c2e5239406bcce17265e5ae8b85c89805170b94815d7465385ca5805ea2e17295e5ae8cc70b98000a2e0e01401ae8c170b9406ba2b94995e5ae8b85c71b5d170cd71c6
  | 6, 6 => 0x35b85c39005fa2e1701501ae8b838654000d745c1c401bf5b85c39405170b9499501aefd15c654000a2e172940145c2e529575dfa2e1b2e601c75d17071406ba321c2e5d745c2e52398071a2e1729501ae8cd7071406ba2e0e0e5
  | 6, 7 => 0xd77e8b85c398072a2e17295d745c365c99b5dfa2e170160145c335ca5406ba2e111c501af3517071406b98e170e500036d170b9006b70b8e0e50145c2e52894066a2e1729501aebd170b9406bb545c2e5d745c2e5265806ba2e17295
  | 6, 8 => 0x145c2e4c05405170b94a1501aefd1709978ebbf45c2e601ae8c17071406ba2b93195d745c335ca58072d745c1c5d77e8cd70b9b5d170b94a26d79a8b85ca5806ba2e199c501ae8c770b9406b70b910e5
  | 7, 0 => 0x35d170b94a80d745c1c40145c2e529ae8b85c8975d198e172eba2e171c501ae8b85c9bf5d170b975d170b932ebbf45c2e5
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccccc033003300cc0088033000000c800c80300030008800880220000004c004c0113333004400cc0030303000c000c00103030000cccc0002222
  | 1 => 0x444c444d111333344444c4d11111114400cc0101030300c0c0c0c30300000c040c04300030008080808202000004440ccc10303030404cccc1010303
  | 2 => 0x8888ccce22222228888888222222008888808222220008888000222022208880808220022008800000202320238088808a0202020808000011331133
  | 3 => 0xc4c400031113111c400c4030333033c0c8c0cb0323030c0c0cccf0303030c0c040430300000c040c0430003333c000c00232323238c8c0c0e2330033
  | 4 => 0xcc0088033001100cc0000032323232c8c8c8032323030c8c8c0032320000c8c0c8c32303030c8c088032223000c800c8032003000c4c4c4c71311111
  | 5 => 0xcc88cc8b3223300cc88c0833223000cc8800033203320cc80cc033202020cc44cc473111111cc4400033103330cc08cc0b3003333cc00cc033003000
  | 6 => 0xcccc888b3332200cccc44473330033cccc00033323330ccc8cc033323030ccc4ccc73303330ccc0cc033303130ccc0c0c33302220ccc000033230303
  | 7 => 0x33333300ccccc0c33333000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x667fe19eeffe69fec07fc0399ffc43fd80fe00733d2082f800880000584001c602e801cc4402086804800118800400980ba007311008218000000000000000201be0140bfe01faccffc33ddffcd3fd80ff80733ff887f900df00a05ff00fd201be0140bfe01fa4037c02817fc03f599bb867b93d9a71b33740cf72203443
  | 1 => 0x201be0140bfe01faccffc33ddffcd3fc806f80502ff807e8008b00005df00bc06400182200048008cc80315c800d00a866f90546ffc4fec0c882008d84891c819164011bbf13790300080220022402862a105441044a0c0c0020088008900603fe01ccffe21fe4037c02817fc03f599ff867bbff9a7f900df00a05ff00fd
  | 2 => 0xffeefffff4f7ffc7ffdd3fffe883fd0f7f907fafd007f814fe00ff19800ef00dfe41febf401fe053f803fc66003bc026600798440065806ff20ff5fa00ff02dfe41febf401fe053f803fc66003bc026600798440065803f3ffdff77ff76ff7e6e9bfee440ec86bcc837d5c801d808600069800002100301ff00e67ff10ff
  | 3 => 0x18111a600b0884383ca2f7c4577d9af079006f8880033003f3ffdff77ff76ff7e6e9bfee440ec86bcc837d5c801d809f9bbeffb93dbb71af320df57200760218001a6000008400300034c00001080079006f8880033003f377dff727b76e31e401be22000cc01fffffffffffffffee66ff9d46ffe5fefcdfff3eefffdbff
  | 4 => 0x9fc01fe33001de0133003cc220032c026600798440065807ff74ffffa20ff439fc01fe33001de01bfc83fd7e803fc0a7f007f8cc0077804cc00f308800cb00dfe41febf401fe05bfc83fd7e803fc0a7f007f8cc0077804fe00ff19800ef009fc01fe33001de013f803fc66003bc0179d5efabbefbb5f0c08bd3005df42bc
  | 5 => 0xffee9ffff441fe873f803fc66003bc037f907fafd007f814fe00ff19800ef0099801e6110019601bfc83fd7e803fc0a7f007f8cc0077806ff20ff5fa00ff029fd17fe33bbfdf793322fcc2377f2ef2664479846c2658e6ff20ff5fa00ff02bfca9ff73041de83ffddffffe9efff8e7f007f8cc0077804fe00ff19800ef00
  | 6 => 0xffff9fffff49febf3fa23fc67613bc726645f9846efe5de7cdfff3eefffdbff99911e611b099639bfc83fd7e803fc0a7f007f8cc0077806ff20ff5fa00ff02dff57febffbfff7dbfc83fd7e803fc0a7f007f8cc0077806ff20ff5fa00ff02dfe41febf401fe05bfc83fd7e803fc0a6600798440065805ccdff3a8dffcbfd
  | 7 => 0x13fa23fc67613bc737fd47faffc27f8f4fe88ff19d84ef1c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9dfb57fdeefb6fdf2984a2b2c5b24b3813094125836412702612824b06c824e94c2515962d9259d2904a23244b04a2801010105832412300202020b064824694c21158429121993b762f791c64d6a6520844600840844043803626441a165004000404081008810600d091004848664e41ed23889ad08008010040012101
  | 1 => 0xffefbdfe5fb5b9f9ff7f7f7d3e6df6e7fefefefa7cdbedcffd7dedf0f9a5cb86b3daea69d26da636b1e62742e61522129c23b13221d4baa1204420204288544a308e848806526294611d09100ca4c401400903020d0a28020002020408044deb29f9c8a16737294e11d89910ea5d76ce63ed23899ed8a518474244032931
  | 2 => 0x997947f5eeeb6fce00a08483c1968d1c01410907832d1a380282120f065a3470040404160c9048c00808082c192091801010105832412300082100d02523030000400120480404002004010004840400000000000000000202020b06482460040404160c9048c00008002409008080001000481201017ff7feffbffedefe
  | 3 => 0x6686f80b315c9435ff5f7b7c3e6972e1acb6b29874926185ae7b8bdbbfcd6ceb5cf717b77f9ad9d6b9ee2f6eff35b3af6fddefefdebbd5dac7b89d9bbc568ab58f713b3778ad14490ce01662b1082ad63cc4e85cc2a445c9e93db4f9175a1210d20221520880094e19d8bd19eaddd29c33b17a33d5bbca6128acb16c92ce
  | 4 => 0x6214aa029106d222d65b594c3a4930c18812a00844124085aefb9bdfbfdf7cf25df726bf5fbce9f6b9ee2f6eff35b38973dc1add7e632712633825b8ecc24eb59f733bb77aef176b1ee2766ef15a289259c82ec56b18590a6b031baf4c646211d22229522ca02421a40442a411003febff6fcfdf2f5d7fd7fedf9fbe5eba
  | 5 => 0x6b7deee7fdefdeeed6fbddcffbdfbddd8d37a18dd7b672b31a6f431baf6ce566244e84371cd94acd67bdd4f7addbccdacf7ba9ef5bb799b102740198a64a12ffbfbfbe9f36fb73ff5f7b7c3e6972e19a1ae028445240c7fdfdfdf4f9b7db96b7daee6dda7daebf67b5f6d3e4df6c5acf6ba9a749b698b186d4110a924c10
  | 6 => 0x66d6fa4bf1dfd6becdadf497e3bfad7fffbff7fdfff6f7f7b637cadb9eedade66c6f84b71dd94bdfffffffffffffffdbffffbbff7ff7bffbe7fcbdbbfededeffbfffbfbf7eff77ff7fff7f7efdfeedbefffabef5fb79dffd7fedf9fbe5ebaf78ff93b377cbd34cd2df41762bdac6d9a1be02cc57250d353a7763fce7eb77
  | 7 => 0xdffffddffbffbdffdf3fe5eddff6f6f33e7fc35bafece5e
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1841400061010001840000051050001040000021060000841400021010000840000000060000001400000040000000c0000002000000040000000
  | 1 => 0x234042000e020804180820100124414000e10600030418000a10600028414000a101000284000009100000204040006106
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 30 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 115 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 19 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 115 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 115 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 115 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 115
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
  | 3 => 6
  | 4 => 245
  | 5 => 751
  | 6 => 122
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xebdebe84c6ce258ab689d129462f60833005fa242da307fd
  | 4, 0 => 0x436a256142bb6da342b0bc0d420e42074131a563408ec77c405587ae3c9081f03c211d103add02313a3e63fb3a25307738ef27bf38c69bf3389e5cdc37b5d9ff35fd1e7d35b91eb233ab6be833534943333677702d9855e72d78590c2d71e0262cb77ecd2c2054ae2a13bdfb28a5cb19280668f427abcf1b247e5adb2412e4a623c90f5523a653fb22c2ad1d21086d43205a136d1fed79861ee6a54f1dffcea51dae00ec1c3d5fc81bdfc02a1bd7c7c2196a6fe4185b283e14e754f21348b012132a25db0ef5b39e0e449f680d3c26a90b339d2609a040b80900e39107f86ad207ec9f9d07009430061ba8cc059b6c05047dadee040e53c503bcd3af02b7958f
  | 4, 1 => 0x894b1e6788f6503a87fcdf528658056684c90f1c83ba5f3883b3e6528374051a82f984f982d36d7a821077d481fb84ee80bf20997ff7e1b57d500c627bce0d1f7bc1d16c7ba2ca957b4d2f727a0b158179e72166790b7cf97904b34978e4b66e74e6ef1772ebf6c96da83af26cea64a86cde0a7f68b8c805682f42ae68164dff674c1d8c6693b6166608ae5a6555ffbe654e4d01650bac9c611963335fc24a095e3a70fe5c57dc065aa400c85a70191057a08a91572f50795699b65a558cda7a5490883a53b1c5a0538ea9d34ea4f45b4e9cfbf34d299fd94cd336544c81db414c3b66ae4c00d5474b4673ee4b205c6f4a871e3749ca699547eebca2464648c8
  | 4, 2 => 0xcddf6dfacd3d94c3cae56bbbc93326acc7bdc879c76bfac0c5bcae69c439308dc420cab9c3096a04c30013d0c2f99aeac2c99c78c247dfecc23f3991ba626b71b950ca19b8a1f663b84a67e1b802993cb7aaf2c0b6fa207db299b045b217ad88b0be8e04ade290bdab21bdfcaafa1088a89ed4e6a82d9acea4e6fa87a49d75b3a43d2623a29baddba0ce68fc9fa33eb09f7379f19f6b4b7c9f5d84869dfb1ad29dbbbf659d8025969d015e0c9c1ea6c49b2326c99a1151bd99064da4955a330e944898fb93c32771930f94c6930c8c5c90ed2f7d907fab7b8fb8e9b58f09f5f98e4848918ce6209e8bc1e5108b476b9289ed721489ea7b8e89cd75398991e807
  | 4, 3 => 0xfec0de37fdcdb843fc8fff91fc7be65afbf85addfadf7bdffad9eb66f7171034f699ec3df5becf1bf59f8ab2f590739cf3a22ee7f2efbcdff25a5713f21c6b23f1c85ce9f16c2c2ef11efcadedb36429ed284555ec15fe4aeb0f9c12ea052d9de8a70262e8034cf2e77af99ce4c171c6e36cada0e2ad2193df2f84d3dd775166dc9a0b92dc92132adc5b3352daf48cd0d91573a6d902a744d89975a5d8602d3ed795fccbd7564fbbd6ad84c6d483d368d3d1b7cfd2f9cf43d266dcced1c462c8d1708413d0d6601cd04559c7cfc61ebfce07c536
  | 5, 0 => 0x213881a9212d605f2126742b20e8cee720973a4c1facef331f57188b1f2daf9c1de5f1671ddccfe31dcade151ce0c2911cb2c83e1ca9f09d1b1bb98d1a42921d197f868118cfdf7917b59df217742acd1716de1216d458891546752b153941611538ddec14c2261d141b98c5134febe1133682c31234642d1205948f11ed3c82110acc311028ac7e0fe529ee0fa6f0f90e722b900e3afd620e367e880e05e20a0d4ce9a80ab0328e0a43faea0a23838c09ff24ce09355bf408fb0c35080c4d3c07f86ad2069eeba0064d091705b60f2f054b44cf04bb68f704a36d7603f1a01d0348b38f02ff4235029868f40252079a0248e6b80244e0dc0104ffaf0043e198
  | 5, 1 => 0x335c748b32bfae333288ef6e319e9ad43184243e317bbe02314fe3c93124a3f83121983e310cfdba3109826f30fed538307d4e083042cd473010b776300320372ffd9ba92fea7a9c2f59bae42f4ab8c12ecaa5b62ec2c7592e4aa4b62e44e83a2e0e985a2dca4bc22d8a86e12d78590c2d71e0262d6141352d2deca02d0e39b32cfde3de2cb77ecd2cb15f712c6a530c2c4134062be9d10f2b6ce8452b6b2e2b2ac60cca29d13ebb29b8cbce278636ac2781b7d22733818c27150a782712847326b9630d26ab1b33268e8ec0267abbda25aadfcf2599e4c02577f20a24ca24d3243ac3ed23c90f55236ebcd622dd56c422c2ad1d223d9a29220fa6a821e7ef90
  | 5, 2 => 0x472bdd1a471905c1462f9ad945d515d145ac40f244f64d1944949f74446766a443d60cad43c0726a43a86cfe439d31c54388ffe142d147ff42afd87142adb9254186fcb0417734f64125597740ebdf0240a7f0e0405174c13fc247063ef757253ef322d73e0b44d23d755a223d1bcc323cc5ca163ca2e5333c42ecce3c04647d3bdb58733b84a8683b67c33e3b59f20f3af0a7fa3ae9f5ff3ac59ea33ab253403a305a133a203a2e3a1e9a5939f7f1e738afa4683884d9ac3800107c3748768a373087c7372b948136ea3d2836939fa0365716a8364fb0ad35e63e3335daba1c35acf5a735a2a469355477e735455cab350483ec33e957ba33ab6be833a74efd
  | 5, 3 => 0x5a47262059de88f259c24e5b59a75ac45952cf2f5920eeb9587f48c6587392a55860bccb585d28c8585bbf0e58310aca580536ab57a08a91578f590456cb141d562d28e855e4430755990272558fe0ee5570dde2553009bc54f0c32054ad23c154a931355465d94953d20c36535051ef534e43f752d924c7529463d65139272a511ab91d510312ca50fa0bc850e96d115027c659502558834f549b254f4eb5214f3f9b224ea4f45b4e4fbd364db1e9f14d8e6f644d0656f04c715d114bc195084ba673e74b57801e4afa792d4ab278a349fb7ca949d20bfb49b718b649a5c7fd490d6b5b487b108c48789b2d481f22e74816716d47fc827147875a4e476fd906
  | 5, 4 => 0x6d6061b66d5a5b5e6d544cf26c99bdc16c285cea6b7d44eb6b5a60086b297de669fdbc8d69299a8d68d7b50368ab7264687303536839b50468219fae67f8acff679d8ba76748f12e66789fb96675d8646611a2a565a1b7fd64e0fdab64b431bc647d038e647884b4646c46f46464707c63fb02f663da297462e1166061d14d766186accf615c65bf6140ed3d6138bc716120308a6110852460b7cc6660a59ec3606589b8602e837f5fd913135f7075e55f5c56ca5f3d12615f3947b75f34c8dd5eecbfcd5e558caf5e483c815e30625c5e1135b95da8b9f75d71f1f15d594aa55d2145f75ce0f1cc5c0ecff45bb5a2b65baf004a5b65e4985b2565f65afd6f23
  | 5, 5 => 0x8602ce418507f4608505a3cd848caae2843bdaf383eefca182d36d7a82826e938207ccc481c3740a813b3d9a8122646780cf7bb080c0d54980bcaa737fd233f27fcba5897fb1869d7f48ef0b7f3a6b597e5b1f957cf081a07c75dfd17c6b329a7c0a0d977bb5d36d7b69f90b7b4044bd7a247d7b7a18b53879eb0cbc79b7021879936ec5792a7949791f5cf07867e37478434fda767073fe75f81ea8750fb7f874bc4026748c90a674837e43747827c4742edb5c7408d5d673c0b69172e1ac1772baee31722baab471faec2270e44f6c70a80501709e1bdf700bf9976fa2b9a86f9012076f2a33916edc3cdf6ea992696e720ba56dc0f8cb6db6bf2a6d6b376e
  | 5, 6 => 0xa01981239fab3e509f5f7fd69f56a6619f434a1f9eddba529d29867a9c1f60029abb12839aab6fa89a1812d999b4b0b799b15d2c9885a4a397030fa696cca33c9655067c95e37367958318c294d4570294962f85944bb3b594171d6e93e76dee93c32771939080189327360392f3b7b092d06e909285632392757f4b918ec741913ab64990aa8c3b9099e6909062aa7b9013e0948ff037468fb847b68f426a0f8f3c0ea78df9c3328d5e9e9c8d53f1658ce392588c82f2bd8c77918c8c6b9f5a8c6034cc8c583c648b468a188a9fc0e388e1b78488df415288db9ce087c62a6a872b0d7a86f105ca865805668652c23c86500cfe864ff5ef863f0a5586252988
  | 5, 7 => 0xb3eaa399b3d9d566b3bd1ea2b39456deb2f355c8b2d37c9fb23706c6b1e235c6b1dde8cdb1ca4710b1a6c8cdb19a1e9fb18f8c6eb17e0007b1726822b163d40db1023feeb0e2d2d1b0be8e04b082fcf3b05aa11fb04d5b0dafdc8670afd0cddeafa03fc6af742548af6d8950af58f54eace307feabd1e71aaac8b42caaa1263faa0e52d3a95b731da93b7090a8ca62a2a89e8869a82c7fe3a7948d7ba755cab3a6c4f6b0a691c358a64e1ee3a64a9c23a5f4f305a5de68bda5dc4a57a581a14ea55e5b3da52eabbda51372c1a50824c2a49d75b3a48451e1a3a9839da39bc320a2f6bd15a257b26ba2015d1fa1813ad9a0f617bea09c671ea05e836fa02b28da
  | 5, 8 => 0xc6858e7ec64dffc3c5fb599cc5d9c02dc5ba8a7bc590daddc581c898c4d88afac496a363c43a9397c2c228bec2b92a17c2a552efc26a6316c25dd191c205cb28c1bf4b17c19c6634c13619d8c10a43ecc1033deec092525dc0289d88c00c81dcbffac222bf61c849bf39e990bf2a6229bf19bb2fbdff011ebdd43265bda92569bd024fe3bcc939fabc53a8d1bc2bd876bbdcf4c4bb89e50abb7856f9bb2303d7bb17a469baa676a8ba741b25b9dee76db9d5ff58b9a7fc9db8651188b83a83a2b802993cb7cd2891b7819de4b70fecfab70c603eb6fa207db6e9a24db6c6bd6ab674bfc4b60a9074b5df4800b576cf09b562bad1b4e3fb9db49a76c9b4441265
  | 5, 9 => 0xdbf8b7b9db9e0b38db803df6db6c08b7db5c94a8db25627fd95dc771d954821bd8d6b3e3d8b0fc10d84474edd82957cfd7cc922ed78d1453d7564fbbd7154ef3d6f0779ed6bf1a85d6bbddb2d687ec57d6836d7dd6143a1ed603ee22d5f38cc9d57c7185d53b665fd520f451d3d1b7cfd344c6f0d33bccb6d2dc5a58d2976adcd280956ad2707281d1c462c8d155fa59d133a7e7d1115c53d0fd3b7dd0d07e47d03a3754d0360555d02d12e8cf938b7cceebda95ce13291fcdcba191cd0857eccc494090cc090974cb51be24cb1de3ffcafe4652cab54c6dcaa6c8bbca955ab1ca289056c9ecbb29c83811b1c7d26118c7af7c35c76bfac0c6f72193c6aca21f
  | 5, 10 => 0xf088b25bf054f0b6eff6b6e3efed94adeedb7db5ee7a0de0ee27d0cfedbda17fed7f05daeceeac8dec970ca8ec455373ebdc1928ebcae0d1eba49adeeb2a45b9eb179bb2eae52480eae2a58dea4cc150ea358614ea157c8ae9d8ff49e959d9d8e8bd3e29e8b550f9e895e3dce80db22ae6fc5853e6323d72e5a0a058e553378de5405244e4d66fe5e4a45a14e3edf7e0e3e7348ae2eb0d65e2ad2193e2a904a8e2a23af8e29467ace2823e1de27bc537e1c163dee154bba9e1122ae9e0d4d6a4e0519974e0234de9e0028ce7e0008ae3dfdf90eedfbab0bbdf83828ddf7f03b3df04d5e2de5ce8f1de5b708fde554797de250425de1a6fbadd6d13a6dcbb35cd
  | 5, 11 => 0xffeb22bcff8c494eff4632c8feed802afe7dd1f8fe5fb32afe10b3d2fd6fbf74fd5172e1fd0c3dcbfcb39f9cfc90250ffc080c9bfb862ceffac552b0fa68b86ff9fc2ed8f9c8acf7f9b8dc33f987a5dff938c341f8a77da8f8541508f84f6560f7d713ebf74c6938f6a0899bf6718eb1f5becf1bf508c4b8f5046dc2f4adf69df436c004f3998cd0f39005cff386c575f36b8ca6f3691c4ff35b82d2f2c22815f2aa22a9f29ee770f2272c30f1ba7c45f1af6ed0f15ccdc4f1280f82
  | 6, 0 => 0x84b9413c80bacf817fd233f27f3a6b597edeee257e54720677c15418775b83f574bc40266fa9d4856dfca25c6d9ea6196b5a600868d7b50367671f3d64e0fdab6464707c645faade62d054085f5c56ca5f34c8dd5ea1f5715dc3639e5b21cde1558fe0ee53d30dc35082f0844d6e3e8d451c25ca43d60cad417734f63e9cb5cc3cb872a037e2d696350483ec3452d41c27a425ed2771ba14272d0aa9268e8ec022dd56c4206445191e37fe781a5c15b31a2084a21774b8fe143eadee141afc3a13df5eba13bbb56c136fe43b102bb2f210143efe0fe823d20e722b900e3afd620e367e880ba026440a23838c07549183069eeba004bb68f7039db2180305e97f
  | 6, 1 => 0xffeb22bcfeaf2fbbf90b53ebf5f5c413f39005cfefed94adefdc9204eae3534be8b550f9e89d07c2e82feea2e608ba49e50d0548e0ee819be0519974db5c94a8d933ff67d85e5719d7e73bd5d7cc922ed038b5aecdd2c577cd6910a2caa6c8bbc42a1567c2f056dec092525dbd8dce27b9c54e08b3bd1ea2b2f355c8b21622dcad5dfa19ad268790a7fb859da7ddc20ca6c1b85aa5e0747da05e836f9fed385c9f7ba5479d29867a9c82dd299c5d35e29940e96297280e909655067c95f866ac923da9b691709b6e90c33f5a8ff037468f376c6f8c6034cc88d29d3987d8698e872b0d7a85429abf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x37c8ef91
  | 4, 0 => 0x1ef738b4a1244b16cd292001b3b620009ac6f23998c138d103ad64c3cb6724dcd4c96023641cca25
  | 4, 1 => 0xa4a26455a4d008521c84e463501db10b911947519336bdd38268b84c05008d4107963226b4724452
  | 4, 2 => 0x9012c95e4045929363164a4b000fc057879a1d11444798a249cb6761f3160633101eb78cac690b1
  | 4, 3 => 0x50ac47d48493eb8211111e304c79dd10210404636a88eddc484573204c6e201d84
  | 5, 0 => 0x9040d2143109c821063223e22634040482b22471980200040da15806b82d00261202281466544482
  | 5, 1 => 0x806d0a00f490a0990001d1291881169e2504de21c4f32440204ca83906d21c0d20244294e001132
  | 5, 2 => 0x86a44a4400800988168405c06900d216312ce210008098c00014919c4046c48d081849800400007
  | 5, 3 => 0x280918ce342940439620704202046700809181809948801c04184e96a4999c5292b80b210079b4e0
  | 5, 4 => 0x1065119401000af48c64a1402010ad735a0624a511113200446c9203b900000a144c80434648848d
  | 5, 5 => 0xa63a04084c66f000a020c00144a0380811300008ea02c9000901108a23020129b4a220844a0aa8
  | 5, 6 => 0x3c80042c24205c189d320048809424095270450390c6400011090a088060001a089c0e080c028225
  | 5, 7 => 0x3901208264880530810d3c40039400415911b4e08a4e138660a90112942311041894e211133244a5
  | 5, 8 => 0x154b3490148800048c871b4a9180b328d60a822d01474080b52b4444ad8f0c460200804092d03a25
  | 5, 9 => 0x2801301482024080000509c613b663695c00141149c02a156094db33922708da4a800144c2501411
  | 5, 10 => 0x81c03e5020b1c02166f9224088862282202b4910900c4800768ca000404016200ce93026850b5c1
  | 5, 11 => 0x4840162029c05694516150000d6024c15044912c62023803000a200522
  | 6, 0 => 0x800008800280050140501401004a0004a1184202800018400280200140300060184010100000000
  | 6, 1 => 0x20280250840000000000040000028081014000800120c2128041200a1080000800000020
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_236 roots_236 5 s ws hint
  | 1 => checkCutEntry dom_375 roots_375 5 s ws hint
  | 2 => checkCutEntry dom_409 roots_409 4 s ws hint
  | 3 => checkCutEntry dom_432 roots_432 4 s ws hint
  | 4 => checkCutEntry dom_458 roots_458 4 s ws hint
  | 5 => checkCutEntry dom_466 roots_466 5 s ws hint
  | 6 => checkCutEntry dom_471 roots_471 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_472 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_236 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_375 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_409 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_432 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_458 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_466 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_471 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_472 goalM u ys) : RunD dom_472 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_472 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 163 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 163 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split (range_split z4_72 z4_96) (range_split z4_120 z4_144)))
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
private theorem z5_360 : ∀ i, 360 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_408 : ∀ i, 408 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 442 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 442 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 (range_split z5_288 z5_312))) (range_split (range_split z5_336 z5_360) (range_split z5_384 (range_split z5_408 z5_432)))))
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
private theorem z6_120 : ∀ i, 120 ≤ i → i < 142 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 22 120 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 142 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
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
def RootG (s : Nat) := ((roots_472.map (· &&& dom_472)).sublists.all
  (rootCheck dom_472 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_472 roots_472 goal_472 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_472

theorem low_472 : Lower dom_472 roots_472 goal_472 8 := S_472.noCircuit

def dom_566 : Nat := 0xf0f0f0f
def goal_566 : Nat := 0x10a0300
def roots_566 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_566 : Lower dom_566 roots_566 goal_566 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 16, 17)] (by decide +kernel) (by decide +kernel) low_298

def dom_616 : Nat := 0xf0f0f0f0
def goal_616 : Nat := 0x10f01010
def roots_616 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_616 : Lower dom_616 roots_616 goal_616 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 4, 5)] (by decide +kernel) (by decide +kernel) low_125

def dom_635 : Nat := 0xff00ff
def goal_635 : Nat := 0xfa0010
def roots_635 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_635 : Lower dom_635 roots_635 goal_635 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 4, 6)] (by decide +kernel) (by decide +kernel) low_432

def dom_669 : Nat := 0xffff
def goal_669 : Nat := 0x1310
def roots_669 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_669 : Lower dom_669 roots_669 goal_669 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_458

def dom_678 : Nat := 0xffff0000
def goal_678 : Nat := 0x11fa0000
def roots_678 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_678 : Lower dom_678 roots_678 goal_678 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000, 24, 26)] (by decide +kernel) (by decide +kernel) low_466

def dom_683 : Nat := 0xffffffff
def goal_683 : Nat := 0x11fa1310
def roots_683 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_683 : Lower dom_683 roots_683 goal_683 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_472

def dom_684 : Nat := 0xffffffff
def goal_684 : Nat := 0x11fa1310
def roots_684 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_684
def pairsG : List (Nat × Nat) := [(18, 19), (1, 9), (5, 21), (16, 17), (6, 22), (3, 19), (16, 20), (16, 24), (7, 23), (0, 8), (18, 22), (1, 17), (0, 4), (25, 9), (14, 12), (29, 21), (13, 12), (30, 22), (11, 9), (6, 4), (25, 24), (26, 24), (27, 19), (5, 4), (13, 9), (30, 28), (29, 28), (25, 17), (31, 23), (10, 8), (0, 9), (2, 19), (16, 22), (1, 19), (18, 23), (3, 23), (0, 24), (16, 21), (0, 20), (5, 23), (6, 23), (0, 12), (1, 21), (0, 17), (16, 19), (16, 28), (2, 22), (16, 4), (6, 12), (26, 28), (26, 19), (5, 12), (10, 9), (16, 8), (25, 28), (25, 19), (13, 21), (7, 22), (5, 17), (14, 22), (18, 20), (27, 23), (3, 9), (10, 24), (11, 19), (7, 21), (18, 24), (14, 28), (3, 17), (5, 9), (10, 12), (29, 23), (25, 21), (13, 28), (30, 23), (26, 22), (6, 20), (15, 23), (1, 8), (2, 4), (7, 19), (18, 17), (5, 20), (2, 8), (1, 4), (30, 12), (27, 24), (31, 22), (29, 12), (7, 4), (27, 9), (29, 17), (14, 4), (13, 8), (31, 21), (13, 4), (14, 8), (15, 12), (29, 9), (27, 17), (11, 8), (25, 8), (15, 9), (30, 20), (29, 24), (26, 8), (29, 20), (30, 24), (31, 19), (31, 28), (1, 23), (2, 23), (0, 19), (0, 28), (0, 21), (0, 22), (16, 23), (10, 28), (10, 19), (18, 28), (6, 21), (25, 23), (26, 23), (2, 9), (1, 24), (2, 20), (11, 23), (16, 12)]
def r1sG : List Nat := [0x12, 0x1, 0x5, 0x10, 0x6, 0x3, 0x10, 0x10, 0x7, 0x0, 0x12, 0x1, 0x0, 0x19, 0xe, 0x1d, 0xd, 0x1e, 0xb, 0x6, 0x19, 0x1a, 0x1b, 0x5, 0xd, 0x1e, 0x1d, 0x19, 0x1f, 0xa, 0x0, 0x2, 0x10, 0x1, 0x12, 0x3, 0x0, 0x10, 0x0, 0x5, 0x6, 0x0, 0x1, 0x0, 0x10, 0x10, 0x2, 0x10, 0x6, 0x1a, 0x1a, 0x5, 0xa, 0x10, 0x19, 0x19, 0xd, 0x7, 0x5, 0xe, 0x12, 0x1b, 0x3, 0xa, 0xb, 0x7, 0x12, 0xe, 0x3, 0x5, 0xa, 0x1d, 0x19, 0xd, 0x1e, 0x1a, 0x6, 0xf, 0x1, 0x2, 0x7, 0x12, 0x5, 0x2, 0x1, 0x1e, 0x1b, 0x1f, 0x1d, 0x7, 0x1b, 0x1d, 0xe, 0xd, 0x1f, 0xd, 0xe, 0xf, 0x1d, 0x1b, 0xb, 0x19, 0xf, 0x1e, 0x1d, 0x1a, 0x1d, 0x1e, 0x1f, 0x1f, 0x1, 0x2, 0x0, 0x0, 0x0, 0x0, 0x10, 0xa, 0xa, 0x12, 0x6, 0x19, 0x1a, 0x2, 0x1, 0x2, 0xb, 0x10]
def r2sG : List Nat := [0x13, 0x9, 0x15, 0x11, 0x16, 0x13, 0x14, 0x18, 0x17, 0x8, 0x16, 0x11, 0x4, 0x9, 0xc, 0x15, 0xc, 0x16, 0x9, 0x4, 0x18, 0x18, 0x13, 0x4, 0x9, 0x1c, 0x1c, 0x11, 0x17, 0x8, 0x9, 0x13, 0x16, 0x13, 0x17, 0x17, 0x18, 0x15, 0x14, 0x17, 0x17, 0xc, 0x15, 0x11, 0x13, 0x1c, 0x16, 0x4, 0xc, 0x1c, 0x13, 0xc, 0x9, 0x8, 0x1c, 0x13, 0x15, 0x16, 0x11, 0x16, 0x14, 0x17, 0x9, 0x18, 0x13, 0x15, 0x18, 0x1c, 0x11, 0x9, 0xc, 0x17, 0x15, 0x1c, 0x17, 0x16, 0x14, 0x17, 0x8, 0x4, 0x13, 0x11, 0x14, 0x8, 0x4, 0xc, 0x18, 0x16, 0xc, 0x4, 0x9, 0x11, 0x4, 0x8, 0x15, 0x4, 0x8, 0xc, 0x9, 0x11, 0x8, 0x8, 0x9, 0x14, 0x18, 0x8, 0x14, 0x18, 0x13, 0x1c, 0x17, 0x17, 0x13, 0x1c, 0x15, 0x16, 0x17, 0x1c, 0x13, 0x1c, 0x15, 0x17, 0x17, 0x9, 0x18, 0x14, 0x17, 0xc]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x50505040404, 0x60606040404, 0x70707040404]
def goalM : Nat := goal_684 &&& dom_684
def NN : Nat → Nat
  | 4 => 1
  | 5 => 91
  | 6 => 279
  | 7 => 165
  | 8 => 20
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x61300b1c
  | 5, 0 => 0xa18f25909aa6a5d89a15fa8b97b98cad969b57c295553f83950db36f933adc7b9068a7f08e7f07338d42144689a219bd89602ebe88b5d92085c93e808278bb2181dabb107e64566d7e2b5d9b7dc6feea7577ef446fb50fb667d5829f6432578962f10f0360e99f8b5fdf9beb5e54ee4b586a6a975848733d580ab8e4578ecc01547563e752418ad14f54f0314e40a33e4d2ccf104b666cc14265c06b41f5c84c3f7ee48b3c1b61d138b9011238488b5535e8b1ff3095a6e12db9676b2c777ff42c47d28a2c2a56952aa184df28142b2927e09ffc262e2dc823e4607c23c2692221f7f3161b1c9f4913b000500c714c6a066c338404ab5968047bc7f301caae55
  | 5, 1 => 0xffe8876ffdc2d9b0fd8f4e83f7a6a19df161bb35ed1a4290e8fefd24e2946425df29f635d83d17aad07328cbd0358fe3c8840feec74e8b61c6dcf63fc4b60c52bd4c5efeba4f6517b2b167b6b286c10db16e72dcafe6ce8bae0d3039ad978286ac2c0c89abec3d93a795d59e
  | 6, 0 => 0x3bb221af3af23d9f3ab0731939ae5ff1396c74f2395e67b7382957bc375e32e0365740493646b8aa355c69aa35158555346e918a3465002633be143a337cebc4328501553248e3cb3235091b3215589e2fd169332ec602422c2cabb82729d2b425c70b1925c401ca243c5d7923df3a6623c3e23b2342beb61fc5c33c1f79839a1de4b8f21c2455471b9dc5711b6fba831ae126f519cce36a190788a317e28e2a17e1c8d31791d099171a6e4015f595f613f6e81613eda60c120185910fe263470f0d163e0cd399c30c14f5d50aec4b7d0aea6c850ad9dba80ac433dc06eb4e7b06289bd104f932e60496729d04784b6d043c24ca01c0ae8f0195b02c00e9e491
  | 6, 1 => 0x7b47ce5579e9c85879cfef9c796a729a77e6f97576ebca8676e8c137769a71fc75611ce6743e165d720a3b4171668bee70758be76fc6cc166f76205d6ee345c46d9b7ad36d39f33e6d222fec6d065b786c26ca016c10cd336a75ecd76a6259386a32628969c91aec698d0c2f68f6c7c068d445576889a6ed67e87441677445a167640716664208c6653a5091651bb0fc61af8459613c88c560a891c260a495d3604f8afc5f60a3c259c0120a59695d4c58b1525d55c58112559567db53d515814fa4d6cc4fa2a9644f3d70c54f1921214c5353084c2ed274499c63274699504342e8a1c54172ab264169a659414e29f73fd9bb9f3f7076a03edcfdfe3e46b298
  | 6, 2 => 0xad6018d5aa24ccbda9c1caeea9783f40a8fc8faca87d017ca80eb280a735137ca562fc09a55f001aa3f496a4a3ae418da231298da21173399fa1db069e7a7c519c5b8cba99fb6a8c997d9f7d98a78db19777191e971ce01195d4f211956fa9a69530690a952a9fee94c2b5249427c2c293de5da893d6d25f939c72a99348193992eaf62692daf86691bf0df9915cc90c90b151ce8fe3ccb08f8ba20a8e8731c38da0b6f98cef0e2b8cb4ff0c8cafea5b8c6da7a48b53ba8a8aa5ce2c8aa0dc7587dc34b886ee49ea8616f7b3859e37c88549b090842ae0e78426ee5683777dd9832851d282c7a15782c6ad598227ff86811c8b777ecf792d7eab3e337e667ce3
  | 6, 3 => 0xe8778f9de72fe04ce6824a61e5f4a550e58f5aa1e46cd8a6e464cb04e449875ae349d21de1e22b3fe16d7a84e15164abe11d824ae07247aedd72e98cdd22f152dc9724dedc121738dbd74a58db1c88f3da68e4f3d96e14f8d8e8c029d898c7efd7e00117d702f70ed6b5503cd4811c31d24f744dd13b2bafd0f940b0cf2caff3ce03a998cdbda3fbcb370373cb0ca58bca52abf7ca10c0f8c9db499ec66432ecc562d5cac11dcf80bf8e2810be24dce1bd629839bd3be33bbb02a347ba4f489bba1b872dba13798bb8c989d1b7ae5bedb790d9c6b7818fa0b71c290bb6fec53cb6cc30d1b660c52bb381053cb2b16c8fb194ffe4b0cb377aadfab5c8ad8eaf9e
  | 6, 4 => 0xffdef60bff401c19fd48bec1fc10b306fbc0baccfb63005afaa3c64efa986b14f8584b56f76bd6d6f58854ecf4621271f2235551f054e802ef4cd18beebcb49bedb6f9f3eda0f92ced6aec17ed376bc3eaf1e572e9a5969de95eaed7
  | 7, 0 => 0x770f4e3f764585d575d434127308fdf9701649ba6f367d346e245b706caf61d76c44dd8a6be726d86be43cfb6add4a646ad94e7569676b8f673bdbb8670b0b7066bb133665894a3463f4caac5b6e43635b4f406c5aa47af958c26794586544815767f31d53d11bc9522a38b650ce08e55081c56d4f6731104dc3a3e64cee56dd4c6898454c67d2ee4c17dab449a52f4244686d6243e31893439320594318489241690f40411917063fdbc0b63fae35903f4a3df7315e8b562e71161b2cde55712941749e2515df9724daf21d2216817521c6893b1ea802361e2ba0b8151f252712d00b3f105d54730eeeef0e0d0dfe170974d4bb06257e5f055409fa002ac174
  | 7, 1 => 0xd4876499d1814d14cfb7b15bcd3587facba2ea2cca5afc2cc9b67325c75b9e0ac70ba5d0c5375be9c4ba6a74c13b0927c0a4267ec0662372bfced975bd299b96bce62531ba9d01ceb9bba6c6b8e659bdb7fd87f4b7eab974b74dab72b6ae09a1b331484eb2b1ba1eade2fa2fad5db9eeac6d0390a9e72701a8c42078a690455ca5ec9609a44cd631a385b72da18c6593a15a2756a15198b3a096d74e9f5f58909ee863539eb86ca49e13164a9d7cd1db9d5a4f729d0fb1089a7d73b99a2d7b7f99c05aac959813a094d5951794c2c697925b8bc49241ef5386981ddb8508766b839f2b3c82dce6947f95d5887cfbddfb7ab5bcec79cc812e7891b3b8776eabe0
  | 7, 2 => 0xffbd0d8efed8b612fe96cb13fb43d8d8f9e8dfe5f9818a2df97e1a4bf80397ccf7af5776f414322bf3d9f264f1e8a254f114d409f0c4dbcfeee94432eea19148ee9983a6ee994bf8ed2257f0ec16e3e1eba23326eb523aece5514195e2f6cc52e251e373e214b9b9e201eb39e1e622f0e0ea08dee05b7550dde07f51dc94bc9bdc0e4c9adb6fe451d869ccccd8344ba8d55cb1a2
  | 8, 0 => 0xea902df2e269044ad5d7a2ceceef2316b98e8086b762f0afb41bdfa3aacb8ff0a78f08148fd54a8762f72036599be9b2569c8b90564c935634b0cb8f2c35619121a8620b14e17f6b09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xcaad30a4
  | 5, 0 => 0xd14d5a73ebbb2ab4e2969cb94ad3ae8a6f961d5c74d59d00ba1f384e35742e4e586abe569868a5a6f9dab3ab2d5a71a0174537cb8eae7a72d5a757cdd38d00ba283e589d602b4e3402cb569c68a5
  | 5, 1 => 0x569c68800b4d5a71e0169be4e6002ef7cdd38d5a6f99a800b4d5a706015f334e3402efcd4d5a75a6ad39620ba16a72c35746566c53ae8589cb0d5d14d3972cba332b4e35539b2c3402e8569c90d5
  | 5, 2 => 0xd0ad38d06af97271a01743e5e9c6ae8a6f9aa75a6dd39600bbf1d3567576be56746ae5a6cd3805df2d5a71ab2e4ab4e357463a6cd3ae8c6ace8d5d14d7272cb4df2b4c29699d365802e87c9cd0d5
  | 5, 3 => 0xd1968334eba32b34e3577d3569c7ae8569ca0d57cb538d00ba32ab4c355f2b4e706aefa6ad3835a6f939700ba0e9b2c35743e4e646aedcb4d59d5db4d5a702ba15a71e35743e4e606aed9aad38d5
  | 5, 4 => 0xd18e9b64eba29bc569d69be589c02e87c9cb8d5d14d9a702bbe9b74e59742b4c343ae8a6f97a757ce14a71aaad4a72c35559d2c3402ab4e806805d74df334eba29ab3a0d74374e586ae8cb4d3985
  | 5, 5 => 0x1255a72c35743e589c6ae3569c68057ced5a71aba29ce6e9d5f374e3452be3a6c6805d0ad3161aba1f2e3a3577d37c9cbabe569c80d5
  | 6, 0 => 0xd1955a72c35b460a6f9ba767cad38d0c01b465a2f95a76d0f959d1a29a9c87cad3806d185f2b4e35b45ca6f95a76d14e82b3a5980537cad3905d0ad3961a05b453569cf016a6ad3a12c01b43e569c68c601a1f2d4e3569ab4e589806
  | 6, 1 => 0x1a29be5c9d77e1a6f95a76a715f2b4e01b453569cb0e601a159d2c3574427cad38d601a15a740355f2b4e746806d0f9cab3a35b43e5674b0d601a29ab4c597465a0ad3966d1529be5675b43e5c9c68a6bd4df2b4201b45e569cb0d6
  | 6, 2 => 0xd135cab4e358068a6f96275d1355a72c358063a6ad3805d14df33629db1d37cad3806014df3b569d74537cace936d14df334e01b43e56a538d6d0f959d1a01b45d7cad38d6d196a3e569db7537cad38a6d19e9be569db456a7415a76
  | 6, 3 => 0xd14e3be569d80537cdd3805d0ad3a12c35b465a6e559d6d14dcab4e05b465a6ace966def95a74a35b42b4e5898d6a0f95a71a01b4537cad38c6d18e9ab4e75b461a6f959d6014e4ab4e5969c37cad3806a6ad3962201b463b74d5a76
  | 6, 4 => 0xd0ad3961a29805396ad3805d195f2b4e299fbe569c6806a72df2b4e01b45398f95a76d18e9d05675b453a4f959d67cf55a71a01acd37cad38067cad38e1a01b4487cad38d6d14e8ab4e59b4537cace8a6db4df2b4e75b450569cb136
  | 6, 5 => 0xa6ad4272c01b455a6ad3966d18df2b4e358068cd4d5a75d14d59d2c4db453a5355a76a741f2b3a01b4437cace8d6dda32ab4e35a9ab4e94b006a6f959d1a01b465c7415a76d1529ab4e59b4537cdd38d6d105f2b4e35b45380ad38d6
  | 6, 6 => 0xdfa29be669da9be7aace806d14e82b4e0db45a7cad38d6d101f2b4e35b7e87cace8d6d14e5ab4e35af3e569c6806d0ad3962235b4537ccd3986caf95a71a01b42b4e586806dda1f2b3a358068c6ad38d5d18e9ab4e8db4537cad3826
  | 6, 7 => 0xd1361ab4e35806fc74d5a75d1869ab4e59a9bf7cace806d165f2b4e3580537ccd380500f95a94e3577e3a6f95a7600f959d1a0174497cad38d601b5f2b4e3540687cdd38d5cb41f2b4e019f3d569d28d601a202b4e3574537cdd3976
  | 6, 8 => 0xd18ef53569da9ab4e74b00601a25ab4e3577d392f95a76dda15a71a1db453569cb0a6d9a29be669db7689aad38d6d0f95a71a2db44b7cad38d601be9be6e9d5f2b4e786806c94df2b4e01b459a0f95a76a8f95a71a01b7daa6f95a76
  | 6, 9 => 0xd1769ab4e598068c74d59d5d14df334e35b6dea6f95a76d0f95a72a35b465a6f9ba76d18e9be56759f2b4e343806d14df37609da9be56a0f0069af95a71a01b42b549cb0d6d14df2b4c35b453a4ad3966a6f9d2b4e01b768cb4d59d6
  | 6, 10 => 0x1b69be56757457a6f95a76d0f95a71a25b453a0f99a7601be9cb569d74507cace8d6d0ad3a52c35805397255a757cad3a11a01b45386f959d6a6ad3962a01b7d396f95a76cb4df2b3a01806dcb4d5a75a6f95a70201b4535674b006
  | 6, 11 => 0x1a1f334e355f2b4e345006a725f2b4e35b45fa6f99a76a94df2b3a01b7d3a0f959d601a1f2b4c3577d3569d2966a7415a72c01b443569cb0d6cb4d5a73c01b43e7aace8d6a6f95a74401b7d37cad3956d18e9ab4e79a9ab4e586806
  | 6, 12 => 0xad3961a01743f7cad38d6cb51f2b4e01b4537cad38b6d191f2b4e35b45ea6ad09667ce55a71a01806da7355a757cad3961a018068a6ad3835d18a9be569db4e87cace8d6d0ad3961a19b7e8569cb0d6c94df2b4e95b768569cb0d6
  | 6, 13 => 0xd14df2b4e25b4537cb938d6d0ad3962a35b4537cdda276d195f2b3a35b43e569c681601a32d3569969be569c98060125f2b4e3574538aad3966d5a15a72c35a9bf569cb006d0ad39d2c358068a6ad38f5d14df2b3a558068a6f93985
  | 6, 14 => 0xdf4d5a72c55b45aa6ad3966d1415a72c35b7e8a6ace966d1955a73c35af53569cb006cb4dcab4e01b2d3569cb006dda29ab3a599f2b4e9468a6d14df2b3a39b457a6ad3966d14df2b4e11b465a0f959d6d141f2b4e058068cb4d9a75
  | 6, 15 => 0xd14e5c4569d9f2b549c6806d195f2b4e39b4537cb538d6d10df2b4e2980535674b005d14dfbe5675b4537cad3856d14e4ab4e59b464a6f959d6a6f9cab3a01b465a0ad39e6a6f959d2c018068a6dd3965d14df396e9db4537cdd3966
  | 6, 16 => 0xcf4e4be569d9f2b509c6806d3a15a72c35b4535674b156d14df2b3a05b45396e55a767cad3a51a01b43e56746876dcf95a71a29aa53569cb006d14df33649daed37cad3806df4e82b4e59b4538cf95a76d151f2b4e3580687cb938d5
  | 6, 17 => 0x21be569c6806d14d59d2c35b4539ef9ba76a735cab4e01a9cd569cb00601a29be4e5d7458a6f95a76
  | 7, 0 => 0xd1970d37cad3b8001a15a72c3540537cad3a500c0343e72ad38d601a1f2b4e586b68cb4df2b4e85c068a94df2b4ec0343e569c68a6d14df2b4e340380d14e82b4e598068cb4d5a73cda29d07cad396701a29ab4e586b68a6f95a72c35c068a745f2b4ec0343e569d08d6
  | 7, 1 => 0x14df2b4e740300d14df3956758068a6f959d2cc034537cad38a601a2f53569cb300d1969b9569d8068cb4d5a72cdbf4537cad39d7d17a9be72ad3be8bd4df2b4e59f768a6f95a73afa29be569d28d701a30d37cad3b00d14df2b4e4d80687cad38d00c029be56a13806
  | 7, 2 => 0x1a29cd569cb368a6f95a73c01c0537cad38d00da29be569c686701a1f2b4e946b6fd14df2b4e35c068a6f959d00c0345da6f95a76dda29be569c6b80d18e9d0569d80687cad5271ac03453a4f95a76d18e9d07cad3b8001a29ab3a59745ea6f95a700fa32d37cad3807
  | 7, 3 => 0x1a1f2b4e343300dfa1f2b4e358068a721f2b4ec037687cad38d6d14e6be569c0380d14d5a74259b453a0f95a73ae037d37cad3a56d16e9d07cad3be8a6f95a74259c068a6ad39626c029d07cad380601a21be569c6b6ad14df2b4e35f4537cad39d1ae034539ae55a76
  | 7, 4 => 0x1a31d37cad3b6fd17a9be569dc06ed1969ab4edbf465a6f95a77dda2f537cad3be8a6f9eab4e35c068a715f2b4ec035687cad38d6014dfbe569c0300d0f95a73a3580007cad38d00a0345ea6f95a16d14df3d569cebe8cb4df2b4e95f4537cad3a100e029be7aad3806
  | 7, 5 => 0x34537cdd3a80a6f9eab4e95b568cb4df2b4ee0345aa6f95a76d1969be569ceb80d141f2b4e35806fd14df2b3ac0345386f95a76017a9be569c0300d14d5a72c458065a6f95a700c03453569cb00601bb4537caceb0001a31d3569d74537ce55a700fa29be569cb007
  | 7, 6 => 0x1a743e569c6b0001a29cb569d745ea6f95a71afa32d37cad38d701bb4539aad3b6fd14e6be569dc068a72df2b4ec029be569cf00601529be569c0300df4e83e569d80687cf55a71adbf4537cad39e701a2cd37cad3b00014df2b3a014068a725f2b4ec0006da6f95a75
  | 7, 7 => 0x1a32be569c6b68a6f95a73c35f465a6f95a748fa2f537cf55a7701a29d07caceb00d14d5a74a5980537cad3a100da29be72ad3a57d14df2b4e94b380d14df2b4e558068a6f959d1ac029cd7cad3806d17a9d07cad3befd14df2b4e85f465a741f2b4efbb4537cad3a17
  | 7, 8 => 0x14df2b4e580300dfa29ab4e59b453a135f2b4efbf4537ce55a7701bb453569cb36fd14df2b4e59c000d14df334ea034537cad38e6000343e56746ae8a6f95a71a1dc000d14df2b4cba29cd7cad38d701a32d07cad3b68a741f2b4e79c068a6f9eab3ac0345e7cad38d6
  | 7, 9 => 0x1a1f2b4e343b68a6f95a71a29f4537cf55a742e0344d7cad38d601ab453569cb368cb7a9be569dc068a6ad39d2cdab4537ce55a77d5a29be569cb3e8a6f9cab4e75c000a6ad39600a034537ef95a76d14df2b4e74b380d0f95a73c358068c94df2b4ec029be72ad3806
  | 7, 10 => 0x3453569cb15601a32d37caceb00d14df2b4e05b4537cad39d00e0005392f95a75
  | 8, 0 => 0xd5a29be569db4537cad39d6014df2b4e0177e8a6f95a76dda29be569db4537cad3a56d14df2b4e018068a6ad3965d14df39569db4537cad3966d14df2b4e85b4539af95a76d14df2b4e798068a6f959d5d17a9be569db465a6f95a76
  | 8, 1 => 0x1a1f2b4e3574537cf55a76d14e83e569db4537cad38d6
  | 9, 0 => 0x68a6f95a75
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5050f0f00ffffff00ff00ff00ff00f000ff00aa00ff000000fa00fa00f0f0f000f000f000aa00aa005f005f005500ff000f0f0f000f00ff000f000f0000ffff
  | 1 => 0xa0afa0afa0a0a0a0555555555500ffff33333333331133113300333313131313111133330f0f0f0f0f0f00000f050f050f000f000a0f0a0f0a0a0a0a0505ffff
  | 2 => 0xccffcceeccffcccccceecceecccfcccfccccccccaaffaaffaaff0000aaaaffffaaaaaaaaaaaaa0a0aaaa0000aaa0aaa0aaa0a0a0aa00ff00aa00aa00a0f0a0f0
  | 3 => 0xf0f0fffff0f0f0f0f0f00000f00ff00ff000fffff000ff00f000f000eeffcccceeeecccceeecececeee0ccc0ee00cc00ecececececec0000ec00ec00e0e0c0c0
  | 4 => 0xfefefcfcfef0fcf0fafafafafafafa00fafaf0f0fafaf000fafa0000faf0faf0faf0aa00faaaf000fa00fa00fa00f000f0fff0fff0fff0f0f0ff0000f0faf0fa
  | 5 => 0xffecffecffaaffaaffaaff00ffaaf0a0ffaaaaaaffaa0000ffa0ffa0ffa0a0a0ff0fff00ff0f0f0fff0aff0aff00ffffff00ff00ff00f000ff00aa00ff000000
  | 6 => 0xffffff00fffff0f0fffff000ffffececffffec00ffffaaaaffff00ffffff0000fffaff00fffaf0f0fff0fff0fff0ff00fff0f0f0fff0aaa0fff00000ffeeffcc
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfcffc210001ac855d036fe7fe0241eebf9ffc053b21ff27fdf39ffffe18d5fffb99fc000021fd0365629ffffc0881fff81900000020710261629b1a5008805dd90904000021740365628b4af00800def80900000000200041020b025000004c911004000021550324609058a0088093601000043b205322a0f090180018941140100000002051022060901800088011410004000021540324608048a00800926b99fc000001ad0145021ff7fc0081efbb99fc000021fd0365629ffffc0881ffff8ffc010001ac055d030fe7fe0041eebb99fc000021fd0365629ffffc0881fffb89fc000001ac0145020fe7fc0001eeb796fc053b21df27bcf194fdae18d5b36
  | 1 => 0xb89ff546eb9fe2b65728feffd5819fef00003546eb8522a20708008015818104adff8a81102a9c4c9837fb75e22a56d97d6fcad3b23dfe7bcf1f4fdae3af5b36921f4524a91443a005e8bef34d91bace821f0524a900038001e0ba714d11b2c8120f4524a91443a005c80ed24d91ba06921f40200010410000e0be7348103aca901f4000a01442200528bef341811acefeffc238045ac955f0f6fe7fe8743eeb869002280442090430e6b025087024c9eeff8238044a8945b0f6fa75e87436c94660023804400941a0d6000028742000fa9fc038045ac11570e0fe7fc8543eeb520040380450411160c0040a08542822fdffc253b21ffa7fdf3fffffe1ad5fff
  | 2 => 0xfdf0fadb56fffc7ffe3ff5afb2ee4dffedf0badb56ebbc5ffa37f12db26e45f97de0fadb56fffc7ffe1f458eb2ee4d37fdfffadb56fbfc5ffa37ff7ff26e5ffb6de0badb56ebbc5ffa17410cb26e4531fb9ff57eefdff3b777e9ffffddddbfff8290352c4dc2018430e0b0251c50a4c97b6ff57fffddf3fbefd94fdafdddfb365200757eefd563b367c8048a1dd5a9260200356eefc523a227c800801dd1a1040200352c4dc0018020c000001c50a0004200357eefc523a327c800801dd5a1040200356eefc523a227c800801dd1a1044260357ffdc023c9a9d000003d55e0004200357eedc0238121c000001d55a00001003546eb8532a20709018015898114
  | 3 => 0x796ffdd7fbbdf6fbcf194fdaf78fdb3601003dc7fba536aa0f090180178bc11400003d8449a004800000000016028000b89ffdc7f9bae69c5920fe7fd703deeb796ffdd7fbbdf6fbcf194fdaf78fdb3640603dd7f9a026c9891000003707c00000003dc7f9a02688090000001703c000eff0bfff5febbddffaf7f12dbe7ee5f96fe0bfff5febbddffad7410cbe7ee5316fe0bfffffefbfffffdf418cbfffe53547603fff5fe13dcbaad701003e7ee11046603fff5de02dc9a8d600003e76e0006de0bfdfffefbeffff1f418cb7efc53504803f8c4de20c84300600041662840144603fdffde02ec9a91600003767c00001003dc75ba1348a0a010100160ac110
  | 4 => 0x6fe0bfffffefbfffffdf418cbfffe53547603fffffe53febafdf01803fffe11453007dfffff577bb6fc9058a1fdfe93642003dfffde0278929c000001f57e00003003defffe537aa2fc901801fdbe11402003deffde0278829c000001f53e00002003dac4de0058020c000001e52a00043003dffffe537ab2fc901801fdfe11442003dfeede0278121c000001f57a00002003deffde0278829c000001f53e00042003dfffde0278929c000001f57e00002003deffde0278829c000001f53e000b99ffdc7fbbff6be5f29ffffd78bdfff81903dc7fba736ae1f29b1a5178bc5dd80903d8449a204841020b025160284c911007dc7fbb576ba4f09058a178bc936
  | 5 => 0x6fe0bfffffefbfffffdf418cbfffe53556607ffffff56ffbefde048a3ff7e92646603ffffde02fc9a9d600003f77e00006003fefffe52faa2fce00801ff3e10456007ffeeff56fb367ce048a1ff7a92606003fac4de00d8020c600001e72a00046603fffffe52febafde00803ff7e10406003feeefe52fa227ce00801ff3a104c6f03ffffde22fcdb9f6b0253f77e4c9feffffbc4dfacdd5f0f6fe7ffe76beeb56607ffffdf06fd9e9d6040a3f77e8227f6ffffffffdfffbefdf4fdafffffb3646603ffffde02fc9a9d600003f77e00006003feffde02f8829c600001f73e00046003ffeede02f8121c600001f77a00006003fac4de00d8020c600001e72a000
  | 6 => 0xc6f03ffffde22fcdb9f6b0253f77e4c987903fefffe73fae3fefb1a51ffbe5dd86903feffde22f8c39e6b0251f73e4c9eff0bfffffefbffffffff1adbfffe5fdc6f03ffffde22fcdb9f6b0253f77e4c9d6907ffeeff76fb777eeb4af1ff7adefbf9fffac4fffddb676efffffdefabfff86903fac4de20d8430e6b0251e72a4c946603ffffde02fc9a9d600003f77e00007003fefffe53faa2fcf01801ffbe11447603fffffe53febafdf01803fffe11446603ffffde02fc9a9d600003f77e00007003fefffe53faa2fcf01801ffbe11446003ffeefe52fa327ce00801ff7a10406003fac4de00d8020c600001e72a0006fe0bfffffebbfdffbd7410cbf7fe531
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x18000b7524484024c030001061342282ef5dd6ffffbffdf37fbddfeff9cfff7f675dd488da97bd933f84ddef98ca9d7d675dd488da97bd933f84ddef98ca9d7d675dd48848873d933f845def98428d7d675dd48848873d933f845def98428d7d675dd488da97bd933f84ddef98ca9d7de71cc482d3b4bdc23b09c7ed108bd554671cc480d294bd823b00c5ed108a95544755d0084803259325841dae9840892d204914889a9798111e84d84388ca1c7920080480929498001a00c041008a14500841127d2c0b403144b41802e9442a2b004110089a1380110484980288c818290041100808030011048418028840082988000277b738c06040398200618d7202
  | 1 => 0x4755d0084803259325841dae9840892d4714c00040002582210005ac10008104b0aa2fb3b3fcda4c9a6be25126bb56d098a22b77b778c26cc07ba21067bd7282b9a62fffff7ed37ed57bae706fbdfaceb8a22ff7b77cd26cd07ba25067bd72c298a22b77b778c26cc07ba21067bd7282b8a22fffbf7ed27cd47baa506fbd7acab8a22ff7b77cd26cd07ba25067bd72c218411b7d2c4b4035c4b41812e9742aab104119080843001584841812887008a918000b7524484024c03000106134228218000b7524484024c0300010613422820841104c0c03003144941802c944282b0841104c0c03003144941802c944282b98000b77b778c064c039821061bd7282
  | 2 => 0x675dd48848873d933f845def98428d7d675dd48848873d933f845def98428d7d475dd00848832d932f845daf98428d3d4659d00808832c912e84598f98420d394659d00000812c812a84518f904205316f5dd4ccde97bdb37f94ddefd9cebd7f675dd48848873d933f845def98428d7dcf55d27fff3be5f365bd9faef9cdfb2f4f55d04c4c0325b365941daed944a92f4755d0084803259325841dae9840892d4755d0084803259325841dae9840892d4f14c044440025a2611005ac5104a1064714c00040002582210005ac100081048800027725284060403902006105620208000044040000204010000041042002671cc480d294bd823b00c5ed108a9554
  | 3 => 0xefbee6f7f7bcffea7b7be7ed778ff756e7bee482d3b4bfca3b4be7ed168bd55467bee48040843f8a3b4265ed1602855480e3300a0923025904cf3a028e41482988a22277b738c268407ba200678d720288a2227725284268407b22006705620280a2200201200248004b220006014000675dd48848873d933f845def98428d7d475dd00848832d932f845daf98428d3d475dd00040812d832b8455af90428535471cc00040802d822b0045ad1002851400000000000000000000000000000000475dd00040812d832b8455af90428535475dd00040812d832b8455af9042853500000000000000000000000000000000471cc00040802d822b0045ad10028514
  | 4 => 0xe7fff48adbb7bfdb3fcfffef9ecbdd7de7bee482d3b4bfca3b4be7ed168bd554effff4cedfb7bffb7fdfffefdfcffd7feffff4ce4da73ffb7fdf7fefdf47ed7fe7fff48adbb7bfdb3fcfffef9ecbdd7de7fff48a49a73fdb3fcf7fef9e43cd7d67fff48848873f9b3fc67def9e428d7defbee4c6d7b4bfea7b5be7ed578ff5566fbee4c444843faa7b5265ed5706a556c7f7f00a492327db25cf3fae9e41c92d88a2204605200268405b22004705600280a2200201200248004b220006014000e7fff48adbb7bfdb3fcfffef9ecbdd7de7fff48adbb7bfdb3fcfffef9ecbdd7d67fff48848873f9b3fc67def9e428d7de7fff48adbb7bfdb3fcfffef9ecbdd7d
  | 5 => 0xdffffb7765e96fefebff77bff777e7b7dff7fb7f6d6b67ffe5ff3fbeff75ebafdff7fb7f6d6b67ffe5ff3fbeff75ebafd7f7f90a496327dfa5cf3fbe9e71c9ad5ff7f94c4c4327bfe5d63dbedf74a9af57f7f9084843279fa5c63dbe9e7089addfb6eb77656867eee17b27bc7735e38657b6e9004040278ea14225bc1630818498e33b7f2d6b427dc4ff3a12ef756aab18e33b7d2c4b423dc4f63812ef742aab98e33b7f2d6b427dc4ff3a12ef756aab98a22b77b778c26cc07ba21067bd728298a22b772568426cc07b22106735628290a229020160024c804b22100631408018a229440440022cc05220104734208210a229000040020c8042201006300080
  | 6 => 0xffffffff6def7fffffff7fffff77effff7fffd8adbf7bfdfbfcfffff9efbddfdf7fffd8a49e73fdfbfcf7fff9e73cdfd77fffd8848c73f9fbfc67dff9e728dfd77fffd8848c73f9fbfc67dff9e728dfd7ffffdcc4cc73fbfffd67dffdf76adff77fffd88dad7bf9fbfc6fdff9efa9dfd77fffd8848c73f9fbfc67dff9e728dfdffffffff6def7fffffff7fffff77effff7fffd8adbf7bfdfbfcfffff9efbddfdffbeeff7f7fcffeefb7be7fd77bff7d6ffbeeff765ec7feefb7b67fd7737e7d6f7beed82d3f4bfcebb4be7fd16bbd5d47fbeedc444c43faefb5265fd5736a5d677beed8040c43f8ebb4265fd163285d4dffffb7f6deb6fffefff7fbfff77efbf
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2880800000104080000004210000000210700000010818000000840800000042000000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x50838000002840c0000014204000000a101000000508000000024420000001220e0000009102000000408400000020408000000c2060000006102000000308080000018400000000a20e0000005102
  | 2 => 0x888400000040420000001c210000000e107000000708180000038408000001c202000000e100000000688400000034408000001a202000000c1080000006081800000304080000018200000000a108
  | 3 => 0x4808400000234420000011a20e000008d1020000046880000002304200000118204000004d1020000026880800001304080000098200000004910200000248800000012040800000902020000012108
  | 4 => 0xc0510100006024808000301040400018052020000c01101000051348080002890404000140e2020000a05101000021308080001090404000081220800004071040000034442000001a02100000091108
  | 5 => 0x14069010000a03080c0005018404000280920200014041010000a010808000500441000028022020001204101000062348080003118404000184d2020000c2490100006038808000301a404000180c202
  | 6 => 0x1c241010000e030808000701240400038082020001c021010000e008808000681c410000288d20200014461010000a1348080005098404000284920200014241010000a048820000501c410000280e202
  | 7 => 0x284690400014038820000a014410000488c2020002424901000120388200009018406000480c202000220710100011028808000809a40400040492020002005101000100188080007118404000384c202
  | 8 => 0x2c4810400016234820000b11841000058112080002c0810400016034820000b01841000058092080002c0410400015340820000a920410000548c2080002a0910400015038820000a1a24100005091208
  | 9 => 0xa2071010005103080800288144040014408202000a0051010004d1248080026804404001300c202000924610100049120808002481c4040012404202000920110100016344820000b1a04100005891208
  | 10 => 0x1220610100091010808004809a404002400d20200120031010009001480800469a0410002348c2020011a071040008d03080800468104100023402202001180110100055040820002a810410001448c202
  | 11 => 0x1a205101000d012480800680144040034009202001a003101000d0014808004a9a041000254122080012a0810400095038820004a81841000250d12080012807104000940348200048898404002440e202
  | 12 => 0x2280690400114028820008a0124100035490208001aa09104000d5040820006a8144100035409208001aa04104000d4244820006a024410003500a208001a804904000d11208080068890402003440e208
  | 13 => 0xc1226898406091048c20304881c61016340053020b0a24618105851030c082826892604141340a3020a09a0318100115234820008a918410004540e2080022a0690400115030820008a11a410004500e208
  | 14 => 0x4c8206898426410038c21300a81c610594500e3082c82807184154d0024c08aa4611a604552300e3022a918051811548c008c08aa08014604550308d3022a818071811540c028c08a8088146041a254d0308
  | 15 => 0x8a81c2418136494048c21b08a814610d5120493026a8900518135448014c09aa24004604d41440c3026a0220518135005028c09a80280c604994500d3084c9a068984264d0038c213268004610990500e308
  | 16 => 0x2b20911861159028d0308ac11a031844648c028c22324601261119230023088c1aa0498446016230c22300a81c611180240e308
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 112 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 16 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 112 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 112 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 112 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 112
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
  | 5 => 246
  | 6 => 1440
  | 7 => 520
  | 8 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x42170f1d41f7bea041ca57de4182401c40e56dd640bc225440ab53e53d7929dc3d145a163b340ef53a45eda63900b608366988b23650b870361bba4734320ebe31c4ed3b30d9c37930bd84fd2ff0a9f92fa143532f93b5ed2d66a3582c2cabb82bffd1ae2a9ca57a2a39d8e829fea56925738e842515df9724ed00db229a358a2292de0b21a04cab1f16380d1de4b8f21bac92be1b94827117fdd115164a92a0157fa5fc13c4fd05125e463c112528830ff96cf80ed2d0010d212df20d0359cf0b14f95c0ad729e609615530090d89e408fe35f408e6724207a803240774b29d06f3f8de0678d8a4054ff1da02c117f501d0986e00b0c80b00a3c9c5004eef9a
  | 5, 1 => 0x8b3af1048ab84e7e89a7fb1b888ce9d18787b90b875a4a668616f7b385b939918584f37984e8c9d0844aedd8807bcaf28030e4437f95d5887e39b57a7e213d947ca4e0cc7be23f117b9dba0b7a978f4d79e9c858789713247891f4b777f22e0277185b9f76e8c137745bad9a719a643170ba3bf56f76205d6f45b2396e505a5c6cce95706cb711e46cb408956bc0fcf168b818d96889a6ed67db63fd6731d34c66b25d5d654167bb651bb0fc6509eba063b85c5b5f50c8445ee0f1345e8360375ae6f85a54f59dac54945ef953d496e152ee2e3450bb859f4f6731104d8d92be4d3ea4bb4a394b544a09222b456df0c24563be3d45296bbc43957c4142a3c234
  | 5, 2 => 0xc562d5cac4f7f751c4a6eae9c34089a2c1c81e61c01aaf3dbfa0cb6cbf64a5fdbdce98b5bc863e2abb5a659fbb387316bb2e1d28ba9d01ceb96ed3ebb914ddebb8fd062db827277ab6fec53cb660c52bb407c67ab3072a99b2ea6088b1717c2bb0de03b5b01a8ff9acca0c9aac8fece6ac2015d6ab6ecb52ab6a4378ab28b0b7a9e72701a80eb280a80c71c8a6b560eea690455ca5ec9609a5b338dca3fc2a78a32b6033a28d5e77a0f3f815a07ffca79fca8bf69f893afe9d6a51299d0fb1089c5b8cba9c3dbf3b9b64fc1d9b0b8d6e9a9aad599a559970985093e4980e8b1397b715b59777191e92daf86691980e058f1abb1e8d42607c8cfddb768ca568e1
  | 5, 3 => 0xfdbdc06ffac47a44fa215892f9e8dfe5f9b4d7f1f98e07eff7dfc4a2f7b7a18ef760f78af626be21f5d4bc53f58b835ff4d4fa40f426d587f3f48590f12e47b8efa64af1eed56f32eea19148ed87a896ed49d920ea86a175e9c10dcae95eaed7e8da3e77e88c971ae7e5ca7ae5abb718e5a81b7fe43d5d8fe3396bd7e314009be1e622f0e18982c6e131fc5fe115f701e05b7550df7b2ebddd26fcbddc94bc9bdc27872bd8b9913ad6e71fbdd6e13e5fd664b955d63d8f0cd2c4181bd1d94a6ccd582b88cc522590cb3a31e6cb11ed93cabdc87bc798b59a
  | 6, 0 => 0xf5d0e780f0a69570eeeef0e0df4d7b40dcec3820d5e3aea0d02b7ca0cfd5be00c94b33f0bc198860b8901290b4b2d6b0b04c0d00ade87150a921cc00a8ea0600a6110d40a60b3610a5a15d80a2eeead09e2bbbd09c39a7809a0ff5b097ba03d0974d4bb090f6918090d6eb408d4d9320885ae9e08737555086945a308362b98080ea58f0752e6ef070c614a070809690707fc4d06d80d0806851869065f5487063034fb062e5a6e05edd5e40532dce404ba366c04987103045d8eeb042f0bce03c6217203c100f303bfdaad03110f50030ffe2b03074d0d0304abf7030123bb02b3f8ad025ffa9d019c5a75012e0fde005eefe60046f4b600123c0f0000846c
  | 6, 1 => 0x1bb5ea671b8933b41b6f9ca41b3ab03e1ae4c97a1adb09251aa6397b1a9cf7a01a937f741a93696b1a2e259a1a0e1e0119d95e771995ae56196c7673191c7e39191b5bbf18ec160a18e7cd6b189da5cf1867c24b17eab66f175e642c174f57d6173153cf16f24c1216dbe4e816aba883161d4ee515b85b3815b8324715b1772f1542f2b815397972152a45d1151f252714ef78f114e17f6b1495c9761463bf2a1434b78c141be86d141b101e1401b01a13f0992913cb17e413a93993137112781359a394135589a0134ce74312fd38ce12b9fd4d1286439112564ce211f92a8611f3001b11c976d111b0f68811a013d9111ab21910f82fb010ad91460f837367
  | 6, 2 => 0x25bdec5625b95ee125aee3fa2588810f256f68e02547a61524df474624c6014e249be6862460e8412446b8842442023a24298d6923d2dba6236f8275235ed6af2346e14722e05a1222de71be22a99ccf221a68b121fd217121c6893b21a8620b2180da6d217bff2c215f04ed214bc1e1212704b4211f045b21109d8a2104986a20fd10f420e57bd42075e4d52075a4c420462c59202bc0f7200ae3ce1fcf6e3d1f8726571f4b11ae1f33bf081f16380d1ef2cb391ec3870c1ea518591e8bef141e2ba0b81d9834441d8a038e1d85073f1d054f551cebad9e1cb304fc1c9ff0f71c6bd4951c6b95021c6200b61c47feca1c204c9e1bf23e2b1bd0cad71bc711c1
  | 6, 3 => 0x2f541d1e2f0915632ed06dfa2e71161b2e6566102e3ae20c2e307bf72e0b8d202e0794482dbe63ba2da820352d7ff8962d49553e2d2a35522cde55712cd9fd672c3561912c0c064a2bf1e0f12bee805f2be4164f2ba3d6cf2b9b68322b8bef982b5c14482b5199d62b23342d2aeb8bb02acd4cad2ac7ba1e2a6bb4e62a51d5e52a4be9df29db3cad2965923b295db26d29474262291f354b28d75ccc28c508eb28c0a7b6289e87ba27bebc3027bcd54d27ba270627a80995279c250d2780e5cb276b24d72724a1d3271440af26d4a99926cf288c269c9586267fe363267c5f2426550540264f9a5c2635bd9c262f66e02627e4cb261dd0b22611cae625d2f9d4
  | 6, 4 => 0x3acca65b3aa316733a3a6fc13a33b4c03a0e2e943a0388bb39d5fbf539ab209239589ce039546287391c7cb838eb64a038d53c2738d448ec38b94b3a3899dbd338584ab2379c315d3787f9813754094336920d293691b31d364af26136348a503618cef1359c7ee4352342d834e36e3934d8e96534b0cb8f34a462df3498462a348c46db3481939a34637c9f3457340c34073bd233eec38a33e914a233d9c83e339fd5cb335d42dc32d7035d32d0437e32746f50325ff70832459d3f31f5e56f31a1edec316f33683164d712315e8b563152f94b313b98a8311f3b2e310ae7ca30e4b5d730adda6230ab3319308782873084056f3005b71f2facb0e42f963491
  | 6, 5 => 0x46a7f74a466697ff465259b1463eadf045ab329e457eb7a6445f6f7a444aea394426b100441f3da143c9b88f43951abd438d03024371aa2f435ad26e4315d1d54309018e42b212f241ddb34841dac3c141d8989441cd0b36418dbb0e4188c1e541790f1f41736cc141088dd540b9f3f540a33cfc409c6424409afff04064de824042bb953fd39ff23fc898b43f5d635b3f4a3df73f40ca6a3f3e42403ee601e03ed3abbe3eb844bc3eb4bd733e394eab3e1495e83df8dc6a3dc9c80e3daaf50d3da0d34f3d8ece203d6c7c5d3d5665d53d5453633d03f83a3cdc84473cbda1333ca4834a3c27e7bf3c22e08b3bf165523bb685e83b49ff043b0cbf523b0b2284
  | 6, 6 => 0x51315a28511a87ca51003e4950ff824c50ce08e550b0460f5080b859506f222b50329cd95009fca54fe315494fabd24a4f1b7b1b4f0dc48f4ef6cc704ee970cf4ee958f44eb239ba4e8867bc4e87629d4e7adee24e52ed854e308bdf4ddbbf404ddb3b454dc0d3ee4d9f0dca4d53cf154d2fc3374d23afea4d032f8a4cf0c5dc4cedcc664ce89c114c83db304c6898454c25c57e4c17dab44bd22be64badc7c14b9420f54b5b58154b36cd4d4a9023c44a8ba5e14a891a5f4a7d12704a4e74df4a346a5749fea11049a52f42492a0d3f48fa91e04875d3e04873b027482544d747f71c9347f5801447ea67d04788d300476a423f473cff174710e0c446ec4852
  | 6, 7 => 0x5bbdc7995ba44ac45b4c1d545b3607505b34f6eb5ae4feb15a934b6c5a52c6e95a3d037f5a30a7915a1964a059fe025d59f9989f59bc7fc2599be9b2595f618958ef21d358d652b458c26794588eb70058654481581fdb78580fb53357c01030577b86cb57715f43572d3d6a56f27c5d56ad6a62569c8b905669306556664a68564c935655f5284855dd411155b299f75587181b557356a0556b85ef55154a4754c7fe4b54c4ef5e5487e91c546922f95415aa6253f9558e53d11bc953bd633d53b6e3b4534617a153322eb452e9ba7052dfe35152a5356a525419a5522a38b6521213c05200147151f95b0e51ebccc751be297251aefe8d518b597051794802
  | 6, 8 => 0x67997bed67380ab466f5d4c366d4d2f86695dfaa65da05cf65b19348659e1c4b6594f8d265868292656abff26568c27d654f3c7a650d8ca26501c49264fde50d64cff18e64a4ca46645d1c326432baff63fc720b63f4caac63da273963b2ff3b6395b1f46352a3c062ffb6df62f7203662b6f130627aa935623f7186623763e4620fc4fb61e0379961cc5aa061b03f6d61a6321d6199192160e3049660c0382e60b298fe6085dbc960627d4560439dfb5ff5b7315fd200bc5fb4c41f5f6814875f5356c85f4013645f3ff98c5f2fc5e65f12d6095ef01b2a5ee381d95e2e75555e10735c5cd652ce5cae00ca5c9dbf805c9c331a5c865a945c2dad305be3b72f
  | 6, 9 => 0x727696507234ab51721ebf4d721c219571c1ce2d71afac67719a643171724203715e6c8f70bd1c9470adf1da70a8eaa6709d44d67042acf3702a957e700d93e16ffb054f6fd0091f6f7094c76f20099f6eca9dac6e9a9d966e89188d6e708f1a6e3765ca6dd999856dae51176d86c0236d58f2016d1fe5ee6d1f6a6b6cda959d6cbf40b06c5cbae26c520ee46c51f2806c12b7dc6be43cfb6bbc4a1f6b9f7b706b4d37b46b36c96b6b18b12e6b125aad6ad94e756aa7f25f6a83b4256a75fe226a694e416a5ef2f76a4e82cf6a1c1bb269bbe548693f6246693996566937535968c5e9e468b818d9688d45ed6874cda5684ee990684a147e67dcaf5867b21269
  | 6, 10 => 0x7d1a010c7d12b4f97c7b8a2f7c6365397c5e6bc47c5e6b697c533b127c0e738a7bfde6a97be04e037bb5b46c7ba6faa57b848e5b7b6fff137b0042dd7ad3bdc97ac6224a7a61aa097a5b4e1e7a56e92b7a3466c27a32db927a19631f7a04c1c179f82a8c799dd880797df484792c581c790be50578f1ea3878cf563878a0a82a78a0409e781b865c78171e5778147fc577e7bb1077df0a44771a614f770f4e3f767716f7767260c5764585d5763ce70375efb07475e836a675d4341275a40bc0757c0c82756b77f1752a8495751566f17504223974f958b374e1753d74cc300074a13adf74833b7173c8a1b2735aedcc7331ef82731d9bc072f94ceb72e523c2
  | 6, 11 => 0x8aee9a558a9281028a5ef1768a31b18c8a2352358a1b71f689a0e2df8919d9c1890b558688c1c1b288bd056588406b9d883f882087c94b2f878089a3873d1d238706e7af86ed849386b042d186a8480286981ddb8671d6e286716164863d0f8f86202099860be58985fd3bc785c47f4f855da7438526880984fcb60b84ebaad78485e9b5843bd4ea83fb34b183da8bdb839f2b3c83409da7833d4ca783311a8182fada9482dce694828ccf4c8261afec822f41f281d1deb181c7eef281c2b0bc815fcf5481549f8a814d648680fd68ae80af5cd180a19367805527ed7f5f3d377f2669e77f1640d77f162ddf7ebf556f7ea9835a7e8f2c467e2bb0037defce0b
  | 6, 12 => 0x9716b1ad96a2d67c965c5f0695b461b39572b4e8956a02a7956469799552f7f694d79f4494d4095994b3aab19483b4029461285e94305a0693c603a7936ca4019356275c93173b5d92d02fcc92b47f70929678d7927b3e35923598879223d5e39220534a91ea2d7e91c980f691b2ef0f90da40b190b919b99090b51090877c0390759de5906ac0ad902dcbfa902ac01b8fd54a878fd3afd88f8774f18f84adbf8f377cb78ef61bbf8edce8648ea71b518e91f7428e66ee7e8e4314e28e3f7ac88e14d0798da3f5398d56f94e8d2f93368d296d798d05ac678cf465418cabab228ca5e5938c305f5e8c0697538bf3ad5b8bc702ed8b703d3f8b5375058b4d0590
  | 6, 13 => 0xa385c109a2390c89a2384aeea20ef659a1fd7e78a1f2bacda1db5db7a18c6593a1609fb8a11e24b4a0990c23a08e387ca07c35afa04a364c9ff071979fee74229fe788d89f933e479f66b86a9f5f58909f1172df9ee91bf49eb86ca49eb3f29e9e8f67d69e2938519e1510ae9dc285239dace5219d7cd1db9d4bf3ff9d4921479d3ca2d59d0fb1089ce1902a9c8c6f529c7a78cf9c616e189c588e859c35f1129c2be3c29c235eda9bb7dd679b503fd59aaf928f9a7b68d69a754b229a59b1909a181d8f9a0a004399d5469599c05aac99c03c819934b3649911a10698b3bfd598a6a78c987a51009878d25b983e6676982aeafe98097e2197d8addb9757acf1
  | 6, 14 => 0xaf4e0784af2241d5ae9b7c94ae77d74fadf1bda0adc8cf52adba73dfadb5d25ead18f2d0ad06555dacaa6cb9ac7950ffac6dc52bac6d0390ac63fec3ac27736fabb15019abb03f0aab95585aab87adabab4eba27ab303c00ab00ae4aaacdc4c5aacb8ff0aac2f11eaa2eda8caa187b12a9e05a4aa9acbe1da9995441a9908ec4a9462b81a9226f5aa8fad4d3a8e0c5cba8c42078a8af38b8a87ec007a862b8aca8528ed9a81f03bba7e69052a7e004aca7b6aa4fa7a9cca5a7a3a5dba78f0814a75eb3a0a7119325a6c94d29a690455ca6319f7ca59d6edda569857ea5404610a538ef2da51dde64a4fde125a4fc6b94a4e4dd69a4943875a427973aa3cd4050
  | 6, 15 => 0xb96ed3ebb8752a0bb871b490b8064da0b7ebe12fb7c8edd9b7b3b732b780f8d1b762f0afb74dab72b7310097b7065085b6f454d3b644fed4b60a4000b603f13db5f80412b5f5b0b8b5d38b86b5c9973db58372c9b564f4a2b4b10ff1b48a7366b4830305b41bdfa3b3fe1beab3d47379b3b209c1b3af6ee0b386e293b3848d44b331484eb32af961b3116ecfb30bbf8db2e81e35b2cd5e29b2aa448ab2aa25b7b27d65efb21b48f4b214bd4eb202e6e6b1f8dcaab1f45d85b1eb62f1b1d1db1cb1a00b27b13a7099b0d6726db0aa4aa6b0a9ddf1b084cadfb0717212b068492cb05d3702b059e5b7b03e20e4b023c426aff242d3afcdd870afaef8bcaf803354
  | 6, 16 => 0xc3cb479dc30d3bdec305114ec2d1a0f8c2c539c5c2779b01c251d361c2449abac1eb9f11c1a21ea2c18dc033c135f476c11311cfc0d4d7fec0baba4dc08a78d1c061bbdec057416cc026438ac0067883c005b32cbfb5baf2bfb19975bf9be436bf8267b0bf81ba83beeed109bec1868fbe79597ebe7247febe3d997ebdc4202ebdb6cc26bd53c836bd43b6f2bd430f80bd3bac22bd2f2bccbd119fd6bce62531bcc463c6bc2ad8debbd69761bbb68917bb87298bbb858af9bb5ff926bb51e550badd0adebaccd603bac393ecbab98381bab02339ba9d01ceb9ff81bdb9ec8cdfb9cfbaabb9b4ebf6b9b0afa0b99bdf84b99ade82b9968efbb98e8086b982c026
  | 6, 17 => 0xcfb0ffd8cfa901b3cefb553dceef2316ceed20aacedba38bcec781e0ce9f394dce46469cce1e91c9cdf10c36cd50e848cd3a3115cd1c2f1cccc01a91ccb2a6a0ccac53a3cc6047d2cc0324bfcbdd5997cbc5371ccbacf168cb975ab3cb739af6cb5d25e2cb28e097cb27f900cb12645acaef72efc9f1bfa7c9f14006c9e0f250c98c361dc93a6d6dc91a9387c8d65271c8bc31c7c8baece1c845fac1c83c42f8c7bc2b52c79a72c0c76efc07c761404bc733acf1c71c8981c6e9ec34c68bf342c6302838c61e1820c6178718c612ddb5c5c818f4c5b47355c5820377c57b78acc5375be9c4e94432c4ba6a74c4b76331c46be923c451e493c3d0ab1ec3cea4e9
  | 6, 18 => 0xdce55545dc94bc9bdc8e7a96dc7cba57dc4a2e23dc16885adbcafc70dba86a6ddb8bc212db818314db79a6e5db6fe451db55503ddb2bc58adb13ea21db07ec4bdabf0a27daa8ebaeda58f374da246ceed9e50a35d9c4f616d9aee793d9852191d8481634d7d1a5a4d7b16a4ed792aaead71220f7d70d1046d68e697bd6429e27d6089645d5d7a2ced55cb1a2d548632bd496048bd4895efdd4876499d44fe58dd4460c51d431abc3d41dce71d3e33b88d3e1e03dd3b08606d36f260fd34f4c29d34339c5d2ccdcd4d281ff4ed25e5f80d1ee4457d1bed9f1d159016ad14cca72d0cdffdfd09b624ed095f729d0379550d029e6edd02401b1cfe24645cfdb01bc
  | 6, 19 => 0xe80a975fe7a1aea2e791de82e73776aae6f2b535e6f222c0e6d18551e6a8545de6a6de37e67ee6c5e6775f4fe61b09ffe5d3b07be5c07ab4e567d70be54d7817e548a2c3e50174b2e4f3c2c9e4f282f6e4b56395e4784ceee42122b1e3e0168ce36eb5c0e30acc9ce2ed9f4ee2d45d72e2c67b84e269044ae22e70cbe2259e68e21a3f52e1e46545e1a48a4fe174fc99e115f701e0f09931e0ea08dee0bd0580e079f175e04d4215e04683fde024dcffe00fbf5be00f729fdfdd9d34df821d39df6f2322df26e699df232f78ded287d6deaad6d8de95aa1ade93520ade82cbfbde7b2aa2de772eb3de25232fde2359e5de1698dfddc6a0a5dda8a1eedd2c9044
  | 6, 20 => 0xf10c4845f0fb9201f0a67010f099be39f015dc6bf00f28eaf009246eefe06fbaefcacb4eefbb1891efb42743efa98263ef9c8fadef7e67e9ef6314f9ef08b4aaef054c74eed4e445ee9983a6ee8518bfee40846aee3f979aee1c9916edf47e4aedba0509edb53f1aed7a9ed4ed4eb84ced1de3ffec8e4245ec6a236fec4ef7f4ec47bcf0ec16e3e1ebd942f1eb88d322eb523aeceb4987d9eb3170c3eb0c8c1eeaec09c3eaeab69eeadbca4aeaad2e7deaaab60cea902df2ea7abf5dea712d85ea5995a1ea28707dea0d902ce9eefb46e9e36613e9df7989e9cd7e32e9ca96f4e9b772a8e99f47b0e9721450e8d6c35fe88eeaf7e868abd4e82cfae1e82ca3e2
  | 6, 21 => 0xfaff691bfae231f1fadeaafcfa35fe19f9ff83f0f9fa532cf9e8dfe5f99168d0f9818a2df9386295f8fc8db7f8a656a9f85be51cf85151b8f83e5c48f8246ba4f82061f3f8055e75f7e96695f7c9302cf7c91738f780b672f77033caf7687644f74a156bf73d0b7af6d60a2df6b5e703f67ac6d2f66fec4ef655f61bf5f608d2f5e8ac2cf5a02696f535d4def52f8880f52bdc59f517a149f4c13847f491a599f4867331f43243c9f421ee51f4209027f40871cbf3f5c66cf3bc1a1cf385bfd3f338b215f333b5c6f2f143ecf286b6eff254a2d0f22f501df20aa523f1e8a254f1d35d17f1c4d2d2f16c2f4cf156cc1ef13b3dadf13a74a9f137e23bf133bb46
  | 6, 22 => 0xffc03c01ffbd0d8effa4ad34ff9461efff8ee1d6ff630a87ff2e3ab3ff21c348ff0e6f6bfedf6b98fed2eb3bfed1214bfe96cb13fe7de9f7fe4d3641fe317e87fd90d7d0fd90d141fd5778b4fd1e2e4dfcd8813bfc7b09e3fc2b0dabfc0b2293fbf540aafbe1bdd3fb9b8740fb6ff64ffb5d9281fb277e88fb1f5158fb02672e
  | 7, 0 => 0x205f4d0c1fc249c41f7d4f3f1f16380d1e69702e1e50a10f1e2551cb1ceeb5ef1c27b8bd1b8aa26a1b578f6c1b2ce8521b25f3a91ad5fb6f1a79258e19ef57cd19d6483219b88af7199f5f9318808a7e184e1a8e17aab85b1773a9691701e54116eb4bab16aba883162c9838162a946a15fb06b41495c9761463a74f13f52d3d13195c25129dfe451058cbbe0fec26080fdbc44b0fb522fd0f837eb50e8cab400debe53a0d5df6510c74e5bb0b9f98b20b13579c0afc43060a26f5fd090f691808f6698f08211c8608088c3707d6cfc007c232ef078efde60752e6ef070d327e0708096906757699042f0bce03732ac503558ff103254368019d2ee6001d64ce
  | 7, 1 => 0x4043c9fd3fd137863f1826db3e49a4933c94afaa3b26db903b1e5a1b38df28253845e13f3742f58d36892dda36233901361f6a7a361a516835ca52d834a05d4034868e873414ebf133c4796133445ff732d3405c32ab7192327a6bcf3275c69a3216e1eb31c1c23630b117c62fe39c9c2f96325f2f36eac22ec78b8f2e0794482d4ee8da2d2c60c42c5545952c4f21532b7ff88c2b5c14482b490f632b00d0ed2a7c12ed2a4d93002a49f71c29bbdef92982f0a9292bcfa329014be228b679ec28220329281e720c280cbdec27bebc3027b9bfe12780884f266c889d2649ec73264668cd25bdec5622fed1a022f48f8c22c1e95422474c8e2200a8ef20bc0fdd
  | 7, 2 => 0x5cc2a3575c34cd135c2e13b05c2e03685b21c40c5b18a81b5ab570fb5aa3dacd5a9c45fa592eb58e5915558a58e6f25c58debd5458af97845876b19f57f58c9057b612d957aad71457661a9f57647bd956832b8c5660260a564c93565606e48855e50f0855b0396255a50e76556b85ef55604128551e732d54b1cb12548f0387545eb2a053b9c923532816c451db39285171b7b9513ae4334f96a2a94f3843994ea7eb694e94281c4e0ae47e4da683cf4c5a1acd4bb75dea4ad7f59e4975830c47dfadaf472264c64696b54846261df44543d86944e04f8d44905753431efabb42b0cbf6428d03544207508d41cff5134188c1e5415bb28040b192b84093c237
  | 7, 3 => 0x7d809bfb7d5c793d7d2e058d7ce14cc37cb1f2f17cab4ef27bec58c87b72526d7aa2b5877aa1ce377a04c1c178a547bc77f7b44a778f0ba975ff193a75c4746c7529471773ba35cf736c0bfb712a8d65704feb476f92c96d6f54f8096ec079dc6e312aad6e1e5c2d6d5a53076c371f126c18702d6c0ce20a6b17bd386ae1d4516aba946b6a2a8369696d30376955366069478eab6894e69f65d90366656abff2650d8ca264d14571648bc13a6432baff6410a77f63bbb514636bbcda62f7203662c36fa262446dd5620c88e1620ace0861b03f6d618cfab1612065036029e0ea6011f9b35f247df25ef517795e59933f5e5072d55e2e0e305deb9c565d129b91
  | 7, 4 => 0x9b6916489a610ae799dba3bb992ad461992a6f0b990f53ed97d8addb97ab739f964b5a8895d2cc11954642499515d9ac94f8933b94580ad793b7475f9398e02493788b2f9345e14992b47f7092967d7792677485922a2e5091863ebb91223d3590eed1d090b3b74b90a071369069c14a8fe463b18f5b40ab8ee8f8598dd2e6d98d14c11b8cf1d9728c7d293d8c58e9438c461a4b8bf7695e8b6ec794894af97988a81302889a1c76887f5fa987cc21bc87c4cf6d8765ed6c8734170386b042d18687aeb3863508a885b08dd785a091e5849006c084691f648215fd6d81f029b78140b06480c5dacf80abcf998033d1dc7f162ddf7eee0bb17e190e847e17e89f
  | 7, 5 => 0xb6e4533cb6945b02b6769e81b6166fd6b5e349fcb58372c9b53566ecb4ae3198b3682c48b32f8d75b1734439b1419ff1b066581eaf69b01eaf59c7e4af19960baeff2d8eaef8a561aec567e3aeadce76ae64744fae36bc5dae051815add8816dad551b1cace40d3fac6dc52babe51739ab95585aaaecc24aaac2f11eaa213212a9df3dc2a9d1b302a99b710ca9850e5aa8a88f5da84f12f2a84eabcda7d24483a7b7f99da6f26c63a6a2b5e6a5a6b4aca56fde09a4a088c4a468a341a45b0436a25fa3a0a22f745fa1cb2f68a1454acba1451a55a0a2af16a05fc2c49fd341cf9fcc52739f9ebb499ea754479d4bf3ff9d0080ee9cf4740b9bd674b99bbcfe5f
  | 7, 6 => 0xd96ae784d946d8ecd8d3f1efd8534a6bd6f12a17d6965d35d6950074d5653317d553ec49d503f40fd4eb50a0d3b632b0d36f260fd1cf2b62d122345cd100744ad0e8f364d0b127e4d0acc847d008aa5fcf291408ceef2316cecfcd40ce900a5ece7fd506ce6c23d6ce02d0e8cd96d6cdcd39c9f0cd2be1a2ccfd8431cc603af1ca3a6bcec9ea7394c92456fbc7c55438c6adaa0ac67374c4c4821a33c459b9f3c41b66cbc33ee7e2c276e94ec079b776c0049087bec2c28cbeb7bba7bdd900b0bd32e713bc767064bc666fa9bc20aa84bc0693bebaa807cfbaa62ab4ba91efa4b9f51aadb9e3b15eb9ac9224b982c026b8ac05aeb8a22e58b87c77f8b762f0af
  | 7, 7 => 0xfa9d9133f96e2178f93d6d4cf93a33a8f85151b8f8267fbaf7eebdabf75132b1f62828bdf5ee16f0f5d9919cf51082ecf3dbecc8f33668d9f2c3a399f16c2f4cf12017d5f10913a9f1063df3f0bec9aaf01d1233efe60341ef882dceef362d54eefb8f7eeeac7819ee3af611ee32119cecfb3426ec4ef7f4eba9b53beb723650eb6ff03dea5995a1ea290f74e9a3dbc4e8df144be88e01bae6a1530fe67ee6c5e631ca24e5fc240ae5c07ab4e4fb2e48e489b698e4784ceee4063d6fe3f418aee3828b93e1ae80efe17cb21ce00db7c6df155b97dec5635dde666465de17f42ade1698dfdc6c9a6ddc4db2cfdbb99604db979d40db2a61e6d9f44d75d97bde48
  | 7, 8 => 0xffae031bfe66fc6bfde5dfd5fd6f68affc6db732fb6ff64ffb679e49fb17a60f
  | 8, 0 => 0xe39fa026c3e14ac69dcd98c6974979bd92b4184b7f5dffb9258c480e202fbf561f16380d1e29e5df0d59fc0a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xcc1c09037b01044d916010a4f602019d61e15b6850220508c23092c3e826db2f1842a041101810ec6c1e03c226c8ac00f67c870502172018a4f86d0b066fc093983afa110f4a019
  | 5, 1 => 0x1ab5c66091b8a1dc00198b03cdc7a9e84a940706c361e79b70761f60c0428de27bc06603020a03878843c8361b1586de8790d8147a0b1b8edf0fe1ab70b2ed7e8783828028a0360e
  | 5, 2 => 0x800ccd4e3580643c040d97858e50e2ddbe130983e0ae0028480c2b75025821e0fc0422c122375ea3d6aa89d0f00d8f582067fb0466b9820f5c64b119803c04163bde25d118ec76e1
  | 5, 3 => 0x562903335c403810943606111a82a030f8240623313a40cf705bb1fc230f031f60572395422b7c41886fc1ea01ceea0902c001209389eac13008c1206
  | 6, 0 => 0x28a54a1f032803848140040c2c14008cebd06051546a13874020730ac87c2333a68143b1623004cd063083a9e4a8101c26199206ad314814942b4f0283c7c4f8a008065d01c361d
  | 6, 1 => 0x1483002294f01050000e941842c1125406030200c084f0da6000070e92c02a2280183c2b500a178d0338358a01520a046002588c0a1c2788c0c9d059b4e49e050112a1c292654035
  | 6, 2 => 0x6b0a8003d14b08240301181742b2782c3a05018783a29350b0c217328e4b82b259700203158b05007091915c9825814be083db08081265a80166a028780a13019b17405002a008a0
  | 6, 3 => 0xd80c367a08a785000598780e28018b106720d0083e580006c944f5b80c6a9e5e818240a358f4ca7002810003d091a9922203878dc52560c52e135800c04a4002a00e4f1598c0c00
  | 6, 4 => 0xf9483813158a0042c0927808b05d86c36052c0b07a0103180541d0003028a32409054000c804ee1e0f0b006b00181c249e2a8300e130888ce8c40e87c46040d80c0a2c5f8703614
  | 6, 5 => 0x107432075d0705206099807a034b91d36190d8f462a00981026c80d8a40ebb2c0005000580d4500368a8c062c0300c2600029400c4b0080c0e03360ecea48320149e014e0708e02
  | 6, 6 => 0x906c621f6304c96453a99058290fa5c7a23291a856052581000a01182828000505032050001406440f1648c1b00308181b148a526041d811a0072e0140c64008712c021982c0c1b
  | 6, 7 => 0x1828ea001884d2800032e81c00118a0402a2b07c885865014161e0607802970a0e80a041000096540c011aa003a86cf83b02961722a230b050002d8007a820282c242c0f0700a33
  | 6, 8 => 0x588f5265200864080e0192d02034ea0024750386d3c7d061e8002b358700230020eca49f5d00c089055a80d45a1e8280c1f01195629e5e9bc58232c1480a2c2e8c40c050f04c3a1c
  | 6, 9 => 0x499ec32ba028f40e6a030140a4f370740606010054c020392c026a009813eba29015361b0e8cc0e1c143117a00239583a495b0d40c220900c029f01019740c0f00c06070101c0651
  | 6, 10 => 0x293c0201188017a1303998006a1580c041c1401d261f06000f68a581545003142b028775d0006e030e0f43e7e09a79801b032816a120cae8502c4d888000000004b6bb2398018ad
  | 6, 11 => 0x5f00c081d23018001f3a8ad7a2c000ac3c020202d04076181c66140e1815e00279603c2801948aa195c0a006010090d2804020d4000b3a8a40e1c300702c284f0010003300040a06
  | 6, 12 => 0x21818463020289e070cb085212008880e520382c6ed2038506a2902051601311000020314938064e170752c00298000006092e8a4510d804500100804e201020106a680280140bc
  | 6, 13 => 0x500040060568dc54cf001d400003b88c24031187c18b6098b0faba00a8056354d189684f022e4020461000521f55a8000020905038071a9693ab9160a4004f5d800dc00350cd0601
  | 6, 14 => 0x58105404158dc0600003080e284231c0a371414cfc5d008a4d4002121c084c0f008001e0980cd49e66aa80023030a8b0120030854400217406d54c94800140187400ab2c0115e4f
  | 6, 15 => 0x39814c4e0d8703e9606adca6291129056060900c3605430a45813050c000060180c061c6594808005f1240a7c2616024000f0ac000b0286c0c06028480200350100e000d810961b
  | 6, 16 => 0xd8ac9673090043e14268797c134f128261d140ac246a2292d581c0f0a03e52032e83c05098d40cbd1180140d415815289e000a836b00f2f80e1227adcec040186d3c125d86c5e8d
  | 6, 17 => 0x2b870022d2e8a80a580392d60370f9407600009a95e031180cc00701980383d09878064f15030d4020380c00000012d40001d8a03804010883a3b3b00c0e00670a0864f5681c2407
  | 6, 18 => 0x292005453058182875000cc44a9038a424060092498140201c06070380c00600200052015e904d2b0028794e060202ce25805849242a0307038131b8cd7e330280c5800070a14002
  | 6, 19 => 0x8740c0c01810b0ae3323c5612039fc00b10912c02b000a843e04019d4364d350fc7a1b008103858018f5222a4d2983e0016018c0ab2c0000a23030103a1c38a7446056a80c0033
  | 6, 20 => 0x118b006570ea60260700948026f00048064b0000d7003001cc00a05194838bc008a0548803b3038073104c0e702a1b41473368b4e4074586c3a003404c222c4a93d3806058780aba
  | 6, 21 => 0x2b00c54aa008059a29598a1745f01a240007038a4020730000025815a7c36072c0f0061b350149e28099480a075d12c02bb0180c063b0f180e01e000005859022f1a89c008ac582b
  | 6, 22 => 0x1533898032c078029f15850003547064c0060d81d4001028d4d0050d81852850d8f402ba
  | 7, 0 => 0x8e000081e01c28030101c14381905020031301c06000382800010280008010501c540a01008300e0001068220001400031e06068030c0d044381501c0200008140222110283a2a
  | 7, 1 => 0x181c7202038580038130000a1d1c8282c22010282c07150400e0000098780005074000308098022a02000200a0000006141e0d80e00000380003150a828071c01c78160701c020e
  | 7, 2 => 0xa00c060a1a00028321b00c002a018500e02190d82802038e440360c0c830070a0046839110980c00018a878050081c721d1c0083a390a0740c01038c828071b0740e00008d03003
  | 7, 3 => 0xc00c0e07080d014001c800022a080000000050740e340384078010381c00051c0c854030106054340e80c04000380402001500c06300e80c0e2a0381c6c000a01c0626038746c32
  | 7, 4 => 0x18e41c00030f00205110e01c260b0d8020a0e8380e22000c808031100802010387444030500c20010180c00000186014071a0586c01000040a001a01c300e1a0f00600000284426
  | 7, 5 => 0x1905014030080454040b0a80e3c1c00c021d000a800180801c703400058023c0004000031e00c0e051c0002c26080d8700a000e02001150000202028001c100080802030b0005400
  | 7, 6 => 0x501c3a141c828541d190507207038501c100000c6c1d000b4640e0a0603a340a01c00031905000010083800021c8a83a3c1300c040a0e888780001898022a00050140300098140d
  | 7, 7 => 0x100428160006072340185072020080c06070380c3a101100006140081c0026150043a05038000e1d1b01014030707400030280000031b0a86c220180c061d018287207110a82c16
  | 7, 8 => 0x8503007018046414
  | 8, 0 => 0x80402010080402010200402
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_176 roots_176 6 s ws hint
  | 1 => checkCutEntry dom_342 roots_342 6 s ws hint
  | 2 => checkCutEntry dom_472 roots_472 8 s ws hint
  | 3 => checkCutEntry dom_566 roots_566 6 s ws hint
  | 4 => checkCutEntry dom_616 roots_616 5 s ws hint
  | 5 => checkCutEntry dom_635 roots_635 5 s ws hint
  | 6 => checkCutEntry dom_669 roots_669 5 s ws hint
  | 7 => checkCutEntry dom_678 roots_678 6 s ws hint
  | 8 => checkCutEntry dom_683 roots_683 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_684 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_176 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_342 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_472 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_566 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_616 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_635 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_669 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_678 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_683 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_684 goalM u ys) : RunD dom_684 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_684 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 91 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 19 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 91 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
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
private theorem z6_264 : ∀ i, 264 ≤ i → i < 279 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 264 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 279 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120))) (range_split (range_split z6_144 (range_split z6_168 z6_192)) (range_split z6_216 (range_split z6_240 z6_264))))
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
private theorem z7_144 : ∀ i, 144 ≤ i → i < 165 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 21 144 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 165 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split (range_split z7_72 z7_96) (range_split z7_120 z7_144)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 20 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 20 0 = true)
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
def RootG (s : Nat) := ((roots_684.map (· &&& dom_684)).sublists.all
  (rootCheck dom_684 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_684 roots_684 goal_684 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_684

theorem low_684 : Lower dom_684 roots_684 goal_684 10 := S_684.noCircuit

def dom_685 : Nat := 0xffffffffffffffff
def goal_685 : Nat := 0x11ff131311fa1310
def roots_685 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_685 : Lower dom_685 roots_685 goal_685 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_684

def target (x : Fin 6 → Bool) : Bool := (1296776190332900112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_685.testBit r.val = true →
    roots_685.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_685.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_685, Avail mask256 roots_685 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_685 hfan 0 roots_685 roots_685 rfl hsup0
  set out := (execN C.gates roots_685).getD C.output 0
  have hout : out &&& dom_685 = goal_685 &&& dom_685 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_685.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_685 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_685 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_685).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_685)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_685).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_685 &&& mask256 = dom_685 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_685 = goal_685 &&& dom_685 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_685, hd63, hout]
  have hncT : ¬ IsConst dom_685 goal_685 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_685 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_685 roots_685 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_685, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_685 roots_685 0 roots_685 from rfl) hwsD
  have hL := low_685 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126808__k11_aux

theorem PEqualNP.Outside.V_meta_126808__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296776190332900112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1296776190332900112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126808__k11_aux.upper, PEqualNP.Outside.V_meta_126808__k11_aux.lower⟩
