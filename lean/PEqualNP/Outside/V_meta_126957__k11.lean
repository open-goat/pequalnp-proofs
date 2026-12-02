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
namespace PEqualNP.Outside.V_meta_126957__k11_aux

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

def dom_124 : Nat := 0x20200000202
def goal_124 : Nat := 0x20000000002
def roots_124 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_124
def pairsG : List (Nat × Nat) := [(9, 41), (33, 41), (9, 1), (33, 1)]
def r1sG : List Nat := [0x9, 0x21, 0x9, 0x21]
def r2sG : List Nat := [0x29, 0x29, 0x1, 0x1]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x90909010101, 0x212121010101]
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdcb410136cd9825e0021aa2b
  | 3, 0 => 0x6cd9825e4e0126be0021aa2b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x82e4ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x808000000020000000200008000000080000000202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 42 (i % 16)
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
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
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

def dom_125 : Nat := 0x202020202020202
def goal_125 : Nat := 0x20000020002
def roots_125 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_125 : Lower dom_125 roots_125 goal_125 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202000002020000, 41, 57)] (by decide +kernel) (by decide +kernel) low_124

def dom_132 : Nat := 0x202020202020202
def goal_132 : Nat := 0x20000020002
def roots_132 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_132
def pairsG : List (Nat × Nat) := [(9, 41), (33, 41), (49, 17), (9, 1), (33, 1), (57, 41), (25, 17), (25, 41), (33, 17), (49, 41), (9, 17), (57, 17), (25, 1), (49, 1), (57, 1)]
def r1sG : List Nat := [0x9, 0x21, 0x31, 0x9, 0x21, 0x39, 0x19, 0x19, 0x21, 0x31, 0x9, 0x39, 0x19, 0x31, 0x39]
def r2sG : List Nat := [0x29, 0x29, 0x11, 0x1, 0x1, 0x29, 0x11, 0x29, 0x11, 0x29, 0x11, 0x11, 0x1, 0x1, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x90909010101, 0x191919010101, 0x212121010101]
def goalM : Nat := goal_132 &&& dom_132
def NN : Nat → Nat
  | 3 => 4
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xefe9b93366518023395faddd05e2d337
  | 4, 0 => 0xb916d31f7fdaf8ad26ace77716c7a859
  | 5, 0 => 0xe9d5d613
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x841d60f567e23
  | 4, 0 => 0xd184fa34d1a41183
  | 5, 0 => 0x1a33
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808080008020202020000000080800000808080a020000020200008000800080008020002000000000000800080008000800000002020202
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffacdbf76fae4b9d3208118b14c9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5460a8feae0d4405460a8feae7d5c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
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
  | 3 => 6
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe9d5d613c1ba75c1bdbae9bf9a6cb3b51d27c69b118aab2b
  | 4, 0 => 0xf4514214e9d5d613c14aa2db9fe0409f23448267179f781e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x4a3
  | 4, 0 => 0x100
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 4 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_132 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_132 == dom_132) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_132 goalM u ys) : RunD dom_132 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_132 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
def RootG (s : Nat) := ((roots_132.map (· &&& dom_132)).sublists.all
  (rootCheck dom_132 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_132 roots_132 goal_132 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_132

theorem low_132 : Lower dom_132 roots_132 goal_132 6 := S_132.noCircuit

def dom_133 : Nat := 0x2222222222222222
def goal_133 : Nat := 0x2020220000220022
def roots_133 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_133 : Lower dom_133 roots_133 goal_133 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020, 49, 53)] (by decide +kernel) (by decide +kernel) low_132

def dom_142 : Nat := 0x202000002020
def goal_142 : Nat := 0x200000000020
def roots_142 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_142
def pairsG : List (Nat × Nat) := [(37, 45), (13, 45), (37, 5), (13, 5)]
def r1sG : List Nat := [0x25, 0xd, 0x25, 0xd]
def r2sG : List Nat := [0x2d, 0x2d, 0x5, 0x5]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xd0d0d050505, 0x252525050505]
def goalM : Nat := goal_142 &&& dom_142
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x975e8ba07176e2ea552f84e9
  | 3, 0 => 0x7176e2ea552f84e90adbe400
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x8238b83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080000000020000000200000800000008000000002020
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_142 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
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

def dom_143 : Nat := 0x2020202020202020
def goal_143 : Nat := 0x2020200000200020
def roots_143 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_143 : Lower dom_143 roots_143 goal_143 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020000020200000, 37, 53)] (by decide +kernel) (by decide +kernel) low_142

def dom_164 : Nat := 0x222200002222
def goal_164 : Nat := 0x220000000022
def roots_164 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_164
def pairsG : List (Nat × Nat) := [(9, 41), (37, 45), (13, 45), (33, 41), (9, 1), (37, 5), (13, 5), (33, 1), (9, 45), (33, 45), (9, 5), (37, 41), (13, 41), (33, 5), (37, 1), (13, 1)]
def r1sG : List Nat := [0x9, 0x25, 0xd, 0x21, 0x9, 0x25, 0xd, 0x21, 0x9, 0x21, 0x9, 0x25, 0xd, 0x21, 0x25, 0xd]
def r2sG : List Nat := [0x29, 0x2d, 0x2d, 0x29, 0x1, 0x5, 0x5, 0x1, 0x2d, 0x2d, 0x5, 0x29, 0x29, 0x5, 0x1, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x90909010101, 0xd0d0d010101, 0x212121010101]
def goalM : Nat := goal_164 &&& dom_164
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x85bbd93
  | 3, 0 => 0x357384c6141ca92d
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
  | 0 => 0x8888000000022000000220000880000008800000002222
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6aaa95556aaa9555
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1b0f1b0fe4f0e4f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xd7c9443c
  | 3, 0 => 0xd7c9443c5814e13e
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_164 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_164 == dom_164) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_164 goalM u ys) : RunD dom_164 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_164 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_164.map (· &&& dom_164)).sublists.all
  (rootCheck dom_164 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_164 roots_164 goal_164 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_164

theorem low_164 : Lower dom_164 roots_164 goal_164 4 := S_164.noCircuit

def dom_168 : Nat := 0x2222000022220000
def goal_168 : Nat := 0x2020000000220000
def roots_168 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_168
def pairsG : List (Nat × Nat) := [(29, 61), (49, 53), (57, 61), (49, 17), (29, 21), (25, 17), (49, 61), (25, 61), (57, 53), (49, 21), (29, 53), (25, 21), (57, 17), (29, 17), (25, 53), (57, 21)]
def r1sG : List Nat := [0x1d, 0x31, 0x39, 0x31, 0x1d, 0x19, 0x31, 0x19, 0x39, 0x31, 0x1d, 0x19, 0x39, 0x1d, 0x19, 0x39]
def r2sG : List Nat := [0x3d, 0x35, 0x3d, 0x11, 0x15, 0x11, 0x3d, 0x3d, 0x35, 0x15, 0x35, 0x15, 0x11, 0x11, 0x35, 0x15]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x191919111111, 0x1d1d1d111111, 0x313131111111]
def goalM : Nat := goal_168 &&& dom_168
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
  | 0 => 0x934efdb52411dbee
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x45c700c5cfd73028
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_168 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_168 goalM u ys) : RunD dom_168 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_168 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_168.map (· &&& dom_168)).sublists.all
  (rootCheck dom_168 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_168 roots_168 goal_168 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_168

theorem low_168 : Lower dom_168 roots_168 goal_168 4 := S_168.noCircuit

def dom_172 : Nat := 0x2222222200000000
def goal_172 : Nat := 0x2020220000000000
def roots_172 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_172
def pairsG : List (Nat × Nat) := [(49, 53), (57, 61), (37, 45), (37, 53), (33, 41), (57, 41), (33, 53), (49, 61), (37, 61), (33, 45), (57, 53), (37, 41), (49, 41), (57, 45), (33, 61), (49, 45)]
def r1sG : List Nat := [0x31, 0x39, 0x25, 0x25, 0x21, 0x39, 0x21, 0x31, 0x25, 0x21, 0x39, 0x25, 0x31, 0x39, 0x21, 0x31]
def r2sG : List Nat := [0x35, 0x3d, 0x2d, 0x35, 0x29, 0x29, 0x35, 0x3d, 0x3d, 0x2d, 0x35, 0x29, 0x29, 0x2d, 0x3d, 0x2d]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x393939292929]
def goalM : Nat := goal_172 &&& dom_172
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe5055739539bb2d1
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88880000000000022002200000000008080808000000000202020200000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb4a32422090cf6f3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x45cbfbb6e7cf1830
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_172 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_172 goalM u ys) : RunD dom_172 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_172 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_172.map (· &&& dom_172)).sublists.all
  (rootCheck dom_172 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_172 roots_172 goal_172 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_172

theorem low_172 : Lower dom_172 roots_172 goal_172 4 := S_172.noCircuit

def dom_173 : Nat := 0x2222222222222222
def goal_173 : Nat := 0x2020220000220022
def roots_173 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_173
def pairsG : List (Nat × Nat) := [(29, 61), (49, 53), (9, 41), (57, 61), (37, 45), (13, 45), (37, 53), (33, 41), (49, 17), (9, 1), (29, 21), (37, 5), (13, 5), (33, 1), (57, 41), (25, 17), (13, 61), (9, 45), (33, 53), (49, 61), (25, 61), (37, 61), (33, 45), (9, 5), (25, 41), (57, 53), (33, 17), (13, 21), (49, 21), (29, 53), (37, 41), (29, 45), (25, 21), (13, 41), (49, 41), (37, 21), (9, 17), (33, 5), (57, 45), (57, 17), (25, 1), (37, 1), (29, 17), (29, 5), (13, 1), (49, 1), (33, 61), (9, 61), (25, 45), (33, 21), (13, 53), (9, 21), (25, 53), (49, 45), (25, 5), (57, 21), (13, 17), (29, 41), (37, 17), (49, 5), (29, 1), (57, 1), (9, 53), (57, 5)]
def r1sG : List Nat := [0x1d, 0x31, 0x9, 0x39, 0x25, 0xd, 0x25, 0x21, 0x31, 0x9, 0x1d, 0x25, 0xd, 0x21, 0x39, 0x19, 0xd, 0x9, 0x21, 0x31, 0x19, 0x25, 0x21, 0x9, 0x19, 0x39, 0x21, 0xd, 0x31, 0x1d, 0x25, 0x1d, 0x19, 0xd, 0x31, 0x25, 0x9, 0x21, 0x39, 0x39, 0x19, 0x25, 0x1d, 0x1d, 0xd, 0x31, 0x21, 0x9, 0x19, 0x21, 0xd, 0x9, 0x19, 0x31, 0x19, 0x39, 0xd, 0x1d, 0x25, 0x31, 0x1d, 0x39, 0x9, 0x39]
def r2sG : List Nat := [0x3d, 0x35, 0x29, 0x3d, 0x2d, 0x2d, 0x35, 0x29, 0x11, 0x1, 0x15, 0x5, 0x5, 0x1, 0x29, 0x11, 0x3d, 0x2d, 0x35, 0x3d, 0x3d, 0x3d, 0x2d, 0x5, 0x29, 0x35, 0x11, 0x15, 0x15, 0x35, 0x29, 0x2d, 0x15, 0x29, 0x29, 0x15, 0x11, 0x5, 0x2d, 0x11, 0x1, 0x1, 0x11, 0x5, 0x1, 0x1, 0x3d, 0x3d, 0x2d, 0x15, 0x35, 0x15, 0x35, 0x2d, 0x5, 0x15, 0x11, 0x29, 0x11, 0x5, 0x1, 0x1, 0x35, 0x5]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x90909010101, 0xd0d0d010101, 0x191919010101]
def goalM : Nat := goal_173 &&& dom_173
def NN : Nat → Nat
  | 3 => 1
  | 4 => 98
  | 5 => 237
  | 6 => 57
  | 7 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5755ab55
  | 4, 0 => 0xb042fd59af895bf6abf407f7ab0a0f5ba99259c8a8ac3dffa4ef8444a40555e4a2cfbba39e3916be9ce432a094dde56091fbf7518f0e225a8a2b1fce89c739f587dbc8808498500e8118b7da7eb77c2c7e5ef93d7e3912177d2de6a97b971aee7748258c76bcb03f731e17c872eacfc46f192f836e23d9386dcb5649687b319564bdb78764a9511a5db42e915d5014e65c9a79f45b9224c55b4e395a59d4f1a754e18134545b69fb51f6646a510fa0b94b836eac455e76ed41218f013fb90b6f3150ecf62fe7777a2b393f45287d0e1527eeaf7926faaa2f26e6425a24ab2d9a206e31421c70d9e21a57315a16d78c41134de171090355fd0531758200a4e08b
  | 4, 1 => 0xffbae7effd458bd6fcbf749dfc8b79a2f973ab5bf8e76d56f7c7184df7809437f4e54748f1a630c9f05dce7eee8f42d8eb0832dbe93f158de7c4f777e1c7152ce0412fd7dc61f2edd9b4f798d4cbe110d052ba1bcc8f960ecbf8fe20cbbd58aecb6d88d3c99b7b55c7eb7833c3de4d3bc2d4b1ccc27c2eddbd2c0a29bce9c1c4bc9f14afb2ea2eb8
  | 5, 0 => 0x3e3eed593db36b453a7fdc9a374de66235dbfa6d34b2863c3462b66133f461e5331dc2ca31f155632ccef0542c64517f2c22be622aab921f2a2d969129f35ffa2836bacf283697be2810454c271b86ce26d0c25726246c9e2498638221f37b10208925951f20bae11d3dc3cb1d0021f21c6a13751b4eda661a5f82cc1a17ef2b19804ec0184ed1dd1687e3da15f11e201565e45e151a236514c839fb14c5ce3a12095c420f5d807e0e6049570cfa83720c962aee0c1999ae0be27f440bd7b4c80ba2d5c908d0631407b93ac307034d0706a7a9600666353c05dd78b805d09c8305b7ca7a056ef7f8053d50e6036b40d502ccadb002a1f0c001dde46c010f6d7d
  | 5, 1 => 0x8065e7618034404f8014ef7a7fd28d1c7fac3a8e7ce770527cdab21e7c430eff7bd16ac67b33627b7ad545327a7ca69c79990bf176ee3e737421635073d193757282fb70704f82d5704a9c9b6f18979a6ec8c7bf6eb11af56c78bc206b3fc41c6b38bc6e6a81e05e69a551a067de57d36610b0b06570e88264980d1860ca7242609357d860874915606b76335d93fd375d442d5c5cfe45725c7636f45c03f5765a68a30e578470665752c954573a1e065612e381541c544953cc846e536e19fd4fbcb7774ced98b44c6960864b5f3d2a4b33c64549f27c5c49c0d54a4964951147ba1d87478876754726c87845483d424210cdd441cd05a8413c6ee83ff26498
  | 5, 2 => 0xcfb401c0cf1f519fcef661cccb0ea3ccc8d23be4c7c0fd7cc733d404c659d43ec4fb752fc3c9702ec2c38d6ec0406c8bbdc0aeccbcf237ddbc15ade6bbb1ec13bae50b04b9af70c3b244d5cbb1f6d0ccb08c7852ae39d56dae1bd51cad2d0bd8aac3bc15aa35b06fa9426dffa8f66675a8cd2cdda81ef291a81e90d9a7665eb4a56db284a52485faa1adbc27a0d95d3b9fe49ed99fcac5119f85b9d29f7ebd879bacdd0c9a0a3b6b98da7dce978aede596f34d7a96c1a668964f39a49597314c95332b8093b90d6a936c3d7d91ea81c48f96bb0f8f321dd28d9c655f8bc7056f8b6d988b89635ed088a53a7987d3a9228705c4e485038e5884c5fd8f80de3f8f
  | 5, 3 => 0xfda73f09fd8669dafd2a8d60fd1f3948fbd52ef8f8b1659ff83cc020f6ae6496f65e94bbf551a356f48c873df42f961bf2d79de1f1c89fb3f18ae2adefbd3b8aec8b9654ec3bc679eb418c04eb001238e8b9b5d9e8b2c2d6e8b1bab4e81d1611e5cf0406e3e2f666e29d0dcee24d3df3e019ebcfdfc2fbbddfb1ddcddcd45191dbb69d78d9c71f4cd9b466ecd5e98e91d4c5c80ed48365b0d4319c3dd39d49e7d385e23bd30d5858d1db5a8dcfe78aeecfe43b0f
  | 6, 0 => 0xffb6d3f6fe76ee23f5ffafb4f3c347ccf224dfecefec8117ea74d876e6a2f7fbe1ee58ece10eaa31d3e7725dd30f9cc1d2576a9cca6fc96fc808f618c27bf9cdc1e45962c1b2b250b406e06bada15b88abcf4b77ab05fb629f126f389ec29f5d9d797a529d7407589b3ba8839401d1648c0e01c28774c41b822b29ee775a6c6e749803577372ae6e6d01d9bc6c2d7ad068a4772d67060f4d64cdb0785ce5485558f082f4536d9f675327c6b74b79cfc54a11c6c9482ecfb33f25b10a3a4e8c663693e1b13403d15a28984af12810453022828ae91f20a203177ca23c172cd26113a3cebe
  | 7, 0 => 0xdef7ec539e63ba566a16bcf21565e45e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x13621b3
  | 4, 0 => 0x7ab4e04492e1297460b528449294b8c466b528449add5a3492f9d25492b500c4465c70449315ba049294b8a492e918947480b84492e5297492e56a0492dd1864
  | 4, 1 => 0x931169b492b5010492e519749315d1e492b4d85492f9ba5492e969d4931cd9747a94b84464b5284492f519747ab5004492dd18949280b8e45a8c80c45a8c8044
  | 4, 2 => 0x930d286492e1197492b529248b0d28449b121a545a987044928cb8c492f9d23492e928646e94b84492b528b46eb500449294b9348ae928449b11d2549294b904
  | 4, 3 => 0x92f9ba3492e16a3492dd28645a9460447a8cb84492c1297492f16a34746cb8448add284492b518f45a945044928c80949315b9e49316025492f569b49315ca34
  | 4, 4 => 0x92f569c49b2639b492cd6a547add6a3492e918644a5c70446e8cb8447498b8445a80704492ed6a348ae918449b11d234928cb904931969b492b518d474b4e844
  | 4, 5 => 0x92c96a5478b5184492f56a0492e56a146eb518c48add1844931518e45a94984492dd01746294b8445a948044931519049315d2047ab4d84472b518448eb4d844
  | 4, 6 => 0x5a8c604492f52974
  | 5, 0 => 0x74d929708b0dead4a1164b75a9d1ac96eb5525592e96a32cb25a305a95674962b52acf92e96a2574b96a508b258ad4a5d5d2d465c22c786b5284592e972d46ae96ab4a1164ba465ca2c974e56a35
  | 5, 1 => 0xc56a5089262ba6e8d40498ae92a4b92e96a3592e96a548b256a31c2164ba5a8c02c98addb25592e96a304b25d314a5d64c56eb51ac974b559b592e96a532b35d2d569564c75aa12ac982b528e5
  | 5, 2 => 0x92e94232ea024bd5a9524c674b51a8093161a549f25bad46b25d2d589564c76eb51ac986bd6a5592e96a318a024b74a5d24ba6894bac96cb528c5930d6a520a024b75a811d2d46101aba6eb52845
  | 5, 3 => 0xe96a008925b252e3964bf748cbac95a8cb8e59b25d2d36b256ab4a3964b75aad1a8092e56a54931dd2d3eb25ead461164ba5a8ca2c974b4d84592e96a302b0dbad4a1164ba5a80baba5aa92845
  | 5, 4 => 0x9b25d2b46af5d2d46114049746cba005a8c704401262b74a93e4b15a9567ba5a8c22bd6cb52845931d8ad4ab1dd2d461166c972b51a8092b528a400e92970893dd375a8d64ba465c72cd931dd235
  | 5, 5 => 0x931d6a846b25d2d464164ba5aa0dacd92b528e59b25bad46b25b2d4a41664974b51ac95aa928e574b96a308b258ad56955d2d568c22c982e9297574b542508b256a51c1164b75a8c228092b528c4
  | 5, 6 => 0x9f25d252ea024ad403924c77494baba5a94704574dd6a308b3e4ba5a8164c774b502b76cb5284501262ba469263ba508d5d2d461012ca92e96a3592e97ad46b25fba5a8d64ba5a8cd2cd74b55a35
  | 5, 7 => 0x9b258ad4ab35d2d461164ba5694ba807ab5284486b528e08a024bd5a8d24b768b52ac974b55a059f256a31cb2623a5a9564ba5ab11ac97494b955931d6a31cb258ad4a1140494a5c720092dd1974
  | 5, 8 => 0x92dd6a320b25d375a8140495a94823a62b52845931e0ad4ab25d2d4a6164b75a94bac9890d6a5592e96a310b256ab4639404972b51a496eb5423592e92972cb262ba5a9540498eb4da498f0d2975
  | 5, 9 => 0x92e96a52ab364ba5a8140375a9422496eb518e501262b7468e9a2d4a1164c586e92ac97494b84592e96a008a024ad4a4d26c974b50ac974dd297501258a52e801d232e1125c97494bac98b0d6a55
  | 5, 10 => 0x92e969b2eb262b75a9566c95a8c72c974b5296574b529708b25d355a9564ba5cb52ac97494b94574b542308b256a31c3166ba68b52acd92e9297592b518e08a024ad463124c36e94bac974a92975
  | 5, 11 => 0x92e96a840b25d2d4a1d403a5a6c22437494b84501251971c925d2d461567c9748cbac974b52915931dd232eae96a31c1164ba5a8c1ab65a947045930d29728b261b95a9564ba5aa52a8092e90174
  | 5, 12 => 0x931d6aa4ab25bad569564ad508c72c9748cb96582e96a508b262ba5a8d64c274b52ac974ad197500f56a3089262c36e95404960b52a4974a1297592e96a746b25a2d4a3964c76eb52ac988e96a35
  | 5, 13 => 0x92f5b2d4ab2a4ad463964af5a8c72c97494b8e592e9ba32eb364c7749565c9748cbac974b500e592ddb252eb261ad4a5140495a8c82497ee9297592e96a330b256a52e3964b75a8cbac98ae9b255
  | 5, 14 => 0x4d92e9197592e5b2d4ab424ba5a8d64c34a5c72cd931e1a559321d2d4aaf5d2d4a11402d4a3822006eb5184492f5d2d46a01d2d4c1124ba465c22c774b52845
  | 6, 0 => 0x930dd2d4a11804974b54235930dd375a95800092dd6a540125d345a95400092e919740125d315a95403a6cb52845930dd2d5695804d92e96a3501261ad4a3964ba6cb529760125d2d4611404974b528e50125d375a8d40496ed96a55
  | 6, 1 => 0x13e4ba5a9540498ee96a5592e9b2d4a11a4ba6ed96a56930dd2d5095804982e96a5500024ba5a6d24ba6cb55a5601261ba4a5d400074b528440125d2d463940496cb528e59f25d365a95a4c774d96a569b261ba5a95804974b52975
  | 6, 2 => 0x92e9b2d4a39804d92e96a5501261b75a95404974b552550125d2d4a1164ba6cb542560125d375a95400092c56a540001d2d4611004974d929750125d2d465d40498f0d6a550125d2d5695400092b528e400024b75a8d26c974d96a56
  | 6, 3 => 0x4974b55a350125d2d5095404374b5284500024ad4639004f92e96a3501263ba5a8d400092e9297400024ba5a8124c374b52976
  | 7, 0 => 0x92e9b2d4ab261ba5a95404974b51a0092e96a54
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888008888880002222000022220000888800008800000222200000000000088808880888000022200000222000008800880088000002200000022000000080888888888000002200220022000000880000008800000002222222200000000888800000000000220022000000000000880088000000000002222
  | 1 => 0x8080800080808002020200020002000808000088888888202000002020202080800000808000002222220022222200880888008808880220022222222220088008800880088022002200000000008800800088008002200000022000000088888000888880022222000000000008000888888888000222222222222
  | 2 => 0x880088888800888a2002200222222228800880088008802200220022000000880088000000000220020002200200088008000000000022000000220000008800000000000002020202022222222808080808080808200000002000000008080808080808082020202020200000808080808000800202020200000000
  | 3 => 0x888800888888008a222002200220022888800008888888a222000022222200888800008888008a222000022220000888800008800000222200000022000088880000000000022202220222022208880888088800002220222000000000888000008888888a2200000222022208880000088800002220000000000000
  | 4 => 0x88888888888800022222222222000008888888888008802222222222000000888888880088008a22222220000222288888888000000022222220220022008888880088888802222220022220000888888008800880222222000000000088888080888880822222020220020008888808000000002222200022002000
  | 5 => 0x2222222222222200
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x450ed23a4ce73af4450ed23a4ce73af4450ed23a4ce73af404024228446428d0575d9f1be9b39e75450c921a48a31a74535d9d13a9939625410c901208831224535fdd33add7b6a504024228446428d004024228446428d0535d9d13a993962512510d01a1108401535d9d13a99396250000000000000000410c901208831224
  | 1 => 0xe8f9a1d5139ac30ee8f9a1d5139ac30efbfdbdd7bb9bd72fe8f9a1d5139ac30ea8f121c51318c10a4d2ef23e5cef3bf64c2ae23c54ee2bd65f7fff3ffdffbff70c22622c546c29d20c22622c546c29d20c20220c5028095208202004100801024d2ef23e5cef3bf60c22622c546c29d25b7ffd37bddfb7a7575fdf3bedf7bef5
  | 2 => 0xf7dfdffbeff7fefdf3dd9dd3ab93d62df3dd9dd3ab93d62db2d10dc1a310c409a08000c002004008b3d51dc3ab11d429a08000c002004008b2d10dc1a310c409a08000c002004008575d9f1be9b39e7517041e0ae8211c7112000c00a0000401e8fbe1f517dee38ea8f361e5175ce18ae8fbe1f517dee38ea8a260e4164c618a
  | 3 => 0xbef36fedf77ceddbaca262ec566c69dafbfdbdd7bb9bd72ffbfdbdd7bb9bd72fbaf12dc5b318c50bbaf12dc5b318c50bbaf12dc5b318c50ba8a020c41208410aa8a020c41208410af7dd9fdbebb3de7db6d10fc9e330cc59a48002c842204858f3dd9dd3ab93d62df3dd9dd3ab93d62db2d10dc1a310c409a08000c002004008
  | 4 => 0xbef36fedf77ceddbbef36fedf77ceddbffffffffffffffffbef36fedf77ceddbaca262ec566c69daedaef2fe5eef7bfeaca262ec566c69dafffdbfdffbbbdf7ffbfdbdd7bb9bd72fbaf12dc5b318c50bfbfdbdd7bb9bd72fa8a020c41208410abff53fcffb39dd7bbff53fcffb39dd7baca022cc5228495abbf53dc7bb19d52b
  | 5 => 0xffffffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xbfeb3fffddc2ffb4ba613b66c1c27ab402210046c14240b402210046c14240b48aeb086fd9c25cb48a610866c1c258b402210046c14240b402210046c14240b4bfca3fbf5d80ff84bdca3fb91c80bf00b8403b2000803a00bdca3fb91c80bf00058a04991c0085000000000000000000bdca3fb91c80bf00b8403b2000803a00
  | 1 => 0x70004964500c1840200000641004084bdca3fb91c80bf00350037900400a3000500049004008100ffff3fffffc6fff6ffde3fbf7f84ffc6fdde3fb93e84bf42fdde3fb93e84bf424014000022040042cdde0cb93e849d42459e04993e048542bf613ff6c5c2fbb402210046c14240b4bdca3fb91c80bf00bfeb3fffddc2ffb4
  | 2 => 0xba61fb66c1fb7abdbfebffffddfbffbd0221c046c17b40bd0221c046c17b40bd0221c046c17b40bd0021c040807b00390021c040807b00390000c000003900090000c00000390009fdfffff9beffbf7bc8ffc869baff1c7b0000c00000390009370037964500e384070004964500c18402000006410040840200000641004084
  | 3 => 0xfddeffb93ebdbf4bfddeffb93ebdbf4bfddeffb93ebdbf4b459ec4993e3d854bfddeffb93ebdbf4b459ec4993e3d854b4014c000223d004b459ec4993e3d854b4014c000223d004bcaffc86ffbff5cff42bfc04ffb7f44ff4235c046e37f40fffddeffb93ebdbf4bc8dec8293abd1c4b409ec0093a3d044b4014c000223d004b
  | 4 => 0x47bfc4dfff7fc5ff42bfc04ffb7f44ff4235c046e37f40ff4235c046e37f40fffffffffffffffffffa75fb66e3ff7aff4235c046e37f40ff4235c046e37f40ff47bfc4dfff7fc5ff47bfc4dfff7fc5ff4235c046e37f40ff4235c046e37f40ffcdffccf9beff9d7b4035c040a27f007b4035c040a27f007b4035c040a27f007b
  | 5 => 0x47bfc4dfff7fc5ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x6101000000610000000051020000005101000000510000000041010000004100000000210200000021010000002100000000000500000000040000000003000000000200000000010000000000
  | 1 => 0x49100000004810200000481010000048100000000e101000000c101000000a103000000a102000000a101000000a100000000910100000091000000008101000000810000000061030000006102
  | 2 => 0x28062010002806200000280420000028022010002802200000180c20100018082010001802201000180220000008482000000804200000008d101000008c101000004d101000004c1010000049101
  | 3 => 0x480c201000440e201000408d201000404d2010003848200000380c201000380a20100038082010003806201000380420000038022010003448202000344820000030062000002848200000280c201
  | 4 => 0x2440e201002404d201002400520100240022010023404200002300e201002300c2010023006201002300620000230042000023002201001448c201001340a20000134022000013009200000488c201
  | 5 => 0xd102804300d10084830090038043001003848300003400a2010034002201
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 81 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 17 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 81 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 81 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 81 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 81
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
  | 3 => 14
  | 4 => 270
  | 5 => 419
  | 6 => 62
  | 7 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xfad53bb8d7f6d894cfecc711c7227d97bf725c33b2b8399d637e375c60d27a985b957d6a57ae2e44527131164f768027328c2c12001238e6
  | 4, 0 => 0x4091729c407c2963402d0ccc3f25b10a3e3eed593c14bb32378ded9b36f4897f3681d3cb35166161341c1b2e33f461e5322c82a831f4e52d301707be2f6f011c2cd4b7ad2c9bae0b2aa19de72a90f1dc2a769b9d2a4847ab29f45ce7293869a8284e227b283697be277e30b7271b86ce269d1cb925d528a3235f17b8226c9d17213c474720c2832b20982b751fdf65cb1f60ac141f20bae11ebe43cc1e8039961b1fe3dc1a73db6b1a0881431687e3da1565e45e14a42a8d13843c1e1370b91c13271ff40fa932450f04d23a0e6b93e70c4dc3680be590310b5800e80ae2f66607a4b173076f0463075d3a9d06ced82904e3f4030438bb6a03a24437001238e6
  | 4, 1 => 0x7d8eebe67ce770527c20617b7bd845c37bcc5f627989965a787c6bea77debd7a775a6c6e75f2baac7421635073d1937573c7d11a733f6ebc72c40e47724b8d81722450cd721d6f4071ff85f76e8de3646e3127546dcd89a36d7a6e476d01d9bc6ca47e006c11fc146b38bc6e6950e636680a06f367ee3c1b66eef603658b6778646f758b64057aa9639e59cc62c56fda5ef42a165c2e156a5b60d9a65953bdf558a2eca65764cdac565b530f55a5aaea554040eb54fe6cd2536e19fd53071ab152d16da15171ccbc4fcbc6474fb63ce34f3f0c1c4ca85e264b5f3d2a4b33c6454ad071b34a11c6c949e90b4849883e2a496f06e3472c6358431776524210cdd4
  | 4, 2 => 0xacd548f1ac47e7bcab8d1a54a94c29c7a8c7d7d4a8991cd7a87ff7cea81ef291a7eb5127a7e99a57a6c951aba4217e80a1adbc27a10afc41a0d24971a0346eb49fe49ed99f126f389ec29f5d9cf091df9cd5615e9cd3aace9bb1a98599f915d699263cfb98181ec196c1a66896b760e495e8e9f595b4213a948e3cf9941bdf99936c3d7d9341893290d9f7d590c8d9f98fc16ab58fa687a98e84882d8e7291778e476a498dec22de8bde92a18b9057438b809db68b07357a89e535fe895bd96f88a53a79861daf27851bac778517b02d84c5fd8f84c2a8158256f2bd81e43d0981abba24811542f17fd28d1c7f8900617f12e4b57e5b1ddf7df826997df0e539
  | 4, 3 => 0xf48c873df3c347ccf0f18dfbf023c85feebb13ffee9efd5aed12c796ec70b66deba4260eeb7b80f4ea74d876e8ecc07ee842f83ae81d1611e704d471e6a2f7fbe37a87ffe31c9314e1f3e110e1115886e066f500dee5de6dd9f1cef2d9ddaaa0d7d30bbed7ac9ddbd6c6bcafd615eb60d55e6ee7d48365b0d39d49e7d33facb2d249d19bd19c744acf355f6cc9b9649ec9a051e9c8d23be4c7794863c6e44438c609b209c3797468c31e73e2c31212d7c1e45962c1b2b250c1a86cccc0e8eb1ec03c806ebea1bc78be55b691bdc8a608b7d675ecb6cf9e89b562a20db3f4d285b3bec720b2a40904b29cc7a4b26e5bf4b165ec65af67e3e7aebf029dad284e55
  | 4, 4 => 0xff9fe5f4ff9f4586fe654709fbc9fa1afbbd73defbb0d99cfb6b2553faea2d28fad53bb8f86e0bd0f6ae6496f65e94bbf560c58df50e01a2
  | 5, 0 => 0x2708433026c9e705265c313b264b6abc25ee67d72562e574256235432506f91024e8335d249a1b9b247081dd24338819237a095f2178f939214c4e5b2000ddf41ff0b7d41f5e0c3a1f3384af1f20a2031cb378e5187c5636177ca23c172cd261169531f615d107ca1565e45e153b354514f4790c146c9a0613bae19213a3cebe13478286132d7f3f12e30bf612746e6f122ad9d1115fd81c10c00fee109bf40e1037c8330fe734840f6d3b000eda45370e6b93e70de5d52a0c02646e0bd670810b5800e80a4338a408b7b8ff089354c8084353e007e8b34207c55e6006f5fc91060a5aa005dc4a9c024f690201b7c8970106f7480080240b0068a40e001bdf8c
  | 5, 1 => 0x51fa76f04f2494014f0a3dc24d692eab4c4ce5274c2884a74c077ceb4be7e1894b44d9434ae22f5a4ab088484a11c6c948ab813747a484cd478a2e8e475efb2044690c2c4351e5f14111ca23408252ec402ee9ba3f3fbca53f25b10a3f06c7fb3ef5c3e93e8c85703e4a5d583e182bdc3c9495ad3bf59b9e3bd1d6bd3a57595a3957b9fe382b48383817de43380062d637b3e3b736d69c1936bcbff73693e1b135d31ee935148679342e83a4332868d13322d08e32e73c5d31bfe411317dcdc6312c5eb53097cf0f2d6dc8132d4ce1802cc7cdf82c1a2acf2b8367bb2a9744812a4847ab28cc5d8f28984af12872ef192810453027c0755527bc647827209232
  | 5, 2 => 0x7645b54975f9adbf749228f3742506aa7372ae6e731024e8722c5043721d6f407211ffc371901d1570c49e816fd4b6866efa6ed16e12b4da6e02a9086d01d9bc6c2d7ad06bd9839a6b827e846a3bddb46a16bcf269e6cfd1697d915868a4772d6854a75268151f2567e3b465670745866705c71a670185cd668299d4645afb1e6401dd1663db1b9960f2a81360950ff16085556f606b76335f9de0b65ea9ebc45d73ed8f5d65a9055b0813a65af74d275adcf30b5aa3f6aa5a076e87595f03b459251c9058f082f457b8d9e0575011715584d7db5539539354aecad9549c9a3f548d32ca53f0d49253a5bd1e53773df35367f0bd535ce3d75327c6b752ad7060
  | 5, 3 => 0xa3856946a0a0cac29f126f389ec29f5d9ebf4d159e63ba569d7407589d2f51dc9cf091df9cdfa8479cda0a199b3ba8839b0c62f69906dd8998c3f22997e05efd979d5129970307fc9612729295b1816095003a66936623e2932176cb92c4c97991f34eb890f3af5c8fd9acaf8eff64fa8eb350f28d5091af8cb48c268cab49fa8b7661578b44ba4589e535fe899af7ac882378fd88023ee8846c97728468fb4b83e2bb0683a3c7dc82b1f5a78255d994811ad33e80b35f567fcba0f97e5c7fc47df826997de7601a7dc279897daedd357d8a5d357cfedad27cc11dc47a21fb9b799ac40a79920ef779712a4c77996a0e778cad32777d45bd7679a1a8766750e6
  | 5, 4 => 0xc39df949c27bf9cdc1fe9923c1dc0ae6c1b2b250c1873c7ec140458cc0694ad1c0176167bfd47211bef2e373be46da17be1e8f32bdb27046bd5883aebd554fc1bbfc483fbabdba09ba8d641cb795a836b6d817e1b6d70c59b6cf9e89b5f35082b59e46f2b55c78cdb406e06bb3461da3b342ab71b308622fb1346db6b0420f84b008bc15aff7f596ae6a5435ada15b88ad47fea5acd548f1accb5d35ac9cc60cac5e94e9ac31f560ac064ed9abcf4b77ab8cc9f0ab6fe99dab178958ab05fb62aaf56327aa88ed4caa2a1715a99d42aea98ddb39a87ff7cea879b4cca877e662a83055d5a6edce56a6c951aba6452454a63f5c49a5a71979a5240e79a3ecbd68
  | 5, 5 => 0xebc95af0eba2baacead96a97ea74d876e9b18443e7a7491fe6e5fdb5e5aae826e4ddbf3ae405e99ee3f30face3ecb188e34db779e31256b5e174dbd0e136ed0ae08f52dae01bcc08def7ec53dee5de6ddd738959dd47768ddd407ccfdd147b97dd10df70dc928e46dc6beff5dc6a1811db66164cdb0f17b8da58efcfd81e17c0d816f564d771e5ced6dc0282d632be64d5969c12d5946c63d4ea08ddd3e7725dd37246aad35f6cb8d30f9cc1d30aee62d2daa63fd2c9dfc0d21fe9c3d1c93e96d1306831d0618cd4cc8c4168cc7d3c7ccbd84d01ca6fc96fc92c1273c8b352d5c8238702c7c4b6b6c5aeaa38c59e9e66c4fd2d48c4d55ef5c493eecfc3fb1740
  | 5, 6 => 0xffb6d3f6ff688f68ff1babdafe76ee23fe5c3b68fe3eb3cdfd6f2e33fd430ed7fd303093fb6b2553fb5a5ed4fb0bdee3fa452737f8cb5a2bf886af05f885f1eff76e4864f5ffafb4f50ffcb6f4ffabecf4f04477f4b95189f480547cf3da4fa0f3c347ccf3519fc7f275efe4f224dfecf15ca3d7efec8117eeb16a4fed87a673ed1c2d14ecdb8b3fec9df998
  | 6, 0 => 0xf76e4864f31492eaefee3930efdd72b1eccd16cee982bfc9e08f52dadef7ec53de37298bd1306831cc9a0941c9b058fdc426aa13c1005059bfdb5eb2af5a0733af4940b4aa215acfa8df2657a0eab9a7a07a78349e63ba569d1d5c2b9bb5aa699ac270268b766157899af7ac806c1e5c7e96c9066a7cc19c6a16bcf2698d28d267f5c24b62f16ebe5d4332045b5540945a2e3e29553953933e182bdc3b28d41b36d69c1933a8c4e72c46c5a829e88f9f2671dd50265c313b264b6abc24397e7b20208fe21ff0b7d41fe1505f1ecb5b8818df001f1565e45e1298cda411c0d7a80c65e7b80b28ffe60801eb5804badc1003e0945b0308014c
  | 7, 0 => 0xd13068313b28d41b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x19b4a90aa55a6448993348cb3
  | 4, 0 => 0x4c381a82c182105c0c04e1c6131604101025aa80058d3d9b320cc10486099885d20498004034402584c60d18f160619eb35c4028630b4c83
  | 4, 1 => 0xd0e391662418498017a6820ce028e704035a0c31b669598386119c23240c844c08e2d322199c00268ab1000e100419744048c18304218b7
  | 4, 2 => 0x74084c200d1e470694e439460003665e2be049ce3276b95910658180811cf431acc016050430500ce496827192716d842b4a4678d6709c00
  | 4, 3 => 0x7cb20836cb59834a7079696ed9505658f110cc0c360025291310e33b0a78b18869c20204418839ad4189065a30e12fc1a766c4e1e0020483
  | 4, 4 => 0x40e3242180520c18872c41c6
  | 5, 0 => 0x123899a040070908701860470b0928381961000b9c120c09e0a08a1c200ce03120c2020c0c4902c0018300583051c002960870e09062c014
  | 5, 1 => 0xa18b09000c1821224b230008b042c00e031c083020c1848038240022c600063c002162c70b000648000000048d0c7028e0c58a0e1c70304
  | 5, 2 => 0x24187000c10302001431c060cb1b1c58e100e1800e3824705005011c2c00e091008b081200e1c1c60005243c30e086849e3c0831c1c38480
  | 5, 3 => 0x3e10b9c0c5521e04481a0067031c3824700207ce16305800938008001258e1f06481862c109021c0c1032c5810930587091c001803060716
  | 5, 4 => 0x68ce062c08284080019e301028e2400b0b047000e1008306380c21c1c38f860458209062c18b3008121122c0101c0020e12481800c14109
  | 5, 5 => 0x382c90f0824108287021c1260318167860e0c7c28e0c002002c2c1030c14e1638400223810e0b122429c1470e06086c2900c382960c38003
  | 5, 6 => 0x481853a7070b0a0c3060a34496064cb051020b1c0c38b053e085891c0c58e
  | 6, 0 => 0x204000000400000000000204002000000002040000000080000008000000000000002000010002040000104080020000102
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 40 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_132 roots_132 6 s ws hint
  | 1 => checkCutEntry dom_133 roots_133 7 s ws hint
  | 2 => checkCutEntry dom_143 roots_143 5 s ws hint
  | 3 => checkCutEntry dom_164 roots_164 4 s ws hint
  | 4 => checkCutEntry dom_168 roots_168 4 s ws hint
  | 5 => checkCutEntry dom_172 roots_172 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 7 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_173 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_132 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_133 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_143 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_164 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_168 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_172 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_173 goalM u ys) : RunD dom_173 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_173 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 98 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 98 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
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
private theorem z5_216 : ∀ i, 216 ≤ i → i < 237 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 21 216 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 237 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 z5_144) (range_split z5_168 (range_split z5_192 z5_216))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 57 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 57 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
def RootG (s : Nat) := ((roots_173.map (· &&& dom_173)).sublists.all
  (rootCheck dom_173 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_173 roots_173 goal_173 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_173

theorem low_173 : Lower dom_173 roots_173 goal_173 8 := S_173.noCircuit

def dom_297 : Nat := 0x3333333333333333
def goal_297 : Nat := 0x2020220011331133
def roots_297 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_297 : Lower dom_297 roots_297 goal_297 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 8, 9)] (by decide +kernel) (by decide +kernel) low_173

def dom_300 : Nat := 0x303030303030303
def goal_300 : Nat := 0x20001030103
def roots_300 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_300 : Lower dom_300 roots_300 goal_300 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 8, 9)] (by decide +kernel) (by decide +kernel) low_132

def dom_310 : Nat := 0x30000000300
def goal_310 : Nat := 0x20000000100
def roots_310 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_310
def pairsG : List (Nat × Nat) := [(9, 41), (40, 41), (40, 8), (9, 8)]
def r1sG : List Nat := [0x9, 0x28, 0x28, 0x9]
def r2sG : List Nat := [0x29, 0x29, 0x8, 0x8]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x90909080808, 0x282828080808]
def goalM : Nat := goal_310 &&& dom_310
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa57b69645b89e0d35b00c46d
  | 3, 0 => 0x82f73bdc5b89e0d35b00c46d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x393208e2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc00000000020000000200400000004000000000300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 42 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_310 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_310 == dom_310) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_310 goalM u ys) : RunD dom_310 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_310 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_310.map (· &&& dom_310)).sublists.all
  (rootCheck dom_310 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_310 roots_310 goal_310 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_310

theorem low_310 : Lower dom_310 roots_310 goal_310 4 := S_310.noCircuit

def dom_311 : Nat := 0x300030003000300
def goal_311 : Nat := 0x20001000100
def roots_311 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_311 : Lower dom_311 roots_311 goal_311 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300000003000000, 41, 57)] (by decide +kernel) (by decide +kernel) low_310

def dom_318 : Nat := 0x300030003000300
def goal_318 : Nat := 0x20001000100
def roots_318 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_318
def pairsG : List (Nat × Nat) := [(9, 41), (40, 41), (40, 8), (25, 24), (56, 24), (57, 41), (9, 8), (25, 41), (9, 24), (40, 24), (56, 41), (56, 8), (57, 24), (25, 8), (57, 8)]
def r1sG : List Nat := [0x9, 0x28, 0x28, 0x19, 0x38, 0x39, 0x9, 0x19, 0x9, 0x28, 0x38, 0x38, 0x39, 0x19, 0x39]
def r2sG : List Nat := [0x29, 0x29, 0x8, 0x18, 0x18, 0x29, 0x8, 0x29, 0x18, 0x18, 0x29, 0x8, 0x18, 0x8, 0x8]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x90909080808, 0x191919080808, 0x282828080808]
def goalM : Nat := goal_318 &&& dom_318
def NN : Nat → Nat
  | 3 => 4
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcc3c2991b98d603a8472d6c007efc779
  | 4, 0 => 0x980d92a450f67b3620ad25aa00c4e3a7
  | 5, 0 => 0x5b368140
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8423410353037633
  | 4, 0 => 0x74324074137430487434
  | 5, 0 => 0x7433
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x300030002000200c000c000000000300010003000100c0000000c000c03000000030000008000800080008020002000000000040004000400040000000003000300
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x7fffbc6dfafbefcfcb8e3d3408070b21c9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4a30947ed73dae13180946128fdae7b5c
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xc20084000008000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 58 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 15 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 15 (i % 16)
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
  | 3 => 6
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd7b85b3b61be84175b3681405030cf353e895a3e28e3d51b
  | 4, 0 => 0xf9279f13e2fe54d95ebb43e55b3681403323db251cfa90eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x362
  | 4, 0 => 0x10
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 4 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 15 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_310 roots_310 4 s ws hint
  | 1 => checkCutEntry dom_311 roots_311 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 2 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_318 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_310 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_311 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_318 == dom_318) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_318 goalM u ys) : RunD dom_318 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_318 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
def RootG (s : Nat) := ((roots_318.map (· &&& dom_318)).sublists.all
  (rootCheck dom_318 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_318 roots_318 goal_318 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_318

theorem low_318 : Lower dom_318 roots_318 goal_318 6 := S_318.noCircuit

def dom_336 : Nat := 0x3030303030303030
def goal_336 : Nat := 0x2020200010301030
def roots_336 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_336 : Lower dom_336 roots_336 goal_336 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020, 12, 13)] (by decide +kernel) (by decide +kernel) low_143

def dom_349 : Nat := 0x300000003000
def goal_349 : Nat := 0x200000001000
def roots_349 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_349
def pairsG : List (Nat × Nat) := [(44, 45), (13, 45), (13, 12), (44, 12)]
def r1sG : List Nat := [0x2c, 0xd, 0xd, 0x2c]
def r2sG : List Nat := [0x2d, 0x2d, 0xc, 0xc]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xd0d0d0c0c0c, 0x2c2c2c0c0c0c]
def goalM : Nat := goal_349 &&& dom_349
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xef69cbe1bc04137e8b781f39
  | 3, 0 => 0xef69cbe1bc04137e77ce9751
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe2d242
  | 3, 0 => 0xe234b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000000000020000000200040000000400000000003000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 46 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_349 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_349 == dom_349) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_349 goalM u ys) : RunD dom_349 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_349 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_349.map (· &&& dom_349)).sublists.all
  (rootCheck dom_349 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_349 roots_349 goal_349 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_349

theorem low_349 : Lower dom_349 roots_349 goal_349 4 := S_349.noCircuit

def dom_353 : Nat := 0x3000000030000000
def goal_353 : Nat := 0x2000000010000000
def roots_353 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_353
def pairsG : List (Nat × Nat) := [(29, 61), (60, 61), (60, 28), (29, 28)]
def r1sG : List Nat := [0x1d, 0x3c, 0x3c, 0x1d]
def r2sG : List Nat := [0x3d, 0x3d, 0x1c, 0x1c]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1d1d1d1c1c1c, 0x3c3c3c1c1c1c]
def goalM : Nat := goal_353 &&& dom_353
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe91109c5e0436ad65dfd0b31
  | 3, 0 => 0xe91109c55dfd0b315468732f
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
  | 0 => 0xc0000000000000020000000200000004000000040000000000000030000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_353 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_353 == dom_353) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_353 goalM u ys) : RunD dom_353 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_353 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_353.map (· &&& dom_353)).sublists.all
  (rootCheck dom_353 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_353 roots_353 goal_353 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_353

theorem low_353 : Lower dom_353 roots_353 goal_353 4 := S_353.noCircuit

def dom_355 : Nat := 0x3000300030003000
def goal_355 : Nat := 0x2000200010001000
def roots_355 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_355
def pairsG : List (Nat × Nat) := [(29, 61), (44, 45), (13, 45), (60, 61), (13, 12), (60, 28), (29, 28), (44, 12), (13, 61), (44, 61), (60, 45), (44, 28), (29, 45), (13, 28), (29, 12), (60, 12)]
def r1sG : List Nat := [0x1d, 0x2c, 0xd, 0x3c, 0xd, 0x3c, 0x1d, 0x2c, 0xd, 0x2c, 0x3c, 0x2c, 0x1d, 0xd, 0x1d, 0x3c]
def r2sG : List Nat := [0x3d, 0x2d, 0x2d, 0x3d, 0xc, 0x1c, 0x1c, 0xc, 0x3d, 0x3d, 0x2d, 0x1c, 0x2d, 0x1c, 0xc, 0xc]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xd0d0d0c0c0c, 0x1d1d1d0c0c0c, 0x2c2c2c0c0c0c]
def goalM : Nat := goal_355 &&& dom_355
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa7b364d0
  | 3, 0 => 0xccab3a6a0e655b95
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
  | 0 => 0xc000c000000000020002000200020004000400040004000000000030003000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8eaa71558eaa7155
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x170f170fe8f0e8f0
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
  | 2, 0 => 0xf793da81
  | 3, 0 => 0xf793da816c7fdbed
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
  | 0 => checkCutEntry dom_349 roots_349 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_355 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_349 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_355 == dom_355) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_355 goalM u ys) : RunD dom_355 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_355 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_355.map (· &&& dom_355)).sublists.all
  (rootCheck dom_355 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_355 roots_355 goal_355 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_355

theorem low_355 : Lower dom_355 roots_355 goal_355 4 := S_355.noCircuit

def dom_358 : Nat := 0x303000003030
def goal_358 : Nat := 0x200000001030
def roots_358 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_358 : Lower dom_358 roots_358 goal_358 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202000002020, 12, 13)] (by decide +kernel) (by decide +kernel) low_142

def dom_365 : Nat := 0x3030000030300000
def goal_365 : Nat := 0x2020000010300000
def roots_365 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_365 : Lower dom_365 roots_365 goal_365 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000000030000000, 21, 29)] (by decide +kernel) (by decide +kernel) low_353

def dom_372 : Nat := 0x3030303030303030
def goal_372 : Nat := 0x2020200010301030
def roots_372 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_372
def pairsG : List (Nat × Nat) := [(29, 61), (44, 45), (37, 45), (52, 53), (13, 45), (37, 53), (60, 61), (29, 21), (52, 20), (13, 12), (37, 5), (60, 28), (13, 5), (36, 4), (29, 28), (44, 12), (13, 61), (36, 45), (36, 53), (44, 61), (52, 61), (37, 61), (36, 20), (13, 21), (36, 5), (60, 45), (29, 53), (44, 28), (52, 28), (29, 45), (60, 53), (13, 28), (37, 21), (52, 21), (36, 12), (29, 12), (60, 20), (13, 4), (29, 5), (37, 4), (52, 4), (44, 4), (60, 12), (29, 20), (36, 61), (52, 45), (13, 53), (36, 28), (44, 53), (36, 21), (37, 20), (44, 20), (44, 5), (52, 5), (37, 12), (52, 12), (13, 20), (60, 21), (29, 4), (60, 4), (37, 28), (44, 21), (60, 5)]
def r1sG : List Nat := [0x1d, 0x2c, 0x25, 0x34, 0xd, 0x25, 0x3c, 0x1d, 0x34, 0xd, 0x25, 0x3c, 0xd, 0x24, 0x1d, 0x2c, 0xd, 0x24, 0x24, 0x2c, 0x34, 0x25, 0x24, 0xd, 0x24, 0x3c, 0x1d, 0x2c, 0x34, 0x1d, 0x3c, 0xd, 0x25, 0x34, 0x24, 0x1d, 0x3c, 0xd, 0x1d, 0x25, 0x34, 0x2c, 0x3c, 0x1d, 0x24, 0x34, 0xd, 0x24, 0x2c, 0x24, 0x25, 0x2c, 0x2c, 0x34, 0x25, 0x34, 0xd, 0x3c, 0x1d, 0x3c, 0x25, 0x2c, 0x3c]
def r2sG : List Nat := [0x3d, 0x2d, 0x2d, 0x35, 0x2d, 0x35, 0x3d, 0x15, 0x14, 0xc, 0x5, 0x1c, 0x5, 0x4, 0x1c, 0xc, 0x3d, 0x2d, 0x35, 0x3d, 0x3d, 0x3d, 0x14, 0x15, 0x5, 0x2d, 0x35, 0x1c, 0x1c, 0x2d, 0x35, 0x1c, 0x15, 0x15, 0xc, 0xc, 0x14, 0x4, 0x5, 0x4, 0x4, 0x4, 0xc, 0x14, 0x3d, 0x2d, 0x35, 0x1c, 0x35, 0x15, 0x14, 0x14, 0x5, 0x5, 0xc, 0xc, 0x14, 0x15, 0x4, 0x4, 0x1c, 0x15, 0x5]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xd0d0d040404, 0x1d1d1d040404, 0x242424040404]
def goalM : Nat := goal_372 &&& dom_372
def NN : Nat → Nat
  | 3 => 4
  | 4 => 20
  | 5 => 15
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcdb2edf18b6be0a053685dc85339af6e
  | 4, 0 => 0xe6c0bd77d9c5e3e8d0490c3ecfcfba29cf2d4007cb491e40c2d4e09abe633752be4e44b1b83c3cb98d874ef77b3110b666bd986b5a2a391d4ac24ac14403b4883b5da18138637857068cce9405ad31d6
  | 5, 0 => 0xf7282554e99db11ee65a738fe3ccf53bcc3977cbb572d52785122b4981ceedba7e2b3aa54c3c9cd748587b103b5da181354b998930c4fda009681ef6
  | 6, 0 => 0xadd45a704948d49b
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x49c07651cec811d0a03
  | 4, 0 => 0x714204814804b3d874b40e34830e047b8a04b4dc54b41674830804b49874059273b31064b30e64ab8a04b250748b8a04
  | 4, 1 => 0xb14814b30e1405a853b3ca44
  | 5, 0 => 0x5a0c41d6d0734ab6838a0505a0c22020e601016ab8a96839ac5b41cc02ded0715416714280b40a4405a0c3a02cf715010714096838a45
  | 6, 0 => 0xb41c54b41cc4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0000000000003000300030003000c000c000000000020202020202020208080808000000002020200020202000808000008080000200020002000200040c040c040c040c1030000010300000404040404040404003000300030003000800080008000800200000002000000000c0c00000c0c0000000030303030
  | 1 => 0xc0c0c0c0c000c003030303000000000c0c0c000c0c0c003030300030003000c0c0c00000000003030200030302000c0c00000c0c0c0c3030000030300000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x95404a24a4201291bc6539e3ba276b4f50c830825044421154448e9a4a156b52088010200400848140121a292054a4420004241200204085004868a4815291f5ff6f2eb6fd5add2a8094494840252355ddb8b2daf54a510e6b1871176252c208801020040084800000000000000018afe952c4f7db1b05004868a4815291
  | 1 => 0xffffffffffffffffebfede5d6dfab5bb7dcb7bd7f4cededefb96f7afe99dbdbd5724e24b43112953e81b5ebda456f667d036bd7b48adeccea02d5a761049c9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2a000887a00d24302d032e8ef295c0001800111d802be233704367bf14ff0002e000cc7e00fe880dc00d9afc03fd101a801a25e807480003000223b0057ffff9fffbb89ff50cc3f204f731126a0ee647de4c2075806f3f4bf345c435a8c46680868b082950880d000d121002a267813f611815b0b7ffe8fff99c0ff80
  | 1 => 0x2183e819fc7f94fe0005c00198fc01fd9e7fe0fff7fe5ff90c1f40cfe3fca7f0002e000cc7e00fecc3fe04ffbfd27fffffefffeefefff4b30fd813dcfd49e9
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x50800001840c000c2020006100000288000010404000420800021030001081000084040004200000000400000018000000800000020000000
  | 1 => 0x5123080470084063448200100210080230404009220200481000007080800284100014206000a101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
  | 3 => 9
  | 4 => 51
  | 5 => 34
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf6d9d533d0490c3e6bbd86695b3cb59f53685dc852503bf24ac24ac14968b0d044c9d393
  | 4, 0 => 0xfa4138c6f52ecbdce7b11702e3ccf53bdc50ddafd3d7f282d0c013b4cde01902cc3977cbc7094a59c6f457b8c4ba1176c443b5a4b03d9de6add45a70acb03834a121ac01a031876b9fe927569158b024910b00768fb2ec7c8da8015f8cf180e88392ce2582bc8ea6823537a27a19fd287593613f6f0502f36b4434546aa1ba326954932d640df0935951eef453b0b6e450e74f524ff6f5c74c53ee5e4948d49b48587b104403b4883626fed930c4fda03090084c2b2766a72638395b1e3108d11bd461ea111206b90ea4bbeb
  | 5, 0 => 0xf2a2be0fe942ba9fe7b11702d6627b43d251b751d0c013b4cc0d1ddfbe34d607b70478c4b6236c46b3b261f5add45a70ab3fcf92a4dc99218d45bc588bb418bb875b86087ee671997d531d9f5a2e5af95278f2ef50e74f524ecbd18d4dce40744948d49b4403b4883eb63e2c36dd3d262b5138a129bf950422c05bdc199fb4d00fcb55670513586e
  | 6, 0 => 0x875b86087ee67199
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x18c6b37c6727
  | 4, 0 => 0x2d10696564cc4f396867c9053b0e862d2ea3d0e891288d4f909549781c52156f
  | 5, 0 => 0x31806300d20000620000000064020200200040920
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_143 roots_143 5 s ws hint
  | 1 => checkCutEntry dom_336 roots_336 6 s ws hint
  | 2 => checkCutEntry dom_355 roots_355 4 s ws hint
  | 3 => checkCutEntry dom_358 roots_358 5 s ws hint
  | 4 => checkCutEntry dom_365 roots_365 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_372 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_143 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_336 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_355 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_358 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_365 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_372 goalM u ys) : RunD dom_372 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_372 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 20 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
def RootG (s : Nat) := ((roots_372.map (· &&& dom_372)).sublists.all
  (rootCheck dom_372 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_372 roots_372 goal_372 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_372

theorem low_372 : Lower dom_372 roots_372 goal_372 7 := S_372.noCircuit

def dom_386 : Nat := 0x3300330033003300
def goal_386 : Nat := 0x2000220011001100
def roots_386 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_386 : Lower dom_386 roots_386 goal_386 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000, 57, 61)] (by decide +kernel) (by decide +kernel) low_318

def dom_402 : Nat := 0x333300003333
def goal_402 : Nat := 0x220000001133
def roots_402 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_402 : Lower dom_402 roots_402 goal_402 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x222200002222, 8, 9)] (by decide +kernel) (by decide +kernel) low_164

def dom_409 : Nat := 0x3333000033330000
def goal_409 : Nat := 0x2020000011330000
def roots_409 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_409 : Lower dom_409 roots_409 goal_409 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000, 49, 53)] (by decide +kernel) (by decide +kernel) low_365

def dom_416 : Nat := 0x3333333300000000
def goal_416 : Nat := 0x2020220000000000
def roots_416 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_416 : Lower dom_416 roots_416 goal_416 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222200000000, 40, 41)] (by decide +kernel) (by decide +kernel) low_172

def dom_417 : Nat := 0x3333333333333333
def goal_417 : Nat := 0x2020220011331133
def roots_417 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_417
def pairsG : List (Nat × Nat) := [(29, 61), (49, 53), (9, 41), (44, 45), (57, 61), (37, 45), (52, 53), (13, 45), (37, 53), (60, 61), (33, 41), (40, 41), (40, 8), (49, 17), (9, 1), (29, 21), (52, 20), (13, 12), (48, 16), (25, 24), (37, 5), (60, 28), (13, 5), (56, 24), (36, 4), (29, 28), (33, 1), (57, 41), (25, 17), (9, 8), (32, 0), (44, 12), (13, 61), (9, 45), (48, 53), (33, 53), (36, 45), (56, 61), (49, 61), (36, 53), (25, 61), (32, 41), (44, 61), (52, 61), (40, 45), (37, 61), (33, 45), (32, 4), (9, 5), (48, 17), (25, 41), (32, 8), (36, 20), (57, 53), (33, 17), (25, 28), (13, 21), (36, 5), (60, 45), (49, 21), (29, 53), (9, 24), (37, 41), (44, 28), (32, 16), (52, 28), (40, 12), (44, 41), (40, 24), (29, 45), (48, 24), (60, 53), (48, 20), (25, 21), (13, 28), (13, 41), (9, 12), (49, 41), (37, 21), (32, 1), (9, 17), (52, 21), (33, 5), (57, 45), (56, 41), (36, 12), (56, 28), (56, 8), (9, 0), (60, 24), (57, 17), (29, 12), (60, 20), (25, 1), (37, 1), (29, 17), (56, 16), (13, 8), (36, 0), (13, 4), (49, 16), (25, 16), (44, 8), (29, 5), (37, 4), (52, 4), (13, 1), (44, 4), (57, 24), (25, 8), (48, 0), (49, 1), (40, 0), (29, 24), (52, 16), (60, 12), (29, 20), (33, 0), (32, 53), (48, 61), (40, 61), (33, 61), (9, 61), (36, 61), (32, 45), (25, 45), (56, 53), (32, 17)]
def r1sG : List Nat := [0x1d, 0x31, 0x9, 0x2c, 0x39, 0x25, 0x34, 0xd, 0x25, 0x3c, 0x21, 0x28, 0x28, 0x31, 0x9, 0x1d, 0x34, 0xd, 0x30, 0x19, 0x25, 0x3c, 0xd, 0x38, 0x24, 0x1d, 0x21, 0x39, 0x19, 0x9, 0x20, 0x2c, 0xd, 0x9, 0x30, 0x21, 0x24, 0x38, 0x31, 0x24, 0x19, 0x20, 0x2c, 0x34, 0x28, 0x25, 0x21, 0x20, 0x9, 0x30, 0x19, 0x20, 0x24, 0x39, 0x21, 0x19, 0xd, 0x24, 0x3c, 0x31, 0x1d, 0x9, 0x25, 0x2c, 0x20, 0x34, 0x28, 0x2c, 0x28, 0x1d, 0x30, 0x3c, 0x30, 0x19, 0xd, 0xd, 0x9, 0x31, 0x25, 0x20, 0x9, 0x34, 0x21, 0x39, 0x38, 0x24, 0x38, 0x38, 0x9, 0x3c, 0x39, 0x1d, 0x3c, 0x19, 0x25, 0x1d, 0x38, 0xd, 0x24, 0xd, 0x31, 0x19, 0x2c, 0x1d, 0x25, 0x34, 0xd, 0x2c, 0x39, 0x19, 0x30, 0x31, 0x28, 0x1d, 0x34, 0x3c, 0x1d, 0x21, 0x20, 0x30, 0x28, 0x21, 0x9, 0x24, 0x20, 0x19, 0x38, 0x20]
def r2sG : List Nat := [0x3d, 0x35, 0x29, 0x2d, 0x3d, 0x2d, 0x35, 0x2d, 0x35, 0x3d, 0x29, 0x29, 0x8, 0x11, 0x1, 0x15, 0x14, 0xc, 0x10, 0x18, 0x5, 0x1c, 0x5, 0x18, 0x4, 0x1c, 0x1, 0x29, 0x11, 0x8, 0x0, 0xc, 0x3d, 0x2d, 0x35, 0x35, 0x2d, 0x3d, 0x3d, 0x35, 0x3d, 0x29, 0x3d, 0x3d, 0x2d, 0x3d, 0x2d, 0x4, 0x5, 0x11, 0x29, 0x8, 0x14, 0x35, 0x11, 0x1c, 0x15, 0x5, 0x2d, 0x15, 0x35, 0x18, 0x29, 0x1c, 0x10, 0x1c, 0xc, 0x29, 0x18, 0x2d, 0x18, 0x35, 0x14, 0x15, 0x1c, 0x29, 0xc, 0x29, 0x15, 0x1, 0x11, 0x15, 0x5, 0x2d, 0x29, 0xc, 0x1c, 0x8, 0x0, 0x18, 0x11, 0xc, 0x14, 0x1, 0x1, 0x11, 0x10, 0x8, 0x0, 0x4, 0x10, 0x10, 0x8, 0x5, 0x4, 0x4, 0x1, 0x4, 0x18, 0x8, 0x0, 0x1, 0x0, 0x18, 0x10, 0xc, 0x14, 0x0, 0x35, 0x3d, 0x3d, 0x3d, 0x3d, 0x3d, 0x2d, 0x2d, 0x35, 0x11]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x90909000000, 0xd0d0d000000, 0x191919000000]
def goalM : Nat := goal_417 &&& dom_417
def NN : Nat → Nat
  | 3 => 2
  | 4 => 43
  | 5 => 162
  | 6 => 209
  | 7 => 87
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc527f04da2296f88
  | 4, 0 => 0xfe7a7ab6f951a9fbf8294168f7155ec6ecc35441eb9ad047e78ae463e394369bdc418e08cec4196bbdb15341bc37d0beb2e91a58af2e901fab7ce7f1aa2d4942a134713c9ff130639c36a62a9448e2638e3f84728d273530887e672c8550b78882821ccb7852e7b677b46d3b7738c6706fa2725c64591c0163b279826383424e596c0a4e574748ac3ffe32fb316efd8819bd322315b6c38b12aba5a30cc7f6a10c31546a0717718106d88e29
  | 5, 0 => 0x5c7a6e4a5be69dee5b8a38c45b4d99c3591bd53c58837dd15564ddd4544ec95552142c2a511e58a0508b58594ed6d57349b7aef547ae042047a620d0479d6ea74623eb4743e35dd542ba2dc9411ffbbf40cc3f69406d8eb13eeb6d8e39f0d417391e9fee38dfbc96376d64a336978af03689d32835bef6db356ab6693503541534a584b22e9fdce62c59b7302b58d868241c09a02391e93322f3b94221e6119421c33d7621ba8b4d1fd40dab1f9c18561da1feb41cf590e91ae95c0f1ac765fc140a215d13ab70a5138c9cee118fc0f3106770950f516c150ec2a1580e48bc750dd523300cdc23b60a0af7b707afc84006c5482e05f2914f0141eb6600643565
  | 5, 1 => 0xc0e2fcfcc06c4fdac0646c8abeaf18e9bb6af0e7b9de4779b9734852b914979ab8889feab82e3bdeb7b066aeb780479db4027881b2af1fd1b117c635afe1ea09af55d6aaadc19fcfab920fc4ab76e883ab5dbde6a947dd2aa8769bf8a87306f2a6884eeda5bbbaaaa4b87cb9a22b1055a10a8e8c9fd0825d9a81893098d1753996ec5dcd96b1667d96604a6e95b9a7ef958a70bb9516d77693a24e7e8ef17c868e3c874788afa413880fb7cf84b815ae83b97c8883b2d55d8293b89e7f2b92e27eb0dd097c46cc7b77f70f8471617b0170baeb686ede87e36dbf6b246b7b67c66b6ba76b68d7146f64ec1c4863aaa14d622cd4755ed532545e42320d5d40fb79
  | 5, 2 => 0xfffb4589ffcfba25fb3345eef9e4aa42f9396a75f5051835f2ad5bb1efaf9a32ee273e03ed035b94ec2dd08ee9ce0ddbe96e88bbe8a6fd41e659c006e05d8982dc68ed07d9ecd6cbd76604c4d5c4cd63d538ba04d492fa6ed0f9633bcd659f8dcc65f29dcc492488cb8089dfc9dca45ac949a413c80df3afc7af42f7c5279dd4c334bb9bc172c3a1
  | 6, 0 => 0x488de51b47ce016f45cfd489457123d1427e6924423fd15e41fb39e33e5686283e2b4c813dde06cc3cfd0d223bdeeb7e3bbb28f03a1727bb39c8fd2f37313ee4363f42fc3608cbf4358d79d73446d3fa341b4896317a178131567aaf30f142d22fc243d42a12082029399417286c56f8252fb56b24afebfc239fa0fb2310e1ff2249cecd21eb1e15214eea051fecf12f1e5595b21df6e4fa1cd5241e190db67d18af05c51860ee73170c80961605177514a917f314344461100a1e4d0f31fd0e0e38653c0ad83fe709844875097e8971053dbb59049cbf21042f24c6041496a103e5a2b90378cec803706fa7036e20e201b12dfe00b1810e00a023880094b2f9
  | 6, 1 => 0x9219f42d90c5fcbb9049607a8fd5c7358d6b40528d6763ad8cf2901b8c456d7a8ba663df8ab223ed889a57c68425085e82dd578e829286c681b541e48196b1b1816b264d815aa02180de03e07fb4669e7ea658667e8e93c67dfc07137aa2123c7a6f79b879b924cd7705bc3a73272a2c72e4caff700823f26f9bcea96ebd57ef6c024b196bb8f3146ae319616aa024d86a8a39b2698d4733694ee28660a545a15eab7dbb5ea560e25e69910c5c4d967a5bd66d7f5bc3759e5b77bcc757395e0957339f0556d4262c54f323d8538881de51588158512336764e0c9bea4e015ec54df0013f4bdd485f4bb393c64b4a48184ab3e80d49c14dcd498284554923d39d
  | 6, 2 => 0xe6ecc04de4c096d3e3a1651be38f4ac0e26fdf02e20d2e40deb9dbc7de15da72dd993e31dd25a4ecdcc22a69db1c7941dac86283dab74164da148030d5ea357dd494b939d4360881d1d7b0cad1030213cd51d13bcd1188cfccb2d817cbb11ca7c8248f4cc6cae7a4c45599f1c240d00fc1e21f57c08cd690ba1ecb73b9fb368eb96e08a8b7fe63ceb6df470fb4e57f29b351484eb34e23acb2d57375b1cdb218adf52358adeb1307aa02ac0ea8930734a72ea575a61cada5a59749f8a5389940a50679d9a4893bc0a4773defa416d864a3e6b5999fd0cde19e8846b69c5decb598c55f949868fda1977663619673b154959b1d3f957eb2039520014b939064f8
  | 6, 3 => 0xfff7638afecd08a2fb50d280fa18ebdbf872b258f74cdf80f7130dc2f52e8b6df3fc9f94f32ad323f2faa75af1e1d91ef1462474f07636eded70626bec791f78ebe575e6
  | 7, 0 => 0xc771c7d6c13e1e8cbefdb25eb9baee22b8651bf4b2f1e6d7aeea3562a7305970a3e75d1aa3868a3da1ed9534a05639b79ff788ff9ed5c8239282389a9240af4b9132a1138cd8e3ec8b84ec7a8b7f2d76857113ac856ec4e7822817567dce12c67d6f620e7d5176857c198fe07a73565d794d83857276daf26e62b62c6e148ba06de619eb66c13ad865a20920640dd2455cb7e56957eb2f6c56955d3e5636ac864d4c88cf48cb8ba9487fd2d24441741443e2c35c437d8b7f3be43ee637bbfe18362be9a834d6177a327939dc2fa6a07b2b5e9c3320c4ade91e5e90ba16bb6d7314c1a58d0f6807b20ef334200afefb0509001826086f3c1905b71bd003b5e5e9
  | 7, 1 => 0xfffcab18fc701dbdf68c5e80f62dadc8f0bdfbf4edb99719eda83993ed4766b6eca0c8dde72101e6e236a178e0a604e7de4e3a7fd8d4ca31d0a97b26ccb48c12cbc1f1d2cabf3fc5c9ca4074c96b8fbcc9696d97c890f98ec7d0788e
  | 8, 0 => 0xe335c3d3c57e2f84b9bca21db673a5c7b479dde18cff9f0a788d0285782e51cd6a7778196921a5eb52aa1f2b433ec29130ead967
  | 9, 0 => 0x653667d8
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
  | 3, 0 => 0x21be2a70ca833
  | 4, 0 => 0x86e4a1248680a8b4868090b486ad005472a9002486f959448664586472e14134546cd0247a910824868d09e48701594486f5193472aca0248680b8b472b10024
  | 4, 1 => 0x86e4c8645874d0247868c02486f95a04366890247a8d082486b0e9a486f0d18486aca0b4869109e472a108c486ad003486f5213486e4a94472a109a480ad0024
  | 4, 2 => 0x86e551445680582486e581448704b8548ae559f486a900b47280a824345840247280902486e8c8647268b024
  | 5, 0 => 0x869098c10ae921318095c2e422012c37ae5092586e56a10cae1513100961b970a10ac172849025708490b0eb0de384e855ca3423012b842482025010dea4428e152116095e25423012ab426c6025
  | 5, 1 => 0x86e142110b0deab422d5e24423012c15684582586f5d2124b0de38584d61ba5a8432bb7084902572a909a04ae5c2842095e384e8412b858843825870552116a9109c180961b9264862b866910825
  | 5, 2 => 0x86f109218b161b9568155a1181c12c374e55205864c90c10ae8992180961b8568452b85484d825870509716b05cac420961a124305ab95484602578e161304af1cb858855cb8484c12c354846075
  | 5, 3 => 0x548460804b0de2c426955a1182c3ab8484c4025788490c04b0dc32508555a1181012ba4e8460257284b8c04b0dcaa4219404372a9023a72ad0025427090c04b0d52118115521342012b850844025
  | 5, 4 => 0x708490b04ae15210e095097182012ba5684302586f162118af162134095ca4426812b864a108258684d9218b0dcab405161a1242c32c374a9086572e099204ae55a10c0940395680124356843865
  | 5, 5 => 0x870559316ae1a24420961c142485ac382ad085582e552104ae1521161d5221342012b854842025010dea3428e15a112095c13242012ab4220302586e1a2442af162118095ca4423012b864909825
  | 5, 6 => 0x728490c04b0d092181d61b9568012c35a84586586f5d2a42ae162116095221182012c370b109d57ae55a104b0d5a1402d61bc7084c2c372a898c586e9c2642b1e1b956815ca1344812c37ae55215
  | 5, 7 => 0x5e8460804b0d0921811509a242012c3548460b570b109d04b0dd39404961bd568442bd74ad082586f1c2842b0dfb956815e38426012b24884d02574e132104ae109b240961b95680fab9564c6025
  | 5, 8 => 0x86e109110aac98c100950921820128086e501545484e0c04b0de2a423155a1182c12c35c84608578e142104b0dca12419404372809243544c608574a898c04b0dd3940555cb868ad0a8072e14214
  | 5, 9 => 0x86f5d2942aad08b0c09404372aca2384248382586a909b18ae19a5420961b9484c62c374a108c586a908b0cb0dd3956515cb8544c12c37ae54a15010d5a0168f1521180961ba424832b958846025
  | 5, 10 => 0x1d28423012ac42304025
  | 6, 0 => 0xe5c2c420961ba7084910600e10921009624374e1092678e9c2a42099c2b422c402686e5c244209a1b8568440068709c315685a1b970ad08668f0dd2124319d3842481016010de38548540385684582500e19244209404370b90885
  | 6, 1 => 0x86e55a118219d3956846026010dd38508561b970d5092686e192124219d3864849026890dc212421a1b86a91088674e1aa44209804382ad08b570ad0880401a1ba70ad086600f1c2a420961ba72a908c686e9c2b423da1ba42486026
  | 6, 2 => 0x86e5c3756859d3868ad082600f1c254209403a70a1082500e1621100961b86abd088600e55a1180961b970849026010d5a1181d61b84884402686e1ab14885a1bc568460268f0dcb842499d3858844026010dcaa423161ba70d15a16
  | 6, 3 => 0x74e192c42099d2b4230402686e1aa124219d386a84902686e17a11009a3c370ad08b686e9c2442018039708d082586e95a11805a1ba709108e686e1aab422d804374e55a0586e5c2b4485a1ba5484608686e962118099e3864ad0826
  | 6, 4 => 0x890dd2b4231a1b84248402674e12210401a1ba70a9121678e19ab42099d2b4230101686e9c375485a1b85684582686e19244209804372ad086586f1c355685800086e55a048ee9c212409a1b9708490b6010d5211821403a54846025
  | 6, 5 => 0x86e5c3154858043708490b500e5c2a420961ba708490e6890d5a118219cb856844026010dc2a421d403c7091082578e1aab4209a34374e10926010dd2b421961ba708490b686e5c2a42219d386ead082674e5c2a4209802b42304025
  | 6, 6 => 0x86e162110099d385484402682e9cab4209a1b970c9521686e55a11809a1ba70c5521678e9c212409a1b970d51a16010de3842495cb862ad082600e15a10e0961c174e552168f0dcab42319d386ab10826010dca4423161ba70849006
  | 6, 7 => 0x86e9c2a42418038548440250105cab420940385684587572e192b4209803c7084902586e9ca124319d3862ad082686e5c234209a3c374a908c600e9c27420961bd74e55a1686f1c254209804382e5521574e10920401a1ba70a10826
  | 6, 8 => 0x10de38588561ab4230402686e9c2b4235a24370a9088600edc2b42095d385684802686e15a116198043728490c570ad0880405a3ba5684602686e55a1182da1ba5484602686f1d38588580434884608500e9221180940437ae55a15
  | 6, 9 => 0x10d5a1182d403c70b1082500e5c2442095cb86aad082686e1aab421d9c325684402686e90921821a2385684402686f1c24420980435e84608586e95a1182d9e3a70b1082686e5c35548580437ae95a1586e192a42219d3864a90826
  | 6, 10 => 0x86e5c2124219d39708490268f0e0b95685a1b970a908b686e1b2b4221a1b86aa9088674e1aaa42099e3a56846026010de2b423161ba70dd092686e15a10e0980434248608500e9092180961ba5684700674e19ab4209a1ba70d95a16
  | 6, 11 => 0x10d5a1161961b970c5092600e5c21240961ba70a908b686e9221180980437084907572e15a11609a1b8548440268705cab4209a1b85684587600e12211009403c5684602570d55a11009a1bc7084902686e5c2b4239a1ba709d0826
  | 6, 12 => 0x74e5c2c4209804382e5092574e10921009a1b970c9092686e9c3142498043728d08c500e17a11009634370ad088686e5c354885804370a908b586e9c2a42399d385684582686e9c2124059e3970ad082600e9621180961c174e50926
  | 6, 13 => 0x21b856847086
  | 7, 0 => 0x21ba5484628086e95a11821804374e1aa124d0e13a70d55a1700021b9708d0a8000e9c2c4209400086e55a118a021ba7091082686e9c355684138000f1c2b4209404374e55a118c021ba70c909268f0dd386aad0bc686e9c325685c04374e1aa442c01d3856841006
  | 7, 1 => 0x10e0ba72ad0b0086e5c315685800072e15a104a0004370ad0875010de3856841300010dcb85485404372e15a110c01d3970ad082686f1d385684138086e9c375685804374e5c2a42c00043568460850001d2b4230128086e9c212409a1ba70d55a11ce023c374e10926
  | 7, 2 => 0x10dd2b4230130086e9c2b4241800070ad08804a0224374e15a16011e1ba5684630074e15a10405800086e922118a0004370a908850001d3854841280010e0b95685403a70ad08804c021b970c95a16010dd3862ad0b0086e9c2b4205804374e152110c021ba70b10826
  | 7, 3 => 0xe9c355684130086e9cb84249804786e9c2a42c021ba70d5521686e9c355684438086e5c2b4209800086e909218a023c372e15a1600021b970910ac374e5c2b4209c04372e1aab42c021b864ad088600e9c3256841300890dc2b4221a1ba72e1aab42e021ba70c95216
  | 7, 4 => 0x86e9c325684138086e9c2b4239804374e109210c0004370bd0885011a1ba70ad0b0086e9c2b422d804370ad08804c0004372e10925011dd385684130086e5c2b422d804374e152104c00043709108850001d38488412c374e15a11009e1ba70d58ab42e021b86aad0886
  | 7, 5 => 0x78e9c2b4209800086f1c2b42a00043708490850001d384248128086e9c2b4201800086e15a116a0004370c92215
  | 8, 0 => 0x4374e1092586e9c2b4209a3c374e15a16010dd38488561ba70d55a1686e9c325685804370ad088500e9c2b4209404374e1521586e9c2b4221804372e15a1586e9cb85685804374ad08c5
  | 9, 0 => 0x4374e15a15
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcccccc0000000003300333333333300cc00cc00cccccc0330033003300330000cccccccccccc0003333333300000000cccccc00cccc0003333000033330000cccc000000000003300330033000000888888888888000222200002222000088008800880000000003333333300000000cccc0000000000033003300
  | 1 => 0x8888880000000002222002200220022888800008888888a222000022220000888800000000000220022002200220080808880888088820202020222222228080808080808082020202000000000808080008000800111111331133113344444444444444443030303030303030c0c0000cccccccc033333300333333
  | 2 => 0xc0c0ccccc0c0cccf030333300000000c0c0ccc0ccc0ccc3030303033333333c0c0c0c0c0c0c0c3030303000000000c0c000c000c000c3030000033333333c0c00000cccc0003030000033303300c0c00000c0c0c0c3030000030300000c0c0000000000003000000000000000888888888888888a222220022002200
  | 3 => 0xcccc8800cccc8803333113311331133cccc00cc00cc00cf333000033333333cccc0000cccccc03333000033330000cccc000000000003300330033003300cc00cc00cc000003300330000003300cc00cc0000000003300000033333333cc000000cc00cc03300000033000000cc00000000000003131313331333133
  | 4 => 0xcccccccccccc0003333333333000000cccccccc88008803333333300003333cccccccc00000003333330033330000cccccc00cc00cc03333303030303030
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9be5cb544026e15fca5afedcc5153d6abef6e7bee927ff637bdfebdf775fe5e79ee4c71e4127fd436b5beadf655765e69ae4c3144026e1434a5aeadc45152562bf732deee925de3df3ddf79bf75addadbb7329e4e824c23dd2dcf798d7189d29bf732deee925de3df3ddf79bf75addad9f610d4e4125dc1de359f69be5525dac9b6109444024c01dc258f698c5101d2825132ceaa9011e3cb1851503b24ad88d263225aae9055e2071c5610b365ac5a50620050a41055c006141600b245245a4241224aaa9011e2031850103324ac085241224aaa9011e2031850103324ac085201220a0a80002201084010012088001241224aaa9011e2031850103324ac085
  | 1 => 0x901004082000082000400800201202209110440c6000486060480c1025322412b4baad093e2039a501433a4ae0972012b0b0ac08222018a401401a08a01300009010040820000820004008002012241234aaad091e2031a501033a4ac095241225aae9015e2071852103325ac1a5241225aae9015e2071852103325ac1a50012058ac8004c2051002001025281a1000001004000400040002000001001200012048a88000c201100000102428081dbed4b4552f6c1dfc65afebcc5b51f68d9cd4a4512f281df861a9eb4c1a51a48f7e1f03125ddb35528efd36e7c8c7c166492f4bbadd93f6039a701673acee0979fe5cf5e4127fd5feb5bfedfe5577dee
  | 2 => 0x9f7f0fcedb27dcbff759fe9be773dfed9b6d0b445226c09fc658fe98c5311f682d1f2feefb235ebef7953d93b37bdbed2c1e2feefb235eaaf7952d93b37bc3ed081e0fceda224caad7102c91837383e9080c0b445222408ac6102c9081310368080c0304522240824610289001310360241e26aabb031ea235850903326bc2c5201e22a0ba0202a21484090012298241241e26aabb031ea235850903326bc2c5001e068a9a020ca215000801026382c1001e02809a0200a21400080002218241000c0200120200820400080000210240000800001200008004000000002002002632b5baed0d7e2079e5614b3e5ae5b72412b4baad093e2039a501433a4ae097
  | 3 => 0x649ef6bbbfdb3fe23da709673aefe2d7dbeddb5556fee1dfce7afefccdb53f7adaecd31556fee1c34e7aeafc4db52772649ef6bbbfdb3fe23da709673aefe2d7649ef6bbbfdb3fe23da709673aefe2d7609ef2b1beda23e21ca609641aada253408cd21116da21c20c22086408a52252651b3cebbfd91ebcb5a51523baeada9d611b38e1bed802bc94a415209aa89a1945091c4b17d91c9ca5211423a8e25a9c4109184116d8009c8420142088a01a18641a34abbfd91ea035a501233aeac295641a34abbfd91ea035a501233aeac295601a30a1bed802a014a401201aa882114008100116d800800420002008a00210dbff4fcfdaf6cdffd75afebdc7f79fe9
  | 4 => 0xfbfffbf5fefee3ffdefefffcdfbdbf7bfbfffbf5fefee3ffdefefffcdfbdbf7bffffffffffffffffffffffffffffffffdfeddf5f57fffddfef7bfeffedf77ffedbeddb5556fee1dfce7afefccdb53f7a619ffaf1beda23fe9ca61d649aadba5b659ffefbbfdb3ffebda71d67baeffadf489edfdfdefa6deadf322cf58bf7a3fb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x70400000001828a85424529e08000deec07fffffffe7d7d7bbfb808cf7fff142c07deffffda7d3851b7b808cf557f142c075cfbdf507c3811b73808c5555e142b03fffffffffff7fefdfd212fffffcacb0161031965b6f7bedd652121aadacac302bffce6bfcbc7ee68dd212effa5cac3029efce69bcb82c460dd212ed525cac30000000001828284404521208000cac300a30420af83c7ee48c5212aaaa1cacb0008480e41fea284f4752121c50ecac30008480601ca828460552120c504cac30000000001828284404521208000cac803fffffffe7d757abdb8000f7fff0008016103196434753a9d2000012ada000000a30420ae01456a0880000a2aa1000
  | 1 => 0x7fc00000001828a854247fff08000fffcfc08480e407c2801b632ded1450e353cfc08480e407c2801b632ded1450e353cfc000008403428019622ded1000a3534fc000000000008010202ded000003533f8000000018282844047f7308000ebd7fc00080001e6aa85f257fff08508fffffc08480e40fc2a01f637dff1450e3fb7fc00080000e42a01f217dff005083fb7fc00000000800a014207dff000003fb7fc00000000800a014207dff000003fb803fffffffe7d757abdb8000f7fff000003f7b7f1be01557a0988000e3af10008027f477e791a859604e02007c8c7c04803fffffffe7d757abdb8000f7fff000f07deffffdbffbad5f7fd29efd57fdee
  | 2 => 0x7ff9efce79feffaedfbdffffef73dfff7fc00000001828a854247fff08000fff7fda3bca1afe7ffeffbdffffabfb9fffffffffffffefd7f7bffbfdfff7fff3fb7fd80b88186e57a69fb1fdff837383fb7fc00000000800a014207dff000003fb4fd00b88100643801b31aded01518353cfffffffffe7d7d7bbfbadedf7fff353cfd61031964347d3b9f22ded12ada3534fda30421ae257d6b9b82deda2ab93534fd80b88186657869bb1aded837383534fd000001042478299b02ded022183534fc000000000008010202ded000003530f8000000000000000002d6100000211ffc08480e41feaa85f677fff1c50efff7fc00000001828a854247fff08000fff
  | 3 => 0xffd61031965b6ffbfdf67fff1aadafffcfffffffffe7d7d7bbfbadedf7fff353cff5cfbdf507c3811b73aded5555e353cfffffffffe7d7d7bbfbadedf7fff353cfde30739ee357d7b9fa2dedb2afb353cfd61031964347d3b9f22ded12ada3534fc000000000008010202ded000003533f8a30420af83c7ee48c7f73aaaa1ebd3f82100002582c7ae4847f730aa80ebd3f88204208b8382c440c7f73a8021ebd3f8000000018282844047f7308000ebd8fbfffffffe7d757abdbad61f7fff2110f8a30420ae01456a0882d61a2aa12110f82100002400452a0802d6102a802110f8000000000000000002d6100000211ffffffffffefd7f7bffbfdfff7fff3fb
  | 4 => 0xffd61031965b6ffbfdf67fff1aadafff7fc2100002582cfaf4a47fff0aa80fff7fc00000001828a854247fff08000fff7fe9efce69bcb8ac562dffffed525fff7fc00000001828a854247fff08000fffffd61031965b6ffbfdf67fff1aadafff7fca30420af83cfef4ac7fffaaaa1fff7fd80b88186e57a69fb1fdff837383fb
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x408000000018418000000c2080000006103000000308100000018404000000c2000000002100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x708300000038414000001c208000000e103000000708100000038404000001c200000000c1000000005083000000284140000014208000000a10300000050810000002840400000142000000008105
  | 2 => 0x46081800002304080000118202000008c1000000028080800001304180000098208000004c1030000026081000001304040000098200000004810400000240818000012040800000902000000012101
  | 3 => 0xc05101000060288040003010400000180220000004261000000212080000001a220200000d0101000004888080000240404000011a20c000008d104000004688180000234408000011a200000008c104
  | 4 => 0x14241000000a038808000501c402000280c20000014041000000a018810000500c40600028062000001401100000063408040003118406000188c2020000c0910080006038808000301c402000180c200
  | 5 => 0x1c241010000e1208000007018400000380a2040001c051018000e028800000701040a00038082000001c031020000e01880c000700c400000380220000018241000000a1408040005098402000284c200
  | 6 => 0x24261008001213080000090904040004848200000240710080012028804000901040a000440e2000002205100000102348180008118400000388c2030001c281008000e13080400070984000003848204
  | 7 => 0xa0071000004c0388100026018400001300a204000980410000048028810002401040000058d12010002c6810080016140804000b098402000488c20400024461018001223080800091184000004850201
  | 8 => 0x118051000008c020800004600c4080023006200001180110000055048804002a81c40200150d0201000a246101800512308080028918400001440e204000a205102000502348000028118408001408c200
  | 9 => 0x12207100000900388000046918400002340e2000011a061000008d0188000046804400002304c20400118261008008c1308000046090408002304820000118071020008c038808004601c400002300c200
  | 10 => 0x1a005102000d002880c0068014404003400a201001a00510000095340804004a824402002540e201001286890080094340804004a0a04020025012201001280710080091038810004881c406002440e202
  | 11 => 0x2282610080114038804008a0144020035490201001aa09100800d4244804006a0a04020035012201001a805100800d112080000688144000034050201001a026100800d012080800680904000034012201
  | 12 => 0xa81c461800540e028c002a0700c600150280e3000a8140318005091038c00284601c60014230063000a0a24618185051230c082828918600004548c2010022a0710080115028804008a11a402004508c201
  | 13 => 0xd1a005180868d0018c04344a9a06021a150d03010d0a06818086850038c0434280146021a130d03010d098461808684c048c04342601460218254d03010b118061800588c018c002c46004600161448c300
  | 14 => 0x2c81c091809640e028c04b06a82460258340123012c1a0051809548c038c0caa4601c600552300c3002a918011819548c008c00aa0501c608540488c3022a0244618006914130c0434680a06021a3404c301
  | 15 => 0x6a022051803500a038c01a805018600d4028063006a0140118026016340c052a2801c600950380c3004a81c041802540e018c012a07004600940440e3002c82c6818096412340c04b20901c602590480a301
  | 16 => 0x8c01c03180c548c018c022a0701460115038083008a80c4618136494048c05b2090a0602d90484c3016c82405180b6412018c05b0488a0602d8244123016c12203180b6055048c05a828814608d40488c300
  | 17 => 0xac9a005180d6412130c06b20901c60359038503018c11826180c6055038c06302611860318130123018c09807180c604c028c06300b1a0603180584c3018c01c68180c600e140c063007024603180380a301
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 62 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 10
  | 4 => 74
  | 5 => 554
  | 6 => 1549
  | 7 => 420
  | 8 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x33a4108f
  | 3, 0 => 0xee9a22e3cdaac8e9b417356a8083912f7986588e57c11e6b4f0e6dd232b390811fbba68c0fa3a42b
  | 4, 0 => 0xe47a302adf1da130d8950d62d20a158ad1ede77dd04e4453d0100c3acf730d1ec847252bc172c3a1c0baf958bf122b95bb541da3b4b71443b2d02a9fb28abf9caf7f6ffcab55f362a3a0b524a35152f0a11f4b75a004f9fb9f26beb098d3793398575ec991b3eedb90e8a2c68ed430e98ec2dbbb8e3c87478d78b14e89c84cd88875f02285c8c3ac7f27a62e7d6b2b366a790a8c64babeee63d344025cadfb325c823b8f598154a357ecc1df51c2d4f9505f0f4e4b4a48184a76a8644a3a1f0b4982f7c246896aae3bd981c436f6af15368b0dcd2d4fecc3290525a9287169d6282a15b7280f5ef623fec5201fbba68c1f99130f1a5802ce116926930808309f
  | 4, 1 => 0xfcecdd61f7b67375f7745ea6f51046aaf3e0a434f3090ffbec1a1afbe9608ed3e73c0897e61e63d7
  | 5, 0 => 0x20a7da3a202f069b1e626f3f1e5e90ba1da42cb11cf5f11c1c9740641b67bd401b0aa13c1aeb03151a5802ce1961cd3b1932932b181bc24d1815a50c17b02105178569b6177404a71734476116878b7214a917f314936886130556dc12c3e7d4121bd452118c7f3f106fe7640fed52fd0f6807b20eee279f0ed4cfd40e61368f0e38653c0dea681c0d6440de0d4c12110ca42e610bf2d3070b27f6ba0aeca6340aab469709e4a87709bd2af3099f566f095e7a3b087cbf1507aa71c80725c7200523d858051dbb17049f3ceb03bcb31f03b84fdb0224190002173aa701b12dfe017a3b8b011df62000f59dba00f3768900dfbe0700b1810e0079686a00790e2f
  | 5, 1 => 0x40850fd03f7a7bdb3ef6d5083ea9895f3e90ecf53e5686283e41b9833e0c170a3dfea5a73deae4e03caa0d693c75fd303c5f3c973adca8bd3a0f5f0c38fa06f037f97802374200b336c6c224368b0dcd362be9a83446d3fa341b489633cd4b7632ce361c3246c86131567aaf314f9dcd30553d562fd675472fc243d42ef40bce2df23d432de5e04f2d96e9e92cb6f1f62c7682612b93f2cf2b5e9c332b3a9cd52b06bbb22aa80afa29c0900e29b22374299b3335296752a2283812ad27177517265bf18925e7d2a124a81cff2491c56723fec5202299172922958fe2227224f32196f52f216f3289214eea052133b5da21235ea121068af220d5052220c4ade9
  | 5, 2 => 0x6386137f632a485963282128629e1fae61a2be9f616d5d2760a545a160989d9a608cf9f05f8682ca5f571b305e69910c5d07ef045d013e6d5c9893535bdf96765ac6d9ae5a168d6359a7e89b58e984c758dd0c4e57eb2f6c5763360c5605f38d55b958a1555aa7e9555126ac523beed051eebefd51c2d4f951a0417c515a8a7d51417f8d50e2ced550ce0230507ff54f5017cb6950128f124f3a38324f35862b4e4ab7c94dad5bac4d2282164cdbebb54c7d11b54c0236e04bdd485f4b6c05434a7ba6574a39eaa84923d39d46b5eb4a46affea646896aae444787c24441741443e2c35c4315480c42c4ddff42671ffe424f806241c6cdbb41a51444411c060a
  | 5, 3 => 0x7d6f620e7d5176857b8a262f7b7f36197a6f79b879dc41da79a8af46799e09c1783203c677ea87677705bc3a76adb1fe760e0f1975f5726c75b7ba1e75a26dd1759e7d1c7596c1b47554dc41751f78ac74f8bd8e7465471c744eaf1673ba8fcd73b9fac7734e684f730839d272c5ab4271e0cefd71dea7cc71c02bb9718616b471277caa70b2b8d6705360d66ff928626fa6aef16f9b27286f6691436e25b9a56c9af9da6c791dcc6c44e2006be7c1d56be16ebc6bb8f3146b048ed26a5b20016a083581694ee286691252d368fddd8268923c3a684a035865dd17c765a2092065782fa7653667d864c8377d64bc8346644579c9643969826411d2ba640dd245
  | 5, 4 => 0x9bd5972e9b571fdf9a94785a9a866478997f6736996be2c79966797a99369e7c98ed525597c36db597560778964ff33593cf41fa93cd1ac993aa31ce939064f89334874d929760dd9269ab00922285b090eecba490d3f0c690c5fcbb90599f17902b24e78fd5c7358eb5299f8e77200e8d6763ad8d1c296d8cc3d4968bcfddd48bc77b458b84ec7a8a1540268977c2b38968f6d98908f06988ab9eb7889a57c6885f35ea881762a188082fad8646524485ed01c584e7601c84d8b8f284d691c1844c36878350aef3827b76ad82281756821cc5f580ff81c3803c9d587f40c6307f3cf0687f2742877f2022537eefb16a7ed12aad7e0a3a8a7ddc06d17dce12c6
  | 5, 5 => 0xb774d70eb74db460b719addcb6df470fb64b128fb62c43d4b44e1673b418e931b32b3a3bb2d24354b2b263afb2a6b7f0b243bf4fb2076707b12ed49bb10711f5b09378b0b02df7e9afa6cefbaf4186d5aeea3562aea41109ae4db32eae41a8fbadeb1307ad8c624fad7e4e6dacb3c616ac6a609bac1692d2ac109fefac0eaf82ac0bafe3ab917891ab8c81d6ab1513ecaa3f0cc1a9dacb6fa9bb9ba8a92479a3a9138910a8756a20a816b968a7d07256a6c9fb30a65b8aa7a61cada5a602cef6a50679d9a4d294c4a48d0013a473e40ca3e75d1aa3e6b599a3230edca2b76d94a288daa7a1000bf4a03350469fda595f9f5c2c629d2b2e5f9c8786079bf0f273
  | 5, 6 => 0xd5249ac5d4532aced343eb26d32679e2d21cdee3d1ef1ac5d0d849e7d0a97b26d0012603cf4ba813ce02dae5cc549517cbc1de76cb911c65cb893c08cb806f6ecadaa7a0ca7eadf7ca68b7b9ca5e8d36c9ca4074c96b8fbcc8d75b3cc89c9dc9c842fa29c8248f4cc81ad06bc6f4ecd6c6e2ef4ec6da5f20c6843e96c66e1421c63329d0c620c878c5188951c50af41dc4a46714c49ef2f5c4621abfc448206bc3bb1d48c304673ec1e7f61bc0ca0a28c07ac0d6bfceeb92bf122b95bd4a0b48bd38ead2bce1f582bc74d775bc1c6398ba7d1e8fb9b22554b9affe23b96e08a8b953749cb9514d6bb935f004b93595c9b8915213b7fe63ceb7cff219b791a523
  | 5, 7 => 0xed81243aed3e184cecee0803ecd7d030ec791f78ec6d9decec2d1e90ec2b2258ec160d2aec1582b9eb26f80feafb6cabea44626ee9cc530de911ac90e8e240c7e81c84bae7da51e0e6ecc04de6df737be63f20aae5737990e4cda2e7e3da4799e3a1651be3649294e257bacfe242f8a3e236a178e22c0993e20d2e40e1f90a17e1d7f0c0e1869e69e13f7f68e116e3f1e0fac4dae0af5b2de08f2392df30b4fbdf187923deb9c86bde89065ade65d8aedde29735dd461ff2dcf50066db70d1a7db1c7941db12ba60db10932fdaedaa34da2bba23d9f61e0ed9dad943d98d9ae0d9813583d97e8385d97c5c54d965fe16d82f0e1ad82d11f1d6ee636cd58857be
  | 5, 8 => 0xfec032c4fe24f117fc701dbdfbda2abcfb407b47fb2fdc8efb23a798fa075f88fa01dca0f9a6f05af8fae912f8605d87f759eb94f73d6a29f7130dc2f6e86337f6ddd05cf6c89ea4f68e0dcaf68c5e80f6452ea0f62dadc8f5912b94f58558a5f536aa3df52e8b6df523f388f4d60380f4c64f47f35a0b38f2faa75af2d4f0f7f2c227c5f2c00094f191214df0c4c92aeffcea72ee68bb9cee4a0171edfdb3c5edb99719eda83993
  | 6, 0 => 0xa047f6109ffd8aa09fda6f409b090d7099f566f08fadac108f6f62a08f591d9087f671607f56e6d07b7aa7207b4043c07b25acc0758f9ba0737eca606d6f57c06cbba9106a6deef06a33364067844c406686d54065d338f065a593b063aa93605e3f4b2054e41850544f1ac05282ac10523d858050144db04e53d5104868c99047c1ab204754cd3044cb474041d69fa03fc830603fa344103f8aafa03ef1f7e03b5e5e9036938310359670002723e830270504a026e291901d16ff601d0b2c601c6c19b01bf55400195e53b0165ceae0163b66201554ccd0137348301231323011e0abe00bf5a0600b386b000945a77005b5bd0003c74c700178f1d000d6ce7
  | 6, 1 => 0x154ab5a7150afe9114f5ab3114f4da8514bc695b14ae738a1496fa7914829445147ffd38146fa5f814627282145db8a31398097e136407941354bd14135345c5130556dc12d494cb12ba96b612b81e8f12b473af126307981252a742122c268711c1c2d511b80207117bad6f10f9ab4f10cc1ea50fbe106d0f73d1ac0f6807b20f1dad390ee927b80ed4e4720ecb53810ea9e4e30e96e5240e7748940e5c26f20e5217930e4b342b0e2d19890ddd1b2d0dce68d10dccc3f40daff0450da179f60d7581530d5e7a580d46a34a0d4454850d2907280d16d09b0c5825150c009d6f0bf99ed20bd083430b6453460b30fa0c0aac42bc0aa7edb00a105bd40a0a9cd0
  | 6, 2 => 0x2003d96f1ff034571fc2c75b1f815d2a1f271df01f14278f1ee1a9111e82f8591e237cd41e21c9411df1ca011de16b171dbce6a31da15eed1d61377d1d2dcf381cff2fc11ca87acc1c9b3a831c822d351c765fc01c5ecb451c4f4e3d1c3c89cb1c0d58c21bf33f991bf2c4b61bf09d851b377f0f1b0d370e1aedf65a1add148e1aabee311a9d56d11a92b79a1a803ae81a4dc2cd1a163ee919d8845c19bf080119b0788619a34834199ec8e419708a281934079d190830b118e6a1e818e2ed4118d35e86182837d1181c41ab181a09cd17bb591517b02105178d8d8816e05cf016bb6d7316a3494016449888162990ae1610b7f515d926a11582ce4b15538b3d
  | 6, 3 => 0x2bc3c5252ba701172b95a3912b7ed27e2b5e9c332b5aa35d2b15e5c52b142d152ac3df662ab4ee9b2a678bf42a15a4f929ea8f2129e867f029d4cf5d29d0e716296ca59d295e40192956ff072908a1ea2886a82b28656f4e27cd189d27b4535027546866273830272737551226f8ea2226d97f6f26b1ad0626221d3d260f503425c2da6225bbc8ca25ac5da425a317f42573de5a2544673c2542da41251d762b251240ee24f4afb524739764243954ef24173ced231235b122e08da222b46f1f22958fe22272cc742243f0c621b2e97f214a018821235ea120c4ade920ba5c932079048e2076b0c92056e73a204bb35a2038add720240b762021a2ef2020f11d
  | 6, 4 => 0x35cef58e35bf879f35ac59143595fb2635508e9f351fe96e34f636dc34d6177a34afc3d634ae36db3479c87e344f8623341b17c6340f69b73405412033ad81e733783d9c33439d4f331f519b3301974532f9b3f532ec5ef232e6ec743279471f3275ac6731e342d631dc822c31a06861317dd174317d5631315fe5eb31537a723133177030ead96730dcf2fd302da79a3025b92d2ffaca7a2fb0e59b2f9ed8a72f8b786e2f6f36092f6e49b52f49da462f2d535d2f2b2c2c2f27ce772eeb298e2eeb13f22e66939f2e612e902e176ad92e0521032dd851c72d96e7962d8d25db2d79a10f2d75a4bc2cf03fd02cb132f22c5d0d822c4016e92c00dc7b2be16631
  | 6, 5 => 0x4262bdf4425f518b422d5f4b42162cfe41d622f341d5c2c041d08c5e41c5125e41b7c93d41907dc0411a626940f1f83f408ed18b40803a2b407933a240218973401583394007cd9f40003edd3fc98de63fa4912b3f9d85133f935be03f75b7e03f2525a43f1c42353ef6d5083eb641e03e6097633e5791283e41ff123deae4e03dbbc95b3d8921b83d009e5e3cf3d4a13cebaf9c3ca1eda63c75048f3c64e1a83c5ec4613c4ee8fc3c03b1ee3bc7c9233bbb28f03ba3b2c03aeee0c43aecb9933a5d87bb3a2e0d2f39c39dbf397a9ed938d3a4503868db9b38465d7c3845eaf237e73a3a374200b33713a8f536bfc50036b42049363686bc360fab1235d87797
  | 6, 6 => 0x4d1de78d4d1a386c4d0dd1664cc7e5404cbb87b44cba55dc4cb252634c9490604c9088254c5f313b4c13bccb4b417bb24b3ffb6c4b3cd6284b2786cc4b1629464b1298c54ae8de084a5ba75d4a4d612c4a45edef49b4329d49811113494aaf1f4920d360491aab4e4913ae2a4900705e48cc845748cb8ba94855afce4826d42047f8849f47f6ff1647ee20d147e4e6e347c82368479f329a4711700646d341fc46d186b2469bb264469a96f3469189cd465be7e8465831f24627c7ec45fd373045e6bcc945d317b145abba4a45a50b4d457466f94501f51444f70ae944ac77ed44985a3143bf601d43b90801437db265437d8b7f433ec291426cf3df4265108f
  | 6, 7 => 0x56d7ad1456bfd65756b74a1256b603a05661259f566096fd5636ac865605f38d5600ad0f55ddadd455b5ec385593c8f5555adf87555219635521b2b054f368ab54c0dd0954a275ab548a1bb054515b0b53fa4e3353f9731e539b9d7b538881de53710bae5327d36552eb35f452d3232a52aa1f2b52a30c9d5294cf635290249c52747272526afa5f520044c651a6a87f516d47b15147f7c751417f8d51411f5a5139e907512a0c3e50fd728950e2ced550c0dddd50b24bf65087b5f450717a81502f6d8e501e10084fb62f604f6cee844f50e2f04f4757744f34ea804ecd458b4ebfb3184ea829a04e638dae4e47719d4dad5bac4d8462ed4d5571b04d4b5b83
  | 6, 8 => 0x61e92f5061bf84a1619e0c4a6186961a616d5d27613f5b926127e56260c210d2605534936030720f60247282601c594f6005bb5b5fea92455fc1d4295fb7b7fe5f5d82335f3e9b105f3174415ee5f4325eb217e75e9edfa05e62866d5e3f78b55e107d855dfdb1e55df520da5dc2f7b25d5391525d1c9f075d1039fd5cd9a9d95cd1aec05cb7e5695c9703a35c4bfab85c3541975c23e4115c2226565bf100965ba6f3fb5b8842f35b3dbe705b3371f95afde6b05ad4c1415acfe0485ac7812f5a712f9059f8025659e385ec59de0d70590234f558d2eeb958cdb94958a3843d588d557b57f5cc8057d2e8d857cef0d65795e1da5760398b57365dcc5715faca
  | 6, 9 => 0x6afbbde26aebc83b6aacdc066a8bca1b6a7778196a0de4bf69dcfde069d20aec69cd9db469c4b5e869893d246970f286694c06316921ca906921a5eb6917d6a268f4982468ecdfaa68dddb8568d7de0368d0b5ca68923c3a687b9485685af8f36852c97c680a3f5a67e83eaf67b36fb8679a5fa06754bf006733acbd66c13ad866acb1556685bbcb66482b506623ca1d661c732a65b41c1265ac714065a20920659af69265869970653667d8650808fe64ff258f64f29d7264a9584664a074d764953e2e648c8d7364307b5c64219bd8640dd24563ee41f763d839546394763f62fe02b962f8a4c8629ed7bf62943aff62676fd661fe419461f8f5aa61eda7bc
  | 6, 10 => 0x74b91d227476587b742b0d87741953a673f1ad0e73186ed672f517d072e27c3a72aac89a729535bd7276daf2724c17e27236850571f57a4d71ddde2771da6bf4715e81e971098f1170fb4fea70f8318b70f59bda709b12377028d1497028496d701729297007986c6fca20916fa8e7b46f501e046f496b4e6f32d3866f2f5a526f24dc006ef691846ea936556e97e0cc6e62b62c6e401e746e148ba06dde21ee6dc68e806da206c36d8a2f5d6d3a20996d16f0056cefec4b6ce8631d6cd5f7656ca823cc6c8e35f76c55b9546c4506736c33a8ed6c0aab466be3f0286bbef5096babfa8e6b7d8ad86b7378616b43e6cd6b3e24ff6b2c38376b1250956b041d1e
  | 6, 11 => 0x7de3b2307dd8afda7dbf90957dbd3e257db1d4307db0465a7d79ff227d7596e47d6f620e7d5323787d33988d7d2438617c78653d7c68dc7b7c198fe07c07e8ec7bf992917bcc806d7afb8d177af0fa4d7a9dcf767a4c9b3f7a450fab79f2554079dc567879b6883e79ad3780797da5c0796172937952fa947952a631794ff283794d83857940154578f2e4c978d5dad778938b92788d0285788807b0782e51cd781e42a177b7eb3377a4d187778e64a77789e4f17784776877530eb97722710d771c20a776f45e0176d0234976c279cf76b11c4976549d66763e142676125c2c75f4f01875ddd673754ae82e753485ba751f78ac751c76797517cdda74cc0c6c
  | 6, 12 => 0x87a267fb87899f3b877eec53876d61f2875855198743b74386e9970386b7563486877d4186768f43865fba9b862a3add8613556985efc12085db4ee985cd759f85c6ac51856f5fb1856ec4e784cb83c084b7ea8c845e1d8384428b2a83a5db0c8394b027836dc3d683472a54833a845e82c2cb1b82a215e782415543822ede12821ae10181ffa18d81d02d5a819f63da81836f0a813cb4988120a1ca80fde0d480c1f11280aa648980a40589806a6a9b804bb3d17fe4d6787fe4d0a47fc015b57fac54017fa9b1527f8a064b7f652aa97ee31a227eb09ca37eadd9677e881a727e7574cd7e57215b7e51ebeb7e3baaff7e360ef47e329d9c7e295c8e7e033d66
  | 6, 13 => 0x917bfa179168923291565bbb913ef4bf9132a11390f7ab0390eecba490c7f3ac90c03db7906ead75904bd942902b24e7900ffcbd8fb4ee468f4058678effd2e18ed77b7e8eb399248ea3cb668e7375d98e54e86c8e4c076e8df3770c8dd472a88d9baa588d8cab6e8d7ea37a8d2e5ae98d289abf8d1690178d0a2eb68d028ec88cff9f0a8caf2d728ca41e328c0b6f238bdf43418bdc3b308bd709778b8b75878b7f2d768b30384a8adb12158aafd5288a9cbb7c8a864e9c8a5697e38a4a83bc8a047f3289d59b3189c778c689b06c4589a5ce7a898a6a5f88e7c8d988ddad3988cc8be688b826a5888a989f8865eb9487f7b1d987d23ab687cc12aa87ab0421
  | 6, 14 => 0x9cd7415b9ccd85269b8282949b5dd5899b3107d89b023c809aef9bce9acfac889ac2e6fa9aa2ee169a94785a9a0b35009a08c99899da46b1997cd7a49954581099492ab5992ee0ed991a153b9916c58d9913c5ee98c7ae59989f84939881131598679796983fa8e4978628fc977b18e996f3cb7e96c8c3be96c3b1b39681b8fb964510de95d8996a95717bae9546dccd952e5e94951ecf73951d16ff94d88861948c19af94829444947b58ff942d68f7942301ce93f5cac993d2113b93c4511693b4861a9399d95b9384ea1d93348c6d93263965930ae50192e1d45e92d48aa392b7ffaa92b58a0492711f25926193ee925d149e92599d18922c566e91d4c99d
  | 6, 15 => 0xa6e0c42ea6821376a65d3eb0a65b8aa7a6596376a640cec7a62ec527a62c7662a582f11ba51aadb7a4fe9ae9a4e5e5c5a499bb2ea4885da8a48210dfa4766edaa414a5e1a40c3fe8a3cfe341a3ad8f30a39329b4a38f731ea380ecf2a34f0d08a33478fca33459dfa2d5a927a2a7ad8ea280c252a24e5a3fa2434662a21c637aa1fb3c43a1c8067fa1b6a8f9a1af63c7a1984c11a150b30fa0335046a02f7e999fd5389a9fb735dc9f96cf8a9f9677639f84af8c9f7687e29f6d395c9f501d439ed5c8239e90fd119e81b9829e7fb66d9e77176b9e6aeb0a9e53c3f29e32ac8c9e28223f9e0f28009e0c3a529e0125fb9dd5e4239d4425759d0147ee9cea0014
  | 6, 16 => 0xb38c54a1b36186d4b35041d2b33b3fdbb2f2f20fb2f1e6d7b2ec58e9b2b5749db22d32f2b2130a28b20593acb1f0528eb17a02ceb11683a3b1131ba4b104a936b0f48936b0a7b53db0916bdcb07e8d23b045b8a8b042a86bb020638daef00c26aec93affaeae942bae9b09ffae961cacae3c5947adbad0efad969567ad785170ad6c8295ad0dd1ddacf55686ac8f62d2ac7169b1ac5a7676ac4c4205ac429df5ac3cdef1abd2a47aaba98fababa5382eab976e88ab94e0f5ab73f3c2ab4adef3ab3792d9aa9acde6aa522153aa4100ddaa3c1d2ea9fc2acaa9ea0b8da9e25025a89a3d87a89315b5a7d4248ca7a95faca79e2009a773ea75a76d42dda7677370
  | 6, 17 => 0xbe8ccaeabe758271be017946bdf1a7fbbde33854bd7fc1a3bcf414bfbcd6aed8bcaba718bc973fe5bc822cbebc77fe20bc726d83bc53be1ebc4cf660bbbb7cc4bba0ba91bb5ccc0cbb3ee083bad41c33ba9609feba6105e1ba5ee3daba4ec97aba284365b9f3bc1db9d8ae23b9c88df0b9bca21db9976974b95cab22b95528a5b938b8bcb9364e47b8f8fc61b8b932b2b8af73d1b8ad4ca0b8553a6cb832f718b8125873b800faedb7fe78c7b7b18610b785fd33b77792b4b76cdff7b7138df2b6dccf2db6bcd302b673a5c7b6476d72b5783e06b5591f1fb54b1034b53454dab51966a5b4db3eeab4b75902b4a11a22b4903606b479dde1b4565933b3f7a87b
  | 6, 18 => 0xc81ad06bc818a93ac817df95c80486b3c7f5c03fc7ee0aebc7ac3e4dc7962097c7678797c756fb03c70b422cc6e2ef4ec6c8df17c688ef9cc683a8bac66e1421c666d9eac6651da3c6482bc7c5fbf859c5dc3347c5b2b5ecc57e2f84c578a196c56cd4f4c53527fcc4fd7da1c4f51b06c4bd2509c471ecc3c40b0599c3b418e1c39f9f32c3767718c36239e3c33a9260c329edb9c30ff8d3c2d6a905c2cce36ec2ab46afc26e32b6c208fad9c1df1f1ac1bebc18c195b6dec1922cd2c17bc1f8c113eb32c0e51fdac0b53a7ac0866f22c04b067ac03efc31c0158154bf93799ebf918db6bf5fbafebf34cc5ebf2357dabf010a46becd5d57becbae42be977e4b
  | 6, 19 => 0xd2e9f590d2cb44ded2a1d1a6d2897cc3d272bcf1d26d0020d2544d0bd1f59c53d1a2af4bd177c44fd16b8d5fd11c768ad0e4bf6bd0db2249d0a11b47d077ab98d0556270cffc74dccfb09d99cfafadafcf7a16b3cf6a5778cf3a38e5cf2ddabecf1ee1a5cf012022cee0e6e0cee006cbce8eb474ce2d033ece1ef9fcce19bc3ace02dae5cdd6e1c5cdb77138cd9b9188cd8234e6cd56cdcfcd538213cd0c7999cd0a24b7cce6bf93ccbe1ec0cc94ec8ecc46cd98cc2f5768cbe0fe52cbc1f1d2cbc1de76cbb852facb75eddccb74a629cb531b1dcb4d2461cb142c5fcabf3fc5ca8ac174ca64f439ca136dafca064381c9b2c69bc9725678c920660fc8747b1a
  | 6, 20 => 0xde993758de92572bde902ffade4e3a7fde31b347de1621dbde0c3c24de00eed6ddf7b7e6dd6ddea3dd5389e8dd4fc351dd1c4259dcf6714cdcf11299dcbc6b65dc427896db4354c3db3c0279db3b2764dafc49ffdadd51c1dabf6638dab84225daa71918da9d9947da787876da254cc4d9f61e0ed9c0c90cd9813583d95d0798d9515938d91e2335d8d4ca31d8bf727dd88fec87d874b1a2d7a4d1fed78163b3d75d2b5ad70049fcd6d46918d6b94358d6b36c94d6ae519bd6ac02d6d6769ec6d65e08ffd65a23d8d5fa1723d5ce92fad520cc98d4d31d4fd4c21be0d4ad251fd493831ed44f85acd41db39ed3fc0a2ad3f406a9d3d56c47d3af9852d2fa22ff
  | 6, 21 => 0xe810d8e9e7a7b128e75dca3de7476fa1e72101e6e6d8fd63e682ff36e67c6acde650bdace62ddc39e5f86c53e5f4be78e5e71528e5e1df85e5c32ed3e5a43ab3e584970de54caa32e54c81b1e5342d00e4b9921ce46fae44e44d5f56e43b5a18e42d787ae42a233ce408cbe7e3c84515e38d1546e3409d6be335c3d3e2d22c93e2999d39e299419fe28d6eb0e28be96ee2651018e23ec048e23bf65ce236a178e1de198be1d7f0c0e1d4c718e18cc713e1851990e155094ce0f41222e0c0500ae0b4a7f7e0a604e7e07a1edbe0632a72e0622143e043e93be00b26bfdfe53883dfdd0702dfc74cfadf960709df6d0b99df2c192fdf21353bdf02a14cdf0259f7
  | 6, 22 => 0xf2372673f1a752f6f1a4d52cf1700eebf134c6eef1299d3cf11eb226f10c261df1024a4cf0e3f701f0c065e6f0bdfbf4f02586def0130612efd2380cef70a7e3ef4b3ab6ef12c7d7eefe61a3eed98601eeaaebd6ee9c222dedfdb3c5edfb8c94edfac2efedf21a4bedc77011edb99719ed9f030ded9cdbdced90bfbaed817e75ed81243aed7903f1ed723d8ded6c4b70ed1a5339ed1762c9ed04c123ecef207fecee2586ecd79f60ec9ffafaec7fa34dec718945ec49bd44ebeb0c8cebdc2b90ebd51eadebae919aeba3a1a9eb4fb84eeb1d6f43eab3c607ea3a590ee9595df1e90cd113e8f2dc2de8f20118e8c70189e88e2a09e84a362fe849c656e82f7951
  | 6, 23 => 0xfc701dbdfc598220fbfad168fbf13dc3fbdcfa7dfbdce5dffb7e49c5fb643cfdfb43f465fb40e622fb407b47fafa0a33faa4ff3afa924a5afa6c56e9fa5daf94fa570509fa534b6afa4c6a90fa0096f8f9deed84f9d6ea03f9927bacf9803cccf978394bf9274af2f8fec5b7f8eca86df8b18d5af8a31c5ef86fbd6ff84fe37af7f132c2f7d8f2dff7322ddcf700b5dcf6b85729f66c6ae3f669492cf6669046f63845caf5ff0c35f5ea1b3ef5e2841bf5d99512f5bba989f5b75d8df55e7540f55cfa0df510be18f4c64f47f4b7de4bf49d43a2f45bc01ff3b9c51ff3a5dbb5f39deedcf3805acff35b1467f2ed0811f2a4052ff2859b13f274d3f8f245d164
  | 6, 24 => 0xfffcab18ffdcaad6ffcbfddfffabafbeff98b2d2ff5ff6e7ff34dafdff343c92ff0bebfafed58bdafed41585fe2dab6bfd54e1cb
  | 7, 0 => 0x22ec1f3721b7d9e121579c2e2124bdb421232dd12001ca001eb71bda1e85e77f1e68f14e1d3015511d02e0851c3278921bf33f991be1f9781bb39d141a81b71a1a404ce91a0469c919876df11957d9d618e97c3c1886e889174486b6172a91d0171dbb041717584a16efb45616d8fd2114d52ea8145db8a31450d9ba1444a9b513e1957a13b9c311124c7d471201c27a11e7cd94104f97020dccc3f40d9783eb0b8b0e640af9e00c098a434009449fd6091b8bef08f8b390083f951a081de5f407b25e6a06b88e910569d20e05304ddc04c36f20044e6677036b9982034cae9301fcf09001eba076019f1084018aaa500165ceae005bada7000d6ce70003e16b
  | 7, 1 => 0x44d0662e44099ede43dfc31f43bf601d43693baa42e5c3df429514f94287132741fb7eb641cac517419231bb410e0e7040a3b386409c766e3f7c887d3e500dd23e4935653deae4e03de862883d0c9a153cfa3ba43c4f6d7f3ab958783a33bd1439c39dbf399ca66b393df5b33848117737c9d5d934ff152134ecfcee34dae90734d0397333f9da02337a674533054d3b327c7d043226d52131a0703c2f9824cb2f6d269a2f563d172f0e75e22eddd8cb2e2278742dc3c7bc2d3836de2d299f7e2ce64b1b2ce410e52c9b71eb2c3cc1332b5fa7332a3149d129aa03b128384c9b27f405f92682b4e42581a0542548fb5824ef504523bc36542306141d22f5885f
  | 7, 2 => 0x6dcb11836dca071d6d53c9dc6cb46a0c6c7434ef6b5f37666b5a01f66b3863c96b0b53716b07f9c36ab349886a82152d6a5b39836a0f53d06921a5eb68884d476877cb8667f91058674d25b66685bbcb653667d8648c8d7363fc740c61c1332d61ad965a60d834c35f542ded5f3e9b105e11b6335d490d725cd2369c5cb0fdbf5b9ff6d7595dcf5f58b41099588db3be575860645755de3e5610e49555fcae2f54a275ab545cd50b543bc2c851b16e5151a88ae25105c3a04e47719d4e2ffb6d4e0f42f04d8eedbf4d53bf224c65983e4c06e7864a751f1f4a24b5124a19f4e5499f19ae494068f648ce277c47dcd74c4779459b472a00a44691519545ab9a48
  | 7, 3 => 0x98459a6297c4fcd6977567949744333997204d5596ea6630969046ad947c0080938a2981928b072690eadd1d90b5a53b9097892990522e0e903c8f078fddbf328fd6f0de8f6a6b898e9142a78e58c91a8d9537d68c7e9ded8b14505d8aceb9468a4c3b8089df57668852739a868dd36a858bf50a84156377831faa8c81357f02812c2c8f80fde0d480cc6721802e4f707f346c797ed29f3b7dffc10e7d1812c87c5e53997bdf91897b80e0d17b5cfe777b13a5737acc46037aa3c0637a8814957a1ea62279bff56a798c9eea77e3282076b8825076ade4857610a8cf758981c7747577fd744bcd4e7367d0a67192843a709cc632704f405f6f52180c6ed84365
  | 7, 4 => 0xc72d62cfc70fd321c6a98a84c68f959ec68eba89c5c78888c57e2f84c1ca31ebc125c9a9be5d097bbe2129a2bda7e030bd0f3121bc569538bba8f595bb5360b3bb4e45baba5ee3daba123ac2b9c634cbb8c06905b7cc6ce5b70e598cb67a6c83b61bbbcbb60b817eb51ff5a0b4a21b1eb274eaffb1ba6d0fb0b46aecb03203c4b0180edeaf7648c1adbd5085ad8e852dac092051abd57362aaa6de28a980142ba9550c6ba864e217a70f0fe9a6e0c42ea6821376a640cec7a5b49906a3a04b14a3098e65a116bab7a0ffbe86a0c6a72aa0acb2449fbd8aa89dfc9f419dbc80f79d51c5ee9b446f529a15e7e89956c53d994ab40098ec0348987c09cd9852f4fe
  | 7, 5 => 0xecca6adeec719de3ebdda1e5ea8783a3ea6d8ebde902e773e8865fd0e81063c6e7ad1545e708ad03e6a9fc4be68852d7e6804f56e63be0ffe4f948cde43fecd5e2e1ab1de2cd9f8ae2065f60e18bd8efe185d94fe0632a72dff51e1cdf966d64de3cdcf9dc431513dbb301e1db02d8fadaa71918daa4f1e7daa42842da7a5398da226944d8f32297d8b6a7a5d857ce59d7f91da1d79d5069d614e71ed5faf238d5fa1723d5b63666d59c4180d5378f5cd2cb44ded2bea29ed1358e85d1191397d089c182cf0e756bcee006cbcdc86615cd133ccacced4e8ecc47a547cb977c60cb14522fcaed0908c9f928a4c99fd69fc8ec71bfc8d0be88c7e567ccc7a5af52
  | 7, 6 => 0xffc0349aff343c92fe0448a3fbdcfa7dfb7e49c5fb7b4988fb534a36fad67edcfa1ee6a6f908b37af8d43880f7aa0c1bf74d31f7f71871dff6b9c127f467baa1f4610fc5f3d1f12df3ab496ff3805acff34c98b7f26747dff24d07b7f1c25fd6f18ea2a4f1258005f0f73589f09884d1f054d800f043348fefc8dff8ef75757fee3f4a8eedc77011ed448ad2ed04c123
  | 8, 0 => 0xed0bf776e8865fd0e3c1d732e054aec2dda09adcd3b21256cc9e836fc7ac3e4dc50133acc2be4c71c2a4578ba323d1d6938a298185f419536888f6dc66c80b75653667d8390efd9136487f012f8f293226460bbe1c168bed1acbddc71944d73e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0xc7
  | 3, 0 => 0x18e692cb1d0e10349658e87
  | 4, 0 => 0x34b1cb21e34b9d8ec6682498ce4631658e872cb918ac663b180a107331c5c596342d8c05081998e5962ba90eaf0f0798a8785b50d2c72cb921659633a58c736331d8cc7742158ca2
  | 4, 1 => 0x18d0b632898f0b0f31e16ea
  | 5, 0 => 0x2b3f540ac748fc84878738d0a1766191f0f37b9705eae84841ac1f87205e8e85d839d3007933d92a0573d41c850b050f9163f019c6f479be2081b322b90f09433a09c5b634743c92
  | 5, 1 => 0x49bd1c01685bb10afe2dafcac1f2dbe544ca6935da41029479e2ce4c33926f57ea562086873fa1c4e6587d10720a070060c2d8503ea22721e1c0508345daf939c363c4a78924ae8a
  | 5, 2 => 0x491c9a30e63aca10fb64111d2fa0dbe11a447ca1dec020bad0e6863d1818e450f21dd0e38bc610afc3a111c81069c20e8c603a35f4844917c85007b015ea4d351998e640290806f7
  | 5, 3 => 0x382a83ca183399a4c67fb9622050f0fce902641082719368799a87660095a0e503d40ad33a015a6f881a89c8cb718182c160db799a1e21448e81e4316c54b07180418c771939eebe
  | 5, 4 => 0x2fbd9dca13205c0a837dbf92473221142f1f7c0585416853d49cf46e4555ea1830419e73491ad2a7327015cd027b17c8a1b0f31940f52dc0494512b85df01686b8dfe440b435ea63
  | 5, 5 => 0x7fb221692719721cca0f4318ece398790ee9800140a441f079f8867715942cd0a32d94cc0e0fd1ac75034dd50c7d9f0fcc9493663e5f508fc604259c2924e206015e70c3907c201e
  | 5, 6 => 0x50319308705b2c8a4622191ba606abd9f017029cdc6e6311bdc6740fc1db6458e4383c72493219e937cbf4202f43a483c860b8780a92273248b0c028fc92df21158f4447c2846b0d
  | 5, 7 => 0x6c4683c497832942cd270aa18ce68871a2f6503f5f4c6718fc2c984903092104481a1e56778783c5f4987dbaf71f909ec067433dc70c83a48c81f6946c3c2a782b5f61e8607c205f
  | 5, 8 => 0x1fe055dbd9e405228a9641f7aa142c1c75c15c8fc0190488437f10992ef0f98226cc709390ce649c51f90c0bb68ee97
  | 6, 0 => 0x200187a07058080e05030c09691099602813148a4b41b012550c670e81cba3217a40281c241f05c554d278265a5227c080b110e926050e81426a95b23836b13e1f87a2903270fa75
  | 6, 1 => 0x29f426550a9b0361d1a0b8e2a94f84d6a1f0da7d449102238045c59050fea0299542ebb05874b8900aa2ce2a201874a00d30a281881479b9349e3fa44781c48018d80b42818b4b5
  | 6, 2 => 0x17910525d030b89e5e140c03e6506a016a9f0281c269103a408e1b3922036544901d5624488b828ab4d94c0a1348ab4fc04171550c241706d56482a80d2030378503817019140a48
  | 6, 3 => 0x481c4f24e440cc46ab500890a91138ec101b1809d3c1c05830bc5c1e12d2a902c2483e5d13a743a8f1124498ad049a0fe064201036020323920020e051149f4b1a02e0f3399c087f
  | 6, 4 => 0x400503623162ad404d489308e5d2a0b858170a9611a482d09d0c5d1801498062ea450a94030485cb14fa4518b7028bc0e0519264381e0c2ac048b03854b4300e8f05c051a1e83260
  | 6, 5 => 0x1ead55606099605e85099f49c062d04c441b13814168b33874b40545a300a130306c0cbf5026c2285120643a220027816a14a23036544fa60a29111120fa4b2c0882e3c488f4801b
  | 6, 6 => 0xc1e81030300a4884e12214f6734e008e279070300a711702d285d299c5162a1e29c964c0416140932e834809b160080a002812060610a0fd340d210c026830d9e0d887218e0905a
  | 6, 7 => 0x2f04c3e0d0d8c160051e9696a4850850e61c47af9388523a34a8532001404131c090ba280d9e40c4c2a97426580fa151c1b0219ce67a3a090541d1398516bd5086d0a02031cd3e04
  | 6, 8 => 0x460b89e4802978aa670d8593e1c2a014266c2d0f96ca2340601c494e80c522e039905071002ecb48c389e40c0b3881d3011028642a8e0ea84549f250192c570aa3866905b1689e06
  | 6, 9 => 0x1827c068b1587c1a911508d040b3284c3405498110671480156c8e50a1406140f87124a60a8f93e71138888eb03020c02472420ca85514a8c7a455f07d421c5a8f07a22430080e2e
  | 6, 10 => 0x2a1b85c400104d1c070a8fd701d21131442e029d12c240e1f4261101850361c0a1fd421c1e11c605431a391405340c00a2a1a284009f1793032713c8542a240e9605c99029b8e20e
  | 6, 11 => 0x4f92d1606260b8b09f38174942a09908d602262313e1f11014b444251003e57340b01a2f6027c0a3b3f8685c204581cd09f0487d1e1d17a454272112d53a1b4126c0e3d110d48e87
  | 6, 12 => 0x9a2d00554386c362e178a522950ba385c05228a570ab45a38f6134e05036841e1c4fe4802a44aa5d03014f8463f12c601f2c01498a22d0081a0d43140089f2c07cc205039a08a54
  | 6, 13 => 0x200c026283506c0c050391d162e2a168d01b2e1310a2e2e82d3e812d1ed182703138600b1682c0a300000c0c7f618b83e073427c0cb224830445a2b0e83a22328b8000703a7c909f
  | 6, 14 => 0x2d15832074a22c0e7104a7c18b1031951807161a01e670185d440d011516c1d472310e3333a400a58388a516650a8d03e1d25a485c58171002a9e0e888163a5101864ad2b8c03802
  | 6, 15 => 0x2090c080b1e295349e2d8c05204389e5160542125205609a44dc720d8543a30340503800559c4f248039540a151fa2c2ac1011087a68619609e170384c361b492143647369616a8c
  | 6, 16 => 0x29213e901a2c11a1d388c140554f860263b2f800489f1827d5c793920426400d954d8af239503e67038d00e5a5a92c9286510bcb0562a11c5c4b2a210ca58340140c083f8780a44
  | 6, 17 => 0x32088804b4f281084b241ec58580e8bcaa4c401750a223fa60c43b0382c9c031c84c481d0d81934171722c3a07389e40a300e0a858304f8084c9917a400c22180b8802e038d8261b
  | 6, 18 => 0x1722d260325a746e2e1720920054f9955e054800d3e50040f4400d3201940050627c9c050ca7c369f32244d0484b154a83a072b8e2ab2791cbc54000187ab54c92016052a864e230
  | 6, 19 => 0x502241cab12230540703050481c05a7904a0481d0f23048874308c39030528902ac4f207180180c584f87c1622320a4c0301d0f09677059555c8c2a07416700291c2654261680c0e
  | 6, 20 => 0x4604c8e7703815228c1481c1a1143854320633a7c98980a9750a9d3b0740c1b02a7c181c18130d65d0a994d0050416806790685c3c903386d5868479a1223c0b861228d220712204
  | 6, 21 => 0x30595e5d2089c0a2f0a9ec1c5503a803e2a0fa008e734396cce3f489c436131727c148c1a2ac160e089957489120711c060e0bc5c913cb113ebc339f03e7e098c07a6555810dc2f
  | 6, 22 => 0x462e80a740f01c52744f01c5ea40e818ca8c390b860304926426472e2b4a4770d950a6051704d388c0d8517685260f0d07142930ba0617874365b3411c803b2d9692630282583a61
  | 6, 23 => 0x5d930bac226a14d4a201a145e052d0f4ca541802d3c5a250fcb4572100928550311d0a482aac4b01b1722c0a402601cd00e2ea14ca092d1200c47340080c3403ae43e5b1726c782a
  | 6, 24 => 0xbb4f819041d4803550710e87c1a0b
  | 7, 0 => 0xc8b030330404426180e0445834028a064040c81c66231204c6631160b00802108745828078b8582812810062c108185802098205c21160b04202048b83203048880404020c40419
  | 7, 1 => 0x170644206010444419018c46221040640418078083234088945e111204c36310203c60310c0642225058c4042508864320f0986c32020e09422190104c00310e8b0601c078b03825
  | 7, 2 => 0x188a41e110a8184a1104014260f0c09c342503018220d0081858080e884080b1084404030400008061081468300300c5c080481c4209110cc32110c8185e25088643a0002018600d
  | 7, 3 => 0x301826081283c3205050500c0c1601004040c81844091882c0431078444a1b128c42804160b81e040189404080c8543a180d8c822190986c320608830422704808582e188086409
  | 7, 4 => 0x106c281118060402c160b006061a0145822190185e240481010110c89c6005178b0362f160244208048005e0f0486022130d808602817814042f160104402030081019088641e0c
  | 7, 5 => 0x11854082310860243208844320d0586412110c09c321103018281c028105c15010203a310106008140e04428111807032250301c581c0a000062c030a45c151608400040a0743004
  | 7, 6 => 0x1605436150e88408251600c5c311604432230786c22020c89430210182422191609c2a04010a46206
  | 8, 0 => 0x1000000000006040180c0000010000802008000000010000400
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_173 roots_173 8 s ws hint
  | 1 => checkCutEntry dom_297 roots_297 9 s ws hint
  | 2 => checkCutEntry dom_300 roots_300 7 s ws hint
  | 3 => checkCutEntry dom_372 roots_372 7 s ws hint
  | 4 => checkCutEntry dom_386 roots_386 7 s ws hint
  | 5 => checkCutEntry dom_402 roots_402 5 s ws hint
  | 6 => checkCutEntry dom_409 roots_409 6 s ws hint
  | 7 => checkCutEntry dom_416 roots_416 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_417 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_173 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_297 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_300 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_372 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_386 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_402 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_409 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_416 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_417 goalM u ys) : RunD dom_417 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_417 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 43 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → Z 4 i = true := (range_split z4_0 z4_24)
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 162 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 18 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 162 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split (range_split z5_72 z5_96) (range_split z5_120 z5_144)))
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 209 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 17 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 209 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192))))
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 87 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 87 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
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
def RootG (s : Nat) := ((roots_417.map (· &&& dom_417)).sublists.all
  (rootCheck dom_417 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_417 roots_417 goal_417 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_417

theorem low_417 : Lower dom_417 roots_417 goal_417 10 := S_417.noCircuit

def dom_418 : Nat := 0xffffffffffffffff
def goal_418 : Nat := 0xa0a0aa8811331133
def roots_418 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_418 : Lower dom_418 roots_418 goal_418 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_417

def target (x : Fin 6 → Bool) : Bool := (11574438543723008307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [11, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_418.testBit r.val = true →
    roots_418.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_418.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_418, Avail mask256 roots_418 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_418 hfan 0 roots_418 roots_418 rfl hsup0
  set out := (execN C.gates roots_418).getD C.output 0
  have hout : out &&& dom_418 = goal_418 &&& dom_418 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_418.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_418 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_418 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_418).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_418)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_418).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_418 &&& mask256 = dom_418 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_418 = goal_418 &&& dom_418 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_418, hd63, hout]
  have hncT : ¬ IsConst dom_418 goal_418 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_418 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_418 roots_418 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_418, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_418 roots_418 0 roots_418 from rfl) hwsD
  have hL := low_418 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126957__k11_aux

theorem PEqualNP.Outside.V_meta_126957__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574438543723008307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574438543723008307 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126957__k11_aux.upper, PEqualNP.Outside.V_meta_126957__k11_aux.lower⟩
