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
namespace PEqualNP.Outside.V_meta_127029__k11_aux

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

def dom_33 : Nat := 0x400040004000400
def goal_33 : Nat := 0x40004000000
def roots_33 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_33
def pairsG : List (Nat × Nat) := [(10, 42), (10, 26), (58, 42), (58, 26)]
def r1sG : List Nat := [0xa, 0xa, 0x3a, 0x3a]
def r2sG : List Nat := [0x2a, 0x1a, 0x2a, 0x1a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3a3a3a1a1a1a, 0x3a3a3a2a2a2a]
def goalM : Nat := goal_33 &&& dom_33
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_33 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_33 == dom_33) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_33 goalM u ys) : RunD dom_33 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_33 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_34 : Nat := 0x404040404040404
def goal_34 : Nat := 0x4040004040000
def roots_34 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_34 : Lower dom_34 roots_34 goal_34 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x400040004000400, 34, 42)] (by decide +kernel) (by decide +kernel) low_33

def dom_41 : Nat := 0x404040400000000
def goal_41 : Nat := 0x4040000000000
def roots_41 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_41
def pairsG : List (Nat × Nat) := [(34, 50), (34, 42), (58, 50), (58, 42)]
def r1sG : List Nat := [0x22, 0x22, 0x3a, 0x3a]
def r2sG : List Nat := [0x32, 0x2a, 0x32, 0x2a]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x3a3a3a2a2a2a, 0x3a3a3a323232]
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9d9761e32467c0261b3272d3
  | 3, 0 => 0x9d9761e32467c0261159174e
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
  | 0 => 0x80800000000000100010000000000002000200000000000040400000000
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff000000ff00, 8)]]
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

def dom_58 : Nat := 0x4400440044004400
def goal_58 : Nat := 0x440044004000
def roots_58 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4000400040004000, 10, 14)] (by decide +kernel) (by decide +kernel) low_33

def dom_71 : Nat := 0x4444444400000000
def goal_71 : Nat := 0x44444000000000
def roots_71 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_71 : Lower dom_71 roots_71 goal_71 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_41

def dom_81 : Nat := 0x500050005000500
def goal_81 : Nat := 0x50004000000
def roots_81 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_81 : Lower dom_81 roots_81 goal_81 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x400040004000400, 24, 26)] (by decide +kernel) (by decide +kernel) low_33

def dom_94 : Nat := 0x505050500000000
def goal_94 : Nat := 0x4050000000000
def roots_94 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_94 : Lower dom_94 roots_94 goal_94 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404040400000000, 48, 50)] (by decide +kernel) (by decide +kernel) low_41

def dom_120 : Nat := 0x5500550055005500
def goal_120 : Nat := 0x450044004000
def roots_120 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_120 : Lower dom_120 roots_120 goal_120 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4400440044004400, 12, 14)] (by decide +kernel) (by decide +kernel) low_58

def dom_126 : Nat := 0x550000005500
def goal_126 : Nat := 0x450000004000
def roots_126 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_126
def pairsG : List (Nat × Nat) := [(8, 40), (10, 14), (12, 14), (44, 46), (10, 42), (44, 40), (10, 46), (12, 46), (8, 42), (8, 14), (44, 42), (44, 14), (12, 40), (10, 40), (8, 46), (12, 42)]
def r1sG : List Nat := [0x8, 0xa, 0xc, 0x2c, 0xa, 0x2c, 0xa, 0xc, 0x8, 0x8, 0x2c, 0x2c, 0xc, 0xa, 0x8, 0xc]
def r2sG : List Nat := [0x28, 0xe, 0xe, 0x2e, 0x2a, 0x28, 0x2e, 0x2e, 0x2a, 0xe, 0x2a, 0xe, 0x28, 0x28, 0x2e, 0x2a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c282828]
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
  | 0 => 0xc289cac2052dfad
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf5f94acecfde3021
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

def dom_133 : Nat := 0x5500550000000000
def goal_133 : Nat := 0x450000000000
def roots_133 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_133
def pairsG : List (Nat × Nat) := [(44, 46), (56, 40), (58, 42), (44, 40), (62, 46), (44, 42), (58, 46), (60, 46), (56, 42), (60, 40), (62, 42), (58, 40), (56, 46), (60, 42), (62, 40)]
def r1sG : List Nat := [0x2c, 0x38, 0x3a, 0x2c, 0x3e, 0x2c, 0x3a, 0x3c, 0x38, 0x3c, 0x3e, 0x3a, 0x38, 0x3c, 0x3e]
def r2sG : List Nat := [0x2e, 0x28, 0x2a, 0x28, 0x2e, 0x2a, 0x2e, 0x2e, 0x2a, 0x28, 0x2a, 0x28, 0x2e, 0x2a, 0x28]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x2c2c2c282828, 0x383838282828, 0x3a3a3a282828]
def goalM : Nat := goal_133 &&& dom_133
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4e4c4181
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x154000000000000028002800000000004400440000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ff5b35ccc54
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x868b5f5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

def dom_134 : Nat := 0x5500550055005500
def goal_134 : Nat := 0x450044004000
def roots_134 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_134
def pairsG : List (Nat × Nat) := [(8, 40), (24, 26), (10, 14), (12, 14), (44, 46), (10, 42), (28, 30), (10, 26), (56, 40), (62, 30), (58, 42), (44, 40), (62, 46), (58, 26), (10, 46), (8, 26), (24, 30), (12, 46), (10, 30), (8, 42), (12, 30), (8, 14), (24, 40), (56, 26), (44, 42), (58, 46), (44, 14), (28, 14), (60, 46), (56, 42), (12, 40), (58, 30), (28, 26), (10, 40), (60, 30), (62, 26), (62, 14), (60, 40), (62, 42), (58, 40), (8, 30), (8, 46), (12, 42), (28, 46), (56, 30), (24, 42), (12, 26), (24, 14), (56, 46), (44, 30), (58, 14), (60, 42), (60, 14), (28, 40), (60, 26), (62, 40), (24, 46), (28, 42), (44, 26), (56, 14)]
def r1sG : List Nat := [0x8, 0x18, 0xa, 0xc, 0x2c, 0xa, 0x1c, 0xa, 0x38, 0x3e, 0x3a, 0x2c, 0x3e, 0x3a, 0xa, 0x8, 0x18, 0xc, 0xa, 0x8, 0xc, 0x8, 0x18, 0x38, 0x2c, 0x3a, 0x2c, 0x1c, 0x3c, 0x38, 0xc, 0x3a, 0x1c, 0xa, 0x3c, 0x3e, 0x3e, 0x3c, 0x3e, 0x3a, 0x8, 0x8, 0xc, 0x1c, 0x38, 0x18, 0xc, 0x18, 0x38, 0x2c, 0x3a, 0x3c, 0x3c, 0x1c, 0x3c, 0x3e, 0x18, 0x1c, 0x2c, 0x38]
def r2sG : List Nat := [0x28, 0x1a, 0xe, 0xe, 0x2e, 0x2a, 0x1e, 0x1a, 0x28, 0x1e, 0x2a, 0x28, 0x2e, 0x1a, 0x2e, 0x1a, 0x1e, 0x2e, 0x1e, 0x2a, 0x1e, 0xe, 0x28, 0x1a, 0x2a, 0x2e, 0xe, 0xe, 0x2e, 0x2a, 0x28, 0x1e, 0x1a, 0x28, 0x1e, 0x1a, 0xe, 0x28, 0x2a, 0x28, 0x1e, 0x2e, 0x2a, 0x2e, 0x1e, 0x2a, 0x1a, 0xe, 0x2e, 0x1e, 0xe, 0x2a, 0xe, 0x28, 0x1a, 0x28, 0x2e, 0x2a, 0x1a, 0xe]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x3e3e3e0e0e0e, 0x3a3a3a1a1a1a, 0x3e3e3e1a1a1a]
def goalM : Nat := goal_134 &&& dom_134
def NN : Nat → Nat
  | 3 => 1
  | 4 => 72
  | 5 => 123
  | 6 => 19
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xba14a06f
  | 4, 0 => 0xe060c0dedc434b4ada8cdf6cd5b05e2bcf9993fecf07d3accefa335dcd43c77fc9cc6fe5c46dfe83bc48eb3abc2a4b62b28a9ff4b1597c0eaf257d26ab080792a6c45263a67e481fa648b617a5c2be25a19b03ec9e62cb8d9dcc8ff49dbeefa59adfe16d94ad00a19034766b87e01c44818201b680e341757438e9c971ec53c86f7cb3f467dce775601082465de7a8b45a93cf8852179d9150dc10454f51ee1b4f2bb2374d9062ff42a7966f4208d62e40b110103deb609a2d31084929cdc4ab272e6af0268faaaf23ec68e4238c04801b278750172b0a3414655abe13c69a7d13a1cd8c12df651d0d806a5208cf1b1d08305adc07fc886504b903420178d79c
  | 4, 1 => 0xfdfd3599f1e2130de800b0e2e5b0d054e4faf699e2f97618e2099bbde0ff811f
  | 5, 0 => 0x944a248b940e406091dcaee08e7643198b91980188579170882688ce880c2d5288057d9486f74cf0868c2bad80e341757a86d39f79ae3503794313c07693318f7590bf6f73da5391739a298872d0720d6f7cb3f46c23bbc966a6a91b660fb04e5f4de7a15ea1f0a05ce18c2f5ac97058571c4db855215efd54f58ee65456cea54c9b35304c7a29f64c4497ee4c0ab99345f6ae184557edd743a172ba4204659e4165a55d4131d2e639d6ee123526715e34cca52232659f522d25f4e82c5193d72add4b59281d30ba2656a129237e91001ca0556e1a34cba019daa5f819c59457178acc3d168c49f313c69a7d089baa5a0813d58c030db15b01ebb46c00bf3a57
  | 5, 1 => 0xff14dd77fb4bf0effacdc837f8582f57f8137f68f6d7f21cf527940ef47faf0ff42cb69beeabcd9dee0d0d5cecd5ecf6ecd54247eb0f176ae89f6240e7b0a13ce4f68609e49c75b7e457c5c8e0a0eae7e060c0dedd681cfada8cdf6cd9ee1f2bd754117fd357d2fad2854042cfc9a682cd43c77fcd2a4cc7cca5073ecc8b8c86cc7134c7cc147ef7c92dafa4c6dc339fbfe1073ebecb670abe5ec0a4bd26ec0bb947710ab8db46f4b858c557b2bd456eb21e852dadf86a3ca76e227aa5742d81a51f8d54a4d56d40a3f0cdf2a0b7f7aca0af524f9f018bce9a3cb09c9a224bdb9822a4d397ddf4e495022fa6
  | 6, 0 => 0xc63d735ebcccdbb9bc882bcab21e852da5159749a4d56d409f018bce9e62cb8d90892b597d4ff3567731f1d07693318f726d169e6607e8da4b6bf9524b00d80f4557edd72c8734a719960b5f
  | 7, 0 => 0x7693318f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x37d2e3
  | 4, 0 => 0xdf43c44df46c44ee980f4aa05014df2bcf4df4a0f4dea3c24dea6c24dea6c34d1b5414dea48d43cd1c146cd1c14d2f3c146c71414df45954
  | 4, 1 => 0xdf4a964aa66c14deeaa04df1a964de66c74d286c14df4a4f4a9b0814df4b4f4df6a9b4dcf1c24ddb1c24df4a164dea5824df4a9a4e37d2f4
  | 4, 2 => 0xdea6c84df4adb4df46c64ddb5424aa56c14dea75b4df4a914df45874def3c24df2a8f4dea9564deea8d4d2a3c14d2a6c14df43c74de88164
  | 4, 3 => 0x81b1c14aa05814a8f3414dec3c74caa6c14dea8114de05874dcf3474dcf1c54df3a8f4dea9db4f74a1b4dea7024dea6c94d1b1c14d2a5814
  | 4, 4 => 0xdf43874e74a1b4dea8144dea8124de86c24b2a3c14d2b6c1480f1c14
  | 5, 0 => 0xdea3cd2d7cdea80f5e6a81b5d77aa280f5df4a206d77aa03c75dea81b0977d2a6d75dea80f2940df4a1b4037a9b0937d31a9b5dea81e3d77aa03cb5dea81b6577aa66d75
  | 5, 1 => 0xdea8606d77aea81b5dea81b1977d2a80f5037d2a3d00df4a9b4defa203d77a8f3475dea6cd1d77d2fa8f5df1aa06d77aa06d85e77d2a6d77aa681b5ef7aa03d40dea99b4
  | 5, 2 => 0xdf4aa05977d2a3cd5037d1b1d37a9b5cd5037d2a5937aa581b5e77aa03d40dea95b4df4aa43d7be2a80f5dea8e03d7bde06c75df4a9b596a81b1c15ef7a8f357bdea6cd5
  | 5, 3 => 0xe7781b1d40df2a9b4eb7aa03d79dea3cd5e37d2a3d77aa06d65aa181b0577d74a8f5aea81b0574aa06c15aa06d70540d2a6c14de06c71977d206c75de06d71d77aa06d35
  | 5, 4 => 0x2a80f0500aa06c14bea80f0540deca8f403780f1d37a9b54d503781b1d37c2a81b5037aa05937be03c75037a8f3537bea3cd5df2aa06d79e2a80f5e6aa206d77d2a6c15
  | 5, 5 => 0xe37bea8140dcf3474dea80f1140ddb3474dea81b1140df4bcf4aa480f0540ddb1c54dea80f0577aa03cc5de480f1d77aa47cf5deaa203d77d6a80f5aa06d50577aa43cd5
  | 5, 6 => 0xeea81b5d77aa03c05e3780f1d77d2a6c25dea3cd3177aa83cd5e37a8f3577aa86cd5aa03cd054081b1c14df481b5540a8f341402a6cd0500df46d54de03cd1d77d2f80f5
  | 5, 7 => 0x3ddf4a9b5ef7d2a6d7781b1c45e2a80f056aa206c15deaa603d77b6a80f5de06c70577aa06d05dea3cd0577a9b3415
  | 6, 0 => 0x2a81b0537aa03cd503781b1d00dea3cd4037a9b3537aa480f5dea81b5540dea80f4037aa06d37bea80f5e77aa06d77d2a81b5dea81b5d40df4a9b4ef7aa06d77aa06c75
  | 6, 1 => 0x37aa06c15e37aa03d77aa881b5
  | 7, 0 => 0xdea81b4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2200220022002200440040004400400028002800280028005000500000000000a0000000a000000100010001000100008002800080028001000100050005000000aa000000aa000001540000000000000280000002800000044000000440000000a000a000a00000014000000140000000002a802a800000000044004400
  | 1 => 0xa000a0000000000140004001400040022800280228002804400450044004500880088008800880110011001100100022002200220000004400440040004000880088000000000110010001100100022000000220000004000400044004400800000008000000054005400440044008800a8008800a801100110055005500
  | 2 => 0xaa002200aa0022015400440044004402a800880000000005500050055000500aa000000aa00aa015400000154000002a800000088000005500000000000000a800a800a800a0015001500140014002a0028002a0028005100510051005100a200a20000000001440000014400000280028002a802a805000500050005000
  | 3 => 0x2a802a802a8028005500550055001100aa00aa00aa0000015401540144014402a802a80280028005500550011001100aa00aa00000000015401500154014002a8028802a8028805500500055005000aa00a000a200a0015401400140014002a802800000000005500440055000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7bff257dfb895bf7bfc257dd3095a905b382a2ede5a78051080a2802500905b080a2c125020040082820464a4901b30220edc1a7901b30220edc1a74024702453ec8bd4020000050008104024400451208180000002000440a4100a302006dc0a70000302002cc0a5320ef03487fc0ef0000002000440a4
  | 1 => 0x4da007c15001a106fa4c7d5d121a58985b3daa2edf7a708403da822cf6a508400da820476a408400d88200360008400d88200360008400d88200360008400d88200360008400d88200360008400d882003600080005a000452a4080005800001200f7fffa5fffbad5bf7bff277dffc9fff7bff277dffc9ff
  | 2 => 0xffffffdfffbbf5bffffffdfffbbf5bcdf10fcb7803f10bfdbbffbaedf7e7bfdfffffafff7efbfdb8fdbac13742bfdb8fdbac137428dd10fcb28037006fe4cfddf123e586fe4cfddf123e586fe4cfddf123e58ffbff7d7dfb9b5bcdb107c35801b10bf9b87d38c113427faef7f5d7fdaff6fa4c7d5d121a58
  | 3 => 0xffffcfdffd33f5affffffdfffbbf5bfffb8fdbfc13f52ffffffdfffbbf5beff5cfdff923f58ffffffdfffbbf5bcdf10fcb7803f10ffffcfdffd33f5affffffdfffbbf5bffffcfdffd33f5affffcfdffd33f5aeff5cfdff923f58cdf10fcb7803f10bfdb8fdbac13742
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa000a2404009010000000000000006e864eb61c8ada32a824e261480d2144040090080a08264864492188a4a22a824e261480d214e040ab40c0a983bbdaef27f6a5d3d3a92ee2734a5d319158a101e22501cb1dae503f2a543c6e864eb61c8ada32a824e261480d21c56d11d8cb5a2cec56d11d8cb5a2ce
  | 1 => 0x1010a00120250100021104801502406ea75efe1ddafe3ffffffffffffffff5fff5dbfbff6fef5fff5dbfbff6fe74b7f4db39ff6f2b1fbf54bf3f567c3092e40330a5430d57db1d9eb7f2de442510d8095a2c2d57db1d9eb7f2de0021104801502402a824e261480d212a824e261480d21cf6d1bfccf5abcf
  | 2 => 0x4e251afc0d5abc30a000a2404009010a000a2404009016ea75efe1ddafe3c56d11d8cb5a2ce442510d8095a2c2000000000000000000000000000000f5fff5dbfbff6feb1fbf54bf3f567cd57db1d9eb7f2de9b79bb6de775b5d1a10aa252425911002110480150240d57db1d9eb7f2de9179b149e37525c
  | 3 => 0xfffffffffffffff7eb7feff3dffff37eb7feff3dffff3bbfbff6ff7f5f7dbbfbff6ff7f5f7d3a92ee2734a5d313a92ee2734a5d31f5fff5dbfbff6fedf7dbbfdef7fbdfd57db1d9eb7f2de9179b149e37525c9179b149e37525c1010a001202501074b7f4db39ff6f2
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x14202284004880061020c2021840028800410104204084041080000040000600008000080000
  | 1 => 0x12440870810a102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 62 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 30 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 62 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 62 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 62 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 62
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
  | 4 => 71
  | 5 => 147
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9ee1f2bd7f2d1c0d754117fd676c791d5563883d5119dead394ee40cfbaf9e8ce8d8cf7cca5073ecc7134c7cbd27486c92dafa4c88791aac8170288c2507c11c073de31ba1aff93b8615edab2bd456eb21e852daa986baca76e227aa6cf6239a5742d81a4d56d40a0b7f7ac9f018bce9e62cb8d9e4579b89c4c833d9b8a34349aeb73f39451ebff940e406088a162628671223985d261f87731f1d07693318f739a298866ae708f660fb04e641343a6563580975116875f45f6ae184557edd744028a9a43c37b253ab2230f37440c6a372c578a2cf054182c5193d728c5d79e260a6408168c49f3155737061496c18d1288376d07864c1e06e78bdd00f63da0
  | 4, 1 => 0xffa57ee0fb039d97f5617f61ebe9c540e41bf34ee25ab5d7df9c7abb
  | 5, 0 => 0x733b9350726d169e71ce565d6f5210146ccc72156a3d53ef681288456607e8da6570657060550ced5fb4a0c35ed18b945e5d40b1539dffbf51d5032650944d834f2fa2844e844f724c14af9e4b9f98504b975c9f4b74c0674b6bf9524b4e2afe4b04f57d4b00d80f4ad600264a021fdb48b27d6844415b8f3ebba5fa3dee4dc33c70bc4b392cb51039021037385be4a538025fcc367b5bc93050212f2fe36f8a2e1ad3a92d9647dc2c8734a72a3e8b1827c1d5a427600886270a869925f46efa24294d2523a52669237e91002209bff320d1bbbc1c480d401b57039a1a5f1a0919c16eac19960b5f13ed8d3a11aca80e0a0f257d09c0241b09b9698d0813d58c
  | 5, 1 => 0xda033a9bd8bf0e06d6d2f1c3d551c7f3d4b307b2d2eb2c94d2b912b9cf41bb1fc63d735ec41a2b42c1543c53bcccdbb9bc882bcabc2e1b78ba43ef43b7cb8cd3b07abd46af0357c5ad822df5abb9c506ab922f07ab1b9296aa8274e6aa7cd255a9f917afa94191d8a6cf6239a5c8a78da5159749a476d708a1933c78a0ff7f6e9e62cb8d9c8f57099bd164819b5d61389aeb73f39a5cdf32987f8fa094ae192093dd7e2590892b598fea6b188dd782d88d13c7458b4ce81286deeb2686a1259285d29b6f85985c92856765ce848ba3b38171f7da7deeb3977dc8140d7d4ff3567c4039357ba8191d79edc12079418e9d78445b8c77fc0fe97731f1d07693318f
  | 5, 2 => 0xfdbb90c3fcd09107fb854beef7126936f4787342f28f800bf2434d48ec368206ec1df33ceb7f32fbeaca677bea8eab63e85ac7a7e711e0fbe60825f3e1ea9af9e0022aa6dd459376db772ddc
  | 6, 0 => 0xf4787342f28f800beb7f32fbaf0357c5aa7cd255a476d7087c4039356a3d53ef5ed18b94237e91000813d58c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x7a52f5ad6942d295a0030046e88cc15410560d2608c69304e21a52348d32301a3035a518c0149820
  | 4, 1 => 0x38282a5e3
  | 5, 0 => 0x800018081011e01b40330c60098250802348c231812e1808572481219e0098015140558cc018d40
  | 5, 1 => 0x1aca60996b201201802f200c0199610142e30481084080b9400800150c8508cc0001200140119002
  | 5, 2 => 0x1000180092182370c2f0bd40
  | 6, 0 => 0x10042100000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 1 => checkCutEntry dom_81 roots_81 5 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 4 s ws hint
  | 4 => checkCutEntry dom_133 roots_133 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_134 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_81 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_133 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_134 goalM u ys) : RunD dom_134 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_134 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 72 → Z 4 i = true := (range_split z4_0 (range_split z4_24 z4_48))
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 123 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 123 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 19 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 0 = true)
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
def RootG (s : Nat) := ((roots_134.map (· &&& dom_134)).sublists.all
  (rootCheck dom_134 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_134 roots_134 goal_134 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_134

theorem low_134 : Lower dom_134 roots_134 goal_134 8 := S_134.noCircuit

def dom_135 : Nat := 0x5555555555555555
def goal_135 : Nat := 0x44454044444040
def roots_135 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_135 : Lower dom_135 roots_135 goal_135 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 32, 40)] (by decide +kernel) (by decide +kernel) low_134

def dom_138 : Nat := 0x555500005555
def goal_138 : Nat := 0x454000004040
def roots_138 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_138 : Lower dom_138 roots_138 goal_138 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500, 32, 40)] (by decide +kernel) (by decide +kernel) low_126

def dom_142 : Nat := 0x555500000000
def goal_142 : Nat := 0x454000000000
def roots_142 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_142
def pairsG : List (Nat × Nat) := [(32, 40), (36, 38), (34, 42), (34, 38), (44, 46), (44, 40), (34, 46), (36, 46), (32, 38), (32, 42), (44, 42), (44, 38), (36, 40), (34, 40), (32, 46), (36, 42)]
def r1sG : List Nat := [0x20, 0x24, 0x22, 0x22, 0x2c, 0x2c, 0x22, 0x24, 0x20, 0x20, 0x2c, 0x2c, 0x24, 0x22, 0x20, 0x24]
def r2sG : List Nat := [0x28, 0x26, 0x2a, 0x26, 0x2e, 0x28, 0x2e, 0x2e, 0x26, 0x2a, 0x2a, 0x26, 0x28, 0x28, 0x2e, 0x2a]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x2c2c2c282828]
def goalM : Nat := goal_142 &&& dom_142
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
  | 0 => 0xc309cb2204cdfb3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf6f549dacfde3021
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_142 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_142 goalM u ys) : RunD dom_142 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_142 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_151 : Nat := 0x5555555500000000
def goal_151 : Nat := 0x44454000000000
def roots_151 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_151 : Lower dom_151 roots_151 goal_151 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444400000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_71

def dom_152 : Nat := 0x5555555500000000
def goal_152 : Nat := 0x44454000000000
def roots_152 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_152
def pairsG : List (Nat × Nat) := [(32, 40), (36, 38), (34, 50), (34, 42), (52, 54), (34, 38), (44, 46), (48, 50), (56, 40), (58, 50), (58, 42), (62, 54), (44, 40), (62, 46), (34, 54), (34, 46), (36, 54), (36, 46), (32, 38), (32, 42), (32, 50), (48, 54), (58, 54), (44, 42), (44, 38), (48, 40), (58, 46), (52, 38), (60, 54), (52, 50), (60, 46), (56, 42), (36, 40), (56, 50), (34, 40), (62, 50), (60, 40), (62, 42), (58, 40), (62, 38), (32, 46), (32, 54), (36, 42), (44, 54), (52, 46), (36, 50), (48, 42), (48, 38), (56, 54), (56, 46), (60, 42), (60, 38), (60, 50), (58, 38), (52, 40), (62, 40), (48, 46), (52, 42), (44, 50), (56, 38)]
def r1sG : List Nat := [0x20, 0x24, 0x22, 0x22, 0x34, 0x22, 0x2c, 0x30, 0x38, 0x3a, 0x3a, 0x3e, 0x2c, 0x3e, 0x22, 0x22, 0x24, 0x24, 0x20, 0x20, 0x20, 0x30, 0x3a, 0x2c, 0x2c, 0x30, 0x3a, 0x34, 0x3c, 0x34, 0x3c, 0x38, 0x24, 0x38, 0x22, 0x3e, 0x3c, 0x3e, 0x3a, 0x3e, 0x20, 0x20, 0x24, 0x2c, 0x34, 0x24, 0x30, 0x30, 0x38, 0x38, 0x3c, 0x3c, 0x3c, 0x3a, 0x34, 0x3e, 0x30, 0x34, 0x2c, 0x38]
def r2sG : List Nat := [0x28, 0x26, 0x32, 0x2a, 0x36, 0x26, 0x2e, 0x32, 0x28, 0x32, 0x2a, 0x36, 0x28, 0x2e, 0x36, 0x2e, 0x36, 0x2e, 0x26, 0x2a, 0x32, 0x36, 0x36, 0x2a, 0x26, 0x28, 0x2e, 0x26, 0x36, 0x32, 0x2e, 0x2a, 0x28, 0x32, 0x28, 0x32, 0x28, 0x2a, 0x28, 0x26, 0x2e, 0x36, 0x2a, 0x36, 0x2e, 0x32, 0x2a, 0x26, 0x36, 0x2e, 0x2a, 0x26, 0x32, 0x26, 0x28, 0x28, 0x2e, 0x2a, 0x32, 0x26]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x3e3e3e262626, 0x2c2c2c282828, 0x383838282828]
def goalM : Nat := goal_152 &&& dom_152
def NN : Nat → Nat
  | 3 => 2
  | 4 => 74
  | 5 => 134
  | 6 => 21
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbff5910bac2974ca
  | 4, 0 => 0xe7a013b4e6a0c884e5ff8681dfd3d85bdb544ea6d7c3c0fcd43d63cfce6e1251cda982cbcce27517c7bac4efc689b37cbab0303ab642d8b3ad73847aabcd5b08aa2d33199f7f434e9e5714e2959e82d5926f2ac98ed192ac8e0a84f88d649ff78a5208f788ca905a84b1ae07844b06a583eaa053803224527d6659477b2912c4797169ff78aa5c4b74f1e04a7158f73e7091e98a6cd96d896cc7cfee6c422b326948dfdf63a6e83962a4f370611d7f305ec3267f5d1ef1a858fbb3ad58c50d864bef4d5d4a5e62344549f00344c059bc3e7cffda3ce8f36e2f615d792ba8e1782ae1d3c42a466389291cd72d1067dcf40b04c30c07ba3f8d046baffd041963f2
  | 4, 1 => 0xfe286acdfdc74a15fd003c61fbde8937f8ccea14f2941f75f0d2ec6deeabff38ecfde719ec0dc776
  | 5, 0 => 0x7b4051347af612ef7ae0890e7825e7677704f0f176b49a3675cd3fd275a9b634735bf25f7158f73e7091e98a70806a036f76f7216dc64ed06cd96d896a15ee1568aa06f866e2e09864a026ba62e87df55de17c015d1a6e4d59798caa5961f24c56ff71fc54ee0532545cb4b9538d29d452ac9c814fbc5f074ec98fc44c354f1d48ef6ede4549f0033ef7d6263ba3d18f38bdd3e0387f8df53614eb76359ccf3d3393ba3031d274c63183ecea27d154952643a8e224128c872104646c1f00da641aa91b16161b1ec214ab966014a93c8513657ca611e638460eda0edc0ea4940e0defbe130d8ce92f0b9565620aad676f0a8bb1bb09b8fd7907d7a3e5066fdb44
  | 5, 1 => 0xf8c18c40f730a117f51859cff4ce1ccfefc7ff39eea4108beb4f3ebdea6c3ae3e9bb3251e6a0c884e4c2f73be28bfdb4e15c5809e0afcf5fe04eaea7df87a0f3df1aef58da748dc1d8a93143d7dbbf9fd6cf0ee6d5ef1610d56e702bd55dc1b5d3294d47d23eb555d0246634d0021ebdce952c08cd385422c9fb1c6bc5e23a18c47abadcc282e13dbc8aa380baa1f610b7e52647b683a12eb51d75dfb4bc5527b48c7e70b289834fb26abedbad72b743a72a7ad3a5e604fca56421efa15b71a3a0a855359bb7b006966f32509445f6bc8f16e22e8dc419f88c44d598872f8e3486f729cf8577e56f8495ffdf8326777d82b3308a813c6fa68071c7d97ee5ce0f
  | 5, 2 => 0xff4b6db3ff46424afdc74a15fb9b0cf8fb62939ffabfb6b5
  | 6, 0 => 0xf5ece138f46d9cd8e04eaea7d79fbe61c3e3bc9bc1a253eab9567378b7e52647b289834f9f1208128ffa1bd57cd45da076cd5b4e72b478fb677434f363c3d438496a452a3ef7d62627d15495217f3ab81459d958
  | 7, 0 => 0x217f3ab8
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | 7 => 28
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe70b0f9b2a3
  | 4, 0 => 0xe6ea904e6a6c34a903844e733c84e6a4044e709d04e736084cdb2004cea6004cea4ce4e6a9d04cea6ca4cef6c84e74a9b4cea700440e2044
  | 4, 1 => 0xe676c84e6a9d84aa76c04e736c84e73a984cea6c04cf0b1e47902044e6a6c14dafa904cea6c94e6aa104e6ba904a901024ceca9e4e73a914
  | 4, 2 => 0xe76b6a4ce46c84cde60846ce2044cea7934e5b2044e6a6044d734084a9b1004e764084e5b5c84daa4004e6a6174a9b5c04cea99b4fb99db4
  | 4, 3 => 0xaa77984cd03884ef3a9b4e734084cea4004e6a4014cea6c64e709db4ce56c84cea9584cea7914e746c84cefa904ceaa5846c81024cde5084
  | 4, 4 => 0xaa46c4479b2044a9e6044f2b7904a901004cf1a904ceca8e4e73a9a4cea7944d6a4044
  | 5, 0 => 0xcea7901d73a9e6c15cea6ce116a79b1035a9e6d5116a79b2045033aa56d36cea40e5ceaa1e4179cea7905ceba9e417acea7905cea6d73973c1e6d55e76cea4173caa7905
  | 5, 1 => 0xe73c2a4140a90384402a79b113379b2045cefa9e6d73a9038d5cea79b4976cde4085a9e6c4056a7903845cde6d72140cea40e4ce779b217ccde6d55039cea4133aa37505
  | 5, 2 => 0xe73aa34170a9e6c45fb3a9e4173a9e4085e7379b2179cea7985ceda903973a9e6c05db3b6a7979cea7505cea89e4179cea6d85e73b6a4173c2a40e50337902100cefa9b4
  | 5, 3 => 0xcf09de6d77cea79b5f73a9e4140cdb3884cea7902d73c1e4085e73aa96d73aa07905d3379b2140e736c84039cea6133a9038c5cea8d03973aa740e5033a9b013ccea40e5
  | 5, 4 => 0xcea790357ae73a905ce37902176a9e4045cea79b6573a9b54e5cea6ce217ee73a9b5e73a9b5579cea6c85cea7900573a903845cde750217ca9e6c45ced7902176aa77905
  | 5, 5 => 0xcea85e4173a9e6d85e6a79b1140e6a9db4cf0a9e4179daa7905cea91b557379b5485d33a9e6d40e73a9b4e6a79b5d40a9e4044e6a9de6d73a9e4055e73a9039737de6c85
  | 5, 6 => 0xb6a7901179cf0a9b5cea7903173a9e6d6502a6ce1133aa77905cf0b5e4170a9e4045cde40e217ccea7905e33a9e4140e6a6c44035cea4133aa479b5039daa4100e6a6d74
  | 5, 7 => 0xceea9e4173a9e6c35aa3790117ce73a9b5f33b5e4140a9b1024cea7901179cea6c05cf09de4140cd03884ceaa5e6d73a9f79b5a9e7501140cea91b403379b2100cea7984
  | 5, 8 => 0xcea9db3973c2a750501e6c8113ccea6ce5cea95e6d73a903885
  | 6, 0 => 0xceda9e4140cea6ce4cf0a9e4140e73a9b4e73a9e6d40cea7904cea79b1176cea7905cea79b5d73aa779b5f33a9e6d73c2a79b502a79b1100cea40e4033a9e6d33a9e40e5
  | 6, 1 => 0x33a9e6d55cea79b2140cde6c84cea8de4173a9e7505
  | 7, 0 => 0xcea79b4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2222202000000000141414140000000028280000000000005000500000000000808080800000000041404140000000008082828000000000550055000000000088008800000000001414140000000000280028000000000005555000000000000aa000000000000014140000000000002222000000000000050500000000
  | 1 => 0xa0aaa0aa00000001414141400000000280028000000000044444545000000008888888800000001111111000000000222222000000000044444040000000008888000000000001110111000000000220022000000000040444044000000002a222a220000000045544554000000008888a8a800000001111111100000000
  | 2 => 0xaaa0a0a0000000015540000000000002a88aa88800000005511111100000000aa220000000000015401540000000002a802800000000005500110000000000aa000000000000015151514000000002a2a2828000000005450545000000000a2a2a2a2000000014544000000000002888a888800000005100510000000000
  | 3 => 0x15555554000000002aaaaa88800000005555550000000000aaaaa8a0000000015555454400000002aaaa828000000005555500000000000aaaa8800000000015554444400000002aaa8282800000005555005500000000aaaa0000000000015545554400000002aa8a828000000005550555000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf5ffc13fba311d2923c346867cc7ad923c0428660078082300428440070002000440440c62c903c306823cc1ad903c306823cc1ad340f7052a3fc0bf00000040000c02c100c304023cc0ad100c304023cc0ad4002f05019fd06f4000800018010404002c010183104200000040000c02c0000304001cc02d
  | 1 => 0x7dcffbd7bbff8ff6dc3cb97983385249c08b8518038400a003ec045cee2d0a000ec0440ee2c0a000e804402e000a000e804402e000a000e804402e000a000e804402e000a000e804402e000a000e804402e0008000ac0000e82cf7fff53ffff17d3f5fff17fbbfd1fff5fff17fbbfd1fff5fff13fbbf11d3
  | 2 => 0xeff3cfbfdc33f52aff10fafc402f10ffffffbffff3fd3ffffffbffff3fd3bffd0fafe602f90cbf08fad5c03f40cbf08fad5c03f40cbf08fad5c03f408bf00fad4402f006fc3cf97dc33e526fc3cf97dc33e526fc3cf97dc33e52fdfffbbfbbf39d3bdfd0bafa202990fdfffbbfbbf39d3c9f08bad1803940
  | 3 => 0xffffcfbffe33fd2ffffffbffff3fd3fffd8faffe03fd0ffffcfbffe33fd2ffffffbffff3fd3ffffcfbffe33fd2fffd8faffe03fd0bffd0fafe602f90ffffffbffff3fd3bffd3fefe7cefbdbfff7fffe7fefbfbffd0fafe602f90ffffffbffff3fd3ffffcfbffe33fd2eff3cfbfdc33f52
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6d4647fa298178d410200a201002842c4447582881509614642aa098068c4d0205f221013852c4447582881509c39aa8a39754ab6c39aa8a39754ab66d4647fa298178d410200a20100284beed5f5cf8eb56b3c65575c68ab54992a91804d06a062b2ed5a0cd8ea46a2c4447582881509
  | 1 => 0xd3bbb8a7d77eaf692b9b805d67e87210211004402a040ffffffffffffffff3fffaafdffeefef3fffaafdffeefe7177f2af4fbeedcd3bbb8a7d77eaf64112a0a30714a94b2fdfa0ddefec7a3065520c48aa448d3bbb8a7d77eaf62c4447582881509cf9aadf3b755bb72c44475828815090c0005502001101
  | 2 => 0x92b9b805d67e8720010a00106148103c65575c68ab5490c00055020011010000000000000003c65575c68ab54910211004402a0400c0005502001101000000000000000f3fffaafdffeefed3bbb8a7d77eaf6b2fdfa0ddefec7a9eb9bd55f67f9730010a00106148101c211554602b1411c211554602b141
  | 3 => 0xfffffffffffffff7d77f7ff6fbffdd7d77f7ff6fbffddf3fffaafdffeefedfbbbdf7f77fbf7d3bbb8a7d77eaf65133b0a7473ead47177f2af4fbeedc4d12a5f32715b956d56e7fb2f95f9dc39aa8a39754ab64112a0a30714a94befdff5dfeffd7b92b9b805d67e872befdff5dfeffd7b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x14202284004880081010c2081840430800510004208084041080000040000600008000080000
  | 1 => 0x13441070820a104
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 63 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 31 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 63 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 63 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 63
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
def idxH (s h : Nat) := bsr (htAt s) h 9 0 (NN s)
def CN : Nat → Nat
  | 4 => 74
  | 5 => 156
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd0021ebdce952c08c9fb1c6bc6c1dc87c5e23a18baa1f610b9567378b9117d2cb289834fad72b743a0b305b79fd090cb9b9369f29596c44792ca068a8ffae90c8ffa1bd58cbdd5f68c9034f5882ba99085f0e5cd85b8a5a5844c256081aad7817d92e6597d54eff97825e767775ed9b36b29942869adea8b687f0d32680c89a966ee8d3061d55b26601a4aeb5f8e05e65e9f6cc95d53ea315b94f79b5b803b4e5a207b054f2ab07c4ec98fc44eae17c94c354f1d4a1bc5c340361abb3fa6563a3ef7d626345d1b3533340372304922e52ee79dcc2c52aa4a27d1549526e8bcf6217f3ab82104646c1ee9beda16f2819d10e1bafd0eda0edc0e4b71e80a0e4b0f
  | 4, 1 => 0xf4e69d36eea4108be8c7a15fe0afcf5fe04eaea7df87a0f3dd746c40d6cf0ee6d12b751dd0cb128f
  | 5, 0 => 0x677434f365f0e43164ae6c2a6467c255643cc5ea63c3d438626c900b601a4aeb600f4d1f5f78df045bd0ff8c5bbaf55b5679ec3955a860295568db7e532772cd52f4e98b50d04bfc4e04e1b3496a452a487848c3477b603244bff9cd4269032a3faaf5b23f9cafcd3f9c456d3e6884fc3df309a43c3431b239f3bf19376b23df36e940d231c4d00e2e7d16642e22876d2c8098052ac9e72b22934827217f3ab82053016f1d03082e1a88ed8019f6874017353d79163618051549602814f2229d1459d95814384f6d107a31000f27d9a70ddea6370d409d470b71abac0acc94df08527a310839b9190747bcb20684d88003ffa4b603bec19202d005af020588e6
  | 5, 1 => 0xd1624774d12b751dcf72cd93cf22088fcc0b02a4ca615c7bca04acd8c93d2a8bc57cb171c3e3bc9bc35793a9c1a253eabdb3f9e0bb4d5fc1bb1db0cbba95fccdb9567378b8f9133cb6b246bcae926736ace8c10dac2e39f9aabcf7aea877f1bba5def83ba5ce49b9a517d607a06148949f1208129e5b27439e4ae5de9adb64b39599e042922a495890cb612d906df78d9031bb63902d14698ffa1bd58d8834698d445c408cd6a4228ca2c5808a46ab23852bcf6e84ecd061814c2cca7e538c617cd45da07accebbc776139567750a0e776cd5b4e72f55c1f72e176ec72b478fb6d61db256d37795c6bdc46f96bb834fc6afdade86af8ccef6934f7bf6924dd44
  | 5, 2 => 0xfc7debd2fb8056acfb51853ff8c33308f87e7d8af794d1e0f75017c4f625459df5ece138f46d9cd8eedae2e2ed72b3f5ecb9f82eebe313d2e9f4ece5e6b5c5f9e6732415e5dc1a73e47a086ee1417deae12f5a18e04f8183df22755edb2c954eda1c3672d982915ad7afd8dcd79fbe61
  | 6, 0 => 0xfc7debd2d1624774ae926736ace8c10da5def83b852bcf6e72f55c1f5f78df045568db7e487848c30d409d47
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x199ad68d609382108d8a3940d6bd237b54c30c20434231942d7a1231b4068b40868cac235430b4c6
  | 4, 1 => 0xf1a20c1bc20
  | 5, 0 => 0x1b940108211800600020314c1004a303580684420a460180440940f33520328c6180650092168cc1
  | 5, 1 => 0x5a673820019e00a8c00800000860080a1081a818c2e50c011840300ca118c26001e04804911820
  | 5, 2 => 0x8cc218ca2009e01010e098210154f134c0
  | 6, 0 => 0x4200040000400
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_71 roots_71 5 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 5 s ws hint
  | 2 => checkCutEntry dom_133 roots_133 4 s ws hint
  | 3 => checkCutEntry dom_142 roots_142 4 s ws hint
  | 4 => checkCutEntry dom_151 roots_151 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_152 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_71 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_133 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_142 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_151 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_152 goalM u ys) : RunD dom_152 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_152 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 74 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 74 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 21 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 21 0 = true)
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
def RootG (s : Nat) := ((roots_152.map (· &&& dom_152)).sublists.all
  (rootCheck dom_152 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_152 roots_152 goal_152 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_152

theorem low_152 : Lower dom_152 roots_152 goal_152 8 := S_152.noCircuit

def dom_153 : Nat := 0xffffffffffffffff
def goal_153 : Nat := 0x44cfca4444c0c0
def roots_153 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_153 : Lower dom_153 roots_153 goal_153 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 18, 19)] (by decide +kernel) (by decide +kernel) low_135

def dom_262 : Nat := 0xaa00aa00000000
def goal_262 : Nat := 0x8a00000000
def roots_262 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_262
def pairsG : List (Nat × Nat) := [(37, 39), (55, 39), (37, 33), (49, 33), (51, 35), (49, 35), (51, 39), (37, 35), (53, 39), (53, 33), (55, 35), (51, 33), (49, 39), (53, 35), (55, 33)]
def r1sG : List Nat := [0x25, 0x37, 0x25, 0x31, 0x33, 0x31, 0x33, 0x25, 0x35, 0x35, 0x37, 0x33, 0x31, 0x35, 0x37]
def r2sG : List Nat := [0x27, 0x27, 0x21, 0x21, 0x23, 0x23, 0x27, 0x23, 0x27, 0x21, 0x23, 0x21, 0x27, 0x23, 0x21]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x252525212121, 0x313131212121, 0x333333212121]
def goalM : Nat := goal_262 &&& dom_262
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
  | 0 => 0x1fdeb3c3cc52
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8a1b5f3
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_262 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_262 goalM u ys) : RunD dom_262 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_262 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_262.map (· &&& dom_262)).sublists.all
  (rootCheck dom_262 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_262 roots_262 goal_262 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_262

theorem low_262 : Lower dom_262 roots_262 goal_262 4 := S_262.noCircuit

def dom_333 : Nat := 0xc0c0c0c0c0c0c0c
def goal_333 : Nat := 0x40c0804040000
def roots_333 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_333 : Lower dom_333 roots_333 goal_333 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 18, 19)] (by decide +kernel) (by decide +kernel) low_34

def dom_344 : Nat := 0xc000c00000000
def goal_344 : Nat := 0x4000800000000
def roots_344 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_344
def pairsG : List (Nat × Nat) := [(34, 50), (34, 35), (51, 50), (51, 35)]
def r1sG : List Nat := [0x22, 0x22, 0x33, 0x33]
def r2sG : List Nat := [0x32, 0x23, 0x32, 0x23]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x333333232323, 0x333333323232]
def goalM : Nat := goal_344 &&& dom_344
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
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_344 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_344 == dom_344) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_344 goalM u ys) : RunD dom_344 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_344 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_344.map (· &&& dom_344)).sublists.all
  (rootCheck dom_344 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_344 roots_344 goal_344 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_344

theorem low_344 : Lower dom_344 roots_344 goal_344 4 := S_344.noCircuit

def dom_345 : Nat := 0xc000c000c000c
def goal_345 : Nat := 0x4000800040000
def roots_345 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_345 : Lower dom_345 roots_345 goal_345 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_344

def dom_347 : Nat := 0xc000c000c000c00
def goal_347 : Nat := 0xc0004000000
def roots_347 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_347 : Lower dom_347 roots_347 goal_347 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x800080008000800, 26, 27)] (by decide +kernel) (by decide +kernel) low_33

def dom_365 : Nat := 0xc0c0c0c00000000
def goal_365 : Nat := 0x40c0800000000
def roots_365 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_365 : Lower dom_365 roots_365 goal_365 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080800000000, 34, 35)] (by decide +kernel) (by decide +kernel) low_41

def dom_366 : Nat := 0xc0c0c0c0c0c0c0c
def goal_366 : Nat := 0x40c0804040000
def roots_366 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_366
def pairsG : List (Nat × Nat) := [(2, 18), (34, 50), (34, 42), (10, 42), (3, 35), (11, 43), (34, 35), (10, 26), (51, 50), (58, 50), (19, 18), (58, 42), (27, 26), (59, 43), (58, 26), (51, 35), (2, 50), (2, 42), (34, 43), (10, 43), (3, 43), (2, 26), (2, 35), (11, 42), (34, 18), (10, 18), (3, 18), (19, 50), (19, 35), (19, 26), (58, 43), (11, 35), (11, 26), (51, 43), (27, 43), (58, 18), (59, 50), (51, 18), (27, 18), (59, 42), (59, 35), (59, 26), (2, 43), (3, 42), (10, 50), (3, 50), (3, 26), (34, 26), (19, 43), (10, 35), (27, 42), (11, 18), (27, 50), (51, 42), (27, 35), (58, 35), (51, 26), (59, 18), (19, 42), (11, 50)]
def r1sG : List Nat := [0x2, 0x22, 0x22, 0xa, 0x3, 0xb, 0x22, 0xa, 0x33, 0x3a, 0x13, 0x3a, 0x1b, 0x3b, 0x3a, 0x33, 0x2, 0x2, 0x22, 0xa, 0x3, 0x2, 0x2, 0xb, 0x22, 0xa, 0x3, 0x13, 0x13, 0x13, 0x3a, 0xb, 0xb, 0x33, 0x1b, 0x3a, 0x3b, 0x33, 0x1b, 0x3b, 0x3b, 0x3b, 0x2, 0x3, 0xa, 0x3, 0x3, 0x22, 0x13, 0xa, 0x1b, 0xb, 0x1b, 0x33, 0x1b, 0x3a, 0x33, 0x3b, 0x13, 0xb]
def r2sG : List Nat := [0x12, 0x32, 0x2a, 0x2a, 0x23, 0x2b, 0x23, 0x1a, 0x32, 0x32, 0x12, 0x2a, 0x1a, 0x2b, 0x1a, 0x23, 0x32, 0x2a, 0x2b, 0x2b, 0x2b, 0x1a, 0x23, 0x2a, 0x12, 0x12, 0x12, 0x32, 0x23, 0x1a, 0x2b, 0x23, 0x1a, 0x2b, 0x2b, 0x12, 0x32, 0x12, 0x12, 0x2a, 0x23, 0x1a, 0x2b, 0x2a, 0x32, 0x32, 0x1a, 0x1a, 0x2b, 0x23, 0x2a, 0x12, 0x32, 0x2a, 0x23, 0x23, 0x1a, 0x12, 0x2a, 0x32]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x131313121212, 0x1b1b1b121212, 0x333333121212]
def goalM : Nat := goal_366 &&& dom_366
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 8
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x503e9e92
  | 4, 0 => 0xe41ec675da0e42b59873da7a9868917d
  | 5, 0 => 0xcecb9a1b990663ff98fb1b028eea97426460e4ec4d502f07453821571092a244
  | 6, 0 => 0x4de2b88c193d3979
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xa823
  | 4, 0 => 0x74104b6414b4314a4304
  | 5, 0 => 0xba97450b74140a74040ba6440b75140ba434ba7415ba7515
  | 6, 0 => 0xba744ba754
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc0c0c0c00000000c0c00000c0c0000c0c000000000000c080c0808080808c000c000c000c00c000c000000000080808080808080840404040404040400c000c000c000c00400040c0c0c0c0000c0c00000c0c00000000c0c0c0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3a083ba4104eb467f503fe7800ff003a003ba4000eb00ffd6bfffc90ff30ade13ddc2887aa8280039840006a00f7d6bf7bc90b5300829408436f4acf521ec223d778557c5ffc45bfff14ff80afc0187ff00ffc5f7c45befb14b9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcf73d96d8dfab7eb18f2792f2157838103010080103024e70d86d0dea87c525ce8760be78ac4250c86409e282c0c30506d05ca070f3cfaf92fa35f8fada31789f418753b18f2792f2157834e70d86d0dea87c308c26927205481
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x14200204003081061010c2001441010820210304204084041080000040000600008000080000
  | 1 => 0x982023840450820a101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
  | 4 => 24
  | 5 => 48
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc6583d0da02f9b8d893faf3ce3e8f82ce334685b30165b1af794762a568c3a2990663ff731cc2686d0294b4664b48016460e4ec64559bef63ce5b675a45182f574bd64e5448af564de2b88c3a62e2ac193d397918aaaff4036268c701aa5b69
  | 5, 0 => 0xfcca7366fb44649ffa948483fa0b462cf4c06312ee3b92f9ed843c26e5e75770e3863b09e1ae2b57c8de746ac565c719bd9b6c79b8debd13b870ddf1b78fa023b141d85daee0bbf6a91664e5a713c9aea3ee7be09a261b08939afae69349038388f5ed6688f4cb46869e04d683cb5ede831ae40f8083d7227ff444126a9736e36689c30664559bef628fe59f5d7bf1045a45182f4de2b88c4bde580f34ed8da831e443f320f96a2a1f8b013f1c628747193d397918aaaff417f8e2f60a2df410
  | 6, 0 => 0xfb44649f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5a4ab79e2d5b92e849b3438c90b1ce
  | 5, 0 => 0x70012038062410e0008631906010002024004100010080100000880a
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_34 roots_34 5 s ws hint
  | 1 => checkCutEntry dom_333 roots_333 6 s ws hint
  | 2 => checkCutEntry dom_345 roots_345 5 s ws hint
  | 3 => checkCutEntry dom_347 roots_347 5 s ws hint
  | 4 => checkCutEntry dom_365 roots_365 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_366 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_333 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_345 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_347 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_365 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_366 goalM u ys) : RunD dom_366 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_366 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
def RootG (s : Nat) := ((roots_366.map (· &&& dom_366)).sublists.all
  (rootCheck dom_366 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_366 roots_366 goal_366 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_366

theorem low_366 : Lower dom_366 roots_366 goal_366 7 := S_366.noCircuit

def dom_367 : Nat := 0xcccccccccccccccc
def goal_367 : Nat := 0x44ccc84444c0c0
def roots_367 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_367 : Lower dom_367 roots_367 goal_367 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0, 2, 6)] (by decide +kernel) (by decide +kernel) low_366

def dom_412 : Nat := 0xcc00cc00000000
def goal_412 : Nat := 0x4400c800000000
def roots_412 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_412 : Lower dom_412 roots_412 goal_412 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000000000, 34, 38)] (by decide +kernel) (by decide +kernel) low_344

def dom_441 : Nat := 0xf0f0f0f0f0f0f0f
def goal_441 : Nat := 0x40f0a04040000
def roots_441 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_441 : Lower dom_441 roots_441 goal_441 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 16, 18)] (by decide +kernel) (by decide +kernel) low_366

def dom_460 : Nat := 0xf000f00000000
def goal_460 : Nat := 0x4000a00000000
def roots_460 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_460 : Lower dom_460 roots_460 goal_460 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c00000000, 48, 50)] (by decide +kernel) (by decide +kernel) low_344

def dom_529 : Nat := 0xff00000000
def goal_529 : Nat := 0xca00000000
def roots_529 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_529
def pairsG : List (Nat × Nat) := [(36, 38), (34, 38), (32, 33), (37, 39), (34, 35), (37, 33), (32, 35), (32, 38), (34, 39), (36, 39), (36, 33), (37, 38), (34, 33), (37, 35), (32, 39), (36, 35)]
def r1sG : List Nat := [0x24, 0x22, 0x20, 0x25, 0x22, 0x25, 0x20, 0x20, 0x22, 0x24, 0x24, 0x25, 0x22, 0x25, 0x20, 0x24]
def r2sG : List Nat := [0x26, 0x26, 0x21, 0x27, 0x23, 0x21, 0x23, 0x26, 0x27, 0x27, 0x21, 0x26, 0x21, 0x23, 0x27, 0x23]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x252525212121]
def goalM : Nat := goal_529 &&& dom_529
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd942fcfbbd3d9148
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000000cc00000000aa000000005500000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xae2911122828d7d7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4b8bebdbf77c0883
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_529 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_529 goalM u ys) : RunD dom_529 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_529 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_529.map (· &&& dom_529)).sublists.all
  (rootCheck dom_529 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_529 roots_529 goal_529 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_529

theorem low_529 : Lower dom_529 roots_529 goal_529 4 := S_529.noCircuit

def dom_543 : Nat := 0xff00ff00000000
def goal_543 : Nat := 0x4400ca00000000
def roots_543 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_543 : Lower dom_543 roots_543 goal_543 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00000000, 36, 38)] (by decide +kernel) (by decide +kernel) low_412

def dom_544 : Nat := 0xff00ff00000000
def goal_544 : Nat := 0x4400ca00000000
def roots_544 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_544
def pairsG : List (Nat × Nat) := [(36, 38), (34, 50), (52, 54), (34, 38), (32, 33), (37, 39), (34, 35), (48, 50), (55, 39), (51, 50), (37, 33), (55, 54), (49, 33), (51, 35), (34, 54), (32, 35), (36, 54), (32, 38), (34, 39), (32, 50), (48, 54), (36, 39), (36, 33), (37, 38), (49, 35), (51, 54), (52, 38), (34, 33), (53, 54), (52, 50), (51, 39), (48, 33), (37, 35), (53, 39), (49, 50), (53, 33), (55, 35), (51, 33), (55, 50), (55, 38), (32, 39), (32, 54), (48, 35), (49, 39), (37, 54), (36, 50), (36, 35), (48, 38), (52, 39), (49, 54), (52, 33), (53, 38), (53, 50), (51, 38), (53, 35), (55, 33), (48, 39), (37, 50), (52, 35), (49, 38)]
def r1sG : List Nat := [0x24, 0x22, 0x34, 0x22, 0x20, 0x25, 0x22, 0x30, 0x37, 0x33, 0x25, 0x37, 0x31, 0x33, 0x22, 0x20, 0x24, 0x20, 0x22, 0x20, 0x30, 0x24, 0x24, 0x25, 0x31, 0x33, 0x34, 0x22, 0x35, 0x34, 0x33, 0x30, 0x25, 0x35, 0x31, 0x35, 0x37, 0x33, 0x37, 0x37, 0x20, 0x20, 0x30, 0x31, 0x25, 0x24, 0x24, 0x30, 0x34, 0x31, 0x34, 0x35, 0x35, 0x33, 0x35, 0x37, 0x30, 0x25, 0x34, 0x31]
def r2sG : List Nat := [0x26, 0x32, 0x36, 0x26, 0x21, 0x27, 0x23, 0x32, 0x27, 0x32, 0x21, 0x36, 0x21, 0x23, 0x36, 0x23, 0x36, 0x26, 0x27, 0x32, 0x36, 0x27, 0x21, 0x26, 0x23, 0x36, 0x26, 0x21, 0x36, 0x32, 0x27, 0x21, 0x23, 0x27, 0x32, 0x21, 0x23, 0x21, 0x32, 0x26, 0x27, 0x36, 0x23, 0x27, 0x36, 0x32, 0x23, 0x26, 0x27, 0x36, 0x21, 0x26, 0x32, 0x26, 0x23, 0x21, 0x27, 0x32, 0x23, 0x26]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x252525212121, 0x313131212121, 0x333333212121]
def goalM : Nat := goal_544 &&& dom_544
def NN : Nat → Nat
  | 3 => 9
  | 4 => 254
  | 5 => 438
  | 6 => 93
  | 7 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdfb3fecba9c2a6f7a84f842e8b9b7dff8a10d46f7eb4f565247f7dec19b02046000c7eab
  | 4, 0 => 0x3bd001523a3a13223747933b36ea534d353e7670353bb47932a0755f2f3ff4392f0423882cd7b2802c9bc6f52b60f09b2af452492ab2ee112aae780729c331ee267d920926085a4824d7437524b7d7ab22c1ffcc21f4b67320f9d1f8201ba3981fa6807d1f899f921f440b341ef234ea1ed8dac51e0833631bf5c3991b6c02d81aa29dda15409e991501d12213282f511321b85412c3ddff12aa83da10027a810f5fe1c10e31920b0dd9cc320b25121e0a2985520a08ed770a0387a7086bef4a0858ea41084bbc0607ff83d907d006d405f0a888050eec720441c15a0427dd0b030f953002ef83940223e709015bd7c5015a51e00102800d00f8fb790042982a
  | 4, 1 => 0x8710dde685ace167855347de852d6cfb81bb1df47ef07db57dae9cf97c9feb1a7b49b7fe7a39d0d77941587578f18adb7698b21275cc22cd7363fa8571fd986470e674c86fd10c676f3a97eb6e61bdec6a0b69a669a79c1e67c48faa67bec33a67075895657b9ed162ca08f1617b115760f324275f893a205c8c8af45c6a11a559a2a1f859327ac658d1e10e5853ecb6580454de570427a956d365c856a77c695606e6eb558bb50f556824535283b81e4f7af2bd4d74bd304d2450cc4d14bc6b4cdb00504c58a7c749a76b2c495c033c47befc79472cf8734425a6cd43b27b7e426810c5416b6f91414d9683401f21ad3dfc54693db8da363caae8c53ca52a03
  | 4, 2 => 0xcc1e70cacafc4c99ca459fdfc91373b5c8a5a601c6ef6b80c56084edc4e4cfbbc3f601efc34c16e9c3185d4fc30e52f7be1748f4bd2507f0bb14faa5b9ae25bab8f57ca8b8ae2430b7eb1f2fb692408bb435f252b425a274b3f7fea5b159daf7ac3a51d6a9963975a81023e6a59921d0a550545fa2a246fea1c0b125a1bae4b5a183c8e3a1262429a05017499fbc5d699e63934e9cc62a6c9b7732d29b1d3e959ac2ca639921fd74985946059755e06c96bbc38795fa2b8e9581af0f952a7dc794d2eaa392d8313592500e3192224f4f91f01b33915223c7910049248e9f4a288c6f4b168bcae55b8b86108e8b7191ad8b6463728b5d5c058ae8ae4087be5ebf
  | 4, 3 => 0xfe47a79efe42ce80fe1e8118fde9bfc4fd7ce019fd483864fd147ecafba52537fb5b5f06f9fce96af7b1353df74edc09f721296bf6c12ca9f67beafcf57326a7f488219df4676c8ff3aa4735f2aa45abf29fa57af1e740aaf0f830cef0b6cc96f0b2568cefc71073edce927fec9cfd9fec81708eeb55fc72e7f894f8e6fdb07de6367351e5dd564fe58d7e17e48875abe3925af0e113604adf95434bdf5e0accded282aedd003179dc9e6879d9b87ee4d9aed71cd99c1a2ad955a298d897ab45d6ee9364d6065906d42b6638d39d12c0d37844c1d1f03f10d128f0a3d007662ccf7dd08acf269f42cecf8d0ece4f9a8bcdd3e559cdaf730d
  | 5, 0 => 0x24b7d7ab23f192e223e53ffc23d0f0d52354c54c217a3c4b21468b5f208d904420107a591ef234ea1e4588831e2bf0211e25c0021dc5fba11cd102c61cab5aee1c0ac5701a4ad7981a44a779191749ea18cb6d861803fd9c17956681170910b9167ea2de1664f96b15305db614178a0813c3a47c1373753c12eb3ed6128debe911fb2e6f1168084011098dcb10e94db40f8ab0670f283eec0f2173b10dd9cc320d30d6f80c358bae0b99f9720b2e53270b0b54cd0b05d3370aefa7a30a591aac0889129d07a5c0d906d9319405fead270574d0980545b20c050ed4f10441c15a02fdaa4b02a908880290fc3b01b35c28013f730b00de1b2e00b4bb33003df1a7
  | 5, 1 => 0x4b1ba7344a4333684a11490b49c9f9ed491d952c48cae8a84830e92547e8ab0e47befc79472cf87346adb28f4631ad2945e8e16445c89a3544ebc91e44124ce343d3522143931b6643179f27412bb1713e3404ff3ca52a033c73e4d33a8932913a3a13223973ce59390dd9d93849b4cc38244d9637a5a0003766b94b374a642236cb97cd3641922935d4eaec359a33043592b5d0340f7f3a32dbfdaf32cdbfec326dcbc23231d1c03222fc5a319a1cf3312d8d9a30e3bbd8300f482b300720892faf7c122f311f252eec6c332dd5ca212d0fdbba2b7f7d562b61baba2b472f452ab2ee1128ca6eab27c5252627918acd26d82004268394af26378c8e258d18a5
  | 5, 2 => 0x6c2df33b6b9767746af956db6adfdd536adcb7696ac58dab6a6953466a580cd66a0b69a669fa3281692d40a068c348d667c27a8e66f1251f669636436663856c653874ff6296879b61dd6c0361211d1a6117273a6033ae095fa243cc5f35d85b5ec299af5e7b626e5e3637af5db2a1c55d360eb15cdf0d5a5bfe0a135bfba3e05bb2d81b5ba2b0e75b5e318d595a3b8b58c5393f58bc62935778ecac56a77c69560cef6d55af151855826a0755792302555a7bf254b3349b54a328ad52db79b952ae9783516ee9a850fb583d50e149f54f94d9314f34e3ae4f1461064e85308b4e13ab834e130cdd4ddadebc4dbfc5f74d6f96b74ba946e74b6429bb4b572663
  | 5, 3 => 0x9978fe119849459a97aec34097350f2595fa2b8e959ed262934a1de19280104a91a054a590e13c799090c59690411cae90136a108ff8b4878e9f4a288e06de4d8c74caf28b6f03a58aecf0e889f1d9008912317c88e183ec87d70037869f01b1861ebb4f855347de846ad42a841d18a9840d6a8683f6c29a83c61b6881e4cc8981bf655380fd7a8980a9d40a7fc4bbb07eb166947d0167627c961f107c602cfa7c51ba0e7bdea4357ab59f0e7a0a77e7788783f07830267a7743821876dcd4ff760eca3d75c734c875b665be756c3a837548e75e7485540c73d76cf67221d34a72206f117168cd4e703db3a46fa512b06d99a5b46d5777e36d50dc6a6c69ed3d
  | 5, 4 => 0xbc0246b7bbc58e18bbbb86cebb048d4eb9e43f39b7e4758fb7770c39b65c4e75b642a309b4ee0007b4b1c089b3d27104b1de83b0b0e6dd89b0d8f67ab084dccdb0062241af685bfeae5fd6b1add38e71ad8adfb2acf6a0bfacc20991ac577529ac305bf6ac1df4c5abca6776abae7fefab15f1dbaa4ddc2eaa4548f7a9cd0fb3a9a1342ba9141498a8a4f2c4a84f436da795c72fa6cc0cd7a66be362a59921d0a509898da4b8d8baa4ab11b2a46574c1a41154d2a322f1a6a2ea6791a2df5003a2bf6a51a2419b69a138fa5ca09257bea06cf088a03395b89f3ea0d29eb05f229d3401ff9c270b729bfb4d209b1d3e959a31b3b099a0f145999e65479990121f
  | 5, 5 => 0xdd994506dcdb717edc68d7f0dc0d2f48db932b4bdb447d1edb36bb2ddb351bd7da691203d9201309d8c7bc84d8ac809dd7637ab8d70d6c50d69e1024d66738afd6174809d5976aa8d52c1d71d41dd9a0d3ddaab7d3751f8cd32c53c7d11b8b51d077acf7d05d4a4ed031cbdacec5e8fdce5cc8c6ce1ee6c6ccdd1019cc98d137cc8119a6cc7c31c5cbf4870dcb78af1dca459fdfc9a7b4e9c802ffc8c7f83e10c72af44fc6e1f9b3c670ec6dc63616d9c58d272fc56b2520c4e91263c446ad05c3edfa7bc3a52eb6c3185d4fc2dda567c2c09776c1fa52adc1b54af0c18b30d9c000c7efbf9f4fb3be70fffdbe272e3bbe193a24bdaa1850bd52ba8ebd2507f0
  | 5, 6 => 0xfe42ce80fddaa114fda97e85fccf7652fbb16c6bfb9e1189fb969455fb3f92fefb18786dfa944ecdfa8f0657fa1152c7f9616f17f8d19e71f8ba1d65f8234fb6f79dfb78f74edc09f721296bf5c1af93f3e060b4f3633bbdf29fa57af0b6cc96ef99bd0eef8f9a87ef77a973eeea09c0ee8c34eeedf84828ed308010eb79aa12eaf7413deae2ff04eabbb630ea80fe48ea000fb5e958a3d1e77e1ad0e6bfaba4e61458dee5aaa16ae4f6136fe4964756e3a59f98e2a7e62fe293b087e06804dde04eb61de01f3918df95434bdf4c7095decf4c0bde576d2f
  | 6, 0 => 0xc2c09776c23a9c61c11c56f2bfec9e7bbb29e853b97bb18fb8341e77b7e4758fb3345e95b29049c9b084dccdacf6a0bfac0f4398a1add0c89ee6daf9940ab912929cafbc9280104a8e947e008e06de4d8dd8b2f8895f80fb88c475fb8622c0b583733eed7a51f06472fa7f446ec2f33f6bb5a5c461dd6c036117273a60b132ba5d360eb15bb2d81b58dedf205579230251265f1c4e85308b4b7449b648e9e4404830e92545e8e1644055cee93aa0116d3a3a132238ace6ac37d91b9e36cb97cd2ffe110627e14a8825553b482339ed3622e2ebdf2237a7ae1fc6a8971ef234ea1e6148d11bb2f39d1b7d018716d5a43514890f10131d02f30a162b68003df1a7
  | 6, 1 => 0xfeb0c531fccf7652fb18786dfacfaca8fa0967dff6284f56f213bff4f14b0dcaeece4d30ee6b63a7ed308010ec8c6b44eabbb630ea80fe48e7777130e61458dee5ca871ce4f6136fe4668a5be39428e1e2f91b39e1dc24e5e12329cae04885fedba128acd32c53c7cfbdd872caf490b3c6e1f9b3
  | 7, 0 => 0xfacfaca861dd6c0331b9844927e14a88
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 44
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x803b3938029233563908378392138145363774538378291d3803b2936145363
  | 4, 0 => 0x5a48290a4705a46294807748324775a452945a48291b470684829480704529480553629448290d024705a5439480694836470291d0b47f70453945a5245394705a29234807748364
  | 4, 1 => 0x5852483945a523d2946b48290d470603f3948076482948052482945248390e47045290248039361d465391d0d470291d1948070472948070391e47848392f448362902480391d0d4
  | 4, 2 => 0x5a4536294706e4829480705529470654829448390b0a4706b452948075482944839120d4804e483945a45290d4705a392c48070482947048390e47040391946b4836294704939024
  | 4, 3 => 0x70391d0245a48290d4702d291d4705a3b3948048433945048290d48077483844839190a46748290d448391b194827048294704533294705a3f2947048290248077291d47048290f4
  | 4, 4 => 0x8066482947370291d48070492948036291d4704839124705a452948070291e481704539480291d0d48380483148045423945a55290d48180483648270391d4705148394706b48294
  | 4, 5 => 0x804e4829470563d3947048391a47048391547040291947045393845a48290747067482947f704829480423d294704929024482a0d0b4704839034804d4829470603f294705a391e4
  | 4, 6 => 0x705a3b2947065291d48048432948045393148070291d48248423947067391d44842390247048392e4706448294704839114706c48394766d482947048291747067552946048290d4
  | 4, 7 => 0x705a291e470613d2145a291d0d48070291c47048291247056453948170452948380483648045422948070403948079483945648393647064391d470291d0246f523d3945648390d4
  | 4, 8 => 0x48393102470391d12470482915480483908473482902448390d0c470453829448290d0b480482b2947048391345a3d391b48048390a48070463948048291f4807745394706b291d4
  | 4, 9 => 0x807448294765a291d4717048394391d0d0b470392d214704829114706c482944829190d47848393246f524539480523d3948077482148248393148048422945a40390d47060391d4
  | 4, 10 => 0x7048390c4705a392048048390645248291948070402944829250d4806148364774839024391d190d4804539364704529194807748394706f453948045390d47067291d4484229024
  | 4, 11 => 0x8048290848248390d480704539448390d024705529194806948314807046294807745294727048394776b483946548390d4804831294805245394705a40394735248394706145394
  | 4, 12 => 0x5a29230d48077482847065473947045390248039311d470564829448390a0948248393648070473944839360245a40290d47060291d4826348394705a46394775a45394674842294
  | 4, 13 => 0x706b45394807548394291d190d45a48292645a45390d45248390248045362948042291d4807748294483e290d48270473947048390048045290d4291d0d0b45a48220d47348290d4
  | 4, 14 => 0x7056393244834290d4704b291947f48390d4706145294705a29204827048394804829064705a3f3947048390248077391d47048390f46f52482948074291d45a4539364774829024
  | 4, 15 => 0x7053483948048362945a482a0d44839170d4805739084776b482946548290d4806a482947f4839364706f482947048390148048290d4705a402945a5452394
  | 5, 0 => 0x807048291d570645a48395705a482902580706d482955a48290d045807c70483257a5a484239500807045294807039291d500706b48394704f4829195705a48391750073704829470655a48295705a5539295005a48390d4
  | 5, 1 => 0x70655a391d570614839195695a48290d570482919185705048390d5775a48290d5705a48390650070291d19400705a4539480705a391d5807048290d570615a483657c706548325705a3d291d5807048393855a483a290d5
  | 5, 2 => 0x7f704839480704832295705a48312957e704829195706b5a4829570674839325705a2f291d5705a574539570504839365705a48442957b705a4829570484239195705a48413957048392119570615a4832580704836295
  | 5, 3 => 0x70654829470696548325705a48391255a48291d0d5705a48290855a48290d0656d5a48290d57c5a48320d570654832295008070482945a39291d0d58070694832570695a48315807048292457048392f2d500706748394
  | 5, 4 => 0x705c5a291d5705d5a48395804842392955a4836290d55a57390d08500706448394705a39311d5705a573d2950070482902480705748295706548391954839290d0b5706448393257067574839570605a4839500704839174
  | 5, 5 => 0x77705a4829583807048395007065391d470615a291d55a4832290d5483929190d58070564839570675a482957061483d395705a4c483957a5a483931581807048295706539321d57c705a391d5008070391d470615a48275
  | 5, 6 => 0x74705a291d5706d6948295704839321257048393119575705a4839500706b482945a4a48290d581705a48395005a48290d4695a48320d55a4829240d5705a42291d5805a4842395705a29211d58070482927570482919165
  | 5, 7 => 0x807a7048395706748362950070604839470695a391d5705a48290657065483d3957c705a4832577705a391d50070483912400705a452947c70483919580705a291d5705a39291d570615a40395807048382955a5748290d5
  | 5, 8 => 0x5a4829270d570655739325705a48291457a706548395807048392f5704839290b570654839355705a48290d5704842291955b5a48290d5705a4839385705a4841295704829211958070573932570614829195005a391d0d4
  | 5, 9 => 0x70483929195705a4840395705a553629570695a48365827a70483955a52483919577705a483650070674829400765a48294005a5248294705a4832045705a4836295706548392f5705a57390850048390d0b4706a5a48295
  | 5, 10 => 0x805a48393157048391917500705a48294004839190d470695a4832570605a48295705a391d0d577705a4832580704f482955748390d0b5705a59291d577704839195705a4832295007050482940080484239480704829195
  | 5, 11 => 0x705a4c48295706d4829245574839190d57c705a291d55a48392f0d55a48290d0b57e705a3921576705a48295008070291d4705a5248295705d5a482958070484539500705a552945a5739320d5705a39361d57a5a48390d5
  | 5, 12 => 0x70654842395705a5648395705b5a48295704839190d5807e704829581705a48295775a4842395705a3d39215805a4842295705a48372958380704829580704839215807061483957a5a4839365705a33291d57061483d295
  | 5, 13 => 0x80775a48395706548393057c70482919570615a40295705a392f2158070483d295005248391947048393619577705a4827570625a48395705f5a483955a4f48290d58077483929575705a482955a4829190d5705a4e48395
  | 5, 14 => 0x705a4843395705a39271d55a4839210d58070483902500804839314615a48390d5705a4838295705a3c291d5705748390b5005a291d0d48048393231570483932195007060482948070654839570695a291d577705a291d5
  | 5, 15 => 0x805a48390d55a483d290d5777048291958048393629500804842294705a48402957c705a321d5705a48392f582706548395705248391957e5a48290d5804839290d5705a40392956f5a52483950048290d0b47a705a48395
  | 5, 16 => 0x8070484529570615a4821570483927195705a36291d5805a4839365705a4832105655a48390d57048391910580704539295706f5a4839570655948395004829190d47370483929500705648394705a291d0d570694829195
  | 5, 17 => 0x807048292157c7048321957c706548395705a32291d5807061482957039291d19580705a45395008077483947e705a422957d705a48295705a4d482957e705a2921570665a48295706548393157048290d0b5807c7048395
  | 5, 18 => 0x705a4829185704829190d58070573d395775a4842295704839322d500705a291d4705a423d2957048291d19570695a321d5705a3d29215705a29241d5705a4845395706548393358480704829580704842295706d4829195
  | 5, 19 => 0x5a482b290d58070694839580775a482955a48390d0a580777048395807048392957c705a482f570483629195007048290b4805a5248395705f5a48295006f52483947048291914580704839285705a4e4829570615a48395
  | 5, 20 => 0x8070482902570483929025006548390d4615a48290d500704829194706948321955a48390d0857069654839500706f4839480483936325654839320d57c5a48390d57048322919570654839295008048390d400705a40394
  | 5, 21 => 0x5a484236295705a482f295005a48391b45a48390d045008070453945a573d390d57a705a48295706b4842295805748390d570655a48395705a4843295705a48352955a4842290d5705a29271d55a4829210d500804839364
  | 5, 22 => 0x7d705a57395706b4839295775a48390d5807057453950070391d194805a48290d55a4839290d57370574839579705a4839570695a482f58070594829582705a48395005a48390a480574839365705a483902570574829195
  | 5, 23 => 0x705a392f1d5807c7048295705a48443955a52483933583705a48325005a523d3947065634839570482927195805a48362957a705a391d50080524839470482919105706548390d5695a48390d570654841395705a4829165
  | 5, 24 => 0x5a48390d0657065483912570654839325705a484529500807048394705c5a48295705a482b295705a48390a5705a48291f580705a4529580704839325705a45392950080774829480704833295706b5a4839570654839365
  | 5, 25 => 0x8270483940070483902470674839295705a523d395705739321957a70483919577705a4821582704839325705a48422955a5948290d5705a4839055807048292850070654839470615a48295705a291d195705a4839085
  | 5, 26 => 0x5a4839320d5005048390d480705a482955a4833290d570574839025705e5a482957a705a5739570675a4839574705a482957c5a48290d581807048395008048290d400705a4029480706948295807770482957048392f195
  | 5, 27 => 0x804836294705a57392f5705a39211d577705a483955a48290d08570615a391d5
  | 6, 0 => 0x705a52483950000705a48394705a57483936600705a4839325000070504839400705a4833295007c705a482950000807048294705a5748390d600005a524839400705a4839365705a48393632600705a48390d500705a5948295005a5748390d500005a48390d4
  | 6, 1 => 0x705a48322950070483929195705a483d3929600705a48362957e705a483929600705a48290d500705a48291d500706d5a48295007c705a4832500705a39291d500705a4839275705a4f483929600005a48290d40070695a48295705a4839291960077705a48295
  | 6, 2 => 0x7057483919500705a48392f500705a5739325007a705a48395705a4839322f67a705a48393260000704839194705a48423929670615a483929600705a48292750000705a391d4705a57483919600705a57482950000705a482940070695a4832500705a4829245
  | 6, 3 => 0x70482919470655a48393260080705a4839500705a483d295705a483933296705a483932306007e705a48295008070483929500705a484239500705a48392150070615a483950000705a291d4705a59483929600705a4f4829500705a482919580705a4839296
  | 6, 4 => 0x70615a48295705a4839290d60070654839325007c705a483950000807048394705a4839291d6705a483933326705a595748396706d5a48392967c705a483932600705a4839315705a483932316005a4839290d577705a483929680705a57483960070655a48395
  | 6, 5 => 0x70695a483950077705a483950080705a4829500705a483929570695a4839326705a483932296705a57483933600705a573d3950080705748395705a48393629600705a484229500705a48292150000706548394
  | 7, 0 => 0x705a483929500705a48294705a574839500705a48394
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3000f0000000001000f000000000000ff000000000000f8000000000000f0000000000000ee000000000000e0000000000000cc000000000000af000000000000aa00000000000077000000000000550000000000001f0000000000000f0000000000000e0000000000000700000000
  | 1 => 0x3300ff0000000033003f0000000033003300000000330030000000001100ff0000000011001f000000000f000f000000000f0000000000000e000e000000000c000c000000000a000f000000000a000a0000000007000f000000000700070000000005000f0000000005000500000000
  | 2 => 0x770077000000007700700000000070007000000000660066000000005500ff000000005500f5000000005500550000000055005000000000550000000000005000ff000000005000f000000000500050000000004400cc0000000044005500000000440044000000003b003b00000000
  | 3 => 0xc400c000000000c000f000000000c000c000000000bb00bb00000000bb003300000000aa00ff00000000aa00aa00000000aa00a000000000aa008800000000aa000000000000a800a800000000a000f000000000a000a000000000880088000000008800000000000080008000000000
  | 4 => 0xdd00dd00000000dd005500000000dd000000000000d500d500000000ce00ce00000000cc00ff00000000cc00cf00000000cc00cc00000000cc00c800000000cc00c400000000cc00c000000000cc008800000000cc004400000000cc000000000000c800c800000000c400c400000000
  | 5 => 0xf5005500000000f5000000000000f400f400000000f300f300000000f000ff00000000f000f000000000f0000000000000ef000f00000000ee00ee00000000ee00e000000000ee00cc00000000ee00c000000000ee000e00000000ee000000000000ea00e000000000e000e000000000
  | 6 => 0xfe00f000000000fd00f000000000fc00fc00000000fc00f800000000fc00f000000000fc000000000000fa00fa00000000fa00f800000000fa00f000000000fa000000000000f800f800000000f800f000000000f8000000000000f700f700000000f500f500000000f500f000000000
  | 7 => 0xff00e000000000ff00cc00000000ff00c000000000ff00aa00000000ff00a000000000ff008800000000ff007700000000ff007000000000ff005500000000ff005000000000ff004400000000ff003300000000ff000f00000000ff000e00000000ff000700000000ff000000000000
  | 8 => 0xff00fc00000000ff00fa00000000ff00f800000000ff00f500000000ff00f000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9028f04891ed0da1008700881ec0da200730108efc47b200700100e10421200700100e1042120010010884446a20010010080042000000000804404a2001301088ec47a200100100800420200730108efc47b0006300086fc05b0006300086fc05b0000300080ec05a00000000804404a0000300080ec05a
  | 1 => 0xf5fff0fbdffd4fff5fff0fbdffd4fff5fff0fb5fb94b5f5ffc0fb5f114a5705f701acffc4ff505e700ac7fc0df9228f24cb1ef2da9228c24c310328082208244b04724a02000204a04624a8220b244b0ef25a8220824430032009028f04891ed0da9028f04891ed0da1008700881ec0da1008700881ec0da
  | 2 => 0xf5fff0fbdffd4fff5ffc0fb5f114a565d700b34e10425a5a180f1984546a705f701acffc4ff705f701acffc4ff505e700ac7fc0df505e400a47100855058400a410008460573012cefc47f605700124e1042540560002461000500000000804404a0006300086fc05b00000000804404af7fff2ff7fbb6b5
  | 3 => 0x8000d00000090028070d100e10d2108000d000000900ffffffff7fbbfb5ffffffff7fbbfb5afa7bff5befff7bafa18ff53803f20afa18ff53803f208fa08fe53003b008fa08fe53003b002f810fb52802f202d870db10e10d212d810db10800d200a000f042002b000a000f042002b0008000d000000900
  | 4 => 0x5a5e7f0ee7febdf5a5e7f0ee7febdf5a584f0e6102b84585e7d0ac7fc9df8a208f44b047b4a2a073f14aefef7b0a003f04a0eeb5a0a000f04a046b4a0a000f042002b000a000f04a046b4a0a000f042002b000a000f042002b000a000f04a046b4a0a000f042002b000a000f042002b0008000d00804494a
  | 5 => 0x5dde7dabc7fc9df5dd84dab41009846dd70db3ce54d6ffdfffdfb5fb9db56dd73db3cefcd7f6dd70db34e10d254dd00da340009049fa8ffedb1efbdaafa18ff5b847f6aafa18ff53803f208fa08fe5b047b4a8fa08fe53003b008fa08fe5b047b4a8fa08fe53003b00afa18ff53803f202d810db10800d20
  | 6 => 0xeff78ff77e13f257fdf4fbf6f12fa56fd70fb7ee56f6f6fd70fb76e12f256fd70fb76e12f254fd00fa76002b04eff78ff77e13f25eff78ff77e13f25eff78ff77e13f25cff08fe77003b046fd70fb76e12f256fd70fb76e12f254fd00fa76002b04fdfffdfbdffddff7ddf7dbbcffcdff7ddf4dbb4f10da5
  | 7 => 0xfff9cfff7903fa4dff8cfeff147bcedff8cfef7103b84fff9cfff7903fa4fff9cfff7903fa4dff8cfef7103b84fffffffffffffffffffcfff7f13fa5dffeffeff7ffbdfdffecfef7713b85dff8cfeff147bceffffffff7fbbfb5dff8ffeff1efbdedff8cfeff147bcedff8ffeff1efbdedff8cfef7103b84
  | 8 => 0xffffcfffff57fefffffcfff7f13fa5ffffcfff7f13fa5fffffffffffffffffffcfff7f13fa5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4c444398940b4504c444398940b450dedcdbbcde6b579d69cd9345a6a169929898244a60129dedcdbbcde6b579929898244a60129d69cd9345a6a1695c54d3bc964b5705c54d3bc964b5708ac80a88cc214198288080048200094c444398940b4504c444398940b4504c444398940b450084002888401410
  | 1 => 0xdedcdbbcde6b5794c444398940b450084002888401410000000000000000dedcdbbcde6b5794c444398940b4506d4647da948b6d22102044200802826d4647da948b6d265064552108a2c24c444398940b4504c444398940b4506d4647da948b6d2294206ca84816926d4647da948b6d2210204420080282
  | 2 => 0xabeb2ecbedb5e9fa3ab2c4369b4a8f82a92801693480dabeb2ecbedb5e9ffffffffffffffffb3bbbc676bf4bafa3ab2c4369b4a8fa3ab2c4369b4a8f212324432194a86defdfbbdff7fd7d92b9b8256b7492d82a92801693480df7bffd777bfebefa3ab2c4369b4a8fa3ab2c4369b4a8f4c444398940b450
  | 3 => 0xb3bbbc676bf4baf92b9b8256b7492d92b9b8256b7492d5c54d3bc964b570084002888401410dedcdbbcde6b5795c54d3bc964b5701010902402401205414d134124a1600000000000000005414d134124a160929898244a601291010902402401205414d134124a160000000000000000101090240240120
  | 4 => 0xf7bffd777bfebefa3ab2c4369b4a8f212324432194a86b3bbbc676bf4bafffffffffffffffffffffffffffffffffffffffffffffff7bffd777bfebeff7bffd777bfebefb3bbbc676bf4bafb3bbbc676bf4baf7537f57733debe6a3ab2c4369b4a8f212324432194a86d6bdf9357b7e96db3bbbc676bf4baf
  | 5 => 0xa3ab2c4369b4a8f212324432194a86b3bbbc676bf4baf9af9baadef75d3ddefdfbbdff7fd7d92b9b8256b7492d0021200121148046d6767dbb59fed6fffffffffffffffb3bbbc676bf4baff7bffd777bfebefb3bbbc676bf4baf6d6767dbb59fed6212324432194a8692b9b8256b7492d92b9b8256b7492d
  | 6 => 0xb3bbbc676bf4bafb3bbbc676bf4baff7bffd777bfebeff7bffd777bfebefb3bbbc676bf4baf212324432194a86defdfbbdff7fd7dd6bdf9357b7e96d92b9b8256b7492d002120012114804d6bdf9357b7e96d92b9b8256b7492d002120012114804bbfbbeefeff5fbfb3bbbc676bf4bafb3bbbc676bf4baf
  | 7 => 0xb3bbbc676bf4baff7bffd777bfebefb3bbbc676bf4baf7d77f7ffb7dfff63133b46723d4ba67537f57733debe6abeb2ecbedb5e9fa3ab2c4369b4a8fa3ab2c4369b4a8fa3ab2c4369b4a8fa3ab2c4369b4a8f296326cba595e966d6767dbb59fed66d6767dbb59fed6296326cba595e96212324432194a86
  | 8 => 0xf7bffd777bfebefffffffffffffffff7bffd777bfebefb3bbbc676bf4bafb3bbbc676bf4baf
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x28410000a1020002840400061040001840800061010001440800051010000841000021020000840400000040000000c0000002000000040000000
  | 1 => 0x2300520200234410004910100120408000e104
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 56 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 133 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 133 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 133 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 133 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 133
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
  | 3 => 1
  | 4 => 164
  | 5 => 377
  | 6 => 39
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x9f6a27b5
  | 4, 0 => 0x5273299b5179fac251613a8a4e053eb74dc23d444c3340914bc4f61a4b5726634b314b804a11490b49f2488f4813ee6f4689dd554658c7ba44b078e7410bee9b3eaca3ef3c27a8913b32920a3708be9335d4eaec30c32acf300f482b2dc659132cfcc6832b7f7d562ae4405c2961e2a128c7fa6a27e14a8826d0f4c523e0f14022e2ebdf226df02a21eef9091d8ccdce1cab5aee1c10cdf21c0ac5701bb2f39d1b8f93941b82e25e1975fd82170dbbc9160f8730141427bc12deded5125c864c11008d5a10a8e7e9107d04030fab49b10e17ccf40d30d6f80b19fcab0832784f05596da203dc247502ab24a902a90888028a3e2f013f730b0136708f003df1a7
  | 4, 1 => 0xbb42e655bae2ea8eba8c0022b9b77f8fb98eefc7b6f01ae0b642a309b3a578b3b2a0dc24b2323d04ae092d6bacf6a0bfa7f84216a7173ecfa0c849d49f9ff8af9f5161859c95a91699b17046985d6f0e93b3519293a4f62a9312bc148ea984868e1c82998d729a5a8c92a2458a8ee4238912317c89094ff488c475fb87f37aae862f620c840d6a86827b2d9b80e6c9138085fed07c46818e7b0810167a2710ff76cae77d72fa7f4470a64d6170182aa36e14026b67c27a8e6723fa2c644a9f056414047461dd6c0361211d1a6016738f5bfe0a135b9423a359a8d4af58abc45457f3f9b85754a2cc560cef6d55af15185515935e54a328ad548769a7529680ca
  | 4, 2 => 0xfeeba5c0fd4b71c0f508020df164cf20f0a0c4bbf00f7708eeee375fec4159ddec2e5e7feabbb630e93da8f4e51ea226e4f6136fe4ba2601e1f9a21edeaccb0fdbc8fb55db05afa7d92596d9d8c7bc84d691ca91d3ddaab7cb12caf7ca2bbb90c818a414c7af53ccc75fb64ac7435190c446ad05c2c09776c125fb03c000c7efbf787546bec40317bea88fd2bd52ba8e
  | 5, 0 => 0x28ae28dc27e14a8826d898ff26b5113f2618c037258b2d5e24c67834243a1634238eaf41237642e52339ed362237a7ae21ff8265219802282162101220f1ad1d20cfc9ee1fc6a8971fa6687f1e3b8e8d1ce0ded41c2b17f31b7d018718b27608185c4f85170b964b16ff36c2166662df15b2336014890f101416eb62131d02f312793ad71208fecc1178283b104711ed0f8b6bb20f6b43800f4eaa9c0eedc2c50d2e817c0d0861920c79c9920ae909670ad1b97f0a162b6809d730a60996f9eb087b6dc1085ab825065e01ce064023850549d150053f81ed0517ccbf044cc08603cd45df03660966034d533302bf6bda0277c3580189ab7a0176626400f8dd4a
  | 5, 1 => 0x552f602454e0b62453e305975304ba7652da7a61522e393d5134af394ca2e0364c2d3f024c0520474ba59bcf4b7449b64a75b93949878d2d496764fb48e9e44044fcd9d844e52ae2430545e74142f57b411268a44073fd764055cee9400e566c3e48e2013dcd33af3d53e5b13d47609d3bba44433b85ccf53b4cc5e33af4fec539e781ec39bdb4bb390550dd38ace6ac379e92d4376cabd3360119ce35e31f913354baef32da7e3132adb27131fc738d31b98449319b45f930c96c30305dbd973025e23a2f6552662f3c151b2f2a6c672dce361d2dc659132d1829792cbb25a02c3743552a4e7d8a2a2c8aa32a1b1c392a0b574929a18a01297d9fab291efbc1
  | 5, 2 => 0x7fd84fe37ef8fb537e37fcfc7e3308ed7c46818e7b65c2ee7b3f16f67b1745c27a51f06479c2261579399e53792cc94277e2623577c9552a74abaf9974002e66736fc81d7348f4b072fa7f4472ec2a3f72c5e816725b53ae7209a61171ce45fb7051bab37049277c6f227a6e6eb255006e5321f26dfc209b6c7c8d716bfd5bf46bb5a5c46b1c240a6b0d68126a15335769268de268ee461667b1af4d66cc285966b7471b65d643d4654ccad864eab97e64e3adc764924b43643aefa964173db46285cd6c60b132ba5fec5ad55f93f0a45f874ed95e4d241f5e10d0795b2598175b17f2ff59a289fa5994bc69596e6de9586cc511570cec3256fa51fa5694a41b
  | 5, 3 => 0xb82e288eb6ceda80b5c659ddb5bb4a40b33e89a6b33cf1ccb3345e95b328eabdb2cae409b29049c9b26a4841b2323d04b17d8897b003ee3aae35ffecad45162bace84bbaab2e13f3a9a97e1da9888c49a8978f0ca70607aaa6a756ada66d957da5504f1aa42096a3a3792b06a1add0c8a1199ff39ee6daf99e3711249d5d4ee59c81eee79a39dab9999ddd7e980cf1f49635aa5f961ebc13945637c7941fe652940318fc929cafbc9284f82b9268e68c91471e968e947e008e5880878dfc1c958ddf27128cd69bdc8c39f55e8c06a6ce8b9105b489961f5788c475fb87983cb286dd68c9866e58d18629607d85f07d00831ad321826627158206253c80f21e57
  | 5, 4 => 0xe069b6f8e04885fee03fa476df1b286fddb5e478dd65b68edb15c16ed99c3031d9734a30d920e178d911505cd891ca6ed8350287d7ecd7d3d78745b8d765d681d6ed2c39d5d87861d5af56b9d57f05f2d549207dd45293e3d435fc34d42c2023d42282cfd4114d8bd3326001d1c82e6dd19dd7f7d10e3815d05cf931cf958073ce8cf122ce8667dece525942ccf28a8dcc44020acc028baccad2d335ca181156c9d12464c894dac0c8909f7bc81d8e6dc7435190c602c849c51b20b2c47236f6c1ef34e5c1945e2dc1829f15c136866cc11c56f2c0d98a44c0982d52c015ab1fc015314cbfec9e7bbe230ee1bc1df849b8ce71f1b8b41123b8a52d1db8341e77
  | 5, 5 => 0xff17422dff11b85efeb0c531fe6e5871fe4d9351fd6a97d0fd4e42a7fc0048e5fb7ec090fb5cc2e9fb32a7e7facfaca8fa8108f1f8b190f6f81f305cf8005212f629c0bff5d14dfff5b35a97f53ff3a0f50311c5f4bdc08bf493eff1f3d9a8a6f3d214a2f332aa4af31c07fef2826e46f22a4a09f06d83cdf0306928efbf61e2eece4d30eea155bded391347ed12d9edecc78c21ecc70584ec8c6b44ec4caf21e9d4cf5ae88f69a0e83b8633e7d71a83e74a69e4e6f58ba2e5ca871ce52a356ee51cb6dfe3e6b8cce3c9da26e384adc4e33d278ae2e4bd59e29ff645e0cc2873e071cad2
  | 6, 0 => 0xff092f62f9a3735ff8b190f6f629c0bfefa2c0dde9928dc6e83b8633d920e178d19f2751be230ee1bd0c9856b8b8e93c941fe6528fc8b6c1881036bd85f07d00857eabe97e37fcfc7d212e717cd2b9057348f4b067b1af4d64eab97e39d64ac731b984492d1226f72cbb25a026b5113f258b2d5e1b5061fc18c5fc86134431091178283b0eedc2c508e169230888fef204a7e6690289cab70001fa80
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2
  | 4, 0 => 0x1c86590a4d901c6134011d0d24364110cc00905208c6918a41881ad3006b148721465170dd201850
  | 4, 1 => 0x19952518c1908652c8ae188431964a0c8ae18dea30142308a6131438964619dc291421728c5a3821
  | 4, 2 => 0x92c7140869320699c87230c52329032a96219872a0823
  | 5, 0 => 0x290221064b294261046530001008631844630c661882308061014220b42830ca508da2294a168440
  | 5, 1 => 0x6980102641119a5514051184140c0d300ae18240918c008401584a0089d22a8a200401908c108121
  | 5, 2 => 0x1820114a100420100c6084228a82b90c21085a82a42330c212c80218945018422b840081451290d
  | 5, 3 => 0x1164190420080a272c25300611864011a45018c300826114012a8663044300020184420a8c130461
  | 5, 4 => 0xc6a51800288c36980e114290a0ca10c081b46a934030c8a10a8031000169841115c11984269465
  | 5, 5 => 0x708a1188461140a098010042a120601000600852014622802d1882d08001188a214801
  | 6, 0 => 0x801080221004100421100210842208421104210042100021
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_262 roots_262 4 s ws hint
  | 1 => checkCutEntry dom_412 roots_412 5 s ws hint
  | 2 => checkCutEntry dom_460 roots_460 5 s ws hint
  | 3 => checkCutEntry dom_529 roots_529 4 s ws hint
  | 4 => checkCutEntry dom_543 roots_543 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_544 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_262 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_412 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_460 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_529 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_543 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_544 goalM u ys) : RunD dom_544 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_544 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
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
private theorem z4_144 : ∀ i, 144 ≤ i → i < 168 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_168 : ∀ i, 168 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 216 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_216 : ∀ i, 216 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 254 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 240 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 254 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96))) (range_split (range_split z4_120 (range_split z4_144 z4_168)) (range_split z4_192 (range_split z4_216 z4_240))))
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
private theorem z5_432 : ∀ i, 432 ≤ i → i < 438 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 438 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 (range_split z5_288 z5_312))) (range_split (range_split z5_336 z5_360) (range_split z5_384 (range_split z5_408 z5_432)))))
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
def RootG (s : Nat) := ((roots_544.map (· &&& dom_544)).sublists.all
  (rootCheck dom_544 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_544 roots_544 goal_544 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_544

theorem low_544 : Lower dom_544 roots_544 goal_544 8 := S_544.noCircuit

def dom_545 : Nat := 0xff00ff00ff00ff
def goal_545 : Nat := 0x4400ca004400c0
def roots_545 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_545 : Lower dom_545 roots_545 goal_545 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00000000, 1, 33)] (by decide +kernel) (by decide +kernel) low_544

def dom_547 : Nat := 0xff00ff00ff00ff00
def goal_547 : Nat := 0xcf004400c000
def roots_547 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_547 : Lower dom_547 roots_547 goal_547 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 26, 27)] (by decide +kernel) (by decide +kernel) low_134

def dom_566 : Nat := 0xffff0000ffff
def goal_566 : Nat := 0xcfca0000c0c0
def roots_566 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_566 : Lower dom_566 roots_566 goal_566 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 32, 33)] (by decide +kernel) (by decide +kernel) low_138

def dom_581 : Nat := 0xffffffff00000000
def goal_581 : Nat := 0x44cfca00000000
def roots_581 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_581 : Lower dom_581 roots_581 goal_581 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000, 32, 33)] (by decide +kernel) (by decide +kernel) low_152

def dom_582 : Nat := 0xffffffffffffffff
def goal_582 : Nat := 0x44cfca4444c0c0
def roots_582 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_582
def pairsG : List (Nat × Nat) := [(11, 15), (45, 47), (32, 40), (8, 40), (5, 7), (24, 26), (10, 14), (4, 6), (36, 38), (9, 41), (2, 18), (34, 50), (34, 42), (1, 33), (52, 54), (2, 6), (34, 38), (12, 14), (44, 46), (10, 42), (20, 22), (3, 35), (32, 33), (13, 15), (11, 43), (28, 30), (3, 7), (37, 39), (34, 35), (16, 18), (48, 50), (10, 26), (55, 39), (51, 50), (56, 40), (37, 33), (58, 50), (62, 30), (23, 22), (23, 7), (19, 18), (45, 41), (58, 42), (31, 30), (62, 54), (27, 26), (31, 15), (55, 54), (49, 33), (59, 43), (44, 40), (62, 46), (57, 41), (58, 26), (63, 47), (51, 35), (0, 18), (10, 46), (3, 15), (4, 38), (37, 47), (16, 22), (34, 54), (2, 50), (2, 14), (34, 46), (11, 47), (12, 15), (44, 47), (32, 35), (8, 26), (5, 39), (16, 26), (1, 41), (9, 15), (24, 30), (2, 38), (12, 46), (0, 6), (0, 33), (36, 54), (10, 15), (4, 14), (36, 46), (2, 42), (20, 54), (9, 43), (34, 43), (1, 7), (32, 38), (10, 30), (4, 22), (8, 42), (10, 43), (2, 7), (34, 39), (32, 42), (32, 41), (20, 30), (32, 50), (5, 15), (3, 43), (16, 50), (1, 35), (48, 54), (2, 22), (8, 41), (12, 30), (13, 47), (8, 14), (0, 40), (3, 39), (4, 7), (36, 39), (2, 26), (2, 35), (24, 40), (58, 54), (56, 26), (3, 33), (21, 7), (36, 33), (36, 6), (3, 6), (17, 18), (37, 38), (44, 42), (11, 42)]
def r1sG : List Nat := [0xb, 0x2d, 0x20, 0x8, 0x5, 0x18, 0xa, 0x4, 0x24, 0x9, 0x2, 0x22, 0x22, 0x1, 0x34, 0x2, 0x22, 0xc, 0x2c, 0xa, 0x14, 0x3, 0x20, 0xd, 0xb, 0x1c, 0x3, 0x25, 0x22, 0x10, 0x30, 0xa, 0x37, 0x33, 0x38, 0x25, 0x3a, 0x3e, 0x17, 0x17, 0x13, 0x2d, 0x3a, 0x1f, 0x3e, 0x1b, 0x1f, 0x37, 0x31, 0x3b, 0x2c, 0x3e, 0x39, 0x3a, 0x3f, 0x33, 0x0, 0xa, 0x3, 0x4, 0x25, 0x10, 0x22, 0x2, 0x2, 0x22, 0xb, 0xc, 0x2c, 0x20, 0x8, 0x5, 0x10, 0x1, 0x9, 0x18, 0x2, 0xc, 0x0, 0x0, 0x24, 0xa, 0x4, 0x24, 0x2, 0x14, 0x9, 0x22, 0x1, 0x20, 0xa, 0x4, 0x8, 0xa, 0x2, 0x22, 0x20, 0x20, 0x14, 0x20, 0x5, 0x3, 0x10, 0x1, 0x30, 0x2, 0x8, 0xc, 0xd, 0x8, 0x0, 0x3, 0x4, 0x24, 0x2, 0x2, 0x18, 0x3a, 0x38, 0x3, 0x15, 0x24, 0x24, 0x3, 0x11, 0x25, 0x2c, 0xb]
def r2sG : List Nat := [0xf, 0x2f, 0x28, 0x28, 0x7, 0x1a, 0xe, 0x6, 0x26, 0x29, 0x12, 0x32, 0x2a, 0x21, 0x36, 0x6, 0x26, 0xe, 0x2e, 0x2a, 0x16, 0x23, 0x21, 0xf, 0x2b, 0x1e, 0x7, 0x27, 0x23, 0x12, 0x32, 0x1a, 0x27, 0x32, 0x28, 0x21, 0x32, 0x1e, 0x16, 0x7, 0x12, 0x29, 0x2a, 0x1e, 0x36, 0x1a, 0xf, 0x36, 0x21, 0x2b, 0x28, 0x2e, 0x29, 0x1a, 0x2f, 0x23, 0x12, 0x2e, 0xf, 0x26, 0x2f, 0x16, 0x36, 0x32, 0xe, 0x2e, 0x2f, 0xf, 0x2f, 0x23, 0x1a, 0x27, 0x1a, 0x29, 0xf, 0x1e, 0x26, 0x2e, 0x6, 0x21, 0x36, 0xf, 0xe, 0x2e, 0x2a, 0x36, 0x2b, 0x2b, 0x7, 0x26, 0x1e, 0x16, 0x2a, 0x2b, 0x7, 0x27, 0x2a, 0x29, 0x1e, 0x32, 0xf, 0x2b, 0x32, 0x23, 0x36, 0x16, 0x29, 0x1e, 0x2f, 0xe, 0x28, 0x27, 0x7, 0x27, 0x1a, 0x23, 0x28, 0x36, 0x1a, 0x21, 0x7, 0x21, 0x6, 0x6, 0x12, 0x26, 0x2a, 0x2a]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x171717060606, 0x1f1f1f060606, 0x373737060606]
def goalM : Nat := goal_582 &&& dom_582
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 37
  | 7 => 73
  | 8 => 39
  | 9 => 7
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4dcbaff3
  | 5, 0 => 0xc57aca7dc09500adba625319b83581889e3e5aff576c023f3d74dbb6393fc486215e7ff6
  | 6, 0 => 0xf524d58eed2150fade9d3a12dad5e777c940ce95c5db699bc080aedfb9b5b060ac1759e9a7800d2d9c84f47c9967a268947774bd8df5231c8a56988182e25bdb829600ff7f707bdf7844fa8576ab4d7670f2c18e704175f16ad8400965bfa74d65b5c83b5b4b89a85a9ba6b8589de1f25757b0713d6089e82e7bc29224cc24ae2361a10f0f1bfc170ad4fe25071877830290a0d6
  | 7, 0 => 0xd1a7ae52cfa45b40cee27a34cbfc86edc9a305dfc8b0bc41c7b969a6c1573223bd6eb80db80decfdb7901f62b583c673b47b1ab2b320141eaaaa4cdda960f92fa8757e8da465b4ba9edb144d990e95b298ce4628985a51c7979e957992cfb15a8c8473f687e29fff8698a2f5829600ff7e49c0ca7d6e825a75acfccc730ae2ca70e551cc6e9e4421689eda7663aa72a86175c9e86169880661204c1e60e5b79460d53f97548cc5b552029f2b5174cf754f4026b54eb0146147ffbc8a3c378e453a75749a3898d3af386105133216b20930007fe02df4cbec1f14d9b71e69adb71d48e0fa1abeba701806210c14a0bc12122ebf770cd494d50c340a840154eef4
  | 7, 1 => 0xfadcac60fa9ef1a2f1b6377debbeff6deb63c747dfb96348de49630fd92e2414d25533f1
  | 8, 0 => 0xfdf4a2a0f3caa704eadf4d6ee9a9cac8e71fa43ed9e2caf7d15b5376c629c73fb3f4240ca51431d79e05792c91ffdd0790c13cd38afce0bc849badb0838f9fac8128f3f380dc0480739f2b3971631f676d16df326438425e63ff7f474fed6a864b550f71400015073a2919be2cf45da327f3768b21f40ce021da3c201cc1ea541ae554351acafc521ac1d9640de1f81f0895591f06d33f74044918ea
  | 9, 0 => 0xf9554771d43a869fc02871deb749d50ab03b1c5f575aab96167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 52
  | 9 => 46
  | 10 => 40
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x7dd4c24
  | 5, 0 => 0x236d33cc589c3ca195f6933c258df7530d6374a24657dc4cf0d5c3ca24658db4d23d6389d2865
  | 6, 0 => 0x89b3ca18068e26d43cc68db3ca18368e26d33c468db50f20668e26d33cd68db5123c368df6d338368db38a24668db50f10368df6933c368db50f34368df4cf1c368da3ca24667db4cf0c068e278f2866
  | 6, 1 => 0x8df6d33c868e26ce28668db58f2c668db4d13c368e26cf2c668e06d43c368df7933c368df6d93cb68e268f28668e26d13cb68db6533c668df6d33c368de3ca24668e23ca1c668db54f18368df6d33c26
  | 6, 2 => 0x8cf2891c666cf28918068e26d448f68df6cf2c368db4cf1836
  | 7, 0 => 0x8db65650f19e37db3ca18578db5d650f19c08e26d344f60237db54f0da37db5133c370237db3ca0da37db5943cb78e26d650f11e389f6d43c470236d43c60d808df6d43c868e26d650f35e36d65133c678e27db50f2de37db50f1447
  | 7, 1 => 0x8df6d65103de389b50f18370236cf28919a36d65113c370236d64cf19a389b50f18478df6d444f0de37db5943c1702389f6cf2da389b58f28678e27db3ca19e389b5113c3702389b4cf19a389f6d43c178db50f18511c08df6d94cf6
  | 7, 2 => 0x8db61650f11e37db5113c878df6d950f21e37db6163ca78df6d654f0de389f6d344f78df6d43c911e389f6d94cf78df6d43cd25e37db58f28378e27db54f0dc08df6d33c368df6d43c60de37db5943c878e27db3ca0dc08df6d63cb6
  | 7, 3 => 0x236d950f19a37db5933cb78df6cf28919e37db65344f78e27db58f2de37db50f0c178df6d64cf19e38a17db4cf78e27db4cf2de389b5933c678db59440f19e389f6d33c6702389b50f11a37db6143c378db5113c919c08e26d43cd6
  | 7, 4 => 0x8db5113c368e26d44cf19e37db5d650f702389b3ca19a37db5933c378db6163ca19e36d43c918478e27db4cf0dc08db3ca1856
  | 8, 0 => 0x8e27db59444f80237db61650f70236d65113c670237db5943c370237db5943c4702389f6d43c370008df6cf28960237db5943cd78e27db5944cf80008db50f24660008df6d64cf60237db65444f702389f6d63ca70008e27db4cf602389b5943c6702389f6d43c67
  | 8, 1 => 0x237db5944cf702389f6d44cf70008e27db3ca60008e26d43c660236d85943c678e27db5943c380008df6d950f60008db50f18568df6d959444f80237db50f24670008e26d444f60236d650f184702389f6d64cf78e27db5943c680237db58f28670237db5113c97
  | 8, 2 => 0x8db58f28660237db65650f70237db50f185702389b59444f702389f6d444f78df6d650f18480008df6d43c36
  | 9, 0 => 0x237db59444f70237db50f25a389f6d650f70237db58f29808db5943c6602389f6d43da37db5943c67
  | 10, 0 => 0x8df6d650f6
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa55555555555555553333ffff3333ffff3333f0f03333f0f033333f3f33333f3f33333333333333330f0f0f0f0f0f0f0f03030f0f03030f0f00ff00ff00ff00ff0000ffff0000ffff0000f0f00000f0f00000cccc0000cccc00000f0f00000f0f00000f0f0000000000000c0c00000c0c00000000ffffffff
  | 1 => 0xffff0000ffff0000ffaaffaaffaaffaaffaaffaaaaaaaaaaffaaffaa00000000ff00ff00ff00ff00ff00ff0000000000fcfcf0f0fcfcf0f0f0f0fffff0f0fffff0f0fcfcf0f0fcfcf0f0f0f0f0f0f0f0cccccfcfcccccfcfccccccccccccccccccccc0c0ccccc0c0cccc0f0fcccc0f0fcccc0000cccc0000c0c0ccccc0c0cccc
  | 2 => 0xffffffff00000000fffff0f0fffff0f0ffffc0c0ffffc0c0ffff0c0cffff0c0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xb98090b00140068414d3ebcb0da02213467f6f4ffebff97beb2c1434f25fddecffdfffffffffffffff15020cffffffff77531954082d29983815020c6a9641b2ffdfffffffffffffff15020cffffffff77537ddf1b6deff83915020c6ad663be98fce7ebf7d2df67e7b32516f569be6d98dce7ebf7d2df67e7110004f569be6d3f8fc3ffcbbdd3a3fd8181cb7c71fd94ee8ffebbffdff6ffdf0402089defbfdf66031810080d20981804020808860192888c8220e4921007c600000095299c41888ce6abf7d2d667c70000009569be4d0000000b828000224000000010411804888c8220e4921007c600000095299c41999dfef47d76ffcdaf0069c0a7baa6f9
  | 1 => 0x117001440020090020fbfdf762104020f9f0bcb035422edc16ffffff8fae227bf9e090b00140069414ffffff0da42213606000000000001010ff963f08040002c0703c0034422c5c027e7e34838e026b4060000000000010007e16340004000267231814082d209818eefffb0a964192ef8ffebffffff6ffdf4cdae99fffffdfef8f9a34ecbf309fde4cdae99fbfddd367031814082d2098184cdae90a96419288ace6abf7d2d667c7eafdf39569be4d88ac8220e4921007c6eafdf395299c41002000000000000000eafdf30000000088ace6abf7d2d667c7eafdf39569be4d002000000000000000eafdf300000000888c8220e4921007c648d8e195299c41
  | 2 => 0x6662010b8289003250ff963f5845590677731954082d299838ffffff6a9641b2117001440020090020fbfdf76210402099fc8364e4b21907e6fbfdf7f739dc61
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x38b94b2e1c286bc14d342891de02213fc746b4d1e3d7943eb2cbd76e21fddecef9bf4b3f3def6bf1edf468d1defb3df2d03b010c30e749f1e4840810c8781d3c29844a330d082200097060c1168320c02904402000082000015020c0040220cd2dc44eb30d0836081b7271ef1683e2cc29844a330d082200097060c1168320c3fab83c8cb21d0a0e98191db7c71ed90ef9bf4b3f3def6bf1edf468d1defb3df2d03b010c30e749f1e4840810c8781d3ed0bb0b1f3de74bf1eca44811daf91d3c29844a330d082200097060c1168320cc29844a330d082200097060c1168320cc00800a130d0002000820400112810001d452a144d064d49252069e0a69284f1
  | 1 => 0x10640b4c0c210940e120b972e2104c20c3dffcb7f5deafff16ff6ead9fee327fc39bd4b3f1daa6be16df468d1dec321fc29ad4a3b0d8a2b612df060d196c320ec0547c3734de2f5f167e6e24838e126fc010542330d82216125e0604010c120e3d67bb5ccf2f7ddfff68f9f3ee97cdf3efbbffb7fffffebf7edfdeed1ffff3dfed2bbbb5ffff7cbf7ecadce11fbfd1d32d23bb14cf2f7c9f7e48d8e10e97c1d3fffffffffffffffffffffffffffffffffd6fbbfdffff7dffffeafdf3ffbfddf33d67bb5ccf2f7ddfff68f9f3ee97cdf3d2fc4fef3cf18b60e1b7bf7ef3787e2c10640b4c0c210940e120b972e2104c20ed2bbbb5ffff7cbf7ecadce11fbfd1d3
  | 2 => 0xe2bad5ebb2f9b2b6dadf961f596d7b0e3d67bb5ccf2f7ddfff68f9f3ee97cdf33d67bb5ccf2f7ddfff68f9f3ee97cdf3d06c0bed3cf10960e1a2bd72f3385c20
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x508200000028404000000c20e0000006104000000308180000018408000000c202000000610000000010800000000001c000000000c000000000400000000018000000000800000000020000000000
  | 1 => 0x280808000013440c000009a204000004d10000000260820000013040c00000922020000048101000000908380000048404000001c208000000e1030000007081000000384000000018200000000a107
  | 2 => 0x14091008000a038810000500c40e0002806204000140310080006048804000301c408000180e2030000c0610000006008800000012220e000009110100000480808000023441000000a22020000050107
  | 3 => 0x2c261020001613080c000b018400000504d20000028071000001202881c000900c40e000384d2020001c269000000e1308100007098406000380c2000001c031010000e0188000007004400000284c204
  | 4 => 0xa8469020005404881c002a01c408001500e202000a80710000051048804002802440e001400a2070009a061000004d008800000d12240200058912070002c469020001614081c000b09a404000584d200
  | 5 => 0x1222810080091120804004882440e00244122010012203103800910188040046898408002340e2040011a0310200059048804002c1224020016012201000aa0710180055038800002a8184000015091207
  | 6 => 0x2320310080118124804008c0144020046006201001aa0310100099140804004c82440200260122010012a2810380095130810004a82440e002540e204001280910380094038814004a01c4080024450207
  | 7 => 0xd0aa0618006854244c1c342a11a6081a140913070d09a061800684d008c00342611a6081a0504d3000d0182698006416134c00302a818600181340e3000c09a061800600e134c00008c890402004640a201
  | 8 => 0x2c11a261821608d038c10b00912260e580388d3042c01c0118007899140c043c489206021e244503010f1220318087858244c04344a8a060e1a2544c3040d1222818386891018c1c34468986081a23406304
  | 9 => 0x4c8a009183a644c038c11300900c60e98038063054c01c031821741a244c04b8488a06025c244123012e0244898096416244c1cb20b11a608590300e3002c12a2818396095130c10b0488a060e5824412307
  | 10 => 0x33a050a06039c24406301ac02405183d600e018c02b00501c6091d028123018e81403180c7406244c053a280246029c04806301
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 36 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 36 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 36 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 36 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 36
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
  | 6 => 183
  | 7 => 957
  | 8 => 341
  | 9 => 39
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x59d3a2345981d8ca56d7aa7556b13e61562a24d65313f78453092fae52717a134f4026b54b971cde48e85372489632a147cc923c46d2214946a5943244a1515242bb7d6e410115ca3b5447243accd8c438fd91363637795a35e6f44735e67b2035d65b393596ef09357b31073216b209315244c330007fe02ed7c2752de36fb32b725d7b2add41a02a68a0fb28b165d925f8666c2401d62723949d0c22844c9c21f40ce020fabc061fd675b21f6134931f14d9b71dfc4fb01ae554351acafc5217ca0fa51541067914a0bc1213e9206311c801de11ae4dc910f93db70bc6ac7d0895591f06d8617b06be435a04c22f5203abed97030b63460234a0f301a84392
  | 6, 1 => 0xbc012d61ba918230ba3c44bbb904bd19b6d6dfc1b699288db5ffd800b5516876b482f664b47b1ab2b41a507ab2368c45b067f91bab9ad4cfa8460b51a716e363a6695dc4a51431d7a48c1c24a397503ba1d949fba126b72a9f43e86b9e05792c9d12d00f9c8897909923329698e1486d96f0dbce9180cfe58de9c8438daecf898baa665b8afce0bc8aaa02598a4e7f0889dc8433893cca248762a77885c7545d849badb080dc04807f5f22e47e22a8a17bfee9b278476b5177a6e100748b57a073ddd201730ae2ca7259ef836e3a32e66b6d5cf56a07e85669904ec96611c81e64a71d46625a425362519bb86175c9e860d53f975edb2f095e7b39c35e2da96a
  | 6, 2 => 0xff90dde2fdf4a2a0fd355f28fd280a0bfcaaa596fadcac60f8e159dbf78d594ef71a7f70f3d68929f1b6d41df1764a64f025fc4fef2b8da3ee48b6bbedfbc500ed5b3aafecc7d07eebbeff6de9626b84e926d55ae8794fbbe5f8406ce557b61be28cf24cdf8130eadf8010fadf3a5626de6db1f4ddb51aa0dbc621cdd9618e6fd44cd5b8d3c29d39d25533f1d236a38fd1a7ae52d15b5376d0ff1bedcf9e5bd2cc8a0a4bcc2001becb4cbc1bc8bd895dc8357b33c5af695cc1663d1cc1539f44c14afd66c0ba04c9c0329a98c01375c4be9cad21bd01b8dcbc867af8
  | 7, 0 => 0x12ec5ad3129e49aa1288b0461194d57e1185825a115a8b5e112353b81121a8c810798750101c849a0fa498ed0f7f57400eeac9300ed4fd100e5684bd0e3c2cda0db766cd0daeef0b0d61ff980c7d955a0c3025590c2d1daa0c20d2270bee4add0bc6ac7d0b898b460b7a8be00b165cbb0a9c486d09e7af380932536b091e243408ac8c420895591f07c6446507b1cbb1075f54fb073f35800694c235066e660d0635a2f605bf9f1b05b2eac505ab6a77055e7b0404defdab046b341a044d7671044918ea028cb8b4023de495021ee82b020eb2de01fff5eb01dfe0b301b60d1501b3c5c501b0eed701adaa4d010633220095b9cd007b6c310068a67700252651
  | 7, 1 => 0x2254b62c225227cd223fc74c2212a5e52207be2c2176a616213cb7fb211b972d20a063392070a08e2016bee32003aca51fc469311fb68f781f66fa881f485cd71f296a971ecd9e481e85d81f1dfc4fb01dbf2e791db3d6b41da4e0dd1d0d370f1c9476741bd24d9b1b8240731b4dc6041b1aba531adb9ef91acafc521ac1d9641a9a638c1a67ed6b1a528cec19aa60081923b1bc18f7b2bb18ce4dd11782dbd4176707ad1720397e1714a0de16d0dbd816a0d74d1682538b167f86fd167ebc1d1650371a161b6076160e528215e2d06915d54ee81585bdc91548cb7614c6440914c1c4791460a65814088b7413fda56313e34d8013994316133c5d62133bd655
  | 7, 2 => 0x355debd334d92a7f34a06163348e20d4347485a6346266f8345816dc3457b942343d615f343600b63434cfff33725b2e33473dcf333c1ff2330c451532ba0bc332afe48731ec32ab31b6f59e319c9dbb319a2cef31937acd31889bd630d3ff1530b4dc7630a2bdc82f23f8c02efe754c2ef03b572ed3da532e9070042e55d47d2e4563712dcecf5b2dca71d42da2fbfc2d4d54c12d33046b2cf45da32c06c5122bef46752b3e9fc02ae3339f2a8b74442a5e56ce2996a85b297a3f8f29067f0b289b69732885da4d2874461f27f3768b26d1d15f267dfe1424b3998824747bd6245dbecd23efb98523e818dd23cb3c44235f17a22312282f229c1ee72287efb0
  | 7, 3 => 0x457ce1024571c32544efaef644c588de43c8224a43c5ff0c4346ce134328508643174d5442f2ba784258c7cf424b72b241fb84ed41be98b941842d45413b7f564134187f40c61337407a1f24403b9cdb3fe691eb3fe0c39e3f85f35b3f35d3c73ef2c9303ec517f43e24e9a83df0e01a3de72ade3cbdb64c3c4e515a3bafe2c23b762a973b6671ed3b22fa393ad5b8b23ac39a043a1afdc039df800d3946c7173925f1d7391f6c3e3911179338f9f1d038d450d138c5ae4938c12eb938b3a14738abdd8938879a0738773ab038769a903872f20838608f2f37efab9737eb4e1037c10e64377ae4753763510935c4726635bab5a635ac22d835a3e3153578c84e
  | 7, 4 => 0x56b3fe7056afb247563e7ee7562a47bb55eaa36555ddc9fa559db3f255784b9c55689785555df3b954ed09cd54daeb1f5454029e532868ae532862f0530c534452f0091752afc257528cf084527f44e152368d01521c351e51dad16051bb968e51818b8850fabb27509ae356508168075072fcc4505db7655047ce894fdd21014ee29ddf4ecc87034e83f48d4e5c99474e0a2cdf4df6470a4dde51224dcc32744dbdc7b54cdb3a264c19b0034bddeb9a4b550f714b4480574ac26ea44aacdde34aac3dc34a9f577c48acad09486b9cc54860daab485e935b4859eb60474a5586470401f346f5e80846de928846da15bd4624ced945de9edc45bd00e6459706d3
  | 7, 5 => 0x6658320f660ddffc65f7ea35658fda26657cb9d5655c4e5a6541f6776539ae4664875a6a64762c7b6444f2ee6438425e6430b85d63b72ebb6340cabb62ae72da62adb27b62935a98622d0e096226b0da61e4b658616ca6fa615ea2ed60fd5a8260f8d646609ba71060867eb1605f5b235fbe902e5fae57ee5fae4bc85f96b7295e74deda5e250d285de14e8e5d4631575d2de73a5d10e5535d0c7e285cafb8405c8704475c3b64ad5bd70df95b6d297d5b3ade7c5b221e865aef23a75a24f22f59fe281759a936995977c606595d5d22594cab8e58a0143c589f9f435890443358304ff0580558f4575aab965750f65a56fe6eda56fc166256e55a4156d1b670
  | 7, 6 => 0x7519eab674d6685b749472c57480d247744d35087419a07b73a59f56739f2b3973944620739177257367f39372c7289e72bc21e4725c5d4b7259ef8371fe46de71e3eefb717d774a71631f677113677d705526b070197dc37000aa476f9d96116f93c2616f61c3f26f43ea976efb140d6e2c414c6e07b1dc6d72199c6d6f82e46d57c1b96c7367036c6b07056c1cce2b6bcd14fa6bad69396ba21ac26b9ca6a46b824ec16b5d55aa6ad97ffd6ac5e7666a04aed269de091c69c67d5369bc6b2669904ec96946ec7d693c63056934120d68ff83c268e9a1a3688509b6687b5fa5686279fb685feaee6845e96467c664c366c18c7966621f5f66606e58665c40e9
  | 7, 7 => 0x85ae8a63859d96c68575342884f7cd5e84d765d2849badb08491f874841531ea83f7767283b31a7d8334b7488327622b82a62e81828b485b828ac9e382771924825d3a7f81342b6c8130b740812d517a8128f3f381220cbe810ac0a180dc048080d3e754806c43f78050a21c800cd3047fca39d47f6f8a4d7f6c93bd7f1dbf9e7e6e11447db3fede7c9f7e7c7b4e81d47b4b2ef97b38ee6a7b09e3c77ad120b07aade3e47a5716df79fd2fbd79f455ae79d5e1497964d959790082a5788c2ff5785ddb12784d1d887843832f783f9206780cde3877c57d59776548867728366e76bcfd9d767a68d87677772d762fc5e075ab1d787590c5d175766dee7543508b
  | 7, 8 => 0x9a4e698d993b856d993863759937be1a990ffb6b9832dbef97fd3ad997fa955c97ada5e9972d7091971dca5a971329b9963a42c6960457679600cab395a8d53d951b543794b4fa759489032f93cfe379938b73e293593a8c92fb6e8992646ea391ffdd079180cfe59176a9b490f916c990cf14029061903f9050defa901c386b8ff96af68f6f7fe28f577a9f8f1787398e032ec18db99b488d17cfa38d15711d8ccda0508c7cbb378bf5798d8bdfee778baa665b8b55b5f88afce0bc8ac1d3288a7a9db88a7535398a70cca289e0b40d89c21aea89b94a8a89b4e72c8955c7ed8952d79488cb8f6e88b5d37e8869664f8834c0d08778f3be874f8de985c3ca75
  | 7, 9 => 0xadf473f8adcd7a96adbb5be8ada685f3ad8298d1ad3417f5acbab3a3ac75ed0fac565cefac40fbe5ac2b3fc8ac08d977ac037a7bab82cb53ab74f234aadb85f3aacb7cceaa8ff4faaa687f22a9536d8da9096323a8d17e70a76b4f4da750f76aa747d47ca74520ada6d71b65a6bea662a6bdcddda697cd48a67f3c99a6768364a65cb2a4a61d02e8a57950e7a505548da4d35194a46f45c9a3b74bbea390c585a36f580da3071aa3a2294b83a1ce8225a02ac64fa01eb4169f7bf9f09f67cab99f4d72d69f444fe89e71a95d9e0e12bd9e05792c9dfbc3f09dfb72369d9c25089d5a891c9c13384c9c0945a09beeedbd9b6d4f199aeb76b19ae478519a67f337
  | 7, 10 => 0xc02871dec01375c4bfa0fce0bf2ea517beab9042be8696e4be6b7a3abe381453bd569d44bd4a1200bd1b77e4bd012001bcf7fd13bc356830bc116b7bbbece67cbbe5d340bbe153b0bbba0dc6bb9316ffbb6efbe7bb35131dbafd75fcb97a58bbb904bd19b88ec8b7b86e3115b85c1267b82d3d4cb7aef41ab777de39b749d50ab7401fceb6a98ff6b63e8ff7b5ffd800b5ff4747b5fc08cbb5a3a78fb5902909b53cbdd6b526af85b4d71a95b4b27f72b4a2f16db47971a3b3f4240cb34fb490b2368c45b1b90588b1a35400b176d427b165fce9b0f7f7a1b0dc99c0b03b1c5fb0181bceafd1c83baea45c1eae7a07f8ae603738ae5ec4b7ae49084eadf95653
  | 7, 11 => 0xd1bac628d19356efd16ca0bed15b5376d09eaf9cd008a737d00843b7cfd785f5cfbaf8aacf451a3bcf2a8152cf12a7d5ce958ac1ce6b0b63ce470eaece07748ecdefb0f9cd52d7cdcd121e6fcc86101fcc6e980bcc640bf6cb7d8f0bcb7d4e04cb7c3922cb52fea5cb0f48bccaea07e8cac5c575cabe2c2bcaac0d7dcaa3d448ca91b59aca73a4a4ca299a3ac9f3d846c93615f1c8f98b0cc8f21298c8df3329c8bad58ec8ac3fffc8a462c6c88c5676c8357b33c7b58e37c75c52b8c6af14d6c629c73fc58fd823c4debdb0c4cc83fec4828b8bc46e9559c42a308fc4105fcfc407a5f9c4009011c3d8f733c3c1bbe5c32f7f36c24e1988c158b17ac0a7fd53
  | 7, 12 => 0xe19503d1e1560784e066564edfa88eb9dfa7293edfa4a646df96d62fdf471f4cde548b5dddf7d386ddd68587dd89a623dd757cf6dd570891dd29f3fedcfb68a8dcce05cbdcaf1abadc8e32f7dc5f3d6ddc0d573ddbb4a059dbb4332bdb94eee6db87761cdb5f4acddb3dab48db33d0c5db27b5cbdaf7df98daa95db6da7ab10fd98f9349d90ac85cd8ed43cdd8b666fdd8987093d7f4f729d7e01da1d7db0a89d732faabd7287317d63d492cd61a4d78d57f7a4cd573dae1d5652269d556b1f8d553001fd4948ec5d43a869fd430d163d3f59f2ad38cd556d368c9e7d31e59f0d2c53f02d2b65212d28c47b6d2776584d24ce525d21cef71d202c2d6d1cce4d6
  | 7, 13 => 0xefb18515efa703a7ef8cabc4ef8b2bfcef8388d6ef5f9731ef1a9296ef19a4d0ef015542eebccb9bee894606ee42fa70edf9a4f4edf34286ededd06ced8b3320ed6973f8ed360e74ecfe2e13ecf983c7ecf958ccecdf00e9ecdc901dec6e8ee7ec027d90ebf52873eb7e1f2aeadf4d6eeacdb883e9a9cac8e9785706e96b01e9e8d41919e8bab8e2e881f5cbe87c89cfe87c7351e8756799e82cf4dfe818f2fae7f761c3e7965932e741bf6ee71fa43ee6e489dbe6ca31f8e62b425de626c786e6074950e5de61c7e5cdd772e5a85258e4ad08b7e4a63fcce3f4b94ce3b38938e3906298e2d452cfe2a3a791e29557f5e23638b6e215d365e214348de200f9dd
  | 7, 14 => 0xffbfa373ff86098aff6bb1a7ff3d1588fea4321afdf145a7fdeaed64fde91a7ffd3e78bffd1d54b4fcb525fdfcaa14ddfc8bca0cfc71364efc0689a7fc021a49fb7e0009fafffa33fa4e962df9f77a77f97762a1f9611aa0f9554771f935f608f92dd199f8b0eac8f85c491df848f742f82e5cddf821a1bdf81404faf7c46fa3f7a0f73ef7566a5bf6b5bc52f69beb92f63314b2f62a5c7ff5e595ebf5e05daef5c605cbf51e6bd5f4a423e9f49f418ef4782ca3f4081177f3dc3983f3caa704f3bd3f44f37d4792f2640f8ef262cce0f25261f5f21fbfcaf21bf636f1de31ecf0be3d76f0923e93f0857a5ff047ce9cf02d76b9
  | 8, 0 => 0x2c1c5b082b5379482ad2a9b4296eb02d2955dcb126c74c06268e2ccc2572009525029ba324f1d90e24ba3ed623fc0e442359e13c2358f6eb1fbe639e1f505e561eb180c41dbf2e791da0f8bb1d22f2e51d0c61251c1a73291c02e4e51ad3e37a1780280517416487168319a4167ebc1d167506e114c25be7147387c81444561112ccf87012c7ac7e12b5374511f546a611f4d1ad10dfc44d1026e8da0f970d4b0f52f7e70ecd7e060e9187990db3a33c0d359d660d2e3d660b8bbf6b0ae68dfb0ad6bdf20a9f6c0309efeca509d69a7107f0d0240790ca2a07540f080733838c072164de056ee26d0499b2c10402104d02c7e1c601c0cf2f00f26ece002f4827
  | 8, 1 => 0x6001d5a75fecffb25e4f53365e471a635a9a3362597ff8b958bcfd2356cdce4e564fc87855fdc57d555e780a552f3dc75400b90d53ad13b65271400e52652dd55111b3845072fcc4506e3a1a505960924fc5f4ae4dcff4e94cae6cf64c50a0f34be20cd84acbdc1e4a0c99e0470ecdb245d1eda1458b61604541e84844aae86243cfd02243cc419642d860fb42a809fe414c6349412582f0411da5b73fd89f2f3df0e01a3d084ce73ce7d84a3cc117773c8ae61d3c79d3023bfb60eb3bcc4b8e34d1c21a34bd92e334a3b43e33e83ed833ac494933513a6032ba0bc33255b50f31b30d7c315f0dca30a6803d2ff1212a2ee5f83b2d505d862cbd25fd2c9d909e
  | 8, 2 => 0x8b659dc48b3625d88ac1d328895dd9a188f2ca4185db4289859d96c684fccbd184d2c17584135e958402ce3784013fe783b31a7d83490ab08260f229824f20f6824ebd768201726980b18522804dee4d7dd7bdf57dc3c7c37d55c27b7c3a52057b9abeb87b7c8fb07ac297f57ab727867a7938dc79fc07f676abcfae7670aa4e75b7bbb073f742fa73a4843a73793d247259ef8371e3fb21712a2db970cd10a3700149d46fef2b266ee55b736e7be1ef6e3ca8b56e2c4cff6d97aec66ad5427669904ec96986998d690b81846874221a679e3ab867360e8c6722ad0067108e5265962e4f655e0be162a89ff7625e958d60f5b64260c081b7603fd0126013f455
  | 8, 3 => 0xb5e0fc76b5c668b8b536f93db4d33273b4552c9db3ef6d88b399a266b34cace1b2061d32b19f34c8b19e29acb1838f47b0316723af359018ae739e3faba7945fab858806ab7128a0a9e770fda99d0106a9536d8da92e1f67a91c00b9a8fc3611a811fe05a7de7870a7697e48a6ea9da8a6bea662a64e8b36a648124ca643b4c5a61c3eeda5c3c151a4c92733a3ac4ce7a304b735a1d1a5bba039bc459f2309dc9d717a869bea8a5f9b8b6b209b87d20b9b237b579b0132a197a2ad88958aec4594ea215094dbd1b49492ddb293a06ffc92e1305c92427637923c767591eda2fd8ef8c9ee8ed4acb68eabe4628e5c135a8d8425078c27a7848c0b847c8b9a7c8c
  | 8, 4 => 0xec61777febe13684eb406b8feb0c2808eacf38b1eace13c6e9f6ba3be892c0b4e78c552be6f82e66e6918e0be62388c3e4386609e3e0a6aee27df1c3e1f09bdde1c02f6ee03fa7b4ddf5fcc6ddb2f137dd44ebefdbdd221adae1e332d99ad6ebd87e9d01d749a837d71460e3d6fa1347d6a4388cd69e5019d6363344d4b4a79ed45050ead3bd1fd5d118e234d0bc3a17cff609b7cedaf033ceb7c1d8ce63f497ce1b7673ce16f6e3cdc8ba32cd52d7cdcccd458fcb694c08c9ad816cc7abb727c70cbdc8c6579413c6457565c58557c3c5825014c5547d17c492f2f4c11b76cfc09467eabe769f18bdc06684bc41653bb940c30cb8db3bf4b8b4dfccb7f96484
  | 8, 5 => 0xff33d146ff123350fbadfa39fba0a51cfb1f7172fabb6945fab21684f990cf45f8437cc5f8037aa5f779aaaaf3c7c4c5f29bf981f26d989ff1de1c4af1dccc71f1cc6d1af179c596edacebaced6973f8ecc677f9
  | 9, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308c708d5a6c68acfd0c43bc065c0a94172bc1d1430ba47a138b40748eeb158ad0fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d68061f03277cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf1957081117a485a00bc67278
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x72419d8c9f1a7538987973417876413e358c533e8d74797a3578a299039aa67c7f35289c03741a1e2b3e283887a82f556b7d8a1a1d7b75a8557328768e7d3835
  | 6, 1 => 0x1d41a5a484919a95969790a90b80148b945aa58203847e5c81a7850591893590a06a764178728141685f83770b74789b9e86701d9d41017413411d98869b939e
  | 6, 2 => 0x7d2a41143888147e387a028e531a6b8e7da6387f8b94907e1a1d1a28923e8e3e8f90a095a1456b7b4c3572929a7e0553809377a38f1d95
  | 7, 0 => 0x1a4f0a3a3b051d611d1d056740263a50662e5964291766431d38141d51474b6344553261674926293061573a601d38255c57581a5759133b4e4b1d5b02474f4d
  | 7, 1 => 0x37114403c5b1c2266275267433c3c14581d64025663371a0b4329593732556a1d5d031a433b5066311a024f13655916442c67604d145131340551331d4f590d
  | 7, 2 => 0x141d63064b6347323c641300143c5d5e613c323c57511a1a4760661a59433c43036005384466544050483158635b4f4f314443456150464b2831441a2e591c5d
  | 7, 3 => 0x143c181d5d3b054f001413141a0a1d621a3c4f58504d574b214050684b59604f47262851675b051205056631492627503d2958502e14670541671d134013036e
  | 7, 4 => 0x3c4b1d4f3244472e1d4f465b1a57644f474f06433a503e0c37404b395a4f0a4b266160612540375d4447581369391a15504365293b4e0657505166393c152951
  | 7, 5 => 0xa4f514f472e4f0b5046672a6d373c032e4f295263051d14410a5b1d51464f4b1a604308175139572c1d47290650296c4c445d4b3c3137463b0524374f511d34
  | 7, 6 => 0x22051d2d601a5954024338375b3f702e4f1455461d37355113632d1d60043a50504e2c36435d60323c422d46370f672c01374b4f143c131d514f67585244141d
  | 7, 7 => 0x34a1a5040684b1d632f1d0337071d395b401d102f440c5f141a661d05432c2e674c265d6317312713393a1d4614370b2e674f22634f614650634e5963323c25
  | 7, 8 => 0x475766173a1d473247503803610a661d4f5d03000b58395b69145d13582c4430235265590a135061441440590b5d6a2b29043b1d124f46592e5d3c333c060404
  | 7, 9 => 0x6f31392c484b14444058132942474c144f1a1d2a58522e4f661a4768412e582d42403c1a14513947404f6151292d083a5067034b5c370f5040132e4f4b3c1a57
  | 7, 10 => 0x240b4b6144464704313d2e4f66463c6346471c5859021a4d14313c50603c3709314f131d144051294f37371500435557030a4f4e1a511a165750442c3f60130d
  | 7, 11 => 0x2d47284543312c6546594d611d073c0b002b47361561320b035946103c323a3c50414331312e034f1a3759510229124355661d4449142c3f50374f1d3c67133a
  | 7, 12 => 0x1d261c255766434b591d59671d3c503c601426431a6151374741391470623c122c37131d585960645163505232663c5d4b3c0e32401a600a6631263c3b144626
  | 7, 13 => 0x4c323c57515043130237131a5b260564683c221d323c57581d031468405f1d036139484058664014661d1d5f323c4032045058513c2e1a633c43463136666167
  | 7, 14 => 0x46323c2d5847314f605d4014143450405858145d022d1f4d19371a333a4e50145b40263d141a50323c5839130b26006a05575b503a4c2906295d30331d
  | 8, 0 => 0x1c0f031c1a101d1b250815111c021a110f1322221c250f1c03220616120c150c251125071c1c1113170f2215151710121c22170d221b151c25220d04170c120d
  | 8, 1 => 0x170f1515220c101b1b170f2511141510151d1b201d17220d20251102031117250c1b200f22121b13030e141525121c0d0017251b0d04031c0f15201208121d17
  | 8, 2 => 0x1a120b07021b131208081310140711120f1c000320031c1225121c151b15070f20151c150307121c1c250c1c221c1512011217020212070d220c0922150f0612
  | 8, 3 => 0x3111b22221125251c050a1012082210170c250a131120081c021b170308200513221c171522082225071b031c17151d1c120d0317021c221b082520171c0714
  | 8, 4 => 0x251312081c151412171d031c072212071215110b0725121c221c021c1420120211251207020302220711150a1a1112101212170c0611150820151d171d081522
  | 8, 5 => 0x40c020312221522051525170002140c2212081420
  | 9, 0 => 0x60204060406040400040600040404060003000000040102060006030002000300000000060404
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_135 roots_135 9 s ws hint
  | 1 => checkCutEntry dom_153 roots_153 10 s ws hint
  | 2 => checkCutEntry dom_367 roots_367 8 s ws hint
  | 3 => checkCutEntry dom_441 roots_441 8 s ws hint
  | 4 => checkCutEntry dom_545 roots_545 9 s ws hint
  | 5 => checkCutEntry dom_547 roots_547 9 s ws hint
  | 6 => checkCutEntry dom_566 roots_566 6 s ws hint
  | 7 => checkCutEntry dom_581 roots_581 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_582 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_135 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_153 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_367 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_441 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_545 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_547 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_566 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_581 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_582 goalM u ys) : RunD dom_582 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_582 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 37 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 37 → Z 6 i = true := (range_split z6_0 z6_24)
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
private theorem z7_72 : ∀ i, 72 ≤ i → i < 73 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 73 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 39 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 39 → Z 8 i = true := (range_split z8_0 z8_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 7 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 0 = true)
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
def RootG (s : Nat) := ((roots_582.map (· &&& dom_582)).sublists.all
  (rootCheck dom_582 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 11 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_582 roots_582 goal_582 11 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_582

theorem low_582 : Lower dom_582 roots_582 goal_582 11 := S_582.noCircuit

def target (x : Fin 6 → Bool) : Bool := (19368766052024512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [6]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_582.testBit r.val = true →
    roots_582.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_582.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_582, Avail mask256 roots_582 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_582 hfan 0 roots_582 roots_582 rfl hsup0
  set out := (execN C.gates roots_582).getD C.output 0
  have hout : out &&& dom_582 = goal_582 &&& dom_582 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_582.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_582 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_582 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_582).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_582)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_582).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_582 &&& mask256 = dom_582 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_582 = goal_582 &&& dom_582 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_582, hd63, hout]
  have hncT : ¬ IsConst dom_582 goal_582 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_582 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_582 roots_582 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_582, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_582 roots_582 0 roots_582 from rfl) hwsD
  have hL := low_582 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_127029__k11_aux

theorem PEqualNP.Outside.V_meta_127029__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19368766052024512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19368766052024512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127029__k11_aux.upper, PEqualNP.Outside.V_meta_127029__k11_aux.lower⟩
