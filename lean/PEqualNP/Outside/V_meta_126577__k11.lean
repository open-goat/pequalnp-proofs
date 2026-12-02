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
namespace PEqualNP.Outside.V_meta_126577__k11_aux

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

def dom_30 : Nat := 0x11000000110000
def goal_30 : Nat := 0x10000000010000
def roots_30 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_30
def pairsG : List (Nat × Nat) := [(48, 52), (20, 52), (48, 16), (20, 16)]
def r1sG : List Nat := [0x30, 0x14, 0x30, 0x14]
def r2sG : List Nat := [0x34, 0x34, 0x10, 0x10]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x141414101010, 0x303030101010]
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xef52e125a276e24b95da8a9b
  | 3, 0 => 0xa276e24b95da8a9b80413ae3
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
  | 0 => 0x88000000000004000000040000020000000200000000000110000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 53 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0, 28)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_30.map (· &&& dom_30)).sublists.all
  (rootCheck dom_30 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_30 roots_30 goal_30 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 4 := S_30.noCircuit

def dom_31 : Nat := 0x11001100110011
def goal_31 : Nat := 0x10000000010001
def roots_31 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_31 : Lower dom_31 roots_31 goal_31 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11000000110000, 36, 52)] (by decide +kernel) (by decide +kernel) low_30

def dom_70 : Nat := 0x500000005
def goal_70 : Nat := 0x400000001
def roots_70 : List Nat := [0xcccccccccccccccc, 0xffffffff00000000]
namespace S_70
def pairsG : List (Nat × Nat) := [(32, 34), (2, 34), (2, 0), (32, 0)]
def r1sG : List Nat := [0x20, 0x2, 0x2, 0x20]
def r2sG : List Nat := [0x22, 0x22, 0x0, 0x0]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x20202000000, 0x202020000000]
def goalM : Nat := goal_70 &&& dom_70
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9fda502c4879c6282a58c454
  | 3, 0 => 0x9fda502c2a58c4541e64b757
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
  | 0 => 0xa0000000100000001080000000800000005
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 35 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_70 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_70 == dom_70) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_70 goalM u ys) : RunD dom_70 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_70 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_70.map (· &&& dom_70)).sublists.all
  (rootCheck dom_70 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_70 roots_70 goal_70 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_70

theorem low_70 : Lower dom_70 roots_70 goal_70 4 := S_70.noCircuit

def dom_76 : Nat := 0x5000500050005
def goal_76 : Nat := 0x4000400010001
def roots_76 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_76
def pairsG : List (Nat × Nat) := [(18, 50), (32, 34), (2, 34), (48, 50), (2, 0), (48, 16), (18, 16), (32, 0), (2, 50), (32, 50), (48, 34), (32, 16), (2, 16), (18, 34), (18, 0), (48, 0)]
def r1sG : List Nat := [0x12, 0x20, 0x2, 0x30, 0x2, 0x30, 0x12, 0x20, 0x2, 0x20, 0x30, 0x20, 0x2, 0x12, 0x12, 0x30]
def r2sG : List Nat := [0x32, 0x22, 0x22, 0x32, 0x0, 0x10, 0x10, 0x0, 0x32, 0x32, 0x22, 0x10, 0x10, 0x22, 0x0, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x20202000000, 0x121212000000, 0x202020000000]
def goalM : Nat := goal_76 &&& dom_76
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa2febcce
  | 3, 0 => 0x45b0f79e3b82e8ef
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
  | 0 => 0xa000a0000000100010001000108000800080008000000050005
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8eaa71558eaa7155
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x270f270fd8f0d8f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 51 (i % 16)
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
  | 2, 0 => 0xbbdda78
  | 3, 0 => 0x639ee0850bbdda78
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
  | 0 => checkCutEntry dom_70 roots_70 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_76 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_70 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccccccc, 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_76 == dom_76) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_76 goalM u ys) : RunD dom_76 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_76 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_76.map (· &&& dom_76)).sublists.all
  (rootCheck dom_76 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_76 roots_76 goal_76 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_76

theorem low_76 : Lower dom_76 roots_76 goal_76 4 := S_76.noCircuit

def dom_110 : Nat := 0x55005500550055
def goal_110 : Nat := 0x54004400010001
def roots_110 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 0, 2)] (by decide +kernel) (by decide +kernel) low_31

def dom_113 : Nat := 0x5500000055
def goal_113 : Nat := 0x4400000001
def roots_113 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_113 : Lower dom_113 roots_113 goal_113 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000000050, 0, 4)] (by decide +kernel) (by decide +kernel) low_70

def dom_117 : Nat := 0x55000000550000
def goal_117 : Nat := 0x54000000010000
def roots_117 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_117 : Lower dom_117 roots_117 goal_117 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44000000440000, 16, 18)] (by decide +kernel) (by decide +kernel) low_30

def dom_125 : Nat := 0x55005500550055
def goal_125 : Nat := 0x54004400010001
def roots_125 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_125
def pairsG : List (Nat × Nat) := [(18, 50), (36, 38), (48, 52), (32, 34), (2, 34), (22, 54), (36, 52), (6, 38), (48, 50), (20, 52), (2, 0), (48, 16), (4, 0), (18, 16), (32, 0), (20, 16), (4, 38), (2, 50), (18, 54), (2, 38), (36, 54), (20, 54), (32, 52), (32, 38), (6, 54), (32, 50), (48, 54), (4, 52), (6, 34), (22, 52), (48, 34), (32, 16), (22, 50), (2, 16), (18, 34), (36, 34), (22, 38), (4, 16), (18, 0), (22, 16), (36, 0), (20, 0), (6, 0), (48, 0), (2, 54), (4, 54), (32, 54), (20, 38), (6, 52), (20, 50), (18, 38), (36, 50), (6, 50), (48, 38), (18, 52), (4, 34), (6, 16), (22, 34), (36, 16), (22, 0), (4, 50), (2, 52), (20, 34)]
def r1sG : List Nat := [0x12, 0x24, 0x30, 0x20, 0x2, 0x16, 0x24, 0x6, 0x30, 0x14, 0x2, 0x30, 0x4, 0x12, 0x20, 0x14, 0x4, 0x2, 0x12, 0x2, 0x24, 0x14, 0x20, 0x20, 0x6, 0x20, 0x30, 0x4, 0x6, 0x16, 0x30, 0x20, 0x16, 0x2, 0x12, 0x24, 0x16, 0x4, 0x12, 0x16, 0x24, 0x14, 0x6, 0x30, 0x2, 0x4, 0x20, 0x14, 0x6, 0x14, 0x12, 0x24, 0x6, 0x30, 0x12, 0x4, 0x6, 0x16, 0x24, 0x16, 0x4, 0x2, 0x14]
def r2sG : List Nat := [0x32, 0x26, 0x34, 0x22, 0x22, 0x36, 0x34, 0x26, 0x32, 0x34, 0x0, 0x10, 0x0, 0x10, 0x0, 0x10, 0x26, 0x32, 0x36, 0x26, 0x36, 0x36, 0x34, 0x26, 0x36, 0x32, 0x36, 0x34, 0x22, 0x34, 0x22, 0x10, 0x32, 0x10, 0x22, 0x22, 0x26, 0x10, 0x0, 0x10, 0x0, 0x0, 0x0, 0x0, 0x36, 0x36, 0x36, 0x26, 0x34, 0x32, 0x26, 0x32, 0x32, 0x26, 0x34, 0x22, 0x10, 0x22, 0x10, 0x0, 0x32, 0x34, 0x22]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x40404000000, 0x60606000000]
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 5
  | 4 => 11
  | 5 => 13
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa2f6d609879f4e6f452b7206315eb0532daca070
  | 4, 0 => 0xf318b035ee836655ea395b4ba5f2993e7d22532a33895d5e2bd60b261bdeacd01af6ae750ce06f2b084b254b
  | 5, 0 => 0xf5222b96e1d84cacbd9da288ade303bba3d5e392908c04a884e04797804afdb75d3dccc2347141ab1df271aa0ee9ea8c0bf184be
  | 6, 0 => 0x86e9c2f8359d7af4
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x4440392c468280e4c19ca023
  | 4, 0 => 0x934a449148149c8e5451ca047188049458247148047a8a0404a2236a8a04514204
  | 5, 0 => 0x938c44939460281ca28124e5148a0938a449394502824d515012514293939465939492a824a39500e518093939455
  | 6, 0 => 0x939464939454
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa000000aa00ab54000001540002a80000000000054005400540054a8008800a8008940014001400142800280000000050000000500050a0000000a000011001100110011088008800880088500050005000502002200020022040004000400040002a8000002a80000000550055
  | 1 => 0xaa00aa00a000a154015400000002a8022002a802255004400000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7ef7deefa5f7f6b299a2b559092ac940100400220004827fdfb7ff393fb6f3d6af2dae625d4d637e6e9ee4e4c64b882040084000800215b93a6b1392192a09405052240410440ad54535cc43892c6a5575946778eda720645846c6ce6d1d2950d2519da2b29c008120031b012431accba954dedaa6d7bd7b6f7392fb6b1
  | 1 => 0xbf77df73ffe3b7dc10a124231b41253b5bbcf6bba9757da8020080044000904
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7ab6ffc75eedfecad56dc28ebddaad9582db80097bb01b2f2fff01d7fff03ffe5ffe03afffe07fe8197c040b7f40b99032f80816fe8173204170002d7402644082e0005ae804c94afbc0755efc06ed6a087f154207f225f9a0fefd202fd191a001fc50001f80034003f8a0003f00255247ae2844aa4d0d000fe28000fc00
  | 1 => 0xe5ffe03afffe07ffcbffc075fffc0fffbfff85fffffd5fff2fff01d7fff03ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1841000610300184080061000014410004100000841000210300084080021010008400000004000000c0000020000004000000
  | 1 => 0x3805204901480808c102012440c048102012040000e102002841000a103002840800a100
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 5 0 (NN s)
def CN : Nat → Nat
  | 3 => 4
  | 4 => 45
  | 5 => 36
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xbf547ab26f8bf4f45859956603c44ee7
  | 4, 0 => 0xfaa33010f95965dff84595e7f73ee142f5222b96f08fe5e8e52acd40de7dd6f1d62c8f9bd19745bbcf597d5bce1a8229bd9da288a45a5e92a3d5e39293de853c8c2ada488987528686e9c2f87a00ae5d6f3eb9ae6d2af4d467da90a6677c9a7a612114bd5e2cb72f5dfb70ac5b55694259976d4f4a361bce4464f8394433b1b644058f703fcfae593b85a34f37a680ac359d7af4290ccd51247bf53920a5c55f1d6f794c163052760ee9ea8c0b48347f06b2ea9f
  | 5, 0 => 0xff2f4bbfe8206d5ce7242968d62c8f9bd5fb4918d19745bbcf0cd7f9c6128805bc0567dcb92e67d4b6385b37a56c3aed9f7c71e19f5e47599f2d00d69ac8fd79956f51b886e9c2f885bd89af70456e536f3eb9ae62e79b90541ff2e94e11ff55497cb575442309b4397726113870716c359d7af42c7132f624df92a5165a03e51198c2390b24ce3b0784a33b03e5f12b
  | 6, 0 => 0x165a03e5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xd6979
  | 4, 0 => 0x84424d510b8898b051526409769a469940b2ab8b075d27629f0452ac
  | 5, 0 => 0x810300c000012300c030082018128400030000000060
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 5 s ws hint
  | 1 => checkCutEntry dom_76 roots_76 4 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 3 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 4 => checkCutEntry dom_117 roots_117 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_76 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
def RootG (s : Nat) := ((roots_125.map (· &&& dom_125)).sublists.all
  (rootCheck dom_125 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_125 roots_125 goal_125 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

def dom_257 : Nat := 0x33003300330033
def goal_257 : Nat := 0x32000200230003
def roots_257 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_257 : Lower dom_257 roots_257 goal_257 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200220022, 20, 21)] (by decide +kernel) (by decide +kernel) low_31

def dom_263 : Nat := 0x3300000033
def goal_263 : Nat := 0x200000003
def roots_263 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_263
def pairsG : List (Nat × Nat) := [(32, 33), (37, 33), (4, 0), (5, 1), (32, 0), (36, 33), (4, 1), (5, 33), (32, 1), (37, 1), (36, 0), (5, 0), (4, 33), (36, 1), (37, 0)]
def r1sG : List Nat := [0x20, 0x25, 0x4, 0x5, 0x20, 0x24, 0x4, 0x5, 0x20, 0x25, 0x24, 0x5, 0x4, 0x24, 0x25]
def r2sG : List Nat := [0x21, 0x21, 0x0, 0x1, 0x0, 0x21, 0x1, 0x21, 0x1, 0x1, 0x0, 0x0, 0x21, 0x1, 0x0]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x40404000000, 0x50505000000, 0x202020000000]
def goalM : Nat := goal_263 &&& dom_263
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2efdd135
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x3300000000c0000000c2200000022
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x19ccff774a8a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x428c00033eb
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 38 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_263 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_263 goalM u ys) : RunD dom_263 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_263 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_263.map (· &&& dom_263)).sublists.all
  (rootCheck dom_263 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_263 roots_263 goal_263 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_263

theorem low_263 : Lower dom_263 roots_263 goal_263 4 := S_263.noCircuit

def dom_265 : Nat := 0x33000000330000
def goal_265 : Nat := 0x32000000230000
def roots_265 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_265 : Lower dom_265 roots_265 goal_265 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22000000220000, 20, 21)] (by decide +kernel) (by decide +kernel) low_30

def dom_275 : Nat := 0x33003300000000
def goal_275 : Nat := 0x32000200000000
def roots_275 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_275
def pairsG : List (Nat × Nat) := [(48, 49), (48, 52), (37, 53), (32, 33), (36, 52), (37, 33), (32, 49), (48, 53), (32, 52), (36, 53), (36, 33), (48, 33), (37, 49), (37, 52), (32, 53), (36, 49)]
def r1sG : List Nat := [0x30, 0x30, 0x25, 0x20, 0x24, 0x25, 0x20, 0x30, 0x20, 0x24, 0x24, 0x30, 0x25, 0x25, 0x20, 0x24]
def r2sG : List Nat := [0x31, 0x34, 0x35, 0x21, 0x34, 0x21, 0x31, 0x35, 0x34, 0x35, 0x21, 0x21, 0x31, 0x34, 0x35, 0x31]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x252525212121]
def goalM : Nat := goal_275 &&& dom_275
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x991a27b567629dec
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc0000000000030003000000000880088000000011001100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x883b6343024cfdb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3d76396deed2112
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_275 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_275 goalM u ys) : RunD dom_275 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_275 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_275.map (· &&& dom_275)).sublists.all
  (rootCheck dom_275 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_275 roots_275 goal_275 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_275

theorem low_275 : Lower dom_275 roots_275 goal_275 4 := S_275.noCircuit

def dom_276 : Nat := 0x33003300330033
def goal_276 : Nat := 0x32000200230003
def roots_276 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_276
def pairsG : List (Nat × Nat) := [(5, 21), (48, 49), (48, 52), (37, 53), (32, 33), (20, 21), (36, 52), (20, 52), (37, 33), (48, 16), (4, 0), (5, 1), (32, 0), (20, 16), (32, 49), (48, 53), (5, 53), (32, 52), (36, 53), (20, 53), (4, 21), (4, 52), (36, 33), (48, 17), (4, 1), (5, 17), (32, 16), (48, 33), (37, 49), (20, 17), (5, 33), (37, 21), (32, 1), (4, 16), (37, 52), (37, 1), (36, 0), (20, 0), (5, 0), (48, 0), (32, 53), (4, 53), (5, 52), (4, 33), (32, 17), (5, 49), (48, 21), (20, 49), (4, 17), (36, 49), (36, 21), (5, 16), (20, 1), (36, 1), (37, 17), (36, 16), (48, 1), (37, 0), (32, 21), (4, 49), (20, 33), (36, 17), (37, 16)]
def r1sG : List Nat := [0x5, 0x30, 0x30, 0x25, 0x20, 0x14, 0x24, 0x14, 0x25, 0x30, 0x4, 0x5, 0x20, 0x14, 0x20, 0x30, 0x5, 0x20, 0x24, 0x14, 0x4, 0x4, 0x24, 0x30, 0x4, 0x5, 0x20, 0x30, 0x25, 0x14, 0x5, 0x25, 0x20, 0x4, 0x25, 0x25, 0x24, 0x14, 0x5, 0x30, 0x20, 0x4, 0x5, 0x4, 0x20, 0x5, 0x30, 0x14, 0x4, 0x24, 0x24, 0x5, 0x14, 0x24, 0x25, 0x24, 0x30, 0x25, 0x20, 0x4, 0x14, 0x24, 0x25]
def r2sG : List Nat := [0x15, 0x31, 0x34, 0x35, 0x21, 0x15, 0x34, 0x34, 0x21, 0x10, 0x0, 0x1, 0x0, 0x10, 0x31, 0x35, 0x35, 0x34, 0x35, 0x35, 0x15, 0x34, 0x21, 0x11, 0x1, 0x11, 0x10, 0x21, 0x31, 0x11, 0x21, 0x15, 0x1, 0x10, 0x34, 0x1, 0x0, 0x0, 0x0, 0x0, 0x35, 0x35, 0x34, 0x21, 0x11, 0x31, 0x15, 0x31, 0x11, 0x31, 0x15, 0x10, 0x1, 0x1, 0x11, 0x10, 0x1, 0x0, 0x15, 0x31, 0x21, 0x11, 0x10]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x40404000000, 0x50505000000, 0x141414000000]
def goalM : Nat := goal_276 &&& dom_276
def NN : Nat → Nat
  | 3 => 4
  | 4 => 136
  | 5 => 235
  | 6 => 34
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd45cce4549b117143c8add571688bd08
  | 4, 0 => 0x7561c31a74653105733bf7e57117b56a6ce816b56a8ee2cf69fdd2e26884f15667838f0c623925c061d0f64b5f71a46a5e7a66a75c85039e585c042a581eebb6573b4fc5556f635e52050034508ec0bf4e29e9ba4da21ff3479fba3446eaca0f466dc1bf45b6b47e413383ba3fd276c93a3a5dff37b37cad3738fda636801f4936364abb32b4b2542f72f4222e6907502d6a49082c5152b82ad881c92693e1c225f520d925e51c3e25e100a31cecaf621c0e0ae21b9decb51b041e101ae7e33f1653836915eb53f415b9b4c414a542ee11b1c69010342a6c0e37371409e4832509ab57d10887c6230883da3f0669f3a90460ee8503f25667033d5cd702cfb81d
  | 4, 1 => 0xedbeda18ebcdda56eb6bbaefe8a8c40ee74985c0e6cf0ffde4fd3e1fe4ba4daae28364f9e184a6b1e0fb8e91de02e8c5dc409349dc2a11b0d6dfa864d635a55ad3b4fd87d23bacb2cf1e7bb9ccf14366c9d4126dc8963dc7c5abc9c2c56e6e49c2b48149c28e98c9c1476571bc9e37e8bc046943ba845152b3e56f27ac54dd8fac182bbcaa9af9caa9881156a8d5353ea2ca19dea1586ee8a15505b59c15f53b9b63e3699987c24a9932e6ae989707ab9719d5b9970e5b58957fd41695170f6a90356aca8df385a88b0f5bd18a50030387cf5b308699872686069e398498d97b7f5224867ef18dfd7e1006e07d2a5ce37bec642f79c8ce23783c844676a1fae3
  | 4, 2 => 0xfcf4aeaaf794a889f6635f14f3ecd472f30d8aa2f16648a4eff1875eefbe644e
  | 5, 0 => 0x4a2f72cd48934aaa479fba3445e46cea45b9884242622f623f31e3973b8a86f339e77a4b399523ea38757c8238047cdf37ccb90c3705655b36364abb331e176b327f83aa323f99e82e4515e12dc264442ab2403f294166cf2877faf827e0b94527ab1d9b26eefdce26ab0c9824a02f0b2393deef22d1617b2160a34c1fd7d42d1f23d96e1e0a0de61d86f82f1b041e101aa851ce19ee6e7718bfa49a15b9b4c4154d8b3814491df212fe605312082b0311b1c6900eb0ab080e8389b50e4fbeb20cea72fb0cbdc1b70c3214040b311ce80a239116096641bc086117680782f9ff077bc7cd049afbc30464d099030df0d6023890b30220c818021496b7009ebb8a
  | 5, 1 => 0x921d466e921a22e591ca0f41918704c69182048d90b03f168fbbe6888c661ce6872619e6866cda1285dd4a4b84b9b89d83155a1782e2c0158166bce280ccee3d7f01aa977eed98e47e6526017e4ddff67ccdac8d79a8069b799979777697e296745d9d4f7324b6c272ebb601714b851a701ec6ec6f7981466e5096506c2379d86bbd76846b137e656898884a67ffccd06760cc356618556665d410ce65a4c4fc657e86c164f671a06456366d6316be8563010277621662e9617f45115a692c0c59b5a49f585c042a574ddc63571385f8570c449d56d8ee6f566dae9b556f635e5446b9bf52966ff25223a0eb4f2a19504e6d9f2c4b506e334b31aa094ae6cb82
  | 5, 2 => 0xcec2af77ce2e5e3ccd4c5f39ccda0243cca10182ca5bdc34c9d4126dc7ab57cbc7983d17c5ec87cfc3d1acaec24dd3cbbf4b7a91bf0a5919bc046943bb962576b8b5596cb8091c2fb7bd54c1b6f920bcb62ef460b3e56f27b39692a6b36af020b3466e8cb2683d35b1fdf7bdb109f6feb10327e4b03bd8c4afc842daafb0f63baf32a94aaf1e1b92aee6a4ceadfc0540acc8ba1ba9f456bea95d150ba933f049a8834532a86b5994a65cc303a59b46f6a3bc34fda3337ebaa31f66e7a25350f2a2271353a15505b5a122077da0156e959dbc7bfd9be6a2c09b0fbba79a3c0060987d828197cfdf2f9736108a96cc6dd9957ee0fa9478ed01943c833c926ebcf5
  | 5, 3 => 0xff509277fce8ca3bfbba17ddfb841700f81e56a9f7aff8d7f5d9f915f51992a0f46e76c0f14015edf119d7b2ee0cb5aaed8c8b58ebf5aca1ebcf6e66ea50a864e9a21e54e7ef68fee3e0dc53e3b58186e1b5345ce0222593e0022bb9de02e8c5de015f64dbc57b44dac56a41da8b9199d8ba8cb4d8b6f618d7cd0bfdd6ebbf24d69b1e86d5972a32d4969b93d33e3717d30bbc3dd2246b8fd1f79618d1a155d8d09fa90ccf1e7bb9cec8626c
  | 6, 0 => 0xf5d9f915e7ef68fee392beafd6ebbf24d1a155d8c718bdfcc3d1acaebb63d611a9f456bea2dcff129f0353f59c09c6a79a3c00609736108a8e3a1d7d8ae29d8283b4ec7980ccee3d7e65260177ec0a576d7208676d4bca2c5a3351de56f75cbb531db19e4e565e094b506e3343ca2f9134e74be6327f83aa2f78610622d1617b1d86f82f12fe6053
  | 7, 0 => 0x9f0353f5531db19e
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 39
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x70cc704400f4e8e300fcc13300609853
  | 4, 0 => 0xa119e3a80229d203900284670220072a0e0140115c283480229c1c1500455090e20070a0d0440115c1b1c801c18263900283c7032005090e0440115423368025284475002846609a0094747064
  | 4, 1 => 0x115f9c1c801c1c1c0500457e5872007e70704400a119c02800e181c19002846608a008add41a47094e8e08a015a8386100385060ba005060a8640115c161c801c1e3a390038383822007e70c0e4
  | 4, 2 => 0xe1a28028022a33a3900457c70720070cd4044011581d1c80119d1c110045383832008ae141940129c2814801c2e3849004556a0e200383830440114e100a8022b7383922a33a3822808aa0d064
  | 4, 3 => 0x114e930a801c284061004a68a032005070c0540129c3150801c283661004c70cd420070b929c400e0f1c1c8014233c7100453840720094e19a8400b919c308025233a39004570cd420070a0f154
  | 4, 4 => 0x11542334801e38383900457e80ea005074804400a0e86028022bf3829002338607200507028440129b1d1c801c284a690038506c22008acd406400e0c151c8022ae467100456c747200508cc154
  | 4, 5 => 0xdd41c08801fa838110028304c320094a0e8840129c344c801fbc383900454670720070d541a40115f9d2680119c1c11004a507482006ea0e18400fd41c308022a8381d0045706872008ae140b4
  | 4, 6 => 0xa0e0602802538683900383a38220094d1423400a119d088022b35ea1004a68c142008aa1199400a0e18208018283a110045384c2a005078e86400a0e06088014243a1100456ea0e20070a0c114
  | 4, 7 => 0xe1418028022b73a39004a62a11a008ad9a2840115f9c26801c1d1c050038507cc20070a0f13400fce8e088014233a0500385c609a008aa0e10401014182a8022b86639004566a11a0050708044
  | 4, 8 => 0xe541c08802238304d00385068c2003a3830440115d9c1c80253f3a3922b85274728094d9a284
  | 5, 0 => 0x1322b850694045508ce0650115c28380d40386aa0e0450129c284c75404568a119d5011541d261940007070c0e40131c284a7140457070704500e141c080d404570a131d500014233861004568c141d50115c2c507140457ee0e0e5
  | 5, 1 => 0x115c284071404c8ae0e0e500022a8467100007070704401154253819404570a0e8d501322a846714000508ce0440115c28386d62b8507470460115c35507140457070706500022b85069004570d0e8e50115c1d1c31404570a941c5
  | 5, 2 => 0x115c283a39404070a0e1850115c28427140457094e8e500e141d1c11403a70a0e04501154254675404562a119d500e141c26114045508ce1050115c1c2a39404c70d541c501161b8507540008ae0e0e4011542338554045708ce8e5
  | 5, 3 => 0x115c283809404570a0e8f5000229c1c1900457ea0e8e50115c28380140385070202501362b8383940385ca0e18501362a84671404a70a0e8e5012e2b85071404a8ae1a2850115aa8381940488ae141c500022bf3839004554a0e065
  | 5, 4 => 0x11541d0c1140008ae19a84011541d1c19404570a0e1150115c203a39404570b941c501162383a4d40008a8ce8e4011541c26194045707070a50111c28386140385074a845000253868a1000070a0e8440115c345055404570d4e8e5
  | 5, 5 => 0x115c233839404b8aa119d5012a2a83a1940008add41d40115c1d263940385078e9850115c283835404470a0e04500e141c3011404d8ad541c500e14a83a1140385070c0e50001c283a050045508ce93500e141c30514045707070c5
  | 5, 6 => 0x25283a19004c70a0e1850115c283839404570dd41c50115c28385140457094e0e500e141e3a1140385070704501154254671404c8aa0e86500e141c301940478ae141c5000141d0c11004586e141c50115c28304d404570a541d5
  | 5, 7 => 0x22a83a4100455070c0650115fa83839404570a139c50115aa846714038507020150115c283e7140008aa0e0540115c283a4940385070304500022b8506d000070a0c13400e1a283a11404570a0e8a50115c283c75404570a0e045
  | 5, 8 => 0xe14253a1140008a8ce0e40115c283869404d70a0e1850115c1d1c35404570cd41d500e141c2a11404c8ae141c50115c283805400070a0f1d40001c283811004570d4e0e501322b84a71404570a0e0f500e14233a11404c70a0e045
  | 5, 9 => 0x115c335095404c8add41c50001c2838050045508ce13501154234271404570a129d50115c31507540478ae0e8e5000141c3019004570a0e1050115c2d5095404550703045011613850714045507070650129c284675404588e0e135
  | 5, 10 => 0x115c1d1c11404570a541c500e141c3049404b8aa119c50115c2c507540008add41c40135c2838114045508ce8450115c1c263940008afd41c400e141e3861404a70a129d501154233a39403852a0e045011a2b85071404568a0e865
  | 5, 11 => 0x1154253a19404a70d541d50115c283c71404c8aa119d500e1423386140008ac141d400014233a1100455070a865012a2b83a39404a70d941d500022a83819004a8aa119d500e1aa83a11404c8aa0e065000141c0c11004c70a129d5
  | 5, 12 => 0xe14253861404c70d541d500025284675004570d1413500022b83a39004570a0e0c50115423384540468aa0e0650115c284075404570a0e12501322b83a39404570a0e09500022a84675004570a0e1750001c1d1c11004570a0e0a5
  | 5, 13 => 0xe1425381140498ae141c5011622846714045508ce18500022bf3a390045707070d50115c284671404582e141d50001c283c71004570a0c15500e14233811404570c941d500022a83841000094e0e8e400e141d261140457074a8e5
  | 5, 14 => 0x45508ce0450115423383940008a74706400025365075000070a0c15400e1aa83861404570a129c5011e2b8383940008ad941d40116238383940457070c0e5
  | 6, 0 => 0x8ae141c1ca022a83a1922c470a0e2c570a0e1850129c283a915c283a55404570a0ea4c8ae141d500e141d0892a2b8507562b8507422c570a0e8e58ae141c26a022b838390045508ce24570d541c5
  | 6, 1 => 0x8ae141d26a022b83a390045508cea4570d541d5011541c0c9362b8507162b85094eac570a0e1550115c2838915c284675664570a0e28070a0e0448ae141c0cb15c34507540385070c24570a0e045
  | 6, 2 => 0x22b85094e2c570a119c5
  | 7, 0 => 0x8ae141c48ae141d4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c00cc00cc30003000300030c000c0000000030000000300000400040044004410001000100010000cc00cc00cc00033001100330000cc000c00cc00033000000330000c0000000c0000000033003300000000cc00000000000300030000000004400440000000030003
  | 1 => 0x8800cc008800ce2002200330033880088008800891001100110011440044004400011001100100010440044004000011001100000000440040004400411000100110001440000004400011000000000000400040004000410001000000000400000004000003003300030033
  | 2 => 0xc80000008800031003100300030c400c4004400471003000310030c4000000c000030003300300033c000c000cc00cf0003000300030c000c000c000030003000200020c000c0000000030000000330000c0000000c000030000000200000c00000000000023002300230023
  | 3 => 0xcc000c00cc000f3000300330000cc000c0088000b3000300000000cc000400cc00073000000330033cc000000cc00473000000330000cc000000c000033000000220000cc0000000000032003200320032c800c80088008b2003200000000c8008800c8008b2000000320000
  | 4 => 0xcc00cc00cc00033003300300030cc00cc00c000033003300220022cc00cc004400033003300100010cc00cc000c000f3003300000033cc00cc000000033003000330030cc00c000c000c33003000000000cc00880088008b3001100330000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x3a33ffc6df77fd6e14014604320b485828028c08641690b01004080088082063a23b7465b75ed6c14014604320b485bf7fdfbffbbfbefcfeffbf7ff77f7df9ddde7ebfaeeebab3bbbcfd7f5ddd7567577972f69ba86a49819ae6263392ca120210040401041406066b9898ce4b284c08c511109c12500000000000000000
  | 1 => 0xddde7ebfaeeebab36966b9bbcce4b6a6124122669008484bdb7dbb32dfef6f66b6da362599de5ecf6df6eccb7fbdbd9adb68d89667797b25a651910cc6d256736f956453f94dcc54434684b22bcad88886050144451530100408008808206716f146442f849c082980040011001008084010100410506fef7fdfdff7df5f
  | 2 => 0x1ffffffffffffffffffbeddfdeff7bff7bffeefefbfdafef222181405111454dfbfefdffddfdf7e7d7fd73f79be96f4faffae7ef37d2de9e5ed0079609843d18bb8917349142527173000e482200a410108020200820a020210040401041400000000000000000000000000000000474875cdde83db1f
  | 3 => 0x2a21a3425915e56c54434684b22bcad828028c08641690b050051810c82d2162a21a3425915e56c6467bb89aee6ba9cc88e55114dc53531110c0a02888a2a6222181405111454c04010200220208180802040044041037affae7ef37d2de9c5dc48b9a48a12938b9800724110052292c5236790494d490108020200820a0
  | 4 => 0x3bfb68dede6779ff7fffffffffffffffefeda37b799de7fd9fb9d7777b1f6d7fbfb68dede6779ff7ff7dbbfbdfef7fecfcca33b398da6bdbfbdff7f7fdf7d7f3f328cece6369af7bffeefefbfdafeff7ffddfdf7fb5fdf8f99027263120d3a1a432666d40c587b5b6d1b12ccef2f6
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffff1f7ffa0fe67efeee3edff01fc48c0154002c20208968cbb00236806202851001e408006c010a2003c81000d803bfeac7df7e81f98d3b808fb4d403f10e7f231f6df807e204cc023e52500744000000000000000067fd50fba7903e21c99aa0054d2044421011000200400086144007902001b0063f910fb27803e00
  | 1 => 0x7eeff7f3f7bbba77ffffefefff77fcedebbfd84fdeee49dc28804f6042236c48110080c08444588000010100088031000002020011006200000404002200c48110080c084445890a2013d81088db1204402030211116200000404002200c4000008080044018800001010008803100000202001100627bfbb8fb7fc07f12
  | 2 => 0x588fee09657f81de10111c1200fe03b614403fb0217db66448c4706843fa2ed08088e09007f01da5cd13ff725fe77f73feabffd3dfdf7684044704803f80ed08088e09007f01da10111c1200fe03b400003820017c06664cd5706a6bfa2ed08088e09007f01da10111c1200fe03b400003820017c0667ffffbfbffddff3b
  | 3 => 0xfffffffffffffffff33ffc1bfbff8ffdebbff86fdffe4ff9802af04586fc1dedd9fefed6d7feddfbfffdffedefffbbf767fbfb5b5ffb77eccff706b6bfe2ef180dce09207f81deb11fdc12caff03bc40153820817e0673d77ff0dfbffc9ff7aeffe1bf7ff93fe600abc1161bf0779ebbff86fdffe4ffac47f704b2bfc0ef
  | 4 => 0x3e67ff837f7ff1ff9c06ef04d87fc1ff380dde09b0ff83fef5dffc37efff27fec4557832e37f1ef1802af04586fc1def7f77ffeffdfffbc6ccabff565bf7778c0157822c37e0ef6ccff706b6bfe2ef180dce09207f81de200a9c1040bf0339ebbff86fdffe4ffeccff706b6bfe2ef
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840400a100002440c0061030018404006100001440c004100000840c0021010008400000004000000c0000020000004000000
  | 1 => 0x901480c048101012040000e101003440400a103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 54 (i % 16)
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
  | 3 => 2
  | 4 => 127
  | 5 => 209
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xe03ca397063ec3e6
  | 4, 0 => 0x6f3f7d1c6f156d106dee32b76daad3206d983b1e6d14c34c67ffccd0679ee58366829ade656b648c63010277603289655eb557735c9da2db5a3351de5572cc915413d5a053daeb61531db19e4f861de34dbf6f254d74c4984cfe35604b506e334b28b90147b8da7847961acf478791a34769b957463a4c8644f1be8c431d973342b3c23c4217197140807a8f405419173f0ff3cf38b3372437cf4a222b3bf9a029e701bb27a83004249c986f2359dac522d1617b220890601e4f3e7a1d8a61621d86f82f1cb1a1ed17bf1cc916fd73fb16417e8b13a0954e131c7189104178f6103671ec0782f9ff061f5ddd0610457804c1f2150451c799044ad036023890b3
  | 4, 1 => 0xfcdcb627fbba17ddfb841700f631771af46e76c0ef982e8dee54bba8eca13355ea50a864e3b58186de015f64d8b6f618d6ebbf24d4734e46d3542b69d1a155d8d1717c74d0c5e930cf28e4face36f2aece09c21dcd200c19cae74ceeca5bdc34c8bfa097c44e8815c3d1acaec357eb3bc25194bdc1488f18bb9d57a8b91bfb08b8262a67b652ee5cb2683d35b00f264aaee6a4ceaba4e69caaaba304a8834532a85ced93a618f435a3048a78a1bf94fea0ecddce9fc08db89f0353f597cfdf2f9736108a947bdc1392243988921d466e8f4e64038c661ce68818ddbc85dd4a4b83b4ec798251505779be6d6977ec0a57757399797454769c701ec6ec
  | 5, 0 => 0x4e565e094d8e01644c97e02a4c7f98424bdded2b4b2c5c1149993ea3498305ba496a1b66488595d946891a9e45c804bc459c623643d6443143ca2f9142547b2640bfce8c40807a8f3c990c873bfcec263b7ac2f33a8737bb3a28aaad3a0d0c6c37cf4a2237ab3800352615a4351cceee350471c834e74be632683d9f310eaa3a30eb0bad30e80a362fb744172f7861062b036c1e28a2065025b902d22565e2c322e366a2218c6610216627d5201ece1c1ceb85401b1623371ac65dad19bf22a51910cf4915d5e5001529b30e147cf6c51429f98a0ffe99410ee4b6930e08a1950d5c6fa30b2de3a10ab42ff50a10324e07eafc68075c4b4405a104c6015f101e
  | 5, 1 => 0x9c09c6a79b6fabe699a3f28694c44d039459893a942fdf5693462bfb9240612091f83dc2917461428fafd1e88e3a1d7d8c6ad9ca8c308bbb8ae29d828ab57c2f8a18879d88b0f93c878e97968611f3c1853421cf8463485083b4ec79836685f68072b6c97f1e82e97cd0ae047bc5b5747b9ce66e79d4199d77ec0a5777c7f8357693d3fa752131fd737cab926f7e33ba6e3242466d7208676d4bca2c68a49cea67b0f04f66829ade665c00116338793b611196c560e317c45e0cfcfb5c85b73d5ba45e105b6995ae5aca58ea5a3351de56f75cbb56ce8db5556bfe4953d09ebf53ad806a531db19e52f99f7c5157a56850a540c05052d9444f861de34f471f4e
  | 5, 2 => 0xeb1fc304eaa85eefea30e67ae9a392cbe7e15aa1e7387514e52907e3e51af4b3e3d794e4e392beafe28df28be25f738ae0322ecae0020de7def65ed0dd5bc478dd5a0399dcc1f4a4dc16a723db095b77dac0af20d79c2da4d6c83fd9d6c7ad02d5964ae1d57b00f5d420e6cad17d43b6d165110bd0868d64ced67d7ecc03b751c90de6e3c76309acc73f8b0fc718bdfcc62288acc4bc4374c48ddc12c0d81f60c04c71adbf68808fbed6e78fbddb19f2bb63d611b88baae0b87f2e42b4b91933b3a9b9deb3a07328affdaa93ae4afed8a74f3805a7355e98a618f435a55a7396a2dcff12a23dcc67a1a6e901a0100a4a9f681b2d9f665ec99f0353f59cd07d69
  | 5, 3 => 0xfe49d076fdbd8d6efd9d6363fc8c3b0bfb507563f9e26265f9d3e5ebf6f7bcfbf6c43e4cf67c8d0bf38331f8f34c4140efae9e0cee01d7f4eddc3f9cec8fda2bebe716b5
  | 6, 0 => 0xfb507563efae9e0ce6679da8e28df28baf6ad30ca7355e9896843e1293dd77da8c308bbb7302ff9c6f7e33ba52f99f7c5052d94442547b263edb13f9218c661015d5e5000713fd25046d36ed
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2b5
  | 4, 0 => 0x390e86804718dc482a2c68c2024c72139a49888a48073040002810328c074266e400a72158439008
  | 4, 1 => 0x99304cec231c542ca5a21c83a00a4118a10aa520d073b8e753808130e673888100e5380677a950
  | 5, 0 => 0x21c87238876b88710c0300c04040000000001047188602b50400c0a038101800a0306e708601a800
  | 5, 1 => 0x180a24000700c070000218c0204000394e23a06a6a8a341c0380ca44080238ce001c872040000000
  | 5, 2 => 0x200e070c6420002380103900273405508a800d0a00003600a314c4539c8c420003800c01c8370000
  | 5, 3 => 0x448e60190e0239801a883
  | 6, 0 => 0xc030006018000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 5 s ws hint
  | 1 => checkCutEntry dom_257 roots_257 6 s ws hint
  | 2 => checkCutEntry dom_263 roots_263 4 s ws hint
  | 3 => checkCutEntry dom_265 roots_265 5 s ws hint
  | 4 => checkCutEntry dom_275 roots_275 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_276 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_257 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_263 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_265 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_275 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_276 goalM u ys) : RunD dom_276 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_276 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
private theorem z4_120 : ∀ i, 120 ≤ i → i < 136 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 136 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120)))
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
private theorem z5_216 : ∀ i, 216 ≤ i → i < 235 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 19 216 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 235 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 z5_144) (range_split z5_168 (range_split z5_192 z5_216))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 34 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 34 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_276.map (· &&& dom_276)).sublists.all
  (rootCheck dom_276 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_276 roots_276 goal_276 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_276

theorem low_276 : Lower dom_276 roots_276 goal_276 8 := S_276.noCircuit

def dom_359 : Nat := 0xf000f000f000f
def goal_359 : Nat := 0xe000e000b000b
def roots_359 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_359 : Lower dom_359 roots_359 goal_359 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a, 2, 3)] (by decide +kernel) (by decide +kernel) low_76

def dom_361 : Nat := 0xf0000000f
def goal_361 : Nat := 0xe0000000b
def roots_361 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
theorem low_361 : Lower dom_361 roots_361 goal_361 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0000000a, 2, 3)] (by decide +kernel) (by decide +kernel) low_70

def dom_421 : Nat := 0xff00ff00ff00ff
def goal_421 : Nat := 0xfe00ce00ab008b
def roots_421 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_421 : Lower dom_421 roots_421 goal_421 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 0, 2)] (by decide +kernel) (by decide +kernel) low_276

def dom_423 : Nat := 0xff000000ff
def goal_423 : Nat := 0xce0000008b
def roots_423 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_423 : Lower dom_423 roots_423 goal_423 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_113

def dom_426 : Nat := 0xff
def goal_426 : Nat := 0x8b
def roots_426 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
namespace S_426
def pairsG : List (Nat × Nat) := [(5, 7), (6, 7), (2, 3), (2, 0), (4, 0), (5, 1), (2, 7), (4, 7), (2, 1), (6, 3), (5, 3), (4, 1), (5, 0), (6, 0), (4, 3), (6, 1)]
def r1sG : List Nat := [0x5, 0x6, 0x2, 0x2, 0x4, 0x5, 0x2, 0x4, 0x2, 0x6, 0x5, 0x4, 0x5, 0x6, 0x4, 0x6]
def r2sG : List Nat := [0x7, 0x7, 0x3, 0x0, 0x0, 0x1, 0x7, 0x7, 0x1, 0x3, 0x3, 0x1, 0x0, 0x0, 0x3, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x20202000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_426 &&& dom_426
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944b9c4280c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe4f83
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0ccaa55
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfeb3a34e1421ebde
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc346c7cfe73018
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 8 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_426 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_426 goalM u ys) : RunD dom_426 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_426 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_426.map (· &&& dom_426)).sublists.all
  (rootCheck dom_426 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_426 roots_426 goal_426 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_426

theorem low_426 : Lower dom_426 roots_426 goal_426 4 := S_426.noCircuit

def dom_429 : Nat := 0xff000000ff
def goal_429 : Nat := 0xce0000008b
def roots_429 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_429
def pairsG : List (Nat × Nat) := [(5, 7), (36, 38), (6, 7), (32, 34), (2, 3), (2, 34), (32, 33), (6, 38), (37, 39), (37, 33), (2, 0), (4, 0), (5, 1), (32, 0), (4, 38), (6, 39), (32, 35), (5, 39), (2, 38), (32, 38), (2, 7), (4, 7), (36, 39), (2, 35), (36, 33), (2, 1), (37, 38), (6, 3), (6, 34), (5, 3), (4, 1), (37, 35), (5, 33), (36, 34), (32, 1), (37, 7), (37, 1), (36, 0), (5, 0), (6, 0), (32, 39), (2, 39), (4, 39), (4, 33), (32, 3), (5, 35), (2, 33), (6, 35), (36, 35), (36, 7), (4, 3), (5, 38), (4, 34), (36, 1), (6, 1), (37, 3), (37, 34), (37, 0), (32, 7), (4, 35), (5, 34), (6, 33), (36, 3)]
def r1sG : List Nat := [0x5, 0x24, 0x6, 0x20, 0x2, 0x2, 0x20, 0x6, 0x25, 0x25, 0x2, 0x4, 0x5, 0x20, 0x4, 0x6, 0x20, 0x5, 0x2, 0x20, 0x2, 0x4, 0x24, 0x2, 0x24, 0x2, 0x25, 0x6, 0x6, 0x5, 0x4, 0x25, 0x5, 0x24, 0x20, 0x25, 0x25, 0x24, 0x5, 0x6, 0x20, 0x2, 0x4, 0x4, 0x20, 0x5, 0x2, 0x6, 0x24, 0x24, 0x4, 0x5, 0x4, 0x24, 0x6, 0x25, 0x25, 0x25, 0x20, 0x4, 0x5, 0x6, 0x24]
def r2sG : List Nat := [0x7, 0x26, 0x7, 0x22, 0x3, 0x22, 0x21, 0x26, 0x27, 0x21, 0x0, 0x0, 0x1, 0x0, 0x26, 0x27, 0x23, 0x27, 0x26, 0x26, 0x7, 0x7, 0x27, 0x23, 0x21, 0x1, 0x26, 0x3, 0x22, 0x3, 0x1, 0x23, 0x21, 0x22, 0x1, 0x7, 0x1, 0x0, 0x0, 0x0, 0x27, 0x27, 0x27, 0x21, 0x3, 0x23, 0x21, 0x23, 0x23, 0x7, 0x3, 0x26, 0x22, 0x1, 0x1, 0x3, 0x22, 0x0, 0x7, 0x23, 0x22, 0x21, 0x3]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_429 &&& dom_429
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 135
  | 5 => 228
  | 6 => 34
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb02f7083
  | 3, 0 => 0xdfd67592d10cf36fcf64a0c96fcce01f44bd6c4626495d7210020e50
  | 4, 0 => 0x86e17476861bfb3f858cfad581d54e1180a38d14809634dc7e47c3367e441a847c2ac5c579e0b1bc7879aa2574f342e472a77edb715c46257111cdcf6f3a2bcb6ec2c0b36eb645f863cc4d1b62e34af06197dab15f1045145cc4776d5c95740d5b959f055a2989cc55f06281547b55e2528f1fc551a9b5534d034dfb4aebd0644ac4972d4a92ffba49625dec44974876414fe8f13f7e51d83f0e930d3aeb5b163a58a855397e5080334641e4303cae412c1595692925f8a8266ef21120dd2a541ea31c661cda545319a0790e195adecd1759f3d51675c67816169a3915e313b715c9ab4011d93ad20eea0dab0bf5c5640b96d2010abfc25809bc6ba201a5c744
  | 4, 1 => 0xef36fbbded4c10e2eb7e62b9ea29caefe952bb46e64a2dbae546d704e2189076deadcb62da5447c5d9f65761d91b5c32d8a5e1c0d794d4a4d71a6c80d6a90ff7d681d6c0d347fb7bd270ebd2d0100455cfef6a5acf82e850ce0e066ece029680cd7de490cacbd2a0ca1249f5c7365f14c2ccd255bc0fa66fb9aaac46b8683415b627cd92b2a4d7e2aef9a014aed266ddae22906bae089028adfb5734ac11796da9cb92b7a96bbb56a7890251a6563e02a51921b2a31c62bda2d675e0a2c0ca76a2033bee9fb4ca489f73e52e9aa31bbc99e6b137987c87069806d04f96da5fdf953517a89338555190ec55d98f54fa9f8ac88cd2889c4061889215ba885e8ba5
  | 4, 2 => 0xfec9dc63faf76b5ef52ae470f50c8366f2782b1ef15416a2f10c84fe
  | 5, 0 => 0x57336c6156cab9b556296be754f8b2d05243861b51a9b55350d9f27d4ffb6ef54fb4811b4e483bab4e1881c6496f712d46345f98455eeb2a43e0023843bbf1d3405758aa3e9727f53b65e5503867b91a38407fe337853a893650e08333a623af33870896334641e431bdeba92f78a5cf2e477a092df52ab42dcdf17d2d7318992d3420b529e1e50c29d2a70d29b9ede129a2ed28248415dc1ef3b2961a6766fc1946752e1480516d146bafb813210e9c130fa5eb0f0fa52a0ed0ad460d48570b0d15bb620b96d2010b912bb20abfc2580a0e7bc60952b7c208fd83fb084ce6cf065022cf056c506e03ae1c64031aa9260113744000b7d61300ac9f640035ba75
  | 5, 1 => 0x9737bbdc970ac65696c1e94d95c795779504eb079398371c9338555193253bc192fe028a91afff16900b151f8fc427458de9c0e68cfe85208a925ca1888c0fa1882835f283b28ade835265978327322a83136db38246da7f821fa14881101d3f8066fed47fe019d97ee5c6037ece07567eae9f7f7ea6ce1f7c0c9914786cfdee7794e0b3775d69937397e3f572c2273e729531b870ab429f6ee9f9ea6eca92136ec2c0b36d61a3af6d3a6a786c288ba86b75cbde6b4e92a769fa173169d47fc8699b657f6925558f6850ee486694331b64167b03630cbc93624583cc5e7b8a035cd2ec625cb614815c9caa675b91be725b6a853b5a390ae157fc9d3457935af4
  | 5, 2 => 0xd990d2e4d891dd35d84e6c76d5b4d9bcd5149131d4c3c330d0926f14ceda6781ce55669ccd5311e2cc6afe1bcbd59110cb872bd7cacbd2a0caa202cbc9fed59cc889f3bac7add55ec71463eac6f5f947c638976cc5de5279c53083c5c492026fc2139100c0e0ec40c099ee24c02b106ac00dca38bf83b17ebde881f4bd77055ab9fe3231b7739728b51b3e46b4e3ea04b13bb5fdb0cc05eaadc5ebb8aa7a0690aa1a24c5a8d2dfeea891ce8aa7890251a7119739a6a5f6b9a69535e6a67d7739a65e0f62a6563e02a62c6e2da58940fea3bc08f7a31c62bda221b480a1c302cea0baef27a0846ed59ece6a5d9ebe09589ce2928c9b0e1ce099e6b13798ed8957
  | 5, 3 => 0xfe897696fe2d28fffe0209fdfcc40114fc12a660fa2a6e5af9ed9926f8fa5feaf81913e8f7a14787f630ca42f5fa7c4af50803b2f34ffc1ff3174f2ef25172aef15be802f04b25aeea9a108ce9c7024ae80cba42e7603547e7213d63e71b9714e689259ee64a2dbae5a22472e598e728e50f82c2e1da8e31e1ada214dee40c6cdea51488dcea22a4db6b3943db18a169
  | 6, 0 => 0xe91adc70dee40c6cdea51488db6b3943cbe70da2cb872bd7c9fed59cba6e77ceb7349c89b6f5a4a5a7119739a58940fe9b5b931996ca60899504eb078fe2317a8a925ca179ee8c0776e5fe7b708f56696696508f661cc803630cbc935cd2ec624fb4811b3ebe612c3e9ef9553e9727f53bfcf2ea385d57c42b6625b42b3eec7d1a2964b7031aa926
  | 7, 0 => 0x9b5b931976e5fe7b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 32
  | 4 => 39
  | 5 => 39
  | 6 => 39
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xf952
  | 3, 0 => 0xacf9d3011d01238cad20d400b4c95300ed58230064a903007ce923
  | 4, 0 => 0x12dab15680212b4609002b3a34120080ace854012dab2528023232419003b5694ea006cad185400e959d0a80211d3249232b46340a8096d558e40118e921a80232b3a1900353a4812008d0959a4
  | 4, 1 => 0x8c9100a80233b3a49002b32546a0096d59124010959d04801ab05075002b3a402a008c74906400d959d0a801a992a4900468474920080ace9940119a1d24801d9d324900355694aa006aacc984
  | 4, 2 => 0xd51920a801aab5069004f6ac55a008e74910400d559a0a802335563d002b4274ca008d1212b40118e95208025c1568d002b3a64820096c958d400ed59d28802340567500465a743200968c9104
  | 4, 3 => 0x11da9d24800e99244100466aace2008d00e92401196a32a801cab3a6500435674ca008ce8e924012e132568015a5427500355668ca008c7480e40119b2b3a8025c56aad00425664aa003a488054
  | 4, 4 => 0x119cab3a8023435675002d5674ca46568c30550119aab348025bd6a4900354e64aa008cc558d401195a30e801a9d24150035566412008cd55a4400d592b0480212b3261002d56742a0076acc954
  | 4, 5 => 0xace99128015a54635004b46486a0046486854012d5a30c801aab4a09002b46182a005678e9940119dab2a8025c2528d00463a48820084ad1854011969d2a80159d1a1500356074a2006a951924
  | 4, 6 => 0x1091920a800e921a15002b3a182a009709eab4011a02f5680233c5675004678acd2008cad18a401190122080212b3a1500466a6892006a94e92400d55a632801d2b3255004656743a009cd54a34
  | 4, 7 => 0xed5a83a8023425671004b6aac42003a6490d400ace990c80232b461900354648120076ace85400f5aab0480212b4a8d004656686a00971612b400d58192a80232b3a25002b4a746a0097091924
  | 4, 8 => 0x212b4a7500423a482a00568c6824012e02b4680232b3a29003a568c2a008cb4e924
  | 5, 0 => 0x9119a9d24a0231d24351aab3a141a808cace8649b1959d1aa01aab325523406aad1ab560ace9956aace950ab19d35568d5ab2568c2a808d0959d49719ab256b2daab528d634584ad1acb6aad4235
  | 5, 1 => 0x11a02b46919d3556756342568c32c66ac159d50119d2b468d55a83a15634256746a808ced59d48cd539d24b19aab3a4d404b6ac95a4680ad41d58cd55a310b1a1353a494046848c924d8d095a35
  | 5, 2 => 0x8cd559d18a01aab46151aab5074cacf96d55a359ed55a30ab19aab3a21633558aceac684cd59d58cd55a31ca023423a4926c684aceac67cd559d56aace990ab2daab46495aab46482ac680d559d5
  | 5, 3 => 0x9919aab3aa0233562ad23355674c2cb8cf5aab56aace920aa0234056752342569ceac66aace8b58cd559d0ab1a12b3a19404674acea35567428458cd58ab46b3daab508d633556741ac67ad55955
  | 5, 4 => 0x96d55a304ad559d3249404b7ad55a4656749105a319aab46a01aab3a151aab4a74cab55674b8558cd55a83ab3daab3a15633f6aaceacb8cd519258cd51920ab195a32a356335567472bd6aad1855
  | 5, 5 => 0x8cace8d10a0232b3a4127b55674cac684f95a3500d55a5469425b5568d404b6a8c92466a74a92500d51920a9365b5568d66b5568c2ac66ac9192597195a31ab195a31a15674b6aad1acf6aad41d5
  | 5, 6 => 0x8cd4e921cb19aab4a7563353a4882c66ab959d501191922092e135568d6135568c2ac670d559d58cace8d18b19a9d24155aab3a342a8096ad18d48cace951aa015a31a152332568c6ac656a118d5
  | 5, 7 => 0x8d09f2b3aa01aab4a7523353a6492b55674c8d59f19aab3aad59ab3a1540353a482a4b8d095a358d095a30ab35aab3a15632b3a345ac6567468556aace8504b19aa83a496335567492d18cd559d5
  | 5, 8 => 0x8d0959d2aa0212b4615232b46486acd8cd55a358d0992b46a0159d1a1527466aad1ac66aad18259f19aa324b19aab547566b556a0eab55674c9458cad41d1ab19aab460140466aacd2468ad55a35
  | 5, 9 => 0xace991a91a12b3a154035568c12466aace9158ce1a9d24ad55a73a1563355674d2b566ace99500d4e9924942335568d66b55674ca808c7491040119aa32491959d3235613556742a8097095a34
  | 5, 10 => 0x9b19aab34ad55a73a6563355674dac66a74b9258cd559d04addaab3a1567c66a7492c684ad41d58cd55a30ca0232d5675233546488ac66aace9458cf5aa324b19aab3a0163425674c2c26aace995
  | 5, 11 => 0xd559d0492a335567567c684ad1acd8cd519259f1959d1aaedaab3a6564c66aad1ac66aad18158d0959d32b19aa73a5566c66aa0ead18d095a350119a9d2480212b3a15232b3a486acd8cd559d5
  | 5, 12 => 0x9b19aab44b19a9d2435404646486a35568c28358cd559d0ca0232b4619233b5674cacd8cad18d58cd4e9222ad55a32a1540425674ca4684d559d5011a12b469223355675404656746a466abd5a85
  | 5, 13 => 0x8cd599d24b363353a495aab3a64b28076ace9948cd55a63ab1a13d568d633b6aaceac66aacc9559319aab3ab19aab3a0565b5568c2ac684ace9258ce959d2ab46342567563426a8c92cf8ccd59d5
  | 5, 14 => 0x8d0959d2eb19bb556755aac56742acf8d0959d5
  | 6, 0 => 0x119aab4693e335568d63355674cac66aad192500d559d0a919aab5075633556742a8096d55a348cd559d2aa01aab4615233564ad1ac66aad42359719aab46b19aab46156335568caa808d0959d4
  | 6, 1 => 0x11a12b4680232b3a35233566acea808cd4e9249b19aab3ab1a135568d633556746a808cad18d40119aa324936335568d40466aacea466aace9759f19aab3ab19eb5568d6335567492806aace994
  | 6, 2 => 0x2335569ceac684d559d5
  | 7, 0 => 0x8cd559d48cd55a34
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x110000005511000000110f0000000f0f000000000c0000000c0b0000000b0a0000000f0500000005030000000f030000000300000000ff00000000f000000000cc00000000550000000033000000000f
  | 1 => 0x75000000305f0000000f550000005555000000545500000050550000004455000000005400000054500000005050000000004400000044440000000033000000ff330000003333000000003000000030
  | 2 => 0xdd00000055dc000000dccf000000cfcc000000ffcc000000cccc000000c0cc00000088cc00000000c0000000c0bb000000bbaa000000ffaa000000bbaa000000aaaa00000088a0000000f07500000075
  | 3 => 0xfc000000ccfc00000000fa000000faf5000000f4f5000000f0f4000000f4f4000000f0f3000000f3f0000000fff0000000fcf0000000f0f000000030f000000000ee000000eeee000000aadd000000cc
  | 4 => 0xff000000f0ff000000eeff000000ccff000000c0ff000000aaff00000050ff00000044ff00000033ff00000030ff00000000fe000000fefe000000aafd000000fcfc000000fcfc000000f8fc000000f0
  | 5 => 0xff000000fcff000000fa
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xd8efbf4cb7fbd9fd30dc749905a5a1282002982014e923c0400110400092048000084000528086010004410002481200002100014a021804005304029d24780800a608053a48f01000441000248121c2e7760bd5b6e5ab85cacc17822d8854081850035290968a1533a016ad332d0c0e1620b0112c008000420002940430
  | 1 => 0xbf7e7affcad6f697108d4c980f7491eb63befd32dfef67f6c77dfa65bfdecfed8ef3b4cb2d3d19d918f4e986f7693fa211889300a490256877cea25bf4ccb6d0ef1944b2c1910d008c00880500000902061400d4a425a0000000000000000ffffffffffffffff7efcf5ff95aded2e3d1889f42a491a55bbf2c7be5625b03
  | 2 => 0xd8efbf4cb7fbd9fda1df3a896fd332d922069c20d4ed27e385ceec17ab6dcb540818500352909688102020060020210000000000000000000000000000000040810100300101097efcf5ff95aded2ddee776cff5b6fda9b9c2c59e4225b01271040b3480426020e00006210000c01dee566cfe116dc2ffffffffffffffff
  | 3 => 0xc7c785753fa90f6d0e8c00ea15000c0bdffd67dfeb16dc3ffffffffffffffffffff7bfffad7f79fefffbbefffdb7edfdffd67dfeb16dc3ffffbdfffd6bfbcff7ffddf7ffedbf6fefffbbefffdb7edfdffd67dfeb16dc3dbbf2c7be5625b03874600750a800604cf238b66fa5a5ed49c4102cd2010980e463d3a61bdda4fe
  | 4 => 0xffff7bfffad7f79fdfafcffeff7edfff3f1e9df4feed3ff67e391be9d49a3ceaf5662ff4a966697bfde76fb75a7af3b3f1e9df4feed3ff5fbf3d7fe56b7b4bbf7e7affcad6f6971e8c44fa15248d2bdfff77dfffb6fdbd3ab207ba5421303ffffffffffffffffefffbbefffdb7edfdffd67dfeb16dc3fbffacfbfd62db87
  | 5 => 0x3fffffffffffffffffffbdfffd6bfbcf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x40001c000005800080003800000b003dfafc7bfdc09f3c3911e80391810268b32b600571020071ab97e3d7ae04f943572fc7af5c09f28131000e210002c28c5c8b1ead6007ca0898123d50c00f902373087e35181e0a8402000800300005890c20105060002a080003800000b000130007a21001e0042e410f46a003c10
  | 1 => 0x2230000428188155eff7e3dffe35fbe898c00710a06365511180002140c40aa223000042818815444600008503102a888c00010a06205511180002140c40aa0010000008188104002000001031020888c00010a06205511180002140c40aacdccb1fad6607caa898123d50c00f9010002400808001200000000000000000
  | 2 => 0x36334fc5299fdb55767edc2af3ff06fffffffffffffffffdfffb7fefefffdbfbb3f6e1579ff837e746e9c2a53ff06beecfdb855e7fe0df9919a70294cfc1aa08140e1008fd830fbb9ffff7afcefd57773fffef5f9dfaaeee7fffdebf3bf55d9cffe3bd7e726abb21ffc26a7ce0d54201038400394082931800e2140c6caa
  | 3 => 0xbb3f6e1579ff837e64669c0a533f06ab677ff8ef7ffe9eb951a070a147ec1af2a340e1428fd835e54681c2851fb06bca8d03850a3f60d7a66a4ffd477effc78ddc2ff8dcfdfb2f12385c20b1fb065c2050384023f60c380080700044ec18200100e00089d8305f7fffc7fffff4fffeffff8fffffe9ffdd9fb70abcffc1bf
  | 4 => 0x7a37de172bff87dff7fffc7fffff4fffecfff85deffe1ffbd1bef0b95ffc3effbfffe3fffffa7fee467bc0e573f0fa9c8cf781cae7e1f53b79eff7d7cfffea7233de072b9f87d4e467bc0e573f0fabeffff8fffffe9fffdffff1fffffd3ffbb3f6e1579ff837f767edc2af3ff06feecfdb855e7fe0df9d1ba70a94ffc1af
  | 5 => 0x3ecfff85deffe1fffdffff1fffffd3ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x50810028400012204006103003081001840000a20400510000108180084080042000000040000018000008000002000000
  | 1 => 0x2812404049103024880003840c01a20600a103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 40 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 82 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 18 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 82 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 82 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 82 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 82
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
  | 4 => 130
  | 5 => 210
  | 6 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x7ae5d81531625568
  | 4, 0 => 0x85a4902783136db381605e2d811aa1397ea6ce1f7e317e7f7d6285d979ee8c077981bd60775d699376e5fe7b729531b86ee9f9ea6e51d85a6b8985bb693bc2fb677b236b6443ba53641c811c6333f5ca630cbc93615687945d5fb9735d081b8d59ce85e659b0ee4a58f3989a56cab9b55578f769556b1d1e52e7d4f54e1881c649cce0de46504b4f455e34c9406e46463ebe612c3e9727f53e6db65237abb30e3781dd9836bfe56632b7b2322fe7a61c2d3420b52d238a562cab7ab429a2ed28288db95d25a0d8b521288dcc20e8a02b1e7be32f1d9c02061bf8b1a81ac037a61a98fe6f1a6766fc19a14820124a50c80ed0ad460babb256063f93b4031aa926
  | 4, 1 => 0xfbe9fcabfbdab21cf9791de9f8fa5feaf7e972c3f7db1b1ef5f1d25ef4e54a2ff17c0e16f17b4fd9f0b00640f09a24faf03c97d6ecc1ce6fe995107de7213d63e22fd6f6e1c9ff16e1ada214e19358a5e152719adea51488dd2a9491db6b3943d990d2e4d7651d7ed611587bd4b288d9d484cb4cd3841507cd7e807fcc96f060cb872bd7caf30bd7c7af8260c76d36d8c0e0ec40be89cfc2bd380d76bbcfc093b9fe3231b96977bfb6f5a4a5b51b3e46ae0f615cacfefbd3aa1a24c5a8609472a7119739a67d7739a3439bf4a31fc845a2771b479d524bd29c6b57a29b5b931998c637b0970ac65695889d93935f8e8890f38a4c8db1579988f0f03386f65273
  | 4, 2 => 0xfed36d22fe56b1f6
  | 5, 0 => 0x4bb4fb0d4a54fd754986e4194922905b4818e86542edd8774220bbf1421e9e7d413380713ebe612c3e9ef9553dcfef2e3bfcf2ea38df7362385d57c4350bc637347b1b4f31ac9a22313718f1304787e72eb1383b2da5a8992d8082a12d275cb12c645ddf2b6625b42b3eec7d2a50ee18292a829a26ee1fba25fe8a5525d7511e256bb5e324f9dc8f233ca8fa20e1726c20a3ad1a1fc6795f1f6a6d9a1f670f001d31f2431ca27fa61b5aa0381a2964b719a14820195b4b5b184212fe139b47df138d5dbe11ffe7fd11db4be51197b2f50f308f110bf6b3cc0b0311310a1d5da508e4a9eb0899992c07bb7a7805f638b604bbd7c303d5559b03cf1808000e813e
  | 5, 1 => 0x93532e4792bf07eb906e55668fe2317a8f54ee308e51c0628d97bc068cc6215f8c7daa838c56714c8ac538fc866d617e8497137f846dad8081e87ac481be47b38143269b811a61687dec37cc7c0eda377a58d5bf79ee8c07772c433d76e5fe7b755d59777254cbeb715f192f708f56697058af396f49dbb56f22a27e6edd99a96d9824f96b9580816a6094426a36aa496a0f71126985ef77695831ea6888f0826696508f661cc8036333f5ca6072878860217ee15f3cf6405edcd0f95e2627a45d48b3155c9a88a15bf16a365a976a9c5a703165596af1855928864757ba942b5578f769554abe4753e4bdb75326ccd952e7d4f5529d9bad527662764fdbba52
  | 5, 2 => 0xe3c68734e201c768e133ae0ce10c74d5df911751dcb9f5b0d9b79461d98c755fd918f704d8e8a108d79d11c2d6da06b3d4903f05d3a37f4ad289e056d1450584d097ac2ccff1d7a4cddbde10cce65364cbf0d4b4cbe70da2cad4df26cab10b77c5e6928cc5e53db1c5516dacc4a547d2c2eaa0a9c03e3c40bcbc8406baf0d1baba6e77ceb96977bfb8748e06b8446112b7349c89b6f5a4a5b4a36266b4730c6ab457c618b09efc93ad76257ba99595a1a8f2967ea8dd7d44a8d31da2a7f5697da7717904a4798b7aa25e4798a168bddba01c6dd19e35cdce9ccadc449caa4f869c6b57a29bb57bcc9ba1d7db9b5b931999b1883599864958990950da96ca6089
  | 5, 3 => 0xffbc0d5efda29badfd9380cdfcfbc3f3fb544842fa7e1df8f6c322dcf6122b4af4d0e090f2844f09f00abccfefd6b343ef0899e7eeab79fee91adc70e8a026c4e854d694e58bfcb6
  | 6, 0 => 0xc5e6928cc4a547d2b550386fa7717904a25e4798a170fdee92bf07eb8ac538fc8634066c7254cbeb6985ef775e2627a458ef955a45105ad941338071309d26542e089f381cbdebd3195b4b5b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2b5
  | 4, 0 => 0x2ad0e79a603186e281c0435e0734200a92101048280c88c964598c5099085b90224d0d7cc02088c8
  | 4, 1 => 0x31953016642a101718ab30901750aa709539b4cb2a00e305015020e400ad62155498470b94500001
  | 4, 2 => 0x0
  | 5, 0 => 0x104a2000010000400420091c612005100803100e03c0000020010c00002068080118887004a28024
  | 5, 1 => 0x30880015c16bc0033826520c108043000a2435e2309407000100400111601044d7a8c000006101c0
  | 5, 2 => 0x9800e0188431966004a80082101949020425cc0510022308420080a40404100040a906104c0288c0
  | 5, 3 => 0xa000c20156808401305c0
  | 6, 0 => 0x4010002000400000000000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 25 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 1 => checkCutEntry dom_263 roots_263 4 s ws hint
  | 2 => checkCutEntry dom_361 roots_361 5 s ws hint
  | 3 => checkCutEntry dom_423 roots_423 6 s ws hint
  | 4 => checkCutEntry dom_426 roots_426 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_429 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_263 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_361 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_423 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_426 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_429 goalM u ys) : RunD dom_429 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_429 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
private theorem z4_120 : ∀ i, 120 ≤ i → i < 135 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 120 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 135 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120)))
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
private theorem z5_216 : ∀ i, 216 ≤ i → i < 228 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 216 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 228 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96))) (range_split (range_split z5_120 z5_144) (range_split z5_168 (range_split z5_192 z5_216))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 34 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 34 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_429.map (· &&& dom_429)).sublists.all
  (rootCheck dom_429 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_429 roots_429 goal_429 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_429

theorem low_429 : Lower dom_429 roots_429 goal_429 8 := S_429.noCircuit

def dom_431 : Nat := 0xff000000ff0000
def goal_431 : Nat := 0xfe000000ab0000
def roots_431 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
theorem low_431 : Lower dom_431 roots_431 goal_431 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa0000, 18, 19)] (by decide +kernel) (by decide +kernel) low_117

def dom_439 : Nat := 0xff00ff
def goal_439 : Nat := 0xab008b
def roots_439 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_439 : Lower dom_439 roots_439 goal_439 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff0000, 5, 21)] (by decide +kernel) (by decide +kernel) low_426

def dom_443 : Nat := 0xff00ff00000000
def goal_443 : Nat := 0xfe00ce00000000
def roots_443 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_443 : Lower dom_443 roots_443 goal_443 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_275

def dom_444 : Nat := 0xff00ff00ff00ff
def goal_444 : Nat := 0xfe00ce00ab008b
def roots_444 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_444
def pairsG : List (Nat × Nat) := [(18, 50), (5, 7), (18, 19), (36, 38), (6, 7), (5, 21), (48, 49), (48, 52), (32, 34), (2, 3), (2, 34), (22, 54), (22, 23), (37, 53), (32, 33), (20, 21), (36, 52), (6, 38), (37, 39), (48, 50), (20, 52), (37, 33), (2, 0), (48, 16), (4, 0), (5, 1), (18, 16), (32, 0), (20, 16), (2, 19), (32, 49), (4, 38), (6, 39), (2, 50), (48, 53), (18, 54), (32, 35), (18, 23), (5, 39), (37, 55), (2, 38), (5, 53), (36, 54), (20, 54), (20, 23), (32, 52), (18, 51), (5, 23), (48, 51), (36, 53), (22, 55), (32, 38), (20, 53), (6, 23), (2, 7), (6, 54), (32, 50), (4, 21), (48, 54), (4, 52), (4, 7), (36, 39), (2, 35), (36, 33), (2, 1), (22, 21), (37, 38), (6, 3), (48, 17), (22, 7), (6, 34), (5, 3), (22, 52), (48, 34), (4, 1), (5, 17), (32, 16), (18, 3), (22, 50), (48, 33), (22, 19), (37, 49), (20, 17), (2, 16), (37, 35), (18, 34), (5, 33), (36, 34), (37, 21), (32, 1), (22, 38), (18, 17), (4, 16), (37, 52), (37, 7), (18, 0), (22, 16), (37, 1), (36, 0), (20, 0), (5, 0), (6, 0), (48, 0), (18, 55), (2, 23), (32, 53), (2, 54), (32, 39), (20, 55), (4, 23), (36, 55), (2, 51), (4, 54), (6, 55), (2, 39), (5, 55), (4, 53), (32, 51), (4, 39), (32, 54), (48, 55), (22, 39), (5, 52), (6, 21), (20, 38), (48, 35), (37, 51), (4, 33)]
def r1sG : List Nat := [0x12, 0x5, 0x12, 0x24, 0x6, 0x5, 0x30, 0x30, 0x20, 0x2, 0x2, 0x16, 0x16, 0x25, 0x20, 0x14, 0x24, 0x6, 0x25, 0x30, 0x14, 0x25, 0x2, 0x30, 0x4, 0x5, 0x12, 0x20, 0x14, 0x2, 0x20, 0x4, 0x6, 0x2, 0x30, 0x12, 0x20, 0x12, 0x5, 0x25, 0x2, 0x5, 0x24, 0x14, 0x14, 0x20, 0x12, 0x5, 0x30, 0x24, 0x16, 0x20, 0x14, 0x6, 0x2, 0x6, 0x20, 0x4, 0x30, 0x4, 0x4, 0x24, 0x2, 0x24, 0x2, 0x16, 0x25, 0x6, 0x30, 0x16, 0x6, 0x5, 0x16, 0x30, 0x4, 0x5, 0x20, 0x12, 0x16, 0x30, 0x16, 0x25, 0x14, 0x2, 0x25, 0x12, 0x5, 0x24, 0x25, 0x20, 0x16, 0x12, 0x4, 0x25, 0x25, 0x12, 0x16, 0x25, 0x24, 0x14, 0x5, 0x6, 0x30, 0x12, 0x2, 0x20, 0x2, 0x20, 0x14, 0x4, 0x24, 0x2, 0x4, 0x6, 0x2, 0x5, 0x4, 0x20, 0x4, 0x20, 0x30, 0x16, 0x5, 0x6, 0x14, 0x30, 0x25, 0x4]
def r2sG : List Nat := [0x32, 0x7, 0x13, 0x26, 0x7, 0x15, 0x31, 0x34, 0x22, 0x3, 0x22, 0x36, 0x17, 0x35, 0x21, 0x15, 0x34, 0x26, 0x27, 0x32, 0x34, 0x21, 0x0, 0x10, 0x0, 0x1, 0x10, 0x0, 0x10, 0x13, 0x31, 0x26, 0x27, 0x32, 0x35, 0x36, 0x23, 0x17, 0x27, 0x37, 0x26, 0x35, 0x36, 0x36, 0x17, 0x34, 0x33, 0x17, 0x33, 0x35, 0x37, 0x26, 0x35, 0x17, 0x7, 0x36, 0x32, 0x15, 0x36, 0x34, 0x7, 0x27, 0x23, 0x21, 0x1, 0x15, 0x26, 0x3, 0x11, 0x7, 0x22, 0x3, 0x34, 0x22, 0x1, 0x11, 0x10, 0x3, 0x32, 0x21, 0x13, 0x31, 0x11, 0x10, 0x23, 0x22, 0x21, 0x22, 0x15, 0x1, 0x26, 0x11, 0x10, 0x34, 0x7, 0x0, 0x10, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x37, 0x17, 0x35, 0x36, 0x27, 0x37, 0x17, 0x37, 0x33, 0x36, 0x37, 0x27, 0x37, 0x35, 0x33, 0x27, 0x36, 0x37, 0x27, 0x34, 0x15, 0x26, 0x23, 0x33, 0x21]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x40404000000, 0x50505000000]
def goalM : Nat := goal_444 &&& dom_444
def NN : Nat → Nat
  | 4 => 9
  | 5 => 61
  | 6 => 137
  | 7 => 69
  | 8 => 10
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe5ec5107d8eba1db943322cf8be5869c6a9fa1c366b3c5133fd7bc2836e49010047e96d5
  | 5, 0 => 0xfef08030fb04319dfa553fade9699b91e2935e5ae0ea96c4d2955d2cc644c99bbf513ddbb7ea1c59b64deac9b5e7a79eae6fb721ae6645efaa1bfce9a48d6d549d78469494b82fde8a64349789f1209286456055857300408487a54e7930f7336f7b10cf6e93c1946c9001406961b4a5677079be66f3e02163c9ed29639cd5285e74db5458ba063a57bc18235349f18e4e36d87c4cc009674b9603d349cf8c5642583f1640736cb2365369513526800130dc015f2f730daa2c6031b6290801a3267fe19223c5f94822e5cc7e1e80510b1e4502070cd9f0070ad769a70880c376086ae5680435ed0302ff4ef702fd44d000be1317
  | 6, 0 => 0x7ccafb1d7bf89b087b0d4016798bee117886a01972dbea28714974356eb5a9a06e77e1796d1e75036b2c805766e1a9e462d1ebf65fe0a0845d628fba5ba866b65a66700e5a5ce53b59536b5558f13ea057e7a62556120ec853061a9752d6de0e5057e5294fec83d149ae208d476c3cb3472ed4d24345a42f41d80bf84045a7463d3693583a5fd7c93a06fa5b396af5ab38ddd9de3876882833991e153385ed6e30e572912e578de72c912aec29c4b64e2919a3ff2786af9e2303c3741ec43f051e6cafff1893647f1696a5e516421f02145df15f12e6967e12e314db128383ec0b52e2f009bd73910861319b07c3c963065caa57057c0eb902edbe81028215af
  | 6, 1 => 0xdbe219bbdb7670e9db2fc1aada5d6195d9d34bb3d982e1a3d72b9a76d6e4eb37d5e6fd20d5380b30d43e5af9d1db291ecac3f5c1c9fb2a5fc94157b6c4cdfa86c34ca881c2d2d611bbc75647b6f53a3bb69a75d8b433a2b9b364f025af79693daf06e65caef3e41cae7d0fb8abee60bfabe1d277abd29d36abcf7badaacecb23a9fc6b0ea911101ca753a14ba41d4f22a1cc09a5a127951e9ffd8ab59db6ff6f9bf6f48f9779d8d196ecdf0b9595c06494589eef92230ff79070db0e8d27fdf38c332f018b85064e8ae0a0d88896a5d286e9c5cb86aba873867ca25285eb762b85d7d83384fec86c84c2d98484507ccc83e6eee781688a0181663ba07e5bb52f
  | 6, 2 => 0xfbc0e648fafc5b89fa3ca624f982df98f6b66afaf2d1ca8cf04cfc7cee02036ee24bb574
  | 7, 0 => 0xece08e9de9576554e7d6134fe2ec55e1df48f99fde1e2226d891550bd887ca38d6128b22d37d4eead36b5dc9d3461684d2cda099bc7cb5cbbc67f6b4bb53954eb9d24349b4d44326b1452999ac3a71bea5797ee4a542467e990c6155895fdb3b87e8588e86b568b9856379f184f7d11f80acfaac7e36a1b87cb2619479ebcb45792c266a74e14ff7737c8a9572c2b7ec725ca4546d05db7a6c54364760769a715c49072359a155e6595aa6a75888469257adc6a046dd7ff1463ad9dc460f4bda39f23b4436a95e293580ea2a33d40a232e45371d2a05798726930a922441c5151e286fb2183709d6180b7bd413c0a5610e7be9980a5e13fe03de457100d1709f
  | 7, 1 => 0xff936efefc01a981f3a1be04f3763002f0ed9ce9
  | 8, 0 => 0xfc6186b5f7570b67c9533b619661eed3963660d182092a6e55bbd1f427b801ee236d2b7b0322b61c
  | 9, 0 => 0xa5e2e6eb
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | 9 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0xdf3a5749de4014de890a4df0917498e2834df390d4deba584df4a4a4ce45c14
  | 5, 0 => 0xad85ce0d6d91e5c15df5ce45d745ce2835deba572977b647975eab8de5d75be37975df0797416b8de5c05ade5c70d6b5d32815d6b5ca1d77add5c65cd740a056c5d02835
  | 5, 1 => 0xd705d02977c9740a5df491729735d340a5ae35ca0d739174035ae47d70577b9e5c65ade5c60575bde5c75deb91f5d6b9172815ae57970577c5740a5de485729737973835
  | 5, 2 => 0xcd738a0d77ade5c75deb90d2977ae45c95c5740a0d77c1740a579a5d0056b8de5c15cde5d0056b91d5c155ce2840d595ce2835ade5c71577ae46175d715ce296b38d2835
  | 5, 3 => 0x37ad74ca5037ce45d37ae35ca5d70797416b79c5d05cde5d34177aa45ca5dee91e5d77ae45cb5b5740a05779172845e6b7971d77b5740a5
  | 6, 0 => 0xdeb7974096e77ae47976eb5ad740a6deb91e5c16deb81e5d06db5ade5ce6035c5740a5d6b7974906d6b7973826ad75902836d737974036e6b79b5ce6deb7974086ade7574016d6b5d02806e6b5d02836
  | 6, 1 => 0xade5d3402602d7974015eb7ad740a6d6b7973886037ae45ca5d6b8de5c76deb91e5c66ade6d74006037b5e5d05d6b7975506035cd738a5d6b5ce2836d6e7974066df5cd740a6deb6d740a6ade5d340a6
  | 6, 2 => 0xade7574036ade6d73836ade5d03c36deb8de6d760335d02835d6b6d738a6e37ad740a6d6b5d440a602b5d02815d715d02886d6b9237976d6b81e5ce6eab79b5d06037ade5c65eab89e5d06deb79740b6
  | 6, 3 => 0x37ae37975037cde5d05037ae47575deb75740a6d6b5d02896ad740c2836df5ade5c66ade5ce2836d6b81740a6deb9237976deb91e5c36df5ae45ca6d6b79b5c76ade5d340f6df6ad740a6ad74d02836
  | 6, 4 => 0xade5d64036e6b7974d0602b7974c15039ae37975e6b8de5d06035ade5c75db5ad74086d735d02836d7179740a6d6b7974076ad740a0c06d6b7975866deb5d02886adb5d02836037ade5d35d6b5d02816
  | 6, 5 => 0xdf5cde5d06df5ae47576d6b7de5d06e77ad740a6deb5d02816d6e91e5d06ade5d01836eab79d5d06deb5d02896deb91e6d76deb79740c6ae45d02836ade5d24036deb9227976db5ad738a6ade5ce0c26
  | 6, 6 => 0xade5d02816e75adb5ce6dab5d02836d6b5ce2886e75ae37976ad740a0c26d6b7974506deb8de7576035cde5ce5ade6d74016eb7ae47976e6b89e5d06d6b5d540a6deb91e5ca602b5d340a5df5ae37976
  | 6, 7 => 0xd6b7973806e6b797383602b8de5c350337974035d6b5d340a6ae37974036e75ad738a6035ae35ca5035ce45d05d6b8d740a6adf7974016ae07974026deb7de5d06d6b79738c6ae0797383602b91e5c15
  | 6, 8 => 0x2b5ce2835d6b7974096d6b89740a6037cd740a5deb5d02836d6b91e5c16ae05d02836deb91e7576ad740a2036
  | 7, 0 => 0x36d6b5d02980ade5d00c26035ae379b5db5ae379b5d07000ade5d34177d6b79d5d07039deb7974180deb7974016035ade5d01980ade5d0283602b91e5d00d80d6b91740a6d6b91e5d019c0d6b797590602b79b5d00d80d6b7974016
  | 7, 1 => 0x37ade5d00d80df5ad740a6035ade5d03180ae07974036d6b91e6d741f5ae489e5d07039d6b6d74180d6b5d02886035ade5d34180e75ade5ce6000d6b8de5d40035cde5d05035ae37974180037ad740a5d6b79740a0df5ae47974037
  | 7, 2 => 0x37ade5d02980d6b7974026039ade6d74180d6b7973836037ade6d7418002b5d0283503ad6b79741bad6b91e5d07035ad759029b5ae479740a7035ade5d00180e6b7974036039d6b5d0298002b7973835035ae27974180035ad738a5
  | 7, 3 => 0x35ade5ce2980df5ae47976df5ade5d029c0d6b7974086e75ade6d741c0ade5d34036035ade7574180d6b79b5ce6000d735d02977d6b79b5d07d6b79740a21c0d6b5d02836000ade5d00540eb7ade5d06036d6b7974180037ae47975
  | 7, 4 => 0xd6b6d740a6037ade75741b9d6b79740a7e75ae479741c0d6b81e5d06
  | 8, 0 => 0x35ade5ce5df5ade5d06037ade5d05d6b79740a6d6b91e5d06d6b79b5d06d6b797403602b7974035035ad740a5e75ade5d06
  | 9, 0 => 0x35ade5d05
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000a000f000f055005500550055330033003300330f000f00ff00ff0f000f005f005f0f000f000f000f0f000f000a000a0f000f000000000500050055005505000500050005050005000000000000ff000000ff00000000ff00ff00000000f000f000000000550055000000000f000f
  | 1 => 0xf000f000f500f5f000f000f000f0f000f000a000a0f000f0000f000ff000f000000000f0000000f00050f0000000f00000cf00cf00cf00cfcc00cc00cc00ccaf00af00af00afaf00af00aa00aaaf00af00000000aa00aa00ff00ffaa00aa00fa00faaa00aa00af00afaa00aa00aa00aa
  | 2 => 0xff000500ff0055ff000500ff0005ff000000ff0055ff000000ff000fff000000ff0000ff000000aa0000fe00fe00fe00fefe00cc00fe00ccfc00cc00fc00dcfc00cc00fc00ccfa00fa00ff00fffa00fa00fa00fafa00fa00aa00aafa00fa00000000fa000000fa0000f000f000ff00ff
  | 3 => 0xff00ff00fa00faff00ff00f000f0ff00ff00af00afff00ff00aa00aaff00ff000f000fff00ff00000000ff00cc00ff00ccff000f00ff000fff000f00ff000aff000f00ff0000ff000f00aa000a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xde5b303b75574dee1ab49ac19336b832bbf7ffed9eadf77bffff7d3ffddbdfddf5f97a5e73d69e94bf1bbed4dbbde1eabfffbff99e6dfffb5ffdfb7fffdadff7bbf7bfe99e2df77b5ffd793ffddadfd521a48fc08a28b2114549613e6cc847c521a00a400200921005092014488841c021a00a400200921005092014488841c0bbf7bfe99e2df77b5ffd793ffddadfd521a48fc08a28b2114549613e6cc847c521a00a400200921005092014488841c0ccffef3673da1ccdfbeaa7d3eb67673a9e5fb5b99c6d6deb5af4db6bb7529e379e5b303914454dea1ab49a41931298329a57b5a99c2d656b5af4592bb5529e1500048580882820014040412a24400605
  | 1 => 0xde5ff5bffdff6deffaf6dfebb777be3fde5b703f75d74deebab69ec19337b83a4408401661d20884a00286c00225202a4004c586e9ba2005e04245aa2465260d4000400661920004a0020480002520089a5330291405456a1ab4180191129810120010090405412200141800101098002ba68fe18e29f37b45ed613f6cca5fd50a0685a18c29616b40e4412b24421e1565ac8fd2eb7aba954549e3fe6eec67e765a80a5263529a940509a2d44aac61e261a00a42631292140509209448ac61c0de5fb5bbfd7f6def5af4dbebb776be37de5b303b75574dee1ab49ac19336b832440c8592e97a28854040c3ea266426274408001261520884000082c002242022
  | 2 => 0xbbf7bfe99e2df77b5ffd793ffddadfd533a49fc98e2df333455d793e7cd8dfc5bb57b5e99c2de77b5ef5592fb5da9ed5330495c98c2de3334455592e34d89ec5330010c98c25e3320415582c149898c5210000400000821004010004008800c0de5ff5bffdff6deffaf6dfebb777be3f1a0695a98c2d616b40f4592b34529e159a57b5a99c2d656b5af4592bb5529e151a0695a98c2d616b40f4592b34529e15de5ff5bffdff6deffaf6dfebb777be3fde5b703f75d74deebab69ec19337b83a4408401661d20884a00286c00225202a4000400661920004a00204800025200812001009040541220014180010109800de5ff5bffdff6deffaf6dfebb777be3f
  | 3 => 0xfffb7a7f77d7dffebfbfbed5dbbff9fafffb7a7f77d7dffebfbfbed5dbbff9fa65accfd6ebfaba95e54be7fe6eed67ef65a84a5663d29a94a50ba6d44aad61ea61a4cfc6ebbab215e54b65be6ced67cd61a04a4663929214a50b249448ad61c83b0695e98c2de37b44f5592f34da9ed533a49fc98e2df333455d793e7cd8dfc533a01ac98e25f332051d783c5c98d9c533a01ac98e25f332051d783c5c98d9c521a00a400200921005092014488841c0
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xb5e7b8041000022327692e50004b0321481047db4a853440d882d0a9ddb0d898c10027fbb4e9d138a1222045ff1e0e0e820a17fdbfffefbd361d0327fe8d777e020807f9afffed9c10140127fe84745e020807f9afffed9c10140127fe84745e02080020af7eed9c101401262284745e020800000f2c240c1014012402845410000007d90a85240010000021dc805010000007d90a85240010000021dc805010000000000a042400100000200080501b244087ec6f0a6edf04801518b66471a0800217fdb0d3cbb126090203fc09236080021004100002212609020000090320000007d90081000000000001dc000000000007f9a0d3c99000000003fc00204
  | 1 => 0x1fdf7ffdf50811263efebfed9dd7b8ba1fdf7f80650001263efebfed8017b8ba1fdf7f80650001263efebfed8017b8ba17df5effbe0d3d9d2c9e2fcdbfd72a8c17df5e80240001042c9e2fcd801728880d9b7780210001020eb6beac0011b8a00d9b7780210001020eb6beac0011b8a0f3effdffdefffefdf5edddfbffee5f5f73effd8044b162ec75edddfba00e1f1feb7efbffdbfffefbf377d2f77fecf777eb7efb824bf7eefbf377d2f7622cf777e37eda8000f2c240e11742d7402c6541eb7efbffdb5fbcbbf277d2f57fe4f276eb7efb824b57acbbf277d2f56224f276eb7efbffdb5fbcbbf277d2f57fe4f276eb7efb824b57acbbf277d2f56224f276
  | 2 => 0x4dbbf7fdb9af5b520fb7feae7dd9bde54dbbf7fdb9af5b520fb7feae7dd9bde54dbbf7fdb90f59120fb7feae7dd9b8e54dbbf7ffbb0f7d9b0fb7feae7fd9bae54dbbf781390f59120fb7feae7499b8e54dbbf780290749120fb7feae6019b8e5ffffff826ff7efffffffffffe23fffff7fffff806db76bfe7fffffffe01fbfff7fffff8065b163ee7fffffffa01fbfbf7fffff8065b163ee7fffffffa01fbfbfffffffffff5fbdbffefffffdfff7fafeffffff826f57adbffefffffde237fafeffffff826f57adbffefffffde237fafef7ffde8024528104ec9f6fddc03768c84dbbf780290709120eb7feac6011b8e41fdf7fffff0d3dbf3efebfedbfd7babe
  | 3 => 0xffffff826ff7efffffffffffe23fffffffffff8065f2c366ffffffffc03ffdfbffffffffffffffffffffffffffffffffffffff826ff7efffffffffffe23ffffff7ffdeffbeffffdded9f6fdfffff6fcdf7ffde8024f2c344ed9f6fdfc03f6dc97fffff817dbf7bfe7ffffffff49fbfffedbbf7ffbbffffdbcfb7febe7ff9ffe5edbbf7833bffffdbcfb7febe76b9ffe5edbbf78139ffdb52cfb7febe74b9fde5edbbf7822bf7efdbcfb7febe6239ffe5
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x308080000018400000000a202000000210500000010820000000840c00000042040000002101000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x808180000038414000001c208000000e102000000708080000038400000001a20a000000d104000000688100000034404000001420a000000a10400000050818000002441000000122060000008103
  | 2 => 0x446101800021308040001024406000080e20400000488818000024040c000011a208000008c104000004608180000134404000009a200000004c10100000260800000012040000000242060000011103
  | 3 => 0x14089018000a038810000501a408000280920400014011020000a00880c000309a402000184c2010000c0710080006034804000300a40200018022010000a0710080005034804000111a408000088c204
  | 4 => 0x1c261008000e034804000701240800038062000001c011008000d2348100006918408000344c2010001a071020000d0248140006812408000289120300014469020000a23081000051184060002812203
  | 5 => 0x240690200012034804000901240800048052010002248101800112308100008918406000444c201000220710200011038804000881440800044092030002204101800110188040008014408000388c204
  | 6 => 0x9a071008004d034804002680440200058912030002c481018001604480c000a92040600054122030002a051018001404880c000a014406000488d20400024461020001223080c000909a402000484c201
  | 7 => 0x128071018009400880c004881c408002440e200001220690200091018804004880c400002400e20400120069020008d230810004681c408001440e201000a20690080050038804002801a402001344c201
  | 8 => 0x1aa05101800d404480c006a012406003440a204001a204902000d101880400680144080034009204001a003100800d0014804004a82440600254112030012a081018009500880c004a0244060025011203
  | 9 => 0xa898071808544c018c042a0901a608150480d3010a81c069820540e034c042a0701460815038063010a014069820011502880c008a81240600454082030022a011018011402880c008a0124060045002203
  | 10 => 0xc82c0898186412044c0c320901460618028113030b0224618205811130c042c0681460816034093040b01a031808580d014c042c0481a608160140d3010a918469820548c038c102a46014608151304d301
  | 11 => 0x4c01c04981a600e008c0d2a6800c602950480d3014a80c07180a5406034c052a0300a60295018023014a80a06982a5011038c11280681260854034053010d02a4818186490244c0c3248024606192400a303
  | 12 => 0xac00408981c6414028c0e320401460719020093038c00405181c500d024c11b28a014606d9058113036c81409181b640a044c0db205004606d50444c3014c80408981a6011024c0d30070246069803811303
  | 13 => 0x56412020c0eb201120607580440e303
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
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 59 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 27 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 59 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 59 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 59 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 59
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
  | 3 => 1
  | 4 => 9
  | 5 => 274
  | 6 => 1022
  | 7 => 349
  | 8 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x5719a63d
  | 4, 0 => 0xfb04319daf54527285456bfd83d1eb5582f6407e70e4d68b654b3f2e609d07453531662a
  | 5, 0 => 0x405998b33fa135213f8e4a523ef9c9cc3d0d65e83c7e11d73c085ec83b7fd2c83a5fd7c93a5bc84e3a2247cb3888250d37d4a01437a0b86936f9077a35c087cb35631f7d34ee27b633b0142532a9363b31a310e330e5729130a7e293307d8dfc2e45371d2d3506fa2c912aec2c83d1d42c659cea2c43252c2b460d662a98d475293f8c982711dc49236166f220b8271f1f89a6341c09ac3c1b1dbeee1ab679d2189515f8177f0f2316827e6b14c4c364148a96221109f322101431ad0f9784800b62b0460a9712990850b1c30620ea620606b6bd05eebcf40537806604c654c0041bb95e024e1b77024dc680021611c201e84b0e01a3e68100eca9f300900b79
  | 5, 1 => 0x7ad2173979ebcb4579d2d12d7913a1407755e6397662a70f76618c9f74544ffb72b262ad701bb13c6e049f796df8f4f56d7f04c36bd654bd6bb4d1496ae7f8796ad9eac36acd424b681fa07567fc730a66be5f7965f55f806532730e632b1b4d630abeaf614dcddd60a607b36043524e5f40c1505eb4b6d85e857dd45dd90c015a18d284595aa6a7589fd2955888469258506bfc57e7a62557dd534e55a34cca5454fc2253f17876531d922e5251b22c51d0c769504c20a0501a552b50017f624ee9ec3149a32cf646df552046dd7ff146d1bb6846953c3d461f432d460cf50b43d62d8642947ead425473fc423e0b7141ced746419690964142bfc840d660b1
  | 5, 2 => 0xb625cf95b59f9c22b55ee4a4b54615cbb457abcbb355a11cb16aa3bdafb619f0af06e65caef537a5ad3acd51ac980465ac2536eaabcf7bada970f263a789f667a768e2c0a6d684f3a60f6b3fa5e2e6eba5cc3b60a542467ea421f4f5a22b8d0ea18aeca19ec31c9d9dee7d889c9506079b722c759856f8c09840be62974fc2b39747f24f9727560295d76e4d9558d04b94254e589352ee439214dab290de77938edc93888e9437b28b99cd878aff62ab8ae0a0d88a371df5898a4ade8896a5d28764125b86aba873840a0c8b8250995081663ba08076bb5a8040f6bf7f1cedac7ee8f8147e92a8517e36a1b87dc387347bf89b087bbb0b0a7b16e0737b0d4016
  | 5, 3 => 0xf272d808f25b3be9f1d93ff6f08525a4ef8cf5d0eeffb0c8eec76a9ded15cf16ebd77015eb833985ea0f6877e9fb00afe9daff3fe95fa222e9341ae9e87a8e93e7a82e7ee6bcd38ce63fa899e5ea8a27e1bcf6d9e0ec048fe0b55fdde05b8555df81a30fdcfd277ddb2fc1aada5d6195d88224a2d6e4eb37d68e76f7d6128b22d2cda099d2773ad2d17bbd06d0a7d6bed07c9729cee8df8ccdde5e9fcdc7f614cc604b54cbe3cb50cba52df0ca1997d6c9533b61c857bd95c792496bc75a577dc72d7186c701e384c67908e8c646dcc6c4120fb0c397399bc2cf5423c116a0a9c0cfe8bfc0cf1c8ac0b5b51abc07789fbb53954eb9dcc865b8c924c1b6ffceb6
  | 5, 4 => 0xfed64c8bfe9acb5ffdcb3b4ffc50d059fc3b30ddfa65d2fafa3b0c08f982df98f9575196f9454f9af87d5101f690344ef5281e1df5206627f4463948f3556477f31229f5f2f9d46f
  | 6, 0 => 0x1129125a10f1d9f410e61e5710a3534e1050e313103fbfaf101dec7e10094b840fd06be30f8070a30f7923780f1c1b7b0ebf50cf0eaca0b00e990dee0e98d3450e37f25d0e3447020dab512b0d751e1b0cc68bdc0bf8afcd0b751e600a9a3d970a6b7aa00a5e13fe09c4b284093391b0092996a0090a091c08dd1d7008cb67c808384a2307f3401707cd543607add95a073e02a9073894f406f83de606f4f0f906c1239105e4ac170558697904bbf4cb035050550346c5820322b61c02f39b3e02d38adc029bc7f60267e20a025a5548024a52df01d9e3ed01d0fbc601b950f8018699b0015eb3840138de810133993d012320c7010326a50093e0a1007c7393
  | 6, 1 => 0x2092b5ff2083d69c1ff49c451fdc41a31fd2239a1fcbf6031fb5d19e1ed65d5f1e98b1031e3b2edc1e05c3511e048ee71d62cd811d373f7f1cf4bd0f1cd552d01cb44aaf1cb1a2c91bc0adbc1bac98331b87f9fe1b488e7e1ae17c581ad14ed31a7115d51a6cb3971a5c816019c12acf19b4e252199d1172199851b6193a40651933a96b191c954218fc71051869743c183709d617ea0534179f89e71760dd5a175908a016f4f1b316eb2a4b16a2e9a316892838167c7240160c6234158e7f77153e93d11517936a1464d753145421f71416609e131bfa1812fb559512f7772312e3a9b81296e294128b17b51250335511dbd2fd11a9267b117dd3401156e99b
  | 6, 2 => 0x2ecf6e292eb53a842e9d40bb2e45371d2e23982f2dce68742d8c6dd02d7a4ba42d2776ff2d26c9d12c985e4e2c7217432c5ac7182bb8449a2b906be92b65b24e2b5bf8922b43082f2ae7f32a2ae44ae52a526a4829aa82a92956a6db294c406328dca08c28923e76288e6dad2859f9c6282c494128178a2a27ba754b27b801ee279f605c27626dd9270328c426f44a5126f07dea26c0a4cb269d1cb72697b065266b4a2b26557a9425f6567025baa75525b93abb259976df2581d6bf24ff542024a932f72485f879246261252441c515240435172400a81123e5580c23c18b09236d2b7b22fb7ba622e98fcf22b25769228159f921ccfd552199423120c6e21c
  | 6, 3 => 0x4024898f3f4ae9213f3480963f3102323f2af5043ef5a9fa3ed527903ea38d463e7fa0ab3e7d340f3e59069f3e3d11b73e3487233ded5dcd3dccd5d63d317f453c8ce9b83c2338303bd9b31c3bca898b3bbfa11d3b707c193a8db8353a2234de39f23b4439ecc6b639d8079f39057f5f38fed3ed38c6e1ff38c3a63938adfd323846084737425434373f32023730f9d7372c2e6636a95e29368ba46635a7ee423580ea2a357e9a32351d0f4834ae8a15349cc1f03451a9d833f61f2e33e160c633525a5333459660325e87b6324454113221b31831c166cb3186520a313f26a93036e052302a21503022213b30197221300d6fca2f95c6212f0ff4d52f0dbfd5
  | 6, 4 => 0x512503d850b6276f507e513d50541a0f503db1844ff6684f4fec8de84f6c13a74f08f1d64f00c05f4ed606c44eb93d4d4e9be9574dfc22b04d952e304cda2d654c4b7f924c41f4bf4bf6dd5f4be931384acd79054a6886324a0eb04d4a0d712d4a0804db49d9ae8f49d012ed49cdb59c49a32cf649074e7a48f7da3448e76afc48dbc07848447cd347fb017947f64cef47ac06ec4772ccc3476859764753f8684713af884700410b46de753746b92040469feff34687cb2045f1ae6f459cdc9544f30fec4440e88144375dae4401e7ae43bfef75431d830342f6052042ca771e42c8d9154290548641e921ab41c21e984198c428419304f640a0b087406e0ea3
  | 6, 5 => 0x5f8170fc5ef32aa95ee044da5ea031945e6f0b925e4444f25e14206e5dc7966e5d796c975d7133a25d118fdb5d0dc3c55cf08ee25c9d305f5c673a425c4907235b8e33115b7bf2f95b68451a5b289d5a5aa854365a70b92d5a2f87235a12fd7859d13e455979957f5962831a595aa6a75904326758d42e5258c60c1d589022135888469257adc6a0577036a25750106956a68068569dd68d5692bc1a5679c31756343919561d9891561b999b560165f655f7db2355f00b9955d25bae55ce76bc55bbd1f4558f9647550b189c5506f8ca54d3942754d0587654b59cb05389c697534494d652f252995280494b520478175201ee0351d84cad519ad5ad515205dc
  | 6, 6 => 0x737c8a957310710372f210f172c7cff772c2b7ec726967f2725934757248d85971be67f0719c7b3b7195e1b9714b499070561bff6ff960496fbbd4086f8dd8e76f04cbc76e8a1b9e6e5dadd46de4b9b46dc9cfd46da5c4106da462a66d80e2086c8523e76c8104156c77a2f06c4a227a6bbfe13e6b4302746b0eaf3b6aef6a1a6a509f886a3f452b692e3a6f6863a7cf67d8fdf367b13cf767aa494b67302e5567046a8266efac1a66c7763f652ffe6c652d66c364c170e464bce95564b1368e64a7c770637dc411628f1b6561e2ae8161bc0a15616d934161685973615c429b60dcb3c8609ab92460934a4d60769a71605c66cc605c4e01603fe5745fec413c
  | 6, 7 => 0x828229858273e9e0826cc1ea8252476e8213795682092a6e81d3b814818474e4817c5df3814e565c80acfaac80853a458040f6bf80260c867fcd1dba7fb95b997f7038d77e51d0917e41818a7e183e857d76d1867d725c527d417d257d11aa5c7d037fe97cd9d6ca7cb261947c89c1b17c3660937b1e1b167ac064df7a9c5efd7a92d2517a8fa75379f48b6f79e8b27b79b74ae379b2c5607971ba6c7960600f794fed1b793b342179209e9278fb07b778ee966c78d1490b78a0d673783eeb3e77a6fcfc77986ff87651888a7648e557762fc3d7760da77475ed9ceb75a62ca07599362475724279755d836274a70f7c74a3bff974903419748b9b26744921fc
  | 6, 8 => 0x92aa94f6928fbc509281bf21925ae5bb924b0e349246275392429e0891e29a3991cb20b791c540df9186e1b9917d56e69130b64c910ec95e90f630b69025f7a98ff1588b8f7163478f2725d88ee12e2b8e7062e78e36e8ae8e100f488d13416f8c71b2258c0914c78bf1345d8bdb21368bd3fc458bc5a65b8bc32d478b9f52108b5d45e78b3595bb8a3b609889d8032889ad770c8933c0d1889e60558843c1e187e8588e87ce24e9877acfe88708026d86bec05385c73466856379f18544f6ad84c3d6e78495f13e8472969884605130844f9f5d8419a1f183f8eb6e83e69d4c83bb0f4a838e6bfb838c9c91836265638316f6e0830ee8a282f22f0382a68ba2
  | 6, 9 => 0xa15e54e1a15bd46ba136a929a1307da0a08bf4cca022b60a9fdade549fcaea4a9fa04b419f85ee449f58c82f9f1010669e5126ac9e3b85df9e1cfa8f9dfdb56e9dfd08979dafafae9d81b3369d5c1fbb9d2323a39be1e28f9bb4d83c9bb2b4429baf3fb49b98809d9b70914b9b0c3c239aac171a9a4d35199a3e232f99f4ca939964d93b990c615598ca0cb6985e433b97fbef9c97f6f82797ec6c14979aac6a97456303973737a19713aed4971331919712c3bf96c484f5968f2e9e9661eed3963660d195b92ccf95a71ac19591b588957b8cbf9558d04b955507789500d32594bf93e894bb88709428c1d393b0ee0093a195a192fa8c9092c7ed4c92b57b1f
  | 6, 10 => 0xb0d41b38b07811f1b066544eb022753baff00714afec4bc8afcf8075afb6cc69af6a0ba6aee317caaebc2b5aaeb8e09cae2c666aada11da5ad9df2a7ad93e940ad5a0655ad0c653cad02d6c3ac3a71beac1b7ddbabb54808ab6bf5f6ab58ad04aa984157aa6e0a29aa6388b0aa20f1bea9e32997a98e798aa986dd8fa93b14b1a8f59d02a8d3ce67a8cd4cbfa8c598eda8937759a80645b4a7715cdea6930a83a65b137ca63bb4b8a6377c28a5e2e6eba5d61b4ba5a1cebaa5797ee4a5713716a5440c8aa53beee6a4c834eaa4aac68fa4031b7da3eb21b4a3a39ea2a357d679a33d7230a2b889c0a258f19fa24cf202a2103d09a1ff61a4a1e4af07a1b1d600
  | 6, 11 => 0xc3cb5c9fc3c7c192c3be3caec35d5a16c353a0acc3211a7fc2dc60e4c2c91ca5c24ca72bc16f853cc04a8de0bef810dabeecde1cbe83868abe5107c9be2579c7bdf94863bd24aec9bcdb0199bcd3d21fbcb53994bc7cb5cbbc67f6b4bc3f25cdbc0ba040bbced012bb9a7ff0bb39402bbac4576aba97aa78b9d24349b9c6fd4db99b6116b994b34bb98d63e7b8e470deb8b51ca7b861650cb860bf69b79c3b71b769d91fb7624c2fb756052db7261a46b5c815c3b4f7362fb4d44326b45f220eb437223bb4196f14b3b3cfdfb3445feeb30b2ebab2f0fb15b2c7a6edb2a753d8b2977a4eb28d1367b238cea5b20b8191b1dbee68b1952f15b16ba556b14dad36
  | 6, 12 => 0xd4625699d44682d9d43f84bed430c4f8d4281b1dd410911dd3ba7b44d3461684d331015ed2b5907fd290109bd2623f41d12c9684d11b23bdd1010882d0e33094d07cb9b2d0387a2ed00ae9a0d00331aad00141c8cfd36617cfd13db3cfaac634cf9eb2b7cf8bd251cf897ff9cec2b072ce1772e5cddc9ff2cd80acdfcd5b806dcd3761bacd14d12eccde41a2ccc2e014cc262de7cb6d95a4cb67f127cb5fefc1cadc697dca91aef8ca2d77e9c9a42ffbc97375c8c95430a7c9533b61c8a44a30c7f89a99c754742ec73777c2c72d7186c6660508c5f71b03c5c186a4c580917fc5595988c550e95cc50a3a1dc4ddcc32c4736cb8c44d90dcc4426da5c437da08
  | 6, 13 => 0xe156004ae0e79b51e0df468ae0a23494e095033fe090e36de085bc83e0531c1be047a2c9e00e60cedfd84b2adfcfc096df933e70df889740df6cfee0df2c1e0bde8c60f7de724b62de66f858de1e2226dde6ab5cddb2cc51dd3751c3dccb1691dcaa9e9fdc9cc4dedc54c554dc0424e3dbd83e8adb4eb082db38a8c2db1b73dfd9f71eead9d19ae4d9b9180ed96e162cd9252b6cd908778ad8ff3acfd8f798ded8f46de0d891550bd85951fcd844979cd803c9bdd7d9d4add7a391bfd79d4208d78be3cbd77e5052d71dfc60d71166d1d6f96d08d6cab792d6a57379d6128b22d5fd91d5d57bd607d54c997ed51dd78bd512b682d5095faad4c76d9cd4acc26b
  | 6, 14 => 0xf106cf25f0ed9ce9f0ec9b80f0afd4c1f0a76495f06c8c1bf0558296f0447a19f0331ef4f032c8d7efe94cedefb49827efa416e1ef9eead7ef8b011fee94fa1cee7676d8ee6aa0ccee29514aede69525eda5f5cced846aabed45f4b8ed1a66b6ece650f1ece08e9decad9808ec979aebec836af5ec5c8e22ec3ea1bbebdc61e4eba3f5dfeb69c1b4ea9d81b5e9e6352ee9c44732e89b7a7ee879aeaae861f50ae816cfbae8123d99e73de554e73bb115e73ac3cbe736b51ce726f1fee718be02e67ce273e652ab42e64cb55ae6129098e5a00b77e59b5ebbe55b28e8e4dbb9e0e4913e93e479f0aae4104251e3c76726e2ec55e1e2316904e2094816e1fda2c4
  | 6, 15 => 0xffec8cf6ffdc8bfeff9dbde6ff9b6fb6ff6b5c3ffeb7f09ffead95f5fea8c4cbfe8be800fe877c97fe1d0b97fe0511cefdc3ecf8fd8c9be3fd47d2a9fd3bc33dfc6bed2dfc6186b5fc5e6debfc01a981fbf81eaefbc41983fbb0ef91fba6b2a3fb9af2a2fb354d6cfafc3841faa6640efa75f176fa62bf82fa43ba6cfa22727ffa140641f91da478f8b1fba6f804dedaf7d84f9ef75bdc30f7570b67f705ef89f69c3755f683d2a7f5ecb87df551a598f531418cf4c72bf4f4672533f40b9d29f3e23296f397ec04f377e17bf35514f5f3375a94f332952df2cbd76ff26f1bb9f25160e2f24ce74cf231540cf1f0cc3ff17a8737f1130d67
  | 7, 0 => 0x2de1b1662d0dfcc72ce3c5992c0434fa2a6e16e5284bd6bb272081ff26f831bc25cd91e92485f87923ac649923415b6d221606b121ce839f2182bb762086d3651fd1db2b1e24fb241dfa6d7e1cd880781c3177671bda94ab1bd8c2d11b3fc8261afb6b1319b1e6cb198658c917a9b9cb176dd38516d8e31016ad550e1617511115704800153da8bc1505006114c0c9a413d1ffbe13a671bc1156e99b110cd5c310aca41e1085cab810710c501065ccb20eb15ea20e50dca60c21f22c0ba228d00a1c195a09f08b580934404a08922b2d066ea6de0559226604e9a55003f2196302faf5b502c8ced0029d40ce02801eab0211824901e5f4470138461700f01438
  | 7, 1 => 0x5a080500584fd6aa582448a857f475df57227ddb571f52dd568436f955bbd1f45496da9853d161ef53a251f45276fd385246f9235245951b52018dc151b0349f4fa2ce184f577b814f2bed7f4e90445f4e2c26c54dd5ab314ca333594c28cb2a4b2664564a47c5f849ca2f9e4943982c49074e7a47cf14f8479e5ac5477f15a446c34c4c453ed81543f7124542c499aa42636619416dcc4a40c6c3393f9a6a393f5ab9a13d22f5d73d0d65e83c7becc63c505ec43c111c863c031f573afeb71c37fe1d8c37b848e43639c19a35ba1b5e3502ced734df97ca34b409c83348c15e3262073832453be531e215772f7892332f542f782f28a1762f0d06222e91394b
  | 7, 2 => 0x8a2394ca88d2dd728672ae14861e251484d010b88399aa598398dc378248c80f82112b2681a621fa8175d606811e803b8092c707807acd3e804ac929801eba6980055dc77fb17ead7dc654b37cd87af27c89c1b17aa7035f79d197a0791a63dc783eeb3e77cdffa476dce0a374c71c527342a81b7325903172883256727d77ed7171fa21701bb13c6fbbb0286f8996196f719c506edab9be6ed249926eca933f6ddf7d246dc599e96c14b6a06b70d9b56b454bb36b1135ee6a06ef5d68c866b268111a2b67d0e458663d229665d3afb564ad2e2f63bdeb64630abeaf63069edd62457c0660490beb602887c15f12804e5ea08a5d5e74fc5b5d7bdf545acf0d6c
  | 7, 3 => 0xb5571363b52035ecb437223bb2fba125b2d3e0beb19cac3db04c9815b017b92fb014fb2cafec2b2daf70b01eaf45221cadf37a74ace6fe9cacc825b8ab525bfcab07f9e6aaad0c3caa8d91b7aa817e3aa96ded2ca912d827a82ef62ba72ff670a6bd2373a5e2e6eba52812d9a3e41fb8a22b8d0ea2103d09a1a05f13a14c18cfa1296037a0dd3c66a0c687f29dbf802e9c14f6c19bbef4ca9b722c759b17ebb99adf2fac99ecf514996aad23972756029661eed3965447d795d4b45e94777ece944bf0cc941ee1eb93679564927f06f491f62c139191d6eb91225c20910e8eb590aa027290494c0c8fd40b788f1cbef18dfb50e08c5f2bff8b4123388a68fb87
  | 7, 4 => 0xeafb2af2ea8085d1e9a5e9c5e91abde0e7aa854de55b1352e4ba2407e30905bde2a34922e261fcace23af241e1cf7d16e1a3ef14e10fe8d3e0ba0062e0ad8e9ce0185ce6dfe6ef12de659d0dde3a0f0bdd9e58cadd1e0fa6dc6253a6d90bc9ecd6daea31d632c631d32be2dfd071de20cf4fe8d5cd76b8b1cc832c9dcb6151a6ca21c25cca141635ca0cd8a8c978fa51c975fc7bc94d6c4fc915ab63c768cb5cc635aae5c5933e73c53e9485c5109df3c5095a34c24c3ed9c222b1f1c220b0d7c1ead472c16b656ac120ea1dc0f55c1bc0aa4293bf95a6f1beadd278be98f3a0be4f6e8cbde63789bc5f6c20bc1842caba931e1db9a6b547b944f33eb86ccb8d
  | 7, 5 => 0xff793b59ff53ef57ff286155fea4568cfc6a46dffadd1be6fab4a6aefa86fca3f912e86cf8e75a6af8c743faf7197b69f64c3086f5c354f5f56c9b62f53d8b67f4397aebf41236abf0bb180bf08f8a09eff69d78eeae1299ee700a6bedb8bde4ecb5009bebea078febabc705eb33ae96eb082094
  | 8, 0 => 0xfab4a6aef150752eede69525d8f9f269d1cd36f1d0a1e235bf98b147bef1a836ba2e0454a5e2e6eba3f876e66e21827567d0cec25ed8739944608fe23ed527902932dee32659db282352f7d6199d11721249c6e811927a610ed4e76f0893e084003c1023
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xb7
  | 4, 0 => 0x792217467946469745
  | 5, 0 => 0x15aaa53e59c34551c89abca8b80706c43dba3d1eb5c8bca668bac5a3793e2cab99b404ca99d29bb80e98cab5c1cebfa39c9e9d02a39f2cbaab4cca1a9a9e3bb5
  | 5, 1 => 0xa13a79cab51806bc792fa41779a43da8bc055fb83bb4babb8e36b6b845b9a879b669a28f5fc70c5aa1791a3ecd5fa779a2ac9f3f18bd79bb9c9e45a80eb90645
  | 5, 2 => 0xc09cb85779a0aaa6c5a41d179aad0bc41a4cbc03b440148d3e3bcfbc625fb80615417cc99fbb3e7cd0cebb15af2202b27cb3a7baae17d1a215bd2da6c6baa7c2
  | 5, 3 => 0x7aa19caa6bdb59a0c17a946bca5bec4bab419020606bb5a98a5b1c707b0988f6a79794c144c3da93d1c1d3e20cb3d14ac00c4cca9bb05a80eb9a5a7540019a5
  | 5, 4 => 0x9b9d0ea3a4abcac679bab59c799ba0bc5a00
  | 6, 0 => 0x483701580e14163c370e02360614023d453e87058b755a5a06677a067a28563d0e3e024300073723325e5573712e2b3364057537948908014b05041a3d565e7a
  | 6, 1 => 0x34722c5f7d06140e1a5e0245141270024b0e28743b5a071a5d01048b23275e7a49073e34404b3482700f1216018b0e0456312c4d3202251d476d0e58063e7a53
  | 6, 2 => 0x2764f685f0e3d0e1b5f586056745e041a1d1b79382c5f1a0f377849738a45211a1632020b710f044e6e2800370236761865006a5e1d4c321315493e0256587a
  | 6, 3 => 0x2c185f4901371f32355e61074c6f187b07433b325f3e020e967b8c5518044500763d320e4b817486695f52021a146e16023802784e4c25067b068c1407022345
  | 6, 4 => 0x1a3e48185f8c1d07005e185e8714790e77304b37903d023618020456008f025c0214560034352c572c3e3e5c365f077236712e45373b37333b57047a0e867a75
  | 6, 5 => 0x474b7a56480e7706070e450657742368575f303d34085652324b7a69565707348f69581a897a0e577b5e027730230000211a45325807793d5e04231d7357026e
  | 6, 6 => 0x6b587d36855a0b774b36145e5514774f791a7d07725a8a375f5e171a1a38363d3b0e02070e71003e6d08454b5606028a7d571a071a4572560e3b36928978583d
  | 6, 7 => 0x24258878a2a8b770f5044370015731a35285f553b2345254218912d07231a4d1836360270567723061401884e90013a00503c1a0452000245738a0e367a5f32
  | 6, 8 => 0x142c2c6f361b6e5d0e01712e3c02571b5e45770e0f3b395f58023e0f074d5e7a5687935c001a571a67553c56501b6c581a717a6d89580e37331b2e0b1a457a1a
  | 6, 9 => 0x23583d587923065d360936067a60343b7d1d740e0287010e0e5d1a5e574a06561495371b5f0f4b252c5756701a7a321311773e024d058b00005f8706343b0e7f
  | 6, 10 => 0x5551d617e0e3d6f064f561d230b344a795e342d1457390e3814784b743d005a4b073e2c367186451a321a03348a5b057b4858344a4e4e37730272326557005f
  | 6, 11 => 0x73721d58521a07365a1d4a375a323e4d5f14164f0f8496735a0652141a3d3f5e3e363e07885a7445588c061a0271813966785a3d025a1a52773602021456364b
  | 6, 12 => 0x459432897a05004023255e063704335e5e48795737063e1a453d001604008c31065a185687025a0e1c02364b373e200456361a0e02075a0e346d583c573d5d7a
  | 6, 13 => 0x7a2c07313d3658016076070e726e0e6063740e68893d5e56583b07707a4b06575e58575a1a007a1d3780370770611a5201025c314b5a078f5e07065a00321d14
  | 6, 14 => 0x28563376f886483577d081a06722507583206103b364c1a473a01025e395a5f020e2c4b763d3d86041a327356638a5f7d3b07324534364e3634020e92784a47
  | 6, 15 => 0xb878a3e295e4b3525064337045e5a345f0a02802371042c5a23161a1b347a884c64751d583b207a475601060e7d430418520e760e0155043d230e2c7961
  | 7, 0 => 0x26240418160808141b00181616160f2400001b262904291b230f0d1d290f0d080b000e16141200160b2601181b01061814122426002428011b1412240f0d260f
  | 7, 1 => 0x18141225040f0f21071b1b1b1d071818020f0d260f0016002524161b02080f1418162816231b1d04000f1814121d1d2414142618160f0d28001806080e002604
  | 7, 2 => 0x291b26141b2618161d1b120d291b1d24180814081a160b290e162918161b02250d0b1a291b0f261d0026290e00181d0b08160029071818160018180b0f0d291b
  | 7, 3 => 0x8241a071b18160f1d0d1412240224011b141a1204011b070f031d0f040e26001b14061a25241d28081401141328160f0d1d1b12001604181d00140f0f14181d
  | 7, 4 => 0x28071d120014281607181a0f0d28001b24000e001808281b231b1d0400241626080f230f1d0d16161b0b0b29140f1d0d0f1b0f0d1a161d290b1d0e260f00181d
  | 7, 5 => 0x2814120d16020a1614121216072816161b1614121b1a2824001d0f0e00
  | 8, 0 => 0x10001010101040403010104010100010104040401040404
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 1 => checkCutEntry dom_276 roots_276 8 s ws hint
  | 2 => checkCutEntry dom_359 roots_359 5 s ws hint
  | 3 => checkCutEntry dom_421 roots_421 9 s ws hint
  | 4 => checkCutEntry dom_429 roots_429 8 s ws hint
  | 5 => checkCutEntry dom_431 roots_431 6 s ws hint
  | 6 => checkCutEntry dom_439 roots_439 5 s ws hint
  | 7 => checkCutEntry dom_443 roots_443 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_444 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_276 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_359 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_421 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_429 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_431 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_439 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_443 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_444 goalM u ys) : RunD dom_444 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_444 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 61 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 61 → Z 5 i = true := (range_split z5_0 (range_split z5_24 z5_48))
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
private theorem z6_120 : ∀ i, 120 ≤ i → i < 137 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 17 120 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 137 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 69 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 21 48 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 69 → Z 7 i = true := (range_split z7_0 (range_split z7_24 z7_48))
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
def RootG (s : Nat) := ((roots_444.map (· &&& dom_444)).sublists.all
  (rootCheck dom_444 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_444 roots_444 goal_444 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_444

theorem low_444 : Lower dom_444 roots_444 goal_444 10 := S_444.noCircuit

def dom_445 : Nat := 0xffffffffffffffff
def goal_445 : Nat := 0xfefececefeabce8b
def roots_445 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_445 : Lower dom_445 roots_445 goal_445 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_444

def target (x : Fin 6 → Bool) : Bool := (18374350918149459595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [6]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_445.testBit r.val = true →
    roots_445.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_445.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_445, Avail mask256 roots_445 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_445 hfan 0 roots_445 roots_445 rfl hsup0
  set out := (execN C.gates roots_445).getD C.output 0
  have hout : out &&& dom_445 = goal_445 &&& dom_445 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_445.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_445 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_445 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_445).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_445)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_445).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_445 &&& mask256 = dom_445 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_445 = goal_445 &&& dom_445 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_445, hd63, hout]
  have hncT : ¬ IsConst dom_445 goal_445 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_445 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_445 roots_445 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_445, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_445 roots_445 0 roots_445 from rfl) hwsD
  have hL := low_445 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126577__k11_aux

theorem PEqualNP.Outside.V_meta_126577__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374350918149459595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374350918149459595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126577__k11_aux.upper, PEqualNP.Outside.V_meta_126577__k11_aux.lower⟩
