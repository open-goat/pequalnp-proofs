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
namespace PEqualNP.Outside.V_meta_126514__k11_aux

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

def dom_30 : Nat := 0x11001100000000
def goal_30 : Nat := 0x1001000000000
def roots_30 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_30
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(32, 48), (32, 36), (52, 36), (52, 48)]
def r1sG : List Nat := [0x20, 0x20, 0x34, 0x34]
def r2sG : List Nat := [0x30, 0x24, 0x24, 0x30]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x343434242424, 0x343434303030]
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd3a0441e52d2a2c411d2c0e0
  | 3, 0 => 0x52d2a2c4309cfb5c11d2c0e0
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x4282e2
  | 3, 0 => 0x82e0ce2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88000000000004000400000000020002000000000001100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 53 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f0, 12)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_30.map (· &&& dom_30)).sublists.all
  (rootCheck dom_30 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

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
def goal_31 : Nat := 0x1001000010000
def roots_31 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_31 : Lower dom_31 roots_31 goal_31 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11001100000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_30

def dom_32 : Nat := 0x1111111111111111
def goal_32 : Nat := 0x101011001010000
def roots_32 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_32 : Lower dom_32 roots_32 goal_32 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110011001100, 32, 40)] (by decide +kernel) (by decide +kernel) low_31

def dom_50 : Nat := 0x111100000000
def goal_50 : Nat := 0x11000000000
def roots_50 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_50
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(32, 40), (32, 36), (44, 36), (44, 40)]
def r1sG : List Nat := [0x20, 0x20, 0x2c, 0x2c]
def r2sG : List Nat := [0x28, 0x24, 0x24, 0x28]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2c2c2c242424, 0x2c2c2c282828]
def goalM : Nat := goal_50 &&& dom_50
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9df5a2a639ec28a307734104
  | 3, 0 => 0x9df5a2a6869ea92e39ec28a3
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
  | 0 => 0x880000000004040000000002020000000001100000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 45 (i % 16)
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
def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f0, 4)]]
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

def dom_51 : Nat := 0x111100001111
def goal_51 : Nat := 0x11000000000
def roots_51 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x111100000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_50

def dom_60 : Nat := 0x1111111100000000
def goal_60 : Nat := 0x101011000000000
def roots_60 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1100110000000000, 32, 40)] (by decide +kernel) (by decide +kernel) low_30

def dom_61 : Nat := 0x1111111111111111
def goal_61 : Nat := 0x101011001010000
def roots_61 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_61
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (32, 48), (4, 36), (0, 16), (8, 24), (32, 36), (28, 24), (60, 56), (52, 36), (44, 36), (44, 40), (20, 16), (52, 48), (0, 36), (0, 24), (8, 56), (32, 56), (0, 48), (0, 40), (28, 56), (12, 24), (44, 56), (20, 24), (52, 56), (8, 16), (20, 36), (12, 36), (32, 16), (12, 40), (20, 48), (4, 16), (60, 24), (60, 36), (60, 40), (52, 16), (28, 16), (60, 48), (0, 56), (12, 56), (20, 56), (4, 24), (8, 48), (4, 40), (32, 24), (4, 48), (8, 36), (44, 24), (52, 24), (28, 36), (28, 40), (52, 40), (28, 48), (12, 16), (44, 48), (60, 16), (4, 56), (20, 40), (12, 48), (44, 16)]
def r1sG : List Nat := [0x20, 0x8, 0x20, 0x4, 0x0, 0x8, 0x20, 0x1c, 0x3c, 0x34, 0x2c, 0x2c, 0x14, 0x34, 0x0, 0x0, 0x8, 0x20, 0x0, 0x0, 0x1c, 0xc, 0x2c, 0x14, 0x34, 0x8, 0x14, 0xc, 0x20, 0xc, 0x14, 0x4, 0x3c, 0x3c, 0x3c, 0x34, 0x1c, 0x3c, 0x0, 0xc, 0x14, 0x4, 0x8, 0x4, 0x20, 0x4, 0x8, 0x2c, 0x34, 0x1c, 0x1c, 0x34, 0x1c, 0xc, 0x2c, 0x3c, 0x4, 0x14, 0xc, 0x2c]
def r2sG : List Nat := [0x28, 0x28, 0x30, 0x24, 0x10, 0x18, 0x24, 0x18, 0x38, 0x24, 0x24, 0x28, 0x10, 0x30, 0x24, 0x18, 0x38, 0x38, 0x30, 0x28, 0x38, 0x18, 0x38, 0x18, 0x38, 0x10, 0x24, 0x24, 0x10, 0x28, 0x30, 0x10, 0x18, 0x24, 0x28, 0x10, 0x10, 0x30, 0x38, 0x38, 0x38, 0x18, 0x30, 0x28, 0x18, 0x30, 0x24, 0x18, 0x18, 0x24, 0x28, 0x28, 0x30, 0x10, 0x30, 0x10, 0x38, 0x28, 0x30, 0x10]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x141414101010, 0x1c1c1c101010, 0x343434101010]
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 3
  | 4 => 19
  | 5 => 24
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb1c5ee10182d6db407ea6a9e
  | 4, 0 => 0xfbd13ed0ec8b4d43e70f884fbf7f65d4ba08db4ca8616f309d272302985ccb978fc6fbeb8d22e25889e1c8d687d63e6486414caf7d9d3c7050a3afb138e209b62fc2b4011765b435150883f1
  | 5, 0 => 0xfcfdb681e8951503e0a4577cd3febf1acb3bb005be2e6a17b384ab33b0ce4300a37d82499ea483859b9229539559ec088890cd197cdccdcf7c8bf50e7b30a6026906e687473f30d133ee5eda2f7d8ad61e32b2011641f47a14f03861099c5c18
  | 6, 0 => 0xd3febf1a729331ec099c5c18
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x17384ec711d1073
  | 4, 0 => 0xb51274b3ce44b3ce1459c6047b5674b1ca34b51e7405a873bbce54bd5274b28e3405ea73bd567479ca0483d674b4de74
  | 4, 1 => 0xabce04b564747a9074
  | 5, 0 => 0xb3d683ad9ea49d6cf5a4cb68bd67503d67025aaf49d6d27acea0b3ce54059ea3a02d579d2d17ad2b6abd675b2d271addeb49d6cf62ceb67ad275
  | 5, 1 => 0xb3d673282cb38d0177ace80b3d674b3dcb3abd693816cf62d2b67a4e55
  | 6, 0 => 0x2cf59d0167ad2967ad275
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8888000088880004440444044404442220222000000001101110111011101880088008800880440044000000000202020202020202101010100000000008080808080808084040404000000000220022002200220110011000000000000888800008888000004400004444000002200000022000000011111111
  | 1 => 0x88888888888800044444444000000022222200222222011111100111100008888880000000004444404044444042222020222220203111000011111111
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x29f013f45903380fffefbfeff13faa8c9802f01402f00cf6d4f73a7fcdf7cf6c4b72a710da28c0802700400d00fffabbfedf03f888c9802f01402f000005440120fc0770001000100200453093b48d58ef25d009100811022245d60fec0ba6fcc7f5207ec0ba2fc07f1003a40900ec05d7366fd0eebdd0ba
  | 1 => 0xadf913f55d23fc58c9902f11422f45effc5bf6ff13fa2adf813f45d03f808c9802f01402f00fffabbfedf03f8829f557f579ff3f77bf6fffefbdf3ba
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdf1b7f9d3f7b1b430fdbc72dfbcfeb30e49c62d5b4f4bffdbffdf3ffb9b730d9bc521fb89a330c09c4215b090300240020c00464800240020c004648ffdbffdf3ffb9b775c2de4615f2907cf2643ade04765c45264224c04664c20e48062c084e4b00240020c00464800240020c0046488a1921992a090b0
  | 1 => 0xfffffffffffffff75e6de66d5f6f4fffdbffdf3ffb9b7ffdbffdf3ffb9b775c2de4615f2907df3f7fbdff7f7fcffdbffdf3ffb9b7df1b7f9d3f7b1b4
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x4900880c008d10100130404004910300124404000e1010002840400061010000840c00021020000840400021000000000c0000002000000040000000
  | 1 => 0x911308063449201
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 61 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 4 => 33
  | 5 => 42
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xef382283e24975ddcab5f7039687613889e1c8d680dde8af4c8189f63e73d6d528763ba8
  | 4, 0 => 0xf53aad65e8951503e5d3a3a3e0a4577cdc8231c1d3febf1ac16e938ea8a681cfa219d1188890cd19872987d57f38ca4e7c280fcd7b30a6027ab9b2db75ac7ee9729331ec6b02ea8d6906e687600306605bd586ba5ab69ece53e4c933473f30d13183ed642f962d3d27253feb1d98f4861abc829f19c518d414fa363b079b595907284a48
  | 5, 0 => 0xf2378289f07aa1cdefd9b35eebd62e85e5d3a3a3de3ec524da06ee80d0aeebb5ce11fda8c93072b3c5146995abd58224aabd2a6a90cbf55b8a6aa157872987d5804b5e4a7f38ca4e7ddc8d887cd337f6789b6152729331ec69d022d767c4e58564e0a2d6636f000751e62efb5145408c4a69f4f64211f51b321a78e327253feb1edfd11c1c71005a1b2067e019c518d41273ac8e110209bf0c28b798079b5959037515a8020372d9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x107bde463df1
  | 4, 0 => 0x632cc729c8f3a5c621ce139066398c6228e2419a4
  | 5, 0 => 0xc0018443880601c421088238061008843906338c031000030000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 5 s ws hint
  | 1 => checkCutEntry dom_32 roots_32 6 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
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
def RootG (s : Nat) := ((roots_61.map (· &&& dom_61)).sublists.all
  (rootCheck dom_61 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

def dom_112 : Nat := 0x444400004444
def goal_112 : Nat := 0x44400000044
def roots_112 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_112
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(10, 42), (10, 2), (46, 42), (14, 6), (46, 38), (10, 6), (10, 34), (14, 38), (14, 42), (46, 34), (14, 2), (46, 6), (10, 38), (14, 34), (46, 2)]
def r1sG : List Nat := [0xa, 0xa, 0x2e, 0xe, 0x2e, 0xa, 0xa, 0xe, 0xe, 0x2e, 0xe, 0x2e, 0xa, 0xe, 0x2e]
def r2sG : List Nat := [0x2a, 0x2, 0x2a, 0x6, 0x26, 0x6, 0x22, 0x26, 0x2a, 0x22, 0x2, 0x6, 0x26, 0x22, 0x2]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xa0a0a020202, 0xe0e0e020202, 0x2e2e2e020202]
def goalM : Nat := goal_112 &&& dom_112
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47859b3c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x111100000000220000002200404000004040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x12853fffef9c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcf5408298b8
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_112 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_112 goalM u ys) : RunD dom_112 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_112 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_112.map (· &&& dom_112)).sublists.all
  (rootCheck dom_112 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_112 roots_112 goal_112 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_112

theorem low_112 : Lower dom_112 roots_112 goal_112 4 := S_112.noCircuit

def dom_119 : Nat := 0x44444444
def goal_119 : Nat := 0x4040044
def roots_119 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_119
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(10, 26), (10, 2), (30, 26), (22, 18), (14, 6), (22, 6), (10, 18), (10, 6), (22, 26), (14, 26), (30, 18), (14, 2), (22, 2), (30, 6), (14, 18), (30, 2)]
def r1sG : List Nat := [0xa, 0xa, 0x1e, 0x16, 0xe, 0x16, 0xa, 0xa, 0x16, 0xe, 0x1e, 0xe, 0x16, 0x1e, 0xe, 0x1e]
def r2sG : List Nat := [0x1a, 0x2, 0x1a, 0x12, 0x6, 0x6, 0x12, 0x6, 0x1a, 0x1a, 0x12, 0x2, 0x2, 0x6, 0x12, 0x2]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xa0a0a020202, 0xe0e0e020202, 0x161616020202]
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xddb8de7bba2dc3ee8210865f3cc52d0b38233cb0094a9d56
  | 4, 0 => 0x38233cb0
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x3e87603d51eacf587a13
  | 4, 0 => 0x1ac3
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x88888801111000022002200404040408080000010101010022002200004444
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xffffb52ceed7ff3cb52c00c311284ad3
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x474d474d030520b00000df4ffcfab8b2
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 31 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_119.map (· &&& dom_119)).sublists.all
  (rootCheck dom_119 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

theorem noCircuit : Lower dom_119 roots_119 goal_119 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 5 := S_119.noCircuit

def dom_120 : Nat := 0x4444444444444444
def goal_120 : Nat := 0x404044404040044
def roots_120 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_120 : Lower dom_120 roots_120 goal_120 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444400000000, 10, 42)] (by decide +kernel) (by decide +kernel) low_119

def dom_136 : Nat := 0x50500000505
def goal_136 : Nat := 0x50400000004
def roots_136 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_136
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (10, 42), (0, 2), (32, 34), (10, 2), (0, 34), (8, 42), (32, 42), (0, 40), (8, 2), (32, 2), (10, 34), (10, 40), (0, 42), (8, 34)]
def r1sG : List Nat := [0x20, 0x8, 0xa, 0x0, 0x20, 0xa, 0x0, 0x8, 0x20, 0x0, 0x8, 0x20, 0xa, 0xa, 0x0, 0x8]
def r2sG : List Nat := [0x28, 0x28, 0x2a, 0x2, 0x22, 0x2, 0x22, 0x2a, 0x2a, 0x28, 0x2, 0x2, 0x22, 0x28, 0x2a, 0x22]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xa0a0a020202]
def goalM : Nat := goal_136 &&& dom_136
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff0e8adf47202343
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000000140000001402020000020210100000101
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x911b4a63024cfdb
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3d76387ddfc2203
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 43 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_136 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_136 goalM u ys) : RunD dom_136 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_136 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_136.map (· &&& dom_136)).sublists.all
  (rootCheck dom_136 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_136 roots_136 goal_136 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_136

theorem low_136 : Lower dom_136 roots_136 goal_136 4 := S_136.noCircuit

def dom_137 : Nat := 0x505050505050505
def goal_137 : Nat := 0x505050405050004
def roots_137 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_137 : Lower dom_137 roots_137 goal_137 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505000005050000, 0, 16)] (by decide +kernel) (by decide +kernel) low_136

def dom_160 : Nat := 0x55005500550055
def goal_160 : Nat := 0x5005400050044
def roots_160 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_160 : Lower dom_160 roots_160 goal_160 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44004400440044, 0, 2)] (by decide +kernel) (by decide +kernel) low_31

def dom_185 : Nat := 0x555500005555
def goal_185 : Nat := 0x55400000044
def roots_185 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_185 : Lower dom_185 roots_185 goal_185 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 0, 2)] (by decide +kernel) (by decide +kernel) low_51

def dom_189 : Nat := 0x555500000000
def goal_189 : Nat := 0x55400000000
def roots_189 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_189 : Lower dom_189 roots_189 goal_189 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_50

def dom_190 : Nat := 0x555500005555
def goal_190 : Nat := 0x55400000044
def roots_190 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_190
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (4, 6), (10, 42), (0, 2), (32, 34), (4, 36), (32, 36), (10, 2), (44, 36), (44, 40), (46, 42), (14, 6), (46, 38), (0, 36), (4, 38), (0, 6), (0, 34), (32, 38), (8, 42), (32, 42), (0, 40), (4, 2), (44, 42), (12, 6), (44, 38), (10, 6), (12, 36), (8, 2), (32, 2), (12, 40), (10, 34), (14, 38), (10, 40), (14, 42), (46, 34), (46, 40), (46, 36), (14, 2), (46, 6), (0, 42), (0, 38), (12, 38), (12, 42), (10, 38), (8, 34), (4, 40), (8, 6), (32, 6), (4, 34), (8, 36), (44, 6), (12, 2), (14, 34), (14, 40), (14, 36), (44, 34), (46, 2), (4, 42), (8, 38), (10, 36), (12, 34), (44, 2)]
def r1sG : List Nat := [0x20, 0x8, 0x4, 0xa, 0x0, 0x20, 0x4, 0x20, 0xa, 0x2c, 0x2c, 0x2e, 0xe, 0x2e, 0x0, 0x4, 0x0, 0x0, 0x20, 0x8, 0x20, 0x0, 0x4, 0x2c, 0xc, 0x2c, 0xa, 0xc, 0x8, 0x20, 0xc, 0xa, 0xe, 0xa, 0xe, 0x2e, 0x2e, 0x2e, 0xe, 0x2e, 0x0, 0x0, 0xc, 0xc, 0xa, 0x8, 0x4, 0x8, 0x20, 0x4, 0x8, 0x2c, 0xc, 0xe, 0xe, 0xe, 0x2c, 0x2e, 0x4, 0x8, 0xa, 0xc, 0x2c]
def r2sG : List Nat := [0x28, 0x28, 0x6, 0x2a, 0x2, 0x22, 0x24, 0x24, 0x2, 0x24, 0x28, 0x2a, 0x6, 0x26, 0x24, 0x26, 0x6, 0x22, 0x26, 0x2a, 0x2a, 0x28, 0x2, 0x2a, 0x6, 0x26, 0x6, 0x24, 0x2, 0x2, 0x28, 0x22, 0x26, 0x28, 0x2a, 0x22, 0x28, 0x24, 0x2, 0x6, 0x2a, 0x26, 0x26, 0x2a, 0x26, 0x22, 0x28, 0x6, 0x6, 0x22, 0x24, 0x6, 0x2, 0x22, 0x28, 0x24, 0x22, 0x2, 0x2a, 0x26, 0x24, 0x22, 0x2]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xa0a0a020202, 0xe0e0e020202, 0x2e2e2e020202]
def goalM : Nat := goal_190 &&& dom_190
def NN : Nat → Nat
  | 2 => 1
  | 3 => 13
  | 4 => 201
  | 5 => 396
  | 6 => 88
  | 7 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe2e3f7ee
  | 3, 0 => 0xf8695737de5f235ccc069927bd97ebdbbd1e8690a413914e9d0629d88e0f3a7f3456c04d25e4ad611806f0520cec04df0b8a8e47
  | 4, 0 => 0x5bd5e7175af47ab05ad999e859e8346e59dfaca8572dc5fb56303ead53a8786e526a4ae9524d47bd4feb4f584e1223b748acede7487e6d60472fa6394326a54f420fe9dd40f3cb4240da150b40ad86ab3e4cd4b53e273a2c3bc96f1d3a8d6cca36d8cf49368f025a34eb41fd3434b7eb3337309d32761ebb324e736230faee0f2fed63302fc9b8fd2ed0a41e2e82eb182cc06ec22addec9227feeab625a54ef9257aafca23fb093e23408bfc20fea5281fc32adf1de436db1ce87ef31c52a935179bf2e2164348191464541513998d081388fd091287c8910d54b1790af695c20a19aa4209d86bcb08194ec307d7c36e032bc77b02ac40e900477dec001aef8c
  | 4, 1 => 0xa1a6df61a18431009e5839729d9ccf739c56839f99c998e9986c8ee4970d0dc4956c250491db05d990640b198ef1bff78eecac1e8ea4bad68dda3d518d662f068d2f09e68d027b868ce9498f8cdc13508c32dcd78bb374bd8b5785fd8b3e44428a86218589f2dbc489e261088854f012847f9ed38318a09782b2fa117fde4e647e31122a7cc5b10c7bd2f6737b31a2fd7a9fbdec7a7733037985163776dc2dd676443b8174aafc637408282c73db99cc73b5319672f0bdca718b4b1770f7503d7098436e6f5c47906e7576326d5305e16ad7365c6ac3fd3c680b685166cd3f546465606363d3231b627552946266505061913c475d4d5c8e5cee4fbf5ce54054
  | 4, 2 => 0xf47257e2f31daba9f2dbbe67f24c8458f156cb43f0277638eeeb6a79edede32bec9d8a3de99be4a5e8f0f0e9e7209c32e6f40dd2e6736dace4dd3684e467cd64e41a8a83e2b59d44ddb46d1fdca88438dc8f3ea7daf9afb1d9bf5083d96e1ec0d7e98c5cd724534bd7095bc3d700947ed6a851d2d5895f1ed4426278d35d0fc9ce59f3d7ce59f0b0ce0ceeb6cdd4ba31ca7c754dca502c11c8e54af8c8693475c8637c65c80a26acc37a5f9cc1d2cdf7c11c43e5c0bd4e48beee8468bde27a09bb733ce3b6f9f3f4b55f7c40b4fb84aeb4bf40c6b4a62371b40c3f48b02817f6b02083ceb000774eaeac82cdac3812c2ab4490b9aa369f27a5c7a2aea511189c
  | 4, 3 => 0xffdf095afefaf981fe56b848fa621b4ffa1d615bf9ef70e3f95b9e24f7feab3ff61dbbd5
  | 5, 0 => 0x1fd336281f089df51e8f5f4d1e104b6d1d3761a61ce853fd1cd4ef5b1cd0acfe1c957a3b1c52a9351c26fae81aa66d291a6e5d4a1a61e391198bafea19167b1318cff49b17552aa1167c81f91607d74e15fa7136155c8d3f1409c3401409ab9213b14bdf13aabc3f138f5317135909be130533ec11d69960112826ac10a5f6ce10634e021045286e0ffca7fd0f96984d0f06770b0ddf2e570ddaf1d30d54b1790d465fda0d314cb90c87f4880c2942790ac83a630a460db408a8b5860748fa3c06c2d9e4059a11c10480c3500474f9a804486b4803b1bcf703a94c1d032bc77b0261ba3a0214b51902145d1901b299900159b31601137ccf00477dec001aef8c
  | 5, 1 => 0x43c9c2c043c997ca4379330142f3b4fd4095f05c3f4bb7453e4ca9bf3d6a05fa3ce66bb13c972be73c8d78493c26d6353bde61713a6830083a438203395a3e7639428cef38f37f4637fc6a5f37eb782237598c433677dc1a35fe41fc35fbd115352ea3e2352869cb34eb41fd34c693f83434b7eb32e5459c32be302732b291a4325e7eab31e6a98a30faee0f30edea7e307aa0ad303f6dea2dec4a4a2db740b82d7bd8c12cc06ec22c79e84a2c37973d2c0671a22b9fdc63298a2fbc293c780228ed383828931fd1276e07b8266836c3256e8484252c20e42482394a2467238a245760d023ef1c1d23408bfc2251dd662189220620fea52820db4068208024f1
  | 5, 2 => 0x733597bc72c78a1572377b8a71d93c936d4a9c0a6923da6e68e2efd268a9d461687cea5d67a50e806732141a66e50ef9669f976a669df659666241e4662cfb1266248dda6603c5bd651c839a64dd88c3636601c76280af1861c522d960e429f95fd4c3135f9039f75ea1fc755e80ea635c534c865af8e8965a5c3afc5a57d50858deb8875898a39257738b79576297be5635f0d252b8bff452b6670252812030523f9f7351728feb5133951451234c195113f9a950d6253550905a8c5033460650026dff4ff08fb04e1223b74ded75b24d0619584c8692c64bf5a1e04be646484af808c64a21cfc949f7759348d8979148d25d7a47b9ebb845909d3944445416
  | 5, 3 => 0x9d2cb4689cf21fbd9cbcd8eb9cae20dd9c4faeb4993d4991978275fd975a2d78972ed88b962ea5cc95cff3bd95bf63be9533c181932e3e179313b74f91ee444991a7d35390d638df909948f18fa0640d8f6b1d3b8e1baaec8d7a57978b35651f8ab466e88a4fb5788a23760289a82850891d9bea8912e53c881591aa87b03ed187221f9886717dc48579bd2883d8824e83b039c98395f7318215700f8121891f807a6a92806954377e0f09c87d11827a7cef55427c9882047c8ce3817c53c8107be018377bc1298c7b4f022f7b0066037ac6ad6a7a71b73d7a0c35937890a06a77a7cc1d76c1c0237667664576443b81757a2e40756f1688748e1da8737eb6c2
  | 5, 4 => 0xcfe76a02ce2ab3d4cdbbe67acbbeb87bca2ac759c9660ceec7fd1268c74dd4cfc72b0dfdc70414e3c66ad691c64365ccc54a1223c35f6814c35d80e1c330f281c29e967ec0984fa1c050c44fc01e8d5ebfb5e6fbbdd3017fbbca2f5dbac45e68ba80c025b9d76b1ab83a0b3cb680d3aab60cc55fb49e4f19b4531eb9b3f718b8b3a3e120b34f7c1db31ea88db299721db2642b4bb18fab54b172510db1447ba2b114b8fcb0b951cdafb38d32af396960aef6d577ae26f315acee5bf2ac0bf34cab1fe2b4a7ef9591a7be65dba7b56f20a6bf9231a68f0541a566e768a51ee174a4802c8ea387f364a3640df3a34a57bc9fa5886e9f1ee5a89d6ac54d9d2fbb65
  | 5, 5 => 0xf72f07a0f6d5c643f68dc914f545b71bf3a29dacf318e635f2f6c26af145b4e8f10c0b26efd671b7ef896c96eeeb6a79ee221882edc7c8aeedc59bc4edc0c510ed24a999ecc69c62ec9d8a3dec70fbddeb34377fea8adb3de9c711c3e98ee678e963e4a1e8328b4fe7209c32e6568ef1e588e348e49cb705e440e24ae4083db1e3a3eac6e3915db1e2df824ae243bacae18dea38dfb05c45df68ac2adf29b005dd77e686dd621777dd10009ddcd0792adc7825fddc2c7e08db36d77fda1dd4ffda1ba815d97ab5ead8778b89d866a562d7095bc3d58dc69ad4ec9c55d4b43c88d3fdc7dfd2ac9b42d20d55c5d17cf52ed118b3ead0b123c4d05e4a02cffdb45a
  | 5, 6 => 0xffaf160fff16abd6fe285167fd7e32fdfcfc031ffb709999fb5c835cf9fad5abf9ef45edf9c2b78df99c6c2bf74dde75
  | 6, 0 => 0xb2642b4baffedfb7aef6d577ac5b00f5ac0bf34caac98686a89e9d789eba379c9c54ec089bab93d79b4ce1c8983e3e03939898f78f6b1d3b8a9ef9808912e53c86717dc4801945c57bc1298c79a7a9fc78b285c77791fd5577562a9e76443b81757a2e407364819972c78a156fb8e6506f21f6416d0c499a6a5a76ce662cfb1261d03a915fd4c3135cdf85c95cabea255720b1b756ae9bec52830763528120304f74639e4e4f4b854c28e8314aedceac4a21cfc943c997ca4376be0840681af13ed72c813a4382033677dc1a336938552fa399162a7ff396265277da2251dd661ffa3fdb1d96e41e19d806371045286e0f99e0660a72a17e07df38b303b1bcf7
  | 6, 1 => 0xfd5984f8f6c8adcff1522555f007c948ed24a999e97fda4be6cc719ae6972ac8d97ab5ead9456f18d7f5fcc9d66c1225d2ed3719cd70490ecbb11798c5af99b6c59b7b69c44c091ac1821dfac01e8d5ebd0fe999bb29e5fbb691a707b3245133
  | 7, 0 => 0xdd72ead4d9456f18d2ed3719c59b7b69c28cd7a4
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x25942
  | 3, 0 => 0x15da8e3d574d08401a9d8c3d4ac98940138b103caacd0c4d574b084d574d094beacd0c4017ebb13015e59d3015e7ba301aa7143
  | 4, 0 => 0x15dc8c0080353f6a31006a70986200bb3a5b54016e7354c80354e72a9005f9ce55a009ce4200401aaeb51880384e7ae5005c9d2daa00bf767394017671a008035579669006a4c686200d53931d4
  | 4, 1 => 0x13a42b3c80374e7211006a78ac4a00d8d530c4013a5b54c8035364c31006ebb38d200d55e5b5401aae39189aa42b2631406a6a986200bf39ca64013a5bf6a80274b7099004e6aad42009c98d004
  | 4, 2 => 0x1aabb914802bcf7201006aae686200d55e71d4017673950803548722d004e8aacb200e15e739401aa726369aa72b3425406abb38b200d538d044019672b3480304e72ad004e7ed40200d575c8c4
  | 4, 3 => 0x1aaa314c802bce7401004e6a987200dda6739401be7482c80354e6a1100659cd55a009ce9626401aa2391880355d9c65006a72946200d539316401a9ca61680335f9ce5004e6aac7200d5768964
  | 4, 4 => 0x1393242c8027ce7499004e88e40200af3a5b5401c1ca61880355c9c69006a8cd462009d2d59d401be7262c8035576a31003918180200b139aab4017ebce7280352b3a31004e5690b200af38d004
  | 4, 5 => 0x17dcab1880354e6a410039181002009d15d2b401aabb91c80274b4c75002b34300200a739cab401aaece34802fce62ad005d34300200bb38e80401caece2c9aaeb92a31404e9719aa00d498e8c4
  | 4, 6 => 0x98d0c008027263a01006a72283200e5393164013a5b74c80351a1819006ac75d8a0074986004014e7394c8025b55631006a9ccd3200bf398a6401aaed1348035579ae5006a6e986200af39a804
  | 4, 7 => 0x192fce7280314b6a99006e5668620096d530c40139d2b489ab1ab3431404e9719ca00dd39c8f401ab3b156802fb94c31006a9c98e2009cd5316401aa339188035579c59006296d55a00af2dcb54
  | 4, 8 => 0x1aa72e348035c87231006ac4c53200bf0dcab40139cb256801cab5031006aaf3dca006a98600401c27263480273a4c91006a6a303200d539317401a9596189aaeb93431406aba586200d4686044
  | 4, 9 => 0x139d354c80355da2e5006aaf39d200d589826401aa71d2080005796d4c04e72ac1a009ce5926401ab44e6a8035351811005f9cacd200bb38b0040138d04008025c36aad006a4c586200bae46004
  | 4, 10 => 0x1aabce7080375d7231006a72986a009c98e9640139ca6068027262c013539564c6280af2dc80401aaeb912802fce4c6900394c300200d5767184015674b6a8039dd9c59355d724c62ead2acd0c5
  | 4, 11 => 0xd57641a18a0354e7e75006a9c582200d53131a401ba4391880354e4c61006a72302200cae558c401a959a188035573411004e72ac0a00d574d0c401aaece3a802fce6aad006a72886200cb398ab4
  | 4, 12 => 0xb739aab4013a4325680353a4c31005db739aa00bf39aa6401395a8348027394c79004e74ad4200d53a0b84
  | 5, 0 => 0x1a9ca61811404e569cd00501aa7488cd5406a5698d0c501aa72b4c75406a9ce58a650139d2b4e014000bb38d0040139cb54c01406aaf39c80501aaece7255406a72ac60a501aa7394c7d406fd53931a5000352634310000d53931d4
  | 5, 1 => 0x1cb55d9c69406a9d0dcab501aa73968994000d4d558c401aa7466a99406a72b558c501ab1b962994000bf39cab401aa7264869406a72ad08c501a9aab4e31406a96e558c501aaece86e5405f9ce55a75000272b3401006aa53931a5
  | 5, 2 => 0x1ab0ce72ad406a9cc5321501aa7ce7299404e96d55a75013a42b3401406a729860a501c674572ad404e90e9580501ab4ce62ad406abd7671a501aa73d72c540639ce5300501aad4e56694000d539ba6401aa7394c59406a9d01ca65
  | 5, 3 => 0x1aa5b94c31406a9cacd1350139d2b4c014000d53a339401ab4b95631406a90d558c501aaece8ae5406a9cf9cab501aa735569140009c98d00401aa7396099405f9d21cab501ab1c372ad40009ce9300401aaece344d40009d2daab4
  | 5, 4 => 0x1ab1ce5669404e6aad380501a9aab4c31404e9721aab5013a4b95601405f9ce55a6501bb1ce72ad40709ce58a6501aa74878ad406a9d0dca6500035354c31006a9d15cab501a9cad4c314000bf39ca6401a9ca64231404e5698d005
  | 5, 5 => 0x1a9ca61801406a72ac6075000355d7231004e96d55a6501aa73e7299406a9cd5324501aaeb94e31406aaf39c8c5000374e566900009d2daa6401ab0ce7299406a9d121b950139cab5001406a9cd531a501cb54e4c69404e72ad0805
  | 5, 6 => 0x1a67395601404e90d5580501aaed29ce5406a9d2159f501aa72b4e594000d4e558c401aad4e6aad406a9d15ca6501c67395691406abae558c5000355d9c59006abb3a4315000354e3411006abb38d04501aaedb9c69406a9c98d135
  | 5, 7 => 0x273956a1006a90e558c50139aab4c01406a970dcab501aa73956a540009cd5300401aaec87231406aad39cab50139ca64201406ac73931a501aa4394e314000d531ca64013a5b94c014000d539596401aa74862ad406abb39c9a5
  | 5, 8 => 0x1aa7395649406a9d1dcab5000354e4c59006a9d218a650002ece72010000d55e5b9401aaece9669406ac739aab501a9e3956314000d4e530c401767394e0140719ce5324501aaeb94c31406a9d21596501a9ca6181d406aaf39cb15
  | 5, 9 => 0x1aaace96e5404e90e5380501aa4394c31406abb6a739501aa74888c5406a9d2182b5d539cab3431806a9ce531a501aa72b4c59406a9d2d59a501767395601406aa539ca6501aab4e7299406a9cc558f501aa73a7299406a9ce55915
  | 5, 10 => 0x1aa7264269406ab53a439501aa74b4c69405d9ce5300501aaece724d406ad33959a501aa7395609406a72c558c5013a4395601406ac739aa6501a9e394c31406abb38d00501aaece72d540709d218ab501a9cab1e31405d9d21c805
  | 5, 11 => 0x1aaece4e69406ac739cab501cf55d9c694000dd76739401ab1dd9ce5406ab339cab501aa739564d406abf39cab501aa73f72d5406a72ad18c501c67396a994071d55e739501aa84e72ad406a9ce5c2650139cab180140009ce53004
  | 5, 12 => 0x1aa74272ad4000d53959a401a9ca64631406a9ce5384501aa7468ae5406abb3959a50139ca61801406a9ce4606501aa7263401406a9ce95a750139cab1e014000d57671a401aa7396a99406a9ce5302501a9cb14c31404e90e53005
  | 5, 13 => 0x1aa74874ad406ac739ca6501ab4ce6aad406aa939cab50139cab4601406abb3a41a501aadce72ad406a86e558c5000374e90e5006a9ce55895000354e72110000cb39cab40139cb15601406abb6e739501aa7394c4d406abf39ca65
  | 5, 14 => 0x1aa73a5699406a9ce558a50139cb14c01406a9cacd0c5000354e4c69006abb3931a5000354e7499006e9ce558c500035577231006ab93a5b9501aaece3431406a9d158ab501aa7354c85406a9d2159a501aa74b6a99404e72b13005
  | 5, 15 => 0x13a1b95601754e90acd0c601aa7484c69404e9715cab501aa7354c754000d576735401aaa4e7299404e7299180501c75394c31406abb39aa7501aaece96e5406ab739ca6501aa43c5631406a8ae558c501aabce7269406a9ce46045
  | 5, 16 => 0x1aa4315631406a9cbd31a501bf54e90c5406a9ce15a650002bce7201006abb3a4355000354e7ed5006ad339ca7501aa7394c294000d539c264013e7394c01406a9c98d0c501aa72b343d406a9ce55a8501aaece6aad406a9d21c2b5
  | 5, 17 => 0x1aa72b3459406a9c98d0f501aa748564d406a9cd558c5000354e6a99006ab939ca7501a9cab5231406fd521c8c501aaece6a99406cd4e530c501a9cab3431404e8ae5580501aa74b7299406abb38d16501aa72b4669406a9d21aab5
  | 5, 18 => 0x1aa735563d406a9c9919a500e55a718014000d576739401aa7486a99404e96e55a4501bf5394c31406f9d2e4395018efce72ad406a9cc531a501aaece3455406ac539aab501aabce72d54000d572739401a9cab48314072d55e7395
  | 5, 19 => 0x1aa735568d4063bf39ca6501aad395631404e72acd00501ab14e6a99406a9ce558e501a9ca64831406a9c98d165013a4315601406ac75e739501aa7435669406a9cd530c501be74b7299400072ac600401a9ca63431406a9ce531d5
  | 5, 20 => 0x1aa73c72ad406a9ce558c501aa7455669406acb39cab50001ca618010000d4e4606401aa7396e99406a9ce5307501aaece7231406a72d558c501b755d9c69404e96e5324501ab3ce72ad404872ac60050139cab48014000d55e71a4
  | 5, 21 => 0x1ab1b95631406a9cd5323501aa4391819406a9ce538f5000354e88e5006a9ce558550139ca63401406a9d31ca650139d394c01406ac539cab501aa7394c39406a9cd58a6501c754e4c69404e96e5aab500e55a61801406ac7398ab5
  | 5, 22 => 0x1aa7394c31406a94e558c5000352b34310000d53959d401b754e4c69406abb39cb15016a7395601406a569cd0c501aa7436aad4000dce558c4000355d3431006a72d530c501aa74d7299406ab139cab501cb5394c31404e72992005
  | 5, 23 => 0x354e8cd5006abb39cb4501bf54e9069406a9cd5826501c274872ad406a72ac604500035579cd5006a72ac609501ab14e7299404e96e5aa6501aabce96e54000d4e4604401aaed29c69406ac7398a6501aa73c729940729d2dca65
  | 5, 24 => 0x18e7395601406a9cd5320501c27395699406a9ce5596501aa74072ad406a9d15aab501aa7466aad4000e139ca6401aa42b3431406a9d2159d501aa72b4869406ac6e530c5
  | 6, 0 => 0x1aa7395669406a9d218ab500035395631006a72ad38c5d53a44572adb8ea9ce55a6601c754e7299406a9d15cab5e3aa74872adb54e910dcab600035579ce5006a9d0dcab5e3aa739569d806a9ce53235d539cb15699806a9ce58a65
  | 6, 1 => 0x1aa7396aad404e90e5580501aad4e72ad796a9ce55a7601aa7394c91754e72ad31a600027395601006a9ce531a50139cab4e01406a72ad30c5d53a4395669806fd539ca6500035394c31006a90e558c501aa7395691406fd53a4395
  | 6, 2 => 0x1ab1ce729975639d21cab6000354e5669354e72d55a6601aa72b4e69796a9ce55a66000374e72ad0000d57671a401aa7396a994072d539ca6501ab1ce72ad75639ce55a76d53a4396aadb96a9d21cab60139cab4c0140009ce53004
  | 6, 3 => 0x354e6a99006a9ce5321501aa74b7299406ad339cab501aa7486aad754e72ad3806d53a5c872ad8000d539aab401aa7395685406a9cd55a7501aa74b72ad754e96e55a7601aa72b4c694000d53931a4d58e7395699806a9d2159a5
  | 6, 4 => 0x1aa73956314000d539ca6401aaece7299754e72ad38c601aa74872ad406abb3a439501aa748729d754e72ad3006000354e72ad006abb39cab501aa7394c014000d576739401aaece729d754e90e5580601aa7355699754e96e55a66
  | 6, 5 => 0xd53a43962ad806a9ce55a35d539cab4c31806a9ce58ab501aa7394c31406a9ce558f5d53a4395631806a9d21ca65
  | 7, 0 => 0x6a9ce55a6501aa7394c9aa74872ad406a9ce55a6a9ce55a75
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2020000020201540001555402a800008aa80550000005500aa0000008801540000000002a0000002a00500000005500a0000000a001100000011000a8000000a801100000011000a0000aaaa00140000001400080002aaa800000005555
  | 1 => 0xaaa00000aaa15540000000028280002aaa8505000015150a0a00000aaa141400001414282800002820505000005000a0a00000808141400000000282000002820501000055110a0000000a0005540000055408080002aaa810100001111
  | 2 => 0x8a8a00008a8b15100001151222a8000222ac4440000555588880000888905040001050602a8000202ac040000055558080000080804444000044448888000000891110000000022000000220040440000404480800000808101000000000
  | 3 => 0xa2a20000222345400001454288880002888d05500005055a0a80000008941400001555682800002828505000005000a0a00000808141400000014282800000000504000005040a0200000a00140000001555680000002800500000000000
  | 4 => 0xaa000000aaab540000015402a8000002800550000004400aa0000000001515400015156a2a00002aaad45400005454a8a80000a801515000011112a2a00000000544400005444a8000000a8015000000000028a880002888d15100005050
  | 5 => 0xaaa000000001551400015516aa200002aa2554400004444aa8800000001550000015502aa000002020554000000000aa220000aa23544400015402a8880000888d51000005510aa2000000001541400015416a8280002a80550100005501
  | 6 => 0xaaaa00008889555400010102aaa80000282d55500000055aaaa00000089555400000002aaa00002aaa555400005544aaa80000aa01555000011112aaa00000000555100001111aaa00000aaa1554000015402aa800002828555000004040
  | 7 => 0xaaaa0000aa89555400015402aaa80002828555500005000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x100b4600607e8166f3dffd1ff5ff47fd60bf7803cbfe07b840343002077c0f500020000402801420004000080500284201200000204022040243000063c05408048000008100880000000000000000201a180103be07a840343002077c0f579effe8ffaffa3fe00040c0080dd02c5e7bffa3febfe8ffbcf6ff47dd6bd15e
  | 1 => 0x380fe60568ff83fe0004000080500285e7bffa3febfe8ffbc17ff02fd7fc1ff380fe60568ff83fe6016cc0ad0fd06ecc02d8015a0e00d59805b002b41c01ab20022005482803520004000080500284c0258014a0400853cf7ff47fd7fd1ff3009600528100214301f8c00c1ff03dde7bffa3febfe8ffac17ef00797fc0f7
  | 2 => 0x35cb67ff687ef3766b92c3fe5020e428b71a9ffd23bfcfebef6ffffdd6bf95e25c021ff080072102b968ff4c0fde2cc371a1fe903bfc7abef6ffffdd6bf95e05c001fa00007001b47fbc01efff1bde285a180117be37ac1090000229406a1d2395800b7100c05946d3c01afdf1bd728d260025e043224108000002800600
  | 3 => 0xde3fdf70f7ffddefbffbb3f56f22f91b7fff7febdffff7be7fb4ffd6bf7fef58610017005005c01fffbffff7faffd7b3fd267ea5e05f2263f80cfd4b803e0087d001fa05007c011c2902e00b02b912184005c0140170063f80cfd4b803e00c7f019fa97007c01fffbffff7faffd7b1fc067ea5c01f00430800b802802e00
  | 4 => 0xfffdffffbfd7febdeff2f3ff7e20fc2b1fc067ea5c01f0053e810ff86803f088610017005005c01dfed7fffbfdffff7fff7fffeff5ffaf77fa5cffcfc0bf4ce7f039ff9f007e114fa043fe1a00fc22184005c0140170073f81cffcf803f08e7f039ff9f007e110c2002e00a00b8037fff7febdffff7be7fb4cfd6bd4bee5
  | 5 => 0x8610017005005c01eff6fffffefdfeefdfe5e7fefc41f8553e810ff86803f088610017005005c01eff2f3ff7e20fc2a1f4007e81401f00430800b802802e00ffffffffffffffffeff6f3fffe70feaf78ff7dc3dfff77bfffefcffdfc8bf4e8610017005005c01eff6fffffefdfeefdfede7fffce1fd5fbfdbfffffbf7fbb
  | 6 => 0xa7d221ff4d287f530fa403f48a50fa86d86d9dd5b5fb7ddc70b43b822f7eef58612017045285d430c2402e08a50ba87fff7e7fefe45fa77bfcbcffdf883f0af7f979ffbf107e154fa043fe1a00fc22184005c014017006f1fefb87bffeef7fffdf9ffbf917e9deff2f3ff7e20fc2b3fd267ea5e05f2243e800fd02803e00
  | 7 => 0xf7fb79ffff387f57eff6f3fffe70feaf3fda67eb5ea5f72e3f90cfd6b943ea1
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x80802480400807eefedba6fd1fcfd3ddfdb74dfa3f9fa7bbfb6e9bf47f3f4f77f6dd37e8fe7e8e698d8a6281b8b83ddfdb74dfa3f9fa5a9d96e13f45f3d4311b2d421e0be589aceedb26dd1ec4d39db10345c2121f810840020080042c0c67741916a8622698cc88122c10804c210cc0601aa0888a421980c035411114
  | 1 => 0xfffffffffffffffef799fcff2afbbbaf3bdf4ef7afd8e9fe772695ef0fa0d3bcef7d3bdebf63a7f9dc9a57bc3e834ef3b934af787d069da562691ec0ba0c2bcee4d2bde1f41a769589a47b02e830af3b934af787d069d8440491640b80c0b0880922c81701817efffdbeffd9fdfde12ce0693ab08a8b8040401240200403
  | 2 => 0xdef7ffbfefff7a7fbdefff7fdffef4fffdfdff6dfeffdfe6f3bbfcdb7dfb93cde777f9b6fbf727821275a4d1c96d01fddfdb74dfa3f9fa4a1996c13745b11410132d020e0b6008431100c920811b0c86220192410236190c44032482046c300808024804008064210008020010b0084200100400216010840020080042c0
  | 3 => 0x3188ac669449cd8663375acd3c97db1c862201924102361fbbfb6e9bf47f3f4f77f6dd37e8fe7e96a765b84fd17cf50c46cb508782f962188416210a04e2c0311b2d421e0be58862365a843c17cb10c420b1085027160080996810705b004210800401000858108660300d50444500000000000000000000000000000000
  | 4 => 0x8cb393acebf23a3e1101245902e0302c220248b205c06058440491640b80c0b0880922c81701817fefeffb6ff7feff3fdfdff6dfeffdfe7fbfbfedbfdffbfc7b4c7e5b153dd5d1fefeffb6ff7feff1ed31f96c54f75746f3bbfcdb7dfb93c08001208013010101000241002602020c622b19a512736198cdd6b34f25f6c7
  | 5 => 0x3988be6e9579dd97bdefff7fdffef4ff7bdffeffbffde9fef7bffdff7ffbd3f5ac4fe3f857d585631277e5d1ef6f03c624efcba3dede078c405f1742bcac0b2988926c91709d96531124d922e13b2ca62249b245c276594c4493648b84ecb2988926c91709d979dc9a57bc3e834ed2b1348f605d06158440491640b80c0b
  | 6 => 0xfffffffffffffffef7bffeff3efffbbfffb3fbffd7f77fdfffffffffffffffffffffffffffffffef799fcff2afbbbaffffffffffffffffffffffffffffffff7bccfe7f957dddd7fffffffffffffffdef33f9fe55f77759cc45f374abceecb399bbf6e9f7bfd9e73117cdd2af3bb2ce66efdba7deff679ccddfb74fbdfecf
  | 7 => 0xfffffffffffffffef799fcff2afbbbadef7ffdfe7dfff77bde67f3fcabeeeeb
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x5080000244100012206000810000030820001840c000c200000510400010820000840c0004200000000400000018000000800000020000000
  | 1 => 0x24010400004c10300240800003840c0014208000a103
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 47 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 116 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 20 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 116 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 116 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 116 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 116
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
  | 3 => 7
  | 4 => 218
  | 5 => 442
  | 6 => 56
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xdd669fe7ca502c11b118ba5876f011043787dd243184262615298bc3
  | 4, 0 => 0x50bb6cb44ea4764b4d0619584ceb9e804c8692c64a8cc4b84a21cfc9482bf36844e5cbe1421c29bb4185db134125cc703f4bb7453ee0245b3dd0221c3dcb25883d248be63a6830083953004b36a018b53677dc1a33763682335ebdf3334f210d33260346306f7f5e2c0044672bdb37892bab683b2ba1c3962b8b131d2a8166e328f54801287ce2862720a4552624d58b20c3b5971eabe7c01e104b6d1b640c291b53a6021ad8f7691ad7140c1a61e39119d8063719167b13177fb6361683e3f0166c151e155dfcba154592681014de220fd81de50fc831470f96984d0f1b59fd08a8b58607ba187a06b7efe2060d3640054d8ec0026d4612013b01d700c53750
  | 4, 1 => 0x8ea52fd78e057b7b8dbd0b4c8d7a57978c1ec8bd8b1431ab8b001e4d8ab466e8874875cf867af942856696578416939a83853644832d5228826dd958810c004c80659c4c7e4f96347e0f09c87d11827a7cb96d547bf8f9aa7bc1298c7b47cc4879d063e8795887d779321fa17888e9287874d50e7794946f7794509377562a9e7684c7ed76386d59760a9132745375dd7400d5d37392eb13720f95906f0cb27d6f0906626cbba89d6c69f1c76b0c4e716658fe4e662cfb1265d4740064b165e96314c0fb5c4c0e5b5c45224e5a2abc7f5a1a39c059ff65e959eda951592fb72f58f296795773b66f572d42ad56a175b554366a89528307635269307f5156e63b
  | 4, 2 => 0xda3b9a29d9456f18d6baa9eed58dc69ad4d195e3d484383ed435f990cffdb45ace7da7cdccd303f9cc482b35cc444730cc0bfc3acb40e74dca8a01dac90e622fc8fe9089c74fbc02c59b7b69c43d59f7c3914895c35f6814c241c16bc142471cc05f19cac01e8d5ebf688398be1fcf8fbda68a67bda538bebaaca66bba2ac682b9a50632b83b3e61b6e00e2bb49e4f19b2642b4bb0c75599aaf7d767aa6a66dba9fc96b8a6bf9231a566e768a3cd9443a3a6f4d9a387f364a1b588919f48b35b9ebe255a9eba379c9ddbd4489c7e244799808ed49947e088993d499197b3985b975ff2789544544b953fd93e94ea3e1f90f6941a90bb76298fddffb58f6b1d3b
  | 4, 3 => 0xfe2ca5b1fc2e2a36fbdc7efef9fad5abf8afb7a6f7493482f72f07a0f409b2d9f2f6c26af2222b1af198f1e3f11c21ceef44c032ec70fbddec22df3de9230538e8de2f42e8d5aa64e650e1fce46f4bc4e43b552ce2279b7ce18dea38e0d3f3f1dfb5efe9db58ba73
  | 5, 0 => 0x284070ef28346dc2278a610e2729c1e72664a505265277da26514082262bb3b525f7efa3240c8adf23b3e1e3235b3391223dc729216495ad20cb3260203ea59a1f950f771f0ca63d1eb48afc1be7a7a21b93d6601b132b0019d8063719d5e4cd1986d72418dd0146188893e817fb4d0517f5e8b416de9d8416dab1e31616e85515e03c0d15843bca132cfacf130efb1b12a8842b124dfbf411753d1f1160ddc910bd2fdb106297301014a7fc0fd506f00dd318270d2b96200cc8905f0c0f71440bfa38170bc4109f0b1c98f90ace31d50a72a17e087d0739085c864206b7efe20576f44205330d970522ee8204337a510422736b03ab36f200fa74a3004c0d93
  | 5, 1 => 0x4d66430c4d472f5b4d0790fd4c833dcc4b9d0a654b18aec14b05389d4a4463a3497cc7c347f455ee476bda5647132c04462b61694615bdcd46013a5545701999453b665e4425e2944387ae374376be0842a136504278ca7141f46ecd41c95a0641a604e441117efe40bb1efb40681af13fdcf11c3f6bd6263ed72c813ebdb3d33df9cffd3da705e53d79586a3ca5b4863c7780c23c24e3c03bea649e3b3454bd3a0e98b438d94a1d38a51a123743dafd369a6ff435e7bad8350e895c340c576a33c1e6a733693855333f0326322000cb31c6ecf231af75a2319172af306069ce2e6f77482c32fd6d2ba1c3962b62071d2b13c0242a8891332a6d34fc28b94f6b
  | 5, 2 => 0x78f9453978b285c777418a417606b84f75b706797585ba187573a83b75171c43746b9dfb744786d974064b227364819972fd57db7203219970897978705d0d966eca98ce6c75d5d36bf2dc4f6b88128d6a5a76ce6941de4668dee1a56671bbe1664f8eec651c677364b165e9645e023163fdd86e63d108066377059f631e574d61ec569e61d03a9161aa3a8861a2c22460f1230a5fba8dea5f92d9805d850e1c5c2d36ac5c19206f5bf6a3485ac8df1c5a3d9fdf59bfb17c59ab2e0458300f095720b1b756fabe235622be20559e627c554ff8935401d42a5388206b52a59b3d52830763527a9a2b50b40e824fcd11f04f74639e4e4f4b854e4262ef4e0046d9
  | 5, 3 => 0x9bab93d79b4ce1c89b04c1939aa0da2d9a6164d999b01c599886f88a97b348d696d7fdfd96595d5a95e6793395717ad994b858b59456ace69445a1e2939898f7935719a093561ba69304faba92691a798fccc13e8fba1a448fb8ab018f8db1158f2d9a098ee1e2a48dda2b958d5d29838ccf5bf08cb527c88c7037118c6a931a8c5c79768b8065cb8b60c5788b001e4d88d0fba988a5bb05884084fc875acde486f6e67e854d098f84a7e64e840701458384e4dc837ef8f4832d522882af69ab823c858481d6c5bb816e31327f5b070b7dbad1417da4f1107d6bc6cd7cbf97797c88d5547c7cfbbd7bea3bb17be3bd667bcd2b6a7bc6ebdc7a101fb0790b3419
  | 5, 4 => 0xbd3e56d3bd1b6c73bd0fe999bc90455fbc255609bc11cd67bb0cc9f4ba450a95ba375f73b8cbcad5b691a707b64443a4b4ba7168b33a03d4b2d0cf7eb286bf25b1a93e9eb1a01e74b0f1a1e0b0acc155affedfb7afe754e6afae35d8af86fed2af558786aebc4374ae8b2bb8ae4481f1add82a4badcf35c9ac7c9b71ac5b00f5abca09b9aaed0deda9be2ef6a9946324a8e651b0a87b625aa85b3c40a8203baea800a095a7010d4fa7000f55a6de12eaa62d776ba6130e28a5792bfca4673f42a3c532d7a349820ea28bd653a1c2787da01a2ac0a01486c99edccb769eba379c9dff4aef9d69e1d69d0f5e1e9d0543429d02cda69cfc33f69c54ec089c044229
  | 5, 5 => 0xdef276bede1ff3bfdd72ead4dcbd7f2adbcf8d7adab92400da2ebb55da16d161d9bb4256d96802f2d9456f18d7f5fcc9d7e662ead7d55aa6d78a43d0d68f79a5d630454ed588cbe8d538af21d42b3016d2ed3719d27f22d5d1b98483d18439c8d096ee9bd075a6f1d0337045cee24f37cedbfac7cd70490ecd4fa6ebcd4e8595cd2e5f7bccd82582cc75be84cc482b35cbb11798cb48830fcab2fb66ca66e89ac9cdf2d7c93b3226c926857bc8ce324ec70f3051c5cb9504c59b7b69c4633360c44c091ac35415c1c2e585f6c28cd7a4c1f00ac9c18ebb72c1821dfac10a48d9c0412138c0268f20c004f4a4bfd9ce38beb57e6bbe97019cbd931697bd6897eb
  | 5, 6 => 0xff71340dfe2ca5b1fdd6d6e5fd29cdfafc52b44efbee22a9fb611481fb1e01ecfac8b2d7fa30fe24f96559a3f8657d95f81a1cf0f7243e26f6c8adcff4b29293f42063dbf39f068df2e88f8af1c9e76ef178fad3f14bbfc4f091dbb6f09176d6f007c948efbb3f9eeedfa5e8eeb7c68bedd8af04edafbf67ed91f2d8ed698920ed653605ed5080f4ebc7405eeb6cb827ea32e74fe97fda4be9625818e932bf97e9230538e8fe8a32e7d523c5e7b720d2e74433b3e71ebf28e6972ac8e650e1fce5bb65f4e5637832e52e2d77e523e78ae448f9d8e41f9aa0e402ec40e19bc36ce07b0151e03e77e9
  | 6, 0 => 0xf8657d95f6d195fbf556d9d0ecf92583eac4a684dd957eaedd72ead4dc237885dabcf561da64470fd96802f2d68f79a5d636cb53d2ab4d86d20eceded19dc4cacfde9354cf9ca9c1cde15322cb48830fc839df4ac7891b23c5be0f43c2e585f6c28cd7a4c13d6555ba375f73b9acbca5b728bbaeb42c5b73add82a4ba0a8d550935719a0744786d95fba8dea5ec196cc5b4e2d7359d0e2044f1b4a68449596ad41f46ecd3ee5cb083bc888bc3743dafd35dcf15e34353738336b45cb31af75a22f3dca0f28e592101e0581f31b93d6601885329b12a8842b0ea01d3a0cc8905f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x56b540ab5
  | 4, 0 => 0x5b1c99bd2211dc5385934aca28241321de02908974e2e88100044a7011c0030ef3a2205808c0bdc1
  | 4, 1 => 0x9bdc73900948048480a03a4219a54222d6420620289ee081138916473d801302c3a40f03e2804985
  | 4, 2 => 0x182928045aa407ab00712c676458503501380420040e6390e23d8709c453d051021c2994e138485
  | 4, 3 => 0x18449dcc425807842b581e2225950baa1
  | 5, 0 => 0x100001c0409ca5090042022e030014240510480580e42048711000038001140c00984124f138807
  | 5, 1 => 0x600874000959129210200062003c01205e83804909c470240001020484e24a4e87000049081484a8
  | 5, 2 => 0x41400380412008720005010217a40079c13585ef99020010816300f71c2f005e03848f20a6f7a661
  | 5, 3 => 0x6100723c2008420080452300441105025c011524280205880023c0589c01088a0024010002500005
  | 5, 4 => 0x600017b8820058401d2c390e101182610a121c8123c0c0bdd101d8111c2c0212249d8420a200bc0c
  | 5, 5 => 0x400401e44800021d60010e5024ac880007850071c20001022004b0006401000090e201c2003c00
  | 5, 6 => 0xe4084402b022080ac030420048110040091e20ad202080111c00294240102562440088a1
  | 6, 0 => 0x40200000000000100100000000000000100081200820000100044000000000001000
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 1 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 2 => checkCutEntry dom_136 roots_136 4 s ws hint
  | 3 => checkCutEntry dom_185 roots_185 6 s ws hint
  | 4 => checkCutEntry dom_189 roots_189 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_190 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_136 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_185 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_189 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_190 goalM u ys) : RunD dom_190 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_190 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 13 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 13 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
private theorem z4_120 : ∀ i, 120 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 120 = true)
private theorem z4_144 : ∀ i, 144 ≤ i → i < 168 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 144 = true)
private theorem z4_168 : ∀ i, 168 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 168 = true)
private theorem z4_192 : ∀ i, 192 ≤ i → i < 201 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 192 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 201 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72)) (range_split (range_split z4_96 z4_120) (range_split z4_144 (range_split z4_168 z4_192))))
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 396 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 396 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 z5_168))) (range_split (range_split (range_split z5_192 z5_216) (range_split z5_240 z5_264)) (range_split (range_split z5_288 z5_312) (range_split z5_336 (range_split z5_360 z5_384)))))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
private theorem z6_72 : ∀ i, 72 ≤ i → i < 88 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 88 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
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
def RootG (s : Nat) := ((roots_190.map (· &&& dom_190)).sublists.all
  (rootCheck dom_190 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

theorem noCircuit : Lower dom_190 roots_190 goal_190 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_190

theorem low_190 : Lower dom_190 roots_190 goal_190 8 := S_190.noCircuit

def dom_191 : Nat := 0x5555555555555555
def goal_191 : Nat := 0x505055405050044
def roots_191 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_191 : Lower dom_191 roots_191 goal_191 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000055550000, 0, 16)] (by decide +kernel) (by decide +kernel) low_190

def dom_197 : Nat := 0x55555555
def goal_197 : Nat := 0x5050044
def roots_197 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_197 : Lower dom_197 roots_197 goal_197 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444, 0, 2)] (by decide +kernel) (by decide +kernel) low_119

def dom_199 : Nat := 0x5555555500000000
def goal_199 : Nat := 0x505055400000000
def roots_199 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_199 : Lower dom_199 roots_199 goal_199 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444400000000, 32, 34)] (by decide +kernel) (by decide +kernel) low_60

def dom_200 : Nat := 0x5555555555555555
def goal_200 : Nat := 0x505055405050044
def roots_200 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_200
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(32, 40), (8, 40), (4, 6), (32, 48), (10, 42), (0, 2), (32, 34), (4, 36), (0, 16), (8, 24), (32, 36), (10, 26), (28, 24), (60, 56), (10, 2), (52, 36), (44, 36), (30, 26), (62, 58), (22, 18), (54, 50), (44, 40), (46, 42), (14, 6), (46, 38), (20, 16), (22, 6), (52, 48), (54, 38), (0, 18), (0, 36), (4, 38), (8, 26), (0, 6), (0, 24), (8, 56), (0, 34), (32, 38), (32, 56), (8, 42), (0, 48), (32, 42), (32, 50), (10, 58), (0, 40), (4, 2), (44, 42), (28, 56), (12, 6), (44, 38), (12, 24), (44, 56), (10, 18), (20, 24), (52, 56), (20, 6), (52, 38), (30, 58), (10, 6), (22, 26), (54, 58), (8, 16), (20, 36), (10, 24), (20, 18), (52, 50), (12, 36), (32, 16), (14, 26), (46, 58), (22, 50), (8, 2), (32, 2), (12, 40), (10, 34), (28, 26), (60, 58), (14, 38), (20, 48), (22, 38), (10, 40), (14, 42), (4, 16), (46, 34), (54, 34), (60, 24), (22, 16), (54, 48), (60, 36), (62, 26), (46, 40), (54, 18), (54, 36), (46, 36), (30, 18), (62, 50), (60, 40), (14, 2), (46, 6), (22, 2), (62, 42), (52, 16), (54, 6), (28, 16), (30, 6), (60, 48), (62, 38), (30, 24), (62, 56), (32, 58), (8, 58), (0, 50), (0, 42), (0, 38), (0, 56), (0, 26), (12, 38), (12, 56), (10, 50), (20, 56), (20, 38), (4, 24), (12, 42), (10, 38), (22, 58), (8, 48), (10, 56), (20, 50)]
def r1sG : List Nat := [0x20, 0x8, 0x4, 0x20, 0xa, 0x0, 0x20, 0x4, 0x0, 0x8, 0x20, 0xa, 0x1c, 0x3c, 0xa, 0x34, 0x2c, 0x1e, 0x3e, 0x16, 0x36, 0x2c, 0x2e, 0xe, 0x2e, 0x14, 0x16, 0x34, 0x36, 0x0, 0x0, 0x4, 0x8, 0x0, 0x0, 0x8, 0x0, 0x20, 0x20, 0x8, 0x0, 0x20, 0x20, 0xa, 0x0, 0x4, 0x2c, 0x1c, 0xc, 0x2c, 0xc, 0x2c, 0xa, 0x14, 0x34, 0x14, 0x34, 0x1e, 0xa, 0x16, 0x36, 0x8, 0x14, 0xa, 0x14, 0x34, 0xc, 0x20, 0xe, 0x2e, 0x16, 0x8, 0x20, 0xc, 0xa, 0x1c, 0x3c, 0xe, 0x14, 0x16, 0xa, 0xe, 0x4, 0x2e, 0x36, 0x3c, 0x16, 0x36, 0x3c, 0x3e, 0x2e, 0x36, 0x36, 0x2e, 0x1e, 0x3e, 0x3c, 0xe, 0x2e, 0x16, 0x3e, 0x34, 0x36, 0x1c, 0x1e, 0x3c, 0x3e, 0x1e, 0x3e, 0x20, 0x8, 0x0, 0x0, 0x0, 0x0, 0x0, 0xc, 0xc, 0xa, 0x14, 0x14, 0x4, 0xc, 0xa, 0x16, 0x8, 0xa, 0x14]
def r2sG : List Nat := [0x28, 0x28, 0x6, 0x30, 0x2a, 0x2, 0x22, 0x24, 0x10, 0x18, 0x24, 0x1a, 0x18, 0x38, 0x2, 0x24, 0x24, 0x1a, 0x3a, 0x12, 0x32, 0x28, 0x2a, 0x6, 0x26, 0x10, 0x6, 0x30, 0x26, 0x12, 0x24, 0x26, 0x1a, 0x6, 0x18, 0x38, 0x22, 0x26, 0x38, 0x2a, 0x30, 0x2a, 0x32, 0x3a, 0x28, 0x2, 0x2a, 0x38, 0x6, 0x26, 0x18, 0x38, 0x12, 0x18, 0x38, 0x6, 0x26, 0x3a, 0x6, 0x1a, 0x3a, 0x10, 0x24, 0x18, 0x12, 0x32, 0x24, 0x10, 0x1a, 0x3a, 0x32, 0x2, 0x2, 0x28, 0x22, 0x1a, 0x3a, 0x26, 0x30, 0x26, 0x28, 0x2a, 0x10, 0x22, 0x22, 0x18, 0x10, 0x30, 0x24, 0x1a, 0x28, 0x12, 0x24, 0x24, 0x12, 0x32, 0x28, 0x2, 0x6, 0x2, 0x2a, 0x10, 0x6, 0x10, 0x6, 0x30, 0x26, 0x18, 0x38, 0x3a, 0x3a, 0x32, 0x2a, 0x26, 0x38, 0x1a, 0x26, 0x38, 0x32, 0x38, 0x26, 0x18, 0x2a, 0x26, 0x3a, 0x30, 0x38, 0x32]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0xa0a0a020202, 0xe0e0e020202, 0x161616020202]
def goalM : Nat := goal_200 &&& dom_200
def NN : Nat → Nat
  | 4 => 1
  | 5 => 96
  | 6 => 231
  | 7 => 121
  | 8 => 17
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x29539534
  | 5, 0 => 0xb73c60c6b500aca8b094f871af6bc116ae1409ffabe3211faa50b0afa9983d36a7824e75a15490d49f621a119eb101849e6a5e639a3534bb9776e35490b6fa2f8c046cec89ec0758879fc8968606fe368438a82781c84647807b0c3d76a18faa7628971c7294394171183d976fd4e8466e74f0c86cb6e1c46ca808606b789b236ab19778699e1f1c68bc9e79645f87db603e1a9d600edccc5f11e84d5d2673625b2fccc956f9ddc6513e5faa4f3cb7ea4ad1715446469dc54629dc9941a35e1a3fef848e3fd9af6f388614c92d5835f62bd981ec2b92087f2b2de57c279e0ef626908eb823dab5a6207de9830ece593f0d8b0a820bbdafba07196c5f01ac0f5c
  | 5, 1 => 0xff504130fd2f2839f8b3d99ef6fc1363f4a7c461f48e048af263b410f18d34aaf143f27eefd4d5c3e7b3b817e7990ae8e639472be502a01ae3d03263e24bfcbbe2304f3ce22a2c2fde2a8f7ddc003f03d69a6c7ed642a493d56123f0d150430ad07168acce389bcfcdebf14bcce4fc74c463b523c1ed3a8fc1d66269b8c405f8
  | 6, 0 => 0x46be541a45660fdf447d5443446cb8544463d27a43c57210431c11f54297f06e41fdd9aa41d4ccb341c665334121e2c03d5a09a83c9f166d3b77a3683b2fb92e397e9adc3889af2e3758cddd372770013695becb3609387b35e61fde32d04c7a30d40666309c0ce32f1584722ca8d1e42bd49f0327965c08252bc5f32170fdeb1f9aaa301f5b853f1e1eae861d6e381a1c31a7de1af6f4f418cca47a186e4e8e174036a416c101f21694f955156a09461515e62a14be02311357799b12cba49f12a0938a1293b1b71249a9471227565f111f5a2c10faba970ffd05e50cce9f630b93ec790a40e12e09699bff0888f9eb049f91dc0406ae4d02fccd9e021ea36a
  | 6, 1 => 0x9028e1178fdf97088e67de358da777998c90ae3489fe309e89be5dcb8872a8e9884b08bc877da6998767d63f83048132820ce3047f0e61d27e18c1f77cebf71e7be28f4e7ba8a8617a73c9f5766f191275ba2a2475b74b2d7444c898738fd9aa72a9da89723bfb2571329355707a42ab6e8a92106bc19ea468f17cbe664e4d3665ca76e7659e1f7a64efb2ba62c5624060d21a075fa380d85d23aaaa5b34e7345b1817f25af95a305a43075059ad4202597cd5365815664757fba67055d155f6549528b2514704c75084eb3b50495e374ff924524f2cc5764f1cb44d4dc4b1344bfe034f4a74304f49d3b2d549a6e91148b25dcc473dd44946f6470246f251e2
  | 6, 2 => 0xd5281085d485df7dd35a8fe7d040244fd015aa46ce118e6fcd0bc102cc2a405fcaaa252bca0ef032c7bc9d69c7b364b2c69ed2acc654ef79c5ed8b0fc522d702c29b9dc8c27f8a33c2592d34c0dd318ac0dd1bd4c0941548c0725836bf6d94c8b62d1fdbb575fae7b3d294beb366c638b1a84444b11c84adb0668ba8affbebbeaf7c2812ae8881c3ac5e3149ac31d9dcab38d988aa9546c4a9f29b7ca9534555a8889954a86af64aa7ba7c0da582d0e8a358806ea2833bcfa1b97c32a1ae3550a14dadac9f429f839e78a8d49d5b259e9d0a80149bf3b6af9a6e621e9953c1c498a884759850854796d18d5194ad76d2943ae17f9427ae9f9283265890d4224d
  | 6, 3 => 0xfeb9a006fda2d6a1fd647821fc4bf429fae4853afa720a2df882a432f879feacf7cdb544f6d5656af662e342f589a4f3f4249c15f091a75bebb4f88beb901da9eb817cbfe916f631e85abd58e73bd747e7068e69e7033ddae58c85b8e55d3f1fe4bf2d89e2ed20d4e025acc1df3735cadc86d4dddac5a63fda0f3190d9b53443d9963902d8fe1221d8c18a68d7c874bed7694a16d670ba5dd601db27
  | 7, 0 => 0x84de9fd175cfcb6c74685c7d703c41496f018e5f6cd73de56c9c546d66a0421165eb53236505540260bfae8a5e1f4b135df839d156f90c6b56ccb4fe5520dbb954c0ecfc5494958f52feffc15242a5304eef1ea54df35b904d54d3a94c8498174bd84eaf4bbb3c214a70dfc0482ccf6f44f41d0b42a4d7b041782dc63e55aa113e3348253c2f2c4e3b0dd74536c831cd346e472e3430462c2d8b32a72b6896532a0c749229c2915f289078e8244abdba1e19899d1b0c963c16a6373311f623a911b6feb80fcbd32f0f9f7bc20ec7ac510d603d620c8f8ce20b281df308f072ce083b5823080f00b607715fa306c6225405271e1804ef2b30035c15e302587f5e
  | 7, 1 => 0xfdfd34e7fddc0404fbc51578f9b78f6ff77f7000f5584717f34d38eef115197feffe501aed2bffb1ec3ce714ead57825e7d99207e3097015e1b00d1ae0599904df503134db726faad7784025d72cca32d70f1a9dd6177c6fce14dabfc9c4c38fc85d54a0c79a7315c6330426c0914c90bea2891abe85b9d8be66fc16be012b86bd4a6355b8fa4c25b6cffbabb4fb7aabb4b4a6adb29a675cb28a5633af84222caf57cabfaf3f809fac1fffb2aaf9db27a7d17460a48f84a6a403bdbd9eb9aac29e8d53559ac66fc395b3f9e79409aec993b1d1539179b1e48f4240e98b03fdee871dc1d0
  | 8, 0 => 0xf9219bcdc872f5e8b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfac9e7b792b616ad6cd5f32b75e3ee0119020b8053b1c67ee0b1a3d9d9112ad228502274ca801faf53b
  | 9, 0 => 0xc99170a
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
  | 4, 0 => 0xc55292b4
  | 5, 0 => 0xb155b2b0ab61e1d2e2964363a3c12c990f1b1d5c54a7b656b21eb6563d64c84074bacf84ad0025b1569b63ab6212b402564c8567cbadc90d8f9d5b13e12b3eb6243c6e756cc84074bacc9080e825
  | 5, 1 => 0xb149b2b12b6241d28416c486274bad4907ce8256c7ce8a04b3db2b40016c529ed8eadd90f1b1d5b0d958508b4db2b508170c8565082bc565c5025c321e1d2eb61594202966c83a5c12d89ed95865
  | 5, 2 => 0xb1216ab2eb628cf6cad684f6cad02d86cacf855b12e42b20b89b2b40256b486c7412c87ad8f9d5c53db203ab21e1d2e0964365e7412d86cac4875a53db2b04b6242b48816c536c7ceae29ed959f5
  | 5, 3 => 0x9f09eab40b61b203a256436427412c990d8f9d59ed959f04b6a9b640756c36567c4ac8565c78256cad00910b627ab402d6c536cc15ad89ed8f9d59321e2b2eb6241d2e3d641d2e4012d86c80e855
  | 5, 4 => 0xb121b2b24b62b483a5d5e363a2812a03a5c5025b12a42b28b7a42b28416f4862acbaab3e5c5025b12159620b7643c565d6c529f095ae1907ce9756cad00904b60f9d2e296c536cac1acf6c80e825
  | 5, 5 => 0x9ed95a010b6db2b40156c486cb15acc90acf825907ce9704b21ebc6c75643d4074bad690acb825c53db2a40b6242b2e49643d567cbad89920f9d5b12101d2ab8a7c256816dd36c80ead490f0e825
  | 6, 0 => 0xb921b335681ac4856a50176b121b203a71af4878d95a76b12213662ada43c6c80e826bd215a7405d80589ed901d5b12213c6c75ac4878edb2b6b1221203a5dac4f6cad002601624364275643d78d95a06b1215a5405d80589ed959f5
  | 6, 1 => 0xbd6243c565dac4856a10176bd624365eadac57a6d95a06013db2b4009644278d9582691095a02e0980586cad0095b121e386cadac486cacf8b6b121e2b4e5dac486cad09d6b121c2b405dac4878d95a96b121b31565dac4878ad2976
  | 6, 2 => 0x90d9a2b5081ac4870ad00b69109eb64075ac4884d92a06b721b203a69ac55a6d95a06b121c363e75ac485680b93690d95a01609af5890d8f9d6b12101d2e2da4427ad959f6016243a6c756c486c9cf9d6b121b2b404dac486c80e8b6
  | 6, 3 => 0xb1221365281af4880d95a06bd6242b2e41ac48567cb826b121e396c75ac48568d00b6b121bb64075ac4884d958f6b14db2b4015ac484480e976b14db2b4c81ac486c8cf9d6b121e363a69ac4874d959d6b1215a72e41ac484074d176
  | 6, 4 => 0xb1222426cadac4878d8e82690d95a33e09afd890acf97690e1b203a09ac486cd0f9d6b12101d2e09a4426cad0016b12203c6cadac486cad0196b12202b405d805890ad0155016241f3a5d405ba6d95a05b12213c6c95a4477ad95a06
  | 6, 5 => 0xbd627b65681add89ed95a060121e363a0940484074b825b121b2b406dafc878e5b2b6bf6243c6c75a4364680e826016243662756fd89080e976b121e365665a4427aad1a06b12159f3a5d8048567cb8250121ebc6cad40487aad0175
  | 6, 6 => 0xb121fb6407580589f095a0590f5b335681ad5890f1b1d690f1b2b3a09ac486cad01c6b5624203a5da42b4074b826b121e203a5d805c90d959f5b121fb6567dac536ccd5a06b14a7b65681ac4878d959e6b121b1f3a61a44384d95a06
  | 6, 7 => 0x911213d6cadac486c7ce976b521b344075ac4884d8f9d601624363a3d4058ab4db2b5b12101d2e51ac485cad0176b121b2b1e09a4426cad00e690d99a03a09a4364074c02690f15a02e09ac48567cb946b121b325681805c90d901d5
  | 6, 8 => 0x90d95a54009a436567cb826b1215a02e55ac486cace8f69109b2b3e0980486cac7825016243540756c4870d959f6b1215a73e5dac4f6cad0096b121b2b527dac4878d958b6bd21b2b4e7dafd890d958f6b1215a02e2dac486cad0156
  | 6, 9 => 0xb3221365681af5890f1b1d6bd624203a5dadd89080e976b121aab4075a4427af1b2b690d901d2e09aec878d95a56b121b2b3e45a4427aad01769109b203a09ac4878d939d6b1213a03a5dac4f6ccd5a06b121e364a75af5890acf976
  | 6, 10 => 0x90d95a022098058a53db2b5b121e2b2e09ac486cbd5826b12101d2e45805d90f1b2b590f5b2b402dac486c7ce9a6b12159f2e45ac4878e55976b121e386c75a4386cad0026b121c203a5da43c6cad2826b13e7365681ac4884ad19f6
  | 6, 11 => 0xb321b2b402d80486cbd5825b121b1f3a09a42b405c882601629b6567d6c4880d959f6016242b2841405890c55975c121eb65681a442568d0026017a43662ad6c4882d95a06016243c3a5d6dc86cd101d6c5627b65681805890d979d5
  | 6, 12 => 0xbf21b203a6980487ad901d5b121b2b4059a4364480e826bf624363e75ac486cad38f601629b6407540487ad959f5b1223406cad80629ed95a05b121b2b4035ac4880d901d6b1222bc6cadac4878ace976b121f365681804878acb825
  | 6, 13 => 0x90cd5a02e09a436567ce826b121e363a65af485680b94690f5b2b407580586cad0055b1215a02e59ac486cad00c6b14db2b407580589074b905b1219a03a5dadc87ed95a06b1215972009ac486c80e9960121b1f3a096f5890d958f6
  | 6, 14 => 0x2c4884acf976016242b2e3d6c486c80e9b6b12159d2e418048565c8025b121db65681ad5890d8f9d6
  | 7, 0 => 0x16243656a10300bd6242b405d805bb1215a02ed624365680e9770121b2b405c13589109b2b4075c04884d95a004c02c4878d95a76bd62436568d03dbb121b2b4681c05890e1b2b40c02c48569d0176016243c6cad2b00b121b2b5281afd89109b2b40e02f486cad3a06
  | 7, 1 => 0x2c536cad0280b12203656818000b121b1f3aa02c486cacf826bd6243666ad0380b121b224075805890d901d34d6243666ad3a070002c4878acba80b721b3456818000b121b2f56a02c485680b9160162442568d03589109e365681c05890d95a022c02f5890f1b2b6
  | 7, 2 => 0xbd624426cad03dbb1221365681ec486cd19ab40f624365680e8270002c48565c82d890d95a7405dc05fb121b203ac02c4866ad01760162436567ceb589109b2b4e81c00090d959f04a000487ad95a05b121b33568d0380bf62436567d805890d901d04d624365680e9a7
  | 7, 3 => 0x16243656805b5890f1b2b4075c04878d95a004c000589ed95a05016244278d95b00b12212b405dafd890f1b2b40e02d5890d901d60121b2b40741300b121e364075ac4878d95a004f7ec486cad01d7b1223c26cad03deb121b2b405dedd890d95a02ee000486c80e825
  | 7, 4 => 0x1624364680eb00016242b3e5d6c486cad1a004e02c4878e5b2b60162436568cfb00b121c364075805eb121b203ac02dd890d901d6012213d6cad0300b121b274075805eb121b2b3ed6243666ad0177b12213666ad0380016243a6cad405890d95a73ed624427ad95a07
  | 7, 5 => 0x16242b4074bb0001215a02e09405fb121e3656c02436568d00260002c486cc55a80bf6242b405daf5890f1b2b40e02c486cd101d60002c4878d8ea8001624203a5d6c4878d95a740e02c4878d95826016243668acfb00b1215a02e09af5890d95a03af6ec486cad01d7
  | 7, 6 => 0x16242b405ca35890d99ab4075c0486ccd5a004d624365680e987bf6243666ad03e0b1221365681c000b921b2b40a02c487ed95a0601624366680eb589109b2b402dec486ccd5a004e02c486c80e986016243c5680bb5890d9a2b4075c05890f1b2b3ac0004878d95825
  | 7, 7 => 0x2c486c80e9760002c486aad0280b1221364075ac486cad01704f624426cad0027016243656950300b121b2b3e5d80589109b2b3ec0005890d958f5
  | 8, 0 => 0xb121e365681ac486cad01d60121b2b40096fd890d95a06016243640756c486cad00260162436567d6c486cad0176b1221365681ac486ccd5a06b121b345681805890f1b2b5016242b405d6c486cad1a06bd624365681add890d95a06
  | 8, 1 => 0x2c486cad3a06
  | 9, 0 => 0x5890d95a05
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2200220022002200140015555555540028002828282828005000500550055000a000a000a000a000155540001555400002aa800002aa800005550000000000000888000008880000044400000444000002a80002aaa80000044000044440000002200002222000000015555555400000002aa82aa80000000000000555
  | 1 => 0x2222222222222222145414541454145428282828282828285050505050005000a0a0a0a080808081414141400000000282028202820282050005000500050000aa00aa00aa00aa015401540140014002a802a80220022005500550000000000a800a800a800a801500150011001100280028002800280044004400440044
  | 2 => 0xa888a888a888a889415541554141414282a282a002200225051505100110011a0a0a0a0a0a0a0a141414141414140028282828280028005050505040404040a0a0a0a00000000141414001414000028202820282028205005500550055005a000a000a000a00115151515151515162a222a222a222a24444444444444444
  | 3 => 0xaaa0aaa0a0a0a0a15541554111011102aa82aa8000000005544554455445544aa88aa88a080a0815511551111111112aa22aa2000000005505550555055505aa0aaa0aaa00aa015401540154015402a802a80220022005500550000000000a8a8a8a8a8a8a8a95151515150015002a2a2a2a222222225454544454544444
  | 4 => 0xaaaaa000aaaaa0015555400000000002aaaa2222aaaa2225555005555550055aaaa00aaaaaa00015554011155540112aaa80002aaaaaaad555000055550000aaa8aaa8aaa8aaa95551555155115512aaa2aaa282828285554555444444444aaa8aaa8000000015541554155415542aa82aa82aa02aa05550555055005500
  | 5 => 0xaaaaaaaaaa00aa015555555541414142aaaaaaaa82028205555555550005000aaaaaaaa888888895555555414141416aaaaaaa80028002d555555500000000aaaaaaa0aaaaa0a15555551155555512aaaaaa22aaaa2225555550055555500aaaaaa00aaaa00015555511155555112aaaaa22222222225555500055555555
  | 6 => 0x15555555555554002aaaaaaaaaaa80005555555555505550
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x838fa0200004410b41e03776ea0085edffffe98a4047efddeeb5bfffe68a5fff684fe00000010588a4101fff60004f7b938fa0080044c14948a03776e60805ed000fa0000000010800001776600005696e7fe006240f27bca41f7fffe1e14fff6a4fe00000050588a4103fffe0004fff0000200000000108000006600000044948400000000104008410080000004810220fe00000040188200037ffe00007ef6e7fe0020007279ca4153fffe0804fff48400002000324108410080000804810263fe0000004038c200537ffe00007efffffc98a4047eed5eeb5b99fe68a5bb6fff0498a4047eed5eeb5a889868a5a966a4fc00000050480a410399fe0004bb6
  | 1 => 0xa7bfe2a101245b8f61eff7ffea21b7efebcfe0200005458be5f03fffea00cfff684fe00000010588a4101fff60004f7b6840600000010588a4100ee900004e5b484020000001050884100e6000004c59000020000000010800000660000004496840400000010480a410088900004a126840400000010480a410088900004a12938fa06818d4c14b59e03776fe1885ed9380206818d4c14b59e026609e1884cd1000206818d0814a194006601c188449000020601890010a11400660181084499380006818d4c04359e020009e1880841000006818d08042194000001c1880009380006818d4c04359e020009e1880841000004818d080401800000014180000
  | 2 => 0x5c701fdffffbbe749e1fc80015ff781097b03ffffffefb7f5befe6609fffb4cd1000167dbff89062194a40001d7da000838fb675bfbc512b51ea7776fb75a5ed97b01ffffffefa775befe0009fffb08495b01ffffffafa775befc0001fffb00004301ff7ffba3a36134fc00019f7b00010001f7ffffab0721b4a40001dffa00000001675bfb81022114a40001975a00091801ffdfff8d8635beac0001f7fb00014301fdffffaba741a0fc00015ff3000043fbf97e72a3b3c020fd77661e7356904301f97e72a3a34020fc00001e73000784ffd5efedba5f8be101fff75de4f7b78405d5efedba4f0be10088915de4a1258401d5efedba4709e10080015de4810
  | 3 => 0x97b01ffffffefa775befe0009fffb08458401f7ffffbb4729f5a48001dffe81000001675bfb81022114a40001975a0007c705fdffffbbef4be1fc88915ff7a1214301fdffffaba741a0fc00015ff300058401f5ffffbb4709e1a480015ff681000001655bfb81020100a4000117520006c7fff97e72b3fbca61fdfff61e77f7b6c707f97e72b3fbca61fcee901e77e5b6c705f97e72b3eb4a61fc88901e77a1248401f17e72b3430861a480001e7681000001615a7281020000a400001652000dff01ffffffffe77dfffe8009ffff8944c701ff7ffbb3e36975fc80019f7f81058401f7ffffbb4729f5a48001dffe810d9c01ffffffbfc73dffac8001ffff810
  | 4 => 0x95b01ffffffafa775befc0001fffb00000001675bfb81022114a40001975a000d9c01ffffffbfc73dff088001fdef810938fbff9dbf4d94b5be0b776fe1eb5ed91803ff9dbf0d94b5be086601e1eb44991801ff9dbf0d8435be080001e1eb000ffffdffbdbf7fed7fff5b99ffe9efbb691801ff9dbf0d8435be080001e1eb000fff05ffffffffef7ffffe8899ffffa967c705ffffffbbef6bf5fc8891dfffa1297b01ffffffefa775befe0009fffb08458401f7ffffbb4729f5a48001dffe81000001675bfb81022114a40001975a000fff05ffffffffef7ffffe8899ffffa967c705ffffffbbef6bf5fc8891dfffa126c705ff7ffbb3eb6b75fc88919f7fa12
  | 5 => 0x6c707ff7ffbb3fbeb75fcee919f7fe5b97b03ffffffefb7f5befe6609fffb4cd14303ffffffabb7e1b4fc6601dffb44904303ff7ffba3b3e134fc66019f7b44958403f7ffffbb57a9f5a4e601dffec59684ff675bfb915aab55a5fff7975ef7b000fb675bfb8112a114a57767975a56900003675bfb8112a114a46601975a44997b01ffffffefa775befe0009fffb084fdf05ffffffbfef7ffffc8891ffffa12d9c01ffffffbfc73dffac8001ffff810fdf05ffffffbfef7ffffc8891ffffa1291801ffdfff8d8635beac0001f7fb000ddf01ffffffbfe77dfffc8001ffff81058401f7ffffbb4729f5a48001dffe810ffffdffffffffef7fffff99ffffffbb6
  | 6 => 0x95b03ffffffafb7f5befc6601fffb44991803ffdfff8d96b5beac6601f7fb449fff07fffffffffffffffeee99ffffedf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x200002a031c4400c600001004a018588a2488beecafc4ddbacb525172e9a5b6ca2488aaacafc4ddba83425152a1a5b68a04083eec8dc45cb249125122e98416ca04082aac8dc45cb201025102a1841680d13055f351ba784458372b2d5e1c4f70d13055f351ba784458372b2d5e1c4f70d130411351ba604410252b0d16184d30d13055e001aa580058362b295c04074000000013501020440001000402184830912054e3118a58445832032d581c4e40912054e0018a580058320329580406400000000310000044000000040018480020809ee4a640999acb52007268a5b2402080944022008108ca5000704821a040000014e000001800481200204804024
  | 1 => 0x62a41aa135e5420ce06c914c4a21b78bf6edfabbffff5ffffa7cffdd6a7ffffbf6edfabbceff5ffbba7cffdd2a7e7b7bf6edfa1186bb5e729a6cdfdd08763a5bf4edf21bce9b5ff31a58ffd9287e687bf4e5f211849b56621248dfd80874205bd6edf81bce3b1ff39a7cfedd207e7a7356ad781106231a309a6cdacd00663a13a95287eef9dce5cf65932532ff99c5eca9528744b198e44645830532dd9184cca952874ef998e5c745932532fd99c4eca9528600b198e44641020530d91184c88952854ef918a5c745932432f599c4e48952854ef918a5c745932432f599c4e4091205443100a00445830022d58184848952854ec818a5c305932432b5984064
  | 2 => 0x9d5be55eca1abdf31f936eb3b5de4874a9528744b198e44645830532dd9184cc8952854ef918a5c745932432f599c4e4291206a031c4e00c61020120db018588091205443100a00445830022d5818484091204003100a00441020020d1018480091204003100a00441020020d1018480091205443100a00445830022d5818484091204003100a00441020020d101848000000000000000000000000000000000091205440000a0000583002295800004a04082aac8dc45cb201025102a18416800000000000000000000000000000000ffffffffcefffffbbfffffffbffe7b7fdffffd5fce3bbff39ffffeffb5fe7a779d5be55eca1abdf31f936eb3b5de4874
  | 3 => 0x5db775553503b22457cbdaead5e5a4975dbf75553703ba345fcbdaebd5e7ac975db774113503b224534adae8d165a493dffffd5fce3bbff39ffffeffb5fe7a77ddf7f555841bb66217cbdefa95f42057ddfff55fce1bbff31fdbfefbb5fe6877ddf7f411841bb662134adef891742053f6edfabbceff5ffbba7cffdd2a7e7b7bf6edfa1186bb5e729a6cdfdd08763a5b56ad781106231a309a6cdacd00663a1354ad701106031a301a48dac90066281354a57011040312201248dac8006420139d5be55efb1abdf75f936eb3f5dfccf49d5be410b31abc765b024eb1d1578cd09d5be55efb1abdf75f936eb3f5dfccf49d5be55eca1abdf31f936eb3b5de4874
  | 4 => 0xf2ecfaa0cae4587bba7c8d4d2a1e3b08f0e4f2008080506212488d4808142008fffffffecafefdfbbfffefffbfde7b7cfbfeffeefbfcfdffffffad7fff9fffecfbfefea0fbfcfc7ffb7e8d7dfb1fbfc8fbfeffeecafcfdfbbfffad7fbf9e7b6cf2ecfbeecae459fbbefdad4f2e9e7b2cf2ecfaa0cae4587bba7c8d4d2a1e3b08dffffd5fff3bbff7dffffefff5fffef7dffffd5fff3bbff7dffffefff5fffef7ddf7f555b51bb66657cbdefad5f5a4d7ddfff55fff1bbff75fdbfefbf5ffecf7ddf7f411b51bb666534adef8d175a4d35fbf7d553723ba34dfefdaefd5e7be975fbf7d553723ba34dfefdaefd5e7be975fbf7c113723ba34db6edaedd167be93
  | 5 => 0xfffffe11b7bbfe76db6edffdd977bedbfdf7f755b59bf66657cbdffaddf5a4dffdf7f755b59bf66657cbdffaddf5a4dffdf7f611b59bf666534adff8d975a4dbfdfff75fff9bfff75fdbfffbfdffecfffffffebbfffffffffb7efffdfb7ffffbfdf7f6bbfddff7ef735afff8fb7de5fbfdf7f611b59bf666534adff8d975a4dbfffffff5ffe7fa7fffffdfefffffbf9fffffffffcefffffbbfffffffbffe7b7fffffffffcefffffbbfffffffbffe7b7ff6edfab1cee75a7bba7cdfcd2a7e3b1bf6edfab1cee75a7bba7cdfcd2a7e3b1bfffffffecafefdfbbfffefffbfde7b7cfdfff75eca9afdf31fdbeffbbdde687cf2ecfbeecae459fbbefdad4f2e9e7b2c
  | 6 => 0xfffffeb1fffffe7ffb7edffdfb7fbfdbfffffeb1fffffe7ffb7edffdfb7fbfdbffffff55b7bbfe76dfefdfffddf7bedf
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x20800000000841c000000420c000000210500000010820000000840c00000042020000002100000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x48828000002441000000122060000008106000000308380000018418000000c20a0000006104000000308180000018404000000c2000000005107000000288280000014410000000a2000000004105
  | 2 => 0x708180000038404000001c200000000d10600000068820000003440c000001a202000000d10000000060800000002841c000001420c000000a10500000050820000002840c000001220e0000009106
  | 3 => 0x2808280000134410000009a200000004c10600000260820000013040c0000098202000004c100000002488280000124410000009020a0000048104000000908280000044414000001c20c000000e104
  | 4 => 0xc2610200006120810000300a40800018022050000c01102000021308000001090408000080e200000040310000000244414000012020a000008d10700000468820000023440c00001182080000051105
  | 5 => 0x14031020000a014810000500440a00028022040001248102800092348100004918408000244d204000122610200009124810000489040a0002448204000120310280009018810000311a408000188c204
  | 6 => 0x1c051020000e024810000700c40800038062000001c029020000e0088100006918408000340620400014469020000a1348100005098408000284920400014069020000a02481400050124080002806205
  | 7 => 0x242490200012120810000901440a0004809205000240490200012018814000900440a000448c20400022261020001113080c0008890408000440620400020051030001002881000070924080003848204
  | 8 => 0x2c4890280016240814000b0a240a00058502050002c2490280016120814000b01240a00054912050002a4810280015140814000a89040a00054062050002805102800140188140009118408000484c200
  | 9 => 0xa80490280051230810002881c4000014406205000a04690200050034810002801440800140092040009a261020004d01881000268044080013002204000922410200049018814002480c4080012402204
  | 10 => 0x1222610080091130800004880c408002440420000120069020009001881000468044080023002204000aa4890280055240814002a82040a001540a205000aa0490280055020814002a12240a001500a205
  | 11 => 0x1a024902000d002881000680124080034006204001a003100000d0014800004a8a040a00254102050012a0310280095014814004a80840a0025402205001282890280094044814004a00c40a002444c204
  | 12 => 0xa890031820500a038c10280500c60800454482050022a0490280115018814008a80a40a0045404205002282490280114028814008a00c40a0035490205001aa24102800d1120810006880c4080034404200
  | 13 => 0xc8a00518286448048c14322401460a18028123050c01403182858d1120c102c48898600160240e3040b0120318205490018c102a4600c608151308c3040a898269820544c028c102a2600c608151200e304
  | 14 => 0x6a0920118226416044c15320102460a99008063054a8980118025402230c11280680c60854344483040d2282498286809048c14340480c60a19450493050c9282898286494018c14322a12260a1914090305
  | 15 => 0x8c82c24982c6414028c16320201460b18154093058c09205182c6049024c16302480c60b18124023058a014069824500a008c11aa28012608d5120063046a8900118235049028c11a824812608d412406304
  | 16 => 0x2b2048a060b58048493058c8a804982c6448028c16322401260b1912002305
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 63 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 99 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 3 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 99 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 99 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 99 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 99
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
  | 4 => 9
  | 5 => 349
  | 6 => 1520
  | 7 => 536
  | 8 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xeebe05c6c2cab224ad5b20d581ecf0fc73a2aa6468f2ae6b688dfb265d88f01403c898e6
  | 5, 0 => 0x31b0d287312d207f30ed9aa02ec2e7882d7779502d11cf8f2d0b636a2d0ad6532c50c43f2c007edf2a7091262a1669dc2a0c749229d62e65289078e8283d258f268200fd2612d51525f062d5238383e320da568e1f5bd47f1ea100c61e3d85861d3bff521d225d921d178bfd1d16b38e1c9d76641a7325ea195000b018fc568b183b067b152e93721520f67a13a93ee11328d6481308fd0412856cdd1244186310c34cdc0fc329f10f50c3050eb06db60e30cf460d9ae2dd0c99170a0af9e7e10ad1c6890a42ea4f09ecf83509e9070a08cf976707d570e4075a7a9f070d7e8705cb8af70564767d049f91dc047330b603f37316037fb8dd01fb885e01c9229c
  | 5, 1 => 0x605071775ef844e75dfa0a4c5ce287be5975c0125821f04057fba67057e4257e576b7b91570cab4a56f283035681596955d155f65520dbb954e25ad054a5633a544848ee53ea0391534a0e5352ddcca252899bda527b12c051e2297e5120c15e505cdf0750151c9f4eef1ea54dc0bc404d71f4474cf144864b33c74a4b12b83c4a70dfc0495575aa482ccf6f46b17d194663c8b345651d224531cf6c4518e76a44b2dd4643cae74442888ccc427f21034272488441d03d16414a981e40f77a2c3fdbd4343e5db3c53e3348253df05f493d8f40c33b0dd74539cef20b3979258a3935d04f3880c14337c1cb883634ff6f35f39733353479a034e4064532770c3f
  | 5, 2 => 0x8d0d73018ce0d6458cbace1f8c90ae348bc589ce8a907da58a87c8938a82d70a8a6829db8a2f63548a2ae96489d25ccd88d23084885100b487e9fac587e7b6be879f82c786bb0cd48586e5378471b1c082dfb41681fbdbdd81d5754981278b758097217e7fe081ac7f7aed6b7e586a257e2103477dda6e9f7dd2dc777c0b10db7b3806c77901279778573abd781fa6f476ddb36474e88843748889bb741f61fd7386fff372cf0f63723bfb257180e616716e8535703c41496fb41b676f6eb6b66d4fce116cb15ebf6b10ed7b6a870e45698d78a9680d33c265a02cf765857fc864bc5982645c39eb644efb83621b778a61eca45561ca302f617f2e4360ebdef3
  | 5, 3 => 0xc6640af8c6330426c5d72075c58ba71cc49a1e4ac3679e57c34d0876c2e1c5d4c1a31f16c127450cc09eaa1ac0941548bf4752b5be85b9d8be69c4cebcb9a216bc07457fbbf09aa1ba068a01b8fa4c25b7c3a586b6cffbabb54f2727b3560290b264e41bb152211fb1292020b0e76f18b0c53e47b0073dabac1fffb2abf6a88daa1f1effa930e904a68f5e6da53e78d9a50f7bc6a01a02aa9f6727b29cee62b99c8983bd9c43dec09bf3b6af9b9671cd9b2892499b09502d99ead10e99cb3256998df1df97bd6efa97b4092f97a2b72597028b4295ca988f9496fc9d942a77579308bcc29297b2b78f4240e98eaa6c298da2068c8d8abcc78d840bc28d264605
  | 5, 4 => 0xedcd63b8ed3ffeb3eb817cbfeb76d7e8eab03149ea947d40e9651003e872ed65e86a2cc6e7b034d1e73abf89e6fa55e7e6deee90e6ac23c6e64d55fce5b2d764e4bf2d89e44cdc32e22a6604e168ea53e0872552e0599904dfce4a27df4ab69adeef2296dddcf638ddba30cddc1f6ecbdb894b32daf6d8f5dace66deda219eddda0f3190d920366ad87461f3d7ca0598d7104c4ad6b8ee5ad5c71373d557f071d485df7dd452f4b5d308077ed2c75d89d2a86bf7d176645fd1368333d046dcfcd03ba315d02410bacfe2dbbacf0c32b9ce91cf21cdd987b9cd79c6f2cc567c76cc2a405fcbfb9d0cca3e9d7ec85d54a0c823a7e2c7e5970cc7a2db01c6c66866
  | 5, 5 => 0xff92ee56fe386e72fdf2feb2fddc0404fb6ebe0efb2b10e0fae4853afa48411ffa19723df9cacb7cf999e8c4f974e5d8f81f5850f626d3e1f59c4fa6f510283bf4f65d9df4b80312f4a9b893f455cecbf3f1dc83f3850ba0f3208368f0287005effe501aef984526ef13e998eec4e9dfedfe1f8b
  | 6, 0 => 0xd270bb80d0c25610d07b4dc0cb652ac0c9e8aea0c99170a0c8c108c0befcb440bdca5560bbdeb010bafa0820b7bc50e0b6cddc10b5e997d0ac8fd830a9a2de409f3cc5a09e0b10209b254dc09a3d86f0974acb70920e14309113e79087d1dac086047ef0832aee50816c9aa07af3813077a356d07715fa307231fcf06de3d7206c5d209064abe9e064369ff0639dc1a0636fc4005ae739b0577b48a056241c805271e1804ef2b3004d582b50488738c043edab104206e24041d3e4b0419fed8040f8ba00402df0803f00f7f0378f85202bccb62026b085b023ae9d202274ca801faf53b0192db44018fa1c0017e03f60171acf30074fd1f0071b204005dde9e
  | 6, 1 => 0x1a46889e1a3d9d9119e6988f19aa5ef6191164481903200418d65f53183c4d711822b9c41820d6631807966f1800ae5017f4878517dfa02517c8301817b936b61794c08516d4ca3316c23c9a16a6373315dd45f5157d4a9c156a48d31518fdab14dabd0514a64cbe14659fce14014c861397d12f137d07531374df9113677a971352fa221328a3df131043e812e2aade12ddc6bb12d962fc12ad22851295a8a611faf235119de6b2117a69301165f8ca114fa8f510efad001094d0c3102fa63b101cc54c0fcf02680f968ca50f369c960f3675db0f3428470efa62fd0eeed6aa0e28f44b0e260ec10de7bff10dd5380c0dcc0be80d63118a0d603d620d448b8c
  | 6, 2 => 0x22ec496a22db36ae22c72bd022bff1fd22850031227bf98622599ba02245b35922129e4b21ebcea721dd80c52185d5b9216cbdb3216007be214c2bb0212e886f21218dda210c512320f8cee720e09dd120b8053b20b2779b2045ccf7203539e0200097081ffe7d3c1f93a6a71f6e52c31e8d512a1e5dafe41e4703021e43a2411e1776901e0ae9661e03f1c71df257191dd9dabb1dca61691dc4e1711db1030a1d9916cd1d8bfcc61d895ef51d742be71d3e9a801d2f14631ca9f0671c67ee0b1c62e90c1c3a9b481c15f4c31be99d561bcd7ad21bc1fa9d1b86b2901b2d707e1b057e591b00afcd1aede2491ae3e9991ae0da9a1aabc73e1a9ae4c11a7efe61
  | 6, 3 => 0x2e53d65f2e31e3d02def83702dee50bd2debba182de8609e2ddad7942dd31ce12dc8603c2dbc655d2dbaea442d8b32a72d817d2c2d7a7f0b2d2095b22cb6c7542c9bcaa02c9035c02c1620272c0413082be828c82be2d4772bd5441f2bc532f62bc0e7852ba8cae02b9149c82b9099ca2abbcce82a8790be29d1acde29843cda2957f7c72912907e290dabdd28fa8eab28d1f70528c2234e28b3edc0289078e8287a5d6228365c65278ef98b2759ec602742a8a02709eb8026e8400426dec9af26750e3425d2e1e925b8a1e7255adc75252dbe6124fe984f24dca81f24c945fe24bc2a26248a8db2247bcc51244abdba240c4c0023b97cfb234c314a230ecf5a
  | 6, 4 => 0x36d8cdbc36cd060436c831cd36bcf4db36ac764f36854018366064f036569626363ea1a23634ff6f363039f2360ae2ca3584a357352b58c735202604350734af34e4064534c5c48634b554323494fb793484217c342c4e793428458134224e44341994bb3411d02533c17dc333a944fb3395265633721f47336b9f6e334657f7333381d432f3395832b221f232af39c532aeb5fb32ac73a532833755323a5de9323528e832117f9c3210f0ae31f2a4993173b69d30d5410e30b94e0230b80ef23090d5f63086dc3c306fb57630529e5a3022fe8a300ad86e3005780d30023e7a2ff6b15d2fe912702fcc69332f5d5ce72f0faa8d2ef0b2372ea484632e8dbe78
  | 6, 5 => 0x40349f503fff155e3ff38d343f6de0e93f2ed2b23f1c20c33f08c7423ee1380b3ee011903e647adb3e4ef0c73dfba2d23ded96913dbb050d3da32a103d8f40c33d8eada03d2ceacd3d1df2bf3cee3b223cd0dfb93cc0757d3caf67193c839e733c2f2c4e3c23b2963bfed31b3be203d93bc96e023bb88b7e3b9b5a913b90409f3b37a77e3b0bd35b3b029a533afb573f3af3a2453aa6ad563a7cbc833a68e2943a10eb7b39cc295339bd507639b0dddd3991686039710a17393a53123901357738e74555389bb611388556123870b458381c1c0338169c0937f7188437dd65dd37c0969b37ac359c37a1d8d937868d63376717e6372806df36faf50636f96483
  | 6, 6 => 0x4aaf11574a82b9ea4a4b93844a04bc6a49cc1cbc49844f91494fcd7c4939d9cb48cae10548ad984f486a8d124869ce5b4865b643482ccf6f4821430a4812c1ad47febe8c47ba7e1847a09cb547210d9046d0f41d46cb554f46c3f182468fb42f463f7de1461c8b61460f38dc45f541c145b99ea145a1aa1d459c72bb4597ce154515090c44eefd0544d68c3944d00fdd44c3eb3844832e7f4452f87d4450fcd6444753a04406a7ed43ff1d2d43f803f443f23ae743934ea74316717442ffa05242b8588042a78b8442999abe4228a8034224afd74211be7641e0569d41a9607c4199e8ef41983163417d01fd41782dc6414a981e40d54fd84073b151405facf7
  | 6, 7 => 0x55cc907955c76c0e55b6a8c755a2865c559ea9bd559d74af55482c785531eb32551a372354ff7b3654e95eef54b56fd154ad4c6d546b649e54520580542d0d7e53ffa31553cbc42653c6daf553b3bf635340f9425337819353079ab852adc3c7525236565202bd045171034f5159c91850790f265075a45850518ed15049f760503bb83e4fd4a9d74f97a7cb4f56d4db4f5259324efda9b34eef1ea54e8b92964e7949704e7435624e40daea4e273e574e021f264df762374db1f9424dacbfe74dab20c84cd359394c89cfa04c49e4e84c285da34c26488a4bdbbb414bd84eaf4bd7ceac4bcd11bd4bb9f4bf4b98e6564b86bb114b1c1fc74b06acce4aed78b6
  | 6, 8 => 0x5e8fcdf15e7826bb5e1246ad5dfddcce5dd73ddd5dbcc3dd5db5e3055d7b96e85d4da9325d078aaa5cf26ea15ce287be5ccf10b75cc4c60c5cac7b355caab3fa5ca2303a5c8edfaf5c536f185c4bbda05c376c0e5c1e8db95bf2c7a35bf046185baced635b8951055b5ef81c5b5cc27a5b41b9455b1ab5285af228e25aeeb3635ad7736e5a866d6d5a7ba6915a4a1b175a204455599475c7590e81e058fc3ece58f064ae58d9169658ceb9ab588b0df7587dca215879016a5863ff83583577ed58348d44582b078f5821cf975810a0ca57f1bc8857dbdb0d57cd958d57ccd6d6578f1db857758ce3570b4f6456f97eb956d2727a568bb73a5669f0b8562a26dc
  | 6, 9 => 0x6c122fda6be28f5c6bb439126a90c1b56a7b206d6a6c73d46a5c62ab6a4ff6426a2c697569e7df6069dbf29569abc6696943492b693fc9ea69392cdd68da9bce68a7ed976843249b68431a2a6831c22667f9de9067e8fc0c67ad30e967a26a9a6787a0be67363b0266f66ed666a04211668b42b666812031666d00626666dc74662b986d6624993565f8fddd65eb53236519b14264ebb02c64beee39647a1d17644b227064374f0a641054e863f6c8726382cfdc637ce0c36358dad962c09cc362af185d62a401bd628de5766230aed862164f6d620f56246202459d61f9b5fe61ca302f616ad6cd608840cf601d232e5fa50e525f32b75e5edc5ff45e934d32
  | 6, 10 => 0x785006a07835483c77c4ec7377c2e4b3777fd796775677bf773811aa7716e0c77705731576d1c53b7664350b76523c3576504cc476034a8c75f30ec375d3824175bc92c175b556c8759a9bf97551b7707547b827752c2745751c6fcd74fff23b74fe298b74cf542b7454483f7430eec273c7a54673a28bb8739d4821739192a472b4911872a503b1725d2ce2720e8b3271dfbc76719696317169db4b715e9e597139adce712ddedf71212e7670fee61a70ab744370a982ef704625f36fd725a26fc91b3a6fc7bc226e9323da6e7163806e65f4b96dfa3c5a6dcfc16e6db08c356d5a9a1b6d54d1cb6d511bed6cc196ab6cac0f1d6c8815b16c86b3256c1409c9
  | 6, 11 => 0x81f1cdae81c0355d81bcb3dc8195c5328191fcab8136192b80ac3c668090e75a8090ad8580852de38077e1a580735d2b800e7cbe800c0d2b800b184a8001b3698000ff177ff7b4207ff1eee27fbeb9187fb4c95f7f781ecf7f6299947f3b1cb87e61fadb7e2aea1c7e2a07f37e2103477de0c7d07ddc02537d991ba47d83cf627d6238ab7d1d29e97d02fd497cbe872b7cb7da467ca614e67c4be56d7c20b2237c19d7447bcac5ac7b9439c07b935c217b7447f57b67d66f7b597ee87b3e03167b2a193c7af2d96f7a5f98b67a5095a47a2fde807a2833e279fafc4079db5dcf79c09e62798ae5bf797a2a4579215f79791874407916c8df78ea5ebf78a651a6
  | 6, 12 => 0x8d8301858d4b863a8d2311768cfb22068ce6d7dd8ccba61f8c83f8ac8c3d87d18c12accd8ba3fe4b8b9126ce8b7cdfbf8b4597c98b32a04a8b31006c8af8c0fc8af1db7b8ac573aa8abc87638aba29fa8a8ce7e289e7fe15895e04bb8959bcc08921c9d88919f91d8906aff288f1c89288da588588931a6c888467f4884d673a87683816873aa9388718313f870b0c5686e09c93869b1a258670c2b4864cbccf861c1907861a396d85c73d8685b803b28578395784de9fd184d0768784cda9a484a41f1a8482f7898462fab6845b2f7a842a263e836c1f22832452ad830f3d158300029982c9766582836819824b7531822fd38f822b4f91821e251b820ea2ac
  | 6, 13 => 0x96a7a3c29643a50e9637a0f39628c2519628bca6961c57e19604a7999603a4b795f5ecdc95eed08c95eaf00895e99d6095db6e6b95cc150595b86a169577b0e095564c649531419294cba56894aeb17a945e59b79442e2f49402813493fe71d793d9543d93d3a2d693d21a6a93a1c48b9377c982937203e19355ed41930e45b7930507e892fd633392a3faf8928461009233e60a91eaa531916dcb75915bf2a3914a00fb90f8d48d90cce87990c5d7dc905f848690364a40901003d48ff3b6008fe113f68fd0404f8fbe66258f64bbe48f526daa8f3170958f166cc68f1348b98eeb7ab18eb5e6a08e9b87628df030768dbb77488db66e888db093b28d840bc2
  | 6, 14 => 0xa0c7ab8ea0aeddaea0a45c47a099e5e99fd86c919fc48e2a9fc28d019eeadd789ee543c79eb9aac29e9d5b149e7b792b9e6f956f9e2cfb439e21ffda9d859a7d9d654a8c9d5117079d1c90549d1482589cfe8f329ce6c7709ce3e2039ce201f39cd597849cbaf34d9c5a6d279c56b97c9c3377e29bf9fcf49bf58c6f9bf066a79be701279b5782b89b2f6d6e9b01774b9ad8d5db9ac66fc39aa366279a9665479a95a8c59a3476049a1b218f9a0360b199cb3bf599c6162d99846e54994b069099216646991a699d98d726d198a02c6f9833d01597f2f16197e7b4db97a41a79979de812978c849c97702c8d9754666097223dac9718b113971233a696f5f5e2
  | 6, 15 => 0xac401158ac389fffabd82ef8ab97c7faab5d056fab5894eaab261b9eab0e3e9baafeed6eaae77ca8aa88688aaa748a23aa1f1effa9d16a99a9ceb22da9adde7ea9977e7fa92e4470a92b7524a87d5c62a802a716a7f0f797a7c436e6a7a461b3a76cbf13a750ca0fa71edb60a71b783ea6ef8d17a6c60f6aa6324e71a5ecc350a5ecc2e9a5cbf150a5accf70a5a723e6a59251bda5426e99a52f1d80a503cea2a4ec9cd2a4e5cfaca4e31c41a4cb1d88a483a891a458e6d6a403bdbda39960d9a3612f1aa3583023a3475155a304cd06a2fd6e22a2e32719a24c2845a248c500a240d1b5a2070373a1cb766fa1cb55aba188bef9a181dde3a181894aa0fa3f01
  | 6, 16 => 0xb56a0911b4e5d963b4d2a5a3b4bffec5b4b4a6adb487d357b448b408b445222cb427bc99b4247bceb413ef76b3e79809b3c10c55b382be85b369fbc8b33dfb61b338954db2cb9a12b2bb88e9b28a5633b2340b2db2087639b1cb7437b1bdd14fb1a3da30b18c902db146c7bdb0f43fdab0e491c5b0c53e47b0c2758fb0aa99b9b0588846b025c909b0030e90affe8408affcee64afce7564af7024d5af611934af602b7daf33a48aaf0dcb3faed87ccaaebd38daaeb2804bae8628deae805a22ae5c2a56ae4c141aae495cd2ae3f133aae3f02dfae29ab47add29deaad850855ad6b22efad6af158ad35db03acf8c0f9aceb6755acc31790ac6bbb3eac46ea7e
  | 6, 17 => 0xbf790f5abf6ffabebf4075edbf317ddfbf0e57a0bee12440bed6ea03bed477c7becc9a02be85b9d8be46c651be3b8545be1fc57ebe0a6225bdeb8a3ebdca8772bdbf32d1bdac654dbd934d47bd7b960bbd3870f7bd2b61e4bd0895a3bced6d8ebce40726bc0e6d45bbdfb473bbc468fdbbc139c4bba4f380bb94e257bb8f9226bb4a859fbb399c9bbb298edcbb0e3e8dbafad075bade4529bab30a89baabe7b7ba7394f6ba6c38d5ba2f32a0b9f5ec8eb9eb7105b9d9ae84b9bfc0bcb98b764fb97cb57fb97bf6c8b931baa8b8b2c522b88e7d9fb8817721b86a2146b862e4d4b7e8663eb7bfce98b7540012b7076a2eb6012572b5f73dc0b5d61797b5b9fdb1
  | 6, 18 => 0xcb7175c0cb36e27dcb100c80caeee9dccab11daacaa3dce8ca9a2926ca34f1e7ca20aa4dca0de3f7c9f122e9c9e179d8c9c83021c9c4c38fc9a6699fc93498b0c930e0dcc8f321aec8d9ed96c872f5e8c85ee1aac829fb68c7f932c8c7cd29c1c7b2671fc79ddfa7c79a7315c77c1925c74b6eb9c722d713c6d77658c6d617aec6af9d1cc69a0d2fc68fb06cc67d7229c67464f6c666839dc612a84dc5bf74dac5aacc6ec5891970c56ac55bc5132b72c50e010cc499c553c46fbcb5c3be135dc3abbc83c3a3a186c35ccde3c3316ad6c2d5e19dc2b4ab8dc265e6cdc1cecea6c1893b6fc173dfacc167ac32c12e7cb2c061caf6c03eede3c00121b1bf865dcf
  | 6, 19 => 0xd7b26a7ed79c51a5d7457652d71cdacbd70f1a9dd68000c7d5fd15aad5ed4e6cd5e7cea2d5c8c09ed5bb7735d5b92ce2d57d8bc2d4f7c444d49b80c5d499c545d489769ed485a5a8d446f011d3d2c530d390a12fd38edc68d38d5320d344c788d321bd4dd2f6d3c4d2e0127ad2cd73cad2a4a809d27d25bad26519f1d2170171d1877251d12dff0cd1167f96d0f67ca6d0b736bfd0907a0ad087c082d0400030d00b47e1d00aed57cfefb4a5cfce504fcf246f1aced30339ce71601bce5bb87cce39f27ece35d317ce1729f0cd622448cd34ee5fcd1ec863cd193a56ccd018faccb9d76dccb0eb11cc5f1ea4cc4afac7cc470fa1cc257ae2cbf5fd9dcbc44c05
  | 6, 20 => 0xe41400ace3fc8c12e3e8ae23e37ca9a1e3564f9ce3479d24e2f1e4e3e2619e03e25ca6aae2489426e1f5724be1dbe13de1bd9cb0e19b9b5ae18ea52de161af40e1407e5de0f09497e0d7444ee0b36170e0798811e0599904dfeac8fddfdb1ed4df8881bcdf87792adf8163eadf503134df298fd1df262fe6dec91222dea5a8addea2b8d2de66fa38de4030c5dddcf638ddbe502edda6b8acdd672103dd2e4048dd1515eadc7c42d1dc1ca613dbc130ccdba39d50db250ce1dadee381daafa91cdaadcce4da99eaf8da51f257da0547a8da0309a7d9dcbaf8d9d1d6f1d99e1de6d99750c0d980993cd8bd8027d8bcc170d8b49307d8afad2ad8a653a3d7dfa6e0
  | 6, 21 => 0xecca297eec781e65ec6dc420ec5dd860ec562df4ec54b6c0ebe932f5ebd406ffebbea29aeb9007cdeb89e088eb6b4533eb4146abeb243947eb0d24adead69ea0ead5d9fcead2e0b9ea9ac4f6ea6488c7ea2a9cadea28aebaea1149aeea0e3e22e9fc872ce9b2e964e9a0adf2e99a48a0e9744500e937f2aae8be5cbbe858e8b4e853a589e83c6b22e82492e3e817d832e7e3eda8e7a2b0a8e790c126e78262ede7765d78e731399ce718df22e70fa72ae6ddf19ee6722318e66da47fe65ead90e64d55fce64ada2ae6121aa8e5d98c12e5bcf9b7e57b9dc8e56670ace5501d12e51c355de4b543a1e4b3a124e4905defe4707366e46a57c6e46907e2e4349877
  | 6, 22 => 0xf5f202e6f5ad935ef582c2c8f53c4eabf51b7911f4bd65a9f4ac8325f4274b3df40975f4f3d7fb37f36a39a2f34d38eef33e2c50f33de235f3342d07f3304d88f3222921f3187d2af303f61bf2b95817f2180e0ff1e2ab49f1da8a92f1da0b97f1d5801bf1c4a67ef1a2d5f2f1878c57f109dc8df0fad623f0ccb45ef0c4b7bbf093e7ebf0539d12f04e782bf0287005effe501aeffb0012efed1aadef5758bdef332bb4ef206f5fef1f0835eee49470eeb06a0ceea76da2eea04230ee9a3e45ee8c984cee27cbe0ee25bafaee0fddfbedfe1f8bedf95a0eedf56a79edd5cbc1edd0af98edb43102eda33940ed988b4aed3ffeb3ed2bffb1ed19fc25ecf4b7bb
  | 6, 23 => 0xffcc319eff975a82ff30b509fea8ad87fe895456fe6f1931fe197c94fdfd34e7fd9e1124fd962119fd1879c1fcfad6b2fcbaf3b4fc7971e2fc624152fc44c8b7fc3f010bfc0dce55fbc51578fb2b10e0fb15fe8dfafa2682faf31048faa44f26fa0d2703fa0ab18cf9d87793f96a02dff94a3a3ef9287e23f9219bcdf8d74d7bf8d5b6f3f81c5360f7f2c500f7ad1342f7669f25f74144bcf704b2b9f6e7b623f6e2df4bf6d6d39ff6c9e178f67be79df67abcecf672afa5f6125b95f605549d
  | 7, 0 => 0x21db51da214c664420e937f12051a90c204ce38f1f7c0f2b1ee62d651eb9d5f81e20ac6f1dec13431d44b5ab1bd7c32c1bb1da701b5608241b2d707e19b565d919a66dcb1943b97d185a2a2b17b655ee16463ad9163958e91619e36c15e07c8a15ae8ff1156fc0611539161d133c174a12a1467012461eb011c9cc3c118c6b43106662df0fc70db20f9ab6450f0569e00df60a700de22c090d4089fe0d3c54130c99170a0bb0ff430b5e997d0b31d8cc0b12039908579eff0838bf6e080324a10718dce906c15cd706605fe6064f7d6205ae739b059b0b8a05943552041c7f94040787cf03b345850381888d036994cd01dd3755018fa1c0005183e90043396a
  | 7, 1 => 0x3da594033d76e5f83d3394073c04803e3b4d48c63a7cbc833a6b1b713a5fb8e93926cec838fce69d38eb2da8389af75a37f56e2137f3478e3752368f370f05cb36fe234736fc7e4e364db46035eac7a034f5143734ab6a4a3490b0e33484217c345938ed345551e23441efc133f56268333fcb4b3330c951328a33f031c95a623086dc3c2fb477982f6c03422eb68aad2ea484632e5c8bc22e57c6452e1ebf902d5e13cc2d4f1bbe2d0b3c932bcc83902a9c8e8b2a7fdd432a07af1529fd525229e206dc29186e5428b7b11127dd5e9b26cc10b62687bf25267fab5425f45a0a258313ae23bc3a9b22dd9ca422ae17d3227bf986226651e722448be9224219ad
  | 7, 2 => 0x5a447585582b078f581a250b57e336d557e2781e57194678552343ac54a1a601547c4b6f546878095467a6c853dc7c3d528e114552523656523f3cd552013f2e5157cf37509a8c835089a9ff50071d664f6fd5cb4f6c36f74efda9b34eaee8914e0866dc4ce1e6e64ca594904c7fd29a4b4bde274ad47ae34a8681084a7d491049656ec4490f2e31490a70914822e58747fdffd546d2512246c3f1824696c34b463c5ecc45cf3fe94563143145093d4044fabd9644cf512644661717445e367d429731b7422df7a842275fbe41add2ab414a981e40d4c2e94082b7d04031f7c54014b6a64003d4223fe85f393fd77cb53f2ed2b23ea55e613e3c9fad3e288b36
  | 7, 3 => 0x8185187680f700db7f8396a97f573f3c7f28e16c7e7f6fcb7e29b78a7deca0477db42a847d543a757d1800dc7ccd7b8e7cbc990a7cb5547f7bf1981b7b62296b7b4d420b7b35d1fe7878e1b377aaa1ac776ab97b76e7eac776bb935a767de5ce76504cc47589c4fe754bf8cc7351a58f731bbd6f72b13d5d728c1fc37284e5f0725c7890719696317139adce6f0a97d76e9142d06de239ec6db4f8616d4e52e86cd278686b77f6f66a90c1b56a0ad5e069ab8c82696f52e968e5567067f615726787a0be677ee24866acff766546c2d965007d2a6304fc68616ad6cd5ea56f395e948cb55decdf255d844b105cb7dc245c4358d95b9ef24d5a72549f5a555809
  | 7, 4 => 0x9a47addd99ffdb2c99f2e1fe99c4380c99ac4388988dc7ea98620f5398029d5f97a135e5979de8129774de7896f7d6d196dfc12d96cb22e996c7b56e961c57e195ba35b495aa51e395a2cace9578a35a9560467f9426efe893dd575c93bdb5d993787a54928f593e9196cede916e546f916a77719141f5f091288c2a90f8d48d90cb0ee890096c868f166cc68efe3bb08e9b850a8d943e6f8cfc79258cf1dec08c8fef7d8c8569708c7b4dc38c26b56e8c218fa68be7ff488b32a04a8ac78e4688911e03884a4a058836e7e487e10ff6879923f1876dc0a487271ee186b9d3308659eb508634cdb6862d93e385fd3e0484dfda7984a4a2648337133a81b7988c
  | 7, 5 => 0xb631ee78b4ce3527b48fc164b4047721b3a0afafb28590b6b1e1d748b13225f5b0278771b0128facafb786ceaf93ea70af6a0245ae1cb33dadf05bd0ad39bea2ac1b3a35abd82ef8abd77041ab6e3632ab0e3e9baaca5296a9ad1fc7a962e3a7a91889b5a90a14a1a904a889a85c9eeba8270bc2a67e7151a650ab2da62ee4aba62453c0a544bec8a5170262a4eaa3e3a4e5cfaca3a24136a3612f1aa2c7f440a21ca4bba1bc92ada196db97a1958652a16944b8a09a8cb3a02e17639fd82e499f91547c9f5840cb9f475e479e703c399e144f3c9d5a66e79d4afa529d20215c9d0f3ed89cf12cd89c0957f79bfd17b49bf2f7f89b95b1459b89bde99a74054a
  | 7, 6 => 0xda7712e5da3f6721d9d1d6f1d88a11b3d86d9421d7c1ea25d736a5c2d6b4cd4bd62b74ecd612b6f2d5f364add5e93bbcd5cacec8d54d5e5cd49b80c5d459facdd4204ce7d4191629d3f3557dd2c4f68cd1f4c782d0c273b1cfbca813cf600c8fce870163ce4f93c6cd81564cccb0eb11ccad6bd0cbf33e0ecb100c80ca0de3f7c795ad98c738785bc6b0cfe5c6847878c62e3ea9c5ea55e1c528ed43c4e163c0c4193c32c312b038c1a4b069c17fe893c12a65c3c009f809be623699bdd4d419bdab1f0abc7c23c6bc3c5b91b9f95920b9f5ec8eb9d7929eb9475bf0b9244aadb90b1695b904bdddb81aee53b7989143b6e1c6c4b6d6810ab6cb362eb6ae9b28
  | 7, 7 => 0xf6119cdef5a862cff525abbbf4aca09bf490117bf3cd266cf36f1f65f33de235f2fbb2b0f2cf5b43f22af4d0f19c03f3f0da5903eff19a92ef7eeb65eeafdf8deeafd16beea23994eea04230ee9efd09ee8379feed559ffbea4e3e79e9f601d5e9c6e66ce99a8effe98c72b6e84d7c5fe7de3c41e797c824e718df22e707fc9ee66da47fe59d7575e58bc701e55f6f94e5418878e531d6a5e5228cf2e4f63585e3fe4f6be36f554fe3655606e3583137e2d339aae2c25726e18ea52de106bd8ae0f17148e0c13591e02c2911df87792adef91588deccbe1bdec720cedde55a01dd689e26dc91e419dc8f015fdc861626dc5800a5dc1cdc17daaf8c40daa5b390
  | 7, 8 => 0xff679edaff632e55ff35a748fddbd464fda217eafd89ce1bfd38dddbfc0dce55fb3ca939fb1051ccfb08b190fafa2682fab9f06efa4cbc49f939b6ebf8a8b3abf89ee378f7e3568cf7d27408f7892ad9f70f6671f6e4c00af67be79df66b0519
  | 8, 0 => 0xfd6d7d12f438b0ceeffd9163ef945754e96adfead1229a47a21300479c08994090cbb5b289f5610b85d3f3cd8159b5297d2307bf4a8681084a759e842957f7c71a38d8140c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xe83b3a9b2f479badb4d4
  | 5, 0 => 0xa8f006f500035ee20250bd5c48310bd0a220308890fc1005dd2c2032e812060b85db0ef0136006e9573f9e8176b828886c3c0d00a216806daeae133ccf01a6bbf9c4ce110a5c822
  | 5, 1 => 0x7a141e0ff0b141f4af77abd84007d9e854f1542b1de26043c9a0316934506d0542784a4a3cb3d8e090db4958d3100844acf5d87506d33ab3d88f572131ea17792b834dd162b9ceaf
  | 5, 2 => 0x735c2ee52385c103a668b09c486b024040a2386870af0d359ec415d82892bb76359d20d759cd02257b0bc44ce78b4e00811530d9a165d885a4262cb88741766b6004f016b84061d
  | 5, 3 => 0x239f5760d34b099cf73b3481103772184cd349bf412530b18180291d359e60881b54ba2282b553aae6a8c428d07b361cc54360bc5ace3806c5c1d361f9b2295785d0e087bae9da09
  | 5, 4 => 0xb371b6f30185c84760bab8842c111a5c0207c91c5ef00033174d10336c14f55d868ec1a7c2b9a21a613bcd8f16f344621757069e20d0d0742cf271bdd5e036fab8127c78105580d
  | 5, 5 => 0xe0b3d964cf82371e80614ba4363a7a0999ad5790e862760b86a028979a001d02
  | 6, 0 => 0x3488c2abf3c01400030199006ab032d82a2a019b4060301818fe784a028029901adc1261008b42a6e1c32410754fa8410184a1b0141b379e0060a20800fe40190691c93308045e2f
  | 6, 1 => 0xd0909e6d128584c955f9c85e9a4b12cd0383a03c96a017804740216b0006bf0d01cf00b0b2b09e17011a86a1b1c004ee9500af04e090002c1a940f00cd44f0b81c06010b800fa95
  | 6, 2 => 0x4b034346803154362f01124060100ab400ae132f41c5c22a602c1e03025601600925802a0c08c1a0100924c221010bcda01568bcb81f1e8052c680b8e04ca31c0a40e06308047018
  | 6, 3 => 0x36b08dc180a80cf62703868a4c52c0c02a3a270e006bd15001506f3906d7e5f030042a52081b89c5c0b1243485272b40c5f350ecde7501ab82c5c5eafcda093c05caea000020103a
  | 6, 4 => 0x142a0f26f001402a520d00ceac20400c3018030d00c1a638b82275018540c060313806771380c462d0b80c2e5c2901cdc6d481b4a23a4c16c105c1c17c009054179740f3b8550a3a
  | 6, 5 => 0x40382e6f442542c060981896682d018340603148dc063712006065ca44e0771c2ac00150301cbebf379416239019685e6e1c854e4bf37024da702402400703b984ce6f15120040d
  | 6, 6 => 0xd86c06c14b020da070312c125214b1c06011705434521c05548152f800066d3701812611a1497e0a2d0c040150181c12060a8b936523b9c8ce25040bc421a2e1b8a07a4197c0298
  | 6, 7 => 0x5f994be6f0b868065a610b80e0126aa8dc003b9e040030bab0ce0362054de971680c06aa320185cad30b2d060111948740301948d40401858005f008201c4c0197c1c0138804b80d
  | 6, 8 => 0x6a4c302d37129841e33aac1a07030093c010b1c82c3a4cab8040e378b4362a550795c03009780461013081003118049a9e39054f02e149742a6a2bab05c6e0181128c10306c3601
  | 6, 9 => 0x18081c86030284c900400d32030d868f60800800fe6b0a984161a4786872ca0217ceabe3a0bc027a37ae8f6040180cd63a4f1a4fe6d030bc4c0101000000000890f607268dcea0e
  | 6, 10 => 0x50583c062e084beab0302436286181d84c2031a8465c480982e9130880907b149e002004c094300d242281abe31024341504170021b6103530905589c00073d82008bf009704278
  | 6, 11 => 0x340c00618548555a2e2900482011680c065f32a45747b4b80c0c034c2fd3608018d01052019b8061a1680c06ae0d01802970a804bebc019bc02162585c962d25a60169127aec9607
  | 6, 12 => 0x1aacaeac371c810015f2b4460603208b0654d12cde022b020d4984d80ccc5c3180ce26a5683cf070041bc2e5703ae80e3d3da2c0cad0080ce2030c0043c770b80d309b2f95d2cab
  | 6, 13 => 0x100b406580e20c022e0b9bc429a0b14822ab018202a520a9b53266129b4c65f038295648019b49c5f2e008520405b14066e29020746e4c824706f2c0814e9a04004de0a0f008062d
  | 6, 14 => 0x1014040082e038dc0210a704a0c23af42e990a9d40e181d00cbe780b8982c03018601020169dc0c084cb1d90611697c1c0623894042d129d48e170300526004211d7e9301844e400
  | 6, 15 => 0x8bd124b180b4d4862faf0be1b0081ca415379b0329910024365f00894d20a362f046aa3a868ca2500058dcb50a8cd841b16af96e2743824c26f34819260b049c0ce75018540403
  | 6, 16 => 0x58080000a3e1ec9606039a80c01009dc4e6b010344a7d050002ebc171d02cbf0381c8c0900054d4391692c045c2b024c60820998c63804b2004610bab0d82f3a25cc818109d4726f
  | 6, 17 => 0x3905c966a0baf09a6d03a18022d021d442011701c5c1a0ab08b0bf0b821526a130e04c410000c5e0635198da0255024061937860b8b00b184dc25198b49674258245c6f30800da01
  | 6, 18 => 0x1685d18172881800380ab29286d1094c424b34984401f041c9806a00898c026350b9521b12948a21636834105e36afc024b01808bec2350057a9901a788204008197e2f580295261
  | 6, 19 => 0x132fd522858818dc02039bc0e080415d0a03041480c6f3891c0407392541065031b4140828b08349b2f2f8966e0412c2a03118bc5e6d3580c4e2e019e02e7b01b301400179dc0c23
  | 6, 20 => 0x1b04dc490b9b4d85201804a2030a85d685f5582070b003330d4c15c3180ca6489b410ae01054a4084d2fc300b0b8bcb4091a2fc4003558bc5e94038851a151686802981281c1409
  | 6, 21 => 0x180bc7056032a15a9e008244a5e048b8b80656b04da1c3281800012e01c4206269480c034d9580c770b03c5a071300098080b8bd980a03028c8ab4b8e0d8521693c2e6d05804e40a
  | 6, 22 => 0x2f8e0be234d11cbe41079ec0e5d30ac8ac660080cc62f002882e03039b8c2a83205c026f008b4f603448802c000a860061755821040e38808140101b08007212880dc3416b18ea03
  | 6, 23 => 0x3c12cd4025d000fe603d85580030ba94ee151d2cd24070120c5c2e01a64160e0d8a07e6b0b9482a520f0c0a008069485a79038b41403
  | 7, 0 => 0x10c0c031a000500018060060b0902c0218180c01e0b030c00c27018c0060b008000241020f8560b1181c0c1e0281c0207118e00e01008ec001e008c00641000e068120a80c4603
  | 7, 1 => 0x8e03c360080c02300007800180087830271d8540030218ec0206018c0000b038600230018481e180180c82430c0c00c00118603c43180c00c23018600023218d8060b018602430
  | 7, 2 => 0xf05446010f01846030180c3c010200c46360303c68360c00c0201180483c120200018000c0182a3b1804406032187886030108c2a001b0442a1e000100643140f8002b008604618
  | 7, 3 => 0x20c07c2b090602a04030ec6000090a0223e058ac0c03010f8563b0180c8603090f80c2b1d80c0623208ec30301b00c02031d8c000040380c82030302c4838208787c07018008200
  | 7, 4 => 0x3060821e030107a061f00456111a0ac3003180603c411810c003d118d07c06159043c06040d00e231d90c3c1e0c0b46808030d010231d8c0022d1a0d000001f01856180c01c6830
  | 7, 5 => 0x208088603090c03c012080046000901c0e3e058043c00030604630038044e1e1a0080e06038780c4119804063e1a02c8608158785a1e1b0544623208600c111b02002081800c5a06
  | 7, 6 => 0x1e8040e031b0b46808118787601020b402121d8006c03118006c07018487a07030040c070c0047c2b180207603168485a041c00886001d80024070c81c3c230301824061580c3003
  | 7, 7 => 0x1a03c70360307806011f0ac6c0711800683d030d8004303000003b1400086180c01010180188c7c2b2080050000f08c6c07168c000000f09c0c061f0ac46060580c6c3b0589c0623
  | 7, 8 => 0x20000403119042a030380402150003c3c180002030071188c5a30
  | 8, 0 => 0x800020000804020100804020100800020000805
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 6 s ws hint
  | 2 => checkCutEntry dom_137 roots_137 5 s ws hint
  | 3 => checkCutEntry dom_160 roots_160 6 s ws hint
  | 4 => checkCutEntry dom_190 roots_190 8 s ws hint
  | 5 => checkCutEntry dom_191 roots_191 9 s ws hint
  | 6 => checkCutEntry dom_197 roots_197 6 s ws hint
  | 7 => checkCutEntry dom_199 roots_199 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_200 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_137 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_160 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_190 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_191 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_197 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_199 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_200 goalM u ys) : RunD dom_200 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_200 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 96 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
private theorem z6_72 : ∀ i, 72 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 72 = true)
private theorem z6_96 : ∀ i, 96 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 96 = true)
private theorem z6_120 : ∀ i, 120 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 120 = true)
private theorem z6_144 : ∀ i, 144 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 144 = true)
private theorem z6_168 : ∀ i, 168 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 168 = true)
private theorem z6_192 : ∀ i, 192 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 192 = true)
private theorem z6_216 : ∀ i, 216 ≤ i → i < 231 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 216 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 231 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 (range_split z6_72 z6_96))) (range_split (range_split z6_120 z6_144) (range_split z6_168 (range_split z6_192 z6_216))))
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
private theorem z7_48 : ∀ i, 48 ≤ i → i < 72 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 48 = true)
private theorem z7_72 : ∀ i, 72 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 72 = true)
private theorem z7_96 : ∀ i, 96 ≤ i → i < 120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 96 = true)
private theorem z7_120 : ∀ i, 120 ≤ i → i < 121 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 121 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split z7_72 (range_split z7_96 z7_120)))
private theorem z8 : ∀ i, 0 ≤ i → i < 17 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 17 0 = true)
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
def RootG (s : Nat) := ((roots_200.map (· &&& dom_200)).sublists.all
  (rootCheck dom_200 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

theorem noCircuit : Lower dom_200 roots_200 goal_200 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_200

theorem low_200 : Lower dom_200 roots_200 goal_200 10 := S_200.noCircuit

def dom_201 : Nat := 0xffffffffffffffff
def goal_201 : Nat := 0x50505fe050500cc
def roots_201 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_201 : Lower dom_201 roots_201 goal_201 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 16, 17)] (by decide +kernel) (by decide +kernel) low_200

def target (x : Fin 6 → Bool) : Bool := (361701933637238988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [13, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_201.testBit r.val = true →
    roots_201.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_201.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_201, Avail mask256 roots_201 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_201 hfan 0 roots_201 roots_201 rfl hsup0
  set out := (execN C.gates roots_201).getD C.output 0
  have hout : out &&& dom_201 = goal_201 &&& dom_201 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_201.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_201 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_201 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_201).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_201)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_201).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_201 &&& mask256 = dom_201 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_201 = goal_201 &&& dom_201 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_201, hd63, hout]
  have hncT : ¬ IsConst dom_201 goal_201 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_201 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_201 roots_201 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_201, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_201 roots_201 0 roots_201 from rfl) hwsD
  have hL := low_201 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126514__k11_aux

theorem PEqualNP.Outside.V_meta_126514__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361701933637238988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361701933637238988 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126514__k11_aux.upper, PEqualNP.Outside.V_meta_126514__k11_aux.lower⟩
