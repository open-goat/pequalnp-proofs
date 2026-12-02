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
namespace PEqualNP.Outside.V_meta_126544__k11_aux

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

def dom_58 : Nat := 0x50500000505
def goal_58 : Nat := 0x10000000101
def roots_58 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_58
def pairsG : List (Nat × Nat) := [(32, 40), (2, 0), (32, 0), (10, 8), (42, 40), (32, 8), (10, 40), (2, 8), (34, 40), (34, 0), (10, 0), (42, 8), (2, 40), (34, 8), (42, 0)]
def r1sG : List Nat := [0x20, 0x2, 0x20, 0xa, 0x2a, 0x20, 0xa, 0x2, 0x22, 0x22, 0xa, 0x2a, 0x2, 0x22, 0x2a]
def r2sG : List Nat := [0x28, 0x0, 0x0, 0x8, 0x28, 0x8, 0x28, 0x8, 0x28, 0x0, 0x0, 0x8, 0x28, 0x8, 0x0]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x20202000000, 0xa0a0a000000, 0x202020000000]
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47202343
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141400000002800000028040400000404
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1acd662c7fda
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4545cfc8000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 43 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_58.map (· &&& dom_58)).sublists.all
  (rootCheck dom_58 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_58 roots_58 goal_58 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 4 := S_58.noCircuit

def dom_64 : Nat := 0x505000005050000
def goal_64 : Nat := 0x100000001010000
def roots_64 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_64
def pairsG : List (Nat × Nat) := [(48, 56), (48, 16), (26, 24), (58, 56), (18, 16), (26, 56), (18, 24), (50, 56), (48, 24), (58, 24), (50, 16), (26, 16), (18, 56), (50, 24), (58, 16)]
def r1sG : List Nat := [0x30, 0x30, 0x1a, 0x3a, 0x12, 0x1a, 0x12, 0x32, 0x30, 0x3a, 0x32, 0x1a, 0x12, 0x32, 0x3a]
def r2sG : List Nat := [0x38, 0x10, 0x18, 0x38, 0x10, 0x38, 0x18, 0x38, 0x18, 0x18, 0x10, 0x10, 0x38, 0x18, 0x10]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x121212101010, 0x1a1a1a101010, 0x303030101010]
def goalM : Nat := goal_64 &&& dom_64
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4b71b3c5
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x141400000000000280000002800000404000004040000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x19e2e5167efc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x42a59f68000
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_64 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_64 goalM u ys) : RunD dom_64 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_64 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_64.map (· &&& dom_64)).sublists.all
  (rootCheck dom_64 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_64 roots_64 goal_64 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_64

theorem low_64 : Lower dom_64 roots_64 goal_64 4 := S_64.noCircuit

def dom_68 : Nat := 0x505050505050505
def goal_68 : Nat := 0x100010001010101
def roots_68 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_68
def pairsG : List (Nat × Nat) := [(32, 40), (48, 56), (2, 0), (48, 16), (26, 24), (58, 56), (18, 16), (32, 0), (10, 8), (42, 40), (32, 56), (32, 8), (48, 40), (26, 56), (10, 24), (42, 56), (32, 16), (18, 24), (50, 56), (48, 24), (2, 16), (10, 40), (2, 8), (34, 40), (34, 0), (18, 0), (10, 0), (58, 24), (50, 16), (26, 16), (48, 0), (42, 8), (26, 8), (58, 40), (10, 56), (18, 56), (2, 24), (34, 56), (32, 24), (2, 40), (48, 8), (42, 24), (50, 24), (34, 16), (10, 16), (26, 40), (34, 8), (18, 8), (50, 40), (50, 0), (42, 0), (26, 0), (58, 16), (58, 8), (2, 56), (34, 24), (18, 40), (42, 16), (50, 8), (58, 0)]
def r1sG : List Nat := [0x20, 0x30, 0x2, 0x30, 0x1a, 0x3a, 0x12, 0x20, 0xa, 0x2a, 0x20, 0x20, 0x30, 0x1a, 0xa, 0x2a, 0x20, 0x12, 0x32, 0x30, 0x2, 0xa, 0x2, 0x22, 0x22, 0x12, 0xa, 0x3a, 0x32, 0x1a, 0x30, 0x2a, 0x1a, 0x3a, 0xa, 0x12, 0x2, 0x22, 0x20, 0x2, 0x30, 0x2a, 0x32, 0x22, 0xa, 0x1a, 0x22, 0x12, 0x32, 0x32, 0x2a, 0x1a, 0x3a, 0x3a, 0x2, 0x22, 0x12, 0x2a, 0x32, 0x3a]
def r2sG : List Nat := [0x28, 0x38, 0x0, 0x10, 0x18, 0x38, 0x10, 0x0, 0x8, 0x28, 0x38, 0x8, 0x28, 0x38, 0x18, 0x38, 0x10, 0x18, 0x38, 0x18, 0x10, 0x28, 0x8, 0x28, 0x0, 0x0, 0x0, 0x18, 0x10, 0x10, 0x0, 0x8, 0x8, 0x28, 0x38, 0x38, 0x18, 0x38, 0x18, 0x28, 0x8, 0x18, 0x18, 0x10, 0x10, 0x28, 0x8, 0x8, 0x28, 0x0, 0x0, 0x0, 0x10, 0x8, 0x38, 0x18, 0x28, 0x10, 0x8, 0x0]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x20202000000, 0xa0a0a000000, 0x121212000000]
def goalM : Nat := goal_68 &&& dom_68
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
def wireAt (i : Nat) := fld (WB (i / 16)) 59 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x944a8e22
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 2 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 1 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_68 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_68 goalM u ys) : RunD dom_68 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_68 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_68.map (· &&& dom_68)).sublists.all
  (rootCheck dom_68 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_68 roots_68 goal_68 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_68

theorem low_68 : Lower dom_68 roots_68 goal_68 4 := S_68.noCircuit

def dom_147 : Nat := 0x2000200020002
def goal_147 : Nat := 0x2000000000002
def roots_147 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_147
def pairsG : List (Nat × Nat) := [(33, 49), (17, 49), (17, 1), (33, 1)]
def r1sG : List Nat := [0x21, 0x11, 0x11, 0x21]
def r2sG : List Nat := [0x31, 0x31, 0x1, 0x1]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x111111010101, 0x212121010101]
def goalM : Nat := goal_147 &&& dom_147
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_147 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_147 == dom_147) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_147 goalM u ys) : RunD dom_147 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_147 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_147.map (· &&& dom_147)).sublists.all
  (rootCheck dom_147 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_147 roots_147 goal_147 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_147

theorem low_147 : Lower dom_147 roots_147 goal_147 4 := S_147.noCircuit

def dom_148 : Nat := 0x202020202020202
def goal_148 : Nat := 0x202020002000202
def roots_148 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_148 : Lower dom_148 roots_148 goal_148 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x200020002000200, 17, 25)] (by decide +kernel) (by decide +kernel) low_147

def dom_186 : Nat := 0x8000800080008
def goal_186 : Nat := 0x8000000000008
def roots_186 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_186
def pairsG : List (Nat × Nat) := [(19, 51), (35, 51), (35, 3), (19, 3)]
def r1sG : List Nat := [0x13, 0x23, 0x23, 0x13]
def r2sG : List Nat := [0x33, 0x33, 0x3, 0x3]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x131313030303, 0x232323030303]
def goalM : Nat := goal_186 &&& dom_186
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_186 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_186 == dom_186) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_186 goalM u ys) : RunD dom_186 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_186 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_186.map (· &&& dom_186)).sublists.all
  (rootCheck dom_186 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_186 roots_186 goal_186 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_186

theorem low_186 : Lower dom_186 roots_186 goal_186 4 := S_186.noCircuit

def dom_191 : Nat := 0x800080008000800
def goal_191 : Nat := 0x800000000000800
def roots_191 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_191
def pairsG : List (Nat × Nat) := [(43, 59), (27, 59), (27, 11), (43, 11)]
def r1sG : List Nat := [0x2b, 0x1b, 0x1b, 0x2b]
def r2sG : List Nat := [0x3b, 0x3b, 0xb, 0xb]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x1b1b1b0b0b0b, 0x2b2b2b0b0b0b]
def goalM : Nat := goal_191 &&& dom_191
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
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_191 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_191 == dom_191) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_191 goalM u ys) : RunD dom_191 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_191 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_191.map (· &&& dom_191)).sublists.all
  (rootCheck dom_191 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_191 roots_191 goal_191 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_191

theorem low_191 : Lower dom_191 roots_191 goal_191 4 := S_191.noCircuit

def dom_195 : Nat := 0x808080808080808
def goal_195 : Nat := 0x808000000000808
def roots_195 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_195
def pairsG : List (Nat × Nat) := [(19, 51), (43, 59), (27, 59), (35, 51), (27, 11), (43, 11), (35, 3), (19, 3), (35, 59), (19, 59), (27, 51), (19, 11), (35, 11), (43, 51), (43, 3), (27, 3)]
def r1sG : List Nat := [0x13, 0x2b, 0x1b, 0x23, 0x1b, 0x2b, 0x23, 0x13, 0x23, 0x13, 0x1b, 0x13, 0x23, 0x2b, 0x2b, 0x1b]
def r2sG : List Nat := [0x33, 0x3b, 0x3b, 0x33, 0xb, 0xb, 0x3, 0x3, 0x3b, 0x3b, 0x33, 0xb, 0xb, 0x33, 0x3, 0x3]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x131313030303, 0x1b1b1b030303, 0x232323030303]
def goalM : Nat := goal_195 &&& dom_195
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf2ac1239
  | 3, 0 => 0xcf5fbba13f174d6e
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
  | 0 => 0x808080800000000808000008080000000080800000808000000008080808
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x716a8e95716a8e95
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x270f270fd8f0d8f0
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
  | 2, 0 => 0xd66e9c66
  | 3, 0 => 0xd66e9c669edf8e44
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
  | 0 => checkCutEntry dom_186 roots_186 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_195 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_186 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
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

def dom_223 : Nat := 0xa0a0a0a0a0a0a0a
def goal_223 : Nat := 0xa0a020002000a0a
def roots_223 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_223 : Lower dom_223 roots_223 goal_223 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 25, 27)] (by decide +kernel) (by decide +kernel) low_148

def dom_228 : Nat := 0xa000a000a000a
def goal_228 : Nat := 0xa00000000000a
def roots_228 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_228
def pairsG : List (Nat × Nat) := [(19, 51), (33, 49), (35, 51), (17, 49), (17, 1), (35, 3), (33, 1), (19, 3), (17, 51), (33, 51), (33, 3), (17, 3), (19, 49), (35, 49), (35, 1), (19, 1)]
def r1sG : List Nat := [0x13, 0x21, 0x23, 0x11, 0x11, 0x23, 0x21, 0x13, 0x11, 0x21, 0x21, 0x11, 0x13, 0x23, 0x23, 0x13]
def r2sG : List Nat := [0x33, 0x31, 0x33, 0x31, 0x1, 0x3, 0x1, 0x3, 0x33, 0x33, 0x3, 0x3, 0x31, 0x31, 0x1, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x111111010101, 0x131313010101, 0x212121010101]
def goalM : Nat := goal_228 &&& dom_228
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
  | 0 => checkCutEntry dom_147 roots_147 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_228 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_147 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_228 == dom_228) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_228 goalM u ys) : RunD dom_228 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_228 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_228.map (· &&& dom_228)).sublists.all
  (rootCheck dom_228 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_228 roots_228 goal_228 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_228

theorem low_228 : Lower dom_228 roots_228 goal_228 4 := S_228.noCircuit

def dom_230 : Nat := 0xa000a000a000a00
def goal_230 : Nat := 0xa00020002000a00
def roots_230 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_230 : Lower dom_230 roots_230 goal_230 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x800080008000800, 25, 27)] (by decide +kernel) (by decide +kernel) low_191

def dom_245 : Nat := 0xa0a00000a0a
def goal_245 : Nat := 0x20000000a0a
def roots_245 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_245
def pairsG : List (Nat × Nat) := [(33, 41), (43, 41), (43, 11), (35, 3), (33, 1), (35, 41), (35, 11), (33, 3), (33, 9), (35, 1), (43, 9), (43, 3), (33, 11), (35, 9), (43, 1)]
def r1sG : List Nat := [0x21, 0x2b, 0x2b, 0x23, 0x21, 0x23, 0x23, 0x21, 0x21, 0x23, 0x2b, 0x2b, 0x21, 0x23, 0x2b]
def r2sG : List Nat := [0x29, 0x29, 0xb, 0x3, 0x1, 0x29, 0xb, 0x3, 0x9, 0x1, 0x9, 0x3, 0xb, 0x9, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x212121010101, 0x232323010101, 0x2b2b2b010101]
def goalM : Nat := goal_245 &&& dom_245
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x46f86fb7
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a00000000a0000000a0080800000808
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fffe6036e6e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x8dab398cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_245 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_245 goalM u ys) : RunD dom_245 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_245 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_245.map (· &&& dom_245)).sublists.all
  (rootCheck dom_245 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_245 roots_245 goal_245 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_245

theorem low_245 : Lower dom_245 roots_245 goal_245 4 := S_245.noCircuit

def dom_253 : Nat := 0xa0a0a0a
def goal_253 : Nat := 0x2000a0a
def roots_253 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_253
def pairsG : List (Nat × Nat) := [(17, 25), (17, 1), (27, 11), (27, 25), (19, 3), (17, 9), (19, 11), (17, 3), (19, 25), (27, 9), (19, 1), (27, 3), (17, 11), (19, 9), (27, 1)]
def r1sG : List Nat := [0x11, 0x11, 0x1b, 0x1b, 0x13, 0x11, 0x13, 0x11, 0x13, 0x1b, 0x13, 0x1b, 0x11, 0x13, 0x1b]
def r2sG : List Nat := [0x19, 0x1, 0xb, 0x19, 0x3, 0x9, 0xb, 0x3, 0x19, 0x9, 0x1, 0x3, 0xb, 0x9, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x111111010101, 0x131313010101, 0x1b1b1b010101]
def goalM : Nat := goal_253 &&& dom_253
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb18eb449
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0000a000a008080808
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1fffe5066f5c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4259b698d4
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_253 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_253 goalM u ys) : RunD dom_253 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_253 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_253.map (· &&& dom_253)).sublists.all
  (rootCheck dom_253 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_253 roots_253 goal_253 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_253

theorem low_253 : Lower dom_253 roots_253 goal_253 4 := S_253.noCircuit

def dom_257 : Nat := 0xa0a0a0a0a0a0a0a
def goal_257 : Nat := 0xa0a020002000a0a
def roots_257 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_257
def pairsG : List (Nat × Nat) := [(19, 51), (33, 49), (43, 59), (27, 59), (35, 51), (17, 25), (33, 41), (17, 49), (43, 41), (17, 1), (27, 11), (43, 11), (35, 3), (33, 1), (27, 25), (19, 3), (35, 59), (33, 57), (17, 51), (19, 59), (33, 51), (17, 57), (17, 9), (35, 41), (27, 51), (19, 11), (35, 11), (33, 3), (43, 51), (43, 57), (17, 3), (19, 49), (35, 49), (19, 25), (27, 57), (33, 9), (35, 1), (43, 9), (27, 9), (19, 1), (43, 3), (27, 3), (17, 59), (33, 59), (17, 41), (33, 25), (17, 11), (33, 11), (35, 57), (19, 57), (35, 9), (19, 9), (27, 41), (43, 25), (27, 49), (43, 49), (43, 1), (27, 1), (19, 41), (35, 25)]
def r1sG : List Nat := [0x13, 0x21, 0x2b, 0x1b, 0x23, 0x11, 0x21, 0x11, 0x2b, 0x11, 0x1b, 0x2b, 0x23, 0x21, 0x1b, 0x13, 0x23, 0x21, 0x11, 0x13, 0x21, 0x11, 0x11, 0x23, 0x1b, 0x13, 0x23, 0x21, 0x2b, 0x2b, 0x11, 0x13, 0x23, 0x13, 0x1b, 0x21, 0x23, 0x2b, 0x1b, 0x13, 0x2b, 0x1b, 0x11, 0x21, 0x11, 0x21, 0x11, 0x21, 0x23, 0x13, 0x23, 0x13, 0x1b, 0x2b, 0x1b, 0x2b, 0x2b, 0x1b, 0x13, 0x23]
def r2sG : List Nat := [0x33, 0x31, 0x3b, 0x3b, 0x33, 0x19, 0x29, 0x31, 0x29, 0x1, 0xb, 0xb, 0x3, 0x1, 0x19, 0x3, 0x3b, 0x39, 0x33, 0x3b, 0x33, 0x39, 0x9, 0x29, 0x33, 0xb, 0xb, 0x3, 0x33, 0x39, 0x3, 0x31, 0x31, 0x19, 0x39, 0x9, 0x1, 0x9, 0x9, 0x1, 0x3, 0x3, 0x3b, 0x3b, 0x29, 0x19, 0xb, 0xb, 0x39, 0x39, 0x9, 0x9, 0x29, 0x19, 0x31, 0x31, 0x1, 0x1, 0x29, 0x19]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x111111010101, 0x131313010101, 0x1b1b1b010101]
def goalM : Nat := goal_257 &&& dom_257
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbdfbf136
  | 4, 0 => 0xa27446838ba72d6e27cccb7d
  | 5, 0 => 0xc132258264d52c79
  | 6, 0 => 0x2b02ffc9
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | 6 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x883
  | 4, 0 => 0xd5048c841503
  | 5, 0 => 0x68ca7d635
  | 6, 0 => 0xd634
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa0a0a0a0a0a0000a0a0a0a00000000a0a00000a0a0000a000a000a000a008080808080808082000200020002000000a0a00000a0a00000000a0a0a0a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffffffffffff9a5a9393c93395665a56c6c36cc6a93f0036431004d0cfff03f7b789dd1d0000000000000009a5a9393c93395665a56c6c36cc6a9
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcf33c07b1bf41ff4d31c05b1bf01df8e32c07b13f40bfc3ffc6e26eb4d6c000cf005f1d9c1dc3f306e20e2416071cd3f84ec0bf40b2ce3fa4e40fe20
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x14002202000508080028400000c2080006101000308000000018000000a000000400000018000000800000020000000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 3 0 (NN s)
def CN : Nat → Nat
  | 3 => 5
  | 4 => 13
  | 5 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xabfc12a78f8c5ab85d57c39141dd32f03a5e10e2
  | 4, 0 => 0xb8aef73dafb74732a42eeb298de511c479aabf4f4668cd563f348adc3d59e7bc3993692c37eabfa32b02ffc910874d800b0b9ad7
  | 5, 0 => 0xf373f1a7e37b9996b1cd926fa9a61157a364437391ba0a6274dc751e701f82bb5a008c8350c5ef864cda277d4c5f728946124594409e00172b02ffc9184535cf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xb8c19
  | 4, 0 => 0x11437115702a9
  | 5, 0 => 0x4004640450020
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_148 roots_148 5 s ws hint
  | 1 => checkCutEntry dom_195 roots_195 4 s ws hint
  | 2 => checkCutEntry dom_223 roots_223 6 s ws hint
  | 3 => checkCutEntry dom_228 roots_228 4 s ws hint
  | 4 => checkCutEntry dom_230 roots_230 5 s ws hint
  | 5 => checkCutEntry dom_245 roots_245 4 s ws hint
  | 6 => checkCutEntry dom_253 roots_253 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_257 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_148 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_195 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_223 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_245 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_253 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_257 == dom_257) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_257 goalM u ys) : RunD dom_257 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_257 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
def RootG (s : Nat) := ((roots_257.map (· &&& dom_257)).sublists.all
  (rootCheck dom_257 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_257 roots_257 goal_257 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_257

theorem low_257 : Lower dom_257 roots_257 goal_257 7 := S_257.noCircuit

def dom_334 : Nat := 0x303030303030303
def goal_334 : Nat := 0x302030003010303
def roots_334 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_334 : Lower dom_334 roots_334 goal_334 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 16, 17)] (by decide +kernel) (by decide +kernel) low_148

def dom_337 : Nat := 0x3000300030003
def goal_337 : Nat := 0x2000000010003
def roots_337 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_337 : Lower dom_337 roots_337 goal_337 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2000200020002, 16, 17)] (by decide +kernel) (by decide +kernel) low_147

def dom_342 : Nat := 0x3000000030000
def goal_342 : Nat := 0x2000000010000
def roots_342 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffffffff00000000]
namespace S_342
def pairsG : List (Nat × Nat) := [(48, 49), (17, 49), (48, 16), (17, 16)]
def r1sG : List Nat := [0x30, 0x11, 0x30, 0x11]
def r2sG : List Nat := [0x31, 0x31, 0x10, 0x10]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x111111101010, 0x303030101010]
def goalM : Nat := goal_342 &&& dom_342
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf339237ef2a03e152c271d2f
  | 3, 0 => 0xf339237ee0ed30b62c271d2f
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
  | 0 => 0xc0000000000020000000200004000000040000000000030000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_342 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_342 == dom_342) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_342 goalM u ys) : RunD dom_342 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_342 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_342.map (· &&& dom_342)).sublists.all
  (rootCheck dom_342 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_342 roots_342 goal_342 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_342

theorem low_342 : Lower dom_342 roots_342 goal_342 4 := S_342.noCircuit

def dom_350 : Nat := 0x303000003030000
def goal_350 : Nat := 0x302000003010000
def roots_350 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_350 : Lower dom_350 roots_350 goal_350 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300000003000000, 17, 25)] (by decide +kernel) (by decide +kernel) low_342

def dom_405 : Nat := 0xc0c0c0c0c0c0c0c
def goal_405 : Nat := 0x808000000000808
def roots_405 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_405 : Lower dom_405 roots_405 goal_405 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808080808080808, 2, 3)] (by decide +kernel) (by decide +kernel) low_195

def dom_407 : Nat := 0xc000c000c000c
def goal_407 : Nat := 0x8000000000008
def roots_407 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_407 : Lower dom_407 roots_407 goal_407 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8000800080008, 2, 3)] (by decide +kernel) (by decide +kernel) low_186

def dom_415 : Nat := 0xc000c000c000c00
def goal_415 : Nat := 0x800000000000800
def roots_415 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_415 : Lower dom_415 roots_415 goal_415 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x800080008000800, 10, 11)] (by decide +kernel) (by decide +kernel) low_191

def dom_477 : Nat := 0xf000f000f000f
def goal_477 : Nat := 0xa00000001000b
def roots_477 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_477 : Lower dom_477 roots_477 goal_477 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c, 0, 2)] (by decide +kernel) (by decide +kernel) low_337

def dom_482 : Nat := 0xf0000000f
def goal_482 : Nat := 0xb
def roots_482 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_482
def pairsG : List (Nat × Nat) := [(2, 3), (2, 0), (35, 3), (33, 1), (32, 0), (2, 1), (33, 3), (34, 3), (32, 1), (35, 1), (34, 0), (33, 0), (32, 3), (34, 1), (35, 0)]
def r1sG : List Nat := [0x2, 0x2, 0x23, 0x21, 0x20, 0x2, 0x21, 0x22, 0x20, 0x23, 0x22, 0x21, 0x20, 0x22, 0x23]
def r2sG : List Nat := [0x3, 0x0, 0x3, 0x1, 0x0, 0x1, 0x3, 0x3, 0x1, 0x1, 0x0, 0x0, 0x3, 0x1, 0x0]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x20202000000, 0x202020000000, 0x212121000000]
def goalM : Nat := goal_482 &&& dom_482
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0489875
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf00000000c0000000ca0000000a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1ff73353ca4c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x862b3ed
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 36 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_482 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_482 goalM u ys) : RunD dom_482 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_482 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_482.map (· &&& dom_482)).sublists.all
  (rootCheck dom_482 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_482 roots_482 goal_482 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_482

theorem low_482 : Lower dom_482 roots_482 goal_482 4 := S_482.noCircuit

def dom_485 : Nat := 0xf0000000f0000
def goal_485 : Nat := 0xa000000010000
def roots_485 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
theorem low_485 : Lower dom_485 roots_485 goal_485 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0000000c0000, 16, 18)] (by decide +kernel) (by decide +kernel) low_342

def dom_491 : Nat := 0xf000f
def goal_491 : Nat := 0x1000b
def roots_491 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_491
def pairsG : List (Nat × Nat) := [(2, 3), (17, 1), (2, 0), (17, 16), (18, 16), (19, 3), (2, 1), (18, 3), (17, 3), (2, 16), (17, 0), (18, 0), (19, 1), (19, 16), (18, 1), (19, 0)]
def r1sG : List Nat := [0x2, 0x11, 0x2, 0x11, 0x12, 0x13, 0x2, 0x12, 0x11, 0x2, 0x11, 0x12, 0x13, 0x13, 0x12, 0x13]
def r2sG : List Nat := [0x3, 0x1, 0x0, 0x10, 0x10, 0x3, 0x1, 0x3, 0x3, 0x10, 0x0, 0x0, 0x1, 0x10, 0x1, 0x0]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x20202000000, 0x111111000000, 0x121212000000]
def goalM : Nat := goal_491 &&& dom_491
def NN : Nat → Nat
  | 3 => 10
  | 4 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee7bbcbbe76b9e4eaf8804927b147c0a45281f762ef3eba12468194f1d57fae210b10a9309057e67
  | 4, 0 => 0xee7bbcbb2468194f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 16
  | 4 => 16
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x8633630383238513831365438653650396338753
  | 4, 0 => 0x86338653
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0005f0000e000ec000ca000aa00005000540004300030000f
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffffdbafffffaf5b52ab52a4ad54ad5050a0245
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xae1c221851e301a151e30000ae1c0000fe5edde7
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 20 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_491 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_491 goalM u ys) : RunD dom_491 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_491 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_491.map (· &&& dom_491)).sublists.all
  (rootCheck dom_491 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_491 roots_491 goal_491 5 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_491

theorem low_491 : Lower dom_491 roots_491 goal_491 5 := S_491.noCircuit

def dom_493 : Nat := 0xf000f000f000f
def goal_493 : Nat := 0xa00000001000b
def roots_493 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_493
def pairsG : List (Nat × Nat) := [(19, 51), (33, 49), (48, 49), (50, 51), (35, 51), (2, 3), (17, 49), (17, 1), (2, 0), (48, 16), (35, 3), (17, 16), (18, 16), (33, 1), (32, 0), (19, 3), (32, 49), (34, 51), (17, 51), (18, 51), (48, 51), (33, 51), (2, 1), (33, 3), (32, 16), (18, 3), (17, 3), (19, 49), (2, 16), (34, 3), (35, 49), (32, 1), (50, 49), (35, 1), (17, 0), (34, 0), (18, 0), (19, 1), (50, 16), (48, 0), (19, 16), (33, 0), (2, 51), (32, 51), (32, 3), (18, 49), (34, 49), (18, 1), (34, 1), (33, 16), (34, 16), (50, 3), (48, 1), (50, 0), (35, 0), (19, 0), (2, 49), (48, 3), (50, 1), (35, 16)]
def r1sG : List Nat := [0x13, 0x21, 0x30, 0x32, 0x23, 0x2, 0x11, 0x11, 0x2, 0x30, 0x23, 0x11, 0x12, 0x21, 0x20, 0x13, 0x20, 0x22, 0x11, 0x12, 0x30, 0x21, 0x2, 0x21, 0x20, 0x12, 0x11, 0x13, 0x2, 0x22, 0x23, 0x20, 0x32, 0x23, 0x11, 0x22, 0x12, 0x13, 0x32, 0x30, 0x13, 0x21, 0x2, 0x20, 0x20, 0x12, 0x22, 0x12, 0x22, 0x21, 0x22, 0x32, 0x30, 0x32, 0x23, 0x13, 0x2, 0x30, 0x32, 0x23]
def r2sG : List Nat := [0x33, 0x31, 0x31, 0x33, 0x33, 0x3, 0x31, 0x1, 0x0, 0x10, 0x3, 0x10, 0x10, 0x1, 0x0, 0x3, 0x31, 0x33, 0x33, 0x33, 0x33, 0x33, 0x1, 0x3, 0x10, 0x3, 0x3, 0x31, 0x10, 0x3, 0x31, 0x1, 0x31, 0x1, 0x0, 0x0, 0x0, 0x1, 0x10, 0x0, 0x10, 0x0, 0x33, 0x33, 0x3, 0x31, 0x31, 0x1, 0x1, 0x10, 0x10, 0x3, 0x1, 0x0, 0x0, 0x0, 0x31, 0x3, 0x1, 0x10]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x20202000000, 0x111111000000, 0x121212000000]
def goalM : Nat := goal_493 &&& dom_493
def NN : Nat → Nat
  | 2 => 1
  | 3 => 9
  | 4 => 100
  | 5 => 142
  | 6 => 33
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4ffeb8b8
  | 3, 0 => 0xe731fa2cd88891eec4cdf901b1c6aecb90964945856329857848461674bd3fd5340ca5c1
  | 4, 0 => 0xaa21b0a2aa1e954ca8a73dd79eef6d49986a092e95b9d0b69520dc95952087f2919581b18f1a71de8e446c518bfce7e8863fbd7886118454851a7bc1831844c17e973e8c7e91e0037dd7664c7da92d2879b07d5277de357a76faa7d373dd1ddd715440796d1526566a4684b26971168e6512ef6c63e043d361dffd025fbe6b6f5c1013a95b6b2a63595e8010594d4d60591f143c5667ebf55300f7494ca8942e49fde12a49de46a440b42faa3ae12d3e3ab2f41a3822225434c8fb892e740bf82cf23109276beb632231d7722229a2ed2131d2bf210e629c20025849194392bf165441ed14afd6070cb4f0aa0b90afd5091208b40901383a072584200207565b
  | 4, 1 => 0xffe28665fa3269cef9c873faf370e5caf36aeb33f1594391ebd46762e841ef66e72b1f98e3f96ff7e29898cfe2129fc3e1e4669fdffc63b1dfcb80aede2d4aa2db5dc0d1dac1ce4fd7a34bbbd53b88a9ceddffe2cdc5b431c60d8097c54b3f8ec3a8f6cfc17fe3e5b6d0d580b2f1d8ffb19744feb190a6a1b089d339b07e0387affa30f7adacb6e3ad6e8b21ab892cc4
  | 5, 0 => 0x80b42e2e7e973e8c77bc63107768241e76cc6eaf73dd1ddd73aee4b972b0c99171bf12c5711e384f6f25c3506ef425966cab01456a3dcc9a6980d60a668a142a6643dcd46022f0485f90324b5d44804556a6226751a20fb95123135f4f524c1a4ea060354e3ffb534d592d344c728c044991f9d34524b63a44825901437ac0e641107ce13eb18a913bb626923b2684503ab2f41a396b41ce3918f5ca36c08eca31b9c0d0318817e323965c8723682363220b5f8b21644eb520663e6b1fd41f251eedd5951dc04d801c643fef1b36b9981b17f89e1ab28b59186ee2df16dee198162608c915e91905110e13281046cf1a0d830ce708e3cf900316ef8d02f82e93
  | 5, 1 => 0xe6648648e48ad369e2863da8e1e4669fe1b850e3e0689804de6b4342de2d4aa2dc1abbf3d7395942d5049d06cfca1adbcedd1c69ced54d63ceaa1cefcea7143fcc8e2e4ecb8feac6ca84f8bfc99886d8c6f9f27ec60d8097c5df4773c416da72c2500651c226b445bbb138c4ba593820b959fb96b6e75c00b6d62950b6a7f02cb414d97ab254992eb089d339b03ff33eae429185ae27b931ad55f646abf71067ab5af3a0ab1cae2da541197f9bf50f6f9a7047fc98af6040986a092e983bd00a98202933972d23f795dcddba953d3e6c94cd104593972c9f925a70af9251d77991d3ad738f87ee298e2c82558bfce7e88a7b0cf989dedcd084f4c753822244cd
  | 5, 2 => 0xfcd4a58dfc61d2d8fb694a72f68b0d4df3b2cd6ff342aca6f251f647f1178445f01cd617ec8127d7e8f62196e76da126e6fd72ffe6f5176e
  | 6, 0 => 0xde3d0a1ecea7143fcc3cd03ac5df4773c3ccb8c4aeabef4fabc8d743a20b34f19e9958d19c3a668198af6040983bd00a97f1f00f7edf20c87b4929707a0c6d8073aee4b97190d9a144f67d1644864eef4213af593f412cd33bb6269239540c8a2a6be8d129c5ac2a272162c823965c87236823631fd8e241193a14b402e8b66902c9f56f
  | 7, 0 => 0x29c5ac2a23682363
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 18
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xa832
  | 3, 0 => 0xe8b15382f0b1c17854dd372a6e8a883262019ba5454c03a2a4546063
  | 4, 0 => 0x5a709864385ca8646e4c68846ea0b8a46e4c4044385498646ed19934546c986482cc986474709884465cb06472dc98846ecc9844384c38646e5898a4544c3004
  | 4, 1 => 0x82dd91347cdce1542e28406466649864546498646ea8d8f42628406482e9513482ed5134567098647cdd1964664c5064544c50646ed0988438589864824c4064
  | 4, 2 => 0x6e70a934485c406480dd993480dd5134547080646e4c40046eccd93482dd993474a8986400a898336ecc98b4263040646e5498d46e8cb1346e8498846ecc9804
  | 4, 3 => 0xe898836ea898346e7098e46ed999346ecc98a472a898646eb151346ea8a8c400dca8c36e6c988474d5513482dc98846ecd81346ec151346ec498a474a89834
  | 4, 4 => 0x82dca93478a898046670986478dce1642620304482f150f482dc987484e951346ecc989478dce1546e4c508486e951342e58506474a898846e546084664c3044
  | 4, 5 => 0x6e5498a482f1512474a9313482f1517474dc98847cdcb0a482dcb13482f1993482f1513474a9293482a89824384c40646e4c507482dd69345470983482dcb954
  | 4, 6 => 0x6e70a13482f098846e5ca8a472dd9934
  | 5, 0 => 0x82f1baa26aa8e131e195baa52709ab7384c40656e7098a10add11c2c4d5b9d384c42b7545c98a501055130c8a8e130c115baa2e5852806ec4e13400dcb9614801baa26111bb3384c32b7667098a5
  | 5, 1 => 0xa8b8a0c8a8e172c194037384c4200385cb06400a898a0c8e9baa384d551c26180abb6ea8e1356ea8f1c26adce131821403766709a006ea8e13478dd51b26add99c324d5baa4e709a806ed15134
  | 5, 2 => 0xa92170c8dd7aa384d4037544c02373860988570dd51c26adce132221402a2630323d6e70b9656ea8e130aaa911c26195fb754709ac178a8e13500dd521268dd99c304d551c2e4c32bc6ea898a5
  | 5, 3 => 0x82a8e130ca01b9c2a4d1baa262832c16ecd513500dd51b268020b7664d00416ea89a3e6ea8e1656ecd29c26af151c2619403e6e70b2386e70988582dd52926a01ba32e5920b7544c62806e709874
  | 5, 4 => 0x6ecce1a26af9b9c2e215baa38589ac16ea8c1358505baa26adce131e2140416e5c42006e70b1340001d2a26705baa26215baa2630328082dc988400dd69c268dd29c26214037385caa375470a935
  | 5, 5 => 0x6ea898a10add9a2385d4037262842373868988578dd51c1eadd513222940375070ba376688e13500a8986088ddaaa2631551c262832b766a898a56e70a9310a01b9c2e590037664c52006ea898a4
  | 5, 6 => 0x6ea8e1304b05baa263d5baa263042b35470986500dc98c1080199c2619002a384c3237447098856aa8e130cadd9ae384d551c263032b7385c988584dd51314a01b971421003766649a006ea8c934
  | 5, 7 => 0x6ea929314a00e1710191baa3e709a8082f1513454709880caf5baa385d60b766709a80384c406400dd21710801baa38411e375470bac26ea898c500e9baa268f1bb3384d5baa40709abc6ea8e135
  | 5, 8 => 0x1baa4a4c628074a8e13482dd51324b05b9c26215f37545c528072dd513482dd51726aa8e130c155baa263c52c16ea8b9650105b972c8a8e182619612a384c32bc6e709885
  | 6, 0 => 0xdd525384d40375470c1350109baa384d40006e70b88400dd51c262140006e70988400dd51c26455baa4470b9360001baa385d003766a8e1350001bb3384d00006ea8e13400ddaaa384d4037547098c500dd51c26194037547098a5
  | 6, 1 => 0xf1baa384d40005470b864000151c261900006ea921740001baa263100375488e13500dd51c2e4d40006ea8b8a400dd51c2e5940006e70b9640001baa262900375470d13500f9baa385d4037547098f500020b7545d000082dd5134
  | 6, 2 => 0x416ea8e135
  | 7, 0 => 0x6ea8e1746ea8e134
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x50000000500004000f0004000f4000c0004000c40004000400043000b0003000b300030003000330001000300010000f0000000f0000a0000000a00000000f000f00000000f000000000000c000c00000000b000b00000000a000a00000000500050000000030003
  | 1 => 0xd0005000d0005d0000000d0000c000f000c000fc000c000c000cc000c00040004c000c00000000c0004000c0004c0000000c0000a000a000a000aa0000000a00005000f0005000f5000f0000000f5000500050005500050004000450005000000005000400050004
  | 2 => 0xf000500050005f000500000000f0004000f0004f000400040004f0000000f0005f0000000f0000f0000000c0000f0000000a0000f000000050000f000000040000f000000000000e000e000e000ee000c000e000cd000d000d000dd000d000c000cd000d00050005
  | 3 => 0xf000f000c0000f000f000a000af000f000a0000f000f00050005f000f00050000f000f00040004f000f00030003f000f0000000ff000f00000000f000d000c000cf000c000f000cf000c000c000cf0005000f0005f0005000f0004f0005000f0000f0005000c0004
  | 4 => 0xf000f000f0004f000f000f0000f000f000c000cf000f000c0004
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x638a0d10218120cd6ffe5bf3eb753ad6de45b724a153852de459324a1128a521a86c5b56ed62121a8485b56ac6210188485154ac49475e0af1e36532842020240a02412180a5341e4c99e1080a1340e0c98c1180a5301a48912108001240c0488c108001240c0488c1100a410124811200000004040408c0
  | 1 => 0x7bdfdf9bb5bd32d6b8a1f10a18920ddefff7bfbebf53bdede57b7a4a9539d6de45b724a1538c6d404b600204185ade5793a4a91294a8a1710a0890098c203264ca4acd308001240c0488c1f7ffedbf3fb773ef7f5ecbf1f3673e73dfcd9b35b532c73dfcd9b35b532c63d58c9a113420c73de4d9325a132c
  | 2 => 0x73dfcd9b35b532c63d58c9a113420c7bde5fd3e5e9bed73de4d9325a132c7b8a5f51e5c9bed6b8a1f50e1c9acd6b8a1f10a18920d6b801e50c148acd638a0d10218120c638a0d10218120c63800c10010020cdefe77f7eeebdfbdede57f7e4e9df9ffdfdfbfb5bd73dffdfdfbfb5bd73df7dfcdbf35b573c
  | 3 => 0xefffbfbebbbf61feff5befedb7eedfeff5befedb7eedff7ffedbf3fb773ee7ffadbe3bb761ef7ffedbf3fb773ee7f5acfe5b76edef7f5ecbf1f3673ee7f5acbe1b3661effdfdfbfb5bd73dffde5ff7e5e9ffdffde5fb7a5a973d7bdfdfdbf5fdbed7bdfdfdbf5fdbed6bdf9fdaf1fdacd7bdfdf9bb5bd32d
  | 4 => 0xfffffffffffffffefffbffefbffedfffffffbfbfbf73fffffffbfbfbf73f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x806014011001a006f992bea6c0e5a0208100026808420000000000000000ffff3ffffc1ffe6df7e3ffd9417bc69e663dd59015b466f992bea6c0e5a06199022a6c0a4a0eff93feb7c0ffa0806014011001a00208100026808420eff93feb7c0ffa06199022a6c0a4a08e603dc11005b00cf783fe91407b80
  | 1 => 0x8e60fdc113e5b198060d40113e1a196f99ebea6fee5b92081c0026be84390000c00003e00190000c00003e00190000c00003e00190000c00003e0019719fc23eeffa4ff1006c01483f005feff93feb7c0ffa06f992bea6c0e5a08e603dc11005b00000000000000000000000000000000806014011001a00
  | 2 => 0x9e66fdd593f5b5f1006c01483f005f9066d41593f1a5f1006c01483f005f9e66fdd593f5b5f9066d41593f1a5f1006c01483f005f1006c01483f005f9066d41593f1a5f1006c01483f005f1006c01483f005f719fc23eeffa4ff3087c016ebf847faee1fdc37bedf392081c0026be84398e60fdc113e5b19
  | 3 => 0x1006c01483f005f719fc23eeffa4ff1006c01483f005f9e66fdd593f5b5f9066d41593f1a5f1006c01483f005fdf7efffd97f7bdf7f9febfeeffe5ff1006c01483f005f3087c016ebf847fb0e7d417fbf9e7f3087c016ebf847f9e66fdd593f5b5f9066d41593f1a5f9066d41593f1a5f1006c01483f005f
  | 4 => 0x9066d41593f1a5f9066d41593f1a5f3087c016ebf847f1006c01483f005f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1441400510300104080041010008418002105000840c00210200084040000060000014000004000000c0000020000004000000
  | 1 => 0x3840c00a106002841400a103002840800a1010028400008106002040c006106001841400610300184080061010018400005106
  | 2 => 0xe010806804201013440c049105
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 52 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 68 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 4 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 68 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 68 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 68 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 68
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
  | 2 => 2
  | 3 => 29
  | 4 => 228
  | 5 => 300
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x8877d8c274bd3fd5
  | 3, 0 => 0xed02c89cdf4b653ab07f3969aa21b0a2a5501a9ea13727f99e9dd7619bbede539831363a9201e69791d3ad73919581b189bd2de87372af1d716f2ab96d7099fe6d435f7a6a8f312659b6011152be56035145f1254cb0a39c47c73eae45a4e3524122724d37388f0636b295fa237df61908f01300
  | 4, 0 => 0x41a082df41107ce140c29cdb409463b73e4c42d83d99566b3d129e4f3bb626923b26845037dfc1f334d194bf343ee52f33eb09c332b66cda3192679430be90a52db0ce7e29f3e54e29c5ac2a29236c1828d3a77d27801a982631a7ec25c5232d25c361fd23965c872368236320a2307d202fe0fd1fd41f251efbd3ed1dc58e171dbad9c21d95a3651c8391901aa654291a3461531a31269a198e132c18ee659918a9707816a457e1162608c916040c4a15bed8e5124be7b111ee389c119ce7601076bf010fde40030f5ec1010f4158570d830ce70a0af52a09e3d44309db0a7808e3cf900864df22074a986b06eea98b065d7a1f02dccfeb02bf5b9f00ed0fa4
  | 4, 1 => 0x8e804f978e398d908d45fd098b6d45a68b1630858822c6d087a59ec486af475584f4c75383d9af477e3bbe417d29f7767a3aa6a47a0c6d8076cc6eaf752adc7874057d2573aee4b9738dcbcc716f2ab971357f7f6fd4c3a16f25c3506e3363676ce79cf16c673b776b7078336a3dcc9a6a184b8e6a03f5316889e983668a142a6678eef065edbb1265a97dad627d252e608d90705fe6540d5f90324b5cef71fd58e266e657809c26568333ad52c3186d51c650b251514c835123135f4fef829a4fcd1a564fc61e244e0f5c954cfeaccd4c5ee7bd4c0d05e94ab5bcb149c032f747f97e1c47e192a5475d02e046f1ec7e45dac0fc446eedf3445494bc4213af59
  | 4, 2 => 0xcedd1c69cd577b45cc6b095ecc3cd03aca067f96c9f01767c6f9f27ec5df4773c4ab5134c3ccb8c4c24b4335bf6c84a6bf685b63bd33b217bd2e5e47bd0578f3b939c1f0b897202fb835fcf5b7c77bb9b6e75c00b6d62950b6a7f02cb3620726b2bdf32ab1b87c67b1690bdab0f08571aeda2873aec9e59daeabef4fae7899afad55f646ab5af3a0a8db20dfa7bf969aa6f86d7fa6956fc4a5501a9ea261514ca18c0d43a0bccf6d9ff3a1f39ec791f59e9958d19dcb3c949db9a8719c76e7419b8a9b069b0a9eda98af6040983bd00a9831363a980d202e9655e17f96436d72958cecd892c9b15a925a70af9251d7799201e69791d3ad739173b94c90d895c0
  | 4, 3 => 0xff4eb9a0fd9cb79cfc900bfcfc61d2d8fc23a716f9c9e0f3f9a0356df82b3d1ef4f68fbdf342aca6f1cde016f04c6080ef875c71eefc953cedfcd90bec7a6f5aec091de3ea70a22ce9b4b380e8f62196e8cd4599e89f0c75e51c007ee48ad369e30b87c7e1bb4998dd1d177ddbfd501ed9532881d5bd332cd53aa530d52d90ead4d76f28d2973b61cf0b558dcef5f35b
  | 5, 0 => 0x32b66cda31319b9330f39e0c30734a602e5ade292d7eeb8f2d4f00dd2cf37a212c90f3f72c20eac42a15c19929f3e54e29c5ac2a29553fcd28a7c31127fd5562272162c826366b082632b841238780b22335bbfb2194425f21758165215644d82136159120c2a1cd209c83ea20071b651ff98fe71fd8e2411fa767ed1f979d7b1ecc6ba61d45a50d1c8391901c46a1cc1c1c61ac1a65190619684dd81949df26193a14b418e62d6218e3986415bed8e515bd67d41407fdb113d1d55b12860f9d12705c5f11f56f0211a87d99110a405110f4e9070d392cec0cc59cb609463f3009277e3606bce00e068cf55c04dbf4bc02e8b66902c9f56f026f6ae40020dfb0
  | 5, 1 => 0x6a151a6b692a59ba6723f92265edbb1265e23de965a6b4f2656a15aa641efe0a61ef3eef617fae2a5f7de2fa5f0c8ce35dd0d20b5dc175435d686e0d5cd4521e5affedf459eae02b598d008657b2db94561cacb755a5963755941e74547a45c9544698cd538446fb532f77bf532d31da5310b6c5515552cd511ddf484f7ee2094ee3eddd4e9cda914b84845d4b5405dd4b33e6b74ae3d7b647f97e1c479041c846a8e15845cfe3dd459eb59a44f67d1644b4881344864eef43bb71ab4213af59409463b73fb195513f6f65f73f412cd33ddc35b33d6a2bf63c12418b3afb98873a69141f398245ae39540c8a3826e570370ca32f3641731b3533b90c351a9391
  | 5, 2 => 0x9e4f78d69d9eca649d44923f9cff5a819c3a66819b2ac5559b2a990c97f1f00f96a1d1ba95e576f095201f1e94cd3c8e94ac8ee88f23feec8e476c958e0dc15b8e06133a8db7450b8c45e6ba8c3b75bf8a7c56118a62448a899acde088c0a661887fcd9487cd4c7a87a59ec4879e9d89857a7a62850759288281f29481a6b237804cfe4a7edf20c87ec156b17e19ebd77b7762947b4929707a0c6d80788198017833f4f8782ff3467811324c77ee626876513f3b76324c687562db257551ae5d73e9ef2a7371f4f573088a0c7190d9a1701fa3977000dec36fd4c3a16e95b5e86dfcd5636dc8d2db6d8c66636d8181e96ce79cf16c4d749f6c043db96a43538f
  | 5, 3 => 0xd7dfce02d6d9168fd6312362d5eca9dad4cbf1ffd3aa1820d2a47eb2d0d20239d03a4902d01bdb6acfd39a9bcf25e21ecc522223cc3cd03acad8e0cbca1e57b0c8d09416c8ad8f18c863e8f4c83523bec800de81c707e43bc69c8faac4af0dbac497d876c3ccb8c4c1f87b21c1d79af7bfb7845dbf91cad3bd868ea7bd6f2ffdbb4a5133ba726241ba612f91ba3db9f3b9cd8bccb9ca29bdb99eaa15b69d7c05b5097816b48869b0b4201f38b2eaa4feb2652eb4b226600ab1b87c67b0e0fc87aeda2873aeabef4fabd6b4deabc8d743abaf8a33ab9ea246ab22891ca7898e70a71a5834a598dd0aa51dfce1a4efc3bda34d4bcaa2396e15a20b34f19e9958d1
  | 5, 4 => 0xfce89614fc33ccd2fc0f9899fb541884fa29ffa4f9a0356df8d591faf7750d0cf76981aaf6b38b35f3dd938bf391c73bf233c429f056026ef0528d4aef59fb74eefc953cedcb29ededc8d4deecc20f0fea38e03ce89f0c75e890d4c6e8646296e838b165e815d9aae70f74eae6d8167ee686eb59e658b235e4eae450e49a92e5e30076cce15a9414e0b1ec23dfa5c234de3d0a1edc4a32a1dbe02d36dbcb309ada62e906da104136d9020779d807ff3f
  | 6, 0 => 0xe49a92e5dc4a32a1b226600a9e4f78d677ee626857b2db944b5405dd4ae3d7b6459eb59a2e5ade2926366b0818e3986409463f3009277e36
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x323
  | 3, 0 => 0x118d244c3000010078d16803198e38c0662000000462
  | 4, 0 => 0x1da00028d00a60a7a344d0190050c12080882ca2580084451c06c700700d6852cd1d949800c74130a1d11db4cf1c8051
  | 4, 1 => 0x48a0186511c71134c18211c71080001c760215910d1cc30a3026002d920845a10a3196426072ca20800030a00031e29c
  | 4, 2 => 0x1275f78744b60e2d84c580100064048a1c72da2010001c060b30001130b20845551b2c20185c704c40a01b4c00006c1
  | 4, 3 => 0x1d80078ca04420744d2826002e200d00831d65534065105934500a
  | 5, 0 => 0x1e19d04500b8062c50c70882812c51de4861c220a1c80414c819a0480001c01801cb28b21008800c1c604a0002c7008
  | 5, 1 => 0x2861c208705b0812c81cb04a2001811ca04728d2c82075401c630114530a4c814728a2c500628a1c00012c02ca000206
  | 5, 2 => 0x4234014180702034720b0072962c12c82c511800a20b1c01c67560000801583053c118508708b2120082c420114b04a
  | 5, 3 => 0x28a04a3481db1c52063061c81db28620b3000022cb54a60021528c1470520452100021840001c809a000080288400001
  | 5, 4 => 0x4c02026810061120821ca08609a01620008b2dd15828a3c12c728f2051cb1c7047
  | 6, 0 => 0x85081181045142086181
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_228 roots_228 4 s ws hint
  | 1 => checkCutEntry dom_337 roots_337 5 s ws hint
  | 2 => checkCutEntry dom_407 roots_407 5 s ws hint
  | 3 => checkCutEntry dom_477 roots_477 6 s ws hint
  | 4 => checkCutEntry dom_482 roots_482 4 s ws hint
  | 5 => checkCutEntry dom_485 roots_485 5 s ws hint
  | 6 => checkCutEntry dom_491 roots_491 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_493 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_228 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_337 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_407 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_477 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_482 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_485 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_491 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_493 goalM u ys) : RunD dom_493 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_493 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 100 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 100 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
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
private theorem z5_120 : ∀ i, 120 ≤ i → i < 142 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 22 120 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 142 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_24 z5_48)) (range_split z5_72 (range_split z5_96 z5_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_493.map (· &&& dom_493)).sublists.all
  (rootCheck dom_493 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_493 roots_493 goal_493 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_493

theorem low_493 : Lower dom_493 roots_493 goal_493 8 := S_493.noCircuit

def dom_494 : Nat := 0xf0f0f0f0f0f0f0f
def goal_494 : Nat := 0xb0a030003010b0b
def roots_494 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_494 : Lower dom_494 roots_494 goal_494 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 17, 25)] (by decide +kernel) (by decide +kernel) low_493

def dom_497 : Nat := 0xf000f000f000f00
def goal_497 : Nat := 0xb00030003000b00
def roots_497 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_497 : Lower dom_497 roots_497 goal_497 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a00, 10, 11)] (by decide +kernel) (by decide +kernel) low_230

def dom_504 : Nat := 0xf0000000f00
def goal_504 : Nat := 0x30000000b00
def roots_504 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffffffff00000000]
namespace S_504
def pairsG : List (Nat × Nat) := [(10, 11), (43, 41), (43, 11), (10, 8), (42, 40), (10, 9), (42, 41), (42, 11), (10, 40), (43, 9), (43, 40), (42, 8), (10, 41), (42, 9), (43, 8)]
def r1sG : List Nat := [0xa, 0x2b, 0x2b, 0xa, 0x2a, 0xa, 0x2a, 0x2a, 0xa, 0x2b, 0x2b, 0x2a, 0xa, 0x2a, 0x2b]
def r2sG : List Nat := [0xb, 0x29, 0xb, 0x8, 0x28, 0x9, 0x29, 0xb, 0x28, 0x9, 0x28, 0x8, 0x29, 0x9, 0x8]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xa0a0a080808, 0x2a2a2a080808, 0x2b2b2b080808]
def goalM : Nat := goal_504 &&& dom_504
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe377bddf
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0000000000c0000000c00a0000000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1bb5bfffc606
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x5548042b2e7
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_504 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_504 goalM u ys) : RunD dom_504 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_504 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_504.map (· &&& dom_504)).sublists.all
  (rootCheck dom_504 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_504 roots_504 goal_504 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_504

theorem low_504 : Lower dom_504 roots_504 goal_504 4 := S_504.noCircuit

def dom_514 : Nat := 0xf000f00
def goal_514 : Nat := 0x3000b00
def roots_514 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_514
def pairsG : List (Nat × Nat) := [(10, 11), (27, 11), (26, 24), (27, 25), (10, 8), (10, 9), (26, 11), (10, 24), (26, 25), (27, 24), (27, 9), (26, 8), (10, 25), (26, 9), (27, 8)]
def r1sG : List Nat := [0xa, 0x1b, 0x1a, 0x1b, 0xa, 0xa, 0x1a, 0xa, 0x1a, 0x1b, 0x1b, 0x1a, 0xa, 0x1a, 0x1b]
def r2sG : List Nat := [0xb, 0xb, 0x18, 0x19, 0x8, 0x9, 0xb, 0x18, 0x19, 0x18, 0x9, 0x8, 0x19, 0x9, 0x8]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xa0a0a080808, 0x1a1a1a080808, 0x1b1b1b080808]
def goalM : Nat := goal_514 &&& dom_514
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd96d8bcf
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000c000c00a000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1bd3bfffc60a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4e30021b56b
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_514 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_514 goalM u ys) : RunD dom_514 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_514 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_514.map (· &&& dom_514)).sublists.all
  (rootCheck dom_514 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_514 roots_514 goal_514 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_514

theorem low_514 : Lower dom_514 roots_514 goal_514 4 := S_514.noCircuit

def dom_518 : Nat := 0xf000f000f000f00
def goal_518 : Nat := 0xb00030003000b00
def roots_518 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_518
def pairsG : List (Nat × Nat) := [(43, 59), (58, 59), (10, 11), (27, 59), (43, 41), (27, 11), (43, 11), (26, 24), (58, 56), (27, 25), (10, 8), (42, 40), (26, 59), (42, 59), (10, 9), (42, 41), (26, 11), (26, 56), (42, 11), (10, 24), (42, 56), (43, 57), (26, 25), (58, 57), (10, 40), (27, 57), (27, 24), (43, 9), (27, 9), (58, 24), (43, 40), (42, 8), (26, 8), (58, 40), (10, 59), (10, 41), (10, 56), (26, 57), (10, 25), (42, 57), (42, 9), (26, 9), (58, 41), (27, 56), (43, 56), (42, 24), (27, 41), (58, 11), (58, 25), (43, 25), (26, 40), (27, 8), (58, 8), (43, 8), (10, 57), (26, 41), (42, 25), (58, 9), (43, 24), (27, 40)]
def r1sG : List Nat := [0x2b, 0x3a, 0xa, 0x1b, 0x2b, 0x1b, 0x2b, 0x1a, 0x3a, 0x1b, 0xa, 0x2a, 0x1a, 0x2a, 0xa, 0x2a, 0x1a, 0x1a, 0x2a, 0xa, 0x2a, 0x2b, 0x1a, 0x3a, 0xa, 0x1b, 0x1b, 0x2b, 0x1b, 0x3a, 0x2b, 0x2a, 0x1a, 0x3a, 0xa, 0xa, 0xa, 0x1a, 0xa, 0x2a, 0x2a, 0x1a, 0x3a, 0x1b, 0x2b, 0x2a, 0x1b, 0x3a, 0x3a, 0x2b, 0x1a, 0x1b, 0x3a, 0x2b, 0xa, 0x1a, 0x2a, 0x3a, 0x2b, 0x1b]
def r2sG : List Nat := [0x3b, 0x3b, 0xb, 0x3b, 0x29, 0xb, 0xb, 0x18, 0x38, 0x19, 0x8, 0x28, 0x3b, 0x3b, 0x9, 0x29, 0xb, 0x38, 0xb, 0x18, 0x38, 0x39, 0x19, 0x39, 0x28, 0x39, 0x18, 0x9, 0x9, 0x18, 0x28, 0x8, 0x8, 0x28, 0x3b, 0x29, 0x38, 0x39, 0x19, 0x39, 0x9, 0x9, 0x29, 0x38, 0x38, 0x18, 0x29, 0xb, 0x19, 0x19, 0x28, 0x8, 0x8, 0x8, 0x39, 0x29, 0x19, 0x9, 0x18, 0x28]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0xa0a0a080808, 0x1a1a1a080808, 0x1b1b1b080808]
def goalM : Nat := goal_518 &&& dom_518
def NN : Nat → Nat
  | 3 => 10
  | 4 => 42
  | 5 => 39
  | 6 => 6
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb8faa2bd93d918c09313c94769f5686855cbffb351ef8bcf512a3c56504e1c0047fc1e44458f092d
  | 4, 0 => 0xfa430f35f23079d8d7b018abcff1dd8cc90be6ccc1cd2c69be53deb8aec50a4d94d05b9a938b7059907a027078ef5f067679ed4b73ed57157328079c6d30c4e06c953ef96bcfef80639933315c411b155574820e4d555a3f4942d0b74497f0634408c30643fc01ec42381b6741e1f1f240f02a293fa3e31737d7f18a33b49f222b4e162f299d92d027c7754525faaea520de3cc11c8622d0144f739d0e95e97804cb964603b6b95a
  | 5, 0 => 0xf9167098e2b435b5df80b1f7dc72df93bf759abfbeeb0ef5bd796de7b8051835b51570e2adea997ca7a9435a97a6c08a8c58526e8311bb1b81199949710dc8a5701a353866c48d556655c0915764f55456c6ec265292649a47915762478db9453d98a21d3d312d852b73d2672a9767bb1c305b731bef38ee1b29e9751a4343d7135d4d1712c41d0c0b9b150a0aee02fc08a54503043e9d150151d9ba
  | 6, 0 => 0xf952c1c1878293d065ab6c1c5ec5755c2e1c5dfa29d21842
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x4c70cdb61036d84cdf58d360f00d8402361308df449360b0cd84c63
  | 4, 0 => 0x6984c3481a60d461528147d844e47d84c346143c1469844b47d41c347d8509485f6124612040461750c46144c84018480369844047db6144
  | 4, 1 => 0x61245047d828446942c746114054613445485f60f469840d46984cd4611141469834147d844246142c547d8288471a611461440f46144c44
  | 4, 2 => 0x8d960a468a1c1461140f4614141460a14147d850245131c5450714148d9611481a6114
  | 5, 0 => 0x7d85113d407da28747d851315627da614501a61441217da61157da611415f6984d1501a6140500698281401f6113d1f69844157da61729406944c747dd698515f6996115
  | 5, 1 => 0x8df698295f615513501a61105007da60d401a6142d007d854a48da6144d5e69851357da60a055f69844d57da658295f6944c750185544d1f6941c158df698455a6144c55
  | 5, 2 => 0x6941c1469851105406144c547da614355a61551358df69851406984d14
  | 6, 0 => 0x1f698451f698513501f69851007da60a47da61445406985134
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000000080000007000f0007000f007000700070007005000f0005000f0050005000f000f005000500050005004000c0004000c003000f0003000f003000300030003002000a0002000a000000f0000000f000000c0000000c000000a0000000a0000008000000080000000000f000f0000000000a000a00
  | 1 => 0xf000f0000000000f000a000f000000f0008000f000800f00080000000000f0007000f000700f0000000f000000f00000000000000c000c000c000c00c000c0000000000c0004000c000400c0000000c000000a000a000a000a00a000a0000000000a0000000a000000800080008000800800080000000000
  | 2 => 0xf000f000f000000f000f000a000000f000f0008000800f000f0007000700
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8084800160002287f7b7ffe9fffdd73d5a7ffa1dffd867f7b7ffe9fffdd7bddefffb7dfffae3d5a7ffa1dffd867f7b7ffe9fffdd756231dcc93cec5500000000000000042210004820005156231dcc93cec5556231dcc93cec554221000482000514221000482000518cc4a7d174b56ac808480016000228
  | 1 => 0x733b582e8b4a953ebfde237ee313fbebfde237ee313fb633940268a00153bddefffb7dfffaea9dce2336c313aa211840220800102fffffffffffffff733b582e8b4a953bddefffb7dfffaea9dce2336c313aac2a58005e200279422100048200051808480016000228c2a58005e200279422100048200051
  | 2 => 0xfbfffa3fef7bbfbf3bfd82feb4ab7bf3bfd82feb4ab7b7f7b7ffe9fffdd7
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x40000300bffffffbffffcff4fff7ffbfffacf90ebcff1bfd1fcdf4f3fbb53fd5f4fe4c3c3813e51a0d80000800000050064ffffffbffffcff4fff7ffbfffacf903c3c7e81ae5c274abcc70bd905cc74000800000050064280c7081805c07400080000005006473ba341bc4d46e4303834018454264
  | 1 => 0x8c45cbe43b2b91b5c37cfc26fab39b543b8f426ff33ef04018b402b2310bfff7ffffffaff9b54338f426fa338b04018b402b2310b00080040005306f00000040000300b00000040000300b00000040000300b3c3c7ec1ae5f27f0c044ac02a0b01b14300e402e0320b00080040005306f00000040000300b
  | 2 => 0xdc77cfe67fabb9b9c75cfe43f2bb1b8c4dcbe43b7b97ffff7ffffffaff9b
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2040400810000184080061010018400004102001040400410000084080021010008400000004000000c0000020000004000000
  | 1 => 0x8010800048102003840800c102002840400a100
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 7 0 (NN s)
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 73
  | 5 => 69
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x3f024423
  | 3, 0 => 0xbb9ee6cf5baa21ab
  | 4, 0 => 0xd13aaa50cc067464adea997cac7d01dcabfc8d729ee0d80f9d11ea219c4c9aa896f5ad61933e492e90c0c9ca8f5203a48cbdc63d8b056f258a9b5559867c701b85d2820b859e3dac7fd555c679fef2b976c294516db1c9676b2b7f2f69e2059a6911925165ab6c1c613c2f1e5ec5755c5924b69058521c28582a44cd54c3bc37507efe944aca660f47d620e9447e98dd4469f6324343738d363822153530be05316201fd2efbf4382e8aed442b5ffba029d2184229ad5ee423b170fb233d22f31fb2bc621e54b9d91a4343d71a0618e313df2d10137cab6b135d4d1712c41d0c10a2cea80ef11235096a947c0960d2d1079de0f3037e70d301bf4e43012905f5
  | 4, 1 => 0xf952c1c1f9167098df80b1f7dce16edddb7d768edae08a13dad06480d89abb37d53c206c
  | 5, 0 => 0xd825ee82d13aaa50cd8a33a9c79dd7a7b362f89cb08a95feaf9f47c7a8b95107a7748aca938f1195933e492e8ef6443e8847e349878293d087482b55809c9d107b1692487933926b77f3bf6573c5f3ed72623e566daa84156d01f95e65ab6c1c62195bcd5ec5755c5baf3b0c59bdd8e058fea4f157b5bdbb533a530a4c6e8f6f48b43bea447e98dd4469f63243469d6c3f818d183f19e52f3c82a2dd3c1a6b8b361eb62931d1303b2e554ea32e1c5dfa2d77c0692c3d157c2c25b3922a3b620129d218422736673a26e59ed3253fbcd224b913bf22ec21821760ff3011d3f9bc11c69f3a1113742a0f83c8220cef8abb0859fb39038c408003772b810057a30a
  | 5, 1 => 0xff1e4fc9fc0d5d52f952c1c1e6e1a8afdaba2be9
  | 6, 0 => 0x938f1195533a530a24b913bf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x15
  | 3, 0 => 0x100
  | 4, 0 => 0x1226195ef1d2118b9e68259080cd0609270adef42e2d021e80300990dc5716697320972de800ca3
  | 4, 1 => 0xa8acb129966
  | 5, 0 => 0x80640802600021200004808f28de2080200800400401000241902003c200002600001004a119460
  | 5, 1 => 0x401
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_230 roots_230 5 s ws hint
  | 1 => checkCutEntry dom_415 roots_415 5 s ws hint
  | 2 => checkCutEntry dom_497 roots_497 6 s ws hint
  | 3 => checkCutEntry dom_504 roots_504 4 s ws hint
  | 4 => checkCutEntry dom_514 roots_514 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_518 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_230 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_415 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_497 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_504 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_514 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_518 == dom_518) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_518 goalM u ys) : RunD dom_518 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_518 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 z4_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split z5_0 z5_24)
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
def RootG (s : Nat) := ((roots_518.map (· &&& dom_518)).sublists.all
  (rootCheck dom_518 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_518 roots_518 goal_518 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_518

theorem low_518 : Lower dom_518 roots_518 goal_518 7 := S_518.noCircuit

def dom_520 : Nat := 0xf0f00000f0f
def goal_520 : Nat := 0x30000000b0b
def roots_520 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_520 : Lower dom_520 roots_520 goal_520 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 2, 3)] (by decide +kernel) (by decide +kernel) low_58

def dom_525 : Nat := 0xf0f00000f0f
def goal_525 : Nat := 0x30000000b0b
def roots_525 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_525
def pairsG : List (Nat × Nat) := [(32, 40), (10, 11), (2, 3), (33, 41), (43, 41), (2, 0), (43, 11), (35, 3), (33, 1), (32, 0), (10, 8), (42, 40), (2, 11), (32, 41), (2, 1), (33, 40), (35, 41), (32, 8), (10, 9), (42, 41), (35, 11), (33, 3), (42, 11), (10, 3), (34, 3), (32, 1), (10, 40), (2, 8), (34, 40), (33, 9), (35, 1), (34, 0), (43, 9), (10, 0), (43, 3), (43, 40), (42, 8), (33, 0), (10, 41), (2, 9), (34, 41), (32, 3), (34, 11), (33, 11), (2, 40), (32, 9), (10, 1), (42, 9), (34, 1), (33, 8), (35, 9), (42, 3), (35, 40), (34, 8), (43, 1), (42, 0), (35, 0), (43, 8), (2, 41), (32, 11), (34, 9), (42, 1), (35, 8), (43, 0)]
def r1sG : List Nat := [0x20, 0xa, 0x2, 0x21, 0x2b, 0x2, 0x2b, 0x23, 0x21, 0x20, 0xa, 0x2a, 0x2, 0x20, 0x2, 0x21, 0x23, 0x20, 0xa, 0x2a, 0x23, 0x21, 0x2a, 0xa, 0x22, 0x20, 0xa, 0x2, 0x22, 0x21, 0x23, 0x22, 0x2b, 0xa, 0x2b, 0x2b, 0x2a, 0x21, 0xa, 0x2, 0x22, 0x20, 0x22, 0x21, 0x2, 0x20, 0xa, 0x2a, 0x22, 0x21, 0x23, 0x2a, 0x23, 0x22, 0x2b, 0x2a, 0x23, 0x2b, 0x2, 0x20, 0x22, 0x2a, 0x23, 0x2b]
def r2sG : List Nat := [0x28, 0xb, 0x3, 0x29, 0x29, 0x0, 0xb, 0x3, 0x1, 0x0, 0x8, 0x28, 0xb, 0x29, 0x1, 0x28, 0x29, 0x8, 0x9, 0x29, 0xb, 0x3, 0xb, 0x3, 0x3, 0x1, 0x28, 0x8, 0x28, 0x9, 0x1, 0x0, 0x9, 0x0, 0x3, 0x28, 0x8, 0x0, 0x29, 0x9, 0x29, 0x3, 0xb, 0xb, 0x28, 0x9, 0x1, 0x9, 0x1, 0x8, 0x9, 0x3, 0x28, 0x8, 0x1, 0x0, 0x0, 0x8, 0x29, 0xb, 0x9, 0x1, 0x8, 0x0]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x20202000000, 0xa0a0a000000, 0x202020000000]
def goalM : Nat := goal_525 &&& dom_525
def NN : Nat → Nat
  | 3 => 5
  | 4 => 19
  | 5 => 4
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd79a692ac346c08bb388872d66e8b8074144b906
  | 4, 0 => 0xe3443c2be1b2107cd27c8c12d0ea6063bda03d2abc0e117bb8856774b367c749b0b9ed7076afa93c5c275ef0545be4ec4b5faed7439434d341a5a2b53fa244af3e1019001a51a0b80989f09f
  | 5, 0 => 0xba6b9d245e0d94a04d45e4873869959f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 20
  | 4 => 20
  | 5 => 20
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xdb73f92040da739420495204
  | 4, 0 => 0x97304d952497504fd714d9764fd874fdc74d7414d8744d7314d8734ed974fd924f9704dc744dc734
  | 4, 1 => 0xd942497404d9324
  | 5, 0 => 0xfd974d9744d9734d9754
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f00000a0af0f00000808f0f00000000f0c00000f0cf0c00000a08f0800000808f0000000f00f0000000000c0c00000c0cc0c00000808a0a00000a0a80800000808505000005053030000030300f0000000f00000000f0f
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfbffaf3df37babd9fbffaf3df37babd9fbffaf3df37babd9f7fdd5dfdddd5cf6f3fd851dd15908d0e3dc801d405908d0a2c8c05f04cc0c52a2c8801d00480850f7fdd5dfdddd5cf6f3fd851dd15908d0c356082d603181d8c354000d401100d03ca9f7d29fce7e2708022a202222a3095d373fa0fb33f3ad040050c20c845426
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x3c5dffcd77fdf9df0c181f4c15f9b8df041011481409a8195e3ebfdd3dffbcdf1c1cbfcd35fdb8df0c181f4c15f9b8df5e36bdd93c5fbc5b041011481409a81908080e0401f010c608080e0401f010c63c4defc563fd71de08080e0401f010c6c3b2103a9c028e21f7f7f1fbfe0fef39a1c94226c3a043a4fbefeeb7ebf657e6
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x4688
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 44 (i % 16)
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
def idxH (s h : Nat) := bsr (htAt s) h 6 0 (NN s)
def CN : Nat → Nat
  | 4 => 13
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf4ada1b7d9f960afba6b9d24b586e4f15e0d94a04d45e48740002ab53869959f37f6744636835fef2eb7e5eb256ffa8a0c25a220
  | 5, 0 => 0xf14aad25c26cf6d0b1a546b7a82f04c7859934fd4f517d911ecaff54
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3048060481
  | 5, 0 => 0x40009
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 5 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 3 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 4 s ws hint
  | 1 => checkCutEntry dom_245 roots_245 4 s ws hint
  | 2 => checkCutEntry dom_482 roots_482 4 s ws hint
  | 3 => checkCutEntry dom_504 roots_504 4 s ws hint
  | 4 => checkCutEntry dom_520 roots_520 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 3 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_525 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_245 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_482 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_504 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_520 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_525 goalM u ys) : RunD dom_525 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_525 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_525.map (· &&& dom_525)).sublists.all
  (rootCheck dom_525 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_525 roots_525 goal_525 6 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_525

theorem low_525 : Lower dom_525 roots_525 goal_525 6 := S_525.noCircuit

def dom_528 : Nat := 0xf0f00000f0f0000
def goal_528 : Nat := 0xb0a000003010000
def roots_528 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_528 : Lower dom_528 roots_528 goal_528 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c0000, 16, 18)] (by decide +kernel) (by decide +kernel) low_350

def dom_532 : Nat := 0xf0f0000
def goal_532 : Nat := 0x3010000
def roots_532 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
namespace S_532
def pairsG : List (Nat × Nat) := [(17, 25), (26, 24), (17, 16), (18, 16), (27, 25), (17, 24), (18, 24), (26, 25), (19, 25), (27, 24), (26, 16), (19, 16), (18, 25), (19, 24), (27, 16)]
def r1sG : List Nat := [0x11, 0x1a, 0x11, 0x12, 0x1b, 0x11, 0x12, 0x1a, 0x13, 0x1b, 0x1a, 0x13, 0x12, 0x13, 0x1b]
def r2sG : List Nat := [0x19, 0x18, 0x10, 0x10, 0x19, 0x18, 0x18, 0x19, 0x19, 0x18, 0x10, 0x10, 0x19, 0x18, 0x10]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x111111101010, 0x121212101010, 0x131313101010]
def goalM : Nat := goal_532 &&& dom_532
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe01ba45f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000000c0c0000a0a0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x11a4bfed6b35
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xcfcc0001191
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_532 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_532 goalM u ys) : RunD dom_532 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_532 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def dom_535 : Nat := 0xf0f00000f0f0000
def goal_535 : Nat := 0xb0a000003010000
def roots_535 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_535
def pairsG : List (Nat × Nat) := [(19, 51), (58, 59), (48, 49), (50, 51), (27, 59), (17, 25), (48, 56), (17, 49), (48, 16), (26, 24), (58, 56), (17, 16), (18, 16), (27, 25), (26, 59), (50, 59), (17, 51), (48, 57), (19, 59), (18, 51), (48, 51), (17, 57), (27, 51), (17, 24), (58, 51), (26, 56), (18, 24), (50, 56), (48, 24), (19, 49), (26, 25), (58, 57), (19, 25), (50, 49), (27, 57), (27, 24), (58, 24), (50, 16), (26, 16), (19, 16), (18, 59), (17, 59), (48, 59), (48, 25), (18, 56), (17, 56), (26, 51), (26, 57), (18, 25), (50, 57), (18, 49), (19, 57), (19, 24), (27, 56), (50, 24), (58, 25), (27, 49), (58, 49), (58, 16), (27, 16), (18, 57), (19, 56), (50, 25), (26, 49)]
def r1sG : List Nat := [0x13, 0x3a, 0x30, 0x32, 0x1b, 0x11, 0x30, 0x11, 0x30, 0x1a, 0x3a, 0x11, 0x12, 0x1b, 0x1a, 0x32, 0x11, 0x30, 0x13, 0x12, 0x30, 0x11, 0x1b, 0x11, 0x3a, 0x1a, 0x12, 0x32, 0x30, 0x13, 0x1a, 0x3a, 0x13, 0x32, 0x1b, 0x1b, 0x3a, 0x32, 0x1a, 0x13, 0x12, 0x11, 0x30, 0x30, 0x12, 0x11, 0x1a, 0x1a, 0x12, 0x32, 0x12, 0x13, 0x13, 0x1b, 0x32, 0x3a, 0x1b, 0x3a, 0x3a, 0x1b, 0x12, 0x13, 0x32, 0x1a]
def r2sG : List Nat := [0x33, 0x3b, 0x31, 0x33, 0x3b, 0x19, 0x38, 0x31, 0x10, 0x18, 0x38, 0x10, 0x10, 0x19, 0x3b, 0x3b, 0x33, 0x39, 0x3b, 0x33, 0x33, 0x39, 0x33, 0x18, 0x33, 0x38, 0x18, 0x38, 0x18, 0x31, 0x19, 0x39, 0x19, 0x31, 0x39, 0x18, 0x18, 0x10, 0x10, 0x10, 0x3b, 0x3b, 0x3b, 0x19, 0x38, 0x38, 0x33, 0x39, 0x19, 0x39, 0x31, 0x39, 0x18, 0x38, 0x18, 0x19, 0x31, 0x31, 0x10, 0x10, 0x39, 0x38, 0x19, 0x31]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x111111101010, 0x121212101010, 0x131313101010]
def goalM : Nat := goal_535 &&& dom_535
def NN : Nat → Nat
  | 4 => 10
  | 5 => 29
  | 6 => 5
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9164dbcf25a0a43d9fe0cf0c2734ac0bca9e56f986de3b99490ae92581ae83c2719230d04f5e320
  | 5, 0 => 0xf9164dbcd935ddd7ca4b86ebc75f2653bdd7989dbc3cdfa7b4380034af3076d08893c316848b61187799a56c6bfbeeeb697b824a685076446305171c4ea7c76a4c275ac93ddbb6243ab0bb793912e781268e908d240e23ec1d5c93f81b84e6011136a5a50e437e54091c9d5a0907528a039180cf
  | 6, 0 => 0x8b142fb78893c316800a852b59c8fc454c61689a
  | _, _ => 0
def SW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 4, 0 => 0x628e2493168461cc249b1484728e24ab148451c824524624a35484498824
  | 5, 0 => 0x629220ac18a38960e524ea0729224a41aa4ad20c49964c5250b0524e450292412520e52560b5248b462928583d8a4aca0c5a560d628eb1629225
  | 5, 1 => 0x628e249c18a4ad20c51d6306292b262922562d4912b98a4896b06292a0629224831492ac18a48160c49cca0624c24
  | 6, 0 => 0x106292750314912418b5256906292a0831494
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0e00000f0e0000f0c00000f0c0000f0a00000f0a0000f0000000f000000e0e00000e0e0000c0c00000c0c0000a0a00000a0a0000a0a00000000000050500000505000030300000303000010100000101000000f0000000f000000300000003000000000000f0f000000000000a0a00000000000000f0000
  | 1 => 0xf0f00000f0a0000f0f00000f000000f0f00000e0e0000f0f00000c0c0000f0f00000a0a0000f0f000000000000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xfffff3ffefedfebbffffd1ffef4cf61bafb8e2dde3e56eb38fa0c05cc3406612fffff3ffefedfebbffffd1ffef4cf61b2938228d20e528b10000000000000000d6c7dd72df1ad74e00002e0010b309e400000c0010120144705f3fa33cbf99ed00002e0010b309e4b93df3cd66ed7ab12938228d20e528b1301d338124ad18a1
  | 1 => 0xeffaeefffbf7efffcfe2cc7edb52e75effffffffffffffffffffddffff5ef75f6ffa2ebfb9f7adff46c20c329912854e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xf3ffff1fffffe6ff70fbff1ddfffe67bf3ffff1fffffe6ff70fbbf1ddea6e672d38fcf07e17fe0bf00004700015dc01bd38fcf07e17fe0bf930ec706a17fc09f2c7030f81e801f40ffffb8fffea23fe42c7030f81e801f408f0440e22159198d8f0400e2200019844cd108f954803b2040810801400020200c0000e000001900
  | 1 => 0xf3ffff1fffffe6fff3ffff1fffffe6fff3afff07eb7fe4ffb32ef706ab7fc4dff3afff07eb7fe4ffb32ef706ab7fc4df
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x248818e10314206284085080861030a204144041080800040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
def CN : Nat → Nat
  | 4 => 22
  | 5 => 46
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe7dbc970e4181ddeca9a54c7c989058bbf100c10b09c933c98d319218d0f4b988893c316697b824a665f2a25654ddae9544a58f75000281b4c61689a4c275ac92d4927ce2d0f19fd240e23ec1f91c2cf1817fe7b0ff5004d
  | 5, 0 => 0xe7dbc970e204eb17de6ae544d97ae526c2dfad91be8a488eb7b8d204b3187333a9f035d69092db0f8d40e7be8c1ec9578b142fb7800a852b7805a5b86dbddb5a6bcbae1a6ac00cf4697c4a5060f2445f59c8fc455531d76b5460809351cbcd9f4fec6edb4c61689a481335234435f522439e1cde3dccd4cf3d94cbe33b65049d3a8fd26c33ff28ba310b96062d4927ce2c1e1bc81e3745931a9d3fc01891534d15ad3fa20ff5004d0be0daa7097ca4a504a075e804927aca
  | 6, 0 => 0xb318733354608093
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb70000a2c900a13989a52d
  | 5, 0 => 0x2141a4214a1a01105211242423a1150012610941912920
  | 6, 0 => 0x12
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_64 roots_64 4 s ws hint
  | 1 => checkCutEntry dom_350 roots_350 5 s ws hint
  | 2 => checkCutEntry dom_485 roots_485 5 s ws hint
  | 3 => checkCutEntry dom_528 roots_528 6 s ws hint
  | 4 => checkCutEntry dom_532 roots_532 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_535 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_350 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_485 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_528 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_532 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa, 31)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_535 == dom_535) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_535 goalM u ys) : RunD dom_535 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_535 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_535.map (· &&& dom_535)).sublists.all
  (rootCheck dom_535 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_535 roots_535 goal_535 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_535

theorem low_535 : Lower dom_535 roots_535 goal_535 7 := S_535.noCircuit

def dom_539 : Nat := 0xf0f0f0f
def goal_539 : Nat := 0x3010b0b
def roots_539 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_539 : Lower dom_539 roots_539 goal_539 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 17, 25)] (by decide +kernel) (by decide +kernel) low_491

def dom_540 : Nat := 0xf0f0f0f
def goal_540 : Nat := 0x3010b0b
def roots_540 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_540
def pairsG : List (Nat × Nat) := [(10, 11), (2, 3), (17, 25), (17, 1), (27, 11), (2, 0), (26, 24), (17, 16), (18, 16), (27, 25), (19, 3), (10, 8), (2, 11), (2, 1), (17, 9), (10, 9), (19, 11), (26, 11), (17, 24), (10, 24), (18, 24), (18, 3), (10, 3), (17, 3), (2, 16), (26, 25), (19, 25), (2, 8), (17, 0), (27, 24), (18, 0), (10, 0), (27, 9), (19, 1), (26, 16), (19, 16), (26, 8), (27, 3), (2, 9), (18, 11), (2, 24), (17, 11), (10, 25), (18, 25), (10, 1), (19, 24), (18, 1), (26, 9), (19, 9), (26, 3), (10, 16), (17, 8), (18, 8), (26, 0), (19, 0), (27, 1), (27, 8), (27, 16), (2, 25), (18, 9), (26, 1), (19, 8), (27, 0)]
def r1sG : List Nat := [0xa, 0x2, 0x11, 0x11, 0x1b, 0x2, 0x1a, 0x11, 0x12, 0x1b, 0x13, 0xa, 0x2, 0x2, 0x11, 0xa, 0x13, 0x1a, 0x11, 0xa, 0x12, 0x12, 0xa, 0x11, 0x2, 0x1a, 0x13, 0x2, 0x11, 0x1b, 0x12, 0xa, 0x1b, 0x13, 0x1a, 0x13, 0x1a, 0x1b, 0x2, 0x12, 0x2, 0x11, 0xa, 0x12, 0xa, 0x13, 0x12, 0x1a, 0x13, 0x1a, 0xa, 0x11, 0x12, 0x1a, 0x13, 0x1b, 0x1b, 0x1b, 0x2, 0x12, 0x1a, 0x13, 0x1b]
def r2sG : List Nat := [0xb, 0x3, 0x19, 0x1, 0xb, 0x0, 0x18, 0x10, 0x10, 0x19, 0x3, 0x8, 0xb, 0x1, 0x9, 0x9, 0xb, 0xb, 0x18, 0x18, 0x18, 0x3, 0x3, 0x3, 0x10, 0x19, 0x19, 0x8, 0x0, 0x18, 0x0, 0x0, 0x9, 0x1, 0x10, 0x10, 0x8, 0x3, 0x9, 0xb, 0x18, 0xb, 0x19, 0x19, 0x1, 0x18, 0x1, 0x9, 0x9, 0x3, 0x10, 0x8, 0x8, 0x0, 0x0, 0x1, 0x8, 0x10, 0x19, 0x9, 0x1, 0x8, 0x0]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x20202000000, 0xa0a0a000000, 0x111111000000]
def goalM : Nat := goal_540 &&& dom_540
def NN : Nat → Nat
  | 3 => 3
  | 4 => 14
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf30e332188142a9334f008c5
  | 4, 0 => 0xfa4f3b19df4ebd4ccaf216bdc1bc9e2aba80964fb0601a70a4075e429ad1e5af91dcaea786753f207c71691a6cb0ad9f4070fc6537f4917d
  | 5, 0 => 0xfe59022be2cc862cde06fcd5d6c30d039dfa85c57ce430df42d5d9c839a061352543baa605d02eb9
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 24
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x59c614041c93024c53
  | 4, 0 => 0x5a4c446a4e047b52245a44047b922482d4947b4e1459c2045a4e347ac4146a4e647b12747a4e5459cc14
  | 5, 0 => 0xf59c28f5a92257ad283a81693991eb49c2af5a4e6503da93a016938100f5a448f5a4e45
  | 6, 0 => 0x7ad274
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf0f0000f0d0f0df0c0f0cf0c0000f000f00d0d0d0dc0c0c0cc0c0000a0a0a0aa0a0000a080a0880808085050f0f505050530303030000f0f
  | 1 => 0xf0f0505
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xf7f7d57eed6e8fb9ffdff7ffbdeefdcfffbfefff7bddfb9fbf3e8bf66330750a74d286b449514a3ffdff7ffbdeefdcfffbfefff7bddfb9fbf3e8bf66330750c7924456690a8d398f2488acd2151a731e090159200830863c1202b24010610386dbba996f572c670db77532deae58c004010008422046040415408948b823
  | 1 => 0x7fffffffffffffff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc085a184e380789bdfebff7ffff7fdd68dd7f8977fef2b84002d00261c02445a335fa25c3fb4ab8df88ef3e7fc77cc001015000718a0980000000000000003907bdc60dc7ec3e1000300018000810601c7708371eb0b800202a000e31413f7ffe7fff3fffbf78df08473e4702783ffefeafff8e75f679fbd2f3d8e3fc3b
  | 1 => 0x677c2d1cff1c0be4
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0xa10181016101210100040003000200010000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked : ∀ i, 0 ≤ i → i < 17 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 17 0 = true)
def wireS (i : Nat) := if i < 17 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 17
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
  | 4 => 26
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf27bfa63d27ad96acb9141e8c0100ed1bcd56fbcb9b963a8b187534cab9020efa3fb4cc09d277db192b6692090815dff8e1ea9ed83fa2bc7801dd4565edf49f85539fef55055ced23b4d5baa34b932c731955eb52da409cd257662be1b70bb5914f6d50606d8a0f2
  | 5, 0 => 0xf4087a7be0c836d4dfc18511c60a764cc3c5b4be9d824dfa9d277db17ca810b76a603d986a5fbd6e5ca6efbe551e2d114dec47604a5e9c75256ff9441a9db4f60650cdc4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x55600766742807106130273208
  | 5, 0 => 0x10300341011111111
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 16 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_253 roots_253 4 s ws hint
  | 1 => checkCutEntry dom_491 roots_491 5 s ws hint
  | 2 => checkCutEntry dom_514 roots_514 4 s ws hint
  | 3 => checkCutEntry dom_532 roots_532 4 s ws hint
  | 4 => checkCutEntry dom_539 roots_539 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_540 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_253 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_491 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_514 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_532 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_539 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_540 goalM u ys) : RunD dom_540 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_540 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
def RootG (s : Nat) := ((roots_540.map (· &&& dom_540)).sublists.all
  (rootCheck dom_540 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_540 roots_540 goal_540 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_540

theorem low_540 : Lower dom_540 roots_540 goal_540 7 := S_540.noCircuit

def dom_544 : Nat := 0xf0f0f0f0f0f0f0f
def goal_544 : Nat := 0xb0a030003010b0b
def roots_544 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_544
def pairsG : List (Nat × Nat) := [(32, 40), (19, 51), (33, 49), (43, 59), (58, 59), (48, 49), (10, 11), (50, 51), (27, 59), (35, 51), (2, 3), (17, 25), (48, 56), (33, 41), (17, 49), (43, 41), (17, 1), (27, 11), (2, 0), (48, 16), (43, 11), (26, 24), (58, 56), (35, 3), (17, 16), (18, 16), (33, 1), (27, 25), (32, 0), (19, 3), (10, 8), (42, 40), (26, 59), (32, 49), (35, 59), (50, 59), (42, 59), (34, 51), (2, 11), (33, 57), (17, 51), (48, 57), (19, 59), (18, 51), (48, 51), (32, 56), (33, 51), (17, 57), (32, 41), (2, 1), (17, 9), (33, 40), (35, 41), (27, 51), (32, 8), (10, 9), (42, 41), (48, 40), (19, 11), (35, 11), (33, 3), (26, 11), (17, 24), (58, 51), (26, 56), (42, 11), (10, 24), (42, 56), (43, 51), (32, 16), (18, 24), (50, 56), (43, 57), (18, 3), (48, 24), (10, 3), (17, 3), (19, 49), (2, 16), (34, 3), (26, 25), (58, 57), (35, 49), (32, 1), (19, 25), (10, 40), (50, 49), (27, 57), (2, 8), (34, 40), (33, 9), (35, 1), (17, 0), (27, 24), (34, 0), (18, 0), (43, 9), (10, 0), (27, 9), (58, 24), (19, 1), (43, 3), (50, 16), (26, 16), (48, 0), (19, 16), (43, 40), (42, 8), (26, 8), (27, 3), (58, 40), (33, 0), (18, 59), (10, 59), (17, 59), (34, 59), (32, 57), (2, 51), (32, 51), (33, 59), (48, 59), (10, 41), (17, 41), (2, 9), (34, 41), (48, 25), (32, 3), (42, 51)]
def r1sG : List Nat := [0x20, 0x13, 0x21, 0x2b, 0x3a, 0x30, 0xa, 0x32, 0x1b, 0x23, 0x2, 0x11, 0x30, 0x21, 0x11, 0x2b, 0x11, 0x1b, 0x2, 0x30, 0x2b, 0x1a, 0x3a, 0x23, 0x11, 0x12, 0x21, 0x1b, 0x20, 0x13, 0xa, 0x2a, 0x1a, 0x20, 0x23, 0x32, 0x2a, 0x22, 0x2, 0x21, 0x11, 0x30, 0x13, 0x12, 0x30, 0x20, 0x21, 0x11, 0x20, 0x2, 0x11, 0x21, 0x23, 0x1b, 0x20, 0xa, 0x2a, 0x30, 0x13, 0x23, 0x21, 0x1a, 0x11, 0x3a, 0x1a, 0x2a, 0xa, 0x2a, 0x2b, 0x20, 0x12, 0x32, 0x2b, 0x12, 0x30, 0xa, 0x11, 0x13, 0x2, 0x22, 0x1a, 0x3a, 0x23, 0x20, 0x13, 0xa, 0x32, 0x1b, 0x2, 0x22, 0x21, 0x23, 0x11, 0x1b, 0x22, 0x12, 0x2b, 0xa, 0x1b, 0x3a, 0x13, 0x2b, 0x32, 0x1a, 0x30, 0x13, 0x2b, 0x2a, 0x1a, 0x1b, 0x3a, 0x21, 0x12, 0xa, 0x11, 0x22, 0x20, 0x2, 0x20, 0x21, 0x30, 0xa, 0x11, 0x2, 0x22, 0x30, 0x20, 0x2a]
def r2sG : List Nat := [0x28, 0x33, 0x31, 0x3b, 0x3b, 0x31, 0xb, 0x33, 0x3b, 0x33, 0x3, 0x19, 0x38, 0x29, 0x31, 0x29, 0x1, 0xb, 0x0, 0x10, 0xb, 0x18, 0x38, 0x3, 0x10, 0x10, 0x1, 0x19, 0x0, 0x3, 0x8, 0x28, 0x3b, 0x31, 0x3b, 0x3b, 0x3b, 0x33, 0xb, 0x39, 0x33, 0x39, 0x3b, 0x33, 0x33, 0x38, 0x33, 0x39, 0x29, 0x1, 0x9, 0x28, 0x29, 0x33, 0x8, 0x9, 0x29, 0x28, 0xb, 0xb, 0x3, 0xb, 0x18, 0x33, 0x38, 0xb, 0x18, 0x38, 0x33, 0x10, 0x18, 0x38, 0x39, 0x3, 0x18, 0x3, 0x3, 0x31, 0x10, 0x3, 0x19, 0x39, 0x31, 0x1, 0x19, 0x28, 0x31, 0x39, 0x8, 0x28, 0x9, 0x1, 0x0, 0x18, 0x0, 0x0, 0x9, 0x0, 0x9, 0x18, 0x1, 0x3, 0x10, 0x10, 0x0, 0x10, 0x28, 0x8, 0x8, 0x3, 0x28, 0x0, 0x3b, 0x3b, 0x3b, 0x3b, 0x39, 0x33, 0x33, 0x3b, 0x3b, 0x29, 0x29, 0x9, 0x29, 0x19, 0x3, 0x33]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x20202000000, 0xa0a0a000000, 0x111111000000]
def goalM : Nat := goal_544 &&& dom_544
def NN : Nat → Nat
  | 5 => 30
  | 6 => 74
  | 7 => 46
  | 8 => 11
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe0663f2f925f8d1f686015ee9855a0ee609f71acdaa4b8dca15d441c9f235bfc789a741b475b9b2ae7e38258751798184edc1928125da6b743577ca6cf7b3c26a8f254461bd689c5a146dee57f98f8d577b37b551ed40ca3dc0cf412c551e612aa4cd8a15f5872b1382dfff111a51810d526a5a0543b1e4
  | 6, 0 => 0xddf781b8db7950efd3ca6918d0514e22cfa3f219c81c5151c0a51e88c029742fbff9fabcbd916c3eb1c33376ae0b80ffad891cd1aa7d7eafa9d8b58ca9450e6ca8abea93a7aa54ffa78dbd319d54ffad9af512d3999e308a995cab48948e9e0091715b768f2f92a88f08ccf889a9368c80bfb1997d68886f7d44e9ed7c942f097bf4df697b3a27e27b0e85e97adc5b6f78c6313b757cc5037317d14d714aacda70af42cf6a28e836681e262b67c86de067c059b86499bfb26260c34c5d9b5540576afdaa54ac6c294e47c7014c56041e489276a13829929533c8943e31c8abd82d623961215c8ce21519e3aa0b4c43bb0abdb1d805ecad4f053ff4f802dc3d09
  | 6, 1 => 0xfd7ca69dfa95c269fa4b2065f3f9d45ef225bbb7f223f341ef2dbdcee5cdca2fe3653bb1e13be9d2
  | 7, 0 => 0xffa8b84cfdd207b7f1474e22ea01995be8c92918d2982310c75c9e4cbb78fa15b2ef4dd7a74c888ca576a76fa312ef809db359149d1f6fec943086d5925c6e2e81729c497bb00366734caeea70e4206c6b848a0060dbd0ff5dd032dd47e1077644c40fa4425b81263cfbeaba34c5507731a80ded2f4793972f3f7f6f2c18e56929dfe903249d61081d7b9c641c2d5a561c2b91e01b70da591b130de61afd6b9b15b3777a134e83c410e5f5460fd568ce0b865eda07ff2057
  | 8, 0 => 0xe4fac21be292339ddd329d31cf7e460ebc640ccdbb341e129d544d896ecbae435bafac8c47833b033d562263
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def SW : Nat → Nat
  | 5 => 40
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | 9 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 5, 0 => 0x1d30b18550142c9144501440b244501d61640350185d03c4501d61340b501c30b244501830b144501a58c144502075858e501d68c2c5501d71959450142c6144501440b184501850e2c450207585d05
  | 5, 1 => 0x1c30b184501a594384575c6142c2601d656510501d69438b501d30b24557585102c2601a50b144501a5102c4501c68c2c4501d6103c75016306144501640f184501858f3845
  | 6, 0 => 0x75850b205601d71a30b579d718594685d61440b671850b284685d69651068dd616305675c61650d691d616510601d6163ce575c616512601d6164d05758594205675c6164d0601858c14450185903c45
  | 6, 1 => 0x1c60c2c45617594404675c616503601a594404585d71850b671a594404661650b144675c6144cb66165102c4601d6942c557585d440b601c696304501d69440b585d71a594675c69440b671858c2c46
  | 6, 2 => 0x81d71859067185d650467dd71850b681d616505679d71850b68dd6164d0601d69650e5718594204601850b144575859438b60185102c457185102c4675c6165016758594402601a59414457585d64506
  | 6, 3 => 0x1d6963055718595304675858c2c5675c616300675859440768dd6175106018594384585d61640f68dd6142c568dd61440b689d71858c6020758590501d61438b58dd71830b675c616502675c60c2ca6
  | 6, 4 => 0x7185903c467585944c5601d61740f501c6942c4561650f144601d60c2c558dd61650e67585941406758594400671850b2046
  | 7, 0 => 0x7585102d4085d718594601d7185102d8075c616513600075a59415407185943c4600075c60c2d407585d6510600075a5944140718595504601d71a59441807585942c5601d6165102d8075c616500675c6165102dc001d71a58c5
  | 7, 1 => 0x75c6942d407585943c5601d71850b218075c61654c602375859415808dd61651068dd71859441c001d61650e502375c616318075c61759460006165051140018594404501c616510118075c616508600075850b154001c6163045
  | 7, 2 => 0x21758594418075c61630b602275c61651808dd71850b601d71850b29a375c6d8594702075c616518001c6142c458dd7185944dc001c696504500075858c154001d61640f501d7185903d807185942c46
  | 8, 0 => 0x1d616505501d616510575c616510601d71858c575c61650f675c61655468dd718594601c616504501d71850b501d71a594575c61650b6
  | 9, 0 => 0x1d7185945
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8080808080808085050f0f05050f0f50505050707070750505050505050530303030303030330300000303000030003000300030020202020202020210103030101030300f000f000f000f0000f0f00000f0f00000000f0f0f0f000000007070707000000005050f0f000000003030f0f000000003030303
  | 1 => 0xf0f0f0f03030000f0f0f0f02020202f0f0f0f00000000f0f00000f0f0000f0f00000c0c0000f0c0f0c0f0c0f0cf0c0f0c0a080000f000f000f000f00e0e0c0c0e0e0c0cc0c0c0c0c0c0c0cc0c00000c0c0000a0a0a0a0a0a0a0aa0a0a0a08080808a0a0a0a08080000a0a08080a0a0808a0a00000a0a0000
  | 2 => 0xf0f0f0f0e0e0c0cf0f0f0f0c0c0c0cf0f0f0f0c0c0000f0f0f0f0a0a0000f0f0f0f08080808
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2635289421100c3004042892830afbfbddebcf6fcfffbbdb7affd6fcb6fdff7f59cad36bdeefe3c7bb7bd36d5cf1fb7b59cac36bceefa3c33a7bd26c14f165d4810014081420524df3821509782525040100100014004204930001095820000000000000000000000000000000000484800014001000500cc1800501680461d081000408042012497282140830257dfd8350df5cf6e05e5fffee378d7ea7dafa8c234f2cc93e19db60f6d494a64d0e273296b1b17a4564a68d416b274d420e27108291215a456086894143254c400a23108281214a4520820841422404400e260002112058044086814041054c4004040000100010004004810001014800
  | 1 => 0xf5dccd695e4e95badb5df3be95d9fabdf5dccd695e4e95badb5df3be95d9fabdf1d8cd694e4e85ba9b5972be94d8b2bd250573dcb0d336c1e6249f092b6b59b2210173dca0d326c1a6201e092a6a11b29a2b7effebf7ebdfadb20c7deaf687da90086e7d6ad6a19a8d30043ca8d2839a82027caf20a3091fa1a00011c87281589e2f7efffbf7fbdfedb68d7debf7cfda9a2b7effebf7ebdfadb20c7deaf687da000172dca0d322c1a4200c092a6201920484a6353c9431105c3cc5842d93eb0e0080a6352c9421101c3844842c92a30e0080a6352c9421101c3844842c92a30e04042635389431104c3485042993cb0a04042214309030004424850029034902
  | 2 => 0xfffffffffffffffffffffffffffffffffbfbffffefffefffbffb7efffefeb7fff1d9fffdeedfa7fbbf797ebfbefab3bff5dcef7d7edeb5badf7df7bebddbfbbff1d8ef7d6edea5ba9f7976bebcdab3bf
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc1ef202000009a12bc205d7d209207da5e00ffffff28deef7fdf2040f7ffb4412800dfdfff3944ed42ce2000df6d18010000dfcaf32044ed42482000d36c10013e10dfdfffff65ed43dfa282df6df825201002c820d765ed4000a2820b6858243e105c0d27b305cd43dda280c860b8013e1000150cdf2100019782820c01e8241e00dfdfff2844ed43df2000d76db001c060a3f2d84cfa3090225922378d46a65e00fd37df289a023fdf0040f497a4416800bbfffd19de667cc600407fbf0c4028009bdffd19446440c600005f2d08004800bbfffd08de667cc6004077bf04406800bbfffd19de667cc600407fbf0c4028009bdffd19446440c600005f2d0800
  | 1 => 0xb7ff46c822f765fdc339ffbf8b68fbbfbfff44150eff219983bfffbf8c41fbbf97ff440002e621998339ffbf8040f3bfa1ff02c820d765fdc020ffbf0b685bbe81ff000000c621998020ffbf004053beffff7c2d27b39fdffffdfffde8f2bfdbb7ff440002b301998339ffbd8840bb9b3f9f5c0d27b305cf6fdda6ddc872b959e1ff202000d7bb12bc20dfff28924ffec1ef202000009a12bc205d7d209207da81ef00000000001080205d3d0000039affff20350cdfbb12bdb7dfff2c93effed7ff202000c6bb12bd31dfff2092e7fe97ff000000c621108131dfbf0000e3bee1ff202000d7bb12bc20dfff28924ffea1ff000000d721108020dfbf08004bbe
  | 2 => 0xf7ff642002f7bb9bbf39ffffa8d2ffffd7ff642002e6bb9bbf39ffffa0d2f7ff97ff440002e621998339ffbf8040f3bfb7ff440002f721998339ffbf8840fbbfd7ff642002e6bb9bbf39ffffa0d2f7ff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1083000000084140000004208000000210300000010810000000840400000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x30840000001841c000000c20c0000006105000000308200000014420000000a20a0000005101000000208480000010420000000820e000000410500000020820000000842400000042100000002107
  | 2 => 0x6884000000344040000018212000000c1050000005083000000284100000014206000000a102000000508080000024404000001020c000000810400000040818000002040800000102020000006109
  | 3 => 0x2488480000124420000009220e0000049105000002408200000048414000002220a0000010105000000708480000038420000001c20e000000e106000000708280000038410000001c204000000e101
  | 4 => 0xc01102000050308140002018412000100c205000080410200002120810000102440a000080520100000688828000023440400000a220a000004d1080000026882800001344100000098212000004c105
  | 5 => 0x140110080008018818000309a40800018492090000c2490280006048814000301c412000180e2050000c0710200006030824000301840a000180a2040000c041020000600882400030044100001802205
  | 6 => 0x1c041020000e020808000700c41000038052010001c021020000e008824000700441000038022060001c011028000e0088100007004402000340820400014029008000a010810000500440c0002802204
  | 7 => 0x24061028001202081800090104080004808202000220610280010134810000800c40800038492090001c249040000e124814000709040800038122050001c051030000e02881000070144020003808206
  | 8 => 0x9a01102000490488140024818412001240c205000920310400049008824002480441000124022050002c0610280014344814000a0a240a000504d205000280710280014018814000909a408000480c209
  | 9 => 0x1a802902800d112081000688104080034404204001280310280090018810002a82440a0015410205000aa0610280055008814002a1a240a0015011205000a2081028005102081000268144080013408204
  | 10 => 0xc09a091828600e124c14300702460a18038063050b0180318485808038c102c0400c60816020043040a09a0418200115030814008a80c40a00454042050022803102800d4144814006a02240a0035006205
  | 11 => 0x8c80806182b6011124c15b00880c60ad8014123056a8080418226006048c15300301c60a980180c3054c00c0118296514030c14b20600860a580440c3052a8100218215002038c04320301860a1835451305
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 60 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 37 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 5 32 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 37 → wireOK i = true := (range_split wireChecked_0 wireChecked_32)
def wireS (i : Nat) := if i < 37 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 37 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 37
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
  | 4 => 3
  | 5 => 140
  | 6 => 831
  | 7 => 351
  | 8 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd095881e8e67536a45d4fcca
  | 5, 0 => 0x6b1591446ac402e1694059d268219f8e674ac350628474a060dbd0ff5d699c4d59dd672b59d8909c57b015524f8988db4f84b24c47351e01451a749944c40fa443cd1e0442b6a311425b812641e3415441ba07983ff07cc83f4c92823c62294b3be89cb83b5d17523b5840c33823908831a80ded30ee0310301d05882f9aa15a2f4793972f3f7f6f2c6d48c22b279463283c3f0c2537f2b125078ed124214c562362f17b204a67f01de1d9721d7b9c641c2b91e01b130de618e0b14a18778e8b166af61c15e789441550bcce12dc6565110b812810db1d4810a783470f99ee600f350b180f0260ba0dd4ce880d2e66390b27f4870acdebe30ac5d7bb07ff2057
  | 5, 1 => 0xeca7a4aeebcb2181e86a94b2e7445fbae68c5b48e416880ae2c4ddfbdc0d00b1d88aa6dfd6b5a5a9d317ee31d1d01faccfef02f3cb3bfa46c8639ebfc8152ca7c7e08f28c6d0d737c56ea528be2341febb78fa15b5b85e51b3e8bb1eb34fcfd3b30a8f78b2a465aeb142339fae0b80ffa9e34ee6a7d46140a74c888ca576a76fa37ed5d6a36e116ba312ef80a29c5c9aa1523242a03be244a033ce1c99bdf11e96ff5261943086d59062d41f8d5dc8448d1fe08d8c9dc89a8995e11d890f751d869a625b85c9023884b20f8d836073ba812103dc80fcffbb7c5ca4ee7c1551b57b3da1457894bdc776ec582070859e04704c862b6e09d8b46e0502256d2c915f
  | 5, 2 => 0xff51b180fdfe4200fdef7f71fc7b11befc1a7e3bfbff0b33fab8ccd1fa6dd26cfa4b2065f927b0f8f7b1ea2cf535f582
  | 6, 0 => 0x12ca814d12b7d98b12ae272a126c4ef7114ebebd10e5f54610bc507b10975659104786800fe5cde80f0260ba0ed801db0e572a460e3d7d120e38a6830e339e6a0d6ebd470d6cd2af0d2e66390d01b8e00caa99c80bee9bc80b70506b0b5cba0f0b2394eb0ac5d7bb0abdd26a0a91ce750a18841b09c9fa190944461d0932ad82090c8210087578340861c359085cecca085543ec0855235a08293ff7081858e007ca2ea70713462506b4a157068f37db063ff75905f8c1fb05a1b35d056cd5c00566414f04c21b95046f30c004618c3e03ecae35038420d2032722fd02d7667a029bc833021acd9b021146ca01bbb1ff019d6148010a35cf00c36b0e00957d07
  | 6, 1 => 0x222715d52218345421b99f9d2157b653214a03612148cd0b207e63751fd327d51fc69b7f1fc4dd9d1fbe87571f892b981f5dfbd61f51111f1f30f4751efd7a611eb258871de8f2771dd968d71d8efdde1d87617d1d70b7a61d5f1f0b1cd430061c64604d1c5833ac1c311d641c2883c71bfcf6761be7f8f11b74ee211b7453bc1b70da591a6ba18819de084b19c88ee619b0f3de197f6a73197221b919692a4218a2cecd181c05f817d60924177579cd17009bc416871c301675d0fd1614bd5015d2c02015ccc0cc15b7c9ea1598d2d6156b9b881565c29f155028801524e27914d1052f146df2b7141e8db21409ea1e139c3db2134e83c412f44c1b12edf1a3
  | 6, 2 => 0x39ed16893963800b38f3410c3804c3bb373ca021373604d83652e20036466881363d7ee13628cd653589534f3543178c34d5a15434c55077346ee1de33a35d7533656e8432da890e32a52d4f326d12d631dffa6c3164dc4f316005c0314f1b0c30fce0063096787d3084a535307b20c230146a7a2f0c0d762eee9dc62db8c6b32dabdbfc2da3d0452c860f482c4877812aa15e8629e43b7329d664f229c8286b28fd76b82838d008283685fa282aa33727e1edf027ce028827882bf82725ebd5270243ca2699a8ff2623056925e27ed325c214b92529cf2d2524740924e8c204249d6108248bbf1a24235ad223b7490b23af95f123899f8023826cce22b7b585
  | 6, 3 => 0x4ff654164f71fcbc4f674d0d4f44acd84e8861714e26ebde4d6dac684c6505174bcf5e0d4a52068f4a1a015d4a0f37594a014d2849cae6e449981d4c497e799e496e22d54966cf8f48d48d6a48564317480b13b747b56ecb47833b034766bdaa46ee0c2646b74b0446b1e774462120fb45da399c458662524586417e4528e5eb44ba6af14478b1b04446364143b5884d43306c3142ab7d4b4208fff341ee819d41b1dcdb41a37f50418fe6e0418d5c5940c7ddb3408ebacf407294bb3fe170503f6479383f357ba03f2995d13e55f1e13df499f43d8aed583d8a7e9e3d8976753d7843cf3d5622633ce266873cb40ec83c6f80a63c19786f3c0e5f793a400338
  | 6, 4 => 0x6365cc7962b6959e62834ec4626757bd624ff91362461ea861d22e4b619a1df16186d2715fb324ef5f7205d55f482d8c5f4337ec5d2b39105d1e3b515d06a59a5cf8f4955c97c29a5c92672d5c88417b5c82b4a05be3ad045bafac8c5b6d2d125b28ab6a5b1a7daf5b08dc075ade58fd5aa561f85a0a914f59d2667e583cd37a583b2806570c62ed57039b385702bd7b55ef10c855de4e64556ba3f055026f2c54b253e854b1f7ad54ae349f54a95e1054a8fd2554a3d46f53f1b4a25386824a537e45e4537270e75361ed2952d8538252d4ee95525ee2945249692f51a864c7518b372d515ad8e751109bab5105c44d50ed62af50a5782c509bf22f5067279d
  | 6, 5 => 0x78a5c83877e5538177bf2040774eaa5877251d5f76ec5820769705a375d6fcac753a7abb74e61bda74d6d54e73abba75739258e17358d2ab7204bd8871ede9b7718cc1b471053fa570b4b304702fb8a07025b56a6fabb0296f9eb6576f9c2f0a6efe234c6ecbae436e6361866e44ad216dfa5ab46d462ac06c64f1c06c14712e6c131de46b83e15e6ae2f22c6adaada16a970b926a963e49698b69ea68dfadc368de693668daa62868d5cf9968c47544685ad7f567aab76d678ce7bf67047b9566ab59c6668d63016687703a667887886675dab86671aa26665e3fb0665d43a66635d6ce661f6d8b6521c88b64c951ca646c32f364091ba863cd48506392aeb7
  | 6, 6 => 0x8d3c06a18cf17c328ceffafd8cde57258c5eddda8c11c50a8c01d3f88be232f28bd5527a8a001e7389e0929689a9dbc0897e4f4487d883a08798d887877ec0b9877dd29587780418875e1704874c40ca86ae5a9886312f11861a5b4085626b678501d746846d338a8466ae918440437f843c374b83c909c283c8a0938373c85582b8141b82a9e1d48225c3c881dafe9481ca187f81ba3cd58172bcdb81729c498130fb4080e9ba738061e1bf8012ba567fe38c407fc20bd97eb9964c7e6600e87e0ef7797df255ae7daa2bd87d0c1f4c7ca76ba17c27d5d37bb959487b9be9987b67e0d57a511c177a238b6579dc0d6e798dabdd79335b1a78ff942178c15956
  | 6, 7 => 0x9ccc103a9cc8bcd79c1f488e9c1bdd469b8c8cc29b6745359b1bb5e89aec712f9ac345cd9ab4da3e9a9713e89a6842819a602e5999ba77bb994fa1e1992e48cf98d51edd9823176a98122c489811cc3797583902975024da973dc8a8973a101497342ffe96ff526196510d269607701d95fb970795f68a0895f5af5795ba88ec95a56d38958f1c44958d0fae9575ac9b9560084d95377d7c948ebe92948e53489481bb689462ba9d944cfcf79444e8cf93fd14dc93dfc3e19391f76893891a779374a8b292f779cf92e607d592ce6ccd9257979f91e6ed57912db88d90f382139092f2bc901e14b38fa740fd8f97c61e8f5fb4df8f58897b8ed55aff8eb64bc5
  | 6, 8 => 0xb0249487afe4be8eafdcf8fbafd0a0d7afab2d67af2254e4aec4585bae3a459cae341e43ae2a69f2ad7c3010ad6bb3f9ad44cf42ac76398eac4f88f3ac3e3dc0ac048e53abf801fdabf16d8cabcd8933ab8a8bc5ab6a3a31ab049e5aaa6c2691aa1a58f5a9e6fa75a9bb8dcda967b509a964fab5a92371d4a91798bea9128bbfa9045c26a8774d0ea8680696a85a99e8a8298665a760ea86a7151affa6aee591a6a51c2ea5b8e519a54019c9a4eb136ca4581546a3e7da8ba2e32592a26474a6a1ede45ca08b4f63a0816f1ba01711039f8555de9f4f97769ef154319edf8da89e3ededf9e3d16699ddc4ec19daac0cd9d825ee29d544d899d1f6fec9d0ef024
  | 6, 9 => 0xc3d9274fc399a3f2c3388216c335e68fc3346c33c319ef88c2f0e68ac266b725c1836e93c17140cbc0811a67c0249da0bfd4c3f3bf20900abf0d6f43bec18a79be9aa109be8c4c8dbe863be8be3a0d86be188be9bde482a3bddaeb48bdc6ae1fbd998066bcd78f84bcd50dd3bc6e3968bc640ccdbc58fbfbbc4c0229bc2eb8d0bb7bf425bb45881cbb341e12bac25656b9f37692b9e556a2b8bf89eeb8b8f57db88784bcb6d6d500b690e62fb61e3bbbb61a55e5b5786235b564f223b430ddafb3f7a87bb3b99276b3b1c767b358a598b334bc0cb30fd614b3023221b2e322a0b2a465aeb22e113ab1591820b1518b80b15103f8b142339fb0c6c284b07a9422
  | 6, 10 => 0xd635f13fd634335dd62f5cced62ddd17d615546bd5afe01cd5a04a35d582b8dcd568b773d4cac705d4790524d459ef53d3bc4a13d35a4ce8d315fc73d2f0c5aad2502e8fd166b129d161da9ad15b4089d15a4c69d14860ffd0b2de2ad0ad6df5cf7e460ecf5352afcefc1b7bcee91731cecf0dfdcdc14d5ecca3fb39cbfc7fe9cbc142decbbfc493cb66e21ecb4cee2ccadd4877cad871e8c9f28bffc9ace7e6c9a4d3bec913cd05c911c1ecc89fea0bc874b9f9c86fe36ac85d4f38c827051ec75c9e4cc744cb3ec73faf83c73372eac6d5942dc6d48c04c6d0d737c587f1a7c56ea528c5597508c53b332fc4d72105c46f6240c46d05afc44f8164c3fa3775
  | 6, 11 => 0xec6c4d92ec690b7eebb26d4cebabd8dbea899a93ea60a4e6ea5bce57ea36db3cea064b7de949decee90a349ae87ca502e760f263e74a6bf0e72c1095e62f5a37e6150332e58ca685e54e18f7e519465ce4fac21be465933ee3c6cbb9e35c799fe2ed5588e29b333ee292339de1fd04c0e0fe902ae0f80baedfe30ab0dfe1b766dfbffcf0df795fb5df09ba00df04e371df00234ede9e3e57de435dc6de246280dd5ed9fbdd329d31dcc0d575dcad02b8dca93faadca12b82dc9c54f3dc7127e8dbf1963cdbecbfaddb93c9c9db8ef33adb834c05db713cc7daec4641da494ac9d9d72340d9586003d897eb4cd8966b95d88aa6dfd85a42ffd7745f4bd7024a1f
  | 6, 12 => 0xffe05e8cffdd7895ffd84a64ffa8b84cffa3ebfcfea1a751fe32bd06fe1f5035fdfed752fdd207b7fdc187effd77d00efd36a623fcdd6e70fcd1e059fcc6e7fdfc80537efc141f36fbe52acffb6c4898fa74dff2fa6f5757fa5e597ff9ffc893f996c049f9725b3af8daae39f8d8f5acf86d28c7f82d33ebf7b1ea2cf79c10a4f77ee79cf6478868f55e3373f5460c5af54135cbf5155268f4eb89f9f4e01087f48c7e6ef2f6f83ff2f5a4f5f295616cf220e528f1f08148f1173460f0f5ccfcf09d9971f068c24ef042964ef006c2f6efc03b52efbd2d39efbb64c3efb856aaefb47e92ef8cc959eed4dc10ee8d3e7eee0033d0ecc45cd5ec94cabd
  | 7, 0 => 0x2784bbb726e50d0f26ce869c2654ccfc2652d62d25991dde2522e7722476f5f62474b238240767322344c37d231b176622e0944b21eb28ab21c695812169762d203987721f67255c1f65d2121dfc70dc1cde1e181c311d641c2883c71a7060ed1a14885b1a053ebc19c88ee619c45e5418e499a018dc7aaf181c05f817fbc88f177e87ac175bcfd6163fe2eb161143ed15ba0beb14ecd21f1468f87a11fc396a10ed2df11041971e1036f8d60fbd3f360f0260ba0e7b5f980e6d31dd0e310d2b0deeed580bbf8ee70a435b1709310292091bc92c0911589f090c82100874fc7307e169e4074316e906b4a1570564f2f403eea65d02ba013b029e0a340259b6e9
  | 7, 1 => 0x4ab5f99c4ab1230d4aa2d90849860ae1495a244b494e4b3549493e3648c860c948534c1b47979cfd4721669146dbcea54638bc0345ef97904543429c444636414442ab3143e9a7ca43e5a6ea4370c8e142ab3da94238069140d654c5408ebacf4042af2b3fa6660a3f6479383f2806a83e9b48293e7591563d5622633d45a29b3c55fb053c1cffa13bc27ef03aeb8cb53ae318bf3a9ef4f83983e33f396d0f6e385ec8e537b9a1d8378eeb79373604d8371b54c1370b87d335db991834c5710934996d143483af6e3416765831bbbe5531591f8f305ed37a2f0c0d762dd52a4b2d67b4132d2ec19c2c4877812c1b9e9a2b11d46e2acf4e2b29ac770a299f5f70
  | 7, 2 => 0x7cf787ec7cdff2217c6681337a238b657a0369e278c159567797f180766ca3b675d6fcac75b96b5374c3f4f974be4a5f748c7dac73f2fc8a73277821721fbe9c6ded187e6d380ad069e39a5d69c0e251696d0a136895ca256890f396670c46a467047b9564a3b826640fd9c6636b1eaa63526a756319122062227bba61a4e5295fa23d215f90f1ee5f5742815f4ab62b5f4421ba5edd3ff35ebcee5f5e119dbf5d6d0d235d39aea35d0e41fb5cf4d2525b7c3a935af908cd5a1c091958f63c6557da183756c9611c5599726154a8fd2553de039153912085523241d6518fca9750fd74fb50d7a08f501b71054db2e2874c80fcfd4c2eb4744bc13e3c4b9dde8f
  | 7, 3 => 0xadcb6826adb9122bace314b5ac759e7dac2d6267abc163c1abb325faab45afc2aa1a58f5a876d14da744ebc3a62f7472a5a38837a566c7cea4a5e337a3f04d9fa3954a7ca30e18f1a30732c0a25b8bc3a1d413bfa15648f7a01711039e99734f9e27559d9dae82859d790b7a9c1bdd469c0c5c279bc0aa169b069df19913292697e33a6b92e607d592cc13e39257979f91df4387912c7f73907948c5903d756d8ff3dfb08fef09218feb42498ec3f0f58dd355718d65df398cfcd7c28be91fc38bcce9078bc0cecc8a9449448a8f72b58980914589645a898902944a8749fe0e84d4feab84ad00978420fad982fcbece8114018c7ff6af677eb9f2877eb9964c
  | 7, 4 => 0xe021f484df9b2bafde77c2f7ddc13115dd36efa1dceac13fdc502ae6db9ef9bed9ec5d2dd929f383d83b7632d7bb76b2d7735298d6dc53aed6572792d5d527d2d579ca03d50c53cbd48aa8d2d3d117a3d3113b85d2dbdfc6d2a3c54dd23793b9d21de9c2d1d8a209d0c36bd4d0b1d339cf1251a3cdef792acdb1a519cd442ee1cbf582fbcba80f32ca6f9eefca1aedeac6d05b76c59e75ecc3c051f7c22ab609c1c86a5bc1a9de74c0b515ecbffd4df6bf94ae4dbf67a6ecbf414ff6be913716bda93293bc7943d8bc5f363ebad0695ab9e1b98ab9a07a9fb960281ab7fd9d69b6097297b5ee7c61b3e83135b32afe92b1857134b1720463b0895a51b038cdb0
  | 7, 5 => 0xfe8f0ff1fd61eb87fd1d9b12fb04c917fa4921e0f61500dbf5a25667f4e4e716f4e01087f3b4f85bf39a6816f26a795bf1dd6eadf12da906f0dd32ccf0dc2aa3effdba4befa8af33ef6113a7eab7ce76eab2f7e7ea88b906e987dfbbe7ec2142e444800be3d75963e3671ea8e1e88f52e178226be0fe902ae0842ea5
  | 8, 0 => 0xff8168a2ff13f26aebb17d13df9b2bafbc5f363eb5f0be62a967b5099374a8b29113e54389a9dbc07d6da2187a230fa478f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf3104786800f0260ba0d6ebd47
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb2abab
  | 5, 0 => 0x4d902f5e240087487c638f6e657c5f7423aa7f5f8004067d4d6e6c695863bba94955574d486d510865726f76508c80006168922577895632b0054db97c66b888
  | 5, 1 => 0x6e730156222208bdad308d7eaf1b7c56be0aac4d5a738d701b64aebf6ebc8e6736a84c542268537eba5b1fa74f1b00a9532a65247160b3b67015b16c0d7c5f91
  | 5, 2 => 0x48118b8d48b4224bb580b727
  | 6, 0 => 0x4d250d1a30551860471f055c5427274b1904544d4f5304184b532b540922893e502e2226180a534b7d44490a2e3142575310328f6679603048182f0131714b20
  | 6, 1 => 0x542d542702215760664b530a6b53570a27121a2716511f63463e7449156311259718917f22180d72487607906f372e25340a6c074808940b3e622e0226583698
  | 6, 2 => 0x24283030329b0b25012e27727282110f376f306f04222e7d2d261f365f872a300a082458286527021f22082a3f7a60179d57272b249a4b0a854a090120570406
  | 6, 3 => 0x253654222d253f602832224f4b202d699c2286039f573c1f3f251802181b1f0f2217a208719f070a7795664830930f20748a8008027d574f161c0f658d362022
  | 6, 4 => 0x362572570b1e0b2008442d27346603847910368a200a1c225320070a2b44032502729d7d2b6d340a3778316ca56f2325319d52272d2b8d110a7d41097d665612
  | 6, 5 => 0x577765286f01015b9e228b161b9e788a0111521b8407208d083a416f3002221f5d4b089a2e52533f5931652707313d7b0a2e010856542204274f0d8b1153016c
  | 6, 6 => 0x20205322186d2b2d1da13738182e53222730364f345952758d21176b4f44569d2031603e229d1d824f2603594f4b8e01310756206f281e542d1f7b4f72532783
  | 6, 7 => 0x11546da0342d1f2e076f2d6653078156027880186653184642570c1f1b2260187d63628b542d3403415766533d364b4839535a026781111e5d570499a154351e
  | 6, 8 => 0x11721204412720021f9d6f2a1846590a54575329570a0d6fa30a5f43233632351a0a4f241e6f1f7a6c6c0a9216274689630a0767182d341b6b4f790a92455a75
  | 6, 9 => 0x750a0860314f2d02770a2a461d726f1f2f7d300a2454309212719c08141e202e53354036026532244b79510f5f3e800b22540a0a0a20265f182d6609533e300a
  | 6, 10 => 0x662218537a6d31311204040a3660373496220a921d07122d0e464b121f571b7d2e095c18286392691f1d071618180b16a422440772600a5d1f3727074d6f9a2d
  | 6, 11 => 0x533f723e79220a92186f3e2d0f8f26374a07272e33372d0b7d5c2c2d4e81118f340a285f2409031b4b2c366a300a0a3e222622182722124d024f895436111709
  | 6, 12 => 0x69021fa60f300a5c20504a301f2b51913003354b2562906a30224f1f272e4f4d2b2591020a4f158803089030712722361f37573022300a300a1554352d5146
  | 7, 0 => 0x1306423b173b081313123b0202022e133b08421f24373009131b2d2a3b1b3e0924241b0732092d24173b0941052409011f2e213624020a42020912422d2a1b42
  | 7, 1 => 0x22e24020804073e242408183a182407420742322a240109242136061f131c3b1f410a24240d37121b440d1b2d0141061b0d082d2e09071b1b0d1f1730010721
  | 7, 2 => 0x80106014208080d020201022008061b443011012702212a01243b0213023b0137012a32243201010901271f07080a04011608020102040d013b2a242d1b1b01
  | 7, 3 => 0x84413130d0a3b3b201b20021b1b04083201011b02021144030102073f2e1b133b20012720081b01010109074242162a082001012408361b130624023206093f
  | 7, 4 => 0xa33081b300a08013201011f043220032a2a09322401244242131108020124241802020a1b201b3f0a2a1b0d131b240a16080e0124211b2006180908013f0820
  | 7, 5 => 0x2d0d0942071f0602180217410913320d3b0809020a04021b1b08273e160142
  | 8, 0 => 0x4040408010408010409010409040404090904080501
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 11 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_68 roots_68 4 s ws hint
  | 1 => checkCutEntry dom_257 roots_257 7 s ws hint
  | 2 => checkCutEntry dom_334 roots_334 6 s ws hint
  | 3 => checkCutEntry dom_405 roots_405 5 s ws hint
  | 4 => checkCutEntry dom_493 roots_493 8 s ws hint
  | 5 => checkCutEntry dom_494 roots_494 9 s ws hint
  | 6 => checkCutEntry dom_518 roots_518 7 s ws hint
  | 7 => checkCutEntry dom_525 roots_525 6 s ws hint
  | 8 => checkCutEntry dom_535 roots_535 7 s ws hint
  | 9 => checkCutEntry dom_540 roots_540 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_544 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_257 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_334 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_405 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_493 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_494 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_518 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_525 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_535 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_540 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_544 goalM u ys) : RunD dom_544 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_544 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_24)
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
private theorem z6_72 : ∀ i, 72 ≤ i → i < 74 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 72 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 74 → Z 6 i = true := (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 46 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 22 24 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 46 → Z 7 i = true := (range_split z7_0 z7_24)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 11 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 0 = true)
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
def RootG (s : Nat) := ((roots_544.map (· &&& dom_544)).sublists.all
  (rootCheck dom_544 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_544 roots_544 goal_544 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_544

theorem low_544 : Lower dom_544 roots_544 goal_544 10 := S_544.noCircuit

def dom_545 : Nat := 0xffffffffffffffff
def goal_545 : Nat := 0xbbaa3300b3a13b0b
def roots_545 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_545 : Lower dom_545 roots_545 goal_545 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_544

def target (x : Fin 6 → Bool) : Bool := (13522676909240040203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [1]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_545.testBit r.val = true →
    roots_545.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_545.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_545, Avail mask256 roots_545 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_545 hfan 0 roots_545 roots_545 rfl hsup0
  set out := (execN C.gates roots_545).getD C.output 0
  have hout : out &&& dom_545 = goal_545 &&& dom_545 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_545.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_545 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_545 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_545).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_545)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_545).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_545 &&& mask256 = dom_545 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_545 = goal_545 &&& dom_545 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_545, hd63, hout]
  have hncT : ¬ IsConst dom_545 goal_545 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_545 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_545 roots_545 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_545, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_545 roots_545 0 roots_545 from rfl) hwsD
  have hL := low_545 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126544__k11_aux

theorem PEqualNP.Outside.V_meta_126544__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522676909240040203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13522676909240040203 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126544__k11_aux.upper, PEqualNP.Outside.V_meta_126544__k11_aux.lower⟩
