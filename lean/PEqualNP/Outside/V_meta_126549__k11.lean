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
namespace PEqualNP.Outside.V_meta_126549__k11_aux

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

def dom_246 : Nat := 0xa000a
def goal_246 : Nat := 0x80002
def roots_246 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_246
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(17, 19), (3, 19), (17, 1), (3, 1)]
def r1sG : List Nat := [0x11, 0x3, 0x11, 0x3]
def r2sG : List Nat := [0x13, 0x13, 0x1, 0x1]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x30303010101, 0x111111010101]
def goalM : Nat := goal_246 &&& dom_246
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe3b93c413067b69504869954
  | 3, 0 => 0xe3b93c413a4aa87804869954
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
  | 0 => 0xa000080008200020000a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 20 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_246 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_246 == dom_246) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_246 goalM u ys) : RunD dom_246 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_246 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_246.map (· &&& dom_246)).sublists.all
  (rootCheck dom_246 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_246 roots_246 goal_246 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_246

theorem low_246 : Lower dom_246 roots_246 goal_246 4 := S_246.noCircuit

def dom_256 : Nat := 0xa000a00
def goal_256 : Nat := 0x8000200
def roots_256 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_256
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(25, 27), (11, 27), (25, 9), (11, 9)]
def r1sG : List Nat := [0x19, 0xb, 0x19, 0xb]
def r2sG : List Nat := [0x1b, 0x1b, 0x9, 0x9]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xb0b0b090909, 0x191919090909]
def goalM : Nat := goal_256 &&& dom_256
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xea685472d0a022d659faa690
  | 3, 0 => 0xd0a022d659faa6903c6f49a0
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e282
  | 3, 0 => 0xe220b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000000800080020002000000a00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_256 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_256 == dom_256) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_256 goalM u ys) : RunD dom_256 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_256 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_256.map (· &&& dom_256)).sublists.all
  (rootCheck dom_256 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_256 roots_256 goal_256 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_256

theorem low_256 : Lower dom_256 roots_256 goal_256 4 := S_256.noCircuit

def dom_264 : Nat := 0xa0a0a0a
def goal_264 : Nat := 0x8080202
def roots_264 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_264
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(25, 27), (17, 19), (11, 27), (3, 19), (25, 9), (17, 1), (11, 9), (3, 1), (17, 27), (3, 27), (17, 9), (25, 19), (3, 9), (11, 19), (25, 1), (11, 1)]
def r1sG : List Nat := [0x19, 0x11, 0xb, 0x3, 0x19, 0x11, 0xb, 0x3, 0x11, 0x3, 0x11, 0x19, 0x3, 0xb, 0x19, 0xb]
def r2sG : List Nat := [0x1b, 0x13, 0x1b, 0x13, 0x9, 0x1, 0x9, 0x1, 0x1b, 0x1b, 0x9, 0x13, 0x9, 0x13, 0x1, 0x1]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303010101, 0xb0b0b010101, 0x111111010101]
def goalM : Nat := goal_264 &&& dom_264
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfdb105f5
  | 3, 0 => 0x9718b9f117a66142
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
  | 0 => 0xa0a0000808080820202020000a0a
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4d33b2cc4d33b2cc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2b0f2b0fd4f0d4f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x48656436
  | 3, 0 => 0xb18eb44948656436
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
  | 0 => checkCutEntry dom_246 roots_246 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_264 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_246 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_264 == dom_264) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_264 goalM u ys) : RunD dom_264 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_264 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_264.map (· &&& dom_264)).sublists.all
  (rootCheck dom_264 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_264 roots_264 goal_264 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_264

theorem low_264 : Lower dom_264 roots_264 goal_264 4 := S_264.noCircuit

def dom_284 : Nat := 0xa000a000
def goal_284 : Nat := 0x80002000
def roots_284 : List Nat := [0xcccccccccccccccc, 0xffff0000ffff0000]
namespace S_284
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(15, 31), (29, 31), (15, 13), (29, 13)]
def r1sG : List Nat := [0xf, 0x1d, 0xf, 0x1d]
def r2sG : List Nat := [0x1f, 0x1f, 0xd, 0xd]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xf0f0f0d0d0d, 0x1d1d1d0d0d0d]
def goalM : Nat := goal_284 &&& dom_284
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xafbbe55c674a5a6037de5421
  | 3, 0 => 0xafbbe55c674a5a60294f02b2
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe220b93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xa000000080008000200020000000a000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_284 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_284 == dom_284) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_284 goalM u ys) : RunD dom_284 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_284 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_284.map (· &&& dom_284)).sublists.all
  (rootCheck dom_284 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_284 roots_284 goal_284 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_284

theorem low_284 : Lower dom_284 roots_284 goal_284 4 := S_284.noCircuit

def dom_295 : Nat := 0xa0a0a0a0
def goal_295 : Nat := 0x808020a0
def roots_295 : List Nat := [0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_295 : Lower dom_295 roots_295 goal_295 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000, 7, 15)] (by decide +kernel) (by decide +kernel) low_284

def dom_307 : Nat := 0xaa00aa
def goal_307 : Nat := 0x8800a2
def roots_307 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_307 : Lower dom_307 roots_307 goal_307 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a0, 3, 7)] (by decide +kernel) (by decide +kernel) low_246

def dom_317 : Nat := 0xaa00aa00
def goal_317 : Nat := 0x88002200
def roots_317 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_317
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(25, 27), (15, 31), (11, 27), (29, 31), (25, 9), (15, 13), (11, 9), (29, 13), (11, 31), (25, 31), (29, 27), (11, 13), (15, 27), (25, 13), (29, 9), (15, 9)]
def r1sG : List Nat := [0x19, 0xf, 0xb, 0x1d, 0x19, 0xf, 0xb, 0x1d, 0xb, 0x19, 0x1d, 0xb, 0xf, 0x19, 0x1d, 0xf]
def r2sG : List Nat := [0x1b, 0x1f, 0x1b, 0x1f, 0x9, 0xd, 0x9, 0xd, 0x1f, 0x1f, 0x1b, 0xd, 0x1b, 0xd, 0x9, 0x9]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xb0b0b090909, 0xf0f0f090909, 0x191919090909]
def goalM : Nat := goal_317 &&& dom_317
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x144ca482
  | 3, 0 => 0x52b12ff5119d8718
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
  | 0 => 0xaa00000088008800220022000000aa00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x6699996666999966
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x170f170fe8f0e8f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xe6572ac3
  | 3, 0 => 0xe6572ac3606bc717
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
  | 0 => checkCutEntry dom_256 roots_256 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_317 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_256 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc, 14)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_317 == dom_317) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_317 goalM u ys) : RunD dom_317 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_317 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_317.map (· &&& dom_317)).sublists.all
  (rootCheck dom_317 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_317 roots_317 goal_317 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_317

theorem low_317 : Lower dom_317 roots_317 goal_317 4 := S_317.noCircuit

def dom_325 : Nat := 0xaaaa
def goal_325 : Nat := 0x22a2
def roots_325 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_325
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(3, 7), (15, 13), (11, 9), (15, 7), (3, 1), (3, 5), (3, 9), (11, 13), (11, 7), (11, 1), (15, 5), (15, 9), (3, 13), (11, 5), (15, 1)]
def r1sG : List Nat := [0x3, 0xf, 0xb, 0xf, 0x3, 0x3, 0x3, 0xb, 0xb, 0xb, 0xf, 0xf, 0x3, 0xb, 0xf]
def r2sG : List Nat := [0x7, 0xd, 0x9, 0x7, 0x1, 0x5, 0x9, 0xd, 0x7, 0x1, 0x5, 0x9, 0xd, 0x5, 0x1]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x30303010101, 0xb0b0b010101, 0xf0f0f010101]
def goalM : Nat := goal_325 &&& dom_325
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x97ca331c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xaa00a0a08888
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1be3a6057fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6319ad58109
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_325 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_325 goalM u ys) : RunD dom_325 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_325 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_325.map (· &&& dom_325)).sublists.all
  (rootCheck dom_325 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_325 roots_325 goal_325 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_325

theorem low_325 : Lower dom_325 roots_325 goal_325 4 := S_325.noCircuit

def dom_332 : Nat := 0xaaaaaaaa
def goal_332 : Nat := 0x888822a2
def roots_332 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_332 : Lower dom_332 roots_332 goal_332 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 3, 7)] (by decide +kernel) (by decide +kernel) low_295

def dom_333 : Nat := 0xaaaaaaaa
def goal_333 : Nat := 0x888822a2
def roots_333 : List Nat := [0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_333
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(25, 27), (17, 19), (15, 31), (11, 27), (29, 31), (3, 19), (21, 23), (3, 7), (25, 9), (15, 13), (17, 1), (11, 9), (15, 7), (3, 1), (29, 13), (21, 5), (17, 27), (17, 23), (3, 23), (3, 27), (21, 31), (11, 31), (25, 31), (21, 7), (17, 9), (17, 5), (25, 19), (3, 5), (3, 9), (11, 19), (21, 13), (29, 27), (29, 23), (11, 13), (21, 19), (15, 23), (15, 27), (11, 7), (25, 13), (25, 1), (11, 1), (29, 9), (29, 5), (21, 1), (15, 5), (15, 9), (3, 31), (17, 31), (25, 23), (11, 23), (17, 7), (21, 27), (3, 13), (17, 13), (29, 7), (25, 5), (11, 5), (21, 9), (29, 19), (15, 19), (29, 1), (15, 1), (25, 7)]
def r1sG : List Nat := [0x19, 0x11, 0xf, 0xb, 0x1d, 0x3, 0x15, 0x3, 0x19, 0xf, 0x11, 0xb, 0xf, 0x3, 0x1d, 0x15, 0x11, 0x11, 0x3, 0x3, 0x15, 0xb, 0x19, 0x15, 0x11, 0x11, 0x19, 0x3, 0x3, 0xb, 0x15, 0x1d, 0x1d, 0xb, 0x15, 0xf, 0xf, 0xb, 0x19, 0x19, 0xb, 0x1d, 0x1d, 0x15, 0xf, 0xf, 0x3, 0x11, 0x19, 0xb, 0x11, 0x15, 0x3, 0x11, 0x1d, 0x19, 0xb, 0x15, 0x1d, 0xf, 0x1d, 0xf, 0x19]
def r2sG : List Nat := [0x1b, 0x13, 0x1f, 0x1b, 0x1f, 0x13, 0x17, 0x7, 0x9, 0xd, 0x1, 0x9, 0x7, 0x1, 0xd, 0x5, 0x1b, 0x17, 0x17, 0x1b, 0x1f, 0x1f, 0x1f, 0x7, 0x9, 0x5, 0x13, 0x5, 0x9, 0x13, 0xd, 0x1b, 0x17, 0xd, 0x13, 0x17, 0x1b, 0x7, 0xd, 0x1, 0x1, 0x9, 0x5, 0x1, 0x5, 0x9, 0x1f, 0x1f, 0x17, 0x17, 0x7, 0x1b, 0xd, 0xd, 0x7, 0x5, 0x5, 0x9, 0x13, 0x13, 0x1, 0x1, 0x7]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0x30303010101, 0xb0b0b010101, 0xf0f0f010101]
def goalM : Nat := goal_333 &&& dom_333
def NN : Nat → Nat
  | 3 => 8
  | 4 => 112
  | 5 => 78
  | 6 => 7
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff0921faccc83103b5068087ac82070f80b88ecb4d163ad621d09ec918d76542
  | 4, 0 => 0x8fee18298e2ad5ad8a00a1b7878188c6858eb256822f49d97e508ebd7ddb9e4579f5bcf17356d7e07091c06d6ebd272d6eafa96e6e31a7146e1024666d8f56826c30d742696ae84068255860636d1bdd5a5467b8565f033056464d9b55ae4d8d54d90a7154ba132d5434dc5e540c93f753a08be44fbd49d84cd816b54945cd254892739943de75f140ebf7b53ca9f8af395ef643376b63fd3413b51c3240ec852dd186b62b0c6f432a250a9e29caa0e6294c9e8c28928ec527d883c323e5971623404fd8217fb44a20d27d6c207b3d991f61b6501a5871db17fbb6a4175d79a5151786df14cf168e12480daa1028fc630f4fd3d6098a1752051ce69403585c26
  | 4, 1 => 0xfc72094afb837ca6fb66a68bf9b07916f7d89a62f7649acaf35a6346f2865b75f14e4954f0c5b5b9f087a72aede91cb4ecd01238e2f37b3bddbafeaedc9aabc2d7fdbec5d7c34591d4d320b1cf12f3e2ce48cfa3cc1d7542cb90fec6caf4e96ccac56cb1c888a2d4c7145261c3ccb37fb6a4d743b6819e03b3baadc5b1b6286cb13a0262ae4ff0c8ad010a4babc8f82aaa9b1d51a676b93da6110024a4e41497a01c362f9f85441b9ec6e3459be56ccf9bccec1096fea87e94d92fd19198ad29
  | 5, 0 => 0xcd9ea36fbe48af9abd2f2851bc71e189babf4ba6b840797ab77d5adfb5f3c91fb4da41d6af933449ae1a9194ad010a4ba82a7677a3894526a26fbddda18e6ea99c7d08289b6380df96a285878b4bc4e588b99ae7844a3cf083e30713837b063582dc9b918199954880800dff79e128ee771c117b74f301eb7287634c6ff5394e6fc930b76eafa96e6a96dae8697619a063456def60deb8c65c389e9b5879c4a74ec3199a4df2b6214bcc636e477648c3464f6b843f6534683f0f3c543df5b50b390b1a943884eb46376b63fd31277feb30d5154e2c5ccae42a7baa3629caa0e628e35fb325b1d26020e2c2e91323f49912f4737d049bf04f032754fd020dcdb4
  | 5, 1 => 0xfa6ac460f910ac83f7d89a62f5188573f2865b75ea6db433e517ddb3e3fe572bd96d0abdd5eca7fad4d320b1d260cdbfceb82ab8ce0f6af5
  | 6, 0 => 0xfba2d681f910ac838a0557435f0415b53f0f3c543df5b50b19ae45a7
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 34
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xc2460f060e3c1234f1c0d3c0e34cd2063c1544e53463
  | 4, 0 => 0xed84064c1d5cd4c236024c2560d403094d3a1d6064ce374c4c2834a4cb06114c2370d4e703494c1134a4c2b6104c1844f4eb5c184d5d6144
  | 4, 1 => 0xc234cd4c2840d4d5d6064c1140d4cb08cd48dd3464c1f3494e70a0d4c233cd4e7044d48d81834ef06104c184004ef4c184c1d3474c103494
  | 4, 2 => 0xc2368d46102464edd3464c2860a48dc6064db09584c2d8d846112864c2e74d4c183484c2b74d4c287cd40303483c1e74d4c1f44d46101854
  | 4, 3 => 0xc28610474d1854d7060a4d306114c1d60146114064e70a184c2674d48cd28648d83c64e584464d306094ef074d4c1d3404d308584c1d6174
  | 4, 4 => 0xef034a474d2464c2340d4d308cd4ef060f48d03464c2774d4e75c184c287d84c185914da351047593464c1e7584e308d84e633464ef07184
  | 4, 5 => 0xc227184c1c6094c2874d4c184444a1d3464ef9c0d4c2a8d84df074d4f3074d461118447513464c2358d48df3464d706104d2361448da6064
  | 4, 6 => 0xc207584be33464d7074d4db08d64d308d84c0d2894c2334448d84064d236064c183c94c1c6114ef07cd48cd1844c184074ef040d4c185d04
  | 5, 0 => 0xdb0be36163758346502374d1933c237585da3758517bc1d6105c1d6d84540ef06104db08dd35708d85105030a1d61007584464c2c8dd3576c1d6115c2f8d83540c2f8cd4
  | 5, 1 => 0xef07583540ef074d4c237543574c236105c236101940c237184030611292c8dd6065c2375b35708dd34b5db08dc6140d707584c1d614457bc236105c237583540c2374d4
  | 5, 2 => 0xe708d83540e708cd4c2374d31707584505030611413bc2374d5c1d61119408dd6064c298d841708d834a50308cd2900c2360f4039c184536c237585c1d6102540c184094
  | 5, 3 => 0x3075135308df60d50308df3539c2c8d8503bc1d6100c236984db08d82970758349503074d25308dd40d5c236103540c2340d4c2374d197075960d50307593530b2360a5
  | 5, 4 => 0xd308dd6140c236104034c23612375840650236101930a2374d5cf08dd3576c236105db07596170a1d60d5030a1d3539db08d85c1d6113570b236105
  | 6, 0 => 0x308dd61050308d84100c237584c2c8dd61708dd60d50308dd3500c1d6114
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x2a2a2a2a22a222a22222222222220000202020200a0a0a0a00aa00aa00a000a0008800880000aaaa0000aa000000a0a00000808000002a2a000022aa000000aa
  | 1 => 0xa2a2a2a2a222a222a0a0a0a0a0a08080a0a00000a080a080a000a000888888888888880088888080888808088888000088808880880888088800880080808080
  | 2 => 0xaaa0aaa0aaa0aa00aaa08880aa88aa88aa88aa00aa88a080aa80aa80aa22aa22aa22aa00aa20aa20aa0aaa0aaa0a8808aa00aa00aa008800aa008000a8a08800
  | 3 => 0xaaaaaa22aaaaaa00aaaaa8a0aaaaa0a0aaaaa080aaaaa000aaaa8888aaaa8800aaaa8080aaaa2222aaaa0a0aaaaa00a0aaaa0000
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xafff9fcfffffdbf75bb63b171f4f154eb76c762e3e9e2a9d6ed8ec5c7d3c5532c901c0b812180a106df0788fdbcb6ac11e64022dcfd27102080804409080400020800030184140a449c4e8e0b0eab1481189d10100d062800301800001204500060300000240804490488e0b0a2a000820000c06105000104000180c20a0
  | 1 => 0xfddb7dbb8fa7aeaffbb6fb771f4f5d5df241f0ee048692a3e483e1dc090d2542c901c0b812180a0f100d86600014851e201b0cc000290a2912713a382c3aac5204627440403418a000c0600000481008920911c16145400000000000000005204627440403418a449c4e8e0b0eab1481189d10100d062800301800001204
  | 2 => 0xff967fffc9e1b6bbff2cffff93c36d77fe59ffff2786daefdd377fbbc6c7bbdfb866ff748c0b63bf304db6611014c57ee19bfdd2302d8effefbfffe7f3df5fffdf7fffcfe7bebfff2cffff93c36d77efbfbfddfb7bfdffdf7f7fbbf6f7fbffb866ff748c0b63bf70cdfee91816c77e609b6cc220298abf4a3f3fe0b0da5c
  | 3 => 0x7fefbfffe7f3df5fffdf7fffcfe7bebfffbeffff9fcf7d7ff76df6ee3e9ebabfeedbeddc7d3d757fddb7dbb8fa7aeafffffffffffffffffff7dffff3f9efaffeedbeddc7d3d757addb1d8b8fa78aa75fff3f9fffffb7eeb76c762e3e9e2a9d6ed8ec5c7d3c553
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x7f707fadfe13de57cfdcffad6e1bff019d81fe12d80778000000000000000000360288494018400f820ae52d424b4afee38ed697435a7141c714290a8690c0988e005a490c21c5cfd0ff896e03fe0011811212880258041f414624a80d2808088004001002100cec0ff096c03bc039fa1ff12dc07fc071c41da00a80b480
  | 1 => 0xe7efffd6b7edffa8cec3ff096dc3bc520fbea35a57b696a4047c02900f610d40007801200ec00a901df01ad03d94b5001860212038210a4c4fc03da4ff10ff1817803b48fe00ff313f00f693fc43fc605e00ed23f803f8c0bc01da47f007f809f807301fe21ba3023005291e400fc0046008403c800ec047c02900f610d4
  | 2 => 0x87ffecf7b7ffb7ba08ef896f45fd2d76027e01cc07f886ece7fe27ff5ff5bff1c77c4bfeafe96ff31ff01ff93fd4bfe13ff13de8ffadeeb3b8ffd2db79ef1d0471c4a5a2f2963a0ee3d94b6de72c75f1c75eb7abcb79f8c08c014a479003f0471c4a5a2f2963a0023004201e400740046008403c800e800bc019807f005d
  | 3 => 0x3fbbffdfff7fef7f1c77c4bfeafe96ff37ff51ffbbff4bfe6ffea3ff77fe97fcc7fc07fe4ff52ff187780bfc8fe84ff313f00f693fc43fc605e00ed23f803fcc4fc03da4ff10ff7f77ffbffeffdefef82fae76d5fcb5fe6e7ea1ed77fc87f8c0bc01da47f007f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x1840800061010001041400041020001040400021050000840c00021020000840400021000000001400000040000000c0000002000000040000000
  | 1 => 0x50028814304920100234414004d10500124414004910200124404004810500038414000a1050002840c000a10200028404000a100000204140006105
  | 2 => 0x910188163404202
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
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
  | 2 => 1
  | 3 => 28
  | 4 => 155
  | 5 => 85
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0x9313ff00
  | 3, 0 => 0xfef39ccbebaf427feb78a924ddd8f998d957d123d0943f8dbfa811aeb96e4ba19fb02e1c9c3249ad8519e11b846f01fc7de4b0ee71246aae6b71588860fa9fb953a08be4497c1b1742c2f2c4385f5fc431e808db2a65fa2e27e80fe21f61b6501b754e8f14cfb33e09beba07057dedd9
  | 4, 0 => 0x5c52a3345baaf3d1570064475632b5e254a9a736519e60934fd01e334e1d6fec4b07ad2a49652a9747e967de47931ede458c2492447edb3143aeb63641f910b6407016fa40659a5e3df5b50b3df48a233d04ff4239f8beec38dfb47034fc49d232c7c217319f364930fdb3e130af5bac2f2506452ef8b0112cc18433244b04352352427d21a9312320e2c2e91eb2a7dd1dbf1cf01d69e7561cba824c1b18815b19ae45a7182d177a16df964816d50ee91323f499129c14b9117b131d114dad5a113f1c5310ee22490fdc55b70cc872ad0c2193840ab4cb45093eca8907d71564063f505b057dedd902f6b62302b4797b020dcdb401245d4200e9e40e003ce147
  | 4, 1 => 0xc82d30c5c6055f29c558c198c53c75ebc52f7a1bc50cbd86bd2f2851babf4ba6ba41494cba2fae23b8707fd7b6e713ebb514bb0ab4da41d6b434fa98b3de9cefafa7529daeb3c7b0aca173b9ac21250aa9efa35aa82976a2a40c3c15a26fbddd9dd50c239b6380df98eb395a98e7b8ed94b526bb93399be491b6bc188c753c968b3d2a758a05574388b99ae787012bfa85eaeb88846f01fc837b06358324a88c80800dff802357547fc4ccb17b9ea37379e128ee79c2c27e798d9cbf7935aef778f25a7f76843ed173e825fb702fb2826ff5394e6f61f50e6f61e4b56f4836876db8d35b69d393f66784f0c7647e39426397b06562a4257860deb8c65e922916
  | 4, 2 => 0xffee3f27ffdd89b1fd49a49afa5f9300f910ac83f7ebe982f60c813af54b8c61f1a67634f13e20a4f01bde4dee7f6015e8fa6ddde7f50f07e7732317e4fadb92e4fa16d1e48995f8e17052ade0b1e1fbe01fac31da3a77e5d754e378d39dc42cd15a451ecd9ea36fcc8fb037
  | 5, 0 => 0xca74d558c37e1e87c2ad693cc1adae66bfc1524fbfbaef2abad2a378b80a515fb6a67d20aeb3c7b0a20fd018a07aa07f9e542e699df5aadd9d663f029ad2bbd29a0258598fbe0a188f0766948d3f37ec8c753c968a055743858fccd0831237fd7f095de87e4148937cc8a5de7c7352ec7c4f597079ae3b79732548d76370e2c4601cdf535f0415b55ecac8995d8ab5555cfeebd35910a25553f7499650af99ea4e1d6fec4c1158b33e2d2f753a24556037d88310367d566b33047ad831f7f6932f48d929231c2e5e1d69e75619ae45a71684779013d14651113f1c530dbd509e0d4404300bd0f48709de1112093eca89049ff7b20419f397032e105200e9e40e
  | 5, 1 => 0xfba2d681fac2f140f830c742f43a18aff413c0eceead0419ee7f6015ecb9caa9eb7ea82cea054d15e7732317e5e8545be33936f1e2b227bfe1971d04d5e8a280d059df28cf53fdb5cf21da35cc8fb037cb190020
  | 6, 0 => 0x2f48d9290dbd509e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 2, 0 => 0x1e
  | 3, 0 => 0x49e0e00098067c018c4898522001860c3007180180
  | 4, 0 => 0x748600031b0403132c23c30c629405910924c08030704c1c70c030b30045950350018030c04f6950400c00131c2582
  | 4, 1 => 0x8130022481dd0c90062081096422c80d41c71c724b20b20c0053004805c71ce2c30012c320808c30804c04700718801a
  | 4, 2 => 0x191d950d0000143c16034dc0c71c71c850b1c8210
  | 5, 0 => 0x2020871c10081023043072c100300300530720104000b3000422c004108104304c0830820820820830c10010011c1082
  | 5, 1 => 0x12c2104081080041208103082041042
  | 6, 0 => 0x81
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_264 roots_264 4 s ws hint
  | 1 => checkCutEntry dom_295 roots_295 5 s ws hint
  | 2 => checkCutEntry dom_307 roots_307 5 s ws hint
  | 3 => checkCutEntry dom_317 roots_317 4 s ws hint
  | 4 => checkCutEntry dom_325 roots_325 4 s ws hint
  | 5 => checkCutEntry dom_332 roots_332 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 6 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_333 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_264 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_295 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_307 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_317 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_325 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_332 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_333 goalM u ys) : RunD dom_333 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_333 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 112 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 (range_split z4_72 z4_96)))
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5_72 : ∀ i, 72 ≤ i → i < 78 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 78 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_333.map (· &&& dom_333)).sublists.all
  (rootCheck dom_333 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

theorem noCircuit : Lower dom_333 roots_333 goal_333 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_333

theorem low_333 : Lower dom_333 roots_333 goal_333 7 := S_333.noCircuit

def dom_384 : Nat := 0xc000c
def goal_384 : Nat := 0x80004
def roots_384 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_384
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(18, 19), (3, 19), (3, 2), (18, 2)]
def r1sG : List Nat := [0x12, 0x3, 0x3, 0x12]
def r2sG : List Nat := [0x13, 0x13, 0x2, 0x2]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x30303020202, 0x121212020202]
def goalM : Nat := goal_384 &&& dom_384
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xf6c0351f7d5b48bf1a3a5c73
  | 3, 0 => 0xf6c0351f1a3a5c7307d64e88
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
  | 0 => 0xc000080008400040000c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x9696
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 20 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_384 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_384 == dom_384) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_384 goalM u ys) : RunD dom_384 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_384 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_384.map (· &&& dom_384)).sublists.all
  (rootCheck dom_384 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_384 roots_384 goal_384 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_384

theorem low_384 : Lower dom_384 roots_384 goal_384 4 := S_384.noCircuit

def dom_394 : Nat := 0xc000c00
def goal_394 : Nat := 0x8000400
def roots_394 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_394
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(26, 27), (11, 27), (26, 10), (11, 10)]
def r1sG : List Nat := [0x1a, 0xb, 0x1a, 0xb]
def r2sG : List Nat := [0x1b, 0x1b, 0xa, 0xa]
def mpG : Nat := 0xf
def pool6G : List Nat := [0xb0b0b0a0a0a, 0x1a1a1a0a0a0a]
def goalM : Nat := goal_394 &&& dom_394
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfd90fcdaec87abaa3de9e486
  | 3, 0 => 0xfd90fcda601968783de9e486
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
  | 0 => 0xc000000800080040004000000c00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5a5a
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x33cc
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_394 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_394 == dom_394) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_394 goalM u ys) : RunD dom_394 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_394 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_394.map (· &&& dom_394)).sublists.all
  (rootCheck dom_394 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_394 roots_394 goal_394 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_394

theorem low_394 : Lower dom_394 roots_394 goal_394 4 := S_394.noCircuit

def dom_402 : Nat := 0xc0c0c0c
def goal_402 : Nat := 0x8080404
def roots_402 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_402
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(18, 19), (26, 27), (11, 27), (3, 19), (26, 10), (3, 2), (18, 2), (11, 10), (18, 27), (3, 27), (18, 10), (26, 19), (3, 10), (11, 19), (11, 2), (26, 2)]
def r1sG : List Nat := [0x12, 0x1a, 0xb, 0x3, 0x1a, 0x3, 0x12, 0xb, 0x12, 0x3, 0x12, 0x1a, 0x3, 0xb, 0xb, 0x1a]
def r2sG : List Nat := [0x13, 0x1b, 0x1b, 0x13, 0xa, 0x2, 0x2, 0xa, 0x1b, 0x1b, 0xa, 0x13, 0xa, 0x13, 0x2, 0x2]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0x30303020202, 0xb0b0b020202, 0x121212020202]
def goalM : Nat := goal_402 &&& dom_402
def NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc25d5c79
  | 3, 0 => 0x8c841369480a2a44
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
  | 0 => 0xc0c0000808080840404040000c0c
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x8d5372ac8d5372ac
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x2b0f2b0fd4f0d4f0
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x0
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 28 (i % 16)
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
def CN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 2, 0 => 0xa988302c
  | 3, 0 => 0xa988302c5a4cf9db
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
  | 0 => checkCutEntry dom_384 roots_384 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 1 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_402 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_384 _ hc
  · contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_402 == dom_402) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_402 goalM u ys) : RunD dom_402 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_402 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_402.map (· &&& dom_402)).sublists.all
  (rootCheck dom_402 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_402 roots_402 goal_402 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_402

theorem low_402 : Lower dom_402 roots_402 goal_402 4 := S_402.noCircuit

def dom_441 : Nat := 0xcc00cc
def goal_441 : Nat := 0xc800c4
def roots_441 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_441 : Lower dom_441 roots_441 goal_441 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c0, 3, 7)] (by decide +kernel) (by decide +kernel) low_384

def dom_455 : Nat := 0xcc00cc00
def goal_455 : Nat := 0xc8004400
def roots_455 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_455 : Lower dom_455 roots_455 goal_455 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000, 26, 30)] (by decide +kernel) (by decide +kernel) low_394

def dom_463 : Nat := 0xcccc
def goal_463 : Nat := 0x44c4
def roots_463 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_463
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(3, 7), (3, 2), (15, 7), (11, 10), (15, 14), (3, 6), (11, 14), (3, 10), (11, 7), (11, 2), (15, 6), (15, 10), (3, 14), (11, 6), (15, 2)]
def r1sG : List Nat := [0x3, 0x3, 0xf, 0xb, 0xf, 0x3, 0xb, 0x3, 0xb, 0xb, 0xf, 0xf, 0x3, 0xb, 0xf]
def r2sG : List Nat := [0x7, 0x2, 0x7, 0xa, 0xe, 0x6, 0xe, 0xa, 0x7, 0x2, 0x6, 0xa, 0xe, 0x6, 0x2]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0x30303020202, 0xb0b0b020202, 0xf0f0f020202]
def goalM : Nat := goal_463 &&& dom_463
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x25ad4781
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00c0c08888
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1bd7260a7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6361aba8105
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_463 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_463 goalM u ys) : RunD dom_463 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_463 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_463.map (· &&& dom_463)).sublists.all
  (rootCheck dom_463 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

theorem noCircuit : Lower dom_463 roots_463 goal_463 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_463

theorem low_463 : Lower dom_463 roots_463 goal_463 4 := S_463.noCircuit

def dom_475 : Nat := 0xcccccccc
def goal_475 : Nat := 0xc8c844c4
def roots_475 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_475 : Lower dom_475 roots_475 goal_475 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00, 7, 15)] (by decide +kernel) (by decide +kernel) low_441

def dom_476 : Nat := 0xcccccccc
def goal_476 : Nat := 0xc8c844c4
def roots_476 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_476
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(18, 19), (26, 27), (15, 31), (11, 27), (3, 19), (26, 30), (18, 22), (3, 7), (26, 10), (3, 2), (18, 2), (15, 7), (11, 10), (15, 14), (18, 27), (18, 23), (3, 23), (3, 27), (18, 30), (11, 31), (26, 31), (3, 6), (18, 10), (26, 19), (26, 14), (11, 14), (3, 10), (11, 19), (18, 6), (15, 30), (26, 22), (15, 23), (15, 27), (11, 7), (11, 2), (26, 2), (15, 6), (15, 10), (3, 31), (18, 31), (18, 14), (26, 23), (3, 14), (11, 23), (18, 7), (3, 22), (11, 30), (11, 6), (15, 22), (26, 6), (15, 19), (15, 2), (3, 30), (26, 7), (11, 22)]
def r1sG : List Nat := [0x12, 0x1a, 0xf, 0xb, 0x3, 0x1a, 0x12, 0x3, 0x1a, 0x3, 0x12, 0xf, 0xb, 0xf, 0x12, 0x12, 0x3, 0x3, 0x12, 0xb, 0x1a, 0x3, 0x12, 0x1a, 0x1a, 0xb, 0x3, 0xb, 0x12, 0xf, 0x1a, 0xf, 0xf, 0xb, 0xb, 0x1a, 0xf, 0xf, 0x3, 0x12, 0x12, 0x1a, 0x3, 0xb, 0x12, 0x3, 0xb, 0xb, 0xf, 0x1a, 0xf, 0xf, 0x3, 0x1a, 0xb]
def r2sG : List Nat := [0x13, 0x1b, 0x1f, 0x1b, 0x13, 0x1e, 0x16, 0x7, 0xa, 0x2, 0x2, 0x7, 0xa, 0xe, 0x1b, 0x17, 0x17, 0x1b, 0x1e, 0x1f, 0x1f, 0x6, 0xa, 0x13, 0xe, 0xe, 0xa, 0x13, 0x6, 0x1e, 0x16, 0x17, 0x1b, 0x7, 0x2, 0x2, 0x6, 0xa, 0x1f, 0x1f, 0xe, 0x17, 0xe, 0x17, 0x7, 0x16, 0x1e, 0x6, 0x16, 0x6, 0x13, 0x2, 0x1e, 0x7, 0x16]
def mpG : Nat := 0x7fffffffffffff
def pool6G : List Nat := [0x30303020202, 0xb0b0b020202, 0xf0f0f020202]
def goalM : Nat := goal_476 &&& dom_476
def NN : Nat → Nat
  | 2 => 1
  | 3 => 18
  | 4 => 290
  | 5 => 448
  | 6 => 67
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x63269136
  | 3, 0 => 0xffec15b4fbda57e4e6144508e4112924e26063d39056f43c82e4322477290e575fe7a0c45e00c6d95841fe905578d902504f49e33fb898d03c04b79b2cd330e625fa43b00aa8903c
  | 4, 0 => 0x37e6318137d8f342362897a9355c6e2a34f1401332199425320675b42efec3042e2146402d5d83e72c6bbffe2c432e3a2c2717162b34c76d2735815c261bfa13246f92ff2397c32620fa68801f32660a1e7657df1d06bfd71ccf9b6c1c1a5a451bae981119d2a8c219bf0e05193d5c551915cecc18a1e04117b777a217a60c4d1682bd54158d01c013ffaee812853f62124e2a3c122b20c5117147ab10446e29100761030f90c6d90ed2a4ec0e999bbd0e773f900e51dac10e0d31d90d8a5ca60d82daac0d249b1d0c22f1370b7782690b62965c0a042e2b07905d9d07214f7506e4fe5606ad291f064df34a0649f14105c0d6f1051cfbe00455d29d0258a8d8
  | 4, 1 => 0x7647effc73167fad7228b9f070e2b93e6f21759a6f2124e76f1110456d4ab6a26c52b9b76abc12f869f7e67b683bda6a666d0d11663766af65028e1d64c5ae1863b772fe633cae9d6333a6cb632c1fd862866c346192fffa5ffab1f05f1ea5a35efa36b55b7109215aa3cde158dcd1c158c7de9258b43dcf58899648585859c75851c01f580b049c569b421d560016be5530f7ca54427ce6524fb60d523713a250813cfa4f30d1654d2626ee4c8f7e524a5d13774a3212bc4a21f52d498f477749188b7346cdba5746c27ef046be9575461685454522c960448a2d9f439b1cf341c422613f1e21c73da9c4653d5723e43c9ffeab3ac2ec843a22a5ba38815ce0
  | 4, 2 => 0xb756b197b70d30b3b504ce66b3d2d165b22d2278b1caf379b170642ab0039561af94aa45aee2211caebd95bdae71b992aca1645aaaff6a04aa7d57aaa91087c1a8aba3a5a6a91a8ba5dcf757a56242e1a459715da40fdd87a3f7c3eda36792c6a22155a89e0830e49e017f9b9d7515b79cf7c6899c8632089b85c8739b32340e98f34b76977ecc189761079c974abbb4965c395494262d9a93e2e8d192bff81e92556c0f90429f2d8fa04a6f8efc9e7b8e2dd9098e1a0a9e8d3b5ad78ce584c78875d11a8811cbb883b9740a829052c3828466948193441a808a3c267fee4ba77fcb41a47edde14c7d5ad7757b95347b7917db8a788aac7276707303766ba55c
  | 4, 3 => 0xea02e244e9767860e8caca27e7a43c89e7a0d975e689d88fe5a7873ee57a5d2fe54c6c2ce4d6752fe3c50938e27aad6ae2649a6ae0ba7eb2dde2d2c4dd778b36dc721d5bdc378e74d9c750bad81c4653d7e88146d766d17ed651d8b9d4ae21f8d452a492d3404934d314a2add2d81ea1d039d108d01a4c58ce1d7a9ecdae8f82cd64e202cd5ce862cd22259ecd1957a5ccf1eb32cc8b9ecfcbe8fd07c969ad06c86ff352c7efc886c7cfec2cc7070188c627c610c6206f03c4c2ffc8c3626c0fc1fbef07c1817803c04de1dabfc8ed87bf5da5f9bec04affbd66002cbc36bfd2bb8efaf4baa01745ba2e5d85b94cec41b94c194bb8fc6084b82c3063b762e139
  | 4, 4 => 0xffb786dcfe6a55f8fdce8e2dfd474922fc5b35fcfc4c9723fb90c779fa19888bf98c2710f868d817f783a0ccf754cc13f7022ae3f6581709f6362b90f46bbdf6f4113b88f3fa0436f2c80735f1664789f12e87eaf0b8bfaff07fb680f06599faf05d5a53ef707769ef68f56fef0eab79ee8ee77fee5c0d59ee343195ee090bfaeb7ec73feb3c0adb
  | 5, 0 => 0x25c322e024852f192269a04f21f1ae79219bbd2b20d8b66120d8273020c1293d20a19dd91f58e5341efc37e11ee8971e1e86196e1e3f5deb1de922b51d50e6f01d038d241ccf9b6c1c7723401c3f0e7f1c3086ef1c0f8a361b979a1e1b3b8aae1b36b8151ad38dff1aaf20ca1a94164d1994fb2c182ab5b6182757d114c65fdf1415db9213b262bb13a56b9b12dd8e5312c432bd129a498a124e2a3c1161d80e112120c110d0c75710100a590f9cd0c00f56153d0f53f0700eafc8670d6465dd0c5dc6eb0c4ade940bf2bb900beb62000bc78a090b2ea3b20aa9f72e0a1d8d4a07f7329106f7b3c0066b49dc061718280523a96803df818b034f3bb100f128de
  | 5, 1 => 0x4bd0b85e4b273f4b4b10c54a4ade5efb499e766148c4ac1247d81cbe478b0aee474d4a6a46be9575466dbf5b45a461d045123a9b43dd081d42e3151341c98dca4083858c4065bc22404dfe734032eb3d3fb5a2683f4c34d93eeb2db83edb0e7a3ebb83163e5fb3823e4ff9d63e140eb53db985f43d14f3943c9ffeab3b52810c3a91087d39c19e9939b17f5b3902a86438c9060738adfb8a382191a637b3c13d378b0ad7361a41f233a09a4f32e0451c32871306322fc0cf31cc47f831bf50d8313d68f630de17fa30a322c33027c4e32f890bde2e29ef962db6b5fd2d91dcd22cc479be2a77ac2829e16f4629bfb70728a4b0382853da1e28377287278a7c93
  | 5, 2 => 0x72b127d0726c9d9470600c156f9858936f1cfab36ef485676e6ab3a76e4751446d2ad7ef6cabebcd6c6886856c1150a66c094a056b969c306b8af7896b45a4856a3c28bd6a2c1d3c696f36406941248868bb3f256855aef767b85b9e67a1b7dc65bf033a65a4f02b65672fa76445a7216330aab8632c1fd862d3a90b61cff23e61ba21c25f6598925eccacb05db325675daa19ec5d7b4f3e5d02800c5cb525c25c9092a35c7998bf5c58d30f5c2df3f25ab196495a8ccfee5a5a86e9596c66495851c01f577bd19b57705b7157656df1571c8da15679ebd9563b76e3555ec5a85452b85752105525518f7f5a504bd834502d6c074ef876564e9206904e4ea148
  | 5, 3 => 0x94fc701a94f6d4d494262d9a93e2e8d193d97f6793567eed9339db6c92bff81e92ae5b0c92214c6f9134af1491058af590fe951390cb0d0d90c68cd88f89426d8ec363008e79f1528d3b5ad78c71553e8c5859958a232f428996c55e888c5923872eca76868a2c01860e2b97850abdc684f4a44e8407706b839deddd8362ca04831b1e3d82fedfd182a90cee8284669482148f9e8198146680d9fab6804c8d287d7f7dcf7caebbc47b95347b7aa8e24d79fe91ee79f9e44178a6b52b7866e7367804136377852ca576f22fbc76dcef97766ba55c760c485d75c90394758a40ae757f532e75167a6b750f77c274ee427774a612e17493d11674076732735fbb52
  | 5, 4 => 0xb4456a32b409dcb1b3e37847b3ab73f9b3670d08b289eb73b247d5d0b2434f22b20fffa7b170642aafb4c99aaf187a50aeeeba0dae7cce6aae3d7de9add532c4ada327aaada13b75ac9a4cc4ac18d0ffab80c57bab7f55a0aa8b3a7baa723ed2a9f072e0a8365a58a7b0aa9ba7a6bdc1a5debb4ba548afb3a407cf6ea33adcf1a324a303a2abb151a27d2ea2a22155a8a1b7d31aa135037aa0b52c2ca0a3f2c39ed07a239e1cda959d8b1eed9b86fc259b840bcb9b002e8e9ae27b479a86fde19a25ff399948fbfc993ccc5a990c77f098507a2c9813c97e97a3edca9728fe3e96cd43199680cc73965e3e33961df8a095f01bf795eff77495dbeb5495918ebc
  | 5, 5 => 0xd751df9ed70a31a4d640eac7d594043bd4727bb5d358f46cd2d81ea1d27ebb96d24bb4bdd1fcc6d2d1ebcc73d1e0a285d15f628fd0f4a4efd08ac6edd029e4e4cf87431ccf18ce7cce6cb6fece32deeecd6fc2f1cd1957a5cc85a7a3cc6adc78cc6013dacb51552fcb13b0f8c99b87c1c9993addc5c0a2fec5ad9dcdc52133e9c5083ab7c3f8a088c3a91694c28f8f4bc257ffd4c231a2a5c2131d52c09713dfc04fe3e4bf3c7575becf1169bda5f7a1bd2881e7bd081386bcea5f60bcd0ad75bc8c7058bbd948f8ba2e5d85b99df108b8fc6084b87c6882b87038e0b827058ab7b37a92b762e139b756b197b699f349b66a5f69b542e37bb4be3964b464d659
  | 5, 6 => 0xff8c49afff3701b3fee9a7e7feb5b62ffe252942fdc44739fd5cbea2fd21a571fd1cd2d8fcb9a8c2fc1db7b7fb21e6e1fa0d7294f954564cf83acf03f7719e52f6581709f56bc4dbf43444fff3cddb24f347f2d1f3073b84f1b5124af13e2214f13c3000f13a0b33f13884f2f06599faef7947cceea4ac2aeda12859ed64c85aed32b3b9ed14be75ec9011f1ec4cc42beb89a82eeaa3ec4eea84c1b5e9dd4d54e980704be92d9635e7b56cfee709c42be5355674e33b1926e1e38091e1726472e16b1164e0d2c71ae04b87e2dfcf4349dfaa61fcdf42d965dd565ab2dd4241a5db47f35cdb21f8c3d9f32e35d99c0ad4d98bf336d961ca0bd882838bd83e31cc
  | 6, 0 => 0xe28498ade16b1164d882838bc6da2a47c5c0a2fec51227d1c3f8a088c3512c27c2521106bda5f7a1bc8c7058ba689e4eb886658ab76cde41b699f349b4809451b3670d08b0ce50e3afb4c99aa7a6bdc1a5debb4b9e728b1b990c77f098800e0c9777c57c965e3e33954d27cb919ae45d888c59237b95347b7b3158df7af292b37aa8e24d7a17d196784458f66f843af06e6ab3a76a7273e6696f36406855aef75d7b4f3e5c8efd105739e4445050ce6a4a3bc9ba42e3151341c98dca3edb0e7a3db985f43c9ffeab3c5d585a3b43d11136e6392b35ccb1e23551540233f9cc6532e0451c23afa88d20c1293d1e86196e1e6a6e391d50e6f017c3d8a914c65fdf
  | 6, 1 => 0xff3701b3e82696f9e70d0fb0
  | 7, 0 => 0x41c98dca23afa88d
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 28
  | 3 => 36
  | 4 => 44
  | 5 => 44
  | 6 => 52
  | 7 => 36
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x8a4d173
  | 3, 0 => 0x8a4d3d0240085672c38a4d3d044834d2c17400402c0d38a4d3e104002c240d30083605a3004d300d3004d2c0b3002c1b0b34d392c0244d392c044008337113002c1d0d3008a524d3
  | 3, 1 => 0x492c0d3008367303
  | 4, 0 => 0x837a4b2c400442c1b0d40093834d2c4006b4d412c40083362c14400836b271b400834b2c10400835d2c1b4005a4d360d40000854d2c3006b412c1b40083784d2c40085834d2c400674d360d400836b2c1c4008a6b4d3e4
  | 4, 1 => 0x836b2c12400834d2c16400887a4d3d4008a6b574d4004d442c0d400834d2c024009783564d40083615a3640083584d3d4834d3d2c045008d8a4d2c40097884d2c400834d2c04400836b4e3d400884d3d1040098884d2c4
  | 4, 2 => 0x6a4d2c0d40091836736400835a4d3c40083674d3c40000834d3034d392c100d5008d834d2c400886b5a4d40083792c1b40083802c1b40083524d3d4008a4d442940099832c1b4008a836b644008382564d4008d832c1b4
  | 4, 3 => 0x834d3d2d40083524d2c400835a4c3d4006b2c220d400837a564d400887a4d2c4004d462c0d40083564d1040083584d2c40083312c1b400836b4e2c4008d4d3d39400884d2c104004d2c260d400833d2c2440000832c243
  | 4, 4 => 0x83402c300836b635a40091864d2c400836b642c4005d4d2c0d40083774d3d400706b2c1b40086832c1b4008a6b554d4008372672c400834d302c40083723d11400836b2c1b4006b4d3d0740083692c1b4008d4d3d0d4
  | 4, 5 => 0x6b3d1b0d400994d2c0d4008d4d2c0d400834d2d2c400832c1b0a400835a4c2c400834d372c4008e4d39364009183462c40083643d3640083372c1b400836b4d134008d4d392c40083403d2c400836b3d1a4008e83534d4
  | 4, 6 => 0x83594d2c40083774d2c40083635b4d40083362c1b40083663d3c4008a794d294008d83612c4008a83534d400998a4d2940083722c11400794d2c0d4006b4d2c07400804d2c0d4004d2c0f0d40083732c1b400914d2c0a4
  | 4, 7 => 0x84834d2c40090834d2c40083694b3d4003d1b0d0a40083534d3d400837c642c400835a48364008364362c4004d312c0d4006c4d2c0d40083533d1b400836b2c1a400832c1b004006b4e2c0d400837c2c1b400833f2c1b4
  | 4, 8 => 0x834d3d100350083532c1b400504d2c0a400864d2c0d4008a6b4d294008d835a4d4006b642c0d40083604d3d4008d83674d4003d361b0d4008a6b291b4006b4d2c0d400694d2c0d4008e834d3c40095834d2c4006b2c1b0d4
  | 4, 9 => 0x833d3c1b400734d2c0d4008380564d400835a4d31400722c1b0d4004d2c0d0a40097832c1b400836b4b2c40083712c1b40083694b2c4008a6b4d2a4002c1b0d0a40083634d364008a834d3c40083534d2c4008f8a4d3d4
  | 4, 10 => 0x83512c1b40083645c3d4004d332c0d4004d2c0d004834d3e2c1050083695a4d4007c4d2c0d400837a643d4004d362c0d40083604d2c4009783642c40083643d10400362c1b0d400834d3d0c400724d2c0d400834b3d364
  | 4, 11 => 0x886b4d2c400833c2c1b400836b561b4008f832c1b400886b2c1b400834d3615400832c1b1040083654d3d400973d1b0d4004d4c2c0d40092834d2c4006b4b3d0d40083361b154008f8a4d2c40083675a364008a4d36294
  | 4, 12 => 0x834d3d3a400837a642c400834d2e2c400884d3d364008364443d4006b612c0d400832c1b0e400834d3c2c40083642c10400834d2c0c400836b564d400835a463d400834b362c4008f834d2c400916b564d400837a2c1b4
  | 4, 13 => 0x83764d3d40091834c2c4003d1b100d400835a4d364004d2c0d054006b4b2c0d40097834b3d4006b4d2c234008f4d3d39400835a361b400836b402c400534d2c0d4008367361b4000083492c30083645c2c48a4d3d100d5
  | 4, 14 => 0x83634d104009783612c400978a4d29400835e4d3d4004d3d3c0d400835a462c4004d3d0d0c4008f4d3d0d4004d2c1f0d40088734d2c4007a3d1b0d400974d2c0d4006b4f2c0d400835f4d3d40083654d2c400972c1b0d4
  | 4, 15 => 0x97834b2c400834b3d104004f2c0d0a400834d3611400514d2c0d4008f4d392c4004d2c0d08400836a2c1b40061362c0d400836b2c14400836b422c40083361b11400837a634d40083564d36400884d362c4008364442c4
  | 4, 16 => 0x8f4d2c0d4008b834d2c4007a2c1b0d4008d8a4d3d40097884d3d4004d2c100d400834d3d0440098884d3d400837a4b3d400918a6b67400836e2c1b4008340362c400835f4d2c40093834d3d40083764d2c4002c1b100d4
  | 4, 17 => 0x83722c194008a7a4d294004d2c0e0d40083672c0f400836b2c224004d2e2c0d4008d833d1b400836b3d12400836b5a4b4008a4d2910400836f2c1b4007a4d2c0d400835e4d2c4004d2c0d0c400834d3d024006b564d0d4
  | 4, 18 => 0x837a612c4004d452c0d4
  | 5, 0 => 0x837a4d3d29500835d4d2c4836b534d2c5886b4d2c21583816b3d215834d2c2110597834d352c5834d3d35105834d362c1b597834d2c295834d3d2910583746b4d2c5834d44392c583756b4d2c5837a4d482c5836b564d485
  | 5, 1 => 0x837a4d3d255835a514d3d5836b4d3d0356b4d2c0d0a5918a6b4d3d597836b2c1b5004d442c0d4834d442c0d5837a4d2c21583814d442c5837a4d3d3558a836b3d1b5998a834d2c58e8a6b4d2c597834d2c255835d4d3d2c5
  | 5, 2 => 0x97835a4d2c5008d834d2c4835a4d3d10591836b672c5836b5a4d25583816b482c591836b3d1b59783674d2c56b4d2c1b0d58e83694d2c583674d3d10597834d3d1b59783684d2c5836b5a4d3558e836b2c1b58a836b4d3d5
  | 5, 3 => 0x8e834d3d365834d2c29105837a5a4d3d583794d3d2c5836b574d3d56b4d362c0d50083794d2c491836b4d3d5837a674d3d599834d3d2c50083804d2c400834d2c0f400836b3d1b40099834d2c48d834d3d2c58e836b4d2c5
  | 5, 4 => 0x89836b4d2c5918a6b4d2c5837d6b2c1b5836b2c1b105836b4d3e2c5837a4d352c58a836b2c1b5837e6b4d2c58e6b4d3d395837a4d2c29583816b2c215836b614d2c500836b643d4834d443d295834d352c10596836b4d3d5
  | 5, 5 => 0x835a4d2c10587836b2c1b591836b2c1b58e6b4d3d0d583674d2c10597834d2c1b5834d3d1b1058f836b4d2c5836b4d4b2c5837a6b2c1b5834d3d312c58a836b4d2c500834d312c4837a4d2c255835a514d2c5836b4d2c035
  | 5, 6 => 0x837a5a4d2c583694d3d2c58a836b4d395836b4d2f2c5836b574d2c50083694d2c487836b4d2c591836b4d2c5837a674d2c5835a4d443d597834d362c5837a4d3d1b5836b3d2c1b5837a684d2c500836b2c1b48a834d3d365
  | 5, 7 => 0x836b5a4d365836b3d391b597834d4c2c58e6b4d392c5836b5a483d50086834d2c4836b643d2c5836b4d3d01591834d3d36500836b642c4834d442c29596836b4d2c500833d361b48e834d362c5836b4d3d2c500836b4d2c4
  | 5, 8 => 0x6b3d1b0d483816b672c5836b5a3d215836b3d1b0d58e6b4d2c0d5978e834d3d5834d2c1b105836b48352c5836b4d3d285836b442c1b5976b4d2c0d583614d362c58e836b4b3d5836b4d382c58a6b4d3d0d5916b4d3d395
  | 5, 9 => 0x83724d2c4836b3d1b19583734d3d2c50083734d2c483723d2c1b5006b4d3d0d4836b4d2c2b5836b4d2c0950083722c1b4835a4d442c5837d4d362c5837a4d2c1b583674d442c5916b4d3d0d500834d2c0a48a834d362c5
  | 5, 10 => 0x836b504d2c500837c4d2c4834d3d362c5836b392c1b5836b634d3d500834d362c4836b5a482c500836b634d483804d482c5836b4d2c01591834d362c5833d362c1b5836b352c2150083362c1b483724d3d2c5837a4d362c5
  | 5, 11 => 0x836b673d355836b4d2c28583675d4d3d57d6b4d2c0d56b4d2c100d5836b554d2c5836b4d392c58e836b4b2c5834d3d332c58a6b4d2c0d5916b4d392c500834d332c4978a834d3d500834d2c0046b4d2c0d035837c4d3d2c5
  | 5, 12 => 0x9791834d3d56b3d2c1b0d5836b4d462c5834d3d39365006b2c1b0d4004d3d0d0a40097833d1b4836b5a2c215836b2c1b0d500834d4c2c47a6b4d2c0d583816b2c1b500836b4b3d4978e834d2c58e834d3d105836b64392c5
  | 5, 13 => 0x834d3d360d56d6b4d2c0d5836b4d2c195008a6b4d2948e836b5a4d58a836b4d295837a744d2c58e836b674d5836b2c1b1956b4d3d2c0d5006b4d2c0d4836b4d2c0d56b4d2f2c0d58e837a4d3d5916b4d2c0d56b4d3d0d095
  | 5, 14 => 0x83794d2c29583675d4d2c50083534d2c4836b3d291b5836b4d3d155978a834d2c58a834d3d105836b4d482c5836b3d1b155916b4d482c5836b613d2c5836b675a3d500836b612c4004d3d360d48a6b4d3d295836b482c1b5
  | 5, 15 => 0x97833d2c1b5834d39362c5004d2c0d0a40097832c1b4836b4b3d2c500833d1b104834d2c0d0a500836b4b2c4837f6b4d2c58e834d2c105836b2c211b56b4d442c0d5834d483d365836b67352c5836b322c1b58a837a4d3d5
  | 5, 16 => 0x97834d3d2c500837a3d1b400886b4d3d40097834d2c488836b4d3d58e837a4d2c58a836b5a4d5836b4d3d065837c4d392c56b4d2c0d095836b4d2c2159791834d2c5836b4d322c58e834d443d58a836b674d591834d3d105
  | 5, 17 => 0x836b675a2c583534d442c5836b5a3d1b5004d362c0d48a6b4d2c295834d362c0d5836b673d1b583814d362c5834d3d3621500834d3d3c4836b4d2c1e58d836b4d2c591837a4d3d5836b4d2c205008f834d3d400834d2c1f4
  | 5, 18 => 0x8a837a4d2c5836b544d2c583613d362c5836b4d3d3b5008361362c48a834d443d5836b2c291b5836b4d2c155836b624d2c56b4d392c0d58a834d2c105836b5a4d3d5836b674d3d5836b2c1b1556b504d2c0d54d3d362c0d5
  | 5, 19 => 0x97834d2c2b58e834d442c5816b4d2c0d591834d2c105836b4d352c5833d2c1b10583734d2c215836b2c251b56b4d3d210d500832c1b104836b4d2c295834d48362c583514d3d2c597834d442c5836b352c1b50083514d2c4
  | 5, 20 => 0x837a4d2c4834d3d3635500836b564d491837a4d2c5008f834d2c4837a3d2c1b5886b4d3d2c5834d3d36295834d3d2c10500837a2c1b400886b4d2c400834d2c10488836b4d2c5836b4d2c06500974d3d0d494836b4d3d5
  | 5, 21 => 0x836b4d342c5836b674d2c5834d3d2c0e500834d2c0e46b4d482c0d5836b4d3d1158d834d362c5836b5a2c1b5916b684d2c58c836b4d3d5836b672c1b5837a4d3d2c5836b682c1b5836b3d1b115834d362c215836b4d2c2a5
  | 5, 22 => 0x97834d3d2156b4d3d350d58f834d442c5835a4d3d365836b644d3d500835a4d364837d4d442c583674d3d365837b6b4d2c50083674d364837a4d3d39591836a4d3d58a834d442c5836b5a4d2c597834d392c5834d3d39105
  | 5, 23 => 0x837a4d3d0d5836b4d432c5834d362c29591834d442c583443d2c1b50083442c1b400974d2c0d494836b4d2c5004d3d100d4837a4d442c597834d2c0d5836b432c1b5834d3d100d56b4d3d0d06591836b3d2156b4d2c210d5
  | 5, 24 => 0x836b4d2c1b591836b482c5836b4d2c11597834d482c56b674d3d0d5834d483d1058c836b4d2c56b4d392c29583726b2c1b5836b2c1b115834d36352c5834d443d2c5836b4d4a2c5836b564d2c500834d442c4007a4d3d0d4
  | 5, 25 => 0x6b4d352c0d5834d3d2110597834d3d355835a4d362c5836b644d2c500836a4d2c483674d362c5834d3d361b56b4d2c290d5837a4d392c591836a4d2c5834d443d395837a4d483d5834d392c105836b362c1b56b5a4d3d0d5
  | 5, 26 => 0x7a4d2c0d4837a4d2c0d5004d443d0d4836b4d4c2c5834d443d0d5837a4d3d215837a4d462c5836b4d472c5998a834d3d58e8a6b4d3d56b4d2c250d5004d2c100d4834d2c100d591836b2c21597834d2c215836b2c1b185
  | 5, 27 => 0x6b5a4d2c0d58e836b4d3d597835a4d3d5008d834d3d491836b673d56b674d2c0d5834d482c1059783674d3d56b4d3d1b0d58e83694d3d56b684d2c0d5836b5a4d2158e836b3d1b5834d463d2c500834d462c47a4d3d2c0d5
  | 6, 0 => 0x836b3d2c1b50000836b2c1b4837a6b4d3d2c600837a6b4d2c5837d6b4d3d2c600837d6b4d2c500836b4d2c1058a836b4d3d2c6008a836b4d2c50000836b4d3d40091836b4d3d50000836b3d1b48e836b4d3d2c6008e836b4d2c50097836b4d2c5008a836b4d3d5
  | 6, 1 => 0x836b4d2c0d50083816b4d2c500836b4d3d215836b4d3d392c600836b4d392c500836b4d483d500834d3d362c50000834d362c400006b4d3d0d400836b4d3d0d500836b4d442c500836b4d3d3950000834d3d36400836b4d3d2c50000836b4d2c40091836b4d2c5
  | 6, 2 => 0x836b4d352c5836b4d3d2c29600836b4d2c29500836b5a4d3d500836b674d3d50000837a4d3d4000097834d2c40000834d3d104836b4d3d2c21600836b4d2c21500836b4d3d35500836b4d3d29500836b4d482c500006b4d2c0d483816b4d3d2c6000097834d3d4
  | 6, 3 => 0x836b4d3d2c1b600836b4d2c1b50000834d442c4836b5a4d3d2c600836b5a4d2c5836b674d3d2c600836b674d2c500836b4d3d1b500836b684d2c500837a4d3d2c50000837a4d2c40000834d443d4836b4d3d2c25600836b4d2c2550000834d2c104836b4d3d352c6
  | 6, 4 => 0x8e836b4d3d5836b4d3d362c600836b4d362c5
  | 7, 0 => 0x836b4d2c4836b4d3d4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c0008800880000cccc0000cc440000cc0c0000cc000000c0c00000c00000008c8c0000888800008800000044cc0000444400000ccc00000c0c000000cc
  | 1 => 0xccc0ccc0c0ccccc0c0ccc0c0c0c4c4c0c0c0c0c0c0c08080c0c00000c000c0008880ccc0888088808080808040c040c0404444404040c0c0404040400cc00cc
  | 2 => 0x4444cccc4444cc44444444cc4444444444444400444440404444000044404440440444044400cc004400440040c040c04040cccc4040c0c04040404040400000
  | 3 => 0x8c008c008888cccc88888888888888008888808088888000888800008880888088088808880088008080808080800000800080004c4c4c4c44cc44cc44c444c4
  | 4 => 0xc0c0ccc0c0c0c4c4c0c0c0c0c0c0c000c0c08080c0c04040c0c000c0c0c00000c080c080c040c040c000cc00c000c0008c8c8c8c8c8c0c0c8c8c00008c0c8c0c
  | 5 => 0xc888c000c840c840c800c800c800c000c8008800c4c4c4c4c4c4c444c4c4c400c4c4c0c0c4c44444c4c40000c4c0c4c0c444c444c444c000c400c400c0c0cccc
  | 6 => 0xcc08cc08cc04cc04cc00cccccc00cc44cc00cc00cc00c000cc008800cc000000c8c8c8c8c8c8c8c0c8c8c800c8c8c0c0c8c88888c8c80000c8c0c8c0c8c08800
  | 7 => 0xccc0c0c0ccc00000cc88cc88cc88cc00cc880000cc44cc44cc44cc00cc44c444cc44c040cc448800cc444444cc440000cc40cc40cc0ccc0ccc0ccc00cc0c0000
  | 8 => 0xccccc000cccc8888cccc8800cccc8080cccc8000cccc4444cccc4400cccc4040cccc0c0ccccc00cccccc00c0cccc0088cccc0000ccc4cc44ccc0ccc0ccc0cc00
  | 9 => 0xcccccc44cccccc40cccccc00ccccc8c8ccccc800ccccc4c4ccccc444ccccc400ccccc0c0ccccc040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x409100108c0a42ef63bd7159d4e4dc837aa08380cbbd8ef5c5675393720dea820e03068018d00014020d0031a0002804bbd8ef5c56753977b1deb8acea726e41bd5041c06102440042302900000000000000143b11838ac4a62876230715894c10244004230290
  | 1 => 0xe5ff9cbfffaff7ffffffffffffffffffffffffffff2ffce5fffd7fbe5ff9cbfffaff7cbff397fff5fed109c428ea62b1e2ca0e4b98112aa1d88c1c56253143b11838ac4a62876230715894c3237c855f7c7f3442710a3a98ac7cbff397fff5fed109c428ea62b19035c01467c6d1
  | 2 => 0xffffffffffffffbf6effef73f5bd91be42afbe3f9a2138851d4c563442710a3a98ac6884e214753158d109c428ea62b1a2020841900122442710a3a98ac7bf28ffae60e4b91010420c8009100000000000000bbd8ef5c5675383400c68000a010000000000000000000000000000
  | 3 => 0xdf947fd730725d77b1deb8acea72ef63bd7159d4e4dc837aa08380c1a0063400050083400c68000a01000000000000004dc837aa08380cbbd8ef5c5675393720dea820e03068018d0001402000000000000001a006340005009cbff397fff5fed91be42afbe3f9a2138851d4c563
  | 4 => 0x9b906f541070183400c68000a01068018d00014020d0031a00028041a006340005008000000000000000000000000000000000000000001a0063400050083400c68000a0126e41bd5041c060d0031a0002804ffffffffffffffcbff397fff5fed109c428ea62b1ffffffffffffff
  | 5 => 0x1a0063400050093720dea820e0326e41bd5041c060d0031a00028049b906f54107018bc4ee7c753b59d789dcf8ea76b3af13b9f1d4ed675e2773e3a9dace884e214753158d109c428ea62b1af0239e19029265e2773e3a9dacebc4ee7c753b59d7811cf0c814935dec77ae2b3a9c
  | 6 => 0xffdcffdf76777dbf6effef73f5bfff73ff7dd9ddf6fca3feb98392edf947fd730725cbc08e78640a49b7e51ff5cc1c9722020841900122bbd8ef5c5675393720dea820e0326e41bd5041c060d0031a0002804bbd8ef5c567538000000000000026e41bd5041c064dc837aa08380c
  | 7 => 0x5e0473c320524c8808210640048bff73ff7dd9ddf6fca3feb98392e44041083200245bf6effef73f5bf7eddffdee7eb7af13b9f1d4ed675e2773e3a9dacfbf6effef73f5bd109c428ea62b1a2138851d4c563df947fd730725dffffffffffffff7eddffdee7eb7a2138851d4c563
  | 8 => 0x5e2773e3a9dacfffffffffffffff7eddffdee7eb7af13b9f1d4ed675e2773e3a9dace884e214753158d109c428ea62b1a2138851d4c563e5ff9cbfffaff6c8df2157df1fcd109c428ea62b1b237c855f7c7f3442710a3a98ac7bf6effef73f5bf7e51ff5cc1c976fca3feb98392e
  | 9 => 0x37eddffdee7eb7efdbbffbdcfd6fdfb77ff7b9fadfffffffffffffff7eddffdee7eb7af13b9f1d4ed675e2773e3a9dacebc4ee7c753b59d789dcf8ea76b3af13b9f1d4ed67
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xc77425a043118090680a2206224554a9f0bb01fc00a853c17603700100a580e806e000014801d00c40114a89099014400005000300200050205c08803f008040080000220000000000000002a953e17603f80150a782ec06e00aa40f851807e004001602200b802a901e10200e80
  | 1 => 0xdf747fb9c7bfb6ba54fc7f89fe6c6029687e13b8d8e853d1fe2771b18005a1984ae361000042209006c200008441200d8000210442510a5d347f39c7bf3690680e220f226c200008441200d8c002c0cc01711150a782ec06e002000b011005c004001602200b806fba1ed8a18ed1
  | 2 => 0xf7ea7ceec87fc16f94f1dd90dd83dfa9f3bb21ff05be53c77643760a2ca40ce8862c14f9441cc9081828b0003002003053e53077643160308a584e886e404114809d10c4808229013a2189073ff12f325a8e0f7ea7ceec87fc1cfd449cc90a3829f2883992103051600060040060
  | 3 => 0x1c208b4a21cba7ffe7feffe7d20d61c44de44f840ac1889bc01f4835871137913e102b06226f007c20560c44de00fa01ac3801bc88e0801821134803e0003040069003900d61400cc442000ac080198004000180003000097f94f5ff99ddeffff9f7ff2dff8fbff3ef765bfe0
  | 4 => 0xe7ffe5eefb73c9effffbddf6ff939ffe9799ed472516fc0e31da064e2f585c03b11c94fbf43ccf681939fd69781ec472516ac0e01d806460bf85463b51494f9741ccf08190822f013ae18921045c0231c20245835df19b7bf3e302bb6336f5c7c20560c44de00f8c00ed0cda571f
  | 5 => 0x289f83573fc07f4f9745ccf981b8822e0918f30171045c1231e602e208182403c805deffffbddf6ff92df7fe7bbedbb2516fe0e75db164e7ffa5e67b51c96fbff3ddf6dd928b560700ec03273fff2f77db9e4b7cbf8eef86ec94597018c708190822f013ae18927bfffef77dbfe4
  | 6 => 0x288bc25fbce27e6117b49d79dcb9d6aff9bbf3fd71ac5fd377e772e208bc24ebce25c4117048c7980b882060900f20171040c1201e402eefffa7f77fd1ffdfff4feeffa3feab7e0f5cff03ff7ffd3fbbfe8ffeaf587d13f91ff55ab07a27f01ff9ffe9f99ff477516ac1e01fc06e
  | 7 => 0xe7ffa7e67fd1dd45ab07807f01b9a2ff1d7effcdf944fe1afdff13f289583513f807f6f97f5ddf9ddba8b2f0b3af38b75be5fd777e776ea7cba2e67cc0dd458305807901badf2febbbf3bb75160c1601e406ea7cbe2eefce2dc7117b4bf79dcfca22f097ef389f9440c1289e403f
  | 8 => 0xaadf83d73fc0ffd5eb0fa27f23feab560f44fe03ff57ac3e89fc8ffaad583d13f80ff7fbff7ffffddfeab7f0f7eff8bfd7efd1fbbfe07fbad5dbd9bfaeffffeb7fe2ff3bffbfd69fc5fe47ff57ac3e89fc8ffaad583d13f80ff6fbff7ddffddbb9fff9fbbffcf7516fe1e75ff16e
  | 9 => 0x2ff7fefffffbbfd7eff1fffff17faadfc3dfbfe2ffdfff4feeffa3feab7e0f5cff03fffffffffffffffbfdffbffffeeff55bf87bf7fc5ffbffe9fddff47fd7efd1fbbfe07f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840000810400184100061020018404005102001440400210400084080021010008400000004000000c0000020000004000000
  | 1 => 0x344820202344100491010120410048102003841000a104002840800a101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 55 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 55 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 128 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 96 = true)
private theorem wireChecked_128 : ∀ i, 128 ≤ i → i < 154 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 26 128 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 154 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 (range_split wireChecked_96 wireChecked_128)))
def wireS (i : Nat) := if i < 154 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 154 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 154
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
  | 3 => 34
  | 4 => 310
  | 5 => 273
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xf2a68045f290f7c8ec2e9cffe89343e2c8671905c6206f03c0b2e09dc06e107fbefe58a5b676c6cfac1431aba80689c6a298fb609ff5ae778ef39bd9869d03a8818024e17345459a70d9b69c64ca4ce749188b7336dd2a29331c49872df2ba682afea636261bfa131e7657df194cc8c013370d2509bb6b11080214d607e05e7306ad291f01839a00
  | 4, 0 => 0x32871306326757bd314123f6311867a030f06c472ff5c21b2f1e51422afea6362aaac6d529f4c2232978eddf28a899b328a4b03827fca008258137b623cf01b323afa88d2298c3f12187bc7d21324f9c21043c8a20d827301f41977c1efc37e11ee8971e1e86196e1e3f5deb1c08c07d1bbcea231b63581b1a5257cf19bf07ff187c8c36170711e6160b420d14940513146d2dc913ec907713273eb912fe826312d6870a12d108ba1183bf72104629bc0f439eaa0e7c6bb30dc8c7200da922aa0c4ade940b5f08a20aa718790a1c7c1507ba4ea80655adc204e704f303b1da62036dd7400312821502be41f300e252a400ceb1e100ab7e0b002b032b002578ae
  | 4, 1 => 0x6730b1ae66e7c18766dabf1166b6e3fc66595423659f8ecd647ac19764766d86647028526283932c627828bd627056e961ba21c260c25e9e5db325675d7b4f3e5d5c1ce35c9092a35afdf64d5a5a86e958328dc45804ca4656fc952e522fb2e351d3060f5192553550e753464f75f5184e38d47a4e0fa7584df76b694d7cb6f34d7389144c1237ff4bd2ee044a3bc9ba48cddc4a48c4ac1248abca79489cfebf485327d446e8a8e045123a9b43a03c85429c85b841e8e6f041c98dca3f99402a3f4c34d93f4237a63e76ad663d72f6993c40a1ac3a9a58923a3e748a3a18a88739f11f5f397d3d58393b899d38c958183717128d369671733474246132adea50
  | 4, 2 => 0x977efb2e95b8ec289590e0089582b93e955d6ec2953311d494133d3b93e256ec93567eed9326448190c83bdf8fbb4d878e0eab698dc1fb508d66e03e8a91be6888f2692188e51c4a87f804ea87c3121a87485da485c79c3c84f4a44e84bb4737847339608407706b828a0d8f8138c2aa7fe79a5e7d6be3367c6d18a47c682c697af292b37ad67b8a7a4cc1ec79f2aeaa79e3539c7964e6db787f4f717842541777438985772c4e1477192c97761eaf83760c485d75c9039475c871af75b2298a75167a6b750c5f4474a612e1743b86d2721fe3597032cd0f6feceb4c6d1ef80f6c1150a66b969c306aeb81bc6a2c1d3c69ef3d3769a450b66855aef767a1b7dc
  | 4, 3 => 0xceb234cecc8a0711cb51552fcae70ccccab0e4eacaa029d0c986f438c78da201c76077f2c73286efc5ab23fbc50d3b88c49eaf47c48f3824c29c9ebac28f8f4bc0e04fbebfe825d3bfcdf81dbee4a202bcd25cccbc8c7058bc71f05dba689e4eb9de92a7b8982230b78eb00db699f349b638bf55b53f0f2fb4be3964b25c5369b0984f91af430325aeff2376aed805f5add532c4ac2890a6abdbe08dab80c57bab4fc7c9aa87ec5ea8f7c128a6ff0187a6f3564ba475aa0ea2c66a81a247db11a1b412e0a16d5e8d9f52a7e79f4c1aef9eb8778f9e728b1b9e1cda959ae27b479a86fde19948fbfc993ccc5a990c77f098f060c798800e0c980c93e797fd38d9
  | 4, 4 => 0xff4e8230feb5b62ffe5aad9dfda304e6fd94b2d4fc2bba02fba522c2fb24e8effafbe98ff9c509cdf83acf03f43444fff3b8769ef369da35f3113fe4f2356d5ff22c447ff16920bcefaee1e3ef57e55def0ab5e0ee30f957ede39e2cec8d333ceaa3ec4ee9076a38e8ba0f0de63bed60e5d1a830e574c748e29198cee19da19fe1349cf3dfb4a8f0de4150bfde32b1e6de11d4c5da4e5ddbda20e9c6d8e845a6d882838bd83e31ccd5a8954ad59e9161d4f75aa7d4c209e4d358f46cd25f6583d24bb4bdd0d4f954d0750242d042281ccfc9b8efcf0cf6de
  | 5, 0 => 0x3c40a1ac3b43d1113a42aaaf3961ec5e391fff0737f9660b3744e06b3722768535ccb1e23551540234efc87633f66fe833759a1d3231f2f730a576ca2d1733f42cf6e00d2c8c937d2c3d43c02c061d8c2b1953e32abea0472aaac6d52a38263428795560260ed93e23afa88d237701d22219060021324f9c20d1487b1f454ee41e328d0d1d29ebd41ba7b95c1a68847919df80ce1971259a193e5e9a18005cb517c3d8a917b9a13217b2cca517376ec516d5e3391662b340146d2dc912893d8612705d56120ddfa6116f26a11154d28c0efd4eb70e72ae400cdaae550a5f702309120e7a02bed12402be41f3015ba55c012b69a700e252a400ceb1e1002578ae
  | 5, 1 => 0x77d636ba751ff62f74172574731ac9d772eba5b872aca79b7170441870a97dc36ce85a106c08b63a6a7273e6695b4d07687046c4686607236548e4c764e4fa94648f27b16367c1e362c015795ff3cb335dbe78415c8efd105bfdec595bdd752f5a0a21e8590b06c7585c8fec5739e44456fc952e56d45d3a5545d61553565edb530dbe7e517e73565103157650daa02a5050ce6a4ebf5c074e25d4024df76b694d7cb6f34c2243804c1237ff4b4167ca4b3acd524a3bc9ba4a2002c94a08b5e84933392047a51dfd474f3c434516c57b43b60d0143a03c85429c85b8423b136341d9e5f64190e70f4146f0043f99402a3e9b40853e76ad663c97b10c3c4c724a
  | 5, 2 => 0xb052d1c1b0143690aff7545bae648335aa9d1761a793b890a6ee557aa475aa0ea43e1a97a4382bc9a3f93815a235fea79fe9b0559f8f87e99f1c9e409f0e9caa9e728b1b9e05bc859e023f5a9defed559db3989a9d9ff7d79cf6bea49952f9049938ae1398800e0c97fd7046977ddef295c9930a954d27cb942df093942969e59286bb379275af3391dd6f1e91d35f5c91b3b502919ae45d902398ac8fbb4d878d66e03e8d0f9c088c943e288c6f3b058c3c95d38bd68da38b023f4d8a1c751b88943ee7867fec6085edea318175a2ac7fe85a1d7f99b35d7f7139b07edcd9677dc605717ce649517c6d18a47af292b37a17d19678b35ddc784458f678240725
  | 5, 3 => 0xedd17cc3eaf8293deac8b15feabd1557ea4dfce9e8e37df5e8de3233e8ddce83e70d0fb0e4e189d1e341c01fe071827bde03d27addf8ff6eddaecfe4dc6a8620da20e9c6d911e7a2d7ca94ecd6c0cee7d474723cd39b2d0dd28eddc0d15abbbcd0fba070cf4ae31dccaecc22cc8a0711cc0a49c3cba8be37cb668b0ecac998b8c8f32a73c77c0ccbc3c99b54c3512c27c2b8e1ddc2579d3ec2521106c1b55e0cc153e671bfdf1a31bf94eaa7bf285c68be50a0e3be039592bd36837dbd2e0e1fbc1fa1c2bc09d292bb720df9baf80265ba689e4eb9b0afafb8f04c67b77a1efeb76cde41b597c42fb53f0f2fb474f883b3d1e736b3c6bd48b13e73bfb08f9470
  | 5, 4 => 0xfdf5a4f9fd64a466fc573e3cf9a9f36cf99fbbf5f959e46bf4dab424f4c3a916f480644df4567819f439a8caf33aed4ff28e5779ef1585adeee83715eec0c918ee30f957
  | 6, 0 => 0xf9a9f36cc8f32a73a4382bc99952f9045bfdec59391fff071d29ebd417b2cca517376ec5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xa52d8a6294a500418294a503ca513166394a50bce5
  | 4, 0 => 0x300c6380e0094b61c16021ce151c273b4eb30805098c00bc21104a75a4a5300e75406510c42094c2
  | 4, 1 => 0x1942608cb009c03394f33960628445018a681422308ce598e163162315023098c0c6cc89c0559805
  | 4, 2 => 0x380c929807599e11042b3b0b0898c3340c21c431b84e0144ef59826830462840c398a631ca731cc0
  | 4, 3 => 0x28525802105c005308a728cc331cf52804682e27000d031cc6188c50068908cec0884133007348a7
  | 4, 4 => 0xc100587661862c0e029c46019e1288cb280e7028208a847130d13880729e0562c09
  | 5, 0 => 0x9c2a09c06398cb88445118c010c26318821840508809100cc39c210802c3ac66004e13c04500842
  | 5, 1 => 0xc40800c308c06004111844630c26018c6030610c60319cc110c41184a9380e01084209ce200006
  | 5, 2 => 0x9cc038c021843609c4b104e239ce1304228800b3882730c0109ce608cc339862108023002238c05
  | 5, 3 => 0x8c639cc330407818a7018c2088c70ac213186209960188c330403118ec39c010840031c01180c7
  | 5, 4 => 0x143982201e0c09c2631c41
  | 6, 0 => 0x20842208841
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 10 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_402 roots_402 4 s ws hint
  | 1 => checkCutEntry dom_441 roots_441 5 s ws hint
  | 2 => checkCutEntry dom_455 roots_455 5 s ws hint
  | 3 => checkCutEntry dom_463 roots_463 4 s ws hint
  | 4 => checkCutEntry dom_475 roots_475 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_476 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_402 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_441 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_455 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_463 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_475 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_476 goalM u ys) : RunD dom_476 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_476 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 18 0 = true)
private theorem z4_0 : ∀ i, 0 ≤ i → i < 24 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 0 = true)
private theorem z4_24 : ∀ i, 24 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 24 = true)
private theorem z4_48 : ∀ i, 48 ≤ i → i < 72 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 48 = true)
private theorem z4_72 : ∀ i, 72 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 72 = true)
private theorem z4_96 : ∀ i, 96 ≤ i → i < 120 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 96 = true)
private theorem z4_120 : ∀ i, 120 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 120 = true)
private theorem z4_144 : ∀ i, 144 ≤ i → i < 168 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 144 = true)
private theorem z4_168 : ∀ i, 168 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 168 = true)
private theorem z4_192 : ∀ i, 192 ≤ i → i < 216 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 192 = true)
private theorem z4_216 : ∀ i, 216 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 216 = true)
private theorem z4_240 : ∀ i, 240 ≤ i → i < 264 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 240 = true)
private theorem z4_264 : ∀ i, 264 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 24 264 = true)
private theorem z4_288 : ∀ i, 288 ≤ i → i < 290 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 288 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 290 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_24 z4_48)) (range_split z4_72 (range_split z4_96 z4_120))) (range_split (range_split z4_144 (range_split z4_168 z4_192)) (range_split (range_split z4_216 z4_240) (range_split z4_264 z4_288))))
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 384 = true)
private theorem z5_408 : ∀ i, 408 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 408 = true)
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 448 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192)))) (range_split (range_split (range_split z5_216 z5_240) (range_split z5_264 (range_split z5_288 z5_312))) (range_split (range_split z5_336 z5_360) (range_split z5_384 (range_split z5_408 z5_432)))))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 67 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 19 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 67 → Z 6 i = true := (range_split z6_0 (range_split z6_24 z6_48))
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
def RootG (s : Nat) := ((roots_476.map (· &&& dom_476)).sublists.all
  (rootCheck dom_476 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

theorem noCircuit : Lower dom_476 roots_476 goal_476 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_476

theorem low_476 : Lower dom_476 roots_476 goal_476 8 := S_476.noCircuit

def dom_498 : Nat := 0xf000f
def goal_498 : Nat := 0x80007
def roots_498 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_498 : Lower dom_498 roots_498 goal_498 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a, 2, 3)] (by decide +kernel) (by decide +kernel) low_246

def dom_514 : Nat := 0xf000f00
def goal_514 : Nat := 0x8000700
def roots_514 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_514 : Lower dom_514 roots_514 goal_514 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a00, 10, 11)] (by decide +kernel) (by decide +kernel) low_256

def dom_527 : Nat := 0xf0f0f0f
def goal_527 : Nat := 0x8080707
def roots_527 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_527 : Lower dom_527 roots_527 goal_527 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 2, 3)] (by decide +kernel) (by decide +kernel) low_264

def dom_548 : Nat := 0xf000f000
def goal_548 : Nat := 0xc0007000
def roots_548 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xffff0000ffff0000]
theorem low_548 : Lower dom_548 roots_548 goal_548 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000, 14, 15)] (by decide +kernel) (by decide +kernel) low_284

def dom_562 : Nat := 0xf0f0f0f0
def goal_562 : Nat := 0xc0c070f0
def roots_562 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_562 : Lower dom_562 roots_562 goal_562 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0, 14, 15)] (by decide +kernel) (by decide +kernel) low_295

def dom_585 : Nat := 0xff00ff
def goal_585 : Nat := 0xc800f7
def roots_585 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_585 : Lower dom_585 roots_585 goal_585 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_307

def dom_586 : Nat := 0xff00ff
def goal_586 : Nat := 0xc800f7
def roots_586 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_586
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(18, 19), (17, 19), (3, 19), (20, 22), (21, 23), (18, 22), (3, 7), (3, 2), (17, 1), (18, 2), (3, 1), (20, 4), (21, 5), (16, 0), (17, 23), (16, 22), (18, 23), (3, 23), (20, 23), (16, 19), (21, 7), (3, 6), (17, 5), (16, 4), (20, 6), (3, 5), (21, 22), (20, 5), (18, 6), (16, 2), (21, 19), (16, 1), (17, 0), (18, 0), (3, 0), (20, 0), (21, 4), (21, 1), (16, 23), (20, 19), (17, 7), (18, 7), (16, 6), (3, 22), (20, 7), (17, 22), (16, 5), (18, 1), (20, 2), (20, 1), (17, 2), (3, 4), (18, 4), (21, 6), (17, 4), (21, 0), (16, 7), (18, 5), (17, 6), (21, 2)]
def r1sG : List Nat := [0x12, 0x11, 0x3, 0x14, 0x15, 0x12, 0x3, 0x3, 0x11, 0x12, 0x3, 0x14, 0x15, 0x10, 0x11, 0x10, 0x12, 0x3, 0x14, 0x10, 0x15, 0x3, 0x11, 0x10, 0x14, 0x3, 0x15, 0x14, 0x12, 0x10, 0x15, 0x10, 0x11, 0x12, 0x3, 0x14, 0x15, 0x15, 0x10, 0x14, 0x11, 0x12, 0x10, 0x3, 0x14, 0x11, 0x10, 0x12, 0x14, 0x14, 0x11, 0x3, 0x12, 0x15, 0x11, 0x15, 0x10, 0x12, 0x11, 0x15]
def r2sG : List Nat := [0x13, 0x13, 0x13, 0x16, 0x17, 0x16, 0x7, 0x2, 0x1, 0x2, 0x1, 0x4, 0x5, 0x0, 0x17, 0x16, 0x17, 0x17, 0x17, 0x13, 0x7, 0x6, 0x5, 0x4, 0x6, 0x5, 0x16, 0x5, 0x6, 0x2, 0x13, 0x1, 0x0, 0x0, 0x0, 0x0, 0x4, 0x1, 0x17, 0x13, 0x7, 0x7, 0x6, 0x16, 0x7, 0x16, 0x5, 0x1, 0x2, 0x1, 0x2, 0x4, 0x4, 0x6, 0x4, 0x0, 0x7, 0x5, 0x6, 0x2]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x30303000000, 0x101010000000, 0x111111000000]
def goalM : Nat := goal_586 &&& dom_586
def NN : Nat → Nat
  | 3 => 1
  | 4 => 18
  | 5 => 14
  | 6 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9b12d51d
  | 4, 0 => 0xfdd84383fbc69742f207d363f15ceb0de24fd0f4c9e97ef7c90f18b3c54f4ffd887acd817392a5ce5ea5a7fb46c7ae3741b58d8329c72d401148de5010c6408a04c6505100026e39
  | 5, 0 => 0xe9c8af01e946113bd4dbb12eb7eb96b6b768f8f09f2723f98d7c51d57638776c6de027f75885da27435130c23c4f915e3b85593011c09a29
  | 6, 0 => 0xb98739f587f6a35c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x24c03
  | 4, 0 => 0x9460c48bdac46146048b56648b0a247358048b0c34835804624a048948346b0c048b9a440452638a4e648b5814694804
  | 4, 1 => 0x8b58a48c1ab4
  | 5, 0 => 0x11835891835875045892a022d61922d61ccb28b58558b58b2a822d29122d6200a08b0a34035880245ac2814117358806b0a04
  | 6, 0 => 0x8b58848b5854
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf700f7f500f5f000f0cc00cccc0000c400c4c000c0aa00aa8800887700775500553300330f000f0c000c0700070000ff
  | 1 => 0xff00f0ff0000f800f8
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xff7f7fbfdddfb3bbb3d6fafd9dba398a310b84d1418182188a06122306e5210820210010221210820210010221000000000000000cec2935467255d60080804022204c4ff7f7fbfdddfb3b313d6cab98daa29de775f9eddcf91a75cef47b2ebe7e72188a06122306e5754e743b0c9e3230080804022204c4
  | 1 => 0xff7f7fbfdddfb3bff7f7fbfdddfb3b8ab18bc4f361cdc
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfffff7fbff7fff8ffd7f5f3ff7faf87787f501ff7d878d253fc0753fc2ff00028c0440fc03fd253f403537c2f85203f401537c078302d3e0ca5f555710013c0401f4057effec3fbfe0bfa8cfd2c1f35a0aaa82dac03f8ac03d0088780afe0082787805008060080287887802fa0002780fffd73fbbf03fc0
  | 1 => 0x7787fd05fffd87f00028c0440fc03f7787fd05fffd87f
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840400a100001840c00610000144040041030010408004100000840c0021020008404002100000000c0000020000004000000
  | 1 => 0x3804202412080c049100012040c00e103002840c00a102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 60 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 60 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 3 => 6
  | 4 => 42
  | 5 => 36
  | 6 => 2
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x8ef3747d85e2c37c4aba32a74092cec521d38ff4107e46e8
  | 4, 0 => 0xfd9cc192fce0d9e1e56662d2d80a8311d62e2493ca1abd75c31d853ec0b7d897ba57e5ccb98739f5b64f72afa7c90e05a62d6ac690363e948a1670c0886a670287f6a35c86b4501b8631b2557fc866c77a3c165373d2cac570d0feca65bf82005e05a170521752d6446201904374e574435130c242a358d536adbcd3319304d22c857be2228e18a1203a3a8b13e0678d11c09a290c148ffb0b2e819b066c47c704d0a4880425a1a3
  | 5, 0 => 0xfe4b2921f77349d7e75ece4ee3cd0d69e34c9af2dbf58b33d0b7ba92cec15479c2772336bf0ce86ebe8db99ab98739f5b9049c2fa7c90e059b50d43d9907ccfb9673e2e48cfd23018a1670c089d416e187f6a35c73d2cac570bd75db69c03da46874ab80677736626433215058438048521f5dd53f1be41b32a28ab72c857be2155da4021475c3a9066c47c70495166a
  | 6, 0 => 0xc27723361475c3a9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x295b5ace
  | 4, 0 => 0x1c632c482a1237b4af898e000000638c9626495bd45b41c624ca6
  | 5, 0 => 0x6000400042300422014420000501826024a108020
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 7 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 26 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_307 roots_307 5 s ws hint
  | 1 => checkCutEntry dom_441 roots_441 5 s ws hint
  | 2 => checkCutEntry dom_498 roots_498 5 s ws hint
  | 3 => checkCutEntry dom_585 roots_585 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_586 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_307 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_441 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_498 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_585 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_586 goalM u ys) : RunD dom_586 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_586 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
def RootG (s : Nat) := ((roots_586.map (· &&& dom_586)).sublists.all
  (rootCheck dom_586 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

theorem noCircuit : Lower dom_586 roots_586 goal_586 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_586

theorem low_586 : Lower dom_586 roots_586 goal_586 7 := S_586.noCircuit

def dom_607 : Nat := 0xff00ff00
def goal_607 : Nat := 0xc8007700
def roots_607 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_607 : Lower dom_607 roots_607 goal_607 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00, 9, 11)] (by decide +kernel) (by decide +kernel) low_455

def dom_608 : Nat := 0xff00ff00
def goal_608 : Nat := 0xc8007700
def roots_608 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_608
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(25, 27), (26, 27), (15, 31), (11, 27), (29, 31), (26, 30), (28, 30), (25, 9), (26, 10), (24, 8), (15, 13), (11, 9), (29, 13), (11, 10), (28, 12), (15, 14), (24, 30), (28, 31), (11, 31), (26, 31), (25, 31), (24, 27), (29, 30), (26, 14), (24, 12), (11, 14), (28, 14), (15, 30), (29, 27), (28, 13), (11, 13), (15, 27), (24, 10), (25, 13), (24, 9), (29, 12), (15, 12), (29, 9), (11, 8), (28, 8), (25, 8), (15, 9), (15, 10), (26, 8), (24, 31), (24, 13), (28, 27), (25, 30), (24, 14), (11, 30), (26, 9), (25, 10), (28, 10), (28, 9), (26, 12), (29, 14), (25, 12), (11, 12), (15, 8), (29, 8), (25, 14), (26, 13), (29, 10)]
def r1sG : List Nat := [0x19, 0x1a, 0xf, 0xb, 0x1d, 0x1a, 0x1c, 0x19, 0x1a, 0x18, 0xf, 0xb, 0x1d, 0xb, 0x1c, 0xf, 0x18, 0x1c, 0xb, 0x1a, 0x19, 0x18, 0x1d, 0x1a, 0x18, 0xb, 0x1c, 0xf, 0x1d, 0x1c, 0xb, 0xf, 0x18, 0x19, 0x18, 0x1d, 0xf, 0x1d, 0xb, 0x1c, 0x19, 0xf, 0xf, 0x1a, 0x18, 0x18, 0x1c, 0x19, 0x18, 0xb, 0x1a, 0x19, 0x1c, 0x1c, 0x1a, 0x1d, 0x19, 0xb, 0xf, 0x1d, 0x19, 0x1a, 0x1d]
def r2sG : List Nat := [0x1b, 0x1b, 0x1f, 0x1b, 0x1f, 0x1e, 0x1e, 0x9, 0xa, 0x8, 0xd, 0x9, 0xd, 0xa, 0xc, 0xe, 0x1e, 0x1f, 0x1f, 0x1f, 0x1f, 0x1b, 0x1e, 0xe, 0xc, 0xe, 0xe, 0x1e, 0x1b, 0xd, 0xd, 0x1b, 0xa, 0xd, 0x9, 0xc, 0xc, 0x9, 0x8, 0x8, 0x8, 0x9, 0xa, 0x8, 0x1f, 0xd, 0x1b, 0x1e, 0xe, 0x1e, 0x9, 0xa, 0xa, 0x9, 0xc, 0xe, 0xc, 0xc, 0x8, 0x8, 0xe, 0xd, 0xa]
def mpG : Nat := 0x7fffffffffffffff
def pool6G : List Nat := [0xb0b0b080808, 0xf0f0f080808, 0x181818080808]
def goalM : Nat := goal_608 &&& dom_608
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 23
  | 6 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7c9ce82671a71c87
  | 4, 0 => 0xfb678774e3224364e07d41c3d9518a6bd7adb74ed629873ad5980efec11f84f0bd646f3ab96e1f06a43b93f5a1c2d9009a6b227a978e9f7d7ec9877d7ad3374965a0ac383ddec17e2160961c1d6a45e80837bad7
  | 5, 0 => 0xff40ff26fdbd09a9fb678774e2a26f74df1427b1deac1f40c979942fc53150d9c3ad5b5cc157d927bca960ccb228f235b02df745ad05f4149a9363c3976b609283efa126781943e86e6b0c5761ece2b258d078d53d31e40811021af6
  | 6, 0 => 0xd243f44ebca960cc8299b27f
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x14601c9663
  | 4, 0 => 0x69020493cc34928e44934614934c14910414945a64834804734804939a34939a649388240494637b46047b4c04790404
  | 4, 1 => 0x7b4804928e6493d8646a8804934c54
  | 5, 0 => 0x9c9ed4ac9ed4a140f6a408093da4493da402c9aa49164d4902a0935444049a40a49ed39964f6a40b273524593da722824e69124f6b08af6a4805
  | 5, 1 => 0x4e4f69164f6a08a07b4804049ed1a49e92094127b4c8093c824
  | 6, 0 => 0x49ed4914127b488093da94
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xf000f000f0000000cc00cc00cc000000c800c800c000c000aa00aa00aa0000008800880077007700700070005500550044004400330033000f000f000000ff00
  | 1 => 0xff005500ff000000f800f800f000ff00
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x99608d717885a8a922c102a0d109414132307286546569720440800008801220c040ca1940958181000184220021012fc543bd6d2a5e4ed988812a105010910c040ca194095819e7f7e6bcd7ed4fce45820541a2128282075788525ab4362408810000110024566e7c6bcd5cd4b459a7dca3a1de95d586020650ca04ac0c
  | 1 => 0xf3fbf35e6bf6a7e7e7f7e6bcd7ed4fce759237c7f237e2e4eb246f8fe46fc5c
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x67876034dfbfa8e8000a4000217c01d284dea00cf7fd0bf8002d000987f007f2107a0013dff00fe420e40003b7e01d10123913781f0e4f80005000903e001f0000a001207c003ffffebffdbf07ff819e1d00d37e0ea305fdb8dd90fc1e360a13708021d8342c0bd90aff984017a0261e27f2c81015c5fffd2fff6780ff80
  | 1 => 0xbfb7bbb33fffc6fe000b400261fc01fd9e1f80d7fffea3fffffbfff6fdffff4
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x508080028400000c2080006102000208200010408000420800021030001081000084040004200000000400000018000000800000020000000
  | 1 => 0x90021020e010808011820800481040007082000284100014206000a102
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 63 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 63 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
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
  | 3 => 6
  | 4 => 64
  | 5 => 47
  | 6 => 1
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xac23ba54717543214fa45e134f2b27533f016d261b94a5b0
  | 4, 0 => 0xf975267af1536b72ef72a2d7eb7c52a3e2a26f74df924fa2ce280c8ac979942fc157d927c08c726bbec62e1ebca960ccbc962237b2fd9b18a76397269f41dc1e9e42569d9c19d8ed9bb60f6b9a9363c3976b6092956ec6e08f69e5e2885268f684b67fd18299b27f7fc01a8c78edeccb78ec7733784947f57565150171774f876e86c9846e34170e659fd85c6083b576605b742d5d7ef1305d5bb2455bacfbd25b5f189358d078d55100c78b44a27f563f895c423e7b8e5e3e3999a83767a13a35e7d6f8342468c132b928df2d194c582b902a0f2b6319bf23980d95219d4d851ec0ca881de822b91242a0e30b4438f1092e90a108d85c990579adf502ecb65b
  | 5, 0 => 0xfcae4ed3f8a97a92f83d02f6ee6131a4eca4f317ea1b984de2b1130cd30d1c33d243f44ed219b746cef1b415cbfe4705b4518357b29544caa2e732b9980a08f994e205c891ee98b89056cc588f69e5e28299b27f8286eb886a3f7c6268d7846c62b60f8f6083b5765f938be05d5bb24556471e0b48773d3b4853bc614830f4e836bdfd2032b928df324cb143302fce1528a6614227dd34652583dd93242b469a1ec0ca881cc0c1591242a0e30e21469b0d1cca80032235bb023f8699
  | 6, 0 => 0x28a66142
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2d742ad6
  | 4, 0 => 0x2c4c6301e6998c9320cf040e63a1aa0910309ece31cf48c24819de829c50408e013803a9d6a01d87
  | 5, 0 => 0x84040041080e7408600886709007018261080031c0010421408c109820
  | 6, 0 => 0x1
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 8 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 29 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_317 roots_317 4 s ws hint
  | 1 => checkCutEntry dom_455 roots_455 5 s ws hint
  | 2 => checkCutEntry dom_514 roots_514 5 s ws hint
  | 3 => checkCutEntry dom_548 roots_548 5 s ws hint
  | 4 => checkCutEntry dom_607 roots_607 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_608 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_317 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_455 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_514 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_548 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_607 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_608 goalM u ys) : RunD dom_608 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_608 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 23 0 = true)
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
def RootG (s : Nat) := ((roots_608.map (· &&& dom_608)).sublists.all
  (rootCheck dom_608 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

theorem noCircuit : Lower dom_608 roots_608 goal_608 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_608

theorem low_608 : Lower dom_608 roots_608 goal_608 7 := S_608.noCircuit

def dom_617 : Nat := 0xffff
def goal_617 : Nat := 0x77f7
def roots_617 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
theorem low_617 : Lower dom_617 roots_617 goal_617 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_325

def dom_629 : Nat := 0xffffffff
def goal_629 : Nat := 0xc8c877f7
def roots_629 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_629 : Lower dom_629 roots_629 goal_629 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 1, 3)] (by decide +kernel) (by decide +kernel) low_476

def dom_630 : Nat := 0xffffffff
def goal_630 : Nat := 0xc8c877f7
def roots_630 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_630
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pairsG : List (Nat × Nat) := [(25, 27), (18, 19), (26, 27), (17, 19), (15, 31), (11, 27), (29, 31), (3, 19), (26, 30), (20, 22), (21, 23), (18, 22), (28, 30), (3, 7), (25, 9), (26, 10), (24, 8), (3, 2), (15, 13), (17, 1), (11, 9), (18, 2), (15, 7), (3, 1), (29, 13), (11, 10), (20, 4), (21, 5), (28, 12), (15, 14), (16, 0), (17, 27), (17, 23), (16, 22), (18, 27), (18, 23), (3, 23), (24, 30), (3, 27), (21, 31), (20, 23), (18, 30), (28, 31), (11, 31), (26, 31), (20, 30), (16, 19), (25, 31), (24, 27), (21, 7), (3, 6), (17, 9), (17, 5), (16, 4), (18, 10), (26, 19), (29, 30), (16, 8), (26, 14), (20, 6), (25, 19), (3, 5), (24, 12), (11, 14), (3, 9), (3, 10), (21, 22), (11, 19), (21, 13), (20, 5), (18, 6), (28, 14), (15, 30), (29, 27), (28, 13), (16, 2), (28, 22), (29, 23), (11, 13), (21, 19), (20, 12), (26, 22), (16, 1), (15, 23), (15, 27), (24, 10), (11, 7), (25, 13), (24, 9), (17, 0), (11, 2), (18, 0), (29, 12), (25, 1), (26, 2), (3, 0), (11, 1), (20, 0), (21, 4), (15, 12), (28, 4), (29, 9), (15, 6), (11, 8), (29, 5), (28, 8), (21, 1), (15, 5), (25, 8), (15, 9), (24, 0), (15, 10), (26, 8), (24, 31), (16, 30), (20, 31), (3, 31), (18, 31), (17, 31), (16, 23), (16, 27), (24, 13), (24, 22), (25, 23), (21, 30), (18, 14), (26, 23), (3, 14)]
def r1sG : List Nat := [0x19, 0x12, 0x1a, 0x11, 0xf, 0xb, 0x1d, 0x3, 0x1a, 0x14, 0x15, 0x12, 0x1c, 0x3, 0x19, 0x1a, 0x18, 0x3, 0xf, 0x11, 0xb, 0x12, 0xf, 0x3, 0x1d, 0xb, 0x14, 0x15, 0x1c, 0xf, 0x10, 0x11, 0x11, 0x10, 0x12, 0x12, 0x3, 0x18, 0x3, 0x15, 0x14, 0x12, 0x1c, 0xb, 0x1a, 0x14, 0x10, 0x19, 0x18, 0x15, 0x3, 0x11, 0x11, 0x10, 0x12, 0x1a, 0x1d, 0x10, 0x1a, 0x14, 0x19, 0x3, 0x18, 0xb, 0x3, 0x3, 0x15, 0xb, 0x15, 0x14, 0x12, 0x1c, 0xf, 0x1d, 0x1c, 0x10, 0x1c, 0x1d, 0xb, 0x15, 0x14, 0x1a, 0x10, 0xf, 0xf, 0x18, 0xb, 0x19, 0x18, 0x11, 0xb, 0x12, 0x1d, 0x19, 0x1a, 0x3, 0xb, 0x14, 0x15, 0xf, 0x1c, 0x1d, 0xf, 0xb, 0x1d, 0x1c, 0x15, 0xf, 0x19, 0xf, 0x18, 0xf, 0x1a, 0x18, 0x10, 0x14, 0x3, 0x12, 0x11, 0x10, 0x10, 0x18, 0x18, 0x19, 0x15, 0x12, 0x1a, 0x3]
def r2sG : List Nat := [0x1b, 0x13, 0x1b, 0x13, 0x1f, 0x1b, 0x1f, 0x13, 0x1e, 0x16, 0x17, 0x16, 0x1e, 0x7, 0x9, 0xa, 0x8, 0x2, 0xd, 0x1, 0x9, 0x2, 0x7, 0x1, 0xd, 0xa, 0x4, 0x5, 0xc, 0xe, 0x0, 0x1b, 0x17, 0x16, 0x1b, 0x17, 0x17, 0x1e, 0x1b, 0x1f, 0x17, 0x1e, 0x1f, 0x1f, 0x1f, 0x1e, 0x13, 0x1f, 0x1b, 0x7, 0x6, 0x9, 0x5, 0x4, 0xa, 0x13, 0x1e, 0x8, 0xe, 0x6, 0x13, 0x5, 0xc, 0xe, 0x9, 0xa, 0x16, 0x13, 0xd, 0x5, 0x6, 0xe, 0x1e, 0x1b, 0xd, 0x2, 0x16, 0x17, 0xd, 0x13, 0xc, 0x16, 0x1, 0x17, 0x1b, 0xa, 0x7, 0xd, 0x9, 0x0, 0x2, 0x0, 0xc, 0x1, 0x2, 0x0, 0x1, 0x0, 0x4, 0xc, 0x4, 0x9, 0x6, 0x8, 0x5, 0x8, 0x1, 0x5, 0x8, 0x9, 0x0, 0xa, 0x8, 0x1f, 0x1e, 0x1f, 0x1f, 0x1f, 0x1f, 0x17, 0x1b, 0xd, 0x16, 0x17, 0x1e, 0xe, 0x17, 0xe]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x30303000000, 0xb0b0b000000, 0xf0f0f000000]
def goalM : Nat := goal_630 &&& dom_630
def NN : Nat → Nat
  | 4 => 23
  | 5 => 115
  | 6 => 199
  | 7 => 81
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff5e06e3fdddb1f6f6feb3dcd4f7c9e3d3148627cb8d84a2bcc3c7aebc61a3c9b1acbecfa64184eba0f3c382a0c041289303eeb48bba76ef770423e05bfe27e656755464522b159a4d531a9e4c818b9f3bd1435624141dcb0f0e5392
  | 5, 0 => 0x7ec5443b7e7545ab7de0e3877d57fcd578d7d48d73a40d1d7256b26270ac659e6e252f236c754aac6a5b740d6a57004463c338156159e9a55f517e205f28bc20580ab8e451b5396d509724094f4d89e14f0caee64cd800f74a394b5448bf1af648247ea145586a9743bdedcf4118a1f3410286cb4097ea063e93c8ea3e0ede913d1354893a806c9c39afd1ef37a79d56379437052e339cb42db9676b2d2260ea2b29f6bb266e295e2615b82e257f3a982286af7e2115c01d1d7b85fb1c3c4b091b1c9f4918d93b9218b39d32180b349517d6bc7117af6980162c6fad13c4fd05122bfa8b10352a380b4a52be0995d44508b667a508a6bb21049557cb03db5ae9
  | 5, 1 => 0xfe631c58fbdd7fbffb566c48fa0a2ea1f957f2d5f68537f8f58d74ebf4e26ccef4900a0cefa0b443ec58d421e8fefd24e6518202e31b52eee298846ee0904fd5e03ce703ddc4c28cdbfda17dd9baccd4d3af6cbfd0799ab7c5436730c4db69febe5945a1bd982ca3b566cfe5b52e1bf9b0763d8db0280287afe6ce8bad10dc2babcbd05daa421411a528ee75a219ba0fa16e14cba15d89cea06105ac9ed2a90f9b9897e49b827cbc9520be52937b0fe491d8de308e7f07338c2ffe388bc33b65884857f7834c4f46832af95c
  | 6, 0 => 0x4db54bef4c35739b4a9023c4473cff174726603945b8507844d3349a44b5253e44b0b231445e970b43e6fb6f435b31e242e8a1c541c8efa741903bbb3fc898b43ee601e03d80f4003abfd7ba3a0388bb39ab2092391e5b78391b61e636ce5a53334dcc1d325ff70830a15c382f713d542dfaf5b52a87f80e29ac115527a80995266c909e24df4746243c5d7921fd217120fd10f41fdd2fa61f4b137c1d825a8b1d254e251d11a3431cebad9e1c8dd94a1ae126f51ac26eba1aa5f8c817ba85231791d09916117264141bd57513a658ae12eb204712b9fd4d114609870fa202c30f8d191e0c3dc2c209849ad5080ea58f0692f04e061238610384766f0018ca53
  | 6, 1 => 0xa4a7aa59a3ae418da28e8f6fa0ef94929f6cc90b9a6b95be98494230981cb95495f7f40795d4f2119348193992a89dab9108dd318fa0e7638980ab968616f7b385bcc724848ca84083d393fc82ad56178227ff8681c2b0bc7f8aae677ebf556f7e8372a77d502c3a7a70c302796a729a7802507c775202c8763ce70375611ce674d7acf373b0c00f71b15eeb71a856897177ff6e6ed5b3536dd04e086d39f33e6c12b7dc69e303d96937535968f6c7c068d4455766d7d8296504870b63fc720b61f3648d61b530af5f60a3c25e046c605a9b0cad58d652b4579754e857715f4357532c8b54c4ef5e521953dd513d89c04fa2a9644f1921214e2a544d4df2a671
  | 6, 2 => 0xf6d60a2df6bd93cff36e3d73f2b559e1f2367275f133bb46f0b2090bf0a4303af054e802ef8700aaef7e67e9eea48b2bec1fe360eb88d322e9ca96f4e8db3bf1e868abd4e7bb472de6775f4fe58be595e46cd8a6e3eb1269e1cba345e11d824add510accdc7257d8dc4a2e23db9cd32adad45400d431abc3ceb87039cc54420fcbbd80b1c7cea5e6c5a703cec4ecb2f7c44518aec3d0ab1ec1c660dac0d60258bd3307bcbc4859aabb917c73bb07c346ba5cbb29ba1b872db8422617b6cc30d1b60a4000b5d38b86b4ed78f4b4dac99ab3c47a89b1f8dcaab1f45d85aeb84639ae9d6e20adf1bda0acbca2dbabe9c5f3ab924270a9e05a4aa8aa4a3ea64bb11d
  | 6, 3 => 0xffc22d8dfdd98e4bfd0e8560fccde704fc72d731fb5d9281f8c81a78
  | 7, 0 => 0xca5afc2cc8fec4cac70ba5d0c53c7be8bc37e22aba9d01ceb8ecfedbb6ae09a1b61e7e95ae558a4cade2fa2facc34811aac2f11ea9e727019d7cd1db9d5a4f729a2d7b7f9432be948bf7695e8ad7881089bf6709894af979878831b4839f2b3c810bcace7f95d5887f162ddf7de578b1776eabe07417bc7b736c0bfb7308fdf9710c90cb6e312aad6808ddca65894a345c2e13b05b7242625b4f406c5915558a58c2679456832b8c5171b7b94f6731104ee56ad34c17dab43c94afaa372bad462fe39c9c2e71161b2b5c1448280cbdec2515df9724daf21d22474c8e21c6893b1e50a10f1ceeb5ef1c415148184e1a8e13a4a2a80a4d82f507433e0200f24c71
  | 7, 1 => 0xfda2f615eea19148ed2257f0eb6ff03deb523aecea5995a1e84a84a4e67ee6c5e5577e01e4c561d7e2fca8e6e05b7550de666465d8caa672d8344ba8cd2be1a2cb0abafa
  | 8, 0 => 0xea902df2e269044ac66c9accb41bdfa3a78f08148fd54a87723d966c62f72036599be9b2564c93565051d66b21a8620b14e17f6b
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
  | 4, 0 => 0x86d5a0a4b284b9448670a8a486d098a46cd0b8a4b359ea4486d920a4b35e498484d090a4b30569448490a0a4b30cc944b32603c4b3324bc4685ca8a48690a8a4
  | 4, 1 => 0xb305a14486d128a4868ca0a45a5ca0a48684a0a4b325e3b4b308e124
  | 5, 0 => 0xa30da0b14b525c9862961a4282c52d986d0a095b30da3128b661b4362d6cc4385ca2d486dda0a5b35a1b41ab661ad28296cd897261ae1685ca0a5ab0ce1414b5219422296cc986445ac368b4a0a5
  | 5, 1 => 0xb30d7ad28b7ecc886716ed986b4a2d986b50945890ce1414b664c678e95a17282c528086d9a0a4c3665c986b664c3683970d986dda2d9930da1f586d090b14b66b437ad161b9382c52d9910da325
  | 5, 2 => 0xa870b9414b66a498c6161b4665052d9972618b5b3261b400b5219c24296cc36ed05ad9930d9865b30da3318b664c3224164c8867052d99d0da145b30e11c28b7a1b428296cd286d0ea80b30d0944
  | 5, 3 => 0x86f8e1414b0d5a428296e43685052d9a30dfb45b3461b462b661b4280964c368c452c98870b8a5b35a8c348b66bcb930d70d9385ca2d9930d5915b32633c16a021ad28292cc3685452e1b30ce125
  | 5, 4 => 0xb34674368b661b868cd6f598670a2c48690a0a5b30da1d34b3a4c3682964c3847052d986d0e94568acb9414b667c368516c9c2e505ad986b56145c30ce1414b0da2b24296cc338485ad9ad45a175
  | 5, 5 => 0xbf221b414b66b436ed16cd0930e02d986d199a5c324e1714b66a4b86514059af25e244685ca0a5b35e8492ea021b42a292cc986700ac3385058a586d0a0a12b664c360ad6cd7930de2c486e4e0a5
  | 5, 6 => 0xa50da3314b861b938296cd18b0da2c338505085b30da1402b861a4282964c3687452cf930da0a59270b8b14b661b056516fd99f0da2ddb30da145b30da2128b0e134282964c3662832d986d9a0a5
  | 5, 7 => 0x1861b424296f49867052d9930da0f5
  | 6, 0 => 0xb32619c282d804986d198a5a9261b46429af59930da31601561b428296cd48d0ce146b3261b40c15acc986d158760166b5186d16cd6a3261b46bf664c368cdafc986d058a6016674986d1405e930da0a5c3661b45051b0d9930ce0a6
  | 6, 1 => 0xc3664c368c9acd486d10146b32619c1629add9930da0b6b5521b42829804368aca0a5b35a1b45e51acc486d17946b766a4686d1acd4930da306b5664c3682da4c368aca0a6016619c282d70c986d05076b33e4c686d1acc986d15966
  | 6, 2 => 0x930da0b141dacc9890da206b3524c36879aa4986d148a6bf66343682d8059930da0250166a4986456fdcb3261b46c36acc36851afd4930ce0a6c3664c36819a4c368284066b3521b45e35acc98d0da2e6b32644368bdacc368a0a0b6
  | 6, 3 => 0xbf261b414218059a90da1b5b3261b4642dad59a92619c6b3525c98d0dacd48d0da326c3661b42829805fb3221b45c37ecc98671acc98d0da336b3261b464a9805c930da0a5931a1b41629804486d0a0a50166bd0930d6a4986d110a6
  | 6, 4 => 0x186cd186d16cd2930da336a90da2f2829b0c986d140a601664c368756a4368505066b3521b46051ad5986d0a0b601667c986d16cc986d05866c3664c368898061930ce0a501528c36829654986d058a6b31a1b456518049910da0a5
  | 6, 5 => 0xb3466c368bd8059ab0ce145c3661b45e51ae59931a1b4693121b41419805986d16945bf261b45629aa498d0ce0a6a9261b41411acc986705086a92619c141dacc3685058a6bf664c3382d805eb32619c5016694368cd6fd9a91a19c6
  | 6, 6 => 0xc3664c3681da4c3682840760166a4b930d6d59930da2b6930da281629ad59a90ce146c3664c686718059a90dbb45b34624368bdaa4686d140a6c172cc986d1aa4a930ce0a693121b45e29acce930da2f6b3261b4442d8049867058a5
  | 6, 7 => 0x930da2b141dacc98d0ce0b6016624338516cc986d199d6bf6634368adacc986d040660166a498cf14000b30db34401861b428296cc368bca0b6b35219c2829b0c986d0a0a6b766a436851b0d98d0da286a92a1b450298059a30da0b5
  | 6, 8 => 0xa90da162829acc986d100b6bd664c36829a54986d158a6b31a1b4502dacc986d0b0b6a91a1b428298059932219c5b30da141421aa4368505076b9664c36809acc9890ce0a6017acc368516cc986d05876931a1b45629a4c368283056
  | 6, 9 => 0xb3262c368bda4c368a05086c3261b41419acc986d198a6c3663436851acd486d0a066b3561b42829acd7931a19c6b5661b45651acc986d19a7601661b4665140498670508501664c368054043685058a5b3261b46651a4c3685058a6
  | 6, 10 => 0xb31a1b4282dacd0931a18b6b5524c36829ae59930da146015219c282970df930da0a6bd664c368bdaa498670a0a601664c368c56cc9890da066b3524c33859acd4930da116b7669c986d1acd4930ce076b30da2b28298000b30d6944
  | 6, 11 => 0xb3461b45e2d8061b30ce145c3664c33851acd4930da036b9664c36829aa4368a0a0a6bd664c36805acc486d0a0a6930da2f1629acc986d04076b3521b768bdacd586d17946b9664c786d1add4930da0a6930da0b1419805cb30da145
  | 6, 12 => 0x4368505085c36ecc986d18049890ce0a5b3264436829a4c368505086b3261b44c2db0dab3261b46
  | 7, 0 => 0x166a4986d13300b3261b416298059a9461b45ed66a51930da2f70002cc368505a80a9261b45e29acd4930da0a0ee02cc986d0a0b601524c368283300b35234368518059a9424c686d7ecd4930da2f701664c686d15b00c3664c36829800093121b414a00061b30da145
  | 7, 1 => 0x2f59930da280bf66a4686d18000b32624338b66a4986d140a70166a4368a0a30001864c368294059930da2f16d6ecd4930da2870166a4986705300b766a4986d1805ab3524c368c00059a90ce1450186fd9930da300b3524c33851805fa9261b414c030d9930da2f6
  | 7, 2 => 0xb3524c368505380b3261b45629805ab3521b428c0005986d159450186cc98d0da300b3524c368198059930da2b28c02a4a930da0a60002cc986d19a8001261b416294059a9261b464c00059ab0da14501524c686d05300b3261b414218054930da0a0ec02fd9930da0b6
  | 7, 3 => 0x166a4368bca300c3664c368a1acd4930da2f28e0004986d0508500030d9930ce2800166a5186d14000b32644368a02a4986d140a601664c486d053000172cc986d14059931a1b416c00059890da1450166a4986d1130001524c338294059a90da1414c02fd9a92619c6
  | 7, 4 => 0x2a4368505280b3261b4502dafd9a9261b414e02a4986d0a0a60166a4986d10300b35234368a18059a9261b42cc0004986d158a50166b4986d17b00b32624368bd8000b32619c16a02cd4930da076017ecc986d15b00b3524c68671acd4930da0a0ce02cd7931a1b46
  | 7, 5 => 0x30d9930da146
  | 8, 0 => 0x59930da0b5b3524c686d18061b3261b4501524c368296fd9a9261b46b3524c368bd805993121b45b3524c368298059a90da145b3524c368518059930da2b5b3524c368a18059a92619c5
  | 9, 0 => 0x59a9261b45
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x5550fff050f55ff05050f0f0505050f00ff00ff0000ffff0000ff0f0000ff000000f0f00000aaaa0000aa000000a0a000005f5f000055ff00000fff00000aaa
  | 1 => 0x55555fff55555f5f555555ff555555555050f0f0505050f044c444c437377777333333330f0fffff0f0fff0f0f0f0f0f0c0ccc0c0c0c0c0c0a0aaaaa0a00aa00
  | 2 => 0xaaaa0000aaa0aa00aa0aaa0aaa0a0000aa00aa00aa00a000a0a0aaaaa0a0a0a0a0a0a000a0a000008c0c8c0c88888888880888085f5f5f5f55f555f55555ffff
  | 3 => 0xcc88cc00cc00cc00c8c8c0c0c8c88888c8c08800c8008800c0c0c0c0afafaf0fafaf0f0faf0faf0fae0cae0caaaaaaaaaaaaaa00aaaaa0a0aaaaa000aaaa0a0a
  | 4 => 0xfaf0aa00faaaf000fa00f000f8f08800f5f55555f0f0fffff0f0f0f0f0f0f000f0f0a000f0f00000f0a0f000f000f000cccccccccccccc00cccc8808ccc0cc00
  | 5 => 0xfffff0f0fffff000ffffaa0affffaa00ffffa0a0ffff0f0fffff0000fff5ff55fff0ff00ffaaff00ff0fff0fff00ff00ff00a000fafafaf0fafaf0f0fafaaaaa
  | 6 => 0xffffff00fffffaf0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xe7bf4083cd67486beee57b7e46b3aba6e7f74000cb26084366fd527fc0aba98ee7b74081cd66484be6e55a7e42b3a9a6e7b74000c926084366e5527e40a3a986b1fc04068a0588772a7e63dfccaa2e8a8010a8c98458410ba004085022d620b08010a8c98458410ba004085022d620b00000a8c90458410880000800225400300000a8480018010000000000204400108010a8c98458410ba004085022d620b00000a8c90458410880000800225400300000a848001801000000000020440010801000818440400ba0040850029220a080100000800000032004005000822080801000818440400ba0040850029220a0801000818440400ba0040850029220a0
  | 1 => 0xe7bf4293cd675cebeee57f7e56b3bba6e7bf4293cd675cebeee57f7e56b3bba6e7bf4212c9271ce36ee5777e54a3bb8667af421249271ce04ee1772e54219b060008aa5a001915a0080025003444121000080212000114a00800250014001200602100004802004004c0120c002089067fef57367ba7bef45ffbf7afdd29df4f1fce573633a5beb45b3be5a3dd095649eff7f8c9effe494bf6fdda7fe2ffe9bfeff7f8c9effe494bf6fdda7fe2ffe9bfeff75081efe6484bf6fdda7fc2bbe9afe031a8c9cc5a414ba4c41a5c22f6a9b6e0310081cc42404ba4c41a5c02b2a9a68850b8c9a6d8410bb01c8851a2de60b90800b8c924d841089000880022544031
  | 2 => 0x184015243280a214111a8081890844491800bded34d8e31c910288802b5444718850b9e9b6d8630bb11c8851a3de60f9084011203280220011188001810840490800b9e934d8630891008800235440710800b9683098230011008000214440519010aded9458e31fa10608d02bd624f01000ad6c1018a31401020080294404501000ad6c1018a3140102008029440450100005241000a2140102008009000440e031a8c9cc5a414ba4c41a5c22f6a9b68010a8c98458410ba004085022d620b08010a8c98458410ba004085022d620b0efff5293efe75cebfefdff7fd6bbfbaf77af461649279cf44ee377ae5c219f06e7bfeadbcd7f5debeee57f7e76f7bbb6
  | 3 => 0x4001a8c9445a410884801800225481344001a8c9445a410884801800225481340000a8480018010000000000204400108010a8c98458410ba004085022d620b00000a8c90458410880000800225400300000a8c90458410880000800225400300000a848001801000000000020440010fff7fdedfffeeb5ff7ffdaffebffedfffff755a5ffe6ea5ff7ffdaffcbbbedefeff7f9e9fffe6b4bf7fdda7fe3ffe9ffe831b9e9fcda634bb5c49a5c23f6e9f79850bdedb6d8e31fb11e88d1abde64f91840bded36d8e31c911a8881ab5c44791840bd6c3298a314111a8081a94c44591840bd6c3298a314111a8081a94c4459985015a5b6c0e21fb11e88d18b9a64e9
  | 4 => 0x1808bfff34d9f7bc9902ad803f5456711840bf7c3298b794111a8481b94c54590800bb783098378011008400314450511008afff1459f7bc89022d803f54167077af47365927bef44fe377ae5d219f469018afff9459f7bfa9062dd03fd636f01008af7e1019b7b4090225803d4416501008af7e1019b7b4090225803d4416501008af7e1019b7b4090225803d441650100807361001b6b4090225801d0016401000af7c1018b79401020480394414500000ab78101837800100040031441050e031a8c9cc5a414ba4c41a5c22f6a9b66021a8c94c5a414884c01a0c22748936e031a8c9cc5a414ba4c41a5c22f6a9b64001a8c9445a41088480180022548134
  | 5 => 0x7fefff7e7bbfbff45ffbf7affd6ddf5f7fefff7e7bbfbff45ffbf7affd6ddf5fffffffffffffffffffffffffffffffff7fefffff7ffffffcdffbffafff7ddf7f7fefff7e7bbfbff45ffbf7affd6ddf5fffff57b7ffe7feffffffffffdfbbffef7fef57367ba7bef45ffbf7afdd29df4f7fafffff7dfffffcdfe3ffae7f75df775e0bffff75fbf7bcdd83bda03f55d7755e43fffd77faf79cd59b9ca1bb5dd57deff7fbf9fffe7fcbf7fdde7ff3fff9ff4e03fbf975fa7788d5819c203355d1754e03fb7871ba3780558194203145d1551848bfff36d9f7bc991aad81bf5c56791848bf7e3299b7b4191aa581bd4c56599858bfffb6d9f7bfb91eadd1bfde76f9
  | 6 => 0x7fefffff7ffffffcdffbffafff7ddf7f7fefffff7ffffffcdffbffafff7ddf7f
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x401fff7ef6618672a7e00024efbea00a001dfdffe6588eafef640007eeba08a0001f6a3ef2408030248000042bbc0000001d683ee2408020240000042ab80004c804d57ee4eb86c38b6411b4cea2e8aa201ffffffe54cf3ee7e00007fffe000a201f6abffa54c93c648000073bfc000a201b2a811a14493c64800003315c000a200095c10c144f0ec3600003d44200002002d2121c44431201a000009dc6000020020200180441100080000011440000200090000c044302012000009442000a001f6ffff2508c3ce6c000076bbc000a001dfdffe6508e2ee7600007eeba0000001fff7ef6408632a7e00004efbe00000002d2121440021201a000008d86000
  | 1 => 0xb405ffffff6719e7ef7e22227efbfb00b405f6ffff2719c7cf6c222276bbdb00b405dfdffe6719e6ef7622227eebbb00b405d2dede2319c6cf64222276239b00b604095c10c355f4ed3622223d443b00b404095c104311e4ed3622223c403b00fc848040446a39c68d46233b2262bf00a201ffffffa54cf3ee7c00007fbfc00002017fbfbb854431623800005d9d4000a301fffffff5cefbfeff4044ffffe0afa301f6abffb5ce9bd6c94044f3bfc0af0101f6a3ef348a0b12c94044c2bbc0afa100800044308a8a94c14044a22280af0100800044308a0a10c14044822280af03002d2121d4c639309b404489dc60af03002020019046110009004481144025
  | 2 => 0x49fa00000018a2081081dddd800004ff4bfa20200198661100099ddd81144475037a24212194c6191089dcc4819c40ff017a0000001082081081dcc4800000ff037a20200190461100099cc481144075037a00000090461000019cc4810400754afa2d2121cc6431201a9d9909dc64504afa090000c8643020129d99094424504afa00000088641000009d990104045048fa00000008200000009d9900000450017a800044308a0a10c1dcc4822280ff49fa00000058a2081083dddd804024ff017a0000001082081081dcc4800000ffb505f6ffff379bcfdfed6266f6bbdbaffc85dbdede6b39e6ef76233b7e63bf00b605ffffffe75df7ef7e22227ffffb00
  | 3 => 0xf9fe80000038a38a95c1fffda20095ffb17e8000003003828541bee4a2009175fdfe0040005ab3cc9d87ffffa0403fff5dfe0000005ab30c1183ffff80403fff5dfe0000001a33040101bfff80001f75117e0000001003000101bee480001175fcfe0040004a31c48d06bfbb20403f504bfbf6a3efbcee1b12c9ddddc3bfc4ff49fbf6a3ef3caa0b12c9ddddc2bbc4ff037bf6a3efb4ce1b12c9dcc4c3bfc0ff037aa02045b0ce1b10c9dcc48336c0ff4bfa2d2121dce639309bdddd89dc64ff4bfa20200198e6191089dddd811444ff4bfa090000d8e6383093dddd894424ff4bfa00000098e6181081dddd810404ff49fa2421211ca2091089dddd809844ff
  | 4 => 0x5ffe2020019a77150109bfff81145f75fbfe00081099e798d581fffdb10415ffb37e000810914790c501bee4b10411755dfe0000001a33040101bfff80001f75fcffd2dede2b39c6cf64bfbb76239f50feffffffffef7df7ef7ebfbb7fffff50fefe095c10cb75f4ed36bfbb3d443f50fefe0008108b7594c500bfbb31041f505efe0000008a75140100bfbb01041f505cfe0000000a31040100bfbb00001f50fafe000810896590c500bfb931041550b27e000810814590c500bea031041150fdfe8040447abbce9dc7ffffa262bffffdfe8000003ab38e95c1ffffa2009fff5dfe0000001ab30c1181ffff80001ffffdfe8000003a33868541bfffa2009f75
  | 5 => 0xfffe095c10dbf7fcfdb7ffffbd443ffffffe0008109bf79cd581ffffb1041fff5ffe2421219ef71d1189ffff819c5fff5ffe2020019af71d1189ffff81145fff5ffe090000daf73c3193ffff89443fff5dfff6a3ef3ebb0f13c9ffffc2bbdfff5dfe0000001ab30c1181ffff80001ffffffff2fedfbb7fd7cf6dbffff737df75ffffb2a811bb7797c749bfffb315df75fbffb2a811b9e79bd7c9fffdb315d5ffb37ff6abffb5cf9bd7c9fee4f3bfd1ffb37fb2a811b14793c749bee4b315d175137e0000009047100101bee481041175fffe297c11dbf7fdfdbfffffbd547ffffffe095c10dbf7fcfdb7ffffbd443fff5ffe2d2121def73d319bffff89dc7fff
  | 6 => 0xffffb2a811bbf79fd7c9ffffb315dffffffe297c11dbf7fdfdbfffffbd547fff
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x208100000010404000000420e000000210500000010820000000840c00000042040000002101000000000380000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x608200000030404000001420e000000a10500000050820000002840c0000014202000000a10000000040838000002041400000102080000008103000000408080000018404000000c2000000004106
  | 2 => 0x26080000001204040000090200000001210700000088838000004041c000001c20e000000e10500000070820000003840c000001c204000000e10100000070800000003440c000001820e000000c105
  | 3 => 0x4071038000203881000001a220e0000091107000004808380000234414000011a208000008d103000004688080000234400000011820e000008c105000004608200000134404000009a200000004c101
  | 4 => 0xc4690080006234800000309840200018482010000c2410000006030804000301040200018042010000c011008000234481c000111a402000088c20700004269008000213080400010904020000812207
  | 5 => 0x14461038000a134804000509a400000284c20100014091038000a03881c000501c408000280c20700014061008000a018804000500c400000280420100014011038000a00881400050044080002802201
  | 6 => 0x1c261008000e1208040007090400000380c2010001c051028000e028804000701440000038082030001c041008000e018804000700c40000038042010001c011028000e008804000609040200028d1207
  | 7 => 0x24061008001202080c0009008402000448c205000224610200011130804000882440e000408d203000204690080010134804000801c402000400a2040001c469008000e234800000709a402000384d200
  | 8 => 0x2c689038001624481c000b12040e000588c2070002a091038001502881c000a1a240e000509120700028091038001402881c000911a400000488c207000244610280012130804000901c40e000480c207
  | 9 => 0x11a021008008c038814004600440a001448d200000a20710080051030804002811a402001408d200000a00710080050038800002801a406001400a2000009a261008004d02080400260104020013004201
  | 10 => 0x1222610080091130800004882440e002440e20500122061028009103081000488184020024406201001220310000090134800004801c402002400e2000011a269008008d1348000046898402002340c201
  | 11 => 0x1a224100000d104881c006882040e0034408203001a204100800d1018804006880c4000034404201001a0021008009534481c004a82440e002541020700128689038009404881c004a02240e0025002207
  | 12 => 0xa1a22418085091018c04284681c60214234063010a024261808011523081c008a81840e004540a2070022a041038011500881c008a01440e0045002207001aa05103800d404881c006892040e0034448201
  | 13 => 0xd118091838688c008c1c340a92060e19240d13070c22a46183860d5240c1c306a81460e18344123070c1a205183860d1024c1c300b1a260e18058903070b1a224180858d1020c042c0811a602151308d301
  | 14 => 0x2a818071809540c028c04a84689a602542340e3012a11a0118095012234c00a809018602540448c3052a022461821500a038c00346a92060e1a354103070d1a804183868d1028c1c346880460e1a25410307
  | 15 => 0x4c1aa08183a60d1048c1d306880460e98058d13074c02c08183a6016030c1d30089a260e98044123074c02207183a5406038c052a0301c60095018023014a01c03180a500e008c04aa0811a602550308d301
  | 16 => 0x8a80c06180c5406020c062a01098602d9028123076c81401183b6012028c1db00900460ed51200e3016a89003180b5448008c05aa0401c602d5020063014c82068983a6410048c1d320801c60e984540c307
  | 17 => 0xac81408183d640a030c1eb20112060f5834408307ac02446183d6012030c1e326a01060f19230123078c91801183c6416230c1e320b01860f19030123078c81805183c544c020c062a06090603150188d300
  | 18 => 0x56490030c1eb20811860f59028d1307
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 128 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 128 (i % 16)
def wireOK (i : Nat) := (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
private theorem wireChecked_0 : ∀ i, 0 ≤ i → i < 32 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 0 = true)
private theorem wireChecked_32 : ∀ i, 32 ≤ i → i < 64 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 32 = true)
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 96 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 32 64 = true)
private theorem wireChecked_96 : ∀ i, 96 ≤ i → i < 98 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 2 96 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 98 → wireOK i = true := (range_split (range_split wireChecked_0 wireChecked_32) (range_split wireChecked_64 wireChecked_96))
def wireS (i : Nat) := if i < 98 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 98 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 98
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
  | 4 => 41
  | 5 => 548
  | 6 => 1469
  | 7 => 428
  | 8 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd3d9495fac88b24f81dde48f786bb35f18c3d14f01f347ceb80bee0d8be9fe9d411432fd044b238cc54420fc9c511f6c6a9df47c62affa3b6a9000cb0763d8dacf9a724aadeb9a6a67a06e2a3bbf474981cb9548439ae6b7eeedf4b7c4cd8b26ecd3cc165b295b86256a6ad60eea35760c9cc7f5c86957e5b198ce6529dd4394960530638f58e63320c6cda2d2260ea26d4380022eda8481b7095f713f486e103892cec
  | 5, 0 => 0x1f6129ee1f3022ae1f2fcaff1f16380d1e2bff911c92948f1bf182c71bb9414c1ae79c2e1a2992781933f85f1917c10418f4d12e1889e61f17d491e71755f98c1611726415f249cc15ad46bc15a877041593700a1460a438142d030a13fd6ac1134247d9133b188112eb20471294b8f5119206af1170c501112292e1109229250f5d24f80ef2413e0e17cc200e0849990d8743930c935a8c0bdcb9c20bba99920af9b7c00af9795b0a2a587509b324ad09b0309d08ef6e6708dbcbce0783f05307433e020692f04e062668240616091b061238610574c4050558607c053638a605286c56047a7d8a0449c26002dc330002c4aae502b575c200f24c710044e7ca
  | 5, 1 => 0x47969d47477351f6456df0c244e32525444355974391a898435b31e242bcf46c4200baf941ee772a3ff2224d3f9fa4ef3d5e332b3c16efb13be920d13b3f0aa23aca996f3ab3949c392b0e6a39267940391b61e6386d08173808e7c0359efa1d34bf6a60345001ae329501cd31a437b131848625306971f62f30f9db2f2f5cb12f1281892ee9a2d62ed6c8be2ea5a3842dfa9b672d4ee9c62c9c09bb2bedfd112b5340be2aece22c2a49fb4a29d30a8e2995e290297a58da2975435328bb32372879de46284704f2266cbdba266a621e262f34b326021bb0252484412515df972460df152411689323fca4c423a6dc7c225626772119f7831fd1fb951fb2f29e
  | 5, 2 => 0x63222c5b62bd2cf76277243e61f90c4661f3648d612b7d51612b506360c345a96087cd555ff4b9f65eee2c955eaf3df15e9002245e5a43925e2c8e215e2bcd145d34ace55cfb5e405cd08bb55ca6216d5c791c2f5c416e755b91cb0b5b7242625b6f85915b198ce65afe6e375acfce695a3387d459ea3bc25997068d592fd8fc57ca368a57beabeb57baea1c57532c8b56dddc2756d2af4e556495c15473c89c53d426cb5378f43152daab385291e3e252418ad151466442513fbe95513d89c050f09bfa50eeeb0a5066540b4fa2a9644f6731104f6262bf4efb205a4df2a6714d1e73e94c35739b4a230ebb49e2d69d488c3bf147eec30c47e90e4847b30ae4
  | 5, 3 => 0x7de578b17dc8a78d7da447b37d8f115f7d7111f97c15ed607c0147e47be23f117b9f88ef7b8c818f7b5648987b4f63d37a30d08c7a1a4c3179f9982779e11fdf79b0189f78ecad337883b6a678819bfd7771a971769ca15675f3d1c574eb87fa74a98869748a9ccd7400b84973b0c00f73a1138b737c0b8c73600dcb72d9c17d727565eb72131ae171eb165271e6d1a47183364c710c90cb6e61874f6bf5c5a96bd44eeb6b538c8a6b2728016abc85f76a2972986a026dc869af0b25692c1c9068d80a60682d55de6808ddca6788e91e67852a7f6755654967352bd166d7d82966cc8a8865d9476d657293d1652b065364aa4e6664a0fab1649245fa6458bc33
  | 5, 4 => 0x9730672696d7324796c1bc719605221395f7f40793b58aa193aacee6933a2f229288ddb1924fe82f924e4689924a25ed91ce906a91b57819915a1599912b798990ddaa288e7d26af8e08214a8de800b28c42c0458bba57c08b764d9f8ad788108a96faac8a7ae7e689d0369d89af52a28980d1ff897748ea8960dc3388b5d9208878581687f28faf8689008586607d51861c55688616f7b3858fcf33856b73e18457387883f5394483d393fc8315507d826dc867820ad2d081d5e8da81c137d981817c90812c5a99810bcace80f7dad180eaf8e080de47c280af2aa4808dc874807892667f95d5887f6dfee37f6dcf5e7eeedf4b7ec09a3c7ebf556f7e0dcee8
  | 5, 5 => 0xb3074da2b266ef7bb180e8afb1607eecb15cc3d1b079836ab030a153b028812aaffaf3cdaf861e0aaeb84639aead5963ae558a4cae3abf69ae2ca176adf8ea22ad26e731acc34811acbc3bb6acb94224ac8abc76ac385789aacd89a0aabf0dd8aa3417f8aa024dbca9e72701a8ea90d5a8a3e17fa89403e9a711481ba5f5cef6a5506953a4bb68efa4af243da492c0b4a462cc8ea3bc13b8a34d3b43a31d73b6a31488e7a308e46ea307b194a2ca07c3a1f721c7a1f347e7a1c7dad9a18af5fca10d78cfa0cde1d89f5cd1fa9f07913b9ec34b889c7437569c5f24ab9c1220669a2e13ec99f1eae59936409d991e420f981cb95497de291c97b6717d979f9eb2
  | 5, 6 => 0xd1e6b3cecfa23f4bcf53149dcefa62e9ced446d3ce38ecebce30b600ce24030ece21097ccdd3c632cda52c96cd6dc958cd59b76ecd58621ecb67efe1caf10cc9caef1260ca783900c9c5d2e2c9479fb7c904ebb3c8e17d40c619639dc5a71df2c53c7be8c538c4edc52de03ec4f174fec4afd50ec3e68dd8c39c9d10c34089a2c2ee2a6fc2784154c24a9afac1f0e4cbc19086afc08b7a92bfd353d9bf2c9f3bbe9b8a26be2bdb79bd3be33bbced9d7bbc3dd139bc37e22abb917c73bb07c346bae417ccba9d01ceba98060cb98f0ab2b96e2286b94dd5e7b93322b2b90ff815b8ecfedbb853057cb78f59cbb6f91220b66dd5c5b61f9f19b5eb4290b38853a8
  | 5, 7 => 0xee97d4e3ee358092edf07f29edbe8c0ded8fc582eba9830eeb759af7eb70a08fe9fb14f9e9aaa4d0e93df7dee8db3bf1e85dd19ee82dd74ae7ac98d6e74ea04de6ed6b1ce6c6529ee68ddf30e5828aebe5577e01e4db7849e4af0db8e38d1153e37db5cfe29b88a2e286d7a1e2739391e196f9c0e13b1b31e138c48de135cafbe0ac9c9ae071c4a5e05b7550dee87e33dea6834fdded1226ddc07be6dd576b74dd510accdc989363dc8ac8c1dc1be860dbbd5ca4daf88857da75b867d9edf4d4d8a26749d8656ea2d8243da4d74347f8d740dba4d6faf25bd69ce13cd695e351d6327da7d59144cbd547e201d4798e18d3dad999d373cd7bd31c522ad2cef3d5
  | 5, 8 => 0xffcd3103ffc22d8dffb45926ff6d95a0fed65c97feafc1bbfe89c783fdf020f4fdca625cfd947ed8fc5e37acfc47d0cafbb719d9fb022d5ffa9773f3fa2ce584f9b4d7f1f90279b4f8648100f771743af74002b5f6f90c23f6bfc8a4f6b4cf59f60d0f86f51dd04ef3d5acfbf3a948b6f38bd65af36427f6f2c54bd9f25d35adf0a2963ff09a64b3ef3406d5eea19148
  | 6, 0 => 0xc14f5d50b891dbe0b84d9440b5b5e160b174b5f0b04c0d00aea6c850a8a4f0e0a7509d10a6110d40a4d82f50a2eeead0a01e9a509d5680009bda3f20987de4b097ba03d0974d4bb096fea06095b07230959496d0915bc03090bf6f30906a22c08899642085cc54b083b197b0812f8a707d09ed2079a00ba06e8a75906c052ef067cd5260656ebd406289bd105e7fa2c05906c9f04ec246404e307f80496729d043c24ca04189a79038cab770369a9810336d24303110f50030ac9c002ed9b7902d8818602b3f8ad027565e3025ffa9d020bd3ba01c0ae8f01bc14db01a929a80174bb57015176a900e9e49100dcd0a90084109e0044e7ca003d551b0005fa43
  | 6, 1 => 0x1813da5217e28e2a178514e01778d12f1757da26173153cf1731201816f91c2e16f24c1216dbe4e81632315315e084ea15d7a38415b1772f159ef96015878d6c1560a95e15461fa6152e706214e17f6b14b6949a14b0b5c61462678614349938141be86d13f6e81613f0992913e4e93f1359a39413505817134ce7431343b7c6128d2c2a126e1ff711f92a8611f3001b11c7177511a4e58e11a013d9113e0113111ab21910f82fb0104ac1bd102346df0fcb30640fa97ca70f9f64260f9bc9eb0f67519f0f5d24f80e9d51f80e1175f50dc477900dc4602d0d5226b80d2f66250d10eba20d0b0fbd0cfb6b610ceda0510cd3f0830c94b33f0c7b10340c5a264b
  | 6, 2 => 0x2180da6d214bc1e121275ba62104986a2075e4d52071cbb22061284f205f4d0c205733c31ffbaa7b1fd522041f943ab21f8914f51f8726571f6ae2841f16380d1f149cc61ec50e9f1e8bef141e60d15c1e50a10f1e36d2841df796d11dd985731d8a038e1d86fc4b1d85073f1d7f95801d58128c1cb3947c1c9ff0f71c8d6d621c7fa9d61c6d0f211c37d7fb1c3225901c204c9e1b9533ff1b8933b41b8675101b8413471b3ab03e1b23670e1ae4c97a1ab49a811aa6397b1a9cf7a01a8076741a18f41d1a0e1e0119862302196e997419588370193517d31934c6871926f9e01904b32b18f3428c18ec160a189da5cf1885534c1867c24b1866fd73185dc12a
  | 6, 3 => 0x2b5c14482b5baa072b0f472d2af58dfb2ad4dd982a91ee712a790baa2a4be9df2a23436229bc5ed329a2d0ff2995e290295db26d292633e3291f354b28f31231289e87ba285262062802325827b03e9d279c250d2796dacf279535542780e5cb273096f42729d2b426d7e46526a5cbac269c95862688cbfc266b26de264fd4f326468c34262f66e02627e4cb261ab9cd26021bb025ef30df25d6dd8725d2f9d425b95ee125aee3fa258af1b725844394254fd08924687af02460e8412441035624298d69240a507f24069c8d23dbacf823d491ed23a3650e236f82752352eb7d232440b222c8b52c2289b2352222d1a2221a68b121f36a8a21c6893b21a8620b
  | 6, 4 => 0x37d53d7037b2bb073762bc77372d9bce372bad463691b31d3673b32435fb8e6235f5a7f4359c7ee43595f8e4346b23da345f5d0834073bd233eec38a33dbd5aa33be143a339c7d0a32f1191432d7f8d332c8fe5032c6247d3235091b31f5e56f31d9d01e319d99df3196811a318dc2c4316c8d413165628e3159032c3152f94b313b98a83120408b30f8abec30e4729830d1331f30cddae530c1ffdc30a1765c3036d452301b09f62fd5c2682facb0e42fa29ac92f93f8cc2f541d1e2f22847b2e71161b2e3ae20c2e307bf72e2f4aaa2e1d47382d8b6b672d7299be2d49553e2d2a35522cf6f4a42cde55712cab94ad2c9bf0972c9245e32c8adf192bb99451
  | 6, 5 => 0x43ef940643e2d21143685eb2435fc70c435d77dc431e960e4315d1d542d0e0c2426ee0ca423da06241caecdf41c0e2054194beeb4172ab264169a6594165cee2413844ee40a33cfc408b1623402292853f73e6823f64d0623f49acf13f2f109a3ea89b383e79994b3e1943d13dfef1b63df8dc6a3d988be43d8ece203d6fbd983d44af443cfe7a6a3ce4bb473c9ca5083c94afaa3c4d27a93c22e08b3c16efb13c157a063bb649563bae6d963b49ff043b2c09193abff9ab3aa316733a6d9e1c3a1ad52f3a0e2e943a01d00539ece03639a64524395e67b739589ce039546287392b0e6a38da5c2638d448ec38540fd838338c05380a1a0a37f575b037d83cb6
  | 6, 6 => 0x4e780e394e056df84dc0d3ee4da733604d7cefa64d63571b4d5e02cc4d39a74d4d032f8a4cd3ac924c6898454c6886b04c64cbab4c63b0d14c5353084c4e72ea4c3ac9224c25c57e4c17dab44c079e4e4bd22be64bba6df54b373f6d4b28b7dd4a83d71849fea11049ea50f149d186d349b6065f48f1aba648e61d3f48cdd2c547e7e9114792ebcd4785212b4746d456473b908a472fd02a46ec485246e3787b46e29aa946b7b50e46a242ee4699504346681cba465259b1463eadf04632f94d460ecf6345f2e0c145e2dd7c45ca2aa3459f45ad459532e74574b887456bffb4451b5cb34516fcca451000b344e84d3e444aea3944439571443f9296441f3da1
  | 6, 7 => 0x57c0103057bcbadd57889aaf577b86cb5755d9e4570e9832570cb99957005ddc56d2e15d56c702ed56bd89a0569a892456832b8c566ff361564c93565616907b55fd634455dd4111557356a055154a4754f56d6354f2f053549275f153f9558e53db913b53bd633d53654754534617a15344c32d533e0d2153322eb453209d0552e9ba7052e46bed52dd5a335290458e520444a35201901651f95b0e51ebccc751e7c38651b1833351aefe8d5171b7b95139b77d51249371511a87ca5106753650f1d3cb50ee225150b0460f5051d66b4ff536414faf333d4fabd24a4fa4d6cc4f8c3f6d4f60f0294f1b7b1b4ee958f44eb239ba4e94281c4e7adee24e7aba16
  | 6, 8 => 0x6219f6ab61fc8d7361e0379961b03f6d61af8459613a141d611f3afa610767f06102f4e360e3049660d8aa7560c0382e60a891c260a495d3601062905fd200bc5fcf43655fb4c4615f8bfe035f8a62765f6c1a555f53eab35f5054c85f3ff98c5f1aff8c5ef01b2a5ed005655ec872b65eb9536e5eaf91a35ea40e315e38e7aa5e19f3cf5e10735c5df775df5db811945d8abfb15d89348a5c97b2a65c8bc9ab5c84d5c05c3c0acc5c3b0c1a5c2dad305be864e25ba44ac45b7242625af77d575a85f0345a3d037f5a1cc70359f419f659c0120a59bc7fc2599be9b2592fd8fc58f5c56458f55e3f58c2679458b1525d588eb70058634215580fb53357d344bd
  | 6, 9 => 0x7090d02c706169b370395c3370203e9d6f7c9c176f68afa76f4f8ecb6e9a9d966e708f1a6dd999856dbf034f6db1f5096d58f2016d56e4fd6d0d221b6cedc00d6c8dbea86c5fd5a46c293cae6bba83c06b2101406afab7366af14c356abc85f76a75ecd76a694e416a3262896a2972986a078ea1695d74c26951f2c9691628d568e598fa68c4bac668916be6688ed742687394d66833c425678b05ae676d2f9b6764071667422934671c8b9c6705445766f6c43e66f1ab6c66d4d2f8660e1e6665db54076575646a64b538e364b367c1645d1c3264524b3f6432baff6412a1bb63f4caac63b2f8e66395b1f4635cf67d6352a3c062f72036623f7186623a5b1f
  | 6, 10 => 0x7c38597d7be04e037bd0f3fc7b86cbf47b848e5b7b6fff137ae11e407ad7c9307a9622557a61aa097a56e92b7a305d8f79cb096d79258e21791b4c0d790be5057902a20378fa583378becffa7885fbc378819bfd784c7f22781eab7a78147fc5778f0ba9778900f2777e37767761bc52771a614f770d051476d7122c75f3d1c575e66d1d75ca24a1752a849575006c6574e8015f74e1753d74a3007274902caf7417bc7b739ebac9736c0bfb733cc63a7325240f731d9bc0730f262972def265728cb73d72470d28723d966c723cb8ad72261814721ff14a717627b571724203716513b7715e6c8f714cb02a7140d65371192ddf710c90cb70e5b83f70dc3790
  | 6, 11 => 0x84d3b3ec84b20136843bd4ea842e50c98415d88183da8bdb83c2fd2c83adf59c839f2b3c839df4cc83777dd983730822833d4ca7830afafb82fada9482dce69482c7a15782a2f039822552178170a0428157da56811c8b77810bcace80e50f8780defa6d80d7525a80c14a4380af5cd180abcf9980a2cf6e8077a2af8070b39d805e9f40804eb4bd804c2b98801f78a08005b3d07fcfc67a7fa7a65c7f767fb27f5f3d377f2808637f2669e77f1640d77f162ddf7efefffa7ea9835a7e6883b67e425ae87e3570eb7e2bba4f7e002bd47deb63337de578b17dcc4ca27da436a37d7934447d7666f47d5379127cf9c1877cf926837ce8b7147ce33d587c3fcb18
  | 6, 12 => 0x8e4314e28e2af4528dd549848d89874d8d8107e88d71e7168d69b20e8d092c208cdfcaec8cd6d4ec8cb4ff0c8cafea5b8bf7695e8bf10f598b8b58a88b703d3f8b5ca02e8b1711fb8aad4b088aa5ce2c8a9affe78a892f738a31b18c8a2a23698a2352358a2290ba89fe05f289f42a4d89ed8b5e89eb35e289c5e40189bf6709896b1c78894af97989312aee8919d9c188f9fcdd88ee594f88c1c1b2888f48258875de6588526af687c94b2f87c655a587bec9ea878831b4878089a3874282e68740af35873c4a5087381cb286ee49ea86ed84938680cd7a863d0f8f8620209985e05f6285aaa68185841c75855da7438559de408526880984fcb60b84f3299e
  | 6, 13 => 0x9c535b969c35f1129bc5fa859b6a94ea9b2cc5af9b070c0e9ae507119aaf928f9a367d4d9a0a004399e25df799bc95cf993f0513992a5dcf98f1d36a98b3bfd59878d25b97f6b194979273279714a1c496a2d67c968c901395efe66595c3c34b95860a2f956e595d95646979953cc10594cd62f894c2b52494bfc781949acb209474b144945196e59432be949408818c93de5da893b671ae93b58aa1937436b0936ca40192ebddcb92eaf62692d27d99928f8dbe927b3e359273feb692322d099223d5e391ee814d91aff8609115123790b151ce908c962d90759de59069c14a906634458fdf31868fd54a878fbc0e098f84adbf8e994fda8e8731c38e7bb2a1
  | 6, 14 => 0xa8528ed9a842ec14a80977aba7e69052a7e004aca7b6aa4fa78f0814a77f607fa773c78da76a516aa730c2d8a713704da711481ba646d908a6319f7ca5f98a7fa5bd5f2aa5b7355ea59d6edda569857ea562fc09a560d571a55f001aa50886fea4f55e98a4e4dd69a4a84a6ea4991618a462cc8ea420d1aaa396808aa3817cdaa3676081a34d910ca2c6590ea254e4faa212e1bea20ef659a1f2bacda1c6ca47a1bb867ba1afc61ba0a7753aa093d00ba08e387ca05eb50b9fb150649f8ff6a49f66b86a9f3f39139f1172df9efe1b9b9ef9f4869ee91bf49edebc499e7a7c519e5e2bac9d7cd1db9d4921479cbd96539c994e499c7ede8f9c6b2c9b9c5e0ec4
  | 6, 15 => 0xb41ed986b41bdfa3b3834afcb3803fe5b32af961b2b16c8fb293d903b267ec0ab262fd28b20ce5c9b1e76df7b1d1db1cb194ffe4b146f8deb139065ab12d6053b0e7b44ab0d6726db0d202fcb084cadfb068492cb05d3702b051cc3db04ffbeab040f85db0328fe8b02b5c02b009cdbeafaef8bcaf803354af6f1195af5da717af5b5c79ae8c0102ae558a4cae366b46addccf5aadb74cd6ad8eaf9ead7d80d8ad69381eacd68318acd1de4bac7950ffac63fec3ac0e50bbabd6f5e3ab3caaa6ab303c00ab1ceaefaac98d84aaa86008aa67f67aaa24ccbda9e0e61aa9aa89eba973f1b5a91e6979a9132252a8fc8faca8fad4d3a8f94a20a8f8042aa8e0c5cb
  | 6, 16 => 0xbf8267b0bf335db2bece7f35beca0c28bec1868fbe9297acbe3f1b97be24dce1bd80f729bd629839bd3be33bbcca4b56bcc463c6bcabdb9dbc3a16ffbbec2c35bbbf0bbdbbba0a0ebbb68917bb8a0661bb7f28d9bb74b3d0bb4b8ffcbb3170febb02a347badd0adebac629b5bac393ecbab02339baa304f5ba9d01ceba8697d7ba67b19eba13798bba0a5867ba068624b9e75671b9b0afa0b99bdf84b9968efbb98e8086b97b267eb8ecfedbb8afa459b8a90ca4b8754f88b8752a0bb85147fdb803f3d9b800acadb7db4d7db7d25961b74dab72b7472184b6b7d928b699bcddb61e7e95b600566cb5f80412b5f5b0b8b56bcc34b54b3a73b51b4191b4830305
  | 6, 17 => 0xcb795abacb6a665dcb3968f0cb370373cb18dc43caef1260ca960a3fca3c0831ca210bcaca10c0f8c9e0f250c9c88d34c91a9387c9144c39c8d67f5fc850a576c845fac1c7bc2b52c79a72c0c71c8981c6e9ec34c6936a5ac66c9accc66b0a24c66432ecc6560331c6110a4dc60c285fc5b47fddc593a935c57bb48ac57ad8abc53c7be8c5375be9c50f97f7c4e94432c4ba6a74c4b76331c4993c01c45bba5dc45029bac397b407c37e1b7cc344b0b7c334f240c305114ec301fba3c2df9673c2834b11c251d361c2339e8bc1570373c120e3ccc11311cfc0e6abddc0baba4dc081b166c061bbdec026438ac023acc6c01c7639bfb5baf2bfa49260bf8e2810
  | 6, 18 => 0xd68b7f30d6575c70d64de4f4d606c1e5d5f69d87d5810c3fd523cb02d4fcc632d434b830d4045a05d3e33b88d3d32df8d3c573c8d3b08606d3a58412d39b41fed37c5859d377850fd33a790ed2fe8e98d2b27707d2afd280d25e5f80d25ba56cd23d8c3ed2216f2bd2042200d1a113fed1545877d11241b8d0ec3b54d06a7d21d06269bdd0600665d0379550cff40b02cfcbf3eecfa4a6d0cf53149dcf209d75cf1022a0cf07779bceed20aaceddbc7ccead5150ce99b0ccce95edd0ce3057d5ce1e91c9cdd2c1e3cd39339bcd1c2f1ccd144f15ccf55b32ccc940b2cc6047d2cc3154dccc25d5bbcc25a8cdcc03be41cbeb30edcbcca61bcb975ab3cb8cd0f8
  | 6, 19 => 0xe2c67b84e269044ae2506cd6e2374141e21a3f52e2005b25e1e22b3fe1cf0aebe1a48a4fe1a1f67ce1958415e16d7a84e153927ae0bd0580e03c1f7ae024dcffdfdd9d34dfa91b78dfa3e0d3df6f2322df46165bdf232f78df1ec7bddeae46bade666465de2deb8dde2d405dde15cc02ddc4ca0eddae43e4dd2e263bdce55545dcbc390cdc8e7a96dc7d8eb6dbfe8f7cdbe92011dba6be08db6b4eb0db2bc58adb22c55fdb1c88f3db13ea21daf3801bdaf0a98edacfd239da90a935da60938dd9a7fe54d96e14f8d96d44aad95c6707d950e332d8c7f044d898c7efd8656ea2d7fe05b1d7e00117d74528d1d739ff5bd70d1046d6ed1b3fd6ec9750d6c6899b
  | 6, 20 => 0xec60671fec600eefec38d2bcec023a86ebe1c912ebd8a02cebca234eeba9830eeb523aeceb1f4fbceb0c8c1eeb000c3aeaf23044eae1553ceab32b26ea902df2ea8f7f63e9bf9ca5e9b3e61fe99f47b0e96f9e15e93fd27be9392652e88eeaf7e8778f9de8577d0ee850ead1e82cfae1e7e9a7ffe7e30f7ee7b59cb9e7a1aea2e791fee0e78694c7e73e27abe72fe04ce709ec39e6f2b535e6a6de37e67ee6c5e671054ae6704649e650a102e62047b9e60b2032e5d3b07be5bddbd6e548a2c3e52d40f9e50174b2e4eda81fe4e530dfe4db7849e4b6ab6ee4af18bfe4aa7109e46b2bd3e464cb04e42122b1e411acffe3e7059de31895f3e2ed9f4ee2c9db56
  | 6, 21 => 0xf5754050f535d4def52f8880f517a149f4c13847f4aa1231f4a9ab0cf491a599f47b0400f46291aff43243c9f4298db7f400d823f3ec0e42f3e8b1b9f3c06a82f3befb04f3bc1a1cf372b080f342b061f333b5c6f3273d6ff31ad329f30dc0a9f2ece819f2cad499f2b40e1df276a785f225e9f4f1e8a254f1e3bae0f1dfcb03f1d35d17f1cadd48f1a25ae9f1a129c9f191d55ef18358eff0db9721f081add1f0235a24eff35a05efbb1891ef5190e2ef4cd18bef424cbdef36106eef1030ebef08b4aaeeef91aeeed4e445ee9983a6ee60dec9ee4010f5edf42ca1edb6f9f3edb53f1aed7c80b3ed6aec17ed42321cecd141e5ecd04144ecbb9043ec8e4245
  | 6, 22 => 0xffdef60bffba1febff95499cff8ee1d6ff4bef4fff401c19ff0e6f6bfed2eb3bfed076d4fec9255efe9d94a1fe7de9f7fe75cf73fe75684efe6cbe7ffe1bd06bfdea4f7dfda2f615fd90d7d0fd83361bfd5d4747fd1e2e4dfce8d9b7fcc1e8aefc7f1f64fc14e7e0fc09a917fbc0baccfbb0aaabfb969a8afb2611f2fae231f1fadeaafcf99168d0f98c20cef98560d2f981991ff9777f19f93f0c7ef9386295f8acc766f8584b56f8055e75f7c91738f77033caf76bd6d6f7687644f74a156bf73d0b7af717e83af6ffd3e8f6b5e703f6a29854f6867f45f672fa47f62828bdf5ea8adbf5e8ac2cf5dee0bcf58854ecf58701ff
  | 7, 0 => 0x298cf016292bcfa328220329281e720c27bebc3027b9bfe12780884f26b46278266c889d2649ec73264668cd25bdec562504b0d122c1e95420bc0fdd1fc249c41f16380d1e2ba0b81e2551cb1c27b8bd1b8aa26a1b578f6c1b2ce8521ad5fb6f1a57ff8119ef57cd19b88af7199f5f931773a9691708a925162a946a151f252714db3e841495c9761463a74f13f52d3d13f25c9412d00b3f12b3f5a810b18dc8105d54730fec26080e8cab400d0dfe170d0d3a280cc122b10cb5dee50caa1e850c74e5bb0b9f98b20b11894b0a8a4f0e0974d4bb08088c3707d6cfc007c232ef07b7eebd078efde606271e1906257e5f03732ac503558ff1019d2ee6001d64ce
  | 7, 1 => 0x532816c452e40069522a38b6516b5db4513ae43350ce08e5502799634fa971294f65843d4e94281c4e744b384dc3a3e64cee56dd4c6898454c67d2ee4c5a1acd4bb75dea4ad7f59e49a89f24492843f747dfadaf4696b54846261df4461d1dc945eb01f844a256be4490575344686d6243932059435fc70c431efabb42b0cbf64207508d41e773a94119170641011a4f4043c9fd3fdbc0b63fd137863fae35903e9fdc7c3e959a683a0a7b0a38df282537efb39c3742f58d36c6fe85359062a934a05d403414ebf133445ff732d3405c327a6bcf3275c69a3216e1eb315e8b563036d4522ec78b8f2e3f09212cde55712c4f21532a4d93002a2db61c29bbdef9
  | 7, 2 => 0x7529471774cfc06a74064f5d73571db57151443e701649ba6f367d346e8703e16e1e5c2d6d5a53076c6f13c16c18702d6be726d86be43cfb6b37ad856b17bd386ae1d4516add4a646ad94e75696d30376894e69f66bb133665d90366648bc13a6432baff6410a77f63f4caac636bbcda62f7203662c36fa262446dd5620c88e1620ace0861b03f6d6120650360e4e34560815a696029e0ea6011f9b35ef517795eb9536e5e5072d55e2e0e305d70ffef5cc2a3575c3648b85b18a81b5ab570fb5a9c45fa592eb58e58ee850b58e6f25c58debd5458af97845876b19f5865448157f58c9057aad7145767f31d57661a9f564c93565606e48855604128545eb2a0
  | 7, 3 => 0x9eb86ca49e13164a9cf4740b9c66e5ab9bd674b99bc8334f9bbcfe5f9b6916489a7d73b999dba3bb992ad461992a6f0b97d8addb964b5a8895d2cc119546424994580ad79398e0249345e14992aa970792967d7792677485925b8bc49241ef5391a0241691863ebb91657f4891223d3590eed1d090b3b74b8f5b40ab8ee8f8598dd2e6d98d14c11b8c461a4b8af602e58a836d5f88a81302887f5fa987cc21bc87adece687341703863508a885a091e58508766b82dce69481f029b780abcf99804078107f5cbff07e190e847d5c793d7ce14cc37cc16fdf7b72526d7ac588ce7ab5bcec7aa1ce377a96225579cc812e78a547bc7891b3b8770f4e3f75ff193a
  | 7, 4 => 0xc13b0927c110e8e5bec2c28cbeb7bba7bd299b96bcfbe880bce62531bc767064bc20aa84bc0693bebc00cda0baef8eabbaa62ab4ba91efa4b9f51aadb9e3b15eb9ac9224b8a18bcab833ffb7b7fd87f4b762f0afb75e093bb74dab72b6945b02b6166fd6b53566ecb4e4a95bb4cbdf3db4b05ec9b4ae3198b331484eb32f8d75b0999e17b066581eaf69b01eaf39eb00af19960baeff2d8eaef8a561aee9ec70ae36bc5dae051815adcb392cad5db9eead551b1cac6d0390ab856e8daa5f28ccaa213212a9d1b302a99b710ca973f1b5a8a88f5da892e44ea70fd270a6f26c63a6a2b5e6a56fde09a4a088c4a25fa3a0a0a2af16a096d74ea05fc2c49ee86353
  | 7, 5 => 0xe8df144be89e8f0de631ca24e5db76aae5514195e4fb2e48e4063d6fe3828b93e214b9b9e201eb39e1ae80efe17cb21cdffac4cfdf155b97dec5635dde17f42adc6c9a6ddbb99604db2a61e6d96ae784d946d8ecd8d3f1efd869ccccd8534a6bd8077a85d6950074d523cb02d503f40fd3b632b0d38bc450d2855e18d1cf2b62d1814d14d122345cd0e8f364d0d5ac71d0acc847cfaf914dceef2316ce900a5ece7fd506cd39c9f0cd3587facd144f15cc603af1cba2ea2cca6672bfc9ea7394c9c2cb20c9b67325c92456fbc885181bc7862215c75b9e0ac7366336c67374c4c580489ec5375be9c4ba6a74c3f01dcec3efb6a9c33ee7e2c2071203c18f363b
  | 7, 6 => 0xffbd0d8eff95238afed8b612fe66fc6bfd6f68affd4f8bcbfc6db732fb6ff64ffb43d8d8fb17a60ffab66673f9818a2df93d6d4cf86c3f80f80397ccf7af5776f5ee16f0f5955851f51ce924f4e7e3c8f414322bf3f45547f33668d9f2c3a399f1e8a254f0c4dbcff0a4feebf01d1233ef882dceef362d54ef1030ebeeac7819ee9983a6ee994bf8ee6d608cecfb3426ec5232c0ec16e3e1eba9b53beba23326eaca1ee4ea70d81cea290f74e9a3dbc4
  | 8, 0 => 0xe39fa026d5d7a2ceceef2316c730a122c3e14ac6b98e8086b96ea3a2b762f0afaacb8ff09dcd98c6974979bd92b4184b7f5dffb97dae4e12569c8b9034b0cb8f2c356191258c480e202fbf561f16380d1e29e5df0d59fc0a09e2bbbd090d6eb4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xbc7383c0a251289d4e9434364d0e67403cb27e741f8e91e12ba9a09807a9c122541c40201074071ea287a86c4a94
  | 5, 0 => 0x2941c460786a895c7a5fb30d70f698d1e2066c0c624651420e1b070116618964c05038258dc190672128e0e50e050960ea77a0094ea2424846c9d8c145447a05b38040b7ab44c0dc
  | 5, 1 => 0xdc10e0ae2a9ae28594b3c99c1028c699e142702e16726a09ca4eb673654efa12a9c68cc1c214f8f2698419d0d02458302571414966b3280a0c14274240a5a02841987875bf06859
  | 5, 2 => 0x79175a6ce81995de06288f8aaa7293ccf00557271e50e823759cbe01009fe9c11a897f20012899f220e3ad4838129394e8513410da725e33d0b022989c18fe573ecf81b02afc040c
  | 5, 3 => 0x61a989c964b008045d01009ec09888d8a4638409ddb0051166380466ae4a30b013c1e61b0a0c44e957b32998ce021960f0a6f9ace50f873cc88ab71c65b51753c4437118429c7025
  | 5, 4 => 0x87010d63635c8062cb3180938096ca9c1eae673e04ea70106d785855995a6cd292ac041a129a1ed0e69405d0cf2c9b63ae5029384cec0126112e9079c0e4d528a0436a6011ee3e5d
  | 5, 5 => 0x1011583327008bb155c965fb1164bbe10721297da4cb763c1d24e1306c80f673aaa34594f288b2068da15da250e008b22674414aaf3573e4049e34b381e3e1f2ba1c268f0f9a4ee
  | 5, 6 => 0x12723d0412b44c627030a1a2ce138199d126f009dc0b6cb354f086121400f708809e2ef871a17eae763c1d2a735b35c07c18919af091b2d19c1434bb5a26359bb45105020a2244e
  | 5, 7 => 0x10a1c90678b5a0a0f7780813134e0d84af414009d20540385dc022c829d6ce0da59a4cb1f0187e592706c290f6d964e4f4380fa0c2778c30e46b670240a06873c17e635532d7e0f
  | 5, 8 => 0x4ec284f121c0517e0c358a17e6913a15e8ce770121d0d1f018970e760e046020329d310f022e4045b
  | 6, 0 => 0x138e17e4c1408c16440182d7c621a094307c029685e7d5f8485038499b866bb338700a01229b8a2660106c041b2c80ce6570300c9205058901623278e4381613800b262010d8e64f
  | 6, 1 => 0x11a532063b95c9231238014ea5601945a0608990980d370d8da03118308ea82b0500c9f278dd3443378d830a53310c68411406c2a2613011764e4b80c4ea10213068bb2088cb81b
  | 6, 2 => 0x2e08c62021384c98b0011cc282f3791c38071b018227d4399d3601062a0c47f131b822a8228e574a51788c18971b08cbc9a0108c6249189a45e761b26932c0138d804560105462a7
  | 6, 3 => 0x5a02406060181492640a1b95e1c121dc064a3100c9c6a1227cea663b02c36230e2ec4eba0e158b228059f0ee04320bc5aa508860d4432b1400667529d4d431088d80a2f312ecb417
  | 6, 4 => 0x3310d242d5e86400060898d80450106c4e77130d850390a928aa115086c4e02399d4ce5c1326428312a1880ac0611248a1a249043e3640a684e274d0d8281b0d0d916003d905329b
  | 6, 5 => 0x3387062c354914626e540700a03308a04e3801940e46e0609c0c36578983ea42509c0aa51ca5d349f5699cac271382c6e1800818cc0c258192e3701148069a06294300402a7c3000
  | 6, 6 => 0xdaa0c46717a481466380088092260944c310b154a600211509e1b0b2accc27399fc04362786c6c1c2586c3004480c46c0b1a2ac0c051c1043e01339dc86243ea0896041886cc46a
  | 6, 7 => 0xc0dc0c0a48010cc0203009746163aec3a232e11c06314d0bce6500219930183709c46bb1880cfaa94b98822270289c30c84c2fc30641389c2221118e8461b119243666311e48eaf
  | 6, 8 => 0x140d9728e2893c5e992282180541f02c0c1910290464f13a89800421198006423080706e11864fe9933a906273528a09e54481097c493989904af1f0003a051399c801c282a4a427
  | 6, 9 => 0x60286cc002008ee47311a94e3333294e6331c0e550900b009321b5500834275293c5aa539958e40549264dc1b3294082a5600c4cc4f371593c4a4d1150c1b4089448380c0b0cc0b
  | 6, 10 => 0x52865724d03008dc826180cd6770313c92231b0112e020109c661c630e83800130c46c021b8984667118c45e4f61009647d579a868bb210186a91601a80662012a8984f4fb295802
  | 6, 11 => 0x31fc481c142588a565a8d8ba6c01808003f0d240eea0138a112920e2088a6a45044061b2b1080c773688c026e118713423442a0d41c1786d7e0239b0c3e2320a6422af541d49802
  | 6, 12 => 0x330d80c282b19c226a54870d2556412404041b1849827338d0ac000419c469a131254ac11c21cce653308c4e062800c4e0418960349114104626528a5c941803198045626940087a
  | 6, 13 => 0x980c484e38930041b520644e272728c0256360444e91350dc70a01c844ac54010980c6d5d9cd006e318d038113305038013a998fe45119d40c050d13446c40e1e8542618a084eb7
  | 6, 14 => 0x30e00c50088c4787639aa132380209c1015279cc24312c8703602539407003138d882b7022446cb7139a862283689d524f08934f46d1f02822574d09cc2590596cac285d808721c
  | 6, 15 => 0x100b008a53302c62731a018220a0d8180c711b0a00a11189886227019c404ba23861766e0887192022606c34a35da604623021b8981c119b9402f0d89cce022f8083e63312904e9a
  | 6, 16 => 0xd9b004363309c5c261b154062f140105a04489cd3403010d88a11050cc90280cae1682310068e6992ba6806181581166393a808d4341326408475a134bc7a4201822020d8717047
  | 6, 17 => 0x11818901a0182c4ab75c06cac18310002241020c48e230c0947a7513a9404984d04c9e9d6131574061f958907a52819466a1391c060c51844980118a68c2111681822331311d4a55
  | 6, 18 => 0x350bc8e6f1188d181c39284a04b4186ce667020486c470329422a4018e92e5e6013c043a1b0cc621124300040239a5cae12010b4627a2391450125b1b126620304534140d9b8d401
  | 6, 19 => 0x310ec469b0029c18930c04c363e3b9b0822335188ee50500100628591a9502f131d83e661b26d5011139048a2311948222d138906c3a141946c2d0f8b4d6285b8286606011c49e26
  | 6, 20 => 0x10d0041b000c574362d924de2d1389c14295d11c625624b00620b552849804119d54a5e13aa534694b870bc8d3391d50492709c5c11370203605060c4e2c033828b2ae0206c3093
  | 6, 21 => 0x89584e66020d8ee2301ae88e020daac462d39010044935124c4a00a19cec230894c0403018d82c932e2a1700a1c124cc1b058089e8f239052cb51a09c466b330d850145d80d3206
  | 6, 22 => 0x27032e8a07328898062301ae00c1b248714a023006018a1001d4083a33000caaa08924066f11ae87004589dc4c273488cd4000d940d69b0228c4c2f24051627231088146e
  | 7, 0 => 0x20c0000e0289048370901864051b8381c32038142432100206412170cc4e03000b800040981048080209c48370d8383c1b020145a0400058482d0d87864240280c641b0f0783224
  | 7, 1 => 0x30003013120105c320988c48231408c16320f0640a190907c00000201424110e0146230188c822300e0c4501f1b84c6e320f0005c020f0207424030080004020003223120003c12
  | 7, 2 => 0x40080a2e1708c36371a00008320d86c6e010189c08240d8446000018904e111606438281200c603617010241c1b0e43200090900c12180540024018484e05120c072120e8c0241e
  | 7, 3 => 0x18a00037120202a0313838083300078640e008201c19008006233000e8081b0f038321e0d82000371800c1000170c000000c0601c11070b43c11178c000051780006201209c0800
  | 7, 4 => 0x118005e121c820081e0000c1c000009000120404c24310680806121989024041b8c450240980468080c85848131d0c85c16010146c04018084e03190100830190006424030301c23
  | 7, 5 => 0x180001c2e0e0080030018704830098e406190408c48081c8642a121b8900812030d85c120a8383e2e180d05201090485e051a02c08120709c40131b87c0a0e1b80c1604098902424
  | 7, 6 => 0x18b418121189006001184806040904c66180904c260308848040408844241e178040a28018443c24020143227000b80619
  | 8, 0 => 0x8100801008000200028040201008040804000040207008040005
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_333 roots_333 7 s ws hint
  | 1 => checkCutEntry dom_476 roots_476 8 s ws hint
  | 2 => checkCutEntry dom_527 roots_527 5 s ws hint
  | 3 => checkCutEntry dom_562 roots_562 6 s ws hint
  | 4 => checkCutEntry dom_586 roots_586 7 s ws hint
  | 5 => checkCutEntry dom_608 roots_608 7 s ws hint
  | 6 => checkCutEntry dom_617 roots_617 5 s ws hint
  | 7 => checkCutEntry dom_629 roots_629 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 9 (i % 64)))
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_630 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_333 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_476 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_527 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_562 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_586 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_608 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_617 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_629 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_630 goalM u ys) : RunD dom_630 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_630 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 23 0 = true)
private theorem z5_0 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 0 = true)
private theorem z5_24 : ∀ i, 24 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 24 = true)
private theorem z5_48 : ∀ i, 48 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 48 = true)
private theorem z5_72 : ∀ i, 72 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 24 72 = true)
private theorem z5_96 : ∀ i, 96 ≤ i → i < 115 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 19 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 115 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 (range_split z5_72 z5_96)))
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
private theorem z6_24 : ∀ i, 24 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 24 = true)
private theorem z6_48 : ∀ i, 48 ≤ i → i < 72 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 48 = true)
private theorem z6_72 : ∀ i, 72 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 72 = true)
private theorem z6_96 : ∀ i, 96 ≤ i → i < 120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 96 = true)
private theorem z6_120 : ∀ i, 120 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 120 = true)
private theorem z6_144 : ∀ i, 144 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 144 = true)
private theorem z6_168 : ∀ i, 168 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 168 = true)
private theorem z6_192 : ∀ i, 192 ≤ i → i < 199 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 199 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_24) (range_split z6_48 z6_72)) (range_split (range_split z6_96 z6_120) (range_split z6_144 (range_split z6_168 z6_192))))
private theorem z7_0 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 0 = true)
private theorem z7_24 : ∀ i, 24 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 24 = true)
private theorem z7_48 : ∀ i, 48 ≤ i → i < 72 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 24 48 = true)
private theorem z7_72 : ∀ i, 72 ≤ i → i < 81 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 72 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 81 → Z 7 i = true := (range_split (range_split z7_0 z7_24) (range_split z7_48 z7_72))
private theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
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
def RootG (s : Nat) := ((roots_630.map (· &&& dom_630)).sublists.all
  (rootCheck dom_630 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

theorem noCircuit : Lower dom_630 roots_630 goal_630 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_630

theorem low_630 : Lower dom_630 roots_630 goal_630 10 := S_630.noCircuit

def dom_631 : Nat := 0xffffffffffffffff
def goal_631 : Nat := 0xc8c888c8c8c877f7
def roots_631 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_631 : Lower dom_631 roots_631 goal_631 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 0, 32)] (by decide +kernel) (by decide +kernel) low_630

def target (x : Fin 6 → Bool) : Bool := (14467964198871136247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [11, 2]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_631.testBit r.val = true →
    roots_631.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_631.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_631, Avail mask256 roots_631 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_631 hfan 0 roots_631 roots_631 rfl hsup0
  set out := (execN C.gates roots_631).getD C.output 0
  have hout : out &&& dom_631 = goal_631 &&& dom_631 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_631.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_631 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_631 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_631).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_631)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_631).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_631 &&& mask256 = dom_631 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_631 = goal_631 &&& dom_631 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_631, hd63, hout]
  have hncT : ¬ IsConst dom_631 goal_631 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_631 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_631 roots_631 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_631, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_631 roots_631 0 roots_631 from rfl) hwsD
  have hL := low_631 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126549__k11_aux

theorem PEqualNP.Outside.V_meta_126549__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14467964198871136247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14467964198871136247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126549__k11_aux.upper, PEqualNP.Outside.V_meta_126549__k11_aux.lower⟩
