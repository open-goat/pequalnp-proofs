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
namespace PEqualNP.Outside.V_meta_126706__k11_aux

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

def dom_67 : Nat := 0x40004000400040
def goal_67 : Nat := 0x4000400000
def roots_67 : List Nat := [0xffff0000ffff0000, 0xffffffff00000000]
namespace S_67
def pairsG : List (Nat × Nat) := [(6, 22), (6, 38), (54, 22), (54, 38)]
def r1sG : List Nat := [0x6, 0x6, 0x36, 0x36]
def r2sG : List Nat := [0x16, 0x26, 0x16, 0x26]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x363636161616, 0x363636262626]
def goalM : Nat := goal_67 &&& dom_67
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb3db1ffe4441d91b21ffa8d8
  | 3, 0 => 0xb3db1ffeabd2bb2c4441d91b
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0xe28242
  | 3, 0 => 0xe2e4c82
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x8000800000000100000001000000000200000002000000000400040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 55 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_67 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_67 == dom_67) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_67 goalM u ys) : RunD dom_67 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_67 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_67.map (· &&& dom_67)).sublists.all
  (rootCheck dom_67 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_67 roots_67 goal_67 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_67

theorem low_67 : Lower dom_67 roots_67 goal_67 4 := S_67.noCircuit

def dom_68 : Nat := 0x4040404040404040
def goal_68 : Nat := 0x4040404000
def roots_68 : List Nat := [0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_68 : Lower dom_68 roots_68 goal_68 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4000400040004000, 6, 14)] (by decide +kernel) (by decide +kernel) low_67

def dom_75 : Nat := 0x404000004040
def goal_75 : Nat := 0x4000004000
def roots_75 : List Nat := [0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_75
def pairsG : List (Nat × Nat) := [(6, 14), (6, 38), (46, 14), (46, 38)]
def r1sG : List Nat := [0x6, 0x6, 0x2e, 0x2e]
def r2sG : List Nat := [0xe, 0x26, 0xe, 0x26]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x2e2e2e0e0e0e, 0x2e2e2e262626]
def goalM : Nat := goal_75 &&& dom_75
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4270c7c1387709d22ac19d5a
  | 3, 0 => 0x387709d2306ea5002ac19d5a
  | _, _ => 0
def SW : Nat → Nat
  | 2 => 8
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 2, 0 => 0x42e2d2
  | 3, 0 => 0xe2e4cd2
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x80800000000100000001000002000000020000000004040
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xa5a5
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_75 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xff00ff00, 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem syms_ok : symsG.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms dom_75 == dom_75) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_75 goalM u ys) : RunD dom_75 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) syms_ok h
def Z (s : Nat) := bar dom_75 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_75.map (· &&& dom_75)).sublists.all
  (rootCheck dom_75 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_75 roots_75 goal_75 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_75

theorem low_75 : Lower dom_75 roots_75 goal_75 4 := S_75.noCircuit

def dom_80 : Nat := 0x4444444444444444
def goal_80 : Nat := 0x4044444400
def roots_80 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_80 : Lower dom_80 roots_80 goal_80 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040, 34, 38)] (by decide +kernel) (by decide +kernel) low_68

def dom_83 : Nat := 0x44004400440044
def goal_83 : Nat := 0x4000440000
def roots_83 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_83 : Lower dom_83 roots_83 goal_83 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x40004000400040, 34, 38)] (by decide +kernel) (by decide +kernel) low_67

def dom_93 : Nat := 0x444400004444
def goal_93 : Nat := 0x4000004400
def roots_93 : List Nat := [0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_93 : Lower dom_93 roots_93 goal_93 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x404000004040, 34, 38)] (by decide +kernel) (by decide +kernel) low_75

def dom_413 : Nat := 0xc0c0c0c0c0c0c0c0
def goal_413 : Nat := 0xc04040c080
def roots_413 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_413 : Lower dom_413 roots_413 goal_413 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080, 6, 7)] (by decide +kernel) (by decide +kernel) low_68

def dom_422 : Nat := 0xc000c0
def goal_422 : Nat := 0x400080
def roots_422 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xffff0000ffff0000]
namespace S_422
def pairsG : List (Nat × Nat) := [(6, 7), (6, 22), (23, 22), (23, 7)]
def r1sG : List Nat := [0x6, 0x6, 0x17, 0x17]
def r2sG : List Nat := [0x7, 0x16, 0x16, 0x7]
def mpG : Nat := 0xf
def pool6G : List Nat := [0x171717070707, 0x171717161616]
def goalM : Nat := goal_422 &&& dom_422
def NN : Nat → Nat
  | 2 => 3
  | 3 => 3
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdd568dc82367d0f60bf62b85
  | 3, 0 => 0xdd568dc80bf62b85075e9b72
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
  | 0 => 0xc000008000804000400000c0
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0xcc33
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x6969
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 24 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_422 goalM u ys := by
  contradiction
def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa, 15)]]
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

def dom_434 : Nat := 0xc0c00000c0c0
def goal_434 : Nat := 0xc00000c080
def roots_434 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_434 : Lower dom_434 roots_434 goal_434 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x808000008080, 6, 7)] (by decide +kernel) (by decide +kernel) low_75

def dom_442 : Nat := 0xc0c0c0c0
def goal_442 : Nat := 0x4040c080
def roots_442 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_442 : Lower dom_442 roots_442 goal_442 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000, 6, 14)] (by decide +kernel) (by decide +kernel) low_422

def dom_446 : Nat := 0xcc00cc00cc00cc
def goal_446 : Nat := 0xc000440080
def roots_446 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_446 : Lower dom_446 roots_446 goal_446 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088, 6, 7)] (by decide +kernel) (by decide +kernel) low_83

def dom_455 : Nat := 0xcc00cc
def goal_455 : Nat := 0x440080
def roots_455 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
theorem low_455 : Lower dom_455 roots_455 goal_455 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c0, 3, 7)] (by decide +kernel) (by decide +kernel) low_422

def dom_466 : Nat := 0xcc000000cc00
def goal_466 : Nat := 0xc400
def roots_466 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffffffff00000000]
namespace S_466
def pairsG : List (Nat × Nat) := [(11, 15), (42, 10), (11, 10), (46, 14), (47, 15), (42, 14), (11, 14), (43, 15), (46, 15), (43, 10), (46, 10), (47, 14), (42, 15), (43, 14), (47, 10)]
def r1sG : List Nat := [0xb, 0x2a, 0xb, 0x2e, 0x2f, 0x2a, 0xb, 0x2b, 0x2e, 0x2b, 0x2e, 0x2f, 0x2a, 0x2b, 0x2f]
def r2sG : List Nat := [0xf, 0xa, 0xa, 0xe, 0xf, 0xe, 0xe, 0xf, 0xf, 0xa, 0xa, 0xe, 0xf, 0xe, 0xa]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xb0b0b0a0a0a, 0x2a2a2a0a0a0a, 0x2b2b2b0a0a0a]
def goalM : Nat := goal_466 &&& dom_466
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x103775aa
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc0000000000c0000000c000880000008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1feea68c6ad5
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x1cfc9191
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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

def dom_467 : Nat := 0xcc00cc00cc00cc00
def goal_467 : Nat := 0x4400c400
def roots_467 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_467 : Lower dom_467 roots_467 goal_467 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc000000cc000000, 15, 31)] (by decide +kernel) (by decide +kernel) low_466

def dom_473 : Nat := 0xcc00cc00
def goal_473 : Nat := 0x4400c400
def roots_473 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000]
namespace S_473
def pairsG : List (Nat × Nat) := [(11, 15), (11, 10), (31, 30), (27, 26), (31, 15), (27, 15), (11, 14), (11, 26), (27, 30), (31, 26), (27, 10), (31, 14), (11, 30), (27, 14), (31, 10)]
def r1sG : List Nat := [0xb, 0xb, 0x1f, 0x1b, 0x1f, 0x1b, 0xb, 0xb, 0x1b, 0x1f, 0x1b, 0x1f, 0xb, 0x1b, 0x1f]
def r2sG : List Nat := [0xf, 0xa, 0x1e, 0x1a, 0xf, 0xf, 0xe, 0x1a, 0x1e, 0x1a, 0xa, 0xe, 0x1e, 0xe, 0xa]
def mpG : Nat := 0x7fff
def pool6G : List Nat := [0xb0b0b0a0a0a, 0x1b1b1b0a0a0a, 0x1f1f1f0a0a0a]
def goalM : Nat := goal_473 &&& dom_473
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3b3c5b9c
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x243
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc000000c000c00088008800
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x1bcf250a7fff
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x4e31cba8031
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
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
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_473 goalM u ys := by
  contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_473 goalM u ys) : RunD dom_473 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_473 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) := ((roots_473.map (· &&& dom_473)).sublists.all
  (rootCheck dom_473 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_473 roots_473 goal_473 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_473

theorem low_473 : Lower dom_473 roots_473 goal_473 4 := S_473.noCircuit

def dom_475 : Nat := 0xcccc0000cccc
def goal_475 : Nat := 0xc00000c480
def roots_475 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
theorem low_475 : Lower dom_475 roots_475 goal_475 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x888800008888, 6, 7)] (by decide +kernel) (by decide +kernel) low_93

def dom_478 : Nat := 0xcccc
def goal_478 : Nat := 0xc480
def roots_478 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
namespace S_478
def pairsG : List (Nat × Nat) := [(11, 15), (2, 10), (6, 7), (6, 14), (3, 7), (11, 10), (3, 15), (2, 14), (2, 7), (6, 15), (11, 14), (3, 10), (6, 10), (11, 7), (2, 15), (3, 14)]
def r1sG : List Nat := [0xb, 0x2, 0x6, 0x6, 0x3, 0xb, 0x3, 0x2, 0x2, 0x6, 0xb, 0x3, 0x6, 0xb, 0x2, 0x3]
def r2sG : List Nat := [0xf, 0xa, 0x7, 0xe, 0x7, 0xa, 0xf, 0xe, 0x7, 0xf, 0xe, 0xa, 0xa, 0x7, 0xf, 0xe]
def mpG : Nat := 0xffff
def pool6G : List Nat := [0xb0b0b0a0a0a]
def goalM : Nat := goal_478 &&& dom_478
def NN : Nat → Nat
  | 3 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa229b4de25ad4781
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 10
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0xe0f93
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc00c0c088884444
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x2421120cac71538e
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xdeebe7dd63559caa
  | _ => 0
def HintB : Nat → Nat
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 16 (i % 16)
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) := ((roots_478.map (· &&& dom_478)).sublists.all
  (rootCheck dom_478 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_478 roots_478 goal_478 4 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_478

theorem low_478 : Lower dom_478 roots_478 goal_478 4 := S_478.noCircuit

def dom_481 : Nat := 0xcccc0000cccc
def goal_481 : Nat := 0xc00000c480
def roots_481 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
namespace S_481
def pairsG : List (Nat × Nat) := [(11, 15), (2, 10), (6, 7), (34, 38), (35, 39), (6, 14), (6, 38), (3, 7), (47, 39), (42, 10), (11, 10), (46, 14), (46, 38), (47, 15), (3, 15), (6, 39), (2, 14), (2, 38), (2, 7), (34, 39), (6, 15), (3, 39), (42, 14), (34, 10), (46, 39), (11, 14), (35, 38), (42, 38), (43, 15), (3, 10), (6, 10), (43, 39), (35, 7), (46, 15), (11, 7), (43, 10), (47, 7), (46, 10), (47, 14), (47, 38), (2, 15), (2, 39), (34, 14), (3, 38), (42, 15), (3, 14), (35, 15), (34, 7), (42, 39), (11, 39), (35, 10), (46, 7), (43, 14), (43, 38), (43, 7), (47, 10), (34, 15), (11, 38), (35, 14), (42, 7)]
def r1sG : List Nat := [0xb, 0x2, 0x6, 0x22, 0x23, 0x6, 0x6, 0x3, 0x2f, 0x2a, 0xb, 0x2e, 0x2e, 0x2f, 0x3, 0x6, 0x2, 0x2, 0x2, 0x22, 0x6, 0x3, 0x2a, 0x22, 0x2e, 0xb, 0x23, 0x2a, 0x2b, 0x3, 0x6, 0x2b, 0x23, 0x2e, 0xb, 0x2b, 0x2f, 0x2e, 0x2f, 0x2f, 0x2, 0x2, 0x22, 0x3, 0x2a, 0x3, 0x23, 0x22, 0x2a, 0xb, 0x23, 0x2e, 0x2b, 0x2b, 0x2b, 0x2f, 0x22, 0xb, 0x23, 0x2a]
def r2sG : List Nat := [0xf, 0xa, 0x7, 0x26, 0x27, 0xe, 0x26, 0x7, 0x27, 0xa, 0xa, 0xe, 0x26, 0xf, 0xf, 0x27, 0xe, 0x26, 0x7, 0x27, 0xf, 0x27, 0xe, 0xa, 0x27, 0xe, 0x26, 0x26, 0xf, 0xa, 0xa, 0x27, 0x7, 0xf, 0x7, 0xa, 0x7, 0xa, 0xe, 0x26, 0xf, 0x27, 0xe, 0x26, 0xf, 0xe, 0xf, 0x7, 0x27, 0x27, 0xa, 0x7, 0xe, 0x26, 0x7, 0xa, 0xf, 0x26, 0xe, 0x7]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [0x2f2f2f070707, 0xb0b0b0a0a0a, 0x2a2a2a0a0a0a]
def goalM : Nat := goal_481 &&& dom_481
def NN : Nat → Nat
  | 3 => 1
  | 4 => 91
  | 5 => 198
  | 6 => 31
  | 7 => 2
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb6ed6f1c
  | 4, 0 => 0x98a2867e963100d19415293a8b3e1d11886d00618233c1fb807e6d907e6295f97c455cca782f695c77e4568c7609e80f7585d3e6737e24e3726bae4f709043286f25e0b46d8fbfb2688ad26062df08d96258bf5761daa61060c331425e5110f95dc683305dc095d756d21258550ef3d954b63ac15433d6b55423b2de52ba33a152b18c4d5095b4b64c40466b491ffd4d481c754046009da93ec8bc763ea6266e3c5dfc082f0f751a2e58bc822cd7ecc129ba82b12813b67027c895c12482bd3e1d59f3691c2619211955720418a0341317399a6d15004dcd0d8ac98e09fa756309649ad108300c7807e322440748c33a064307a7061434e101de550d0128c617
  | 4, 1 => 0xfb3d2878f93b223cf7e6a8f7f5cad160f36d69d4dfea71a5d7d714d5d6cef2c9d460cdd3d2c2475cd15c1402caeb6b8eca6921bdca33d833c8c6eca3c42827bcc054339dbfe18eabb2b2b33aaec697edacda3f2ca884d0e1a6fee52ea544c0229cbbdc059ba21e819b0d46ec
  | 5, 0 => 0x5095b4b6507184d15004bb714ea9d9144dcb0a1b4951a6aa44fdb628444d36fc443e8ac842001d2941e65b00388d9e7a37500d9536374b1433c6704633b54e0b327dfa783217312530e8a2522fea923e2fd0a23e2e95f2642cdbee792abe05d02851dd51280b0f1c262d902125ef378524ee220622a4a38e2150729e2075ca471fe0554c1eab29791db59c0e1a5738f719a80fd91841c26b17d1fdf2165e6646161a957d15d6583111cb1ba610484dbb0d8beb080c8a12c30c1e61a50a028a0e090fbde0090ed0da07cdd7e706f3e64905d2322605ad1bc30575a81f052a250d04eaf7d0037a025e0373ca700157f2d900e8acac00ba45af008f065f007923e0
  | 5, 1 => 0xa2b55e9da27b22d4a226010aa14ae3e69e673da79c10aeb395fb4aee928ea28a91f75c2991e72f9e91d3c4e2918ff9118ffadc308fdb84928dee485c8985accf87de92f685a5ac018432447f8233c1fb8230f8c88224b6397f33a33e7ee92e047ecbbead7ccd566d794e640376b92d6a76a466b5767dbce66f6479636ef3b42d6ee507f96c8cd8316aba616f6a71009a6740b26d672d47b1668ce5b36558575a64bc9b5d6412625d63c60add636c7bb86216bc9c61f68ac65ffae5055f069fef5e3e846d5cbdae565b8f1f835aa1d6bf59ddaafc598bc74e593c6f9557f8e8c857a481355717b5985606fe45550ef3d95442b0d352b18c4d5226d93c50c5b0ab
  | 5, 2 => 0xf7db9055f76adbd3f5cad160f3594bb3f2330f94eef5c308ed2b80c1ebeacfd0e8b92bb2e86667f3e7d76a4ae5a1d08ae57f3a82e177e474df5c0cdddf341a4ede6940afddd05d7cdda6b872dd275ab6dc4d6918dc1178e6d5e8892ed314e531d2c2475cd2a8575cd1bc9059d0a66fc5cea1a9d5cd95baeeca0fd623c9f2642bc9b52313c90dbad8c6542a6bc30a2d56c1ed667ec19ce1d0c13aad3fc00753bbbf810a39be12ae81bcd8e514baa15961b9e5f938b973e99ab802e7fdb72db6fdb705f5deb3fa5d3ab18ba78bb1283547afd9d72faf61c7e1acda3f2caccb336aac4945e7abe685f8aa2d6e50a801da2ba563cd9aa544c022a49e2736a475bb39
  | 5, 3 => 0xfe9e6e18fa47a4d5f9f84d1cf9482706f9380276f83591ce
  | 6, 0 => 0xfdab6020ef1fa70be177e474df5c0cdddc1178e6c9b52313c13aad3fbf3f077eb9e5f938b16afbb5afd9d72fadedfb8da226010aa1443fa29f0ea5e29694300e8f3f7c07853359fe777f83d96946ac87663808c2609c15525de290913ea02f563b918b912fea923e2851dd511ec52cb20c1e61a50a028a0e097190c9
  | 7, 0 => 0x6946ac873ea02f56
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 39
  | 7 => 32
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x14df3c3
  | 4, 0 => 0x78e578145e343024a73088d478c03014a6f0886478bd007478bd5814991de2f498bce0d4a53088d480f17a0478bce06498f179b4a4f0886498dd78d4a73578d4
  | 4, 1 => 0x988088d4788088649911e114ad31e2f4a73160d4a6f16064a6f1c914a715caf478443014a6f178445ea5006478c100649719e2f498f11a24a73de2f498f100b4
  | 4, 2 => 0xa731e2e4a6f1cac498f17904992100d4a4bc6864a731e12490f10064a735e2f498f9e234a6f162b498b118d498f1781478b1186478bc201478bd005498f11204
  | 4, 3 => 0x5e34301498d100d478d10064a6bd58d498f9e2045e8c686498d978d478d9786478e5623498f1789498f18014b14dcaf4a53243c4a6bc686492e57a0498f11924
  | 4, 4 => 0x988d10d498f1601498f1c2f4464468648cbd00d4a741e2f478443024a6f1783478bcc0645e806864991178d478bcd864a731e2c498f1d2c498f08814a6e578d4
  | 4, 5 => 0x992213c4a331e2f498bc681478bc30144044686498f178f478bc1814a519e2f498f1bac4a73178d498f10a04
  | 5, 0 => 0x98bd0171ab31e2f4a8d6bcc78808abc5e80b86598f101a22a0264478bd2bcc72bd02cd98f17a359909e395eb31caf4069662f40446abc5e80886598f1d2f46b317a03a35663c5e8022cc78ad0115
  | 5, 1 => 0xa731e2f02b31e344669664578bcd2cc5e8c68659d31e2022b31e2f40796bcc5ea102bc5ead01d5a531e2f22b317a84069663c5e8002cc78e5011598c97a01ab31e2f4021404c5e806a0078bd0064
  | 5, 2 => 0x98fde2022b317ab46356a4c78bd1a80a731e2f49b31e2f40b31e2f460569cc78bcbacc78bd00c598f17a01aa0262322351e395e80ea80788c886478bd00606b31e284045404678bd024c90f1ca05
  | 5, 3 => 0xf10110c931e365ea169cc788c8ad578bd0065ab31e2b40b31e344069662f403432cc78bd195598f11911ab15e2f461966395e8c6acc78dd7a35aef17a30cb31e2f4e81663c5e80facc78bd2a05
  | 5, 4 => 0x98f17a440b317ab40356a4c78bd02bc5ead006598bd00d14b31e2f460d663c5e800acc78bd00e5a531e2f0cb320bc5e8169cc78bd628098f1781498bd4231aa0262022351e2f508c32d598bd00d5
  | 5, 5 => 0x98f10111ab31caf4035663c5e80e2bc72bd006598f17ad46b4263c5e8d404c78bce200a531e11498f17ac46b5e62f40355ebc5e8032d5a531e2f598bd01a1ab5de2f40195e2f4068328098f1baf4
  | 5, 6 => 0xaf4e63c5eb31e3b5e81663c5e801a805e8c686478e57ab40b31e232e45694c78e57acc5ea100d5a731e2c46af17a84019403c5e181257a531e2f578bd18608a029cc7845294c78bd5acc78bd0155
  | 5, 7 => 0xa731e2f50b321bc5e81663c5e8032bc5e80304578bd18d0cb31e2f40595e315e8032d39915e2f599297a01ab31e2f5a81684c78bd02d298f17a8598f17a328b29e2f4019663c5e180ad778e57a05
  | 5, 8 => 0x98f17a014a0263c588d263c6abd5acc94f142050131e20229317a01a21402f4034324c7880b915a7317a31ab317a5463569bc5e8c32cd98bd18d598f17a640a029cc78b1294c94f17acc7880e915
  | 5, 9 => 0x98f1caf40af17a01a19664978bd02cc7af17a05a6f17ab46a0294c5e352bcc78bd02809921e2040149e2f0c931e232219663c5ea91acc78bd014598f17ab40b3233c5e81663c5e68bacc78d97a35
  | 5, 10 => 0x98bd1971ab4a63c5e35404c78d97a5798f1191578bd1970cb31e2f5081663c5e8c22ce98f17a05014e62f1a93662f403569bc72bd1a80a6f178649f31e2f46b317a01a31663c5e80cad8a731e2f5
  | 5, 11 => 0x99157a846b31e2f404d403c5e180a0098f1a204a731e3a5eb4e63c5e356bcc5ea11acc7ef17a0598f10110ca029bc5ead2645788c8acc78e519159915caf46a0262f4635003c5e8c324c88f17a35
  | 5, 12 => 0x1e2f407432bc5e8c303578bd00602b3e63c5e81663c66bd4280a6f1caf4
  | 6, 0 => 0xaf31e2f46b31e2f568d404c788c8a4c78bd18650131e2f40931e2f405d663c5e808acc78bd01d50131e2f46931e2f465d405398f17a4c78bd00d5014a63c5e80262f4035003c5e80325398f17a35
  | 6, 1 => 0x131e2f4635664a78bd028098bd18d400f17a30c931e2f5081663c72bd02d798f17a0598f17a034b31e2f5681663c5ea11a8098f10114ab31e2f40b31e2f4019664578bd1acc78e57a35
  | 7, 0 => 0x98f17a0498f17a34
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0x4040000444400cc0000cccc00cc000000cc00cc0000000000c00000c0c000c0000000c0004400004444004400000044000c0000cccc00000000cccc00000000ccc000000000cc0000000000c0c00000000088880000000044440000000000cc
  | 1 => 0x4444000044004444000040404444000000004440000044404400000044444400000044004400000000004040000044444040000040404040000000004000000040000ccc00000ccc0c0c0000cccc0c0c00004c4c0c0c00000c0c044400000444
  | 2 => 0xc0c00000c0c0c0c00000c080c0c00000c000c0c000008080c0c000000000c0800000c080c0000000cc00c0000000c000c000000000008c8c00008c8c88cc000088cc88880000cccc88880000888880c0000080c04c0c00004c0c444400004444
  | 3 => 0xcc0c0000cc0ccc0c00000c0ccc000000cccccc000000cc00cc000000c000cc0000008800cc0000000000c8c80000c888c8c800008888c8880000c888c4c400004444c4c00000c4c0c4440000c444c0cc0000c0ccc0c00000ccccc0c00000c4c4
  | 4 => 0xcccc00004040cccc00000c0ccccc000000cccccc00000000ccc400004444ccc00000ccc0ccc00000cc00ccc00000c0c0ccc000004440ccc000000000cc880000cc88cc8800008888cc440000cc00cc4400004444cc400000cc40cc4000000000
  | 5 => 0xcccc0000cc88cccc0000cc00cccc0000c888cccc0000c0c0cccc0000c000cccc00008888cccc00004444cccc00004440cccc00004400
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x901970048df826e706ef0566bfc4ff504ef0164bfc0fe504c401048800180000000401080640000000401080641008700409f806e1008700409f806e706ef0566bfc4ff2022b046237c4e72020004421084652020004020004010000000401080642022804222044810000300401780660002b006037c0e6
  | 1 => 0x909942209c81a08909942249d89a6c909942209c81a08809102249509a64809132249579a66809102209401a00809102209401a00008032241179866008002241109864008002201001800008002201001800f77ff0dfeffc6fff77ff0dfeffc6fff77ff0dfeffc6fff77ff0dbeef469b901970048df826e
  | 2 => 0x8800f24110b96408800f20100390008800f20100390008800f20100390008800f20100390008800f20100390028a00f603003d0108800f20100390008800f201003900ff7ffddbeef679b7f6efddf6bfe5ff6f66bddf637e5f76f668ddb620659108000d04010a164f7fff2fbfef5e9b909972249df9a6e
  | 3 => 0xfffffffbfef7f9bfffffffbfef7f9bafb3bfefb77ffe7afb10fe9b403f018f910fa99403b00afb10fe9b403f018f910fa99403b006fe68ffb7207d916fe68ffb7207d916fe68ffb7207d9198997f249dfbb6e88910f24950bb6498997f249dfbb6e58ceff365bff9fe28a2bf66337fde708803f24117b966
  | 4 => 0xdfdd4fbddd8bb7cfffffffbfef7f9bdfdfffbfdfffbfedfdd4fb9dc83b189f997fad9dfbb6eafb10fedb50bf65afb10fe9b403f018f910fad950bb648f910fad950bb648f910fa99403b00eff78ffbf607f91eff78ffbf607f91bfb94fe9bc83f099f997fad9dfbb6eafb10fedb50bf658f910fa99403b00
  | 5 => 0xffffcffbfe87f99fffd4ff9fc83f19ffffcffbfe87f99dfdd4fbddd8bb7cdfdd4fb9dc83b18ffffcffbfe87f99dfdd7fbdddfbb7edfdd4fbddd8bb7cdfdd4fb9dc83b18
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x494246862c10e22fffffffffffffffa6b8a958d2e91dc2230a808d2a9158f7bffd79f7ff9fda6b8a958d2e91dc6b42ce86ec31e6a22008800c021048ddcf57f72d56ea7ddcf57f72d56ea7ddcf57f72d56ea7594756a72d16e23d58f557125568a5948d11710146085494246862c10e22848801500040084
  | 1 => 0x6b42ce86ec31e6a6302cc00e43186822008800c0210486b42ce86ec31e6a494246862c10e22494246862c10e220000000000000006b42ce86ec31e6a6302cc00e43186822008800c021048410244002410820aef8abdedae97deddcf57f72d56ea7494246862c10e220840028608006022a408a86c82164a
  | 2 => 0xf7bffd79f7ff9fdf7bffd79f7ff9fd7337fc29f7bf979b6bdb979d3ef1dd2230a808d2a9158d5bf757937de9b5594756a72d16e235107542125168210000000000000009cfd33ff1bce797b6bdb979d3ef1ddddff77ff3fdefb794bd317913ce195b6bdb979d3ef1dd494246862c10e226b42ce86ec31e6a
  | 3 => 0x594756a72d16e23084002860800602ddcf57f72d56ea7594756a72d16e23510754212516821100510210106001000000000000000f7bffd79f7ff9fdb6bdb979d3ef1ddd5bf757937de9b56b72ee8efeb9f7afffffffffffffff7b47dea7ed37e6bf7bffd79f7ff9fdffffffffffffffffffffffffffffff
  | 4 => 0x6332ec08f6b99782a70aa8edaa975aa6b8a958d2e91dc2230a808d2a91586b72ee8efeb9f7afffffffffffffff7b77feafffbff7bf7bffd79f7ff9fd6b72ee8efeb9f7a2230a808d2a9158ddff77ff3fdefb794bd317913ce1957b47dea7ed37e6b6b42ce86ec31e6a7b47dea7ed37e6b22008800c021048
  | 5 => 0xfffffffffffffff7b77feafffbff7bf7bffd79f7ff9fdf7bffd79f7ff9fd7337fc29f7bf979b6bdb979d3ef1dd6b72ee8efeb9f7a6b72ee8efeb9f7a6b72ee8efeb9f7a
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2840000091010002040000061030001840400061000001440400051000000840c00021010000840000000040000000c0000002000000040000000
  | 1 => 0x230052000003840c000d1030002840c000a101
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 48 (i % 16)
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
private theorem wireChecked_64 : ∀ i, 64 ≤ i → i < 89 → wireOK i = true := span_ok (by decide +kernel : span (wireOK) 25 64 = true)
private theorem wireChecked : ∀ i, 0 ≤ i → i < 89 → wireOK i = true := (range_split wireChecked_0 (range_split wireChecked_32 wireChecked_64))
def wireS (i : Nat) := if i < 89 then wireAt i else 0
def wireD (i : Nat) : Nat × Nat × Nat := if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
theorem wire_eq (i : Nat) : wireD i = (wireS i, projBit r1sG (wireS i), projBit r2sG (wireS i)) := by
  by_cases hi : i < 89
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
  | 3 => 1
  | 4 => 107
  | 5 => 198
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x6640bd56
  | 4, 0 => 0x8b3d4f9a86795783866d3617859d98ee853359fe7cd401427b6a3b9a794e6403781119d2769778c4767dbce671b0bc9a71272b6b6d3b850d6946ac8767e39d46668ce5b36558575a64b7b9cf6175920960ec5ada5f069fef5e85e7f55e4010415b83f27852bff4f152269b9e51cfe043517317294ef6390248287e9447543662467cd9f945385ecb3ea02f5638388ba837c245c137c04e9b33f616da33d1f96e2fea923e2ef9929b2944eb35280b0f1c27519f7f2729139e25ef378525eb4a8e24885b962439e31a2150729e1f25b1241ec52cb217e3d90c1771916e12cba9ed0d19d16a0c1e61a50b4070f30a028a0e05ad1bc303c40ff802d89ee001a83861
  | 4, 1 => 0xffc27d76fc17e459f83591cef7b1b95df6a9f56df3594bb3f09f84dfec1d2c32eb0fabece86667f3e7148c3fe177e474df5c0cdddea0da6bdda6b872dd5aaa43d892867cd0a66fc5cd0060bfc8b2ce82c8630c97c19ce1d0c00753bbbf810a39be28f178bd243666b9fd316ab76397fcb3fa5d3aafd9d72fad20105ba8d7cbdea77f8582a668f94aa599ca97a47c81449ea6fb689a15e0779560d68a94ea90a38dfaac4d8c1c0f3a8bbdd712
  | 5, 0 => 0x5edf2f9e5de290915c72a5a75922a12457b2ddd1578a7b97557e10c852d5628e4dbd088f4a6d040c462314ad45b6f7be441bf4c042cdab1241fc6bb6400db8b93fca83693ea02f563d248d483bc354113b918b91396be52c391f8dac35f5982135b2d1b334180dfa3398073c333c1360321466442ffb598e2f372dcb2d526b972d0c60a02c7138672ad79397284e7dca273ffb09261f337a24035be323248cea22f2a86e224240671ec52cb21e7617331de688631ca64cf71c5a3f9c1bcfce751bb688ed1b107a8d1a02ad38190a760716ee9e70136110bc1171daff0f36bb2f0eeae6200b90cde309724a72097190c907d77d47076de91304bb73d60017889f
  | 5, 1 => 0xa551bf3ca47c8144a41b89d6a305d04fa2ef3dbda1443fa2a06d7ffe9f6958f29f24b6989f0ea5e29f08bfc59cee0eb99badad3a997004a69863b02597542d0f9694300e9560d68a94988a4d923e8263905908ca8f3f7c078f20901e8e5e43778d220ee88c5f78ad8a9ab1d38960d5ba8681b816866d3617853359fe83ed315483477e5c8304b7ee8089deef7fb561497f6b157c7b9e62157abd506979750ca578ead76d777f83d976ceffd67632c0e975f030dd74bd87a97491e144716a318270c991de6f3c20ab6ce8c4fd6b54cdbd6ab435ea6985d3166946ac8768c9e6c16750def86669d142663808c2661b924f653507616519d69660ec5ada609c1552
  | 5, 2 => 0xf7fe265df6984f88f5cf4d16f53f6d67f4812635f203b5aaef1fa70bef0192a8ed3ecec6ec65e037eb813b9ceaeeffd3e9b0236ee7e2b270e7249e75e5a56030e3898899e2e56dd7e1e39592e1bb5322e1157c36e003fa84dde06acfdafa8656dacf2aeed8cee1ebd8cd4d3fd8a80143d892867cd6b175a8d613224fd5d2a6afd593fd90d53ca3cdd453e4c3ced702cecdf8be7accc45ea2cbeabcd3ca98f036c8b2ce82c7fda024c762f7b5c7194bb9c61e19e9c5ca5d8cc47929dac3ae85f5c2318cbdc20ef6b5c1507b11bf3f077ebcc5eb91b5c38cc2b5634160b2198507b16afbb5aff7a034afa5eca0adedfb8dab29deb0a8a9fd00a78235d5a7296d22
  | 5, 3 => 0xff4a5ac5fdab6020fd2e832efbfa5642f9de7eabf8ffafb2
  | 6, 0 => 0xf6984f88d613224fc47929daaf9a20daab6ca51e83477e5c7b9e62157632c0e95c72a5a75922a1244fb9bf744b8c43b842cdab123fbf074d35f5982122f2a86e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x90066294f33dc0404e631481039c0439a9011ca03c6b500859394b23e04324c5019a00280f2280f
  | 4, 1 => 0x110400506315c08cda9a008541146790ce034a64148e03cc103cc0
  | 5, 0 => 0x10000310cf000261014120c010088130080310440882572e010000a315e6004ca780853100008402
  | 5, 1 => 0xc5100040100112c501040020406308050802a0988900021511e0681c431010314045980480006
  | 5, 2 => 0x8086300c1018c00b84a7ac40001ee20162040010188001001080000282f280202b8000808640006
  | 5, 3 => 0x1427a9ed
  | 6, 0 => 0x8020004000000000020
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 9 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 30 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 5 s ws hint
  | 1 => checkCutEntry dom_434 roots_434 5 s ws hint
  | 2 => checkCutEntry dom_466 roots_466 4 s ws hint
  | 3 => checkCutEntry dom_475 roots_475 6 s ws hint
  | 4 => checkCutEntry dom_478 roots_478 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 5 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_481 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_434 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_466 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_475 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_478 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_481 goalM u ys) : RunD dom_481 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_481 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_72 : ∀ i, 72 ≤ i → i < 91 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 72 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 91 → Z 4 i = true := (range_split (range_split z4_0 z4_24) (range_split z4_48 z4_72))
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 198 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 198 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72)) (range_split (range_split z5_96 z5_120) (range_split z5_144 (range_split z5_168 z5_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 24 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 24 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_24)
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
def RootG (s : Nat) := ((roots_481.map (· &&& dom_481)).sublists.all
  (rootCheck dom_481 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 8 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_481 roots_481 goal_481 8 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_481

theorem low_481 : Lower dom_481 roots_481 goal_481 8 := S_481.noCircuit

def dom_482 : Nat := 0xcccccccccccccccc
def goal_482 : Nat := 0xc04444c480
def roots_482 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_482 : Lower dom_482 roots_482 goal_482 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000, 2, 18)] (by decide +kernel) (by decide +kernel) low_481

def dom_490 : Nat := 0xcccccccc
def goal_490 : Nat := 0x4444c480
def roots_490 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
theorem low_490 : Lower dom_490 roots_490 goal_490 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0, 3, 7)] (by decide +kernel) (by decide +kernel) low_442

def dom_491 : Nat := 0xcccccccc
def goal_491 : Nat := 0x4444c480
def roots_491 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
namespace S_491
def pairsG : List (Nat × Nat) := [(11, 15), (2, 10), (6, 7), (2, 18), (6, 22), (6, 14), (3, 7), (23, 22), (23, 7), (19, 18), (11, 10), (31, 30), (27, 26), (31, 15), (3, 15), (6, 30), (2, 14), (2, 7), (2, 22), (6, 15), (2, 26), (27, 15), (11, 14), (3, 18), (3, 10), (23, 30), (6, 10), (19, 26), (23, 15), (11, 26), (19, 22), (6, 18), (19, 7), (11, 7), (27, 30), (31, 26), (31, 22), (27, 18), (31, 7), (27, 10), (23, 18), (31, 14), (2, 15), (2, 30), (19, 15), (3, 14), (6, 26), (3, 26), (3, 22), (19, 30), (11, 30), (23, 26), (11, 18), (27, 14), (19, 10), (27, 22), (27, 7), (23, 14), (31, 18), (31, 10), (3, 30), (19, 14), (11, 22), (23, 10)]
def r1sG : List Nat := [0xb, 0x2, 0x6, 0x2, 0x6, 0x6, 0x3, 0x17, 0x17, 0x13, 0xb, 0x1f, 0x1b, 0x1f, 0x3, 0x6, 0x2, 0x2, 0x2, 0x6, 0x2, 0x1b, 0xb, 0x3, 0x3, 0x17, 0x6, 0x13, 0x17, 0xb, 0x13, 0x6, 0x13, 0xb, 0x1b, 0x1f, 0x1f, 0x1b, 0x1f, 0x1b, 0x17, 0x1f, 0x2, 0x2, 0x13, 0x3, 0x6, 0x3, 0x3, 0x13, 0xb, 0x17, 0xb, 0x1b, 0x13, 0x1b, 0x1b, 0x17, 0x1f, 0x1f, 0x3, 0x13, 0xb, 0x17]
def r2sG : List Nat := [0xf, 0xa, 0x7, 0x12, 0x16, 0xe, 0x7, 0x16, 0x7, 0x12, 0xa, 0x1e, 0x1a, 0xf, 0xf, 0x1e, 0xe, 0x7, 0x16, 0xf, 0x1a, 0xf, 0xe, 0x12, 0xa, 0x1e, 0xa, 0x1a, 0xf, 0x1a, 0x16, 0x12, 0x7, 0x7, 0x1e, 0x1a, 0x16, 0x12, 0x7, 0xa, 0x12, 0xe, 0xf, 0x1e, 0xf, 0xe, 0x1a, 0x1a, 0x16, 0x1e, 0x1e, 0x1a, 0x12, 0xe, 0xa, 0x16, 0x7, 0xe, 0x12, 0xa, 0x1e, 0xe, 0x16, 0xa]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [0x171717070707, 0x1f1f1f070707, 0xb0b0b0a0a0a]
def goalM : Nat := goal_491 &&& dom_491
def NN : Nat → Nat
  | 3 => 6
  | 4 => 21
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb251ad1eae48cb4c929e5ce67b621d98523192060bb8c862
  | 4, 0 => 0xd30b2401d2c7129db7155129b3725a6bb286083d990c77f095c5f5c490fbeb7f7ec082967b95347b78387a6b74a612e17281243965cdd8715ac136f647c4ff38338bee692a4dbbc31a7162bc17e180030e9bfa4f
  | 5, 0 => 0xff3701b3f082151298fb6bec965e3e337af292b35d7b4f3e42e3151341c98dca3b43d11138b57d8820f59045
  | 6, 0 => 0x23afa88d
  | _, _ => 0
def SW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def SB : Nat → Nat → Nat
  | 3, 0 => 0x1c709cce439b4e6c380ef339da673
  | 4, 0 => 0xc49874934e34b48e64941494730e24c49a749396a461cc24945494734e24c4949491cc44729224a49ca4934e64939274
  | 4, 1 => 0x9394848b142494587404d8739c9874
  | 5, 0 => 0x564e6294127292809458a4939872a831262900e628492731475049cc3a49ee61d41261cc80939a74
  | 6, 0 => 0x9398a4
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xcc44cc44cc00cc00c4c4c4c4c0c0c0c0c0c0808088888888808080804c4c4c4c4444444444004400404040400c0c0c0c00cc00cc0000cccc0000c4c4000088cc
  | 1 => 0xcccccc00ccccc4c0ccccc0c0cccc8888cccc8080cccc4400cccc0000cc88cc88cc80cc80
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x4db44efea47fbc3f4db402fe20603c018e084f58961fa9be8e0843589608a9b48e08035812002980ffffb3ff7be07fc18e0803581200298071f7fca7edffd67f00004c00841f803e0000000000000000000040008408803471f7bca769f7564bb24bfd01df9fc3fe5015ec02a5dfc47f00004c00841f803e5015ec02a5dfc47f
  | 1 => 0xeffe13ff7a603f81afea53fdde28bbb4afea53fdde28bbb4ffffb3ff7be07fc1afea13fd5a203b80afea13fd5a203b80afea13fd5a203b80ffffb3ff7be07fc1cfbc03fe32603d81
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0xfeffffbcfffdfebbba6efe8c3f79fc23ffffffffffffffff73a73e57526fe9f551871c57522ee9d501001443102a614501001443102a6145feffebbcefd59ebafeffebbcefd59ebaba6eea8c2f519c2272a72a14424588b08c58c1a8ad90160a45910173c08603dcab6036c3156b6567ab6036c3156b656701001443102a6145
  | 1 => 0xfeffffbcfffdfebbffffffffffffffff77bfff7ffafffbfd559fdd7ffabefbdd559fdd7ffabefbddfeffebbcefd59eba549fc93cea949a98bb6efecf3f7bfd67bb6efecf3f7bfd67
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x922002840450800510008202084041080000040000600008000080000
  | _ => 0
def wireAt (i : Nat) := fld (WB (i / 16)) 32 (i % 16)
def p1At (i : Nat) := fld (W1 (i / 16)) 64 (i % 16)
def p2At (i : Nat) := fld (W2 (i / 16)) 64 (i % 16)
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
  | 3 => 1
  | 4 => 31
  | 5 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x9558752e
  | 4, 0 => 0xffc2187af141d9e3ebc2f8f1d39bd47dd33900aad24bb4bdc2a1b03ab699f349b4be3964a8800abea3a4ed7d9a0ffbc193d1dccd8d01353f7d9fdd83760c485d75c903946c40c88465527a915851c01f4f0cda104d7cb6f33c9ffeab38b57d882db3a8dd2915aae223afa88d20f590451a9b984b05a72c1902dbab08
  | 5, 0 => 0xf9a9f36cc8f32a73c5c0a2fec3512c27b76cde41a5debb4ba4382bc998800e0c954d27cb7bf616846a7273e65c8efd105bfdec595050ce6a391fff0723afa88d20c1293d1e86196e17b2cca517376ec5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0x1
  | 4, 0 => 0x6823bab63325856ab27952565645150
  | 5, 0 => 0x11506011000303040011
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 6 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 19 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_442 roots_442 5 s ws hint
  | 1 => checkCutEntry dom_455 roots_455 5 s ws hint
  | 2 => checkCutEntry dom_473 roots_473 4 s ws hint
  | 3 => checkCutEntry dom_478 roots_478 4 s ws hint
  | 4 => checkCutEntry dom_490 roots_490 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 4 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_491 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_442 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_455 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_473 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_478 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_490 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_491 goalM u ys) : RunD dom_491 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_491 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
def RootG (s : Nat) := ((roots_491.map (· &&& dom_491)).sublists.all
  (rootCheck dom_491 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_491 roots_491 goal_491 7 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_491

theorem low_491 : Lower dom_491 roots_491 goal_491 7 := S_491.noCircuit

def dom_494 : Nat := 0xcccccccccccccccc
def goal_494 : Nat := 0xc04444c480
def roots_494 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
namespace S_494
def pairsG : List (Nat × Nat) := [(11, 15), (2, 10), (6, 7), (2, 18), (6, 22), (34, 38), (35, 39), (6, 14), (6, 38), (3, 7), (55, 39), (50, 18), (47, 39), (42, 10), (62, 30), (23, 22), (23, 7), (19, 18), (54, 22), (11, 10), (31, 30), (46, 14), (27, 26), (31, 15), (58, 26), (46, 38), (47, 15), (54, 38), (3, 15), (6, 30), (6, 39), (2, 14), (2, 38), (2, 7), (34, 39), (2, 22), (6, 15), (3, 39), (2, 26), (42, 14), (27, 15), (34, 18), (34, 10), (54, 30), (54, 39), (46, 30), (46, 39), (11, 14), (35, 38), (3, 18), (42, 38), (43, 15), (23, 39), (3, 10), (23, 30), (50, 38), (6, 10), (51, 39), (19, 26), (43, 39), (23, 15), (11, 26), (58, 30), (19, 22), (35, 7), (6, 18), (19, 7), (50, 26), (46, 15), (11, 7), (42, 26), (50, 22), (27, 30), (58, 18), (31, 26), (63, 39), (43, 10), (63, 30), (55, 7), (31, 22), (51, 18), (58, 10), (47, 7), (27, 18), (62, 26), (31, 7), (55, 22), (62, 22), (27, 10), (54, 18), (62, 14), (46, 10), (47, 14), (47, 38), (23, 18), (31, 14), (55, 38), (59, 26), (62, 38), (63, 15), (2, 15), (2, 30), (2, 39), (34, 14), (19, 15), (3, 38), (42, 15), (3, 14), (35, 15), (6, 26), (34, 7), (3, 26), (50, 30), (50, 39), (42, 30), (42, 39), (3, 22), (34, 26), (19, 39), (19, 30), (34, 22), (11, 39), (11, 30), (23, 26), (54, 7), (35, 10), (55, 30), (42, 18)]
def r1sG : List Nat := [0xb, 0x2, 0x6, 0x2, 0x6, 0x22, 0x23, 0x6, 0x6, 0x3, 0x37, 0x32, 0x2f, 0x2a, 0x3e, 0x17, 0x17, 0x13, 0x36, 0xb, 0x1f, 0x2e, 0x1b, 0x1f, 0x3a, 0x2e, 0x2f, 0x36, 0x3, 0x6, 0x6, 0x2, 0x2, 0x2, 0x22, 0x2, 0x6, 0x3, 0x2, 0x2a, 0x1b, 0x22, 0x22, 0x36, 0x36, 0x2e, 0x2e, 0xb, 0x23, 0x3, 0x2a, 0x2b, 0x17, 0x3, 0x17, 0x32, 0x6, 0x33, 0x13, 0x2b, 0x17, 0xb, 0x3a, 0x13, 0x23, 0x6, 0x13, 0x32, 0x2e, 0xb, 0x2a, 0x32, 0x1b, 0x3a, 0x1f, 0x3f, 0x2b, 0x3f, 0x37, 0x1f, 0x33, 0x3a, 0x2f, 0x1b, 0x3e, 0x1f, 0x37, 0x3e, 0x1b, 0x36, 0x3e, 0x2e, 0x2f, 0x2f, 0x17, 0x1f, 0x37, 0x3b, 0x3e, 0x3f, 0x2, 0x2, 0x2, 0x22, 0x13, 0x3, 0x2a, 0x3, 0x23, 0x6, 0x22, 0x3, 0x32, 0x32, 0x2a, 0x2a, 0x3, 0x22, 0x13, 0x13, 0x22, 0xb, 0xb, 0x17, 0x36, 0x23, 0x37, 0x2a]
def r2sG : List Nat := [0xf, 0xa, 0x7, 0x12, 0x16, 0x26, 0x27, 0xe, 0x26, 0x7, 0x27, 0x12, 0x27, 0xa, 0x1e, 0x16, 0x7, 0x12, 0x16, 0xa, 0x1e, 0xe, 0x1a, 0xf, 0x1a, 0x26, 0xf, 0x26, 0xf, 0x1e, 0x27, 0xe, 0x26, 0x7, 0x27, 0x16, 0xf, 0x27, 0x1a, 0xe, 0xf, 0x12, 0xa, 0x1e, 0x27, 0x1e, 0x27, 0xe, 0x26, 0x12, 0x26, 0xf, 0x27, 0xa, 0x1e, 0x26, 0xa, 0x27, 0x1a, 0x27, 0xf, 0x1a, 0x1e, 0x16, 0x7, 0x12, 0x7, 0x1a, 0xf, 0x7, 0x1a, 0x16, 0x1e, 0x12, 0x1a, 0x27, 0xa, 0x1e, 0x7, 0x16, 0x12, 0xa, 0x7, 0x12, 0x1a, 0x7, 0x16, 0x16, 0xa, 0x12, 0xe, 0xa, 0xe, 0x26, 0x12, 0xe, 0x26, 0x1a, 0x26, 0xf, 0xf, 0x1e, 0x27, 0xe, 0xf, 0x26, 0xf, 0xe, 0xf, 0x1a, 0x7, 0x1a, 0x1e, 0x27, 0x1e, 0x27, 0x16, 0x1a, 0x27, 0x1e, 0x16, 0x27, 0x1e, 0x1a, 0x7, 0xa, 0x1e, 0x12]
def mpG : Nat := 0xffffffffffffffffffffffffffffffff
def pool6G : List Nat := [0x171717070707, 0x1f1f1f070707, 0x2f2f2f070707]
def goalM : Nat := goal_494 &&& dom_494
def NN : Nat → Nat
  | 3 => 9
  | 4 => 18
  | 5 => 75
  | 6 => 295
  | 7 => 122
  | 8 => 17
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf394d42cedc01150e08722c5c0efa75bb381393c93a02bb07a4470866c37d9632e743bdb
  | 4, 0 => 0xfd5b181ff4a4071aecc3e68ddf6a43c1d77a3ac9d72823cab7ed2b52ad3a2392aa223a418a412cb562d8da685dc047ad4ab698764aac918540bcd97a3cff1c3a25153ce005e395bb
  | 5, 0 => 0xbab69d2eb55fce43ac025e53a979ae36a807a936a6b6e792a5bb48a9a3db2497a00729dc9cd77c4e9cb3c4eb9be3641a9a2ff0c599a87e819847187a94d866a58c3fcb88877ed7e785dfe1f3844fda1a815f227c7f7204df788713a4772ba31874a2f2fb70e48d6e6fd4d1106cfa3d336afa19066471673b5c3a39565881ea7c573a0a1756286a5f545938f34f18c2d44c87061e4a1a2bda44c777f744a5900d43b058693eeb68a3375dda7f34782b6732c70f203191d9e52e62dc182cfe77122c3c74b428c9fa5d24cf0fe6221044d021c0c24c1c380e05140e218012b77d4a0e9995220d0fd91a0c9661dc09f0e12a09475f8f07377e2d022ef0bf017a8e52
  | 5, 1 => 0xfcbf71fdeb9bd1d6e7c7b02ee4241a72e0433503df907853d121ddc8cb99deeeca701ed2c9ced168bfaf6ac7
  | 6, 0 => 0x33015feb32f26e5c306a8fee306255522f3f21e22edacb2e2dba62402c2eabca2c1024152acbeab0291e3e2c28b01bf027c3ab252709f97c26b76168261080642484d506235976aa22a30c3520e62256202793fe1f824a2d1f3e3d751f09067a1eab6e301e2067581d427b311d06df131bcf09831bc92f261b79aca21a6a1c671a0980ef197da4f1173b1e9a164ea7241620a1ee1603325a15d74795154cc7e512f1a42112a849c80fc145100f5e14560ef9bda20d882e6f0d31e6d20c4ead360bc9f01b0b740cb20ad46f230ac7195e0a5930a20a1e04ae09c2575e094b61dd0895321e06231c3b04ea18e6042ae196036ce73102f41e6e014b9c73006f890d
  | 6, 1 => 0x6b425c896ad1ca3b6a9ec5566a655e336a1b5fc668d1514467e73852675ef4726396b0d0636b71ca62eda6cf61d09d5f61395073600c383d5d84a62e5bc2d62b5b4797aa5aa0c7e658a548425866c45a57e45c9256d667e755764a75551db8275486710953dfc1b5530f996c5225b26250c89d4750b0c3e850333b674f17959a4e1223494c0ef0034b3a49a048985dc54819e22247e7dc9e47d6656647c773d747631d23475bd00746dd86f143fe73b8433a84364291d48d4208a20d41a77ee640f939994048b2ac400b86693f6357b93f5c0a9d3c98b0a03c3459ec3c2d0cd03b54773b3ab3a70f3ab223ef350d619133feb42933fda53333fa960933b64fa5
  | 6, 2 => 0xa7c9b691a6a6d171a6a11d22a664b17da5b5f6aea5998c27a05fbbc79ee745e59ea70c079c960bb89b8a42e29b780e3a9b747fcd9921525f985ff65d9682da4695f2df3895de0eec9530f8909510ff9c93feff3093803b959374ba6392faab4492aaaed69045bc9690412b6e8eafe7898e6541478d2da4b98d1b73d88d113a328bff94458b8cbd2f8b17a6d28a94ae5489fea6ec89e23c6588ba6d8788718d2a8810ebec87c1063d8656151885fa4dbb84c0acdd82dfdebd822a7780811dd9bd80734ae07dd054117c0eea2f7b7707ba77b11b8672929f4b712d9a376feabe556f3baef06e1d7ccd6dcdc3236d56a1396cdbcdc76ccc18916c7705396c6813aa
  | 6, 3 => 0xda230267d94962a9d8fabbeed7bfa6a1d6283b1ad5900218d58e8b82d52a34ced4ee06e9d4898dc3d3dbeb4fd35e1ad8d28ffa63d20d01e5d0f7f06ad060fe1dcf4e297dce5869a5ce0fa048cdbd0728cd320050ccbc116ecc39006ecbb9f18ccb152632cae0a27bc9b698a4c8a4252ac89f828ec7edbab5c675f5f3c4519c8ac4290928c3fbb921c3ed45d6c3810653c36f82fac0d23160c02ee049bcf0e5bebbf493a0bb8d2c5ebad5c8e3b7ffa1cbb7a6cb16b72f5dfcb6c91848b5ef05a1b5a16a64b4446c22b31f06ceb2bab01ab28bbc62b1cfe059b0e84852af5f8be3ae90f515acdb03e2acbb1609abfe5e93abfd0c58aaf8b45eaa1b650da9d01aef
  | 6, 4 => 0xff27f8eefe3e2b19fe1c9ea6fd7ae065fcc475f0fc6973e5fb7a41f4fa6866a7fa5a78e7fa4be298fa2f2b55fa040ff3f9a3b3e8f99c9765f9957823f78f842af72b7b1af674b61bf60948a6f4ae956df4535773f433699aeb7aec7ae8f23c5de83be1e0e697f23de6420eafe593612ce533d6d0e4b65839e3c32db1e26cc62fe1a5ea9be194d931ddc9ed0add5eab9adad0a36dda87591bda51a2dc
  | 7, 0 => 0x6e5359556b88b23c6a4478d769a3a8ab662fef8f6620fe00661237f463fd632d623b0b7761e26ff860f5f8825d98f57f5d4f9b265c7c39ad5af23ac959e2aa8e584800b756b3acc1557bc08155273eaf5500820054c5560c4ed6a27d4e724bc94d9b6fcc4d98ac0b4d6605fc4a69ae3e49b2b982493ae58548c3f00444f333f6443cc98141d2cc78411c07793cf36e8c3c5558af3c3d041739c470bf391c420f390e064a38b258fa36b6928835ed444234ddb40733978c022be488e429d1abf62893b584280d1b7b2435eefe18c1f0d01864588617ee780517d951ae17380d901587f3d913368f471007917a0fd98c440caa8e77097a2f66048003b4024e1c74
  | 7, 1 => 0xffdc0691fe503c36fcad08c4fc85717ef3bcfa49f35f61fff27107eff1486e80efc232fce61f5f98dfd849eedaed0df4dad7100ad4a5f84ad4898dc3cdd0681cca1cac34c81153fbc674fbc4c572dbe2c4ce1088c2586ce4bd39f0a9baef95e1b54616b4af634c7cac44a6b8abe0a1d1a849df6ba4b19eb4a182a0e7a170053da01d9bd39b5815469b55bc2a9a0584f19834fa22964ef60e93584fdc9029520f8fcb4ba38fabc98e8d3925eb8ac2aca98ab2d7c7874001fe873fb03186dbab4a86d45e2e8344e8e4818130347faca82d7a2c353676b7757373774250726afc836ef244576eb7b009
  | 8, 0 => 0xec29f245dad0a36db630039aa91c36d2a5998c27a15afe1f9510ff9c8d113a3289e23c65846bc21d83b557a8809495a0782ae721680c43ab5aaee2d85751dfd547545a22
  | 9, 0 => 0xd4898dc3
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
  | 3, 0 => 0x1bf2563682829e4a6d8ebd30a74ca853a6c429e4a860e9b60a74e8853
  | 4, 0 => 0xc9626914c962b4d478d06054c929e364b135f854014da05394f0a85494f1885494f1b054dd558854df926bf4dd927114c94da054a729a054a329e054c929e984
  | 4, 1 => 0xb929f984ab38f894
  | 5, 0 => 0x192c4d7e9625345a15726194fcc2d89efcf955947ca9112b6294f7e7d6c4a7e609ad894fcf985c129a110ab8253f6c15725894d88ae4bb2a0bf5c96e53f68b92c4d7e956c4a4a608ad894fd99f5
  | 5, 1 => 0x94d129110b6284a7e15704a7e542ab43e446095b12989f22b6274a3e45725894fcb2d8ab298855b129f940ab3a53f3e25724a78d02ae094fd8855b0fd88c0ab92c4e9445674a4a444ae0b128a915
  | 5, 2 => 0xb129fa52cb92c1522316c4a7e602aa52a446095c98253f6cb29fb45e15725894508add94fca855b129fb30ab7653f68156f4a7ed02ad894fcc14594fdb9f12b325343e256c4a7e80fad896fda055
  | 5, 3 => 0xc96251822b6264a3e55725d94548ae4b1299915dd29fb10ab5651f2a25725d94d08a8094f1a054b07ca9118b92c4c945568ca3e444adf94fda055b129fb50ab325252a256c4a6c442abf3e546095
  | 5, 4 => 0x1bb24a2a45725994fda2d894d96855c97a53f68b61fb43e2d6c4a2a442acf7ed0f895c97653f62b6a5252a45725b94d08ad894c48855
  | 6, 0 => 0xb129fb46695b6d894d162569515fb43e25b35894fd295694fda251e25a53f76d0f896d1625343e45ac4a92951116b129fb84a55b25894fd6156b129fb44a65b6e4b129fb36b129fb14a61a53f5894a896c9625497e89b2589521fb16
  | 6, 1 => 0xc9625487ed1b25894fd19569525a252225a53f4a8ca896c96253f4455ac4a8ad0f916c9625342239ac4a76d0f91694fd2a22a25a5344a447096c76253f4a55b25894d18916c9625314a45b25894fda0f6d56253f6815ac4a7ed129c6
  | 6, 2 => 0xbb625344a45b2589515fb16c96253f76c5ac4a7ed13256b129fb43e75b25894fd89f6c9625457cd1805894fca855b129fac3e55ac4a4a88a916d16253f4a3dac4a7ed12986b129295223d80589efda1f50129a1f222572589525a116
  | 6, 3 => 0xc1625497ed1ac4a92d0f916016253f66956c4a7ed08856c9625342a45b2589494a916b129fb15895b4d894fda25694d12952225aed89494a916b129fb44a0dac4a7ed128769525fb43e25b25894fdb2560182c4a68456c4a7ed0f8f6
  | 6, 4 => 0xcb92c4a7e55b2589525fb169515fa52a25b25894fcf956c96253f68b9a53f687ca89694fd29f2a25a53f68b92896bb6253f3e55b5d894d0f916cb92c4a7ed1aed894fda1f60192c4a62456f5894fda1f6db6253f6815ac4a8b052956
  | 6, 5 => 0x18253f68154064b129fb65b12a2a52a45add894d12916b12a1bf4a55ac4a90fd8a56c16253f6855ac4a687ca916b12929f2a45ac4a68b92916b129a1f2235ac4a7ed12866c9625457e55a53f687cd896d592c4a6845805894fd2985
  | 6, 6 => 0xb129fa52a3dac4a7eed7256c96254568b1b5d895052956b129fb45c7dac4a68c529169515a2c4a25b25894fd8956b129a274a458064b128a915b129fba6895ac4a7ef9a056c9625342241804a4a548895c5625344a45ac4a7ed129d6
  | 6, 7 => 0xc96253f6c15ac4a8afd8a5694fda251a25acd894fda256b129fbb6295b6e4b129a116d592c4a7ec5ac4a7ed189f6b1292952239ac4a7ed18256bd6253f6895ac4a8cfd29560129f9f2a256fd894fda1f6b12a1b45895ac4a8afcf956
  | 6, 8 => 0xd76253f3e55b05894fda116b12a0bf4a89805894c5291594fda1f3425a53f687c8896b12a2b4587db5d89494a916cf6253f6895ac4a80fda056c96253f6835ac4a7ed02836b129fb24a89b25894d088560182c4a7e554058947ca915
  | 6, 9 => 0x16253f627d6c4a7ed16056c96253f6245b6e4b129f3469505fb44a25a53f68a92896bb625417e95b2d894fd2956b76253f6895ac4a92fd8a56b129fb43e35ac4a68c92916c96253f62adac4a687cd116cb6253f6895b1589525fa56
  | 6, 10 => 0xc56253f4a55b5d894d161f694fda294a25ac4a68a92916b129fb44e95ac4a7e7cd956c9625417e55b25894fd2946c96253f6215a5417e94a896c96253f6841b6e4b129fb16b129fb40a11b2589505fb46b129fae4a55b25894fda2a6
  | 6, 11 => 0x94fd2952225ac4a5294a91694fda253425ac4a8ab12956b12a0bf687dac4a7ed151f6b129a294a45ac4a7ed11856c96253f5255ac4a7ec52956b129fb44415a53f5294a896b12a0a52a45ac4a7ed0f816c96253f68a5ac4a7ed191f6
  | 6, 12 => 0x16253f6e7d6c4a68948856b129fb66815ac4a7ed92856c96253f2a15ac4a6894d116b129fb4527db55894fd8a56db92c4a7e55b25894fdf316c9625477ed1ac4a7ed12826b12a0bf3e55b25894fca916b129fb86889b25894fda1a6
  | 6, 13 => 0x16a5344a4576e4b129a2c6c96253f6695ac4a7e7ca916b129fb45095b6d894fda1f6c97653f6895ac4a4a8888f6c96253f6261ac4a7e94a8d6c96253f70d18064b129f94594fdc344a25ac4a7ea4f956b12a13f687dac4a7ed12976
  | 6, 14 => 0xb129fb43e79ac4a7e94a816c962534223da53f68b0f89694d12a22225b25894fdf156b129fb15695ac4a7ec92956d76252c4a55a5344a447896b129fa84a55ac4a8afda056b129f9f3455ac4a7eeda056c97653f4a55b25894fda336
  | 6, 15 => 0xb129fb14a15805894d08855c16253f68b1805894fdb055db6253f6295b35894fda1f6c96253f6861b25894fd2986b12a23f6895ac4a7ed12a16c96253f6801ac4a7ee1a1f6b129fb14a45b6d894f9a256b129a2c4a35b25894d11116
  | 6, 16 => 0x192c4a7ecd765894fd2956b129a1f223db25894fd8ac6b12a4bf68158064bb29fb45d392c4a7ed1ac4a68b12816c9625407ed1b25894fda036c98253f6815b458949488f6b129fb43e71ac4a7ea92956b129fb46215ac4a7ed12926
  | 6, 17 => 0xb129fb42a15b258950dfb469515a2522258064b129f985b129fa52a15b25894d0f916c96253f628da53b68948896b129fa53455a5437ed1289694d129f2225b6d894fd2956b129fb96895ac4a7ef98a56b12a3bf68958064bb29f955
  | 6, 18 => 0x5894fd8855b129fb44a79a5497e951096c9625456845b25894eda116b129fa5443dad5894d12916
  | 7, 0 => 0x192c4a68948b68b12a2bf6895f45894fda253ee0005894fda055016253f68b0fb64b12a2bf6895c05894d12a222d92c4a7eeda25701625344a447b00c96253f688d804a7ed12a312c0325894fda2260129fb44a884b00c76253f68958066b129fb44ac02c4a7ee1a256
  | 7, 1 => 0x16253b68948b00b12a1bf6895805894d129f22c032589515fb46b129fb44a8cab80c96253f76d1804a8afda2512c0325894fda1f60129fbb68944b00d1625344a45ac4a8afda2e4ae0253f6894f896c9625497ed12bd89515fbb6895f5d894fda2544f92c4a7ed18a57
  | 7, 2 => 0xd76253f76d12b809525fb44a2580589515fb43edaec4a7ed129f7016253f68947b00b129fbb687d8064b129fb462c0325894fd8a56016253f5894ab000192c4a68456c4a92fda253ee0004a68948895c96253f6894ab80d16253f687d80589525fa544c02c4a8ad12916
  | 7, 3 => 0x192c4a7e94ab0094fda252a25805db129fa52ac035d894d12916000305894fda28001625343e456c4a8afda252ae02ed894fda256b129fb44a7cab80b12a4b44a45805894fd2a32ac02c4a7e95115601625344a44736ac96253f6895c00094fda1f12a032589525fb46
  | 7, 4 => 0x16253f687cdb6bb129fb44a55c0589515fa52ac02c4a7ed0f956c96253f68942b80b129fa53e55805894fda2e4adb725894fda25701ab25894fda364b129fb44a45c06bb129fb43ec02c4a6894a916000325894fd8a80b12a4bf687dac4a7ed12a222e0325894fda156
  | 7, 5 => 0x192c4a7ed02b00016253f3e55406dc96253f68c0325894fda1160129fb44a444b64b129fbe6895c0589515a2c4ac000589494a915b129fbb68948bebb129fb46495ec4a7ed129f22e02c4a7ed18a56000325894fcaa800129fa52a25745894fda2522e0315894fda256
  | 7, 6 => 0x16253f68a52b00b12a0bf4a55b25894fda2c4ae02c4a82fda256016253f68a92b5894fda252a45ec4a7ed162544e02c4a7ed128160192c4a7ef9a300b129fb46495806bb129a2c4ac02c4a7ed0f9a6016253f687c8b00016253f6295405894fda251ac035d894fd2956
  | 7, 7 => 0x64b129fb458da2c4a7ed12a370129fb458944b6bb129fb44a91c05894fda250ad6253f68b129f7016253f4a548b00b129fb44a69806db129fb44ac02c4a7ea52956
  | 8, 0 => 0x16253f4a556c4a7ed12956d76253f6895805894fda1f5b12a4bf6895805894d129150192c4a7ed1404a7ed12895b12a2bf6895ac4a7eeda256b129fb44a7db45894fda256c96253f6895ac4a7ed12a36b129fb44a89ac4a7ed16256
  | 8, 1 => 0x2c4a7ed12916
  | 9, 0 => 0x5894fda255
  | _, _ => 0
def WB : Nat → Nat
  | 0 => 0xc000c000c000c0008800880088008800440044004400440000cccc0000cccc000088cc000088cc000000cc000088cc00000000cccccccc00000000cc44cc44000000004c4c4c4c0000000044cc44cc000000004444444400000000440044000000000040404040000000000ccc0ccc0000000000cc00cc0000000000440044
  | 1 => 0x4444444444444444444444444400440044444444404040404440444044404440440044004400440040404040404040400c4c0c4c0c4c0c4c0c0c0c0c4c4c4c4c0c0c0c0c0ccc0ccc0c0c0c0c0c4c0c4c0c0c0c0c0c0c0c0c0c0c0c0c080808080808080808080808044404440444044400cc00cc00cc00cc00cc00cc00880088
  | 2 => 0xc0c0c0c040404040c080c080c080c080c000c000c400c400c000c000c000c000c000c00080008000c0000000c00000008c8c8c8c8c8c8c8c8c0c8c0c8c0c8c0c88c888c888c888c88888888888cc88cc888888888888888888888888880088008800880088008800808080808080808080000000800000004c0c4c0c4c0c4c0c
  | 3 => 0xcc00cc00cc00cc00cc00cc0088008800cc00cc004c004c00cc00cc0044004400c8c8c8c8c8c8c8c8c8c8c8c8c888c888c8c8c8c8c800c800c888c888c888c888c4c0c4c0c4c0c4c0c0c0c0c0c4c4c4c4c0c0c0c0c4c0c4c0c0c0c0c0c0c0c0c0c0c0c0c0c080c080c0c0c0c0c000c000c0c0c0c080808080c0c0c0c080008000
  | 4 => 0xcccc4400cccc4400cccc0c0ccccc0c0ccccc0c0ccccc0808cccc00cccccc00cccccc0000cccc4400cccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0cc80cc80ccc0ccc088808880cc8ccc8ccc8ccc8ccc88cc88cc88cc88cc88cc88c080c080cc80cc80cc80cc80cc40cc40cc40cc40cc0ccc0ccc0ccc0ccc00cc00cc44cc44
  | 5 => 0xcccccccc44004400cccccccc40404040cccccccc0c0c0c0ccccccccc08080808cccccccc00c000c0cccccccc00880088cccccccc00440044cccccccc00000000ccccccc0ccccc4c0cccccc0ccccccc08cccccc00cccccc00cccccc00cccc4c00cccccc00cccc4400ccccc4c0ccccc4c0ccccc0c0ccccc0c0ccccc0c0cccc8080
  | 6 => 0xcccccccccccc0808cccccccccccc0000cccccccccc88cc88cccccccccc0ccc0ccccccccccc00cc00ccccccccc8c8c8c8ccccccccc888c888ccccccccc0c0c0c0ccccccccc080c080ccccccccc000c000cccccccc8c8c8c8ccccccccc88888888cccccccc88008800cccccccc80808080cccccccc4c4c4c4ccccccccc44444444
  | _ => 0
def W1 : Nat → Nat
  | 0 => 0x5800200142404002115018106805859468d09b01404140059673002010038640112360f00200008a01801e5fe80409bea73cfef038041073292fe6fff62833ff2730faf030041023292b867ff40813ff2730faf0000000232123867ff00803ff0ed0ab70c1288526b572817bf0db839f06002070812885222100815be0d8019f06d0ab7001080126a522817bf04a039f08d0ab70400000069572007bf003839e00002070000000020100005be000019e00000000000000000000000000000000000020000000000201000010600001940ed0ab7041080126b572817bf04b839f08d0ab70400000069572007bf003839e00002070000000020100005be000019e
  | 1 => 0x912f64f40e9202da41847edfeb2469be912f44840e9202d840847e840b246820912f64840e9202da41847e946b2469b4900c24040e920252410478906b246194800c04040c9202504004608003206000100020040e900012010078106a244194b7fffff2030b13efefaf9ffff94e2bffa7fffff2010b13efefaf87fff14a2bffaffffff2410b13efffff87fff14babffa7fffff2010b13efefaf87fff14a2bffa7ffdff2010b13edeeaf87ef914a2a6ba7ffdf82010b13edeeaf87a4114a2a6126d09b0201091125ae2b8120104a0241912f64f0020202ca41841edfe90429be79f3fbf14241408f97f31e7ff8078ffe79f3db814241408d96f31e2418078e60
  | 2 => 0x5000200d3ed46812010078106e2455944800000dfcf4ec101050600006b1d4000000000cbcb4ac100000600006b050000000000cbcb4ac100000600006b050000000000cbcb4ac100000600006b050000000000c84b0ac000000000000904000efffdffbf16fffedfeff87ef95dbbe6ba7ffdffab12fbfedeeaf87ef95da3a6b7ed0bb0bf36dfd27bf7b99307cdf97d56ed0bb7bf16dfd27bf7b817bf4db97df6ed09b0bf16dfd25be7b812014db96416600100bb16dfd212a09810004d814410600000ab12cbd202808810004d8100148000009f064ec001050000004919400000000088020ac000000000000900000a7ffdff60d9b13fdeeafe7ef936a6a6b
  | 3 => 0x860c040ebdbebf70680ce18007f87001860c040ebdbebf70680ce18007f87001860c040e3d9e3b70680ce18007687001800c040e3c963a50480c6080072070007ed0bb0ffffdfd37bf7bf9307effd7d57ed09b0ffffdfd35be7bf9201effd6417600100fbffdfd312a09f9000efc54416ed09b0ffdfdfd35be7be12016fbd641d80c240dfef6ee52515478906fb5f5945800207dfef4ec121150785beeb5d59e5800200dfef4ec12115078106eb5d5945800200dfef4ec12115078106eb5d5945800000dfef4ec10105078000eb5d4005000000dbef4ec10000078000eb454005800000dfef4ec10105078000eb5d4005000000dbef4ec10000078000eb45400
  | 4 => 0xd8cf050fcffbefdcd6d479800bf7ec00ffffdfffc7fbffedfeff9fef99dfee6bffffdf8fc7fbffedfeff9fa419dfee6179f3fbffc7fbef8fd7f31f7ff9d7cffe58c3010fc7fbef8cd6d0190009d7cc0058c3010fc7fbef8cd6d0190009d7cc00de0c240ffffeff72795cf9906ffdf595de0c040ffffeff70785cf9800ffdf401de0c040ffffeff70785cf9800ffdf401efffdffffdfffffdfeffe7ef97fbfe6beedc9f0ffdffff75fe7fe1a017fbf641e80c140ffcf7fe515a5d608007b1f440ce0c040ffdfeff70785ce18007f9f401960c240ebfbebf72690cf9906ffc7195a7ffdffebdbfbffdeeafe7ef97fa7a6b860c247ebdbebf72690ce1dbe7f8719f
  | 5 => 0xf12f548f3ed77ad94a8d7e840f247c60f12f748f3ed77adb4b8d7e946f247df4f7ffdfff3fdf7bfdeeafffef9f6e7e6bf7ffdf8f3fdf7bfdeeafffa41f6e7e61f92f748f7ed77adb5bdd7e946f25fdf4f9ffdf8f7ed77adddeff7ea41f27fe60f12f74ff3ed77adb4b8d7edfef247dfef12f548f3ed77ad94a8d7e840f247c60d8cf250fffffffdedfdc79906ff7fd94ffffdf8ffffffffdfeffffa41ffffe61decf050ffffffffcfedcf9800ffffc01decf050ffffffffcfedcf9800ffffc01d8cf050fffffffdcdedc79800ff7fc00d8cf250fffffefded7d479906ff7fd9458c3210fffffef9ed7d079106ff7dd9458c3010fffffef9cd6d079000ff7dc00
  | 6 => 0xffffdf8ffffffffdfeffffa41ffffe61f9ef558fffffffdddedd7f840ff7fc60ffffdf8ffffffffdfeffffa41ffffe61f7ffdfffbffffffdeeafffef9ffe7e6bf72f548fbffffff96a8dff840ffc7c61ffffff8fffffffffffffffb47ffffff5ffffdf8ffffffffdfeffffa41ffffe61f92f748ffef7fedb5bdd7e946fb5fdf4f92f548ffef7fed95add7e840fb5fc60f12f548fbef7fed94a8d7e840fb47c60ffffdffffffffffdfeffffef9ffffe6bffffdf8ffffffffdfeffffa41ffffe61f72f548fbffffff96a8dff840ffc7c61f92f548ffef7fed95add7e840fb5fc60f7ffffff3fdf7bffefafffffff6e7ffff12f74ff3ed77adb4b8d7edfef247dfe
  | _ => 0
def W2 : Nat → Nat
  | 0 => 0x135a424520e4c8a58a95502f4a059774124a4040002448250a105026400116448110020562c98282808702090a068938324a5fddbd2658351bbdd5b7dea937e7124a575d202448351a9d51375e811765124a575d202448351a9d51375e811765fdb5fdbadffff7fff56aafdab5ffea9fedb5bdbadfdbb7daf56aafd8b5fee89bedb5a8a2dfdbb7cae562aec8a17ee89afdb5e8a2dffff7efe562aecaa17fea9eedb5a8a2dfdbb7cae562aec8a17ee89a6ca5a8a29d1235486560acc0a1786082459508a094c0a180c040a888a034c090b930e0024bffd6efa522064a014faa1e9110400042edc2a78002020a00078a1c8110000042c982828002020800068818
  | 1 => 0xedb5aaa7ffdbb7cae5e7aec9ab7ee9ba6ca5aaa7bd12354865e5acc1ab7861a245950aa5b4c0a180c0c5a889aa34c1b06db5aaa7bdd2b5c8e5e5acc9ab7ce1b26ca5a8a29d1235486560acc0a178608245950aa5b4c0a180c0c5a889aa34c1b0a930a2076bdb96caa5a706490b4ea93aedb5a8a2dfdbb7cae562aec8a17ee89ab930e0024bffd6efa522064a014faa1ea930a0024bdb96caa5220648014ea81aa820a0024b1b164a25220640014a280a0000000000000000000000000000000000000000000000000000000000000000a930a2076bdb96caa5a706490b4ea93a935a424562edcaa78a97522f4a079f7c124a4245202448250a9550274a011764
  | 2 => 0x47df0ae5b4c0a980cad5f8adea34d5f056cf5df8942469355a58f9b6f4b156c56ca5bdba9d1235587568add0b5f8608344851db8940021105048a990b4b040810000151800000010100801101480000144850020000021004040280020104000ba6af55a4b3f5e7f3f3a577655cb3e4fa820b51a4b1b165a352a075015ca280b135a575d20e4c8b59a9d513f5e859775935a555842edcab79a1a533e54879e5d124a5558002448351a18513654811645024a1558000008101a1851345480144100001518000000101008011014800001124a5558002448351a1851365481164500000000000000000000000000000000eca5a8a2df1b374a6562aec0a17a688a
  | 3 => 0x6ca5bdba9d1235587568add0b5f86083000015180000001010080110148000016ca5a8a29d1235486560acc0a17860826ca5a8a29d1235486560acc0a178608257df5ffdb4e4e9b5daddf9bffeb5d7f556cf5ffdb42469355addf9b7feb157e546cf1ffdb40029105addf9b5feb055e156cf5df8942469355a58f9b6f4b156c57fffffffbdf6fdfdfffdfdfffffdf7f7ffffffffffffffffffffffffffffffff7fffffffbdf6fdfdfffdfdfffffdf7f757df5ffdb4e4e9b5daddf9bffeb5d7f556cf5ffdb42469355addf9b7feb157e546cf1ffdb40029105addf9b5feb055e1124a575d202448351a9d51375e811765024a175d200008101a9d51355e801561
  | 4 => 0xedb5a8a2dfdbb7cae562aec8a17ee89aedb5a0224bdbb7cae5622e48215ee81acdb5a02242d9a7cae4422a482156c818dfffe26762fdefefeed77a6f6b57df7cedb5a8a2dfdbb7cae562aec8a17ee89acdb5a02242d9a7cae4422a482156c8187fffffffbdf6fdfdfffdfdfffffdf7f77eefffffbd367d7d7ffdfdf7fff977e7124a575d202448351a9d51375e811765feeffdfadf3f7f7f7f7afff6f5fb7ecf7eeffdfa9d367d7d7f78fdf6f5f976c756cf5df8942469355a58f9b6f4b156c57eeffdfa9d367d7d7f78fdf6f5f976c76db5bfbfbdd2b5d8f5edadd9bffce1b3eca5bdbadf1b375a756aafd0b5fa688bedb5bdbadfdbb7daf56aafd8b5fee89b
  | 5 => 0x6eefaae7bd123d486ff5fce5eb7875e247df0ae5b4c0a980cad5f8adea34d5f0aa6aa2476b1b1e4a2fb756654b4a3d6a024a0245200008000a9550254a001560135a424520e4c8a58a95502f4a059774124a4245202448250a9550274a011764835a024562c98a828a97522d4a069d78024a0245200008000a9550254a001560ffffffffffffffffffffffffffffffffedb5bdbadfdbb7daf56aafd8b5fee89bedb5bdbadfdbb7daf56aafd8b5fee89bedb5a8a2dfdbb7cae562aec8a17ee89aedb5a8a2dfdbb7cae562aec8a17ee89affffffffffffffffffffffffffffffffdffffffff6fdeffffedffbfffff7dffddffff77f62fdeffffedf7b7f7fd7df7d
  | 6 => 0xcfffa26762d9afcaeed77a6d6b56dd78cfffa26762d9afcaeed77a6d6b56dd787eefffffbd367d7d7ffdfdf7fff977e7eeefbfffff1b3f5a7ffffff5fffa7deb6eefbfffbd123d587ffdfdf5fff875e357df5ffdb4e4e9b5daddf9bffeb5d7f556cf5ffdb42469355addf9b7feb157e557df5ffdb4e4e9b5daddf9bffeb5d7f556cf5ffdb42469355addf9b7feb157e546cf1ffdb40029105addf9b5feb055e1ba6af75f6b3f5e7f3fbf57775fcb3f6f124a575d202448351a9d51375e811765024a175d200008101a9d51355e801561124a575d202448351a9d51375e811765efffaae7ffdbbfcaeff7feedeb7efdfaefffaae7ffdbbfcaeff7feedeb7efdfa
  | _ => 0
def HintB : Nat → Nat
  | 0 => 0x2083000000104140000008208000000210600000010828000000841000000042040000002101000000108000000000018000000000a000000000400000000018000000000800000000020000000000
  | 1 => 0x48830000002441400000122080000008106000000408280000020410000000c20c0000006105000000308200000018408000000c2020000006100000000288300000014414000000a2080000005100
  | 2 => 0x240830000012041400000902080000012105000000888280000038410000001c204000000e101000000708000000034410000001a204000000d101000000608000000028418000001420a000000a104
  | 3 => 0x42490200002120810000101a4080000809206000040490200002014810000100840c000009110500000468820000014441400000a020a000004d10400000248830000012441400000922080000049100
  | 4 => 0x122410200009010818000311a40800018482040000c0890280006034810000301a40400018092060000c0490200006020810000300840800018022060000c0110280006008810000111a408000084d204
  | 5 => 0x14469020000a1348100005092408000281120500014069020000a024810000500c40c000280620500014031020000a014810000500840c000280420400014011030000a00881400050044080002448205
  | 6 => 0x20031030000e1248100007090408000380a2040001c049020000e020810000700c40800038052040001c021020000e008810000689240800034482040001a049020000d020810000680a4080003404204
  | 7 => 0x280910280014028814000911a408000480d204000240690100012028814000901240c0004809204000240310280012010818000900440a0004448204000220410280011018810000880840a000400a204
  | 8 => 0x2c2410280016044814000b01240a00058082050002c0290280016010814000a92040a00054502050002a2490280015120814000a82440a000540a2050002a0310280014244814000a0a240a0005049205
  | 9 => 0xa80890280054028814002a01240a0015002205000a20690200051008818002811a4080014011205000a0069020005003480800280144080014009206000a0049020005000881000248084080005849205
  | 10 => 0x1280290280094010814004a00440a0024448205001220690200091018810004880840c0024404204001200890280090034810004800440c00240022040011a2410200055044814002a12240a0015012205
  | 11 => 0x228051028011400881400688904080034409204001a204102000d1018810006880840800344022040012a2810280095048814004a82240a00254062050012a0210280095008814004a0a240a0025011205
  | 12 => 0xc9200318286454044c14322801460a19140063050c0240518286012018c142c2801a608160340a3040b01a0318200115120814008a81440a00454092050022a0310280115014814008a80840a0045402205
  | 13 => 0x2c0240898296011240c14b00881460a55240023042a82406982150d1024c10a84881a608540340a3042a01a0118206854044c14340892060a1a044503050ca282498286514120c14328a00c60a192400a305
  | 14 => 0x6a9200118335412034c11aa08014608d5040063066a80c0698235402028c11aa0100c60899450063054c82803182a6411240c15308a80460a59250023052c82c0898296115024c14b04a82260a580540a305
  | 15 => 0x1590284c305ac80c48182d6406230c16b00302260b190500a3058c82803182c6406044c16320102260b190080a3058c80403182c6049044c16280301a608d925002305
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
  | 3 => 1
  | 4 => 11
  | 5 => 279
  | 6 => 1380
  | 7 => 509
  | 8 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x21896cf4
  | 4, 0 => 0xf5848233e1952356ce7b969ac6bd82cea3db24978ea1b40b76a32f1a714d707663ce372a430b2ecc182a6df9
  | 5, 0 => 0x3c1363743baea2003b548c2d3a24e5f838f6e0bc38a4e4a7377b08dc33feb42933ac170e328a3c7a30f8839930ef2fc730cfb65c306a8fee2ee171cc2ea5c3582e7e89a92e6fd37c2dce41872d3b1f222ba6004a2ab16def2a06f28e26b76168267c7bae2555cd9d252da56023bfdce4226f28162248b09022411d4222153aa721cfb3db1f1a02ac1d3d3dc01c91528f1b9542791a64e1221912658918d2ed0218c1f0d018744c311486886112c64e62113c925a110e223b10c6c9a3107c8fdc10223e690f772e440d5a11960d20c3c10ce878db0bbbd5bb0b5ebcd30b3fb8550938705708f6bab3068f973505a6c59503a1974f01679ea500ef213d00d229c9
  | 5, 1 => 0x717f461f6faf1c016fa74e516f3bd9e16d7b9fe26d58506d6c7705396b38307569315e656803f8ba679dca5b66b340a1666def19662fef8f6620fe0065f509d564869d996409a620634afabf618dc8ce618d38456146c64560df52135f338d2d5ed2095a5e66b4a05dbca5935c946aac5c6a62bc5c16f9905af23ac95a837af25a56779a588af3b05885f233560d566f544f30fc540eb56d52a81cac523edc8950ba7a6f4eae447d4e86d0e44d98ac0b4c95f7ad4c0ef0034b577bb44ab930c24a69ae3e4a291d69495d439c483fbb3a47f3d0ec465d893a4563217141a77ee6415842e74054e2ac3facc2743f46e2b73ef0fbce3ddb98073c7dcd5e3c7613d2
  | 5, 2 => 0xaf161decae742f5aae2b9432abe0a1d1a8ed034ba8c774c9a7f179b1a7453df5a6086b06a30edb9da2abadd7a0161b6b9e4aeaff9e1726e19d7996299c64982d9bd5a26c9b58154699fc343799cafa2e99b18df59919c16b9697f9f29663f3809539078c9510ff9c938fba68938743949383e48493584fdc91d1eca5918c87229029520f8ea2114b8d5cad6e8d56387b8d1855438b0c2dd28aff259a87251605871597c485d61761858bdbbc85156fd88427e66982e8de84822912f181b1397b816e45d1809f56e97fae06357cf66ec27cb0b5977b7707ba7b2730277aa29b287a51a266791a0fd176cf41b87637cdcc7628dc3d75e8270d7546951873774250
  | 5, 3 => 0xeb7aec7aeb2f8bf6e95762cbe9408096e8f23c5de7e65452e7a99b65e77b7b51e642542ee5c33e90e533d6d0e4916c00e3264687e30005b6e28a3f4ddf2837fddcde6471dc5f928edc50a0ffdc10100adad0a36dd7bfa6a1d6a5e6ffd5dc81a7d512ea82d4898dc3d461b51cd3f071d8d2848163d277792bd253b1f2d17d2b64d087f3c0cf4c3b92cecbd4d8ccd53b95cbc72a2ec94e7612c92d04aac8a88255c826ca70c7e8b6c2c68e25ebc5a8e4d3c46ec253c2616cabc1d4bb29bfff6735bf9eaa77bc2943bebc016d5cbb2f7d6cbaef95e1b9dd41c3b7ffa1cbb7b11ec3b645010cb5a16a64b480a790b3962c19b2a4c016b1f49c58b03ed19aaf87d9f7
  | 5, 4 => 0xff786da7ff77f55cff27f8eefd7d38eafcbb1eaafc45502dfb1f0183faf41740fa8b141ffa2f2b55f9a7ce6ef97e5295f7c81f5af7002d88f5bd8f33f4f7452ef4eea04bf110cbdcf0f201c7ef767989eeb02f84ed3e7f6ceb9eb7fd
  | 6, 0 => 0xd8eeb1a0d2dba730c2639cb0c114f230bf292e30b643d1b0b5c32ae0af073010aaf1ec20aaed9750aa21fe80a1601ae09d668b509d148ed091ac4cd08ac8a91089ea931087a1a4708450e7c083be17d0828a3f5080e767707d6040307b6bd950716de0b06e52eca06bc5a8a0678c4300631ab4205e63aab05a32396058798a3056bd83e051a1984049fa3be049ea6f7048003b404740a9504313c6a042f511f0426746103f4b86e03cafa6b0368c8ea0364ecc102f15aad02e4baf202c6795702c25ad602bb487d02b787c802b48aa902ae45f3029c3357025a3e51024e1c7401ef12f101b26ae1009a4df7006d2d00006c25e50069c2f5005253e40031ae86
  | 6, 1 => 0x1c4322861b889e311b59c20f1b543ee01b2e248a1b117d091a505bfb1a3102a11a238f691a0724e219fba0d919ec054719d3ee6819be75ca195611cf193acb891934fcc719229fec19136f1d18820d161797605117890e571733099d17189bae170150bb16d2055516d0244a16cca30c164d841c1647b6aa161223e9160b853715e471501587f3d9155bb97414f545bb143464ff1377602013368f4712fdde6212fd4a2a12e2cadc11f3af0211f0075211c88bd310fedfd510fcbae510f4b27010e5e1d710ba3b111027b18c100dcc180fd98c440f3b59300f02cd150ee5bedb0ee0b2c80ea9e60f0e933ae80e8c24260e733e340e22e1a50ded4f550dcdbd18
  | 6, 2 => 0x29884a7c29850cda2983f7b42983bfff290d2cc228fbd25928da3b1b28cff0f228bbfbf2289a5c2228680e3627f2c86f27b68fa8276e5030275c107b275a4a31272155ef26f4097826c7b25526c1d7ef2678e43c263e31b026101e2125ebb6fd25ccd48c259c25cb257dd2462568a62f255f91072557299e2555e10d251a8de624e784b224698ec02463bffe244b76d424105eab23ac07f72361492e233ac4b322cc254622cb869422bcb9302239a862222b551a2224a3bf21fb6643217d6a5b21753a342157b41c21133487206aa513201f5f4d1f9d27791efc574d1ef461361e5649a31d91eb371caec6561caca2c41c850f9c1c69c9561c63fa941c56f298
  | 6, 3 => 0x350e8d6934f464c834f21b4b34ec4c8934b2833634a7c29b338ea8933385fd29337b1cc333428ea832e4ba0a32c90c4732be19813298c03b3283f2ce327a606632709962325fb8763254ee5d3205f6e631c32780319bc11231925c1a318c6fdc30fb97c3305ff7d0304c1ef6302ec78a2fff98192feed9a42fcf60262fcad5a92fa57d192f84e3d82f60c5fc2f25be4b2f085df72ea8f3e32e997e1b2e635e4d2e5f998a2e5f392a2e5d720f2e39de192dc9951f2d7ebf012d6f39fb2d686b992d39e6022d0ec7ff2cbfdbd72c7ddc632bbdba662b9cf6b72b93344a2b8ee3292b4d87fc2aa81a1d2a7693522a60e07c2a54c8332a24692929e519c02993fe69
  | 6, 4 => 0x40294996401673903fe952873fe4b40c3fa45a493f8a0d343f551bf43f17b3283f001d593ef96ea43ef0fbce3ea810b23e7408f23e12e3be3dfcef6d3df174763df0f8243db7e7f33d8afe223d72f8c33d1945983cf7837e3c88d2473c5b0f673c3800243c1c46103b68c2883b67b5953b4b0daf3aca55133ac2989e3aacf5b43a72e6453a42937939ee1a9439d5be3d39922184398c35463958f24a3942f78a393a916839042e3338ae9dc5388b79d6381f19e638019ba837ee9f0e376cf9b73743e87836f9a93a36db512a36d9ded636c6059f36bf1cc736802efd3629683336260f4a3613f9bd35ed444235ed32a635dd236335c03827353fca1b3514b525
  | 6, 5 => 0x4a2cde3a4a14c1d149fd9ad3497d5c10495677fd494b6c44493aca6c49270a0b491c3e4a48e20c9548b9c15948b0fe7e48772b99483fbb3a483375fd4809eb5f47f6910747cbb39347af140d4789d29e47720eb2476b978447545a2246dfd30a46d5a57946acf42b4660d8a34659f1c8465706034651e714462bc9b6460828d145bc210e459719f44583e20e455ec8d245599db04557b248453b0fc14504783044ab410e4438dba44417351e43fb409943eeb22a43a6a7ac4392852d4378a2764363ca6242f71b1f428419c14274c9934272abaf422a9fe341eddffe41d2cc784184244e4142bcf4412af908411c07794114eaf641090cd640b9fbef4049a4a9
  | 6, 6 => 0x55e0109355c3a60c55852899557c98e3556f735c5557236355542d16554fd5bc5533cd99552457005500820054a60e0454698da353dc76df53b8d2ac53a82b64538d60e953226edc52fb383a52d9d6fd52cae56e52b0dde352766c89523edc8952282596522772535220d7ef521faeb051cb497f51298fb35093185e5061c3b94f9cd1144f81fb2f4f81e0164f29223f4ef7c6854ed6a27d4e724bc94e59b7324e2aeb154dcf89534dc097c44d9561354d914efc4d5160534d26e8b44cffec344cb37b004c6dd3474c69c8394c6107024c3db0574c0571854c036eb84bf042204bcaf7b84bc6a0d14ba7a4b04ba335274b8335874b7867e04a83df2b4a5e75fd
  | 6, 7 => 0x627c6737624145e86210a13d61a32c0d619d555a618dc8ce6181d4806112623760d10c4760bbc7f260affc89608bc2ae607062506029c038602129be5fe2ee8f5f388d045f2c841a5ee243bd5ebc24205e90ef3f5e7fae725e6cef5d5e4542445e3f87ef5e092d425de1efa55da28e0d5d95387b5d83d8c85d80febc5d4f9b265cfac26b5c52a4235c32cbb65c2170305c0bc2125b968dc25b8987b55b0c6bb65ab0a34d5aaee2d85a8a0b305a72e1065a0a4d565a05e89b59c71e6259a990c85958375059424de458c6872258b42666588af3b05880238a58125f29579c967e57861fa957758fe95751dfd556f5640856bc5eb656982095562239a0560b8e79
  | 6, 8 => 0x709284be70882c0e70484483700c7a7c7007a7316fdc1a496fda58396fc609f16f9687a26f6d63696f54ac0c6f44b0ab6f1865586ee6a3c16eb7b0096e91b9cd6e6c74886df717d06df137cd6ddb6a3f6dd827b16d79bbe16d6386f16cbb58416cad1c7c6c68d2f06c516f2c6c4a12d96c11647c6be9678b6bdf6ebd6bc51b696b88b23c6b39f4226b392fd86a7fb67a6a4478d76a293291698c5a7468d0d32b6864eff76830642f682985a2680c43ab67eaf8eb67bb0a14674976d866fa9dbe66e5430b66d2d85866b691066699e416666cb4c7664507ae662fef8f6602fd2f64f21a2e64bbfb1e648dc37a6467470763fd632d63e21ce763dc89fa63d0db3c
  | 6, 9 => 0x7c6306367c4252bf7c4161ef7c28bf027bcdaa667b88fe5a7b6adb617b6446267b2730277ae043bc7acb8a847ab6a26d7a26bf2a7a25a74f7a0732a77954a07c794e4c64793b7b1179384e7e791354f2790aafab790a2d767904c36d78f9c13578b2122d78924a2878466e5d782ae721780c3fe677dbdfb37779d15d7767ac5c771dd0aa77182ac276cd943976b775737676654d76705a457611d1ac75cd888d75b9efd0759bce9e759484447571e2aa7563d2b4755b694674f7129274bb1dab74b0d3f673c0d18b738938f07377425072992dc8728286c972658677724f7057723ecb9b722f44b3718b701d7181d629710a680c70fc4b4570df2ee470c6cc5e
  | 6, 10 => 0x86fc6d9d86dbab4a86d45e2e86c1e6d586ad2ca085e565a485ba1bfd85af3ff685635c1585592392852a9886847051f2846c9a7f846bc21d8428846c83e9ea0e83b557a8838834bd82eed04c82b7d13e8275b8af827105ab821161fb81bae70a81ba9b3681aa13938181303481666e25813a85fe8137c23d81266a9b81161eda80bb4b1b8099006a809495a0807c81c48051774b8002374a7fe858b07fb34ecb7f9bb6267f90f4067f8f01b77f7996c77f705fbc7f51c5557f4207de7eac80cf7e99d92e7e9230a77e8b9d697e53a4bb7e08c4707dfa88517de7210d7de5a03a7de5607d7dc10e887d6a029d7d55bcf77d0f7afb7cd9fbb77cd22a917cb09960
  | 6, 11 => 0x8fabc98e8f823ef08f3cffe18f18ad458edbe21b8ec6c8b58eb87ca48e95f7228e9150fb8e9135928e4f23698e4187238e1cd6398deaee8f8de7ccf78de4a6c08db4d5138d81c0c08d43463d8d3925eb8d34841a8d1564ac8d113a328c9c3d8c8c67a4b28c3d1c0c8c118ae58bc546e58bb63e7e8badfbbb8b94ebb98af8f4db8ab447af8a6ae4df8a52c2f38a13c21289e23c65899be17d8992ba01899015558980f59e896ac1e0893b570b891ad6b388d5d1c3889f98328898c5d48894cc7188646c3e88538e368801fcb487ef378287c845de87c0471087ad83cf87a0b74d877c612f877025268750639787413bd3874001fe8718e7db871597c4870260c5
  | 6, 12 => 0x9a42ed2b9a09822999fc091999cf05c199c0143299a617a2999e70cf999226d0993fac89991369f79908350799063a4e98df019a98b16065988a893f9840f0d8981945fb97cb00c3979c795f972f6639971524a596c20c22969066a496632903964ef60e9610aebc95d73c819581862a956be22b952d6a239510ff9c94caa4b494b908e594b110f794950eb49470a79094662d599454a7f59454399c93efe2e893874394936168d7935f9647935f01f8931906eb92b182229251845892437395920c5c8f91a7300c9142d9589141a9c391380bb191372f8c9113a48d911052689100ca9190eeb15890d8a15f9069a24a9026998e900223528feffe518fcb3b59
  | 6, 13 => 0xa7165882a70326b4a6a84430a6958189a6738fa1a64755bfa60a12b5a5e542eea5d713eea5998c27a572bd3aa56666e9a5529adfa548509ca51ae19ea4b19eb4a49cc52ca4441ea4a341954ba3168c9ea30f3ef7a2e3efc0a2aa45c5a256c63ba220e904a1f26f87a1eb3497a1cd9b88a1892f64a182a0e7a15afe1fa0dec704a06fd1e8a03284d7a0288ab0a01d9bd39fa139d09f7b47f89f6041ad9f58ade39f5292df9f27c86e9ea2436e9e5aa4bf9e3fc75b9de38f099d81bb699d5c76249d5c3a4f9d42bedd9d4104289cfa7fa19cf98ce39ce7f17b9cc8294d9cb507d99c9caa919c3143e09b8181669b207ef59af957a09aec7e989a8074ad9a7e191f
  | 6, 14 => 0xb4354728b4090a5ab3d0f074b3962c19b29b6344b27868f3b27685b9b273c122b259dfaeb1da95d4b1c7fe7eb18e8c43b167538fb1421ef2b13be1d4b106495bb0d78b20b05ebdb3b05e7070b049a4d5b03b0161affdeb62afc3e297afc20ff6af84973caf18b899ae6f65c4ae65734dae30cb26add5794dadcb4b68adc9c3b1ad786810ad481606acf42e09acee7f4eac564deeac44a6b8ac04ab7fabad86aeab8e27ceab4693cdab01cd59aada2a91aad24723aaaa0b2faa568ba5aa322481a9f4bac8a9cdcdcda97afa4ca94c7392a91c36d2a915a8eba8eaffa1a8bbb6d9a8786721a8538d4ea849df6ba8349bc2a7d0450ea7997d4fa786879da74f1aaa
  | 6, 15 => 0xbfd35798bfaf300cbfa9cc55bf7ea6d7bf1e6f09bed2f8c3bed2de08be66d090be51edf9be2d86d5be2ad005bdf757d3bdcbe3b7bda548f0bd771c60bd39f0a9bd347a9dbd3408b0bd251721bd07b023bcd7ce93bcc9bab0bcab5e98bc634a2ebc47e9e5bc292787bc163f8fbb3297babafe8908bafe1bedbaef95e1badf1830badcefd1ba8f1b80ba7ac17cba737460ba565a58ba481e93b9ec7143b9d8b256b9bf3a33b955045fb8fcf14fb8f4d96fb8b93c8cb8b0dca5b89f2624b8860232b85ac37cb84bb3ffb82b58a7b7e893a2b78bb33fb7275c8bb6e4ec11b6e03a83b690b8e9b655f772b647cfdfb630039ab5587a98b54616b4b534b533b5204666
  | 6, 16 => 0xcc600a65cc594269cc51f54dcbd0786bcbc392bccba50975cba3c687cafe8851cab8ffb3ca7b5b71ca77b3c1ca74fdceca718302ca405c48ca22b4e9ca01bbfaca01a13fc9ee0c40c928b547c9261b0ac9210ef7c8f983c5c88f3de9c826cff9c7c9cadcc7a11eb7c77a8adbc6fec753c6f7660ec6da4ca7c6b91d1bc68e25ebc62d4c3fc618f4bbc5792eecc576e1cac572dbe2c5393a98c5323ae6c5271597c507758dc4ce1088c4ccf8adc4b4e4d1c3d177c8c3c86841c34adfc0c30ce4c1c2d58e4dc2c96805c2ba7676c2703d31c2616cabc2586ce4c2561fc2c2308031c201f690c201dbd5c1a1a118c12655a0c0fcb6b9c0d83c1dc063786ac0270a8f
  | 6, 17 => 0xd8d5e6fbd8af5c84d87ec875d850b4e6d7edc50ad7db013dd7b97effd7aedb91d7a027ccd6fe1414d6ef2285d6d63dd2d6b5d8cad6a456c3d63a9a49d61997a6d5ff6e55d5dc81a7d5a6e92ed54fcaa8d52960add521b719d4a5f84ad4898dc3d47c12e0d47129ffd406effdd3be0120d3bcb205d3b56f9dd3a9856dd39c3ca1d37558f6d2c26945d2b6bd0ad27b8e88d27a3866d273b1b6d17365ccd11cef60d0b898acd08f0353d08812d9d07ba0ccd04d83bfd0306ee6d023201fd010bac6cfd6ab65cf688c78cf40996fcef72b78ced2c454cecb2093ce74c12ece51545fce211d52ce1a9f72ce0b21b9cd505d41cd3da659cd2fc8f7ccd53b95ccbd991d
  | 6, 18 => 0xe31c8841e30262aee2d47a36e26f5e4fe25427a0e2259694e1fbf257e1f4cc36e1c6cb24e19a5b56e1668755e15b1ee3e143a861e11e6b33e1178fdee1109f64e102341ee0db4ee3e076f82fe032208ee00d30bbdff5bd3fdfe3bceadfd849eedfa9025edf9fed36df7fb803df406082defd4db9dea9a9ddde89b36fde615a47de2e8a6dde057914ddf5f13bddec6426ddc632e4ddba8cdbdd272424dced10e6dc91748ddc8631f0dc7a0491dc2c5312dc25ffaadbe8f59ddbd2afa2dbcc8d2ddb1cc2d7daed0df4dad75589dad0a36ddaa3fea4daa1552ada8a4e77da8a4885da8a2dcada369569da0f3c3cd9f902d4d9aea795d9a99b82d9583241d8ebca5f
  | 6, 19 => 0xeda9594ded625db9ed5499dfed4f677fed30983ded054e3ced02911cecc2ca85ecbabc95ec954a8cec6bee32ec465315ec29f245ec165502ec0da998ec0a121aeba5bb66eb6c6679eb45c5f0eae764e5eaddc0f4eadc3a0cea7a5b80ea6f23b9ea5c68fdea2f35d3ea03c275e99a20c0e9993c95e8e95012e8e52ce6e87a3a48e83d68ace7e203b9e7e17100e7aad868e7a0de41e76a07d8e75b1649e7554beae751900be74f242ee74da5f1e7003806e6ff15c4e6c5a389e680a50de61f5f98e60e0fb0e5d31ed4e5d2f850e5c19271e5b919e4e583256de5377b76e51cb45fe4eebc5be4958522e4527920e44fcfdfe44566d5e3fde581e3e66f8be33c2e88
  | 6, 20 => 0xf86d26baf86c607bf84045e2f831e91cf8315453f7f18dbcf7e39c2ef7b652c5f7b354f2f79f5f97f788c491f751fc11f6785c53f65ca23ff63f9462f5faa532f5f78316f5f213e3f5bd8f33f5916afef53d62aef502eb4ff4e0e39bf47061caf45c7c67f3a514ccf377ade7f36c2be3f3203214f27107eff25c2e67f24c1d2ef21108e5f200d1f6f1c23dd7f195b2b9f18ac0a9f15e38f0f14e16c0f1486e80f13a0569f1071a6af0d906dbf095bd46f080ed20f02879c1eff1c852efe1366aefc232fcef767989ef34c0f7ef2ca8b8eef4ca35eec35934ee8eac13ee74f0b1ee6ea873ee2d1dd5ee1f18f3ee1566bdee0b079cee09fed1ede7f3ebedc7768a
  | 6, 21 => 0xfff1e77dffe667b2ffd77623ffbd4d82ff9f2501ff77f55cff735cb1fe9a5597fe939427fe78fec6fe588e14fddf5eb7fd7ef557fd434920fc82ed08fbf03461fbd3720cfbc4807dfbb06a2dfb7fbba3fb664d7ffb4a00f9fafc7602fac3add3faa80b93fa22ad4bfa1411f6fa10b960fa0b3e3af9ee89edf9d4eebbf9b2a577f96c2785f911f214f902c6d3f8f2d9e4
  | 7, 0 => 0x167c18701667b0ac164b17e51638181d161ce4ea15f8f29615c5adfb14c170e91425ca7e14174b8812ede71d12c97c1012a4ebf3127aad8112741ba0123af76c122922a411e15f44115628c410ebf3f31000a1000e6fb99f0e4b527b0ded4f550dce699e0db084c40d99ab790d776cd50d341cbb0cc102600cb634800cb624680be923840bad9d090b8176290b1c54ae0ab924be0ab868fc0a9117320a5381c10a3b3d7409daacbd09a04058097a4a21089ea93108999d1e07dbcbfb079f5e20078bc33a0734142f06b9eab5067da9ba05df242105b5af4805a5da6604ef6ff104a2cd73035ce7b20233049d01ceade901c2bbce013691d9007544e000204ff3
  | 7, 1 => 0x2f418be72ecd9f7b2ec777bf2ead4f1e2ea536df2d8395c32cfb78fe2c334abc2c0dd8b32bbee13c2b82a0412b7052852b2c890d2b1e498d2ab482192a66a8d72a564f1b29e7b1e029a7c3fa2912aee728facff92861de3927f2c86f27854336278053342756b106272155ef26fe281f26d3a47026c7b2552678c62d2515b7882423503122b4bcaf229516682150b28421024be5207ac245204e3a8c204be1701ff71c061fc908771f85bee21f2190851f187b5d1e819d1a1e223a401e1caa541e12f1b21d6bcfcb1d64f24d1d2b1f681bf292b81be703311b3654b11b0de5971ad398f91ab5eeaf1a4b0dc31a0f449a19ea5b5719dd76b71958da2517cc6abb
  | 7, 2 => 0x4b9ec7f24a1aae0f4909e8a548c36abb484059ed483d2cbf4812a18847cfd0f74758ca4647545a224719668245f1525745d633c945b2c09a45a3d90444fc577d43fbc74343f8a47a432e0b6642d2aef54269e8d4423015ef412af908412314c74012dc1e3fe4b40c3faa3cad3f50044a3f3bae523f17b3283ebfb94f3df187e73c9eecba3b8ef5fb3b3d0ea43b2c8d253b1176423adfcbec38f855ac38c66a5137a9e27a379780883782c8e9376d6409376a1be3372be31936fe809c36b6f99435f0ea7a35d530663521acde33fe41903396378c338ea893336b547232e4ba0a3227e18a31d4bc8e31a7896430b293903076c9fa2fc05f852f960db92f59c491
  | 7, 3 => 0x74e678a674871b90742b115d730736ba72f3bb2a724f475a7168fba87115a98b707425ea705f3f166ed954236d640a8e6d4223466d3e7d0e6ce0f9c06ca0e6826c9add236c8045ac699cf7506931a58668fd9b0168342f64672fcf7665bc82ce655bcd7f65284b0e64d4ce8f64bf0cf9649cab3163e640bc63e21ce763dc4e256391afad638fd5ea62937e4c6261c0f261a3e3416173f46a60c57eb4608bc2ae5ef4bea45e74e5745cf816ca5c1dd8be59d15cf858fe6b2c589b2e1358750e76585bd035560b8e79559fca2f54b62b19546dd3e2545ca00b52c68d62513d32795086c8045075490c4fe67bbd4ea94d494d464b3f4cc211604cbd90304bd38617
  | 7, 4 => 0x9c0c269f9bab59dd9a29317499eb6f2d994e633b97f8b1b1971524a596b5ea5f966df22f9660ecae95c61e4093e21bca9384cdfd92437395907282ef8f9f847b8e4df90a8e04e58d8dd245598cd1f1418bc3954a8b66fb438afbc3ae8af0f6078aa79b3c89fc6d528958898c894d1fe688f5ea3788c07c0d8894cc7188324f80870260c585fb868985e06a6885ca753b8423cf35833d96f2830173f681eb39d681cd74c281bae70a818be73381666e2580bb4b1b809495a07e71fccb7e3a48987dbd05517af370547ae043bc79bb21a079941274790aafab7904c36d78254daa77672d35774ad01375fe00d675eda72e758891a17541e8b075359cfd7518e8d3
  | 7, 5 => 0xc3baa650c3a11293c17ebfc5c1337531c0bc9b54c0b05064bf105cccbef224eebedfffedbda87e40bd815297bd0cd7d5bc292787bbbae0e6bb018c81b8fb62a1b88be319b882bb9db8227ea7b80ad84fb784ce0db7546ddab7485b4eb6cb2805b690b8e9b64c6e21b630039ab4f2f490b4688dcfb433abd2b3eb584bb3782489b320ce13b31568d1b25efe5cb1b2fbf9b1a7d2dab000ba35af8e011faf3e3c54ae55f8f6ad89dacaad28c587acb003f2abc9fd53a828501aa7a213c9a6d48dd5a5bd95d5a414ff46a3edd298a2d9eb08a1892f64a13f71f3a02c79f79fa467569f2b94319e5873439e34b2479d81bb699d53765d9ccf76f49cc8294d9ca3fd0a
  | 7, 6 => 0xe21083efe163c2bee148dd8fe10ad245e10a7a61e1053a93e0b8001ae07e8ddfe05d8a8de057552be04ed01ede08ba35dd7734eadd2e0e16dcf7dc9fdcbb4d04dc30e38edbe8fb21dbde80eadb6fdb3edab970c9d964b075d938a259d8da6830d8d3d9b3d88bf81ed818e090d7c5dd86d798aec1d7438eead6ace946d63f1c46d4fa1451d4c45f97d4898dc3d44332dbd3568f0dd28ed151d06004dad004a4d3cf5fd384cf2f0042cefaafb7ce913b6ccd79af37cc5adb59cb7d075dcaae9901ca718302c9e9593cc932eec7c8f983c5c8b015cec88e726bc820045ac77a8adbc7094797c6e8b34dc68e25ebc6122cbfc55df3cbc4a5bc21c49b1e8ac454dc0b
  | 7, 7 => 0xff4142c3fe588e14fdf47695fddf5eb7fdafc628fd1dd717fc9da548fbad9ab9faf33933fa55fc0efa1c99fef964ff6af85f1740f858649cf80f2d40f7456ca0f7368e7cf6802407f5a91eb7f539e6a2f50d6b54f4837c2df4655afbf3e8699df1aa7812f162ba25f117ee63f10857f8f0526555efc6e866efb38f88ef767989ef107df1ee99cdf1ee3198c0ed3600e5ecf56252ecc0a42decbf392bec29f245ec1518bdebb9bc4ceb172346eaf5b380ead495bdea229956ea0771fce9cf19cce9aab2a8e9623628e9465bf4e8f90ba6e7a0de41e6d8953ee6aa6ef9e67bb4dbe4d9aa4ee4155353e3eae3eae3bcaccbe3ba8d90
  | 8, 0 => 0xd4898dc3c1337531b4ba76d797ed9c9d878b2faf7120178b6e4005e66a2d10406699e4165d95387b55c3a60c4557b248312306392b8da6e41a0724e20828a3f503333477
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 3, 0 => 0xef
  | 4, 0 => 0xdbec7b7ba5ec237bef19a5
  | 5, 0 => 0x653019ae03909dd7624ebcf55e2074e55d9c91925eb24f496a99a0094dbc82244ebdbd91f6fcdeb8e220c539a0f012724940fedc8a9db7b590f06a9f89aca19
  | 5, 1 => 0xf7ead20f556ff3f730e5d8d9ebc05296c7da7cf239a4f1e7ccef1976e82475c8ea88440f2415c7d40424485c39e394f07ae9221f0f49edd63906c93cce0f0fdb
  | 5, 2 => 0xd89ada432523ea01dcc9ebe9942394eb08584ed1a5d3db5514fceee3d14bd9db775359239ac9d8c922499a101414c8ee44dbdbd825ddd5192479591009dac99f
  | 5, 3 => 0xf6d055dce124ee222494f6e40cd70c79d8300953fae324de1905443cc9d823d708ee06197b24eb07dbc79876d8f5fb15d700f1cb9f48f90059e439e60ce91f76
  | 5, 4 => 0x55f939f1c725dc7bdfd639e0ed761949db2603a7250cf1
  | 6, 0 => 0x7d0f5913a62a0f991f221415090c97008a42aa3d04939213220c1915511589970c011653c60f000f19090f09422242b8659b512514000386061422971544aa15
  | 6, 1 => 0x940c9103ba250f14aa04260f10721927695325074a974a0f0800032a06690097299e0020167273144d00979719025b08b908089771337807190c26aaa416b06c
  | 6, 2 => 0x651ab19274a1c0f0100a38202247c162006a7170f17575b697c0a4a4720720f9214572f1919bc1f192f6c6922332016ba4f02aa331922256697440419004a97
  | 6, 3 => 0x59190042154fbf886446af0fbc060a19061f42072609000057036d45074a1919260c5e1c1f070f27143327075b7c03570c1969950f7224064c89229b021503b8
  | 6, 4 => 0xbb254087014a289099150f4651012f22420f284abb0306694a195702454f0c080022005914142f267c06b8b9bd1357a6271997139227781c1c2a75741603bc19
  | 6, 5 => 0x200bd6c0f7d699553041519421f0f0fba74a657077c2e026299b819025101a3934400016435080f22b90c971c6a92609b1c2404146d14b34220c05223042467
  | 6, 6 => 0xaa046a0c016010000c7c9e0f571906976926000c534a000c671f27030aab970726086917bb9f9f59250009065b2716971c2a4a7c154a3e0907660f0322541501
  | 6, 7 => 0x7c2f22010c0603725400258f09240f1f061344570f9525067c143e1f0497297e28175b020c010308571b255b22662500a30714628814422097060e514a290c04
  | 6, 8 => 0x63220f062661047c030ca64224014b00000f0f6900026b3d68b85e7216281c0077224224c30766274703152b19170c232f1602040222c07242194201c3ae2406
  | 6, 9 => 0x915b27261c57667c0cb12f2a2f0c0ca01904096cb257802a085a03362256332204150c58001f0f03131c24a8257c7c5125164a9f0c9228090f225b294abc0001
  | 6, 10 => 0x25439dbd7c20bd000c061ca9061e202a1274000c9763977a615ea28c4c5b156404220b8597190400191f251500076b913d7068976c2f6d261f06222f02403302
  | 6, 11 => 0xc10f692044064004661f0391085a08672f65b7ad564d2b6e1497420001020022bb196e512c66420c15100c3b069522be3a0f590f240f07081914a80743262217
  | 6, 12 => 0x3a087cb851243e242454065b060044033c5dba2504955b289f286c5d02032151020a466264009797016c33244c1506750719196a456d60020870062224080965
  | 6, 13 => 0x976c012246703f02970b9700060f1f5c5b2207450700614a974a207c987a3222664a25500a68651f2f69132507ba8100175f090029017e427c6e0c973b250395
  | 6, 14 => 0x4a014a1f5f0c660abb0708510c920f690f7402035b2224ba0451167c5ba8410302550f3e0a8e19b8a4096c5d7c56575b7c5bba01380c0964003fb519190f150c
  | 6, 15 => 0xa57410006691c22476306271951615229b8512f010c000c33ad623a6b139f42062942933d685e2f070206976009aa011074063f666603228b0419187c8d2f9b
  | 6, 16 => 0x1942931f0c176c0015979740a72f0f5702970f1422c21c229722779b4a2451985a060856a1010f1602ac0c0c7269b9a802b85116009c51334a1c7c0022a42506
  | 6, 17 => 0x4a0c265b6e020301630c531f3b5b95973a0f692ab96cb405036b00254f97020f6c14a400030f5b1919296c0f01475797a50901575bb60225220c7d485f071942
  | 6, 18 => 0x5d4d02606a4c3d031f06660424012766202827926c077c835b5a4267090c7002220201224127191f0c196c667cab049765b4011801001f4200020403000c0009
  | 6, 19 => 0x5b090c970195666922510214212206151425ab1f5f026c544a5b1922971478142900191784b851060122106c015701830663020c0362ba61293d14570f66135b
  | 6, 20 => 0xa324b824515779975b2466975b220f4a9202190028284d28173f01022258571f0f197c130a42259c220a5166063b4a59c4a722510104970c007c2904220416ab
  | 6, 21 => 0x1c0c530c150127150c24c598030c9757b8517d0f412826787f0ca610aa00010c1999007c
  | 7, 0 => 0x1d0c200a2602113401002a170a34000033061d262a172602341c061d171137010106062a192d000f34000a17000602060000000022371d1126000a0a06340637
  | 7, 1 => 0x20622060a061a060a00012606002031370d26060100002d020120190a062a00012631011d04171104202a261d011f201a13060a2a020206200d0c1d060d1101
  | 7, 2 => 0x19002f201726221d1c2d1101013701010f0a2006060a00010601010c1701373106340a37331a01020a200d1f172631132606202f0c2231023717200600000219
  | 7, 3 => 0x2619010600020a1f17133420260c1702013701190a000001010306311d110017010c011706040a020206220601030c2034041f06043317030126192d2a200617
  | 7, 4 => 0x2261726110004260a170617030c31001a33192d0100060d22011a372a200c01170d220a060f010020223100040b0120112d02061700000117022d0317202002
  | 7, 5 => 0x2004012c0226260102342a01022617022a172f1d06111a130101181c020a0d001a1d111a0606200a0d26330d3402013406312d1906021a03222d1700000d0003
  | 7, 6 => 0x104372f011d01200d061120000a2d371a1a2d1d112d0a06220d0a370a3102063134050a02262d312a341d0402201c26061d1101202d0f191f00060a04260003
  | 7, 7 => 0x2023106260a0a17012f26343102341a0201201f37131c0d200c260f1a032606013700000d0f1a2120060a0100110017260d26060231002a17262d061a
  | 8, 0 => 0x506040406040604040404060404040404
  | _, _ => 0
def chAt (s i : Nat) := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) := bsr (chAt s) h 12 0 (CN s)
def cutHintAt (i : Nat) := fld (HintB (i / 16)) 41 (i % 16)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_80 roots_80 6 s ws hint
  | 1 => checkCutEntry dom_413 roots_413 6 s ws hint
  | 2 => checkCutEntry dom_446 roots_446 6 s ws hint
  | 3 => checkCutEntry dom_467 roots_467 5 s ws hint
  | 4 => checkCutEntry dom_481 roots_481 8 s ws hint
  | 5 => checkCutEntry dom_482 roots_482 9 s ws hint
  | 6 => checkCutEntry dom_491 roots_491 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) &&
    checkCutByIdx s ws (cutHintAt (fld (CV s (i / 64)) 8 (i % 64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cut_ok {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_494 goalM u ys := by
  simp only [cutHitH, Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_413 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_446 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_467 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_481 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_482 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_491 _ hc
  · contradiction
def ori (zs : List Nat) := zs
theorem ori_ok {u ys} (h : RunD dom_494 goalM u ys) : RunD dom_494 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_494 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 18 0 = true)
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 75 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 75 → Z 5 i = true := (range_split (range_split z5_0 z5_24) (range_split z5_48 z5_72))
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
private theorem z6_264 : ∀ i, 264 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 24 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 295 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 295 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_24 z6_48)) (range_split z6_72 (range_split z6_96 z6_120))) (range_split (range_split z6_144 (range_split z6_168 z6_192)) (range_split (range_split z6_216 z6_240) (range_split z6_264 z6_288))))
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
private theorem z7_120 : ∀ i, 120 ≤ i → i < 122 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 120 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 122 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_24 z7_48)) (range_split z7_72 (range_split z7_96 z7_120)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 17 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 17 0 = true)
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
def RootG (s : Nat) := ((roots_494.map (· &&& dom_494)).sublists.all
  (rootCheck dom_494 goalM pairsG pool6G SS htAt idxH NN ori cutHitH 0 s))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 10 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_494 roots_494 goal_494 10 :=
  lower_dag (pairs := pairsG) (r1s := r1sG) (r2s := r2sG) (mp := mpG)
    (SD := SD) (S := SS) (N := NN) (htAt := htAt) (idxH := idxH)
    (ori := ori) (seed := 0) (pool := pool6G) (cutHitH := cutHitH)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cut_ok
    (fun s hs => checked s hs) (fun s hs => span_ok rootChecked s (Nat.zero_le s) hs)
end S_494

theorem low_494 : Lower dom_494 roots_494 goal_494 10 := S_494.noCircuit

def dom_495 : Nat := 0xffffffffffffffff
def goal_495 : Nat := 0xf05555e4a0
def roots_495 : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem low_495 : Lower dom_495 roots_495 goal_495 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 8, 10)] (by decide +kernel) (by decide +kernel) low_494

def target (x : Fin 6 → Bool) : Bool := (1032223843488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 11]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_495.testBit r.val = true →
    roots_495.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_495.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_495, Avail mask256 roots_495 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_495 hfan 0 roots_495 roots_495 rfl hsup0
  set out := (execN C.gates roots_495).getD C.output 0
  have hout : out &&& dom_495 = goal_495 &&& dom_495 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_495.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_495 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_495 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_495).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_495)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_495).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_495 &&& mask256 = dom_495 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_495 = goal_495 &&& dom_495 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_495, hd63, hout]
  have hncT : ¬ IsConst dom_495 goal_495 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_495 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_495 roots_495 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_495, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_495 roots_495 0 roots_495 from rfl) hwsD
  have hL := low_495 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega


end PEqualNP.Outside.V_meta_126706__k11_aux

theorem PEqualNP.Outside.V_meta_126706__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1032223843488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1032223843488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126706__k11_aux.upper, PEqualNP.Outside.V_meta_126706__k11_aux.lower⟩
