import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113129__k11_aux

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

def xs256 : List Nat :=
  [(((((((0xaaaaaaaaaaaaaaaa : Nat) <<< 64) + 0xaaaaaaaaaaaaaaaa) <<< 64) + 0xaaaaaaaaaaaaaaaa) <<< 64) + 0xaaaaaaaaaaaaaaaa),
   (((((((0xcccccccccccccccc : Nat) <<< 64) + 0xcccccccccccccccc) <<< 64) + 0xcccccccccccccccc) <<< 64) + 0xcccccccccccccccc),
   (((((((0xf0f0f0f0f0f0f0f0 : Nat) <<< 64) + 0xf0f0f0f0f0f0f0f0) <<< 64) + 0xf0f0f0f0f0f0f0f0) <<< 64) + 0xf0f0f0f0f0f0f0f0),
   (((((((0xff00ff00ff00ff00 : Nat) <<< 64) + 0xff00ff00ff00ff00) <<< 64) + 0xff00ff00ff00ff00) <<< 64) + 0xff00ff00ff00ff00),
   (((((((0xffff0000ffff0000 : Nat) <<< 64) + 0xffff0000ffff0000) <<< 64) + 0xffff0000ffff0000) <<< 64) + 0xffff0000ffff0000),
   (((((((0xffffffff00000000 : Nat) <<< 64) + 0xffffffff00000000) <<< 64) + 0xffffffff00000000) <<< 64) + 0xffffffff00000000),
   (((((((0xffffffffffffffff : Nat) <<< 64) + 0x0) <<< 64) + 0xffffffffffffffff) <<< 64) + 0x0),
   (((((((0xffffffffffffffff : Nat) <<< 64) + 0xffffffffffffffff) <<< 64) + 0x0) <<< 64) + 0x0)]




def dom_d4_00_10 : Nat := 0x1111111111111111
def goal_d4_00_10 : Nat := 0x1110111011001000
def roots_d4_00_10 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_11 : Nat := 0x4444444444444444
def goal_d4_00_11 : Nat := 0x4444444444404000
def roots_d4_00_11 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_30 : Nat := 0x55005500550055
def goal_d4_00_30 : Nat := 0x54005400400000
def roots_d4_00_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_40 : Nat := 0x555500005555
def goal_d4_00_40 : Nat := 0x555400005000
def roots_d4_00_40 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d4_00_41 : Nat := 0x5555000055550000
def goal_d4_00_41 : Nat := 0x5554000055400000
def roots_d4_00_41 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d4_00_50 : Nat := 0x55555555
def goal_d4_00_50 : Nat := 0x55405000
def roots_d4_00_50 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_d5_00 : Nat := 0x5555555555555555
def goal_d5_00 : Nat := 0x5554555455405000
def roots_d5_00 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_20 : Nat := 0xf0f0f0f0f0f0f0f
def goal_d5_20 : Nat := 0xf0e0f0e0f080000
def roots_d5_20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_10 : Nat := 0x3333333333333333
def goal_d5_10 : Nat := 0x3332333233003000
def roots_d5_10 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_11 : Nat := 0xcccccccccccccccc
def goal_d5_11 : Nat := 0xccccccccccc8c000
def roots_d5_11 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_30 : Nat := 0xff00ff00ff00ff
def goal_d5_30 : Nat := 0xfe00fe00c80000
def roots_d5_30 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_40 : Nat := 0xffff0000ffff
def goal_d5_40 : Nat := 0xfffe0000f000
def roots_d5_40 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d5_41 : Nat := 0xffff0000ffff0000
def goal_d5_41 : Nat := 0xfffe0000ffc80000
def roots_d5_41 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d5_50 : Nat := 0xffffffff
def goal_d5_50 : Nat := 0xffc8f000
def roots_d5_50 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_d5_01 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_d5_01 : Nat := 0xaaaaaaaaaa88a000
def roots_d5_01 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffefffeffc8f000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_d4_00_10
def pairsG : List (Nat × Nat) := [(4, 12), (4, 36), (8, 12), (8, 24), (8, 40), (16, 24), (20, 28), (20, 52), (32, 36), (32, 40), (48, 52), (48, 56)]
def r1sG : List Nat := [4, 4, 8, 8, 8, 16, 20, 20, 32, 32, 48, 48]
def r2sG : List Nat := [12, 36, 12, 24, 40, 24, 28, 52, 36, 40, 52, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_10.map (· &&& dom_d4_00_10)
def goalM : Nat := goal_d4_00_10 &&& dom_d4_00_10
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb857ad19af5bd1c2
  | 3, 0 => (((0x898c1b588607ed11 : Nat) <<< 64) + 0x43840d6f1e8506e2)
  | 4, 0 => 0x1e8506e2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((0x1111111111110000 : Nat) <<< 64) + 0x1111111111000000) <<< 64) + 0x1111111100000000) <<< 64) + 0x1111101011111010) <<< 64) + 0x1111000011110000) <<< 64) + 0x1110101011101010) <<< 64) + 0x1100110011001100) <<< 64) + 0x1100000011000000) <<< 64) + 0x1010101010101010)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x72036323
  | 3, 0, 0 => (((0x8620 : Nat) <<< 64) + 0x4621046520464204)
  | 4, 0, 0 => 0x64204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => ((((((((((((((((0xfe0 : Nat) <<< 64) + 0xf00) <<< 64) + 0xf00) <<< 64) + 0xce3) <<< 64) + 0xce0) <<< 64) + 0xc3) <<< 64) + 0x1c) <<< 64) <<< 64) + 0xc3)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((0xffa : Nat) <<< 64) + 0xffa) <<< 64) + 0xf92) <<< 64) + 0xdef) <<< 64) + 0xce8) <<< 64) + 0xdef) <<< 64) + 0xa7d) <<< 64) + 0x868) <<< 64) + 0x5c7)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_10 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_10 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_10 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_10 == dom_d4_00_10) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_10 goalM u ys) : RunD dom_d4_00_10 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_10 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_10 roots_d4_00_10 goal_d4_00_10 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_10 goal_d4_00_10 := by
    have h0 : isConstB dom_d4_00_10 goal_d4_00_10 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_10

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_10 : Lower dom_d4_00_10 roots_d4_00_10 goal_d4_00_10 5 := S_d4_00_10.noCircuit

namespace S_d4_00_11
def pairsG : List (Nat × Nat) := [(2, 34), (6, 14), (6, 22), (6, 38), (10, 14), (10, 26), (10, 42), (18, 22), (18, 26), (18, 50)]
def r1sG : List Nat := [2, 6, 6, 6, 10, 10, 10, 18, 18, 18]
def r2sG : List Nat := [34, 14, 22, 38, 14, 26, 42, 22, 26, 50]
def mpG : Nat := 0x3ff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_11.map (· &&& dom_d4_00_11)
def goalM : Nat := goal_d4_00_11 &&& dom_d4_00_11
def NN : Nat → Nat
  | 2 => 3
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => (((0xeec923c1 : Nat) <<< 64) + 0xbb8b859a24ded62a)
  | 3, 0 => (((0xdc74b630ccc0572b : Nat) <<< 64) + 0x45c806c0128a6899)
  | 4, 0 => 0xccc0572b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((0x4444444444440000 : Nat) <<< 64) + 0x4444444444004400) <<< 64) + 0x4444444440404040) <<< 64) + 0x4444444400000000) <<< 64) + 0x4444000044440000) <<< 64) + 0x4400440044004400) <<< 64) + 0x4040404040404040)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1a8316231a13
  | 3, 0, 0 => 0xad046884cc848d14
  | 4, 0, 0 => 0x6884
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => ((((((((((((0x380 : Nat) <<< 64) + 0x70) <<< 64) + 0xe) <<< 64) <<< 64) + 0x380) <<< 64) + 0x70) <<< 64) + 0xe)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((0x3ed : Nat) <<< 64) + 0x37b) <<< 64) + 0x2df) <<< 64) + 0x249) <<< 64) + 0x3a4) <<< 64) + 0x172) <<< 64) + 0x9e)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_11 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_11 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_11 == dom_d4_00_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_11 goalM u ys) : RunD dom_d4_00_11 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_11 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_11 roots_d4_00_11 goal_d4_00_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_11 goal_d4_00_11 := by
    have h0 : isConstB dom_d4_00_11 goal_d4_00_11 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_11

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_11 : Lower dom_d4_00_11 roots_d4_00_11 goal_d4_00_11 5 := S_d4_00_11.noCircuit

namespace S_d4_00_30
def pairsG : List (Nat × Nat) := [(2, 34), (4, 36), (6, 22), (6, 38), (18, 22), (18, 50), (20, 22), (20, 52), (32, 34), (32, 36), (48, 50), (48, 52)]
def r1sG : List Nat := [2, 4, 6, 6, 18, 18, 20, 20, 32, 32, 48, 48]
def r2sG : List Nat := [34, 36, 22, 38, 22, 50, 22, 52, 34, 36, 50, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_30.map (· &&& dom_d4_00_30)
def goalM : Nat := goal_d4_00_30 &&& dom_d4_00_30
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xdd9452653231a68d
  | 3, 0 => (((0x626112634be3de3d : Nat) <<< 64) + 0x412db79505e3da73)
  | 4, 0 => 0x4be3de3d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((0x55005500550000 : Nat) <<< 64) + 0x55005500000000) <<< 64) + 0x55000000550000) <<< 64) + 0x50005000500050) <<< 64) + 0x50005000500000) <<< 64) + 0x50000000500000) <<< 64) + 0x44004400440044) <<< 64) + 0x44004400440000) <<< 64) + 0x44000000440000)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x74237513
  | 3, 0, 0 => (((0x7532 : Nat) <<< 64) + 0x4765248752475204)
  | 4, 0, 0 => 0x76524
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((0xff0 : Nat) <<< 64) + 0xf00) <<< 64) + 0xcf0) <<< 64) + 0xce) <<< 64) + 0xc0) <<< 64) + 0xc0) <<< 64) + 0x3d) <<< 64) + 0x30) <<< 64) + 0x30)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((0xfff : Nat) <<< 64) + 0xfab) <<< 64) + 0xcf4) <<< 64) + 0xade) <<< 64) + 0xade) <<< 64) + 0x8d4) <<< 64) + 0x57d) <<< 64) + 0x57d) <<< 64) + 0x474)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_30 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_30 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_30 == dom_d4_00_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_30 goalM u ys) : RunD dom_d4_00_30 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_30 roots_d4_00_30 goal_d4_00_30 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_30 goal_d4_00_30 := by
    have h0 : isConstB dom_d4_00_30 goal_d4_00_30 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_30

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_30 : Lower dom_d4_00_30 roots_d4_00_30 goal_d4_00_30 5 := S_d4_00_30.noCircuit

namespace S_d4_00_40
def pairsG : List (Nat × Nat) := [(2, 34), (4, 12), (4, 36), (6, 14), (6, 38), (8, 12), (8, 40), (10, 14), (10, 42), (32, 34), (32, 36), (32, 40)]
def r1sG : List Nat := [2, 4, 4, 6, 6, 8, 8, 10, 10, 32, 32, 32]
def r2sG : List Nat := [34, 12, 36, 14, 38, 12, 40, 14, 42, 34, 36, 40]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_40.map (· &&& dom_d4_00_40)
def goalM : Nat := goal_d4_00_40 &&& dom_d4_00_40
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb1d035bb13162385
  | 3, 0 => (((0xd4b7afce9232f581 : Nat) <<< 64) + 0x25ab18a71c956bcc)
  | 4, 0 => 0x25ab18a7
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((0x555500000000 : Nat) <<< 64) + 0x554400005544) <<< 64) + 0x554400005500) <<< 64) + 0x550000005500) <<< 64) + 0x545400005454) <<< 64) + 0x545400005050) <<< 64) + 0x505000005050) <<< 64) + 0x444400004444) <<< 64) + 0x444400000000)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x85338623
  | 3, 0, 0 => (((0x8520 : Nat) <<< 64) + 0x4875248521485424)
  | 4, 0, 0 => 0x85214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => ((((((((((((((((0xe00 : Nat) <<< 64) + 0x1f9) <<< 64) + 0x1e0) <<< 64) + 0x1e0) <<< 64) + 0x19f) <<< 64) + 0x1e) <<< 64) + 0x1e) <<< 64) + 0x199) <<< 64)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((0xf55 : Nat) <<< 64) + 0xbfb) <<< 64) + 0xbfb) <<< 64) + 0x9ea) <<< 64) + 0x7bf) <<< 64) + 0x7bf) <<< 64) + 0x4be) <<< 64) + 0x399) <<< 64) + 0x311)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_40 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_40 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_40 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_40 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_40 == dom_d4_00_40) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_40 goalM u ys) : RunD dom_d4_00_40 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_40 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_40 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_40 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_40 roots_d4_00_40 goal_d4_00_40 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_40 goal_d4_00_40 := by
    have h0 : isConstB dom_d4_00_40 goal_d4_00_40 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_40

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_40 : Lower dom_d4_00_40 roots_d4_00_40 goal_d4_00_40 5 := S_d4_00_40.noCircuit

namespace S_d4_00_41
def pairsG : List (Nat × Nat) := [(16, 24), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (20, 52), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [16, 18, 18, 18, 20, 20, 20, 48, 48, 48]
def r2sG : List Nat := [24, 22, 26, 50, 22, 28, 52, 50, 52, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_41.map (· &&& dom_d4_00_41)
def goalM : Nat := goal_d4_00_41 &&& dom_d4_00_41
def NN : Nat → Nat
  | 2 => 3
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => (((0x54aef0b4 : Nat) <<< 64) + 0x86c0b1c07c4b496)
  | 3, 0 => (((0xfbbd180648a75424 : Nat) <<< 64) + 0x47fffd9e194f7b4f)
  | 4, 0 => 0x194f7b4f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((0x5555000055000000 : Nat) <<< 64) + 0x5555000000000000) <<< 64) + 0x5550000055500000) <<< 64) + 0x5544000055440000) <<< 64) + 0x5500000055000000) <<< 64) + 0x5050000050500000) <<< 64) + 0x4444000044440000)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1a0316331993
  | 3, 0, 0 => 0xad14b104c884a884
  | 4, 0, 0 => 0xa884
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => ((((((((((((0x380 : Nat) <<< 64) + 0x380) <<< 64) + 0x70) <<< 64) + 0xe) <<< 64) <<< 64) + 0x70) <<< 64) + 0xe)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((0x3ed : Nat) <<< 64) + 0x3c8) <<< 64) + 0x377) <<< 64) + 0x2bf) <<< 64) + 0x225) <<< 64) + 0x172) <<< 64) + 0x9e)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_41 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_41 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_41 == dom_d4_00_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_41 goalM u ys) : RunD dom_d4_00_41 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_41 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_41 roots_d4_00_41 goal_d4_00_41 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_41 goal_d4_00_41 := by
    have h0 : isConstB dom_d4_00_41 goal_d4_00_41 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_41

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_41 : Lower dom_d4_00_41 roots_d4_00_41 goal_d4_00_41 5 := S_d4_00_41.noCircuit

namespace S_d4_00_50
def pairsG : List (Nat × Nat) := [(4, 12), (6, 14), (6, 22), (8, 12), (8, 24), (10, 14), (10, 26), (16, 24), (18, 22), (18, 26), (20, 22), (20, 28)]
def r1sG : List Nat := [4, 6, 6, 8, 8, 10, 10, 16, 18, 18, 20, 20]
def r2sG : List Nat := [12, 14, 22, 12, 24, 14, 26, 24, 22, 26, 22, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_50.map (· &&& dom_d4_00_50)
def goalM : Nat := goal_d4_00_50 &&& dom_d4_00_50
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd69771babb16beca
  | 3, 0 => (((0xded515d8c6e1d72c : Nat) <<< 64) + 0x36994be43331e201)
  | 4, 0 => 0xded515d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((0x55550000 : Nat) <<< 64) + 0x55445544) <<< 64) + 0x55440000) <<< 64) + 0x55005500) <<< 64) + 0x50505050) <<< 64) + 0x50405040) <<< 64) + 0x44444444) <<< 64) + 0x44440000) <<< 64) + 0x40404040)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x85336543
  | 3, 0, 0 => (((0x8542 : Nat) <<< 64) + 0x4854048754485414)
  | 4, 0, 0 => 0x85424
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((0xf80 : Nat) <<< 64) + 0x37e) <<< 64) + 0x300) <<< 64) + 0x78) <<< 64) + 0xc07) <<< 64) + 0x6) <<< 64) + 0x366) <<< 64) + 0x300) <<< 64) + 0x6)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((0xfd4 : Nat) <<< 64) + 0xfff) <<< 64) + 0xfd4) <<< 64) + 0xafb) <<< 64) + 0xd2f) <<< 64) + 0xd2f) <<< 64) + 0x766) <<< 64) + 0x744) <<< 64) + 0x526)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_50 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_50 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_50 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_50 == dom_d4_00_50) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_50 goalM u ys) : RunD dom_d4_00_50 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d4_00_50 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_50 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d4_00_50 roots_d4_00_50 goal_d4_00_50 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_50 goal_d4_00_50 := by
    have h0 : isConstB dom_d4_00_50 goal_d4_00_50 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d4_00_50

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_50 : Lower dom_d4_00_50 roots_d4_00_50 goal_d4_00_50 5 := S_d4_00_50.noCircuit

namespace S_d5_00
def pairsG : List (Nat × Nat) := [(2, 34), (4, 12), (4, 36), (6, 14), (6, 22), (6, 38), (8, 12), (8, 24), (8, 40), (10, 14), (10, 26), (10, 42), (16, 24), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (20, 52), (32, 34), (32, 36), (32, 40), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [2, 4, 4, 6, 6, 6, 8, 8, 8, 10, 10, 10, 16, 18, 18, 18, 20, 20, 20, 32, 32, 32, 48, 48, 48]
def r2sG : List Nat := [34, 12, 36, 14, 22, 38, 12, 24, 40, 14, 26, 42, 24, 22, 26, 50, 22, 28, 52, 34, 36, 40, 50, 52, 56]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_00.map (· &&& dom_d5_00)
def goalM : Nat := goal_d5_00 &&& dom_d5_00
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 23
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcc5d92be0809e2bb
  | 4, 0 => (((((0x7943e425541e2fee : Nat) <<< 64) + 0x3c4020b52d1ba209) <<< 64) + 0x1871dff117074ced)
  | 5, 0 => (((((((((((((((((((((((0xf31a3990 : Nat) <<< 64) + 0xeaad060fdc9ee97c) <<< 64) + 0xd184525ccbfe01d2) <<< 64) + 0xc88dcd38c5583158) <<< 64) + 0xc380f102a1accb2a) <<< 64) + 0x8cfac4db74968eae) <<< 64) + 0x6e3d393d631b9a20) <<< 64) + 0x6057ef0c5bdb8f6b) <<< 64) + 0x4c17295e4711781a) <<< 64) + 0x28c72b981ea30872) <<< 64) + 0x1bcc3b7f18b23ced) <<< 64) + 0xa5146f1038e57d0)
  | 6, 0 => (((((((0xc88dcd38af651985 : Nat) <<< 64) + 0x8ce788246aec87d7) <<< 64) + 0x4711781a39bc5694) <<< 64) + 0x257b90e6035c580f)
  | 7, 0 => 0x35c580f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((0x5555555555550000 : Nat) <<< 64) + 0x5555555555505550) <<< 64) + 0x5555555555005500) <<< 64) + 0x5555555550505050) <<< 64) + 0x5555555500000000) <<< 64) + 0x5555000055550000) <<< 64) + 0x5550555055505550) <<< 64) + 0x5550000055500000) <<< 64) + 0x5544554455445544) <<< 64) + 0x5544554455440000) <<< 64) + 0x5544554450405040) <<< 64) + 0x5505550555055505) <<< 64) + 0x5500550055005500) <<< 64) + 0x5050505050505050) <<< 64) + 0x5050505050005000) <<< 64) + 0x4444444444444444) <<< 64) + 0x1111111111111111) <<< 64) + 0x505050505050505) <<< 64) + 0x55005500550055) <<< 64) + 0x5000500050005) <<< 64) + 0x555500005555) <<< 64) + 0x55555555) <<< 64) + 0x550055)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa45894051a93
  | 4, 0, 0 => (((((0x149c607500935494 : Nat) <<< 64) + 0x149c5c95128c1075) <<< 64) + 0x128b149500b51c94)
  | 5, 0, 0 => (((((((((((((((((((((((((0x25172925601151c : Nat) <<< 64) + 0xa152515250760117) <<< 64) + 0x29215251524e3601) <<< 64) + 0x28a8e552728c1476) <<< 64) + 0x251524e062b28a92) <<< 64) + 0x76012524c250128b) <<< 64) + 0x94552507a9276016) <<< 64) + 0x93949501249c8250) <<< 64) + 0xa49c41501149c81) <<< 64) + 0x5251524e562938a9) <<< 64) + 0x2762d28292760128) <<< 64) + 0xa8c552515a927601) <<< 64) + 0x6929265016a29275)
  | 6, 0, 0 => (((((((((0x128a8e5 : Nat) <<< 64) + 0x50128b94952928a9) <<< 64) + 0x2762518292762515) <<< 64) + 0x24e56012524e2501) <<< 64) + 0x1524e150128a9275)
  | 7, 0, 0 => 0x128a9275
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 32
  | 5 => 36
  | 6 => 36
  | 7 => 32
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => ((((((((((((((((((((((((((((((((((((((((((((0x1fff000 : Nat) <<< 64) + 0x1ff0ffe) <<< 64) + 0x1f80fc0) <<< 64) + 0x1ff003e) <<< 64) + 0x1f80000) <<< 64) + 0x1c7f000) <<< 64) + 0x70ffe) <<< 64) + 0x70000) <<< 64) + 0xeff9) <<< 64) + 0xe000) <<< 64) + 0x38) <<< 64) + 0x1f8ffc1) <<< 64) + 0xfc0) <<< 64) + 0x7003e) <<< 64) <<< 64) + 0xee39) <<< 64) + 0x1ff11c6) <<< 64) + 0x1f8ffc1) <<< 64) + 0x1fff03f) <<< 64) + 0x1f8f001) <<< 64) + 0x380fff) <<< 64) + 0x7ffff) <<< 64) + 0x7f03f)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((0x1fffdb5 : Nat) <<< 64) + 0x1ffffff) <<< 64) + 0x1fedfef) <<< 64) + 0x1ffab7f) <<< 64) + 0x1fc8925) <<< 64) + 0x1c7f490) <<< 64) + 0x1b77ffe) <<< 64) + 0x1877490) <<< 64) + 0x16bfffb) <<< 64) + 0x16bfdb1) <<< 64) + 0x16bab7b) <<< 64) + 0x16adfcb) <<< 64) + 0x1225fca) <<< 64) + 0x97227e) <<< 64) + 0x96026e) <<< 64) + 0x49ee39) <<< 64) + 0x1b611c6) <<< 64) + 0x168dd81) <<< 64) + 0xdda035) <<< 64) + 0x488001) <<< 64) + 0x380b6f) <<< 64) + 0x376da) <<< 64) + 0x12010)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 5 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 32, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 32 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 5 0 < 32 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 3 => 2
  | 4 => 16
  | 5 => 62
  | 6 => 12
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 3, 0 => 0xc13507794e30f209
  | 4, 0 => (((((((((((((((0xdf5c0256d526a185 : Nat) <<< 64) + 0xaf6519859a453f3c) <<< 64) + 0x95d287f27d78eeb4) <<< 64) + 0x72b5918165827890) <<< 64) + 0x5416fddc48cc481b) <<< 64) + 0x2efff1dd2769581a) <<< 64) + 0x2276628f0e61295b) <<< 64) + 0x9ae3614035c580f)
  | 5, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xefd6c490e8d8e795 : Nat) <<< 64) + 0xe6681695d600b1fd) <<< 64) + 0xd595000acbfec7b5) <<< 64) + 0xc23d996ab2219fc0) <<< 64) + 0xaf6519859a53c962) <<< 64) + 0x9270d80b8ea3d2a4) <<< 64) + 0x8ce788248b8520ff) <<< 64) + 0x8b79bf748a5e00d6) <<< 64) + 0x85fdf5fa831da3c3) <<< 64) + 0x8048028c7ddd2d0c) <<< 64) + 0x7b143f107a851073) <<< 64) + 0x766da11970e296da) <<< 64) + 0x6aec87d7628b41d5) <<< 64) + 0x5f4bf9cf5e2a6136) <<< 64) + 0x4dc02df54c1c81e5) <<< 64) + 0x4aaf721b4a223043) <<< 64) + 0x3f09a1d93b0ed121) <<< 64) + 0x39bc569438f0499a) <<< 64) + 0x32e395bb3193ada7) <<< 64) + 0x302fbd542c77f728) <<< 64) + 0x2b704f89270f91ce) <<< 64) + 0x26053dce25bf0155) <<< 64) + 0x257b90e6241b5607) <<< 64) + 0x2227c3392112725c) <<< 64) + 0x1dc61aae1b71adf4) <<< 64) + 0x1848471a16f5494d) <<< 64) + 0x1641c27014745427) <<< 64) + 0x1288482b0e94034b) <<< 64) + 0xcc829220b54bb45) <<< 64) + 0xa0f349006ad0975) <<< 64) + 0x51a69fd035c580f)
  | 6, 0 => (((((((((((0xefd6c490e6681695 : Nat) <<< 64) + 0xb2219fc085fdf5fa) <<< 64) + 0x7ddd2d0c628b41d5) <<< 64) + 0x5f4bf9cf3f09a1d9) <<< 64) + 0x3b0ed121270f91ce) <<< 64) + 0x26053dce1b71adf4)
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 3, 0 => 0x5000002
  | 4, 0 => (((((((((((0x50000040000 : Nat) <<< 64) + 0x20000020c) <<< 64) + 0x5101000000000003) <<< 64) + 0x811050000050c91) <<< 64) + 0x20c910108110504) <<< 64) + 0x105000001000000)
  | 5, 0 => (((((((((((((((((((((((((((((((((((((((((((((0x400000200 : Nat) <<< 64) + 0x2000001000004) <<< 64) + 0x30000) <<< 64) + 0x100000200000200) <<< 64) + 0x30000020c9104) <<< 64) + 0x40c91010000) <<< 64) + 0x100000200) <<< 64) + 0x4000002) <<< 64) + 0x50000040000) <<< 64) + 0x200000500000308) <<< 64) + 0x11040c1101000000) <<< 64) + 0x10000030000) <<< 64) + 0x300000200000300) <<< 64) + 0x20000020c9100) <<< 64) + 0x10000010000) <<< 64) + 0x500000000000200) <<< 64) + 0x1000005000002) <<< 64) + 0xc91000000) <<< 64) + 0x500000300000400) <<< 64) + 0x2000005000001) <<< 64) + 0x50811050000) <<< 64) + 0x508110300000200) <<< 64) + 0x3081105000000)
  | 6, 0 => (((((((((0x100 : Nat) <<< 64) + 0x2000004000000) <<< 64) + 0x50000) <<< 64) + 0x300000400000200) <<< 64) + 0x1000002000003)
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 8 0 (CN1 s)
def CN2 : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 3, 0 => (((0x500fd837 : Nat) <<< 64) + 0x451993aa43b72c85)
  | 4, 0 => 0x3e49b3a3
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 3, 0 => (((0x410c9202000430 : Nat) <<< 64) + 0x8120500032481204)
  | 4, 0 => 0x324c5201
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 4 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d4_00_10 roots_d4_00_10 5 s ws hint
  | 1 => checkCutEntry dom_d4_00_11 roots_d4_00_11 5 s ws hint
  | 2 => checkCutEntry dom_d4_00_30 roots_d4_00_30 5 s ws hint
  | 3 => checkCutEntry dom_d4_00_40 roots_d4_00_40 5 s ws hint
  | 4 => checkCutEntry dom_d4_00_41 roots_d4_00_41 5 s ws hint
  | 5 => checkCutEntry dom_d4_00_50 roots_d4_00_50 5 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_00 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_00 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_50 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_00 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_00 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14), ((((((((0xff00ff00 : Nat) <<< 64) + 0xff00ff00) <<< 64) + 0xff00ff00) <<< 64) + 0xff00ff00), 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_00 == dom_d5_00) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_00 goalM u ys) : RunD dom_d5_00 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_00 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 23 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
def RootG (s : Nat) : Bool :=
  scr dom_d5_00 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d5_00 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_00 roots_d5_00 goal_d5_00 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_00 goal_d5_00 := by
    have h0 : isConstB dom_d5_00 goal_d5_00 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_00

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_00 : Lower dom_d5_00 roots_d5_00 goal_d5_00 8 := S_d5_00.noCircuit

namespace S_d5_20
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 19), (3, 35), (8, 24), (8, 40), (9, 25), (9, 41), (10, 26), (10, 42), (11, 27), (11, 43), (16, 24), (17, 19), (17, 25), (17, 49), (18, 19), (18, 26), (18, 50), (32, 33), (32, 34), (32, 40), (48, 49), (48, 50), (48, 56)]
def r1sG : List Nat := [1, 2, 3, 3, 8, 8, 9, 9, 10, 10, 11, 11, 16, 17, 17, 17, 18, 18, 18, 32, 32, 32, 48, 48, 48]
def r2sG : List Nat := [33, 34, 19, 35, 24, 40, 25, 41, 26, 42, 27, 43, 24, 19, 25, 49, 19, 26, 50, 33, 34, 40, 49, 50, 56]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_20.map (· &&& dom_d5_20)
def goalM : Nat := goal_d5_20 &&& dom_d5_20
def NN : Nat → Nat
  | 2 => 2
  | 3 => 12
  | 4 => 35
  | 5 => 25
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5ce4d1db38072908
  | 3, 0 => (((((((((((0xbed791db95d3de26 : Nat) <<< 64) + 0x4642b05945d065bc) <<< 64) + 0x31a402be2e1ece32) <<< 64) + 0x2b00a8cf24f133f4) <<< 64) + 0x2449ac9822c4e300) <<< 64) + 0xffadbf40889ff06)
  | 4, 0 => (((((((((((((((((((((((((((((((((((0xfafdea40 : Nat) <<< 64) + 0xe59d79d9d41309ed) <<< 64) + 0xce9e3703c7fadd14) <<< 64) + 0xc143e0ddbb13e50a) <<< 64) + 0xad9a1db2a7f18eb1) <<< 64) + 0xa3624d809e1eb681) <<< 64) + 0x9cfc68df98d27b5a) <<< 64) + 0x88cd5ded85df1a52) <<< 64) + 0x854ad155831876bf) <<< 64) + 0x816aedd87d53970c) <<< 64) + 0x711bc6636b355cc4) <<< 64) + 0x6489e18362f5d4b9) <<< 64) + 0x5967a1105383c53a) <<< 64) + 0x4212985a3c633f98) <<< 64) + 0x36f7fed6353575ff) <<< 64) + 0x2e1ece321bd84148) <<< 64) + 0x11c15d0f09d7f54c) <<< 64) + 0x6bc672d01d48a0c)
  | 5, 0 => (((((((((((((((((((((((((0xf8c67891 : Nat) <<< 64) + 0xf1c105adcd6fa872) <<< 64) + 0xbb13e50ab3bded50) <<< 64) + 0xb29d7dd0af90be20) <<< 64) + 0xa3624d809c649941) <<< 64) + 0x93c254488b49e53a) <<< 64) + 0x86198368850f908b) <<< 64) + 0x711bc66369b3a9eb) <<< 64) + 0x55cefda24cd4ed7d) <<< 64) + 0x46feb097436a2ef7) <<< 64) + 0x42d5642a3b84de37) <<< 64) + 0x32c598fc1d512af8) <<< 64) + 0x1912966f10ccfbc5)
  | 6, 0 => 0xa3624d80
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xf0c00000f0c0000 : Nat) <<< 64) + 0xf0a0f0a0f0a0f0a) <<< 64) + 0xf0a0f0a0f0a0000) <<< 64) + 0xf0a0f0a0f080f08) <<< 64) + 0xf0a0f0a0a0a0a0a) <<< 64) + 0xf0a0a0a0f0a0a0a) <<< 64) + 0xf0a00000f0a0000) <<< 64) + 0xf080f080f080f08) <<< 64) + 0xf000f000f000f00) <<< 64) + 0xf000f000f000000) <<< 64) + 0xf000f0000000000) <<< 64) + 0xf0000000f000000) <<< 64) + 0xe0e0e0e0e0e0e0e) <<< 64) + 0xe0e0e0e0a0a0a0a) <<< 64) + 0xe0c0e0c0e0c0e0c) <<< 64) + 0xe0a0e0a0e0a0e0a) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0000) <<< 64) + 0xc0c00000c0c0000) <<< 64) + 0xc000c000c000c00) <<< 64) + 0xa0a0a0a0a0a0a0a) <<< 64) + 0xa0a0a0a0a0a0000) <<< 64) + 0xa0a0a0a08080808) <<< 64) + 0xa0a0a0a00000000) <<< 64) + 0xa000a000a000a00) <<< 64) + 0x808080808080808) <<< 64) + 0x303030303030303) <<< 64) + 0xf000f000f000f) <<< 64) + 0xa000a000a000a) <<< 64) + 0xf0f00000f0f) <<< 64) + 0xf0f0f0f) <<< 64) + 0xf0f0000)
  | 0, 1 => (((((((((((((((((((((((((((((((((0xf0f0f0f0f0f0000 : Nat) <<< 64) + 0xf0f0f0f0f000f00) <<< 64) + 0xf0f0f0f0f000000) <<< 64) + 0xf0f0f0f0c0c0c0c) <<< 64) + 0xf0f0f0f0a0a0a0a) <<< 64) + 0xf0f0f0f00000000) <<< 64) + 0xf0f0f000f0f0f00) <<< 64) + 0xf0f0f000f0f0000) <<< 64) + 0xf0f0c0c0f0f0c0c) <<< 64) + 0xf0f0a0a0f0f0a0a) <<< 64) + 0xf0f0a0a0f0f0000) <<< 64) + 0xf0f00000f0f0000) <<< 64) + 0xf0f000000000000) <<< 64) + 0xf0c0f0c0f0c0f0c) <<< 64) + 0xf0c0f0c0f0c0000) <<< 64) + 0xf0c0f0c0f000f00) <<< 64) + 0xf0c0c0c0f0c0c0c)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2b89e32f74f3
  | 3, 0, 0 => (((((((((((0xadf7 : Nat) <<< 64) + 0x8f4add5cf4ae58da) <<< 64) + 0x4c2b8de4ba58cb4a) <<< 64) + 0xe58de4c2f8cb4ad6) <<< 64) + 0x38b4ae37994ae570) <<< 64) + 0xf4ae56134ae58d04)
  | 4, 0, 0 => (((((((((((((((((((((((((((((((((((0x2e9573cb530bd73c : Nat) <<< 64) + 0xb52b7995cf530ad7) <<< 64) + 0x3cb52b9573c952b9) <<< 64) + 0x605cb52b9573cb52) <<< 64) + 0xb9613cb530ad73ca) <<< 64) + 0x52b963797530ae35) <<< 64) + 0xcb52b95b5cf52b95) <<< 64) + 0x73ca52b9573c352b) <<< 64) + 0x95e3c752b95744b5) <<< 64) + 0x2b9635cb530ad63c) <<< 64) + 0xb52c9573c852b997) <<< 64) + 0x3cb52fae578f52b9) <<< 64) + 0x563cb52b95e50f53) <<< 64) + 0x9173cb52b9574c6) <<< 64) + 0x52ba1734b500ae58) <<< 64) + 0xde42b9583cb52ba9) <<< 64) + 0x43cb52b96378f52b) <<< 64) + 0x95748f52b7d73cb5)
  | 4, 0, 1 => (((0x2b5cf2c052f : Nat) <<< 64) + 0x9553cb52ba573cb5)
  | 5, 0, 0 => (((((((((((((((((((((((((((((((0xaea9573cb6 : Nat) <<< 64) + 0xae55cf2c26ae7957) <<< 64) + 0x3cb6030ad73cb5b6) <<< 64) + 0xb9573cb602b94f2c) <<< 64) + 0x4502b9572c5502b9) <<< 64) + 0x573cb5beb9573cb6) <<< 64) + 0x2b5cf2c25ae55cf) <<< 64) + 0x2c56ae55d33cb6ae) <<< 64) + 0x55d43cb602b9635c) <<< 64) + 0xb50255cf2c15ae55) <<< 64) + 0xcf2c16ae58d73cb6) <<< 64) + 0xae55cf2c86ae55d5) <<< 64) + 0x3cb6ae55cf2c66ae) <<< 64) + 0x55cf30b6ae55cf34) <<< 64) + 0xb6ae55cf2c46c2b9) <<< 64) + 0x573cb6ae59173cb6)
  | 6, 0, 0 => 0x2b9573cb5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 24
  | 3 => 28
  | 4 => 36
  | 5 => 40
  | 6 => 36
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x70000 : Nat) <<< 64) + 0xeffd) <<< 64) + 0xe000) <<< 64) + 0xffc) <<< 64) + 0xeccd) <<< 64) + 0xeccd) <<< 64) + 0xe000) <<< 64) + 0xffc) <<< 64) + 0xff0) <<< 64) <<< 64) <<< 64) <<< 64) + 0x7efcf) <<< 64) + 0xeccd) <<< 64) + 0x70fce) <<< 64) + 0xefcd) <<< 64) + 0x70f0e) <<< 64) + 0x70000) <<< 64) + 0x70000) <<< 64) + 0xf00) <<< 64) + 0xeccd) <<< 64) + 0xe000) <<< 64) + 0xc0c) <<< 64) <<< 64) + 0xcc0) <<< 64) + 0xc0c) <<< 64) + 0x1f8f0f1) <<< 64) + 0x1fff00f) <<< 64) + 0xe00d) <<< 64) + 0x380fff) <<< 64) + 0x7ffff) <<< 64) + 0x7f000)
  | 0, 1 => (((((((((((((((((((((((((((((((((0x1fff000 : Nat) <<< 64) + 0x1f80ff0) <<< 64) + 0x1f80000) <<< 64) + 0x1ff0f0e) <<< 64) + 0x1f8eccd) <<< 64) + 0x1f80000) <<< 64) + 0x1c7fff0) <<< 64) + 0x1c7f000) <<< 64) + 0x1c7ff0e) <<< 64) + 0x1c7fccd) <<< 64) + 0x1c7f000) <<< 64) + 0x1c7f000) <<< 64) + 0x1c00000) <<< 64) + 0x70ffe) <<< 64) + 0x70000) <<< 64) + 0xff0) <<< 64) + 0x70f0e)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x1877554 : Nat) <<< 64) + 0x16bfffd) <<< 64) + 0x16bfffd) <<< 64) + 0x16bfffd) <<< 64) + 0x169eeed) <<< 64) + 0x14bfddd) <<< 64) + 0x143f554) <<< 64) + 0x1237ffc) <<< 64) + 0x1225ff0) <<< 64) + 0x1225ff0) <<< 64) + 0x1200aa0) <<< 64) + 0x1025550) <<< 64) + 0xdfefcf) <<< 64) + 0xddeecf) <<< 64) + 0x976fce) <<< 64) + 0x4befcd) <<< 64) + 0x972f0e) <<< 64) + 0x972f0e) <<< 64) + 0x872504) <<< 64) + 0x20f00) <<< 64) + 0x49eccd) <<< 64) + 0x49eccd) <<< 64) + 0x49ac8d) <<< 64) + 0x488889) <<< 64) + 0x4cc0) <<< 64) + 0x12c0c) <<< 64) + 0x168d0f1) <<< 64) + 0xdda00f) <<< 64) + 0x49a00d) <<< 64) + 0x380aab) <<< 64) + 0x37554) <<< 64) + 0x37554)
  | 0, 1 => (((((((((((((((((((((((((((((((((0x1ffffff : Nat) <<< 64) + 0x1fedffb) <<< 64) + 0x1fedffb) <<< 64) + 0x1ffafaf) <<< 64) + 0x1fdeeef) <<< 64) + 0x1fc8aab) <<< 64) + 0x1e7fff4) <<< 64) + 0x1e7fff4) <<< 64) + 0x1d7ff5e) <<< 64) + 0x1cffddd) <<< 64) + 0x1cffddd) <<< 64) + 0x1c7f554) <<< 64) + 0x1c48000) <<< 64) + 0x1b77ffe) <<< 64) + 0x1b77ffe) <<< 64) + 0x1b65ffa) <<< 64) + 0x1977f5e)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 6 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 64, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 64 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 6 0 < 64 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_20 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_20 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_20 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_20 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0x2222222222222222 : Nat) <<< 64) + 0x2222222222222222) <<< 64) + 0x2222222222222222) <<< 64) + 0x2222222222222222), 1)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_20 == dom_d5_20) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_20 goalM u ys) : RunD dom_d5_20 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_20 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 35 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 25 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_20 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d5_20 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_20 roots_d5_20 goal_d5_20 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_20 goal_d5_20 := by
    have h0 : isConstB dom_d5_20 goal_d5_20 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_20

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_20 : Lower dom_d5_20 roots_d5_20 goal_d5_20 7 := S_d5_20.noCircuit

namespace S_d5_10
def pairsG : List (Nat × Nat) := [(1, 33), (4, 12), (4, 36), (5, 13), (5, 37), (8, 12), (8, 24), (8, 40), (9, 13), (9, 25), (9, 41), (16, 24), (17, 25), (17, 49), (20, 28), (20, 52), (21, 29), (21, 53), (32, 33), (32, 36), (32, 40), (48, 49), (48, 52), (48, 56)]
def r1sG : List Nat := [1, 4, 4, 5, 5, 8, 8, 8, 9, 9, 9, 16, 17, 17, 20, 20, 21, 21, 32, 32, 32, 48, 48, 48]
def r2sG : List Nat := [33, 12, 36, 13, 37, 12, 24, 40, 13, 25, 41, 24, 25, 49, 28, 52, 29, 53, 33, 36, 40, 49, 52, 56]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_10.map (· &&& dom_d5_10)
def goalM : Nat := goal_d5_10 &&& dom_d5_10
def NN : Nat → Nat
  | 3 => 3
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => (((0x51b00822 : Nat) <<< 64) + 0x2dfe032d25b15efe)
  | 4, 0 => (((0xeb72542e8a49c367 : Nat) <<< 64) + 0x20422ef71322459a)
  | 5, 0 => 0xeb72542e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((0x3333333300000000 : Nat) <<< 64) + 0x3333303033333030) <<< 64) + 0x3333000033330000) <<< 64) + 0x3322332233223322) <<< 64) + 0x3322332233003300) <<< 64) + 0x3300330033003300) <<< 64) + 0x3300000033000000) <<< 64) + 0x3232323232323232) <<< 64) + 0x3232323230303030) <<< 64) + 0x3030303030303030) <<< 64) + 0x2222222222222222)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa8614a9534a8524
  | 4, 0, 0 => (((0xa85105a8 : Nat) <<< 64) + 0x7515a85315a54105)
  | 5, 0, 0 => 0xa85105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => ((((((((((((((((((((0xfc0000 : Nat) <<< 64) + 0xe3f81e) <<< 64) + 0xe3f800) <<< 64) + 0x337f9) <<< 64) + 0x7e0) <<< 64) + 0x7e0) <<< 64) <<< 64) + 0x3f71f) <<< 64) + 0x3c01e) <<< 64) + 0x3c01e) <<< 64) + 0x33719)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((0xfea495 : Nat) <<< 64) + 0xebfb7e) <<< 64) + 0xe3fa40) <<< 64) + 0xb77ffb) <<< 64) + 0xb77ffb) <<< 64) + 0x915fea) <<< 64) + 0x815a40) <<< 64) + 0x6ff73f) <<< 64) + 0x6fe53f) <<< 64) + 0x4bc13e) <<< 64) + 0x273719)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_10 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_10 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_10 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0xaaaa0000aaaa : Nat) <<< 64) + 0xaaaa0000aaaa) <<< 64) + 0xaaaa0000aaaa) <<< 64) + 0xaaaa0000aaaa), 15), ((((((((0xff00ff00 : Nat) <<< 64) + 0xff00ff00) <<< 64) + 0xff00ff00) <<< 64) + 0xff00ff00), 24)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_10 == dom_d5_10) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_10 goalM u ys) : RunD dom_d5_10 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_10 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_10 roots_d5_10 goal_d5_10 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_10 goal_d5_10 := by
    have h0 : isConstB dom_d5_10 goal_d5_10 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_10

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_10 : Lower dom_d5_10 roots_d5_10 goal_d5_10 6 := S_d5_10.noCircuit

namespace S_d5_11
def pairsG : List (Nat × Nat) := [(2, 34), (3, 19), (3, 35), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (18, 19), (18, 22), (18, 26), (18, 50)]
def r1sG : List Nat := [2, 3, 3, 6, 6, 6, 7, 7, 7, 10, 10, 10, 11, 11, 11, 18, 18, 18, 18]
def r2sG : List Nat := [34, 19, 35, 14, 22, 38, 15, 23, 39, 14, 26, 42, 15, 27, 43, 19, 22, 26, 50]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_11.map (· &&& dom_d5_11)
def goalM : Nat := goal_d5_11 &&& dom_d5_11
def NN : Nat → Nat
  | 3 => 5
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => (((((0xc558a2ca : Nat) <<< 64) + 0xbf80aceb7effc38a) <<< 64) + 0x7e10b1360eb143dd)
  | 4, 0 => (((((0x9c0b11697455f1ba : Nat) <<< 64) + 0x5b8a28084d463a13) <<< 64) + 0x2fb4dd1e2b49b7cc)
  | 5, 0 => 0x4d463a13
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((0xcccccccccccc0000 : Nat) <<< 64) + 0xcccccccccc00cc00) <<< 64) + 0xccccccccc0c0c0c0) <<< 64) + 0xcccccccc88888888) <<< 64) + 0xcccccccc88880000) <<< 64) + 0xcccccccc00000000) <<< 64) + 0xcccc0000cccc0000) <<< 64) + 0xcc88cc88cc88cc88) <<< 64) + 0xcc88cc00cc88cc00) <<< 64) + 0xcc00cc00cc00cc00) <<< 64) + 0xc0c0c0c0c0c0c0c0) <<< 64) + 0x8888888888888888) <<< 64) + 0x8888000088880000)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => (((0xba614c932 : Nat) <<< 64) + 0x4ca3147642486324)
  | 4, 0, 0 => (((((0x9763 : Nat) <<< 64) + 0x25c73215a7631576) <<< 64) + 0x3215765325763205)
  | 5, 0, 0 => 0x763215
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => ((((((((((((((((((((((0x78000 : Nat) <<< 64) + 0x7e00) <<< 64) + 0x1f8) <<< 64) + 0x71c6) <<< 64) <<< 64) <<< 64) + 0x78000) <<< 64) + 0x7fc6) <<< 64) + 0x7e00) <<< 64) + 0x7e00) <<< 64) + 0x1f8) <<< 64) + 0x71c6) <<< 64)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((0x7edb7 : Nat) <<< 64) + 0x67f6d) <<< 64) + 0x55bfd) <<< 64) + 0x4f9e7) <<< 64) + 0x4e9a7) <<< 64) + 0x44925) <<< 64) + 0x7a492) <<< 64) + 0x2ffce) <<< 64) + 0x2feca) <<< 64) + 0x27e48) <<< 64) + 0x113f8) <<< 64) + 0xf1c6) <<< 64) + 0xa082)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_11 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_11 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0xf000f000f000f0 : Nat) <<< 64) + 0xf000f000f000f0) <<< 64) + 0xf000f000f000f0) <<< 64) + 0xf000f000f000f0), 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_11 == dom_d5_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_11 goalM u ys) : RunD dom_d5_11 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_11 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_11 roots_d5_11 goal_d5_11 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_11 goal_d5_11 := by
    have h0 : isConstB dom_d5_11 goal_d5_11 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_11

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_11 : Lower dom_d5_11 roots_d5_11 goal_d5_11 6 := S_d5_11.noCircuit

namespace S_d5_30
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 19), (3, 35), (4, 36), (5, 37), (6, 22), (6, 38), (7, 23), (7, 39), (17, 19), (17, 49), (18, 19), (18, 22), (18, 50), (20, 22), (20, 52), (21, 23), (21, 53), (32, 33), (32, 34), (32, 36), (48, 49), (48, 50), (48, 52)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 5, 6, 6, 7, 7, 17, 17, 18, 18, 18, 20, 20, 21, 21, 32, 32, 32, 48, 48, 48]
def r2sG : List Nat := [33, 34, 19, 35, 36, 37, 22, 38, 23, 39, 19, 49, 19, 22, 50, 22, 52, 23, 53, 33, 34, 36, 49, 50, 52]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_30.map (· &&& dom_d5_30)
def goalM : Nat := goal_d5_30 &&& dom_d5_30
def NN : Nat → Nat
  | 2 => 2
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd14124370cbd741b
  | 3, 0 => (((((0xe2f49e18 : Nat) <<< 64) + 0xd2b4f6f96370dc35) <<< 64) + 0x62cbe2454476f713)
  | 4, 0 => (((((0xb97f4a5f : Nat) <<< 64) + 0x9b2a5f2d4476f713) <<< 64) + 0x39a8063203495b42)
  | 5, 0 => 0x9b2a5f2d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((0xff00ff00ff0000 : Nat) <<< 64) + 0xff00ff00000000) <<< 64) + 0xff000000ff0000) <<< 64) + 0xfa00fa00fa00fa) <<< 64) + 0xfa00fa00fa0000) <<< 64) + 0xfa000000fa0000) <<< 64) + 0xf000f000f000f0) <<< 64) + 0xcc00cc00cc00cc) <<< 64) + 0xcc00cc00cc0000) <<< 64) + 0xcc000000cc0000) <<< 64) + 0xaa00aa00aa00aa)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x96339723
  | 3, 0, 0 => (((0xa97349753 : Nat) <<< 64) + 0x4942049731498734)
  | 4, 0, 0 => (((0x94310598430509 : Nat) <<< 64) + 0x8734a94305987435)
  | 5, 0, 0 => 0x984305
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((0x1fffc00 : Nat) <<< 64) + 0x1f80000) <<< 64) + 0x1c7fc00) <<< 64) + 0x78ffd) <<< 64) + 0x78c00) <<< 64) + 0x78c00) <<< 64) + 0x783f0) <<< 64) + 0x73ce) <<< 64) + 0x7000) <<< 64) + 0x7000) <<< 64) + 0x60f2d)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((0x1ffffff : Nat) <<< 64) + 0x1fd4abb) <<< 64) + 0x1c7fd44) <<< 64) + 0x16fbffd) <<< 64) + 0x16fbffd) <<< 64) + 0x147bd44) <<< 64) + 0x127a3f0) <<< 64) + 0x92f7ce) <<< 64) + 0x92f7ce) <<< 64) + 0x82f544) <<< 64) + 0x4e1f2d)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_30 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_30 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0xa0a0a0a0a0a0a0a : Nat) <<< 64) + 0xa0a0a0a0a0a0a0a) <<< 64) + 0xa0a0a0a0a0a0a0a) <<< 64) + 0xa0a0a0a0a0a0a0a), 3)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_30 == dom_d5_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_30 goalM u ys) : RunD dom_d5_30 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_30 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_30 roots_d5_30 goal_d5_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_30 goal_d5_30 := by
    have h0 : isConstB dom_d5_30 goal_d5_30 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_30

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_30 : Lower dom_d5_30 roots_d5_30 goal_d5_30 6 := S_d5_30.noCircuit

namespace S_d5_40
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 35), (4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 38), (7, 15), (7, 39), (8, 12), (8, 40), (9, 13), (9, 41), (10, 14), (10, 42), (11, 15), (11, 43), (32, 33), (32, 34), (32, 36), (32, 40)]
def r1sG : List Nat := [1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 32, 32, 32, 32]
def r2sG : List Nat := [33, 34, 35, 12, 36, 13, 37, 14, 38, 15, 39, 12, 40, 13, 41, 14, 42, 15, 43, 33, 34, 36, 40]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_40.map (· &&& dom_d5_40)
def goalM : Nat := goal_d5_40 &&& dom_d5_40
def NN : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9f1818d9
  | 3, 0 => (((((0xbb5131d9 : Nat) <<< 64) + 0x7bf8409468954d7a) <<< 64) + 0x126732280673b5ff)
  | 4, 0 => (((((0xbb5131d9 : Nat) <<< 64) + 0x858d7c9f6e1c3875) <<< 64) + 0x1ec78c12174c5920)
  | 5, 0 => 0x858d7c9f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((0xffff00000000 : Nat) <<< 64) + 0xffee0000ffee) <<< 64) + 0xffee0000ff00) <<< 64) + 0xffcc0000ffcc) <<< 64) + 0xffaa0000ff00) <<< 64) + 0xff000000ff00) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xeeee0000eeee) <<< 64) + 0xeeee0000cccc) <<< 64) + 0xeeee00000000) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xaaaa0000aaaa) <<< 64) + 0xaaaa00000000)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xca63
  | 3, 0, 0 => (((0xc7654cb76 : Nat) <<< 64) + 0x4c7634c8624c7644)
  | 4, 0, 0 => (((0xc7654c76215c9 : Nat) <<< 64) + 0x7615c76525c76205)
  | 5, 0, 0 => 0xc76215
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((0x780000 : Nat) <<< 64) + 0x7ffe7) <<< 64) + 0x7f800) <<< 64) + 0x7ff86) <<< 64) + 0x7f800) <<< 64) + 0x7f800) <<< 64) + 0x7f8) <<< 64) + 0x7e7e7) <<< 64) + 0x78786) <<< 64) <<< 64) + 0x78786) <<< 64) + 0x66665) <<< 64)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((0x7d5557 : Nat) <<< 64) + 0x5fffef) <<< 64) + 0x5fffef) <<< 64) + 0x57ffae) <<< 64) + 0x4ffeed) <<< 64) + 0x47faa8) <<< 64) + 0x22aff8) <<< 64) + 0x1fe7e7) <<< 64) + 0x1fc7c7) <<< 64) + 0x1d4547) <<< 64) + 0x178786) <<< 64) + 0xe6665) <<< 64) + 0xc4445)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_40 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_40 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_40 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_40 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0xf000f000f000f0 : Nat) <<< 64) + 0xf000f000f000f0) <<< 64) + 0xf000f000f000f0) <<< 64) + 0xf000f000f000f0), 4)], [((((((((0x2222222222222222 : Nat) <<< 64) + 0x2222222222222222) <<< 64) + 0x2222222222222222) <<< 64) + 0x2222222222222222), 1)], [((((((((0x2222222222222222 : Nat) <<< 64) + 0x2222222222222222) <<< 64) + 0x2222222222222222) <<< 64) + 0x2222222222222222), 1), ((((((((0xf000f000f000f0 : Nat) <<< 64) + 0xf000f000f000f0) <<< 64) + 0xf000f000f000f0) <<< 64) + 0xf000f000f000f0), 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_40 == dom_d5_40) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_40 goalM u ys) : RunD dom_d5_40 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_40 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_40 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_40 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_40 roots_d5_40 goal_d5_40 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_40 goal_d5_40 := by
    have h0 : isConstB dom_d5_40 goal_d5_40 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_40

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_40 : Lower dom_d5_40 roots_d5_40 goal_d5_40 6 := S_d5_40.noCircuit

namespace S_d5_41
def pairsG : List (Nat × Nat) := [(16, 24), (17, 19), (17, 25), (17, 49), (18, 19), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [16, 17, 17, 17, 18, 18, 18, 18, 20, 20, 20, 21, 21, 21, 48, 48, 48, 48]
def r2sG : List Nat := [24, 19, 25, 49, 19, 22, 26, 50, 22, 28, 52, 23, 29, 53, 49, 50, 52, 56]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_41.map (· &&& dom_d5_41)
def goalM : Nat := goal_d5_41 &&& dom_d5_41
def NN : Nat → Nat
  | 2 => 2
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6a602be30dafb826
  | 3, 0 => (((((0xf23f18da : Nat) <<< 64) + 0x9c34f1395a263d4d) <<< 64) + 0x3f847d7c04e34b9d)
  | 4, 0 => (((((0xf23f18da : Nat) <<< 64) + 0x3eb59e0136b810f3) <<< 64) + 0x16c78b7f047a294a)
  | 5, 0 => 0x3eb59e01
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((0xffff0000ff000000 : Nat) <<< 64) + 0xffff000000000000) <<< 64) + 0xfffa0000fffa0000) <<< 64) + 0xfff00000fff00000) <<< 64) + 0xffcc0000ffcc0000) <<< 64) + 0xff000000ff000000) <<< 64) + 0xfafa0000fafa0000) <<< 64) + 0xf0f00000f0f00000) <<< 64) + 0xcccc0000cccc0000) <<< 64) + 0xaaaa0000aaaa0000)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x87539533
  | 3, 0, 0 => (((0x843148741 : Nat) <<< 64) + 0x4952049431486504)
  | 4, 0, 0 => (((0x8431484210586 : Nat) <<< 64) + 0x4105843105854205)
  | 5, 0, 0 => 0x842105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => ((((((((((((((((((0x3c000 : Nat) <<< 64) + 0x3c000) <<< 64) + 0x3f0e) <<< 64) + 0x3f00) <<< 64) + 0xf0) <<< 64) <<< 64) + 0x3f0e) <<< 64) + 0x3f00) <<< 64) + 0xf0) <<< 64) + 0x380e)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((0x3f6cd : Nat) <<< 64) + 0x3e488) <<< 64) + 0x37f7f) <<< 64) + 0x33f65) <<< 64) + 0x29bf7) <<< 64) + 0x21245) <<< 64) + 0x17f3e) <<< 64) + 0x13f20) <<< 64) + 0x89f2) <<< 64) + 0x781e)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_41 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_41 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30)], [((((((((0xa0a0a0a0a0a0a0a : Nat) <<< 64) + 0xa0a0a0a0a0a0a0a) <<< 64) + 0xa0a0a0a0a0a0a0a) <<< 64) + 0xa0a0a0a0a0a0a0a), 3)], [((((((((0xa0a0a0a0a0a0a0a : Nat) <<< 64) + 0xa0a0a0a0a0a0a0a) <<< 64) + 0xa0a0a0a0a0a0a0a) <<< 64) + 0xa0a0a0a0a0a0a0a), 3), ((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_41 == dom_d5_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_41 goalM u ys) : RunD dom_d5_41 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_41 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_41 roots_d5_41 goal_d5_41 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_41 goal_d5_41 := by
    have h0 : isConstB dom_d5_41 goal_d5_41 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_41

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_41 : Lower dom_d5_41 roots_d5_41 goal_d5_41 6 := S_d5_41.noCircuit

namespace S_d5_50
def pairsG : List (Nat × Nat) := [(3, 19), (4, 12), (5, 13), (6, 14), (6, 22), (7, 15), (7, 23), (8, 12), (8, 24), (9, 13), (9, 25), (10, 14), (10, 26), (11, 15), (11, 27), (16, 24), (17, 19), (17, 25), (18, 19), (18, 22), (18, 26), (20, 22), (20, 28), (21, 23), (21, 29)]
def r1sG : List Nat := [3, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 16, 17, 17, 18, 18, 18, 20, 20, 21, 21]
def r2sG : List Nat := [19, 12, 13, 14, 22, 15, 23, 12, 24, 13, 25, 14, 26, 15, 27, 24, 19, 25, 19, 22, 26, 22, 28, 23, 29]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_50.map (· &&& dom_d5_50)
def goalM : Nat := goal_d5_50 &&& dom_d5_50
def NN : Nat → Nat
  | 3 => 3
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => (((0xfe7c9f29 : Nat) <<< 64) + 0x641e11863136032b)
  | 4, 0 => (((((((0xc4db8147 : Nat) <<< 64) + 0xafc9cc979c7ff4e7) <<< 64) + 0x9ae692ef708f8c51) <<< 64) + 0x6ea7c2f513a9f59f)
  | 5, 0 => 0x9ae692ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((0xffff0000 : Nat) <<< 64) + 0xffccffcc) <<< 64) + 0xffcc0000) <<< 64) + 0xffaaffaa) <<< 64) + 0xff00ff00) <<< 64) + 0xfafafafa) <<< 64) + 0xfafaf0f0) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xcccccccc) <<< 64) + 0xcccc0000) <<< 64) + 0xc8c8c8c8) <<< 64) + 0xaaaaaaaa) <<< 64) + 0xaaaa0000) <<< 64) + 0x88888888)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xb9624d9754d9634
  | 4, 0, 0 => (((((0xd98655d965 : Nat) <<< 64) + 0x15d96425d96525d9) <<< 64) + 0x6505dc9625da9655)
  | 5, 0, 0 => 0xd96525
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((0x1ff8000 : Nat) <<< 64) + 0x1c7ff9) <<< 64) + 0x1c0000) <<< 64) + 0x1837fe5) <<< 64) + 0x7f80) <<< 64) + 0x1e3667f) <<< 64) + 0x1e3007e) <<< 64) + 0x1e0007e) <<< 64) + 0x1c7879) <<< 64) + 0x1c0000) <<< 64) + 0x6079) <<< 64) + 0x1836665) <<< 64) + 0x1830000) <<< 64) + 0x6061)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((0x1ffd551 : Nat) <<< 64) + 0x1ffffff) <<< 64) + 0x1ffd551) <<< 64) + 0x1d7ffef) <<< 64) + 0x152ffae) <<< 64) + 0x1ef6eff) <<< 64) + 0x1ef6eff) <<< 64) + 0x1e82afe) <<< 64) + 0xbd7879) <<< 64) + 0xbd5051) <<< 64) + 0xad6879) <<< 64) + 0x1876665) <<< 64) + 0x1874441) <<< 64) + 0x856061)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 4 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 16, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 16 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_50 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_50 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_50 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_50 == dom_d5_50) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_50 goalM u ys) : RunD dom_d5_50 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_50 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_50 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_50 roots_d5_50 goal_d5_50 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_50 goal_d5_50 := by
    have h0 : isConstB dom_d5_50 goal_d5_50 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_50

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_50 : Lower dom_d5_50 roots_d5_50 goal_d5_50 6 := S_d5_50.noCircuit

namespace S_d5_01
def pairsG : List (Nat × Nat) := [(1, 33), (3, 19), (3, 35), (5, 13), (5, 37), (7, 15), (7, 23), (7, 39), (9, 13), (9, 25), (9, 41), (11, 15), (11, 27), (11, 43), (17, 19), (17, 25), (17, 49), (21, 23), (21, 29), (21, 53)]
def r1sG : List Nat := [1, 3, 3, 5, 5, 7, 7, 7, 9, 9, 9, 11, 11, 11, 17, 17, 17, 21, 21, 21]
def r2sG : List Nat := [33, 19, 35, 13, 37, 15, 23, 39, 13, 25, 41, 15, 27, 43, 19, 25, 49, 23, 29, 53]
def mpG : Nat := 0xfffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_01.map (· &&& dom_d5_01)
def goalM : Nat := goal_d5_01 &&& dom_d5_01
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x75385509
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((0xaaaaaaaa00000000 : Nat) <<< 64) + 0xaaaa0000aaaa0000) <<< 64) + 0xaa00aa00aa00aa00) <<< 64) + 0xa0a0a0a0a0a0a0a0) <<< 64) + 0x8888888888888888)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => (((((((0xfc000 : Nat) <<< 64) + 0x3f00) <<< 64) + 0xe00f8) <<< 64) + 0x38e6)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((0x92495 : Nat) <<< 64) + 0xfd242) <<< 64) + 0x4bf28) <<< 64) + 0xe09f8) <<< 64) + 0x278e6)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 3 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 8, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 8 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 3 0 < 8 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | _ => 0
def CH1 : Nat → Nat → Nat
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 3 0 (CN1 s)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 3 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_01 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_01 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_01 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_01 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2), ((((((((0xff000000ff00 : Nat) <<< 64) + 0xff000000ff00) <<< 64) + 0xff000000ff00) <<< 64) + 0xff000000ff00), 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_01 == dom_d5_01) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_01 goalM u ys) : RunD dom_d5_01 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_01 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_d5_01 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d5_01 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_d5_01 roots_d5_01 goal_d5_01 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_01 goal_d5_01 := by
    have h0 : isConstB dom_d5_01 goal_d5_01 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_d5_01

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_01 : Lower dom_d5_01 roots_d5_01 goal_d5_01 5 := S_d5_01.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 33), (2, 34), (3, 19), (3, 35), (4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 22), (6, 38), (7, 15), (7, 23), (7, 39), (8, 12), (8, 24), (8, 40), (9, 13), (9, 25), (9, 41), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (16, 24), (17, 19), (17, 25), (17, 49), (18, 19), (18, 22), (18, 26), (18, 50), (20, 22), (20, 28), (20, 52), (21, 23), (21, 29), (21, 53), (32, 33), (32, 34), (32, 36), (32, 40), (48, 49), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 16, 17, 17, 17, 18, 18, 18, 18, 20, 20, 20, 21, 21, 21, 32, 32, 32, 32, 48, 48, 48, 48]
def r2sG : List Nat := [33, 34, 19, 35, 12, 36, 13, 37, 14, 22, 38, 15, 23, 39, 12, 24, 40, 13, 25, 41, 14, 26, 42, 15, 27, 43, 24, 19, 25, 49, 19, 22, 26, 50, 22, 28, 52, 23, 29, 53, 33, 34, 36, 40, 49, 50, 52, 56]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [23167861137683, 19838572825624, 52867056670244, 19821459868694, 23137107512344, 52823922445352, 23137292391948, 52854222231074, 52824106996513, 52824157263912, 12124996245004, 23167861269014, 52806977393442, 52867056669473, 52824106997800, 52806809619492, 12124996900364, 12124996900876]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 74
  | 6 => 383
  | 7 => 253
  | 8 => 29
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xeb61f4fe45307b8d
  | 4, 0 => (((((((((((((((((((((0xeb89edfc : Nat) <<< 64) + 0xe97b6af3c4829fd1) <<< 64) + 0xbae41575ac3b2679) <<< 64) + 0xa9f581c49547312c) <<< 64) + 0x91bb676d8face464) <<< 64) + 0x82dfbf0178d998f8) <<< 64) + 0x742305ec5b40009f) <<< 64) + 0x5995706b586fac1e) <<< 64) + 0x4a62f0a830cf484c) <<< 64) + 0x1be16acb1906a882) <<< 64) + 0x13978a3002e3551d)
  | 5, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xf7692517f6f36197 : Nat) <<< 64) + 0xf3752a30f21ea739) <<< 64) + 0xeceac982ebdd995c) <<< 64) + 0xeb96aef2ea534a88) <<< 64) + 0xe9774a2ce130bd0c) <<< 64) + 0xdb2db0d8d8e80c23) <<< 64) + 0xd5e3c41dd5c8e7b2) <<< 64) + 0xcd483762ccda1c1b) <<< 64) + 0xc7f1afadc0ce2125) <<< 64) + 0xbd5197e8bc04b976) <<< 64) + 0xae2993bcaa837c40) <<< 64) + 0xa7cc2357a332a496) <<< 64) + 0xa2a3873fa1d42a2b) <<< 64) + 0xa0518f679d9a9e88) <<< 64) + 0x9baa687b958c00ed) <<< 64) + 0x9570d882949a8b44) <<< 64) + 0x9322ecbb8887faca) <<< 64) + 0x87a62f5180ff2433) <<< 64) + 0x7e2583f378d99329) <<< 64) + 0x785442d16f9e272c) <<< 64) + 0x6db4eaa56cfacce2) <<< 64) + 0x6adc124068cd8f37) <<< 64) + 0x6701162065de1879) <<< 64) + 0x626018cd5f434060) <<< 64) + 0x5c1dbceb57f0b6ed) <<< 64) + 0x56f778614d2c3e66) <<< 64) + 0x4ad3f52a47f932e1) <<< 64) + 0x46a6241d468308d8) <<< 64) + 0x4608afde43af906e) <<< 64) + 0x428a148f40870652) <<< 64) + 0x401ab7a33e834f6a) <<< 64) + 0x37eabe3f37637335) <<< 64) + 0x375fc0e224f91264) <<< 64) + 0x1e08421a1a7c785b) <<< 64) + 0x186df552149e2160) <<< 64) + 0x106f12770de5cf78) <<< 64) + 0x94b83ef079db84b)
  | 6, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x53eb9cc353af3f48 : Nat) <<< 64) + 0x5345d5be52dc0ebd) <<< 64) + 0x515fcb5c50b9c395) <<< 64) + 0x4e35c56f4e2d5721) <<< 64) + 0x4d7d7aa64d0d13a2) <<< 64) + 0x4b2df5224b066121) <<< 64) + 0x4a402c5f4a3c3c7e) <<< 64) + 0x49844c00473da9b1) <<< 64) + 0x46997c984659ec1e) <<< 64) + 0x458170b74526ec06) <<< 64) + 0x43d5e31043b1c32f) <<< 64) + 0x43ad046d43a868f0) <<< 64) + 0x431c9dd742666192) <<< 64) + 0x4260bd784149fa27) <<< 64) + 0x407aea463eeb0790) <<< 64) + 0x3d2bb2873cd859d7) <<< 64) + 0x3cb254883c8ce909) <<< 64) + 0x3b258ffb3b0fcb10) <<< 64) + 0x3a0559ac39f61ac1) <<< 64) + 0x39ee364338a51bf9) <<< 64) + 0x37d1eb6e369042aa) <<< 64) + 0x35dc846c34e81f82) <<< 64) + 0x3490d58c345f412a) <<< 64) + 0x345c058a343141ef) <<< 64) + 0x33448d2e32735757) <<< 64) + 0x320fb6843141ba72) <<< 64) + 0x30e48b032fffb314) <<< 64) + 0x2e7a28b12dfa0f50) <<< 64) + 0x2de3fa0d2d70ada4) <<< 64) + 0x2cb27d9b2c55d8c2) <<< 64) + 0x2b9dfc082b642a2e) <<< 64) + 0x2b2c7ba42a633151) <<< 64) + 0x29bb309228adf1f9) <<< 64) + 0x2843312127b90173) <<< 64) + 0x27373c1b26c6c47b) <<< 64) + 0x265baf7625aeb344) <<< 64) + 0x2522080723d1d707) <<< 64) + 0x2348641422d72b3f) <<< 64) + 0x222a1859213b6b5e) <<< 64) + 0x209572eb20683ad3) <<< 64) + 0x20416a261fa3b3ab) <<< 64) + 0x1f69707d1f3d1d5b) <<< 64) + 0x1e73dd091dd107f5) <<< 64) + 0x1d4337341c38e2b1) <<< 64) + 0x1b7d4b8f1b09a6bc) <<< 64) + 0x1ad023bb1a893951) <<< 64) + 0x199019ae1869d48b) <<< 64) + 0x179ec46d16379723) <<< 64) + 0x152dc3ac13f19a9a) <<< 64) + 0x13e618341310a123) <<< 64) + 0x125ae396120d7f02) <<< 64) + 0x11b1861211938ff5) <<< 64) + 0x118b4b6a116b2889) <<< 64) + 0x10729e850e34ca0e) <<< 64) + 0xd390dd20b4ba635) <<< 64) + 0xadc88b608a5e67e) <<< 64) + 0x83a22d207296b30) <<< 64) + 0x71108600690e2cc) <<< 64) + 0x622218f05c66b2b) <<< 64) + 0x573dc1104d64e7c) <<< 64) + 0x4bb721104acb7d8) <<< 64) + 0x3b1cd250304d0f3) <<< 64) + 0x2c7152e02c6e4a6) <<< 64) + 0x1d978a70191f5aa)
  | 6, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xa46f0692a440814f : Nat) <<< 64) + 0xa3d78641a384905d) <<< 64) + 0xa3151537a2ef56c0) <<< 64) + 0xa2dac15ba1de4b2a) <<< 64) + 0xa0ed9467a02df869) <<< 64) + 0x9fde2b4d9f8b61b7) <<< 64) + 0x9ef6281a9ea2023b) <<< 64) + 0x9e9c23ef9e90b18b) <<< 64) + 0x9dc986d49d92c980) <<< 64) + 0x9d8a3e5f9d5a665e) <<< 64) + 0x9c3bb30b9bb732d3) <<< 64) + 0x9a0975a399e5e13c) <<< 64) + 0x99ce9c9f98ffa22c) <<< 64) + 0x97c0199696a5f84c) <<< 64) + 0x967bdd3d963b1c09) <<< 64) + 0x95f3a07f95cad87a) <<< 64) + 0x9506738693cce5ed) <<< 64) + 0x93781b599346fc48) <<< 64) + 0x9320a05492c252b4) <<< 64) + 0x92b9f076921246c9) <<< 64) + 0x9152a32c8e86e5e9) <<< 64) + 0x8e1918238cee5ccc) <<< 64) + 0x8ce97b868ca41ba7) <<< 64) + 0x8c89e0488c6dd5a6) <<< 64) + 0x8a04997f89b0a745) <<< 64) + 0x89365e00893168f4) <<< 64) + 0x88e1fac2874715e8) <<< 64) + 0x86fd584e86e3414c) <<< 64) + 0x8698f3ae86208dc4) <<< 64) + 0x85ea02c084d407fe) <<< 64) + 0x84152ebf829fc508) <<< 64) + 0x81e417f581ad11fe) <<< 64) + 0x81318fbc80079964) <<< 64) + 0x7fd9c9c67fc04c11) <<< 64) + 0x7f32f2737e70c4bd) <<< 64) + 0x7db3e3587d80aa56) <<< 64) + 0x7adfb8277a560db2) <<< 64) + 0x79ec62437978f991) <<< 64) + 0x7901658478546952) <<< 64) + 0x780f63eb7598ae7c) <<< 64) + 0x73c1260c733b28f9) <<< 64) + 0x72a21acd720f268b) <<< 64) + 0x7194edee717fbcf9) <<< 64) + 0x7130daca6f7990b1) <<< 64) + 0x6f0d42026f027227) <<< 64) + 0x6e91dccf6dc10dc7) <<< 64) + 0x6d75d9c96c2e2e51) <<< 64) + 0x6b8ed05f6ab664cd) <<< 64) + 0x69f99c2f69c7df21) <<< 64) + 0x68fa307268f7510c) <<< 64) + 0x6795a1b966dd489e) <<< 64) + 0x668bce4266524b41) <<< 64) + 0x642a458a62d6aace) <<< 64) + 0x62d60da7625d5b45) <<< 64) + 0x61be620160edfc9b) <<< 64) + 0x60e9590160d47a7b) <<< 64) + 0x609c73ed6082e150) <<< 64) + 0x5eca2c4c5e0f3b04) <<< 64) + 0x5e032d335dcb11ec) <<< 64) + 0x5b9e8e705b39ccbd) <<< 64) + 0x5adfd8e05a849a3c) <<< 64) + 0x595ce32e58f1f2ac) <<< 64) + 0x584fb64f5835d5d6) <<< 64) + 0x556b6ce154251fc4)
  | 6, 2 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xffb216d1 : Nat) <<< 64) + 0xfca9893cfc3ac1c1) <<< 64) + 0xfbe88c0dfbe1426b) <<< 64) + 0xfbcca67afb376cdd) <<< 64) + 0xfb212ee1fb094207) <<< 64) + 0xf92a281ef826416a) <<< 64) + 0xf7ef5d67f764ba90) <<< 64) + 0xf6e43a0cf6ca847f) <<< 64) + 0xf673f94df566cc6e) <<< 64) + 0xf4f3bcaff4840138) <<< 64) + 0xf413de55f147b849) <<< 64) + 0xf13c35e3f102b2e2) <<< 64) + 0xf05253dcefc0ab84) <<< 64) + 0xef5662b1ee5ce8e1) <<< 64) + 0xec442247ebd64d6a) <<< 64) + 0xeabd2607ea5a5ce6) <<< 64) + 0xea2429c1e94bae5a) <<< 64) + 0xe8a7a9d6e8a29389) <<< 64) + 0xe804514ee7faada4) <<< 64) + 0xe75fa39ee69091bb) <<< 64) + 0xe61fd690e5904081) <<< 64) + 0xe52af083e4b0b19a) <<< 64) + 0xe454bfd0e3495efb) <<< 64) + 0xe2e16d4be29b55b4) <<< 64) + 0xe21d52bae1b9870a) <<< 64) + 0xe1b56adddd1c1e1b) <<< 64) + 0xdc74a127dbddd64e) <<< 64) + 0xd9f5281bd976069f) <<< 64) + 0xd84faf81d7bd7b43) <<< 64) + 0xd78ba198d75b60ce) <<< 64) + 0xd6321294d56b6dae) <<< 64) + 0xd53727e1d2bc86b3) <<< 64) + 0xd262e094d1ff35a1) <<< 64) + 0xd1c10faed12c20f9) <<< 64) + 0xd0c6b48ad090fd09) <<< 64) + 0xd042b83fcfdd60c8) <<< 64) + 0xcf70eb56cf4419c6) <<< 64) + 0xcf0a303dceec7de2) <<< 64) + 0xce44e8e8cd856e35) <<< 64) + 0xcd16c933cb3f520c) <<< 64) + 0xca9d8126ca9cf2da) <<< 64) + 0xca861d32ca4bba42) <<< 64) + 0xc9ab9c26c99ded3a) <<< 64) + 0xc96d6e81c94a9c81) <<< 64) + 0xc8fed7a7c82ba71c) <<< 64) + 0xc7f95409c687a89d) <<< 64) + 0xc5bf94afc4b5c14d) <<< 64) + 0xc4002563c3e94016) <<< 64) + 0xc31f8ef1c2cd1305) <<< 64) + 0xc2880d9ec215771a) <<< 64) + 0xbf05e5d2bee5955c) <<< 64) + 0xbee1a990bed3e45f) <<< 64) + 0xbba9847db80a1352) <<< 64) + 0xb7b055d7b7159b3d) <<< 64) + 0xb65fd8b5b57bc3b5) <<< 64) + 0xb34ead42b31c6c97) <<< 64) + 0xb2aaad11b20ca5e4) <<< 64) + 0xb027b742af33c299) <<< 64) + 0xa9ab9dfea942d5ff) <<< 64) + 0xa901d9b2a87cc658) <<< 64) + 0xa7f39ed5a7cc1d88) <<< 64) + 0xa746cd30a7092a8e) <<< 64) + 0xa69152d1a549a759) <<< 64) + 0xa4ddb8fea47152a1)
  | 7, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x78a5c906788dbc9f : Nat) <<< 64) + 0x76adddc6767c2f34) <<< 64) + 0x759c439974f2ab80) <<< 64) + 0x7306656c72f7503f) <<< 64) + 0x72c86d6f72a44d8e) <<< 64) + 0x729f8ecc7103b701) <<< 64) + 0x7090557e706c3da3) <<< 64) + 0x702a97d76fc7a49f) <<< 64) + 0x6f542c6c6ceddd3c) <<< 64) + 0x6c78b7f76c65a195) <<< 64) + 0x6bdcb5206ba4dee7) <<< 64) + 0x6b12d45a6abb9fd4) <<< 64) + 0x69b1cc5d68e91b7e) <<< 64) + 0x67567592672b30e6) <<< 64) + 0x65b89db76286423a) <<< 64) + 0x61b8ecfc618a1b5b) <<< 64) + 0x613ba63560e8bbeb) <<< 64) + 0x6077ec715f29325e) <<< 64) + 0x5ef321ef5d93350c) <<< 64) + 0x5d8c58b05d3c0a79) <<< 64) + 0x5cd6846c5a668cd3) <<< 64) + 0x5a1817ad5a0a32ca) <<< 64) + 0x599a0666597c2841) <<< 64) + 0x58f51fa057ed2cf0) <<< 64) + 0x57cba6d5574b1ddf) <<< 64) + 0x57336f71566bd3d9) <<< 64) + 0x5568280a5351ef39) <<< 64) + 0x52f2614852b37589) <<< 64) + 0x4fe6930a4fc1804b) <<< 64) + 0x4e963e0a4e113df3) <<< 64) + 0x4cd792794caa4a1b) <<< 64) + 0x4c4e069c4c018fe5) <<< 64) + 0x4b8fe7014b829ffa) <<< 64) + 0x4a6fd5ee49bf7ab3) <<< 64) + 0x48fafc964586bb93) <<< 64) + 0x44ae402c447caafb) <<< 64) + 0x4099b42f40466376) <<< 64) + 0x3e300b1c3d1c18dc) <<< 64) + 0x3cbb5ba43b4b9cc1) <<< 64) + 0x3a70e3fb37e83df9) <<< 64) + 0x37bcaa82376e355c) <<< 64) + 0x36ea42a235836d2b) <<< 64) + 0x3388d4ff31f75b52) <<< 64) + 0x31a026cc2d5b9faa) <<< 64) + 0x2ad3ccca2aca8f7c) <<< 64) + 0x2aa980a628e80007) <<< 64) + 0x28e604b028b8ca2d) <<< 64) + 0x2700317e24bf9b87) <<< 64) + 0x2477bc0424616979) <<< 64) + 0x238e38ee20f69071) <<< 64) + 0x207e8d5e1e2fa4d7) <<< 64) + 0x1cb287331c64120d) <<< 64) + 0x1c3a002f1a805752) <<< 64) + 0x1a36763119d301e9) <<< 64) + 0x170c164f168728ac) <<< 64) + 0x1641c06a145a9321) <<< 64) + 0x1312e7a9112c7ab6) <<< 64) + 0x10de55870ddbe161) <<< 64) + 0x942053e08f39018) <<< 64) + 0x8dd34ab083bfbd0) <<< 64) + 0x7d2b5f307647cbc) <<< 64) + 0x71aba230548d698) <<< 64) + 0x39fe29c01f3e4a3) <<< 64) + 0x15d72af01556af3)
  | 7, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfe6375b5 : Nat) <<< 64) + 0xfe4767a6fddf0841) <<< 64) + 0xfcbf5d43fc7c5414) <<< 64) + 0xfc502639fb155b82) <<< 64) + 0xfa6b5f6cfa31dc6b) <<< 64) + 0xf8f55b52f784ec94) <<< 64) + 0xf46233fef399831f) <<< 64) + 0xf2121950f1de6f0f) <<< 64) + 0xf0690558ef4cdd9d) <<< 64) + 0xee833226ed1fc72a) <<< 64) + 0xeb285412e9e6ca42) <<< 64) + 0xe850ee9ee846e89e) <<< 64) + 0xe51e3e16e4ba9a6b) <<< 64) + 0xde40207adce62f1f) <<< 64) + 0xdc1efc49db9d8555) <<< 64) + 0xdaac0e83d9ff1251) <<< 64) + 0xd9d271c3d9af4535) <<< 64) + 0xd95810afd88f5fd0) <<< 64) + 0xd7929aead787fa1a) <<< 64) + 0xd72b8046d5e03a20) <<< 64) + 0xd5b6168fd5644a95) <<< 64) + 0xd55ee209d463f756) <<< 64) + 0xd3b6fb24d36190f1) <<< 64) + 0xd01e30c3cf2082c8) <<< 64) + 0xce9dbacbcd71b85d) <<< 64) + 0xcc936c9ccc7cc8be) <<< 64) + 0xc9b0771cc8daeb3c) <<< 64) + 0xc8d86b9bc8ae7a54) <<< 64) + 0xc841f9a7c726237e) <<< 64) + 0xc6288f34c618f69f) <<< 64) + 0xc5291e16c4b54bae) <<< 64) + 0xc381c12dc1f9e27a) <<< 64) + 0xc1ee6014c1b4dd13) <<< 64) + 0xc125af35bc7dd6cb) <<< 64) + 0xbbff05bfbbb531dd) <<< 64) + 0xbad653f2ba1c5952) <<< 64) + 0xb7b16831b6426ab2) <<< 64) + 0xb63ff527b5e6ce85) <<< 64) + 0xb5131823b506ea01) <<< 64) + 0xb3eacc02b39c56dc) <<< 64) + 0xb246c681aeb7bca1) <<< 64) + 0xad22e011ad0c42e1) <<< 64) + 0xacbdcdbbabe3e677) <<< 64) + 0xab57cc7faa19a735) <<< 64) + 0xa929b16ba90d54d6) <<< 64) + 0xa86fa574a83ee037) <<< 64) + 0xa6a6839ea642e53d) <<< 64) + 0xa3cab617a2b15fd2) <<< 64) + 0xa21c2635a03a47da) <<< 64) + 0x9f0afac29e359d0f) <<< 64) + 0x9dc8f3649cc4c118) <<< 64) + 0x9ca7278f9aa59463) <<< 64) + 0x982c71a1971534d4) <<< 64) + 0x95a132909567eb7e) <<< 64) + 0x92b715cf921705be) <<< 64) + 0x913f163e8f93d3c1) <<< 64) + 0x8c0dda508bceee91) <<< 64) + 0x89468bdf876fc4e4) <<< 64) + 0x85c5c3238400d773) <<< 64) + 0x82e98e7d82355435) <<< 64) + 0x8100e04a80d9e173) <<< 64) + 0x7f3468d97ef805ee) <<< 64) + 0x7d7982d879dd51c2)
  | 8, 0 => (((((((((((((((((((((((((((((0xf9982ee1 : Nat) <<< 64) + 0xf38f0373d8dc14aa) <<< 64) + 0xd884e024c7db49c9) <<< 64) + 0xc5145e2fc44bad50) <<< 64) + 0xc11b2f89bbda7e43) <<< 64) + 0xb839163eb56cc49c) <<< 64) + 0xac4faf86aa849bf4) <<< 64) + 0xa83a244b6fbd24f3) <<< 64) + 0x68de9bd25cc00481) <<< 64) + 0x5821ef155677ed54) <<< 64) + 0x52e77e664aaf6f6f) <<< 64) + 0x43a97a7027e599a2) <<< 64) + 0x23a48b791d5c744c) <<< 64) + 0x19ad26c71638e5c4) <<< 64) + 0x86ed4b308205f8d)
  | 9, 0 => 0xc4412da4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x3333333333330000 : Nat) <<< 64) + 0x1155115511551155) <<< 64) + 0x1111111155555555) <<< 64) + 0xf0f0f0f0f0f0f0f) <<< 64) + 0x505050505050505) <<< 64) + 0x30303030f0f0f0f) <<< 64) + 0xff00ff00ff00ff) <<< 64) + 0xff00ff00000000) <<< 64) + 0xff000000ff0000) <<< 64) + 0xfa00fa00fa00fa) <<< 64) + 0xcc00cc00cc00cc) <<< 64) + 0x55555500555555) <<< 64) + 0x55005555555555) <<< 64) + 0x55005500550055) <<< 64) + 0x33ffff0033ffff) <<< 64) + 0x33003300ff00ff) <<< 64) + 0x3300330033ffff) <<< 64) + 0x33003300330033) <<< 64) + 0xf0f0f000f0f0f) <<< 64) + 0xf000f0f0f0f0f) <<< 64) + 0xf000f000f000f) <<< 64) + 0x5000500050005) <<< 64) + 0xffff0000ffff) <<< 64) + 0xffcc0000ffcc) <<< 64) + 0xffffffff) <<< 64) + 0xffff0000) <<< 64) + 0xff00ff00) <<< 64) + 0xcccccccc) <<< 64) + 0xf0f0f0f) <<< 64) + 0xffffff) <<< 64) + 0xff00ff) <<< 64) + 0xffff)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfefefefefefefefe : Nat) <<< 64) + 0xfefefefefafafafa) <<< 64) + 0xfefefefecccccccc) <<< 64) + 0xfefafefafefafefa) <<< 64) + 0xfeccfeccfeccfecc) <<< 64) + 0xfcfcfcfcfcfcfcfc) <<< 64) + 0xfcfcfcfcf0f0f0f0) <<< 64) + 0xfcfcf0f0fcfcf0f0) <<< 64) + 0xfcf0fcf0fcf0fcf0) <<< 64) + 0xfafafafafafafafa) <<< 64) + 0xfafafafafafa0000) <<< 64) + 0xfafafafac8c8c8c8) <<< 64) + 0xfafafafa00000000) <<< 64) + 0xfafa0000fafa0000) <<< 64) + 0xfa00fa00fa00fa00) <<< 64) + 0xf0f5f0f5f0f5f0f5) <<< 64) + 0xf0f0f0f0f0f0f0f0) <<< 64) + 0xeeeeeeeeaaaaaaaa) <<< 64) + 0xeeaaeeaaeeaaeeaa) <<< 64) + 0xccccccccffccffcc) <<< 64) + 0xcccccccccccccccc) <<< 64) + 0xcccccccccccc0000) <<< 64) + 0xccccccccc8c8c8c8) <<< 64) + 0xcccccccc00000000) <<< 64) + 0xcccc0000cccc0000) <<< 64) + 0xcc88cc88cc88cc88) <<< 64) + 0xcc00cc00cc00cc00) <<< 64) + 0xc8c8c8c8c8c8c8c8) <<< 64) + 0xaaaaaaaaffaaffaa) <<< 64) + 0xaaaaaaaaaaaaaaaa) <<< 64) + 0x333333333333ffff) <<< 64) + 0x3333333333333333)
  | 0, 2 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xffeeffeeffeeffee : Nat) <<< 64) + 0xffeeffeeffaaffaa) <<< 64) + 0xffeeffeecccccccc) <<< 64) + 0xffeeffeeaaaaaaaa) <<< 64) + 0xffee0000ffee0000) <<< 64) + 0xffccffccffccffcc) <<< 64) + 0xffccffccffccff00) <<< 64) + 0xffccffccffcccccc) <<< 64) + 0xffccffccffcc0000) <<< 64) + 0xffccffccff00ff00) <<< 64) + 0xffccffcccccccccc) <<< 64) + 0xffccffcc00000000) <<< 64) + 0xffccff00ffccff00) <<< 64) + 0xffccccccffcccccc) <<< 64) + 0xffccccccffcc0000) <<< 64) + 0xffcc0000ffcc0000) <<< 64) + 0xffc8ffc8ffc8ffc8) <<< 64) + 0xffaaffaaffaaffaa) <<< 64) + 0xffaaffaaffaaaaaa) <<< 64) + 0xffaaffaaffaa0000) <<< 64) + 0xffaaffaacc88cc88) <<< 64) + 0xffaaffaaaaaaaaaa) <<< 64) + 0xffaaffaa00000000) <<< 64) + 0xffaaaaaaffaaaaaa) <<< 64) + 0xffaa0000ffaa0000) <<< 64) + 0xff33ff33ff33ff33) <<< 64) + 0xff05ff05ff05ff05) <<< 64) + 0xff00ff00ff00ff00) <<< 64) + 0xff00ff00ff000000) <<< 64) + 0xff00ff0000ff00ff) <<< 64) + 0xff00ff0000000000) <<< 64) + 0xff000000ff000000)
  | 0, 3 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xffffffffcc00cc00 : Nat) <<< 64) + 0xffffffff0000ffff) <<< 64) + 0xffffffff00000000) <<< 64) + 0xffffffccffff0000) <<< 64) + 0xffffffaaffffffaa) <<< 64) + 0xffffffaaffff0000) <<< 64) + 0xffffff00ffffff00) <<< 64) + 0xffffff00ffff0000) <<< 64) + 0xffffff00ff00ff00) <<< 64) + 0xfffffafafffffafa) <<< 64) + 0xfffffafaffff0000) <<< 64) + 0xfffff0f0fffff0f0) <<< 64) + 0xfffff0f0f0f0f0f0) <<< 64) + 0xffffccccffffcccc) <<< 64) + 0xffffccccffff0000) <<< 64) + 0xffff00ffffff0000) <<< 64) + 0xffff0000ffff0000) <<< 64) + 0xffff000000000000) <<< 64) + 0xfffcfffcf0f0f0f0) <<< 64) + 0xfffafffafffafffa) <<< 64) + 0xfffafffafffaf0f0) <<< 64) + 0xfffafffafffa0000) <<< 64) + 0xfffafffaff00ff00) <<< 64) + 0xfffafffafafafafa) <<< 64) + 0xfffafffaf0f0f0f0) <<< 64) + 0xfffafafafffafafa) <<< 64) + 0xfffaf0f0fffaf0f0) <<< 64) + 0xfffa0000fffa0000) <<< 64) + 0xfff0fff0fff0fff0) <<< 64) + 0xfff0fff0fff0f0f0) <<< 64) + 0xfff0fff0f0f0f0f0) <<< 64) + 0xfff0f0f0fff0f0f0)
  | 0, 4 => (((((((((((((((((((((0xffffffffffff0000 : Nat) <<< 64) + 0xfffffffffff0fff0) <<< 64) + 0xffffffffffcc0000) <<< 64) + 0xffffffffffaaffaa) <<< 64) + 0xffffffffff00ff00) <<< 64) + 0xffffffffff000000) <<< 64) + 0xfffffffffafafafa) <<< 64) + 0xfffffffffafa0000) <<< 64) + 0xfffffffff0f0f0f0) <<< 64) + 0xffffffffcccccccc) <<< 64) + 0xffffffffcccc0000)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x7d6b593866b2a3
  | 4, 0, 0 => (((((((((((((((((((((((0x86622a224864c : Nat) <<< 64) + 0x2f2a48a866b2b457) <<< 64) + 0x2f220148657221c4) <<< 64) + 0x862f220f485592f2) <<< 64) + 0x247d62592247d594) <<< 64) + 0xc2f4885c442f4866) <<< 64) + 0xa2f2b47d6b442a48) <<< 64) + 0x8443922486574e2f) <<< 64) + 0x47d605922488442f) <<< 64) + 0x2e4886d442248657) <<< 64) + 0x362f4866f6b2b486) <<< 64) + 0x6d5022488562f224)
  | 5, 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((0x8a86622b225008 : Nat) <<< 64) + 0xa864c2f2b500865a) <<< 64) + 0x572f2250057442f2) <<< 64) + 0x20750086826f6c2b) <<< 64) + 0x5007d59402f22500) <<< 64) + 0x7d50442f2e500866) <<< 64) + 0xf61362b500866f68) <<< 64) + 0x612b5008a5a2f220) <<< 64) + 0x15007d5744362f50) <<< 64) + 0x7d6f6b442b50086) <<< 64) + 0x6f2b220c5007d594) <<< 64) + 0x32f225008a4e2f2b) <<< 64) + 0x15008a866c2f2b5) <<< 64) + 0x7d6d5044225008) <<< 64) + 0x6612b2209500866f) <<< 64) + 0x572f225008a865a2) <<< 64) + 0x21c5008a864d2f2b) <<< 64) + 0x5007d572f2219500) <<< 64) + 0x8a864e2b1c5008a8) <<< 64) + 0x64e2f2050085442f) <<< 64) + 0x2a225007d62442a2) <<< 64) + 0x25007d4c442f2a50) <<< 64) + 0x7d56502f225008a) <<< 64) + 0x775a2f2250086572) <<< 64) + 0xf2b225008a774e2f) <<< 64) + 0x2b5000086572f224)
  | 5, 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((0x7d5744221c5007 : Nat) <<< 64) + 0xd442f220f500866f) <<< 64) + 0x6122205008a86582) <<< 64) + 0xf22500867a4e2f2b) <<< 64) + 0x50086826f5a36500) <<< 64) + 0x865a2f2200500864) <<< 64) + 0xe2f2b00500866f4c) <<< 64) + 0x2f2b5006f422f2b2) <<< 64) + 0x25008a865a362f50) <<< 64) + 0x8a86592f225007d) <<< 64) + 0x6a442f2b5007d514) <<< 64) + 0x42f225008a7f5a2f) <<< 64) + 0x22500866f6d5a225) <<< 64) + 0x86432f2a225008) <<< 64) + 0xa7d594e2f500866f) <<< 64) + 0x674e2b5008854442) <<< 64) + 0xf225008657442f22) <<< 64) + 0x5007d5c50442f500) <<< 64) + 0x88865a2f225007d5) <<< 64) + 0x74e442f57d6f4f44) <<< 64) + 0x3f2f60088442f282) <<< 64) + 0x25837d7444362b60) <<< 64) + 0x8a862f2b1250086) <<< 64) + 0x54502f22500867c5) <<< 64) + 0xa2f225807d744436) <<< 64) + 0x2b6007d504439225)
  | 5, 0, 2 => (((((((((((((((0x8a864e2f2a5006f6 : Nat) <<< 64) + 0x12b22015008a7d6b) <<< 64) + 0x442b5007d6f594e2) <<< 64) + 0xf500867d572f2250) <<< 64) + 0x8a865a4e2f5008a) <<< 64) + 0x86572f22500826f6) <<< 64) + 0x9362b5008a862f22) <<< 64) + 0xe5007d60442a225)
  | 6, 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x8a7d2b221c1960 : Nat) <<< 64) + 0x7d6f5a4e441c600) <<< 64) + 0x7d4e2f2b19096007) <<< 64) + 0xd6f442f201b6007d) <<< 64) + 0x6f442f2b1d6007d5) <<< 64) + 0xb4e442f2b6008a6e) <<< 64) + 0x2f2b22196007d7b4) <<< 64) + 0x7442f2b6007d6f44) <<< 64) + 0x221c0e600442f222) <<< 64) + 0x7066867d6f4e2f) <<< 64) + 0x2b27700876f49442) <<< 64) + 0xf2b6007d6f524436) <<< 64) + 0x2f6007d6f443e392) <<< 64) + 0xb6007e7d442f2220) <<< 64) + 0x6006f362f2b19076) <<< 64) + 0x7d6f4e46442f60) <<< 64) + 0x7d79402f2220600) <<< 64) + 0x7d6f6c312f2b6008) <<< 64) + 0x66f5a542f2260085) <<< 64) + 0x6f44362f2b6007d6) <<< 64) + 0xf442f2b0a6007d6f) <<< 64) + 0x69362f2b6007d6f6) <<< 64) + 0x14422206008a7d58) <<< 64) + 0x442f2260044362f2) <<< 64) + 0xb09076008a442f2a) <<< 64) + 0x2207600866f5a2f2) <<< 64) + 0x2076008a7d2f2220) <<< 64) + 0x196007d5a5044362) <<< 64) + 0xf6007d724427221c) <<< 64) + 0x60086826f44362b6)
  | 6, 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7d6f2f2a221960 : Nat) <<< 64) + 0x7d6f5f442f26600) <<< 64) + 0x6f52442f22076008) <<< 64) + 0xa865a442f226007d) <<< 64) + 0x6f443c2f2b6867d6) <<< 64) + 0xf532f2b227008a7d) <<< 64) + 0x4e442f2a600867d6) <<< 64) + 0xf5a4e2f6008a6e44) <<< 64) + 0x362f2b600442b221) <<< 64) + 0xc0706600867d6f2f) <<< 64) + 0x220e6007d6f5c5a4) <<< 64) + 0x42f6007d746f6c44) <<< 64) + 0x2b6007d2f2219150) <<< 64) + 0x96008a864e442f2b) <<< 64) + 0x6007d442f2215096) <<< 64) + 0x7d6f6c5a442f60) <<< 64) + 0x8a86432f2b22600) <<< 64) + 0x816f4e442f286008) <<< 64) + 0xa7d44352f2b6007d) <<< 64) + 0x6f45442f2b6005a5) <<< 64) + 0x442f22076007e7d) <<< 64) + 0x442b221c600846f4) <<< 64) + 0x4332f2b600866f41) <<< 64) + 0x2f22206007d5a2f2) <<< 64) + 0x219096008a7d5a4e) <<< 64) + 0x442f6008a7d57442) <<< 64) + 0xf226007d79402b22) <<< 64) + 0x1c6008a7d442f220) <<< 64) + 0xe6006f442f2d2b07) <<< 64) + 0x6008a7d44362f206)
  | 6, 0, 2 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x86826f4e2f2b60 : Nat) <<< 64) + 0x6f412f2b2201600) <<< 64) + 0x6f442f2b22026008) <<< 64) + 0xa7d5a2f25226007d) <<< 64) + 0x50442b221c6007d5) <<< 64) + 0x5442f22096007d6f) <<< 64) + 0x44362f296007d6f3) <<< 64) + 0x62f19156007d6f44) <<< 64) + 0x362f15600007d574) <<< 64) + 0x42f225007d6f442e) <<< 64) + 0x2b1c600827d6f443) <<< 64) + 0x6206007d6f534e2f) <<< 64) + 0x2b6007d6f5d4e442) <<< 64) + 0xf6007d746f362b19) <<< 64) + 0x6007d6f5a25221c6) <<< 64) + 0x8a86442f2a2260) <<< 64) + 0x7d6f5a362f19600) <<< 64) + 0x7d6f6660442b6008) <<< 64) + 0xa442f2220076007d) <<< 64) + 0x5a442f22086007d4) <<< 64) + 0x42f2220006007d5a) <<< 64) + 0x44362f096007d6f5) <<< 64) + 0x9442f22600866f41) <<< 64) + 0x2b221c6007d6f443) <<< 64) + 0xe2f2b6007d6f654e) <<< 64) + 0x442b6008a7d442f2) <<< 64) + 0xb1b6006f442f2b12) <<< 64) + 0x76007d744436322) <<< 64) + 0xb6007d6f2f2b2210) <<< 64) + 0x6006f4422201c076)
  | 6, 0, 3 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x8a7d4e442f2060 : Nat) <<< 64) + 0x6f2f22191507600) <<< 64) + 0x7d4a442f2b096006) <<< 64) + 0xf442f2215076007d) <<< 64) + 0x6f5544362f6007d2) <<< 64) + 0xf2b2219066007d78) <<< 64) + 0x442f22206008a827) <<< 64) + 0xd44362b6006f5a2f) <<< 64) + 0x2219076007d6f4e4) <<< 64) + 0x4201c6807d6f4436) <<< 64) + 0x2f2b700827d6f442) <<< 64) + 0xb1b6007d776f5a2f) <<< 64) + 0x226007d6f4b442f2) <<< 64) + 0xb6005a442f220907) <<< 64) + 0x6007d6f604422206) <<< 64) + 0x7d562f2b220960) <<< 64) + 0x6f4e2f2b1907600) <<< 64) + 0x7d712f2b22196008) <<< 64) + 0xa77442f2b2260086) <<< 64) + 0x826f5a2f22600866) <<< 64) + 0xf4e492f2b6000086) <<< 64) + 0x6f612b225008a442) <<< 64) + 0xb221c076007d776f) <<< 64) + 0x4e2f2b6007d442b2) <<< 64) + 0x21c006004e442f2b) <<< 64) + 0x9076007d6f66442) <<< 64) + 0xf2b6007d5a504e44) <<< 64) + 0x2f6007d7444362b2) <<< 64) + 0x76007d6f44362f2a) <<< 64) + 0x6007d57442f2b226)
  | 6, 0, 4 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x8a6e5a442f2260 : Nat) <<< 64) + 0x7d442f220e09600) <<< 64) + 0x887d442f2b226007) <<< 64) + 0xd6c64442f2b6007d) <<< 64) + 0x44362f20096008a7) <<< 64) + 0xd4d442f2b6007d2b) <<< 64) + 0x221c19096008a7d4) <<< 64) + 0xe442b1c6007d4436) <<< 64) + 0x2f2b06600746f443) <<< 64) + 0x62b076008a6e4e44) <<< 64) + 0x2f2b6006f5a2f220) <<< 64) + 0x7056008a7d46442f) <<< 64) + 0x226006f5a44362f0) <<< 64) + 0x76007d796f5a4e2f) <<< 64) + 0x6008a86442f22206) <<< 64) + 0x7d78442b221c60) <<< 64) + 0x8a7d60442b22600) <<< 64) + 0x867d6f4e2f206007) <<< 64) + 0xd722f2722196007d) <<< 64) + 0x6f56362f2b6007d6) <<< 64) + 0xf5e442f2b6837d6f) <<< 64) + 0x44362f2b7006f4e2) <<< 64) + 0xf2b07056007d6f46) <<< 64) + 0x44221c6008a7d442) <<< 64) + 0xf22216007d6f6c44) <<< 64) + 0x2f206007d7144362) <<< 64) + 0xf2b6007d6f48442f) <<< 64) + 0x206006f442f2a220) <<< 64) + 0x76007d6f5a442f12) <<< 64) + 0x6007d2f222019096)
  | 6, 0, 5 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7d6f44362f0e60 : Nat) <<< 64) + 0x2f2b22190706600) <<< 64) + 0x7d6f4e2f2b016007) <<< 64) + 0xd6f443d362f6008a) <<< 64) + 0x867d5a2f226007d6) <<< 64) + 0xf442f2b136007d44) <<< 64) + 0x2f2b1b09600867d6) <<< 64) + 0xf6c2f2b6007d6f4e) <<< 64) + 0x442f2a6007d64443) <<< 64) + 0x62f2b6007d754436) <<< 64) + 0x2f2b6007e7d2f2b2) <<< 64) + 0x2196008a7d442a22) <<< 64) + 0x1c600867d6f5a221) <<< 64) + 0xc6008a867d4e2f2b) <<< 64) + 0x6007d6f442b220c6) <<< 64) + 0x7d6f44352f2b60) <<< 64) + 0x8a86442b221c600) <<< 64) + 0x8a7d6c442f2b6008) <<< 64) + 0x16f4428221c6008a) <<< 64) + 0x7d48442f2b6007d7) <<< 64) + 0x244362f27600867d) <<< 64) + 0x6f4e2b1c6007d614) <<< 64) + 0x42b22096007d6f57) <<< 64) + 0x442f226008a7d442) <<< 64) + 0xf221f6007d6f4434) <<< 64) + 0x2f2b6007d6f2f221) <<< 64) + 0x90e6008a7d5a4422) <<< 64) + 0x1c6007d5a4e442f0) <<< 64) + 0x96007d6f362f2019) <<< 64) + 0x6007d6f48442b1c6)
  | 6, 0, 6 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x442b221c090760 : Nat) <<< 64) + 0x8a7d442f2d2b600) <<< 64) + 0x44362f2b070667d6) <<< 64) + 0xf6944362f2b7007d) <<< 64) + 0x5a5044221c600008) <<< 64) + 0xa864e2f2b5007d50) <<< 64) + 0x442f28226007d6f2) <<< 64) + 0xf2e2b19600827d6f) <<< 64) + 0x6c442b6007d6f442) <<< 64) + 0xf20126007d442f2e) <<< 64) + 0x2b096007d6f442d2) <<< 64) + 0xb1c6007e7d44362f) <<< 64) + 0x2b6007d746f5a443) <<< 64) + 0x660072442f272207) <<< 64) + 0x6007d5a2f2522096) <<< 64) + 0x7d6f2f2b191660) <<< 64) + 0x8a2f2b221918600) <<< 64) + 0x7d7940362f2b6007) <<< 64) + 0xd6f442f2b166807d) <<< 64) + 0x6f4e442f2b7007d6) <<< 64) + 0xf443f2f246007d6f) <<< 64) + 0x5a2f22016007d6f6) <<< 64) + 0x144362b6006f2f22) <<< 64) + 0x20190760086412f2) <<< 64) + 0xb22096007d6f6861) <<< 64) + 0x442b6008a7d362f2) <<< 64) + 0xb19600856f442f22) <<< 64) + 0x20600442f2220090) <<< 64) + 0x76008a442f2b2201) <<< 64) + 0x6007d6f2f2b1b196)
  | 6, 0, 7 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x8a86632f2b2260 : Nat) <<< 64) + 0x79402f2b2207600) <<< 64) + 0x7d6f5a362f256008) <<< 64) + 0x27d6f362b196008a) <<< 64) + 0x6e442f22206007d6) <<< 64) + 0xf392b22196007d6f) <<< 64) + 0x5a562f226007d4e4) <<< 64) + 0x42f2b066007d6f44) <<< 64) + 0x2b1c126008a865a2) <<< 64) + 0xf2b226008a2f2b22) <<< 64) + 0x1907600827d44362) <<< 64) + 0xb096007d44392b22) <<< 64) + 0x96006f5a4e442f0) <<< 64) + 0x76007d2f2b221900) <<< 64) + 0x6007d7c5a442f226) <<< 64) + 0x7d715a442f2260) <<< 64) + 0x7d6f5244221c600) <<< 64) + 0x866f41362f2b6008) <<< 64) + 0xa85442f2b226006f) <<< 64) + 0x442f220e076007d6) <<< 64) + 0xf564e2f2b6006f44) <<< 64) + 0x362f2007600008a8) <<< 64) + 0x65a2f225008a7d62) <<< 64) + 0x442b226006f2b221) <<< 64) + 0xc19076008a7d4c44) <<< 64) + 0x2f2b6007d714e442) <<< 64) + 0xf2b600856f442b22) <<< 64) + 0x1c6007d502f2b221) <<< 64) + 0x96007d5a57442f22) <<< 64) + 0x686806f442f2b227)
  | 6, 0, 8 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x86826f632b2260 : Nat) <<< 64) + 0x7d6f5a221c19600) <<< 64) + 0x8a7d4e2f2b196008) <<< 64) + 0x87d5a442f226006f) <<< 64) + 0x442f2c22076007d6) <<< 64) + 0xf4e442f0e6006f5a) <<< 64) + 0x2f2522076007d5a4) <<< 64) + 0x4221c096007d6f4e) <<< 64) + 0x2b1c196007d644e4) <<< 64) + 0x42f2b6007d4e442b) <<< 64) + 0x1c096007d6f462f2) <<< 64) + 0x2196007d6f443936) <<< 64) + 0x2b6008a6e442b221) <<< 64) + 0xc6008a44362f2b07) <<< 64) + 0x6007d46442f22096) <<< 64) + 0x867d6f2f2b1260) <<< 64) + 0x7d44362f2b00600) <<< 64) + 0x6f442f2b1b076007) <<< 64) + 0xd724e442f276007d) <<< 64) + 0x5044362f2b6007d6) <<< 64) + 0xf4e2f20196007d5a) <<< 64) + 0x442f22066007d764) <<< 64) + 0x4322f2b6007e442f) <<< 64) + 0x2b22076008a7d442) <<< 64) + 0xf2b126007d545044) <<< 64) + 0x2f22682806f442f2) <<< 64) + 0xb227008a7d442220) <<< 64) + 0x1c6007d4e442f200) <<< 64) + 0x9600867d5a502f22) <<< 64) + 0x6008a7d52442f226)
  | 6, 0, 9 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x8a866f5a2f2260 : Nat) <<< 64) + 0x826f44362b07600) <<< 64) + 0x7e7d5a442f226004) <<< 64) + 0xe442f2b07066007d) <<< 64) + 0x6f6d5a4422600867) <<< 64) + 0xd5a2f22096007d78) <<< 64) + 0x44362f2b6008a7d2) <<< 64) + 0xf2219156008a862f) <<< 64) + 0x2b22196007d44432) <<< 64) + 0xf2a226008a7d442f) <<< 64) + 0x2215600866f612f2) <<< 64) + 0xb22600816f2f2822) <<< 64) + 0x196007d6f442a221) <<< 64) + 0xc600442f2b220700) <<< 64) + 0x6008a866f4e2f2b6) <<< 64) + 0x7e7d4e442f2b60) <<< 64) + 0x7d6f674e442b600) <<< 64) + 0x7d6f4644362f6008) <<< 64) + 0x1442f2822096008a) <<< 64) + 0x7d5a2f22196007d6) <<< 64) + 0xf4438362b600867d) <<< 64) + 0x4e2f2b096007d6f6) <<< 64) + 0x44362b6007d6f22) <<< 64) + 0x1c19156007d6f442) <<< 64) + 0x21c156007d6f6c2f) <<< 64) + 0x2b1967d6f4f44362) <<< 64) + 0xf2b7007d746f4436) <<< 64) + 0x2060050442f2b220) <<< 64) + 0x76007d6c442f2b09) <<< 64) + 0x6007d6f443b362f6)
  | 6, 0, 10 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x6f4e442b1c0760 : Nat) <<< 64) + 0x7d71442b221c600) <<< 64) + 0x8a7d44362f2a6007) <<< 64) + 0xd6f4a442f206007d) <<< 64) + 0x44402f2a22600867) <<< 64) + 0xd6f5a362f6007d50) <<< 64) + 0x4e442f2b6827d6f4) <<< 64) + 0x4362b277006f442f) <<< 64) + 0x2b23076006f46442) <<< 64) + 0xf22076007d442f2d) <<< 64) + 0x2b096807d74442f2) <<< 64) + 0xb227006f60442b22) <<< 64) + 0x76007d6f5e562f2) <<< 64) + 0xb6008a8644362f2b) <<< 64) + 0x6007d702f2b22196) <<< 64) + 0x7d442f22200660) <<< 64) + 0x7d6f5544221c600) <<< 64) + 0x816f44362f286008) <<< 64) + 0xa7d5a44362f6007f) <<< 64) + 0x7d6f5a2f226007d7) <<< 64) + 0x46f442b1b6007d6f) <<< 64) + 0x5a442f1b6008a7d5) <<< 64) + 0x9442f226005a442f) <<< 64) + 0x2207066006f4e442) <<< 64) + 0xf20076007d6f6844) <<< 64) + 0x2f2b6008a7f442f2) <<< 64) + 0xb226007d362f2b19) <<< 64) + 0x96007d6f442f2b1) <<< 64) + 0xe6008a7d2f2a2219) <<< 64) + 0x6007d6f442b221a6)
  | 6, 0, 11 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7d6f44362b03600 : Nat) <<< 64) + 0x86442f2b22006007) <<< 64) + 0xd7a4e442f2b6007d) <<< 64) + 0x6f22201c19600866) <<< 64) + 0xf4e2f2b07600827d) <<< 64) + 0x6f5a44366007d6f5) <<< 64) + 0xa443922600826f44) <<< 64) + 0x36332b6007d6f4a4) <<< 64) + 0x42b1c6007d442f2b) <<< 64) + 0x12096008a5a442f2) <<< 64) + 0x2076007d4422201c) <<< 64) + 0x96007d6f44302f2) <<< 64) + 0xb6007d5a442f2200) <<< 64) + 0x6007d5a442f22116) <<< 64) + 0x6f6c442f2b0760) <<< 64) + 0x6f48442f2b07600) <<< 64) + 0x7d6f442f2b146007) <<< 64) + 0xd442b221c066007d) <<< 64) + 0x6f4e44392b6006f5) <<< 64) + 0xa44221c076002f2b) <<< 64) + 0x221909076008a4e4) <<< 64) + 0x42f2b076007d6f44) <<< 64) + 0x2b220d6007d4e442) <<< 64) + 0xf2b006007d5a502f) <<< 64) + 0x22196007d6f562b2) <<< 64) + 0x21c6007d6f4c442f) <<< 64) + 0x2b67d6f5644362f2) <<< 64) + 0xb7007d736f44362b) <<< 64) + 0x6007d6f5a442f2e6)
  | 7, 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7d6f5a2f2b2219 : Nat) <<< 64) + 0x700007d6f2f22191) <<< 64) + 0x5600007d6f442f22) <<< 64) + 0x156007d6f5a442f2) <<< 64) + 0x8227007d5a442f2b) <<< 64) + 0x2209700007d6f5a2) <<< 64) + 0xf2219600867d6f44) <<< 64) + 0x362f2b7007d6f443) <<< 64) + 0x62f2b277007d6f44) <<< 64) + 0x362f2b1b700827d6) <<< 64) + 0xf2f2b2219700007d) <<< 64) + 0x5a442f22096007d6) <<< 64) + 0xf4e442f2b2870000) <<< 64) + 0x7d6f4e2f2b196008) <<< 64) + 0x27d442f2b2209700) <<< 64) + 0x7d6f4436332f2b70) <<< 64) + 0x8a7d442b221c6) <<< 64) + 0x7d4e442f2b09) <<< 64) + 0x6007f7d6f442f2b2) <<< 64) + 0x2700008a6e442f2b) <<< 64) + 0x226007d6f44362f2) <<< 64) + 0xb09700867d6f2f2b) <<< 64) + 0x22197007d6f2f2b2) <<< 64) + 0x722197007d6f4436) <<< 64) + 0x322f2b7008a7d442) <<< 64) + 0xf2b2220700006f44) <<< 64) + 0x362f2b07600817d6) <<< 64) + 0xf4e442f2b7008a86) <<< 64) + 0x6f442f2b22700867) <<< 64) + 0xd442f2b22097007d) <<< 64) + 0x746f5a442f227000) <<< 64) + 0x8a7d442f2220600) <<< 64) + 0x7d6f442b22201c70) <<< 64) + 0x8a7d6f5a442f227)
  | 7, 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7d6f4e442f2b09 : Nat) <<< 64) + 0x7007d6f6e2f2b221) <<< 64) + 0x97007d6f44412f22) <<< 64) + 0x20700007d6f562f2) <<< 64) + 0xb22600826f442f2b) <<< 64) + 0x2207700006f4e442) <<< 64) + 0xf2b07600007d7144) <<< 64) + 0x2f2b226007d796f2) <<< 64) + 0xf2b22197007d6f44) <<< 64) + 0x382f2b227007d6f6) <<< 64) + 0x442f2b227007d6f) <<< 64) + 0x442f2b220b700007) <<< 64) + 0xd6f55442f226007d) <<< 64) + 0x746f442f22207007) <<< 64) + 0xd6f443f362f2b700) <<< 64) + 0x8a7d6f442f222070) <<< 64) + 0x7d6f5a44362f2b7) <<< 64) + 0x866f442f2b2207) <<< 64) + 0x7006f442f2b27220) <<< 64) + 0x7700807d6f442f2b) <<< 64) + 0x227007d6f5a54442) <<< 64) + 0xf22700007d746f44) <<< 64) + 0x362b6007d6f5a442) <<< 64) + 0xf2207700007d6f5a) <<< 64) + 0x44362f6007d6f443) <<< 64) + 0x92f2b227007d6f4e) <<< 64) + 0x442f2b077007d6f6) <<< 64) + 0xc63442f2b7007d6f) <<< 64) + 0x2f2b221915700007) <<< 64) + 0xd6f442f2a226006f) <<< 64) + 0x442f2b2209077007) <<< 64) + 0xd6f632f2b2219700) <<< 64) + 0x7d6f5a50442f2270) <<< 64) + 0x7d63442f2b22097)
  | 7, 0, 2 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7d6f5a442f2722 : Nat) <<< 64) + 0x7008a817d442f2b2) <<< 64) + 0x27007d6f44402b22) <<< 64) + 0x1c700847d6f44362) <<< 64) + 0xf2b7007d6f6e4436) <<< 64) + 0x2f2b7007d6f2f2b2) <<< 64) + 0x220197827d6f442f) <<< 64) + 0x2b2722800007d724) <<< 64) + 0x42f27226007d6f44) <<< 64) + 0x412b221c700867d6) <<< 64) + 0xf4e442f2b7007d6f) <<< 64) + 0x4e442f2b27700817) <<< 64) + 0xd6f442b221c7007d) <<< 64) + 0x442f2b2220097007) <<< 64) + 0xd6f2f2b221917700) <<< 64) + 0x7d726f2f2b221970) <<< 64) + 0x7d796f44362f2b7) <<< 64) + 0x8a7d443a2f2b22) <<< 64) + 0x700007d6f2f22201) <<< 64) + 0x96006f63442f2b22) <<< 64) + 0x7700007d6f4a442) <<< 64) + 0xf2b6007d6f5f4e44) <<< 64) + 0x2f2b700007d442f2) <<< 64) + 0x220096006f5a442f) <<< 64) + 0x2b22077007d6f5a4) <<< 64) + 0x42f2209700007d44) <<< 64) + 0x2f2b22066007d442) <<< 64) + 0xf2b2219097008a7d) <<< 64) + 0x44432f2b227007d6) <<< 64) + 0xf44402f22207008a) <<< 64) + 0x7d6f442b221c7000) <<< 64) + 0x6f5a442f2207686) <<< 64) + 0x7d6f442f2b272280) <<< 64) + 0x7d766f44362f2b7)
  | 7, 0, 3 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7e7d442f2b22 : Nat) <<< 64) + 0x60086826f442f2b2) <<< 64) + 0x27007d6f442f2b22) <<< 64) + 0x3700827d6f443a2) <<< 64) + 0xb227007d6f5a4e44) <<< 64) + 0x2f2b700007d79402) <<< 64) + 0xf2b226007d6f4437) <<< 64) + 0x2f2b22700796f442) <<< 64) + 0xf2b2207700827d6f) <<< 64) + 0x5a442f227007d6f4) <<< 64) + 0xe49442f2b700007d) <<< 64) + 0x6f61442b226007d6) <<< 64) + 0xf44362f2b2070000) <<< 64) + 0x8a7d2f2b22196007) <<< 64) + 0xd6f53442f2b22700) <<< 64) + 0x877d6f4e442f2b70) <<< 64) + 0x8a7d442f2b25227) <<< 64) + 0x7d6f5a4e442f) <<< 64) + 0x600007d6f442f220) <<< 64) + 0xe6007d6f442b2822) <<< 64) + 0x1c7007d726f44362) <<< 64) + 0xf2b7006f442f2b22) <<< 64) + 0x704700827d6f4e4) <<< 64) + 0x42f2b7007d6f442f) <<< 64) + 0x222007700007d6f4) <<< 64) + 0x4362f20600007d6f) <<< 64) + 0x2b221c196007d6f4) <<< 64) + 0x42b25221c7008a7d) <<< 64) + 0x44402f2b227007d6) <<< 64) + 0xf44362f2b1970000) <<< 64) + 0x7d442b221c096007) <<< 64) + 0xd6f6c44362f2b700) <<< 64) + 0x7d736f442f2b2270) <<< 64) + 0x867d6f5a442f227)
  | 7, 0, 4 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7d6f6e5a442f22 : Nat) <<< 64) + 0x70000827d6f44362) <<< 64) + 0xb600007d6f44392b) <<< 64) + 0x226007d6f6c4e442) <<< 64) + 0xf2b700008a442f2b) <<< 64) + 0x22076007d6f442b2) <<< 64) + 0x21c09700007d442f) <<< 64) + 0x2b22006007d796f5) <<< 64) + 0xa442f227007d6f6e) <<< 64) + 0x4e442f2b700867d6) <<< 64) + 0xf442f2220700006f) <<< 64) + 0x442b221c076006f4) <<< 64) + 0x42f2b2207057007d) <<< 64) + 0x796f4e442f2b7000) <<< 64) + 0x7d50442f2b22600) <<< 64) + 0x7d6f4e47442f2b77) <<< 64) + 0xd6f442f2b2220098) <<< 64) + 0x7d6f442f2e2b) <<< 64) + 0x600007d6f5a2f252) <<< 64) + 0x26006f442f2b2220) <<< 64) + 0x77007d6f442f222) <<< 64) + 0x970000866f412f) <<< 64) + 0x2b22600726f442f2) <<< 64) + 0xb2207700006f442f) <<< 64) + 0x222007600008a7d4) <<< 64) + 0x4362f2b6007d746f) <<< 64) + 0x63442b227006f442) <<< 64) + 0xf2b2219077007d6f) <<< 64) + 0x635a442f22700007) <<< 64) + 0xd6f442f2b1b60000) <<< 64) + 0x442f2b2207066007) <<< 64) + 0xd776f442f2b22700) <<< 64) + 0x7d6f442b221c0770) <<< 64) + 0x7d6f634e442f2b7)
  | 7, 0, 5 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7d6f2f2b221918 : Nat) <<< 64) + 0x700007d6f5a44221) <<< 64) + 0xc600007d2f2b2219) <<< 64) + 0x9600008a7d4e442) <<< 64) + 0xf2b6007d442f2b25) <<< 64) + 0x22097008a7d6f443) <<< 64) + 0x62f2b700007d7844) <<< 64) + 0x2f2b226007d6f442) <<< 64) + 0xf2b2201700007d6f) <<< 64) + 0x4e442b1c6007d6f6) <<< 64) + 0x3442f22207006f44) <<< 64) + 0x2f2b220706700007) <<< 64) + 0xd6f46442f2260081) <<< 64) + 0x7d6f2f2b22197007) <<< 64) + 0xd74442f2b2722700) <<< 64) + 0x7d44412f2b220970) <<< 64) + 0x7d6f60442b226) <<< 64) + 0x8a867d442f2b22) <<< 64) + 0x7008a7d442f2b272) <<< 64) + 0x2700817d442f2b22) <<< 64) + 0x97007d6f4e442f2) <<< 64) + 0xb207007d6f3a2f2b) <<< 64) + 0x2219700867d6f442) <<< 64) + 0xb221c7007d6f442b) <<< 64) + 0x27221c700827d6f4) <<< 64) + 0x42f22207007d746f) <<< 64) + 0x2f2b22197007d726) <<< 64) + 0xf4e442f2b7007d44) <<< 64) + 0x3a2f2b22097008a7) <<< 64) + 0xd6f2f2b221970000) <<< 64) + 0x7d6f4e442f206008) <<< 64) + 0x97d6f442f2b22700) <<< 64) + 0x7d7b6f4e442f2b70) <<< 64) + 0x7d6f4436312f2b7)
  | 7, 0, 6 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x8a7d442f2b2a22 : Nat) <<< 64) + 0x700867d6f5a2f2b2) <<< 64) + 0x2700746f442f2b22) <<< 64) + 0x77007d6f2f2b221) <<< 64) + 0x907700007d6f362f) <<< 64) + 0x2b196007d6f44362) <<< 64) + 0xf2b257007d6f5644) <<< 64) + 0x2f2b227008a6f442) <<< 64) + 0xf2b2207700857d6f) <<< 64) + 0x442f2b227007d796) <<< 64) + 0xf442f22207007d44) <<< 64) + 0x2f2b2209077007d6) <<< 64) + 0xf4e442f2b1270000) <<< 64) + 0x7d44362f2b096000) <<< 64) + 0x8a7d442f2a22600) <<< 64) + 0x867d6f5a2f2260) <<< 64) + 0x8a7d63442f2b227) <<< 64) + 0x7d6f4440362f2b) <<< 64) + 0x7008a7d5a442f2b2) <<< 64) + 0x2700008a86442f2b) <<< 64) + 0x2260000816f442f2) <<< 64) + 0x82260000867d6f4e) <<< 64) + 0x2f2b6007d6f44413) <<< 64) + 0x62f2b700817d6f44) <<< 64) + 0x362f2b7007d6f4e4) <<< 64) + 0x42f2b26700008a7d) <<< 64) + 0x5a442f226007d6f2) <<< 64) + 0xf2b2822197007d6f) <<< 64) + 0x5a442b221c700007) <<< 64) + 0xd6f6c442f2b6007d) <<< 64) + 0x6f44362f2b247000) <<< 64) + 0x7d6f48442f2b600) <<< 64) + 0x8a827d442f2b2270) <<< 64) + 0x7d442f2b2822097)
  | 7, 0, 7 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x8a7d442f2b2 : Nat) <<< 64) + 0x2197007d6f4e443a) <<< 64) + 0x2f2b7007d6f61442) <<< 64) + 0xf2b227007d726f44) <<< 64) + 0x2b221c7007d746f4) <<< 64) + 0xe442f2b700007d6f) <<< 64) + 0x442f2b12600007d6) <<< 64) + 0xf4422201c6007d6f) <<< 64) + 0x2f2b2219097008a7) <<< 64) + 0xd6f4e442f2b70000) <<< 64) + 0x7d6f52442f226007) <<< 64) + 0xd6f442b221c19700) <<< 64) + 0x6f2f2b22190760) <<< 64) + 0x6f442f2b2522077) <<< 64) + 0x827d6f63442b22) <<< 64) + 0x70000856f442f2b2) <<< 64) + 0x260000442f2b2209) <<< 64) + 0x76007d6f6e442b2) <<< 64) + 0x21c700007d5a5044) <<< 64) + 0x2f226007d6f44362) <<< 64) + 0xf2b077006f44402f) <<< 64) + 0x2b22077007d6f443) <<< 64) + 0xa2f2722700007d6f) <<< 64) + 0x442f2d2b6007d796) <<< 64) + 0xf442b221c7007d6f) <<< 64) + 0x442f222019700816) <<< 64) + 0xf442f2b220770086) <<< 64) + 0x7d6f632f2b227007) <<< 64) + 0xd6f6e442f2220700) <<< 64) + 0x7d6f44362f2b2870) <<< 64) + 0x6f443a2f2b22077)
  | 8, 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7d6 : Nat) <<< 64) + 0xf442f2b22097006f) <<< 64) + 0x442f2b220767d6f4) <<< 64) + 0x42f2b22077007d6f) <<< 64) + 0x44362f2b67d6f442) <<< 64) + 0xf2b28227007d6f2f) <<< 64) + 0x2b221967d6f442f2) <<< 64) + 0xb25227007d442f2b) <<< 64) + 0x220967d6f44402f2) <<< 64) + 0xb2277d6f44412f2b) <<< 64) + 0x227817d6f442f2b2) <<< 64) + 0x277d6f443a2f2b22) <<< 64) + 0x77d746f442f2b227) <<< 64) + 0x8a7d6f442f2b2270) <<< 64) + 0x8a7d442f2b22600) <<< 64) + 0x7d6f442b221c67d6) <<< 64) + 0xf442f2b222077d72) <<< 64) + 0x6f442f2b227007d6) <<< 64) + 0xf442f222067d6f44) <<< 64) + 0x2f2b221977d6f6e4) <<< 64) + 0x42f2b2277d796f44) <<< 64) + 0x2f2b2277d6f63442) <<< 64) + 0xf2b2277d6f5a442f) <<< 64) + 0x2b227007d6f5a442) <<< 64) + 0xf226827d6f442f2b) <<< 64) + 0x227007d6f4e442f2) <<< 64) + 0xb6867d6f442f2b22) <<< 64) + 0x77d6f442f2b27227)
  | 9, 0, 0 => 0x7d6f442f2b226
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfffc3c000000 : Nat) <<< 64) + 0xff1fc401c732) <<< 64) + 0xff1fc471c732) <<< 64) + 0xff03ffffc00f) <<< 64) + 0xff03c471c002) <<< 64) + 0xff03ffffc00f) <<< 64) + 0xfffffc003fff) <<< 64) + 0xff0000000000) <<< 64) + 0xf0fffc000000) <<< 64) + 0xfc38003ffd) <<< 64) + 0x3c0003f0e) <<< 64) + 0xff1fc471c732) <<< 64) + 0xff1fc471c732) <<< 64) + 0xff1fc4000732) <<< 64) + 0xfffc3fffffff) <<< 64) + 0xfffffc003fff) <<< 64) + 0xfffc3fffffff) <<< 64) + 0xfffc3c0000f1) <<< 64) + 0xff03ffffc00f) <<< 64) + 0xff03ffffc00f) <<< 64) + 0xff03fc00000f) <<< 64) + 0xff03c4000002) <<< 64) + 0xf0003ffffff) <<< 64) + 0x3ffff0e) <<< 64) + 0xffffffffff) <<< 64) + 0xfffc000000) <<< 64) + 0x3ffc000) <<< 64) + 0x3c3f03f0e) <<< 64) + 0x3ffffc00f) <<< 64) + 0xffffffffff) <<< 64) + 0xfffc003fff) <<< 64) + 0x3ffffff)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfffbfe3fff : Nat) <<< 64) + 0xfc3b8e3ffd) <<< 64) + 0x3c3f03f0e) <<< 64) + 0xfc3bfe3ffd) <<< 64) + 0x3c3fe3f0e) <<< 64) + 0xffc3f03ffe) <<< 64) + 0xfc00003ff0) <<< 64) + 0xffc0003ff0) <<< 64) + 0xfc03f03ff0) <<< 64) + 0xfc3b8e3ffd) <<< 64) + 0xfc38000000) <<< 64) + 0x3803f0c) <<< 64) <<< 64) + 0xfc38000000) <<< 64) + 0x38e0000) <<< 64) + 0xffffc4003ff2) <<< 64) + 0xfc00003ff0) <<< 64) + 0xe03b8e38cd) <<< 64) + 0xe03bfe38cd) <<< 64) + 0x3c3ffff0e) <<< 64) + 0x3c3f03f0e) <<< 64) + 0x3c0000000) <<< 64) + 0x3803f0c) <<< 64) <<< 64) + 0x3c0000000) <<< 64) + 0x3f0380c) <<< 64) + 0x3f00000) <<< 64) + 0x3803f0c) <<< 64) + 0xe03bfff8cd) <<< 64) + 0xe03b8e38cd) <<< 64) + 0xfffc3fffffff) <<< 64) + 0xfffc3c0fc0f1)
  | 0, 2 => ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xe3fbffffcf : Nat) <<< 64) + 0xe03bfff8cd) <<< 64) + 0x3c3f03f0e) <<< 64) + 0xe03b8e38cd) <<< 64) + 0xe3f8000000) <<< 64) + 0x3c3ffff0e) <<< 64) + 0x3c3ffc000) <<< 64) + 0x3c3f03f0e) <<< 64) + 0x3c0000000) <<< 64) + 0x3ffc000) <<< 64) + 0x3c3f03f0e) <<< 64) <<< 64) + 0x3c3ffc000) <<< 64) + 0x3c3f03f0e) <<< 64) + 0x3c0000000) <<< 64) + 0x3c0000000) <<< 64) + 0x3ffff0c) <<< 64) + 0xe03bfff8cd) <<< 64) + 0xe03b8e38cd) <<< 64) + 0xe038000000) <<< 64) + 0x3f0380c) <<< 64) + 0xe03b8e38cd) <<< 64) <<< 64) + 0xe03b8e38cd) <<< 64) + 0xe038000000) <<< 64) + 0xfffc3fffc0f1) <<< 64) + 0xff03c7ffc002) <<< 64) + 0x3ffc000) <<< 64) <<< 64) + 0xfffc003fff) <<< 64) <<< 64)
  | 0, 3 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xff0003f00000 : Nat) <<< 64) + 0xff0003ffffff) <<< 64) + 0xff0000000000) <<< 64) + 0xf0fffc000000) <<< 64) + 0xf0fffffff8cd) <<< 64) + 0xf0fffc000000) <<< 64) + 0xf0ffffffc000) <<< 64) + 0xf0fffc000000) <<< 64) + 0xf00003ffc000) <<< 64) + 0xf0ffff8e3ffd) <<< 64) + 0xf0fffc000000) <<< 64) + 0xf0fffc003ff0) <<< 64) + 0xf0fc00003ff0) <<< 64) + 0xf0fffff03f0e) <<< 64) + 0xf0fffc000000) <<< 64) + 0xfffffc000000) <<< 64) + 0xf0fffc000000) <<< 64) + 0xf00000000000) <<< 64) + 0xfc00003ff0) <<< 64) + 0xfc3bfffffd) <<< 64) + 0xfc38003ff0) <<< 64) + 0xfc38000000) <<< 64) + 0x3ffc000) <<< 64) + 0xfc3b8e3ffd) <<< 64) + 0xfc00003ff0) <<< 64) + 0xfc3b8e3ffd) <<< 64) + 0xfc38003ff0) <<< 64) + 0xfc38000000) <<< 64) + 0xfc03fffff0) <<< 64) + 0xfc00003ff0) <<< 64) + 0xfc00003ff0) <<< 64) + 0xfc00003ff0)
  | 0, 4 => (((((((((((((((((((((0xfffffc000000 : Nat) <<< 64) + 0xfffc03fffff0) <<< 64) + 0xff03c0000000) <<< 64) + 0xffe03bfff8cd) <<< 64) + 0xff0003ffc000) <<< 64) + 0xff0000000000) <<< 64) + 0xfffc3b8e3ffd) <<< 64) + 0xfffc38000000) <<< 64) + 0xfffc00003ff0) <<< 64) + 0xff03c3f03f0e) <<< 64) + 0xff03c0000000)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xddd8340d80a1 : Nat) <<< 64) + 0xee1e8401c632) <<< 64) + 0xcc1d8431c330) <<< 64) + 0xbb037f6d800f) <<< 64) + 0xaa0304618002) <<< 64) + 0x99017d2d8005) <<< 64) + 0x77b6e80036af) <<< 64) + 0x7792200024ab) <<< 64) + 0x70b6e8001204) <<< 64) + 0x55b4e80036ad) <<< 64) + 0x2226c800360e) <<< 64) + 0x6e1680514732) <<< 64) + 0x661f8430c732) <<< 64) + 0x661680000622) <<< 64) + 0x5f9022db6dfb) <<< 64) + 0x55b4e80012a5) <<< 64) + 0x5590209249f1) <<< 64) + 0x5590200000a1) <<< 64) + 0x3b026a49000f) <<< 64) + 0x33037d24800f) <<< 64) + 0x33026800000f) <<< 64) + 0x220200000002) <<< 64) + 0xf0002db6dfb) <<< 64) + 0xa0002db6d5a) <<< 64) + 0x6dddb6db54) <<< 64) + 0x6ddd249204) <<< 64) + 0x4915b6c950) <<< 64) + 0x25c9b01b04) <<< 64) + 0x15d248004) <<< 64) + 0x24c8925b54) <<< 64) + 0x24c8001204) <<< 64) + 0x924950)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x77fffbfe7fff : Nat) <<< 64) + 0x77fefbde7fff) <<< 64) + 0x77b7ebf83faf) <<< 64) + 0x55fdfbfe7ffd) <<< 64) + 0x226fdbfe7f5e) <<< 64) + 0x66ffcbf27ffe) <<< 64) + 0x66fe82d27ffa) <<< 64) + 0x64ffc9b27ff4) <<< 64) + 0x44fd83f27ff0) <<< 64) + 0x55fcfb9e7ffd) <<< 64) + 0x55fcfb0c36ad) <<< 64) + 0x55b4eb983fad) <<< 64) + 0x5590220824a9) <<< 64) + 0x50fcf9041204) <<< 64) + 0x48139e4950) <<< 64) + 0x66fe80927ff2) <<< 64) + 0x44fc80927ff0) <<< 64) + 0x33e27bce3ccf) <<< 64) + 0x11e17bfe39cd) <<< 64) + 0x226fdff6ff5e) <<< 64) + 0x2227cbf03f0e) <<< 64) + 0x2227cb60360e) <<< 64) + 0x2226cbd03f0e) <<< 64) + 0x22020240240a) <<< 64) + 0x2027c9201204) <<< 64) + 0x214bf0390c) <<< 64) + 0x103f00900) <<< 64) + 0x24cb903f0c) <<< 64) + 0x11e97fbef9dd) <<< 64) + 0x11e07b8e38cd) <<< 64) + 0xddd8349fc9f1) <<< 64) + 0xddd8340fc0f1)
  | 0, 2 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xbbefffffffdf : Nat) <<< 64) + 0xbbeb7ffffddf) <<< 64) + 0xbba7ebf93f8f) <<< 64) + 0xbbe27bcf3ccf) <<< 64) + 0xb0effd249204) <<< 64) + 0xaa6fdfffff5e) <<< 64) + 0xaa6fdfffff5e) <<< 64) + 0xaa6fdffdbf0e) <<< 64) + 0xaa6fdf6db60e) <<< 64) + 0xaa4b17ffed5a) <<< 64) + 0xaa27cbf93f0e) <<< 64) + 0xaa020249240a) <<< 64) + 0xa86fdfffdb54) <<< 64) + 0xa26fdff4bf0e) <<< 64) + 0xa26fdf64b60e) <<< 64) + 0xa06fdd249204) <<< 64) + 0x886ddfffff5c) <<< 64) + 0x99e97ffff9dd) <<< 64) + 0x99e97fefb8cd) <<< 64) + 0x99e97f6db08d) <<< 64) + 0x99a16bf9398d) <<< 64) + 0x99e07bcf38cd) <<< 64) + 0x998022492089) <<< 64) + 0x91e97faeb8cd) <<< 64) + 0x90e97d249004) <<< 64) + 0xddd937ffc9f1) <<< 64) + 0xaa4b17ffc952) <<< 64) + 0x884917ffc950) <<< 64) + 0x8849176d8000) <<< 64) + 0x8824ca491204) <<< 64) + 0x880002490000) <<< 64) + 0x804915248000)
  | 0, 3 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xff9323f92dab : Nat) <<< 64) + 0xff9222db6dfb) <<< 64) + 0xff92224924ab) <<< 64) + 0xfaffff6db60e) <<< 64) + 0xf9fffffffbdd) <<< 64) + 0xf9ffff6db28d) <<< 64) + 0xf8ffffffdb54) <<< 64) + 0xf8ffff6d9204) <<< 64) + 0xf8db37ffc950) <<< 64) + 0xf5ffffbefffd) <<< 64) + 0xf5ffff2cb6ad) <<< 64) + 0xf4fffdb6fff4) <<< 64) + 0xf4fea0927ff0) <<< 64) + 0xf2fffff4bf0e) <<< 64) + 0xf2ffff64b60e) <<< 64) + 0xf7fffd24b6af) <<< 64) + 0xf0fffd249204) <<< 64) + 0xf09220000000) <<< 64) + 0xeefe82db7ffa) <<< 64) + 0xddfdfffffffd) <<< 64) + 0xddfdfffffffd) <<< 64) + 0xddfdff6db6ad) <<< 64) + 0xddd937ffedf9) <<< 64) + 0xddfcfbdf7ffd) <<< 64) + 0xddfca2db7ff9) <<< 64) + 0xd5fdffbefffd) <<< 64) + 0xd4fdfdb6fff4) <<< 64) + 0xd0fdfd249204) <<< 64) + 0xccfd97fffff0) <<< 64) + 0xccfd97fffff0) <<< 64) + 0xccfc82db7ff0) <<< 64) + 0xc4fd95b6fff0)
  | 0, 4 => (((((((((((((((((((((0xffffff6db6af : Nat) <<< 64) + 0xffffb7fffffb) <<< 64) + 0xffffff6db6af) <<< 64) + 0xfffb7ffffdff) <<< 64) + 0xffdb37ffedfb) <<< 64) + 0xffdb376da4ab) <<< 64) + 0xfffefbdf7fff) <<< 64) + 0xfffefb4d36af) <<< 64) + 0xfffea2db7ffb) <<< 64) + 0xffb7ebf93faf) <<< 64) + 0xffb7eb6936af)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 8 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 256, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 256 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 8 0 < 256 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 5 => 10
  | 6 => 78
  | 7 => 148
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 5, 0 => (((((((((0xe9603b809bf8ed3d : Nat) <<< 64) + 0x96481b8f94cf5f0f) <<< 64) + 0x84f46ba6715a7f8b) <<< 64) + 0x6724de325fb2a80a) <<< 64) + 0x3ac50c062a555bc1)
  | 6, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfd2356c4fbd3201f : Nat) <<< 64) + 0xfb24d218f6243ef8) <<< 64) + 0xf60529aaf01b138a) <<< 64) + 0xeb4d6ff8df04cc4e) <<< 64) + 0xdb838d4dd63d94fa) <<< 64) + 0xd14549e0d0b1ff7e) <<< 64) + 0xccd4d059ccaa2cd4) <<< 64) + 0xcc8e642ec987389e) <<< 64) + 0xc8b0fe2ec726237e) <<< 64) + 0xc5afdb0dc1a06e46) <<< 64) + 0xbda73fa0ba9fd530) <<< 64) + 0xba17304ab4a26337) <<< 64) + 0xb3492c8fb1a8acd1) <<< 64) + 0xaf6e8115ac702421) <<< 64) + 0xa9a10082a24ee0f0) <<< 64) + 0x9ba41edc99cf674d) <<< 64) + 0x98a5487c9829d0d8) <<< 64) + 0x979ec7a893b95751) <<< 64) + 0x92fdf9de91064250) <<< 64) + 0x8c95c8c98768b8cf) <<< 64) + 0x853fccdc81e78d2c) <<< 64) + 0x7fa4fe9f7f34d8e7) <<< 64) + 0x7df57edd7a742273) <<< 64) + 0x79fc50377752f398) <<< 64) + 0x70746a776e5c5fff) <<< 64) + 0x6c49350a6bc391ac) <<< 64) + 0x69223f0a68dfd63c) <<< 64) + 0x61ecc5a95303fd6b) <<< 64) + 0x512a595b506042ae) <<< 64) + 0x4e4d3fc74d312ab5) <<< 64) + 0x451ea624444b7599) <<< 64) + 0x3fe1babb3b714134) <<< 64) + 0x3778128e3062d6e4) <<< 64) + 0x2dd6ce51289e45a1) <<< 64) + 0x25774fa1247fceee) <<< 64) + 0x1dec6ec41c5458af) <<< 64) + 0x19e884631852c5df) <<< 64) + 0x149196b212759660) <<< 64) + 0xf590e020e9b38fb)
  | 7, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xda974484d78bf958 : Nat) <<< 64) + 0xd0ad7037ced96c44) <<< 64) + 0xcca327cfc9ffc460) <<< 64) + 0xc8038bfcc48ed8e6) <<< 64) + 0xc3c265e0c2cebfea) <<< 64) + 0xc0902757bff0c37a) <<< 64) + 0xbe46c1b9bab652cb) <<< 64) + 0xbaa5413bb8bc9308) <<< 64) + 0xb6c68a6ab3ff9ed0) <<< 64) + 0xb2ad17b7b27e43d4) <<< 64) + 0xb006702aaed9e8da) <<< 64) + 0xaebe545dab784ed5) <<< 64) + 0xa90209a6a7b65a52) <<< 64) + 0xa54c2edfa3cef36f) <<< 64) + 0xa3543ceaa17bcb7c) <<< 64) + 0xa0adf06e9f9a0c96) <<< 64) + 0x9e28828b9a2f53e5) <<< 64) + 0x95fc08229547c09c) <<< 64) + 0x9445979892158213) <<< 64) + 0x914e91f690ed8e6c) <<< 64) + 0x905aec008fb46e07) <<< 64) + 0x8eef222f8e1c536d) <<< 64) + 0x8d670e778b735fde) <<< 64) + 0x88dfa6de8654d4f7) <<< 64) + 0x852b48b183e6c25e) <<< 64) + 0x839559a4817bfb2c) <<< 64) + 0x7b005ff977ae5aa3) <<< 64) + 0x75a2db557072b5e4) <<< 64) + 0x703da9186fef33f2) <<< 64) + 0x6f6d5ada6e7f4ccd) <<< 64) + 0x6d2005ed6716da7f) <<< 64) + 0x624936ed61670346) <<< 64) + 0x608add0460747ceb) <<< 64) + 0x5ea865945c7b4e45) <<< 64) + 0x5b5dd7d85a65019a) <<< 64) + 0x57d2156457c9dc73) <<< 64) + 0x5691d2bd566bd2f4) <<< 64) + 0x53afd8d852eb7e38) <<< 64) + 0x5298a4174e428fba) <<< 64) + 0x4d395bef4d3562db) <<< 64) + 0x4bd56a7c4bc7efb0) <<< 64) + 0x4ae57fde4a79e09c) <<< 64) + 0x4a45efb74933b55f) <<< 64) + 0x48d1494f4615cd67) <<< 64) + 0x45632df5453a86b9) <<< 64) + 0x44abc8a341f2c02e) <<< 64) + 0x41e4e6f140aae90f) <<< 64) + 0x3ff087603efce16a) <<< 64) + 0x3cbe48d73911fe3f) <<< 64) + 0x381e584935dfbfb6) <<< 64) + 0x34a30695319b9c25) <<< 64) + 0x2faa1e2e2f8c11b0) <<< 64) + 0x2e04a48b2ce33294) <<< 64) + 0x2c1a81b529cdcc0e) <<< 64) + 0x291e0d5f28ea03ee) <<< 64) + 0x27ca5caa25b7a9cb) <<< 64) + 0x24db319623a952a8) <<< 64) + 0x236beb1621e59d6a) <<< 64) + 0x2007eaa31e32dfb7) <<< 64) + 0x1d5ac5381d3b9901) <<< 64) + 0x185b827a18177618) <<< 64) + 0x141e83eb12537059) <<< 64) + 0x1008f8b00c47b4ed) <<< 64) + 0xb1d43af050dc85e)
  | 7, 1 => (((((((((((((((((((0xff89ff47fe2f3f3d : Nat) <<< 64) + 0xfaa3681bf6aa3975) <<< 64) + 0xf67098a8f4f145d2) <<< 64) + 0xf3dc7c23f231ca7f) <<< 64) + 0xf1d80c10f0f8172c) <<< 64) + 0xee389bd9ed8fd6b9) <<< 64) + 0xecc7d21bebc890bf) <<< 64) + 0xe99cd0d4e8836f82) <<< 64) + 0xe7f561e2e344fbff) <<< 64) + 0xe27a4414dd884015)
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 5, 0 => (((((((0x8110400a100 : Nat) <<< 64) + 0x8110608110410d1) <<< 64) + 0x8110608110408) <<< 64) + 0x1106081106081104)
  | 6, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xa1 : Nat) <<< 64) + 0x10d10101210000) <<< 64) + 0xe10100a100012101) <<< 64) + 0x8510108110600a1) <<< 64) + 0x8510100610108) <<< 64) + 0x110300610100a100) <<< 64) + 0x10d10008110400e1) <<< 64) + 0x8510000610000) <<< 64) + 0xa10100e101012101) <<< 64) + 0x811060811050021) <<< 64) + 0x1210108110101) <<< 64) + 0x210100e101081101) <<< 64) + 0x8110600610000a1) <<< 64) + 0x108510101210108) <<< 64) + 0x5101041103081101) <<< 64) + 0x811010021000811) <<< 64) + 0x108110601210100) <<< 64) + 0xe10100a101081106) <<< 64) + 0xe10110d1000061) <<< 64) + 0x1210110d10108) <<< 64) + 0x1101002101081105) <<< 64) + 0x610000610100a1) <<< 64) + 0x101210008110000) <<< 64) + 0xe101081104081104) <<< 64) + 0xa10100a10100e1) <<< 64) + 0x108110610d10110) <<< 64) + 0xd101006100012100) <<< 64) + 0xe1000811010851) <<< 64) + 0x108110400610108) <<< 64) + 0x1101006101081106)
  | 7, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x210010d1000061 : Nat) <<< 64) + 0xc010001210000) <<< 64) + 0x610110d101002100) <<< 64) + 0x121000121000121) <<< 64) + 0xc110000210000) <<< 64) + 0xa1000c5100081100) <<< 64) + 0x10010000a1000811) <<< 64) + 0x10c10000e10008) <<< 64) + 0x51010061010c9100) <<< 64) + 0xa10008110110d1) <<< 64) + 0x110910000610008) <<< 64) + 0x110010d10010d101) <<< 64) + 0xa10000e1000061) <<< 64) + 0xa10010d10000) <<< 64) + 0xa10000e100002100) <<< 64) + 0xe1000851000121) <<< 64) + 0xe10000610008) <<< 64) + 0x1100012100006101) <<< 64) + 0x8110000a1010021) <<< 64) + 0x10510000210001) <<< 64) + 0x2100085101012100) <<< 64) + 0x1091000c01000801) <<< 64) + 0x8110100e10101) <<< 64) + 0x210108510100e100) <<< 64) + 0x10d10100a10010d1) <<< 64) + 0xe10001210000) <<< 64) + 0xa100081100006100) <<< 64) + 0xa10100e1001091) <<< 64) + 0x8510100e10108) <<< 64) + 0x51000851010c8100) <<< 64) + 0x121010811011051) <<< 64) + 0x8110010c10000) <<< 64) + 0xa10010d100081101) <<< 64) + 0x210000e1000811) <<< 64) + 0x610008110001) <<< 64) + 0x210010d10010d100) <<< 64) + 0x10d1000061000061) <<< 64) + 0x610000e10101) <<< 64) + 0x2101100100002100) <<< 64) + 0x1210000a1000801) <<< 64) + 0x10510001210100) <<< 64) + 0xe10010d100002100) <<< 64) + 0xc01000c81000121) <<< 64) + 0x100a10010810010) <<< 64) + 0x910000a101101100) <<< 64) + 0x1001000121000411) <<< 64) + 0xc510010d10008) <<< 64) + 0x110010d10010d100)
  | 7, 1 => (((((((((((((((0xa10000 : Nat) <<< 64) + 0x610000a10100e101) <<< 64) + 0x8110000a10110d1) <<< 64) + 0xa10000210000) <<< 64) + 0xe10100e100081100) <<< 64) + 0x8110100210000a1) <<< 64) + 0xe10000610110) <<< 64) + 0xd101012100108100)
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 10 0 (CN1 s)
def CN2 : Nat → Nat
  | 4 => 3
  | 5 => 7
  | 6 => 68
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 4, 0 => (((0x6f6c8cb0 : Nat) <<< 64) + 0x388e83c6079db84b)
  | 5, 0 => (((((((0xcad6acb7 : Nat) <<< 64) + 0xab7bd8d29e5f170f) <<< 64) + 0x7ab6a78667810e25) <<< 64) + 0x369042aa01b4b5a1)
  | 6, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfffb4606ff8e8646 : Nat) <<< 64) + 0xfd36bfe3f9c93716) <<< 64) + 0xf762a826f570d443) <<< 64) + 0xf177a59df1156044) <<< 64) + 0xed949788e7033d3e) <<< 64) + 0xe0749d6bdcc17fe5) <<< 64) + 0xda6e6331d85f29e3) <<< 64) + 0xd4bcb1a1d180a0c2) <<< 64) + 0xcffbc63dcd87721c) <<< 64) + 0xcd6194b9c6830b98) <<< 64) + 0xc50adedebf19f244) <<< 64) + 0xbb20c39eb7b5676f) <<< 64) + 0xb4791e80b41c5d1a) <<< 64) + 0xb18e4f18ac7d1491) <<< 64) + 0xa4eaed41a18120f9) <<< 64) + 0xa0199b07910766d6) <<< 64) + 0x90b6d46c8c303dde) <<< 64) + 0x8b5d0d5386d46368) <<< 64) + 0x85fe793c82054a96) <<< 64) + 0x7c29678678ad29ec) <<< 64) + 0x69c2b90862e42fe7) <<< 64) + 0x60c42fb75c310863) <<< 64) + 0x59ad43745837d9bd) <<< 64) + 0x5652068b51337339) <<< 64) + 0x4db8ea60454b5e9c) <<< 64) + 0x3c32cbbb3b85cf89) <<< 64) + 0x38aabb54366c8f30) <<< 64) + 0x35408cc232e4b01e) <<< 64) + 0x30a7400029c8b6df) <<< 64) + 0x29bd347923eb7987) <<< 64) + 0x23cdda241ebf9f4f) <<< 64) + 0x1e113f171cd5be66) <<< 64) + 0x19debef009eafa9a) <<< 64) + 0x6d9cf270597c7c9)
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 4, 0 => (((((0x7510d42 : Nat) <<< 64) + 0x4814007510d42481) <<< 64) + 0x4007510d42481400)
  | 5, 0 => (((((((((((0x10d424813 : Nat) <<< 64) + 0x109515083000) <<< 64) + 0x194434813000000) <<< 64) + 0x214812010019443) <<< 64) + 0x4813000019443481) <<< 64) + 0x3000010d42481300)
  | 6, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x20480200000 : Nat) <<< 64) + 0x2806200000000) <<< 64) + 0x3806200000004250) <<< 64) + 0x8200000000480220) <<< 64) + 0x5301220000) <<< 64) + 0x5440e20000000) <<< 64) + 0x324c820000000515) <<< 64) + 0x8200000004340a2) <<< 64) + 0x58812000) <<< 64) + 0x28062000000) <<< 64) + 0x490d2000000003) <<< 64) + 0x806200000004340a) <<< 64) + 0x2000000002806200) <<< 64) + 0x304c0200000) <<< 64) + 0x2802200000000) <<< 64) + 0x3802200000005301) <<< 64) + 0x2200000000488120) <<< 64) + 0x280220000) <<< 64) + 0x5250020000000) <<< 64) + 0x5350020000000505) <<< 64) + 0x8200000004340a2) <<< 64) + 0x434062000) <<< 64) + 0x515002000000) <<< 64) + 0x5010d2000000050) <<< 64) + 0xa200000005000a) <<< 64) + 0x2000000001802200) <<< 64) + 0x2881200000) <<< 64) + 0x3881200000004) <<< 64) + 0x3406200000004350) <<< 64) + 0xc200000004340220) <<< 64) + 0x180220000) <<< 64) + 0x504c820000000) <<< 64) + 0x480a20000000544) <<< 64) + 0xc8200000000480e2) <<< 64) + 0x530812000) <<< 64) + 0x480a2000000) <<< 64) + 0x18812000000043) <<< 64) + 0x406200000005010d) <<< 64) + 0x2000000042481200) <<< 64) + 0x52500200000) <<< 64) + 0x43509200000004) <<< 64) + 0x500200000004340) <<< 64) + 0x2200000004348120) <<< 64) + 0x188120000) <<< 64) + 0x380a20000000) <<< 64) + 0x480620000000535) <<< 64) + 0x8200000000380a2) <<< 64) + 0x524022000) <<< 64) + 0x514c82000000) <<< 64) + 0x435092000000051) <<< 64) + 0x500200000000490d) <<< 64) + 0x200000000590d200)
  | 6, 1 => (((((0x48062000000043 : Nat) <<< 64) + 0x5092000000053081) <<< 64) + 0x2000000043481200)
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 9 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_00 roots_d5_00 8 s ws hint
  | 1 => checkCutEntry dom_d5_20 roots_d5_20 7 s ws hint
  | 2 => checkCutEntry dom_d5_10 roots_d5_10 6 s ws hint
  | 3 => checkCutEntry dom_d5_11 roots_d5_11 6 s ws hint
  | 4 => checkCutEntry dom_d5_30 roots_d5_30 6 s ws hint
  | 5 => checkCutEntry dom_d5_40 roots_d5_40 6 s ws hint
  | 6 => checkCutEntry dom_d5_41 roots_d5_41 6 s ws hint
  | 7 => checkCutEntry dom_d5_50 roots_d5_50 6 s ws hint
  | 8 => checkCutEntry dom_d5_01 roots_d5_01 5 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  checkCutEntry dom_d5_30 roots_d5_30 6 s ws 0 ||
  checkCutEntry dom_d5_11 roots_d5_11 6 s ws 0 ||
  checkCutEntry dom_d5_10 roots_d5_10 6 s ws 0 ||
  checkCutEntry dom_d5_20 roots_d5_20 7 s ws 0 ||
  checkCutEntry dom_d5_41 roots_d5_41 6 s ws 0 ||
  checkCutEntry dom_d5_50 roots_d5_50 6 s ws 0 ||
  checkCutEntry dom_d5_00 roots_d5_00 8 s ws 0 ||
  checkCutEntry dom_d5_40 roots_d5_40 6 s ws 0 ||
  checkCutEntry dom_d5_01 roots_d5_01 5 s ws 0
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 52 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold autoCut0 at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_01 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_40 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_00 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_50 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_41 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_20 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_10 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_11 _ hk
  exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_30 _ h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_63 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_00 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_01 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 21 0 = true)
private theorem z5_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 64 0 = true)
private theorem z5_64 : ∀ i, 64 ≤ i → i < 74 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 74 → Z 5 i = true := (range_split z5_0 z5_64)
private theorem z6_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 0 = true)
private theorem z6_64 : ∀ i, 64 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 64 = true)
private theorem z6_128 : ∀ i, 128 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 128 = true)
private theorem z6_192 : ∀ i, 192 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 192 = true)
private theorem z6_256 : ∀ i, 256 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 256 = true)
private theorem z6_320 : ∀ i, 320 ≤ i → i < 383 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 63 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 383 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_64 z6_128)) (range_split z6_192 (range_split z6_256 z6_320)))
private theorem z7_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 0 = true)
private theorem z7_64 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 64 = true)
private theorem z7_128 : ∀ i, 128 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 128 = true)
private theorem z7_192 : ∀ i, 192 ≤ i → i < 253 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 61 192 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 253 → Z 7 i = true := (range_split (range_split z7_0 z7_64) (range_split z7_128 z7_192))
private theorem z8 : ∀ i, 0 ≤ i → i < 29 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 29 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

def dom_7 : Nat := (1 <<< 128) - 1
def goal_7 : Nat := ((0xfffffffefffffffe : Nat) <<< 64) + (0xfffffcf8ff000000 : Nat)
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_7_x20 : Nat := ((0xf0f0f0f0f0f0f0f : Nat) <<< 64) + (0xf0f0f0f0f0f0f0f : Nat)
def goal_7_x20 : Nat := ((0xf0f0f0e0f0f0f0e : Nat) <<< 64) + (0xf0f0c080f000000 : Nat)
def roots_7_x20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def ms7to6 : List (Nat × Nat) := [
  (((0xf000f000f000f0 : Nat) <<< 192) + ((0xf000f000f000f0 : Nat) <<< 128) + ((0xf000f000f000f0 : Nat) <<< 64) + (0xf000f000f000f0 : Nat), 4),
  (((0xff000000ff00 : Nat) <<< 192) + ((0xff000000ff00 : Nat) <<< 128) + ((0xff000000ff00 : Nat) <<< 64) + (0xff000000ff00 : Nat), 8),
  (((0xffff0000 : Nat) <<< 192) + ((0xffff0000 : Nat) <<< 128) + ((0xffff0000 : Nat) <<< 64) + (0xffff0000 : Nat), 16),
  (((0xffffffff00000000 : Nat) <<< 128) + (0xffffffff00000000 : Nat), 32)
]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_7_x20 : Lower dom_7_x20 roots_7_x20 goal_7_x20 10 :=
  lower_iso ms7to6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_7 : Lower dom_7 roots_7 goal_7 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(xs256.getD 2 0 &&& dom_7, (32, 36))] (by decide) (by decide +kernel) low_7_x20

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem roots_7_bits : ∀ r : Fin 128, roots_7.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel

set_option maxRecDepth 40000 in
theorem dom_7_lt : ∀ r : Fin 128, dom_7.testBit r.val = true := by decide +kernel

theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_7 T)
    (hlow : Lower dom_7 roots_7 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_7, Avail mask256 roots_7 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_7 hfan 0 roots_7 roots_7 rfl hsup0
  set out := (execN C.gates roots_7).getD C.output 0
  have hout : out &&& dom_7 = T &&& dom_7 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_7_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_7 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_7_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_7).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_7)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_7.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h128 : dom_7 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le h128 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_7).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd7 : dom_7 &&& mask256 = dom_7 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_7 = T &&& dom_7 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_7, hd7, hout]
  have hnc_m : ¬ IsConst dom_7 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd7]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws7 : ∀ w ∈ ws, Avail dom_7 roots_7 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_7, hd7]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd7 hd7 hnc_m hrun (show NatReach dom_7 roots_7 0 roots_7 from rfl) hws7
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩], 17⟩

def targetF (x : Fin 7 → Bool) : Bool :=
  goal_7.testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 targetF 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem hT7 : ∀ r : Fin 128, goal_7.testBit r.val = targetF (pt7 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 targetF t → 11 ≤ t :=
  lower_to_circuit7 targetF goal_7 11 hT7 (by unfold IsConst; decide) low_7

end PEqualNP.Outside.V_meta_113129__k11_aux

theorem PEqualNP.Outside.V_meta_113129__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710300930663522435898277888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710300930663522435898277888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113129__k11_aux.upper, PEqualNP.Outside.V_meta_113129__k11_aux.lower⟩
