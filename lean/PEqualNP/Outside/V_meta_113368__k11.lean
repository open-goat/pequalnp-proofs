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

namespace PEqualNP.Outside.V_meta_113368__k11_aux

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
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_1 : Nat := 0x4040404000000000404040400000000
def goal_1 : Nat := 0xffffff00ffffff00ff000000ff000000
def roots_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_2 : Nat := 0x55005500000000005500550000000000
def goal_2 : Nat := 0xfcfcfcfcfcfcfcfccccc0000cccc0000
def roots_2 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_3 : Nat := 0x55550000000000005555000000000000
def goal_3 : Nat := 0xfcfcfcfcfcfcfcfccc00cc00cc00cc00
def roots_3 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_4 : Nat := 0x55555555000000005555555500000000
def goal_4 : Nat := 0xfcfcfc00fcfcfc00cc000000cc000000
def roots_4 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_5 : Nat := 0x55555555555555555555555555555555
def goal_5 : Nat := 0xfcfcfc0000000000cc00000000000000
def roots_5 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_6 : Nat := 0x8080808000000000808080800000000
def goal_6 : Nat := 0xffffff00ffffff00ff000000ff000000
def roots_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_7 : Nat := 0x8080808080808080808080808080808
def goal_7 : Nat := 0xffffff0000000000ff00000000000000
def roots_7 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_8 : Nat := 0x80008000800080008000800080008000
def goal_8 : Nat := 0xffffffffffff0000ffff000000000000
def roots_8 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_9 : Nat := 0x80808080808080808080808080808080
def goal_9 : Nat := 0xffffff00ffff0000ff00000000000000
def roots_9 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_10 : Nat := 0x88008800880088008800880088008800
def goal_10 : Nat := 0xfffffffff0f00000ffff000000000000
def roots_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_11 : Nat := 0x88880000888800008888000088880000
def goal_11 : Nat := 0xfffffffff0f0f0f0ff00ff0000000000
def roots_11 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_12 : Nat := 0x88888888888888888888888888888888
def goal_12 : Nat := 0xffffff00f0f00000ff00000000000000
def roots_12 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_13 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal_13 : Nat := 0xcccccc0000000000cc00000000000000
def roots_13 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_14 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def goal_14 : Nat := 0xffffff00ffff0000cc00000000000000
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_15 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal_15 : Nat := 0xfcfcfcfcf0f00000cccc000000000000
def roots_15 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_16 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal_16 : Nat := 0xfcfcfcfcf0f0f0f0cc00cc0000000000
def roots_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_17 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def goal_17 : Nat := 0xfcfcfc00fcfcfc00cc000000cc000000
def roots_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_18 : Nat := 0x88888888888888880000000000000000
def goal_18 : Nat := 0xffffff00f0f00000ffffff00f0f00000
def roots_18 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_19 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal_19 : Nat := 0xfcfcfc00f0f00000fcfcfc00f0f00000
def roots_19 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_20 : Nat := 0xa000a000a000a000a000a000a000a000
def goal_20 : Nat := 0xffffffffffff0000cccc000000000000
def roots_20 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_21 : Nat := 0xaa00aa00aa00aa000000000000000000
def goal_21 : Nat := 0xfcfcfcfcf0f00000fcfcfcfcf0f00000
def roots_21 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_22 : Nat := 0xaaaa000000000000aaaa000000000000
def goal_22 : Nat := 0xfcfcfcfcfcfcfcfccc00cc00cc00cc00
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_23 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal_23 : Nat := 0xfcfcfc00f0f00000cc00000000000000
def roots_23 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_24 : Nat := 0x30303030303030300000000000000000
def goal_24 : Nat := 0xffffff00aaaa0000ffffff00aaaa0000
def roots_24 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_25 : Nat := 0x30303030303030303030303030303030
def goal_25 : Nat := 0xffffff00aaaa00000000000000000000
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_26 : Nat := 0x33333333333333333333333333333333
def goal_26 : Nat := 0xf0f0f000a0a000000000000000000000
def roots_26 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_27 : Nat := 0xcccccccccccccccccccccccccccccccc
def goal_27 : Nat := 0xffffff00a0a00000ff00000000000000
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_28 : Nat := 0x4040404040404040404040404040404
def goal_28 : Nat := 0xffffff0000000000ff00000000000000
def roots_28 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_29 : Nat := 0x5050505050505050505050505050505
def goal_29 : Nat := 0xcccccc0000000000cc00000000000000
def roots_29 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_30 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def goal_30 : Nat := 0xffffff00aaaa0000ff00000000000000
def roots_30 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_31 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal_31 : Nat := 0xffffff00aaaa0000cc00000000000000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_32 : Nat := 0xff000000ff00000000000000000000
def goal_32 : Nat := 0xfcfcfcfca0a0a0a0fcfcfcfca0a0a0a0
def roots_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_33 : Nat := 0xff000000ff000000ff000000ff0000
def goal_33 : Nat := 0xfcfcfcfca0a0a0a00000000000000000
def roots_33 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_34 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_34 : Nat := 0xfcfc0000a0a000000000000000000000
def roots_34 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_35 : Nat := 0x55005500550055005500550055005500
def goal_35 : Nat := 0xfcfcfcfc00000000cccc000000000000
def roots_35 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_36 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def goal_36 : Nat := 0xffffffffa0a00000ffff000000000000
def roots_36 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_37 : Nat := 0xf000f000f000f000f000f000f000f000
def goal_37 : Nat := 0xffffffffaaaa0000cccc000000000000
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_38 : Nat := 0xf0000000f0000000f0000000f0000000
def goal_38 : Nat := 0xffffffffaaaaaaaacccccccc00000000
def roots_38 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_39 : Nat := 0xff000000ff000000ff000000ff000000
def goal_39 : Nat := 0xfcfcfcfca0a0a0a0cccccccc00000000
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_40 : Nat := 0xff000000ff0000000000000000000000
def goal_40 : Nat := 0xfcfcfcfca0a0a0a0fcfcfcfca0a0a0a0
def roots_40 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_41 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal_41 : Nat := 0xfcfcfcfca0a00000cccc000000000000
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_42 : Nat := 0x55550000555500005555000055550000
def goal_42 : Nat := 0xfcfcfcfc00000000cc00cc0000000000
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_43 : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal_43 : Nat := 0xfcfcfcfca0a0a0a0cc00cc0000000000
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_44 : Nat := 0x33333333333333330000000000000000
def goal_44 : Nat := 0xf0f0f000a0a00000f0f0f000a0a00000
def roots_44 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_45 : Nat := 0xcccccccccccccccc0000000000000000
def goal_45 : Nat := 0xffffff00a0a00000ffffff00a0a00000
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_46 : Nat := 0xffffffffffffffff0000000000000000
def goal_46 : Nat := 0xfcfcfc00a0a00000fcfcfc00a0a00000
def roots_46 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def goal_47 : Nat := 0xffffffffa0a0a0a0ff00ff0000000000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_48 : Nat := 0xc0c00000c0c00000c0c00000c0c00000
def goal_48 : Nat := 0xffffffffaaaaaaaaff00ff0000000000
def roots_48 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_49 : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def goal_49 : Nat := 0xffffffffaaaaaaaacc00cc0000000000
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_50 : Nat := 0xff00ff00ff00ff0000000000000000
def goal_50 : Nat := 0xfcfc0000a0a00000fcfc0000a0a00000
def roots_50 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_51 : Nat := 0xff00ff00ff00ff000000000000000000
def goal_51 : Nat := 0xfcfcfcfca0a00000fcfcfcfca0a00000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_52 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_52 : Nat := 0xfcfcfc00a0a00000cc00000000000000
def roots_52 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_1
def pairsG : List (Nat × Nat) := [(50, 58), (98, 106), (42, 58), (98, 114), (42, 106), (50, 114)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3f
def pool6G : List Nat := [55157621680698]
def xsM : List Nat := roots_1.map (· &&& dom_1)
def goalM : Nat := goal_1 &&& dom_1
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9f61fee2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x40404040000000000000000000000000404000000000000040400000000000004000400000000000400040000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa0000002100000014
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a0000002d00000017
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 1) <<< 8) ||| ((v >>> 2) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 7) <<< 8) ||| ((v >>> 4) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 2048)) 1 (i % 2048)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_1 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_1 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_1 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_1 == dom_1) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_1 goalM u ys) : RunD dom_1 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_1 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool :=
  scr dom_1 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_1 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_1 roots_1 goal_1 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_1 goal_1 := by
    have h0 : isConstB dom_1 goal_1 = false := by decide +kernel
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

end S_1

theorem low_1 : Lower dom_1 roots_1 goal_1 4 := S_1.noCircuit

namespace S_2
def pairsG : List (Nat × Nat) := [(56, 58), (60, 62), (104, 106), (120, 122), (104, 108), (120, 124), (42, 58), (46, 62), (42, 106), (44, 108), (46, 110), (60, 124)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_2.map (· &&& dom_2)
def goalM : Nat := goal_2 &&& dom_2
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x74aaa717
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55005500000000000000000000000000550000000000000055000000000000005000500000000000500050000000000044004400000000004400440000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0000082b00000e82000005c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf3c000008eb00000eb2000005cf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 1) <<< 8) ||| ((v >>> 2) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 1) ||| (((v >>> 1) &&& 7) <<< 8) ||| ((v >>> 4) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 2048)) 1 (i % 2048)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_2 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_2 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_2 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_2 == dom_2) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_2 goalM u ys) : RunD dom_2 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_2 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def RootG (s : Nat) : Bool :=
  scr dom_2 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 1 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_2 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_2 roots_2 goal_2 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_2 goal_2 := by
    have h0 : isConstB dom_2 goal_2 = false := by decide +kernel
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

end S_2

theorem low_2 : Lower dom_2 roots_2 goal_2 4 := S_2.noCircuit

def isoMv_3 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_3 : Lower dom_3 roots_3 goal_3 4 :=
  lower_iso isoMv_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2

namespace S_4
def pairsG : List (Nat × Nat) := [(56, 58), (60, 62), (104, 106), (112, 114), (120, 122), (104, 108), (112, 116), (120, 124), (50, 58), (54, 62), (98, 106), (100, 108), (102, 110), (42, 58), (46, 62), (98, 114), (100, 116), (102, 118), (42, 106), (44, 108), (46, 110), (50, 114), (52, 116), (54, 118), (60, 124)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [55157621680698, 59572915433022]
def xsM : List Nat := roots_4.map (· &&& dom_4)
def goalM : Nat := goal_4 &&& dom_4
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xcdeee1258d660fcb5edae5510d7fb8af
  | 6, 0 => 0x3bde8ad2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550000000000000055000000000000000000000000000000555555550000000055550000000000005555000000000000555500000000000000000000000000005555555500000000000000000000000055005500000000005500550000000000505050500000000050505050000000004444444400000000444444440000000000005555000000000000555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4216386063217532146560432105
  | 6, 0, 0 => 0x463215
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x100009301fc630301e003db000000d800039cfc011c60b701db5a0200b6f700001ffc24
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x10063930000630301e3e3db01e380d801ff9cfc011c7fb701db5ae200b6f71f001c1c24
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbe8d5a9e14a260157
  | 5, 0 => 0xaabbe27b5e5a67763656f6473f030d3bde8a3aca172de4e6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1a
  | 5, 0 => 0x1004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 1) <<< 8) ||| ((v >>> 3) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 7) <<< 8) ||| ((v >>> 5) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_1 roots_1 4 s ws hint
  | 1 => checkCutEntry dom_2 roots_2 4 s ws hint
  | 2 => checkCutEntry dom_3 roots_3 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 1024)) 2 (i % 1024)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_4 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_3 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_4 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_4 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_4 == dom_4) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_4 goalM u ys) : RunD dom_4 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_4 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
def RootG (s : Nat) : Bool :=
  scr dom_4 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_4 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_4 roots_4 goal_4 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_4 goal_4 := by
    have h0 : isConstB dom_4 goal_4 = false := by decide +kernel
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

end S_4

theorem low_4 : Lower dom_4 roots_4 goal_4 7 := S_4.noCircuit

theorem low_5 : Lower dom_5 roots_5 goal_5 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55555555000000005555555500000000, 26, 58)] (by decide +kernel) (by decide +kernel) low_4

def isoMv_6 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1)]
theorem low_6 : Lower dom_6 roots_6 goal_6 4 :=
  lower_iso isoMv_6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_7 : Lower dom_7 roots_7 goal_7 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808000000000808080800000000, 27, 59)] (by decide +kernel) (by decide +kernel) low_6

def isoMv_8 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_8 : Lower dom_8 roots_8 goal_8 4 :=
  lower_iso isoMv_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_9 : Lower dom_9 roots_9 goal_9 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80008000800080008000800080008000, 55, 63)] (by decide +kernel) (by decide +kernel) low_8

theorem low_10 : Lower dom_10 roots_10 goal_10 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80008000800080008000800080008000, 91, 95)] (by decide +kernel) (by decide +kernel) low_8

def isoMv_11 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_11 : Lower dom_11 roots_11 goal_11 4 :=
  lower_iso isoMv_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2

namespace S_12
def pairsG : List (Nat × Nat) := [(83, 87), (91, 95), (51, 59), (55, 63), (99, 107), (103, 111), (43, 59), (47, 63), (71, 87), (79, 95), (99, 115), (103, 119), (27, 59), (31, 63), (75, 107), (79, 111), (83, 115), (91, 123), (23, 87), (31, 95), (43, 107), (47, 111), (51, 115), (55, 119)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xffffff
def pool6G : List Nat := [51811523190591, 56261445118779, 60676738871103]
def xsM : List Nat := roots_12.map (· &&& dom_12)
def goalM : Nat := goal_12 &&& dom_12
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7d7f01373d584dfb
  | 6, 0 => 0x5319edf7
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000088880000888800008888888888880000000088888888000000008800880088008800880088008800880080808080808080808080808080808080888888888888888800000000000000008888000088880000888800008888000088880000888800000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xac796c6886
  | 6, 0, 0 => 0x2a635
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 22
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30cff000f00cfc003af2c200acaba80003cf3300cf300f00030003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30c03000f3fcfc003af2fe00acabab00ffcf3300cf3fcf00cf0f03
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x2bb5e2
  | 5, 0 => 0xcca38dad44bcaa49466b6c2959d6af5319ed5109cb4636a043528836c7df29e073
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3
  | 5, 0 => 0xe2880111
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 7) ||| (((v >>> 3) &&& 1) <<< 8) ||| ((v >>> 4) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 7) ||| (((v >>> 3) &&& 7) <<< 8) ||| ((v >>> 6) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 1 => checkCutEntry dom_9 roots_9 5 s ws hint
  | 2 => checkCutEntry dom_10 roots_10 5 s ws hint
  | 3 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 4 => checkCutEntry dom_6 roots_6 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 682)) 3 (i % 682)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_12 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_12 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_12 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_12 == dom_12) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_12 goalM u ys) : RunD dom_12 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_12 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
def RootG (s : Nat) : Bool :=
  scr dom_12 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_12 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_12 roots_12 goal_12 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_12 goal_12 := by
    have h0 : isConstB dom_12 goal_12 = false := by decide +kernel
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

end S_12

theorem low_12 : Lower dom_12 roots_12 goal_12 7 := S_12.noCircuit

theorem low_13 : Lower dom_13 roots_13 goal_13 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080808080808080808, 57, 59)] (by decide +kernel) (by decide +kernel) low_7

theorem low_14 : Lower dom_14 roots_14 goal_14 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80808080808080808080808080808080, 61, 63)] (by decide +kernel) (by decide +kernel) low_9

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088008800880088008800, 57, 59)] (by decide +kernel) (by decide +kernel) low_10

theorem low_16 : Lower dom_16 roots_16 goal_16 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88880000888800008888000088880000, 57, 59)] (by decide +kernel) (by decide +kernel) low_11

def isoMv_17 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1)]
theorem low_17 : Lower dom_17 roots_17 goal_17 7 :=
  lower_iso isoMv_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_4

def isoMv_18 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_18 : Lower dom_18 roots_18 goal_18 4 :=
  lower_iso isoMv_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2

theorem low_19 : Lower dom_19 roots_19 goal_19 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888888888880000000000000000, 105, 107)] (by decide +kernel) (by decide +kernel) low_18

theorem low_20 : Lower dom_20 roots_20 goal_20 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x80008000800080008000800080008000, 61, 63)] (by decide +kernel) (by decide +kernel) low_8

def isoMv_21 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_21 : Lower dom_21 roots_21 goal_21 4 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2

def isoMv_22 : List (Nat × Nat) := [(0x5555555555555555555555555555555555555555555555555555555555555555, 1), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_22 : Lower dom_22 roots_22 goal_22 4 :=
  lower_iso isoMv_22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2

namespace S_23
def pairsG : List (Nat × Nat) := [(57, 59), (61, 63), (105, 107), (113, 115), (121, 123), (81, 85), (83, 87), (89, 93), (91, 95), (105, 109), (113, 117), (121, 125), (51, 59), (55, 63), (99, 107), (101, 109), (103, 111), (43, 59), (47, 63), (69, 85), (71, 87), (77, 93), (79, 95), (99, 115), (101, 117), (103, 119), (27, 59), (31, 63), (75, 107), (77, 109), (79, 111), (83, 115), (91, 123), (21, 85), (23, 87), (29, 93), (31, 95), (43, 107), (45, 109), (47, 111), (51, 115), (53, 117), (55, 119), (61, 125)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [51811523190591, 56261445118779, 60676738871103]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 5 => 4
  | 6 => 19
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9c1c42599158d6d15e7f96af08d72f95
  | 6, 0 => 0xe13f7aa6dea100bdd7609a0dc52ae08eadec2f139dc67f3697e4eef0933d8b3f81b832f36042decf500a65274eddc3dd4c5bfce52d0ac2481f160b470dc6d0cd0a39da2f059feb1800f88767
  | 7, 0 => 0xf39345edda1d25bed575c20dabb8bc24aa8c1ada614e4215476df48e32cd258a20d9378b16a7829410e2a53f
  | 8, 0 => 0x35cb7cbb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaaa0a0a0a0a0a0a0a000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000aaaa0000aaaa0000aaaa0000aaaa0000aaaaaa0000000000aa00aa0000000000aa000000aa000000aa000000aa000000aa00aa00aa00aa000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00aaaaaaaa00000000aaaa000000000000aaaaaaaa00000000aaaaaaaa00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a088888888888888888888888888888888aaaa0000aaaa00000000000000000000aa00aa00aa00aa00aa000000aa000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa00008888888888888888888800008888000000aa00aa00aa00aa00aa00aa00aa00aaaaaaaa00aaaaaa00aa00aa00aa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1896a0a5883120e1601862095404188205
  | 6, 0, 0 => 0x11425ba2c0228c265180430c530b008612dcf602c86135ec020c4b50180430d6a9310c272d4172096e5190e0228628b188312d41838086189ec620c463a82e41894859dc045184e63008a309ac6
  | 6, 0, 1 => 0x4188c8585c0b20c517b00c312d456
  | 7, 0, 0 => 0x590c313d8045184b7301645184d6218625a82eb20c4a321c045186263114312cc77590c3129ee0591431458861896a9b91461896c7
  | 8, 0, 0 => 0x164518626
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 39
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe6f7fb00300000f1ffff9ffff00000515ded17140000007068399f468000008f9fc660fff000000e073ffc20400000000637980000000012194825ffd00000ffe0c06300300000001f3f9cffc00000f1f8c003dfb000008e000060e1f000008190c0009930000000170600b94000008f97c660b9700000f000381fe1f00000fe00387fe1f00000ede6b7da002000005b5ded771400000000180000df8000008197c600b97
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xede6f7fbfe300000fffffffffff000005b5ded7715f000007068398046800000fffffffffff000000e07001c20400000ede63798fe0000001219482501d000000000c06300300000ffff3f9cffc00000f1f8ffe3dfb00000fe1ff87fe1f000008190c663993000008f97061cb94000008f97c67fb9700000fe1ff87fe1f00000fe1ff87fe1f00000ede6b7dafe2000005b5ded7715f00000f1f83f80df8000008f97c67fb97
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 22
  | 6 => 66
  | 7 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdfd19caa13d3a26ddc8e2a05436695
  | 5, 0 => 0xfa5656e9b335e55eb2c83de1bc4799bacbe8b86b929db97696f63e8ba1588814627bb24352fcfb48110f4218283f5b9c2609db22f4d61f18850e59110e13f9049487
  | 6, 0 => 0xf9840af8a7bdef6166ef14d1df319cdd005edb5a3eda8a39d66fcdd59147d52fd0d47d17ca2c13c0837cbcf9adbc1b27bb54dbbaf92bb960acb85249b83c9fb773c3b76410b71d82b0cd33afa092af551caeec5caab6d79a6e5d925b539126559076ee8e95438d68a28af23482696981a66a733759732b5468304a6662b96388e66294385e3fb553a69e4db6924d5ae24c826b442ac9434c43411ee43c883e35cb7c33aceb2f23cc2a4a7c2a357b2502592009dc1bbbf918326e04825c03b5bf02d73900bf63
  | 7, 0 => 0xfb7506f6d65eecd4acdfbfd1d7231cd2cf33d2cdf0c6bfddc3dea1c2fb759cc23a9880be90953e80b0b067ba4164d3dd5e40ec566807563bfe41c98d3adff33a6687385e4636e8af35cb7c2f7db518a80417c97e17033212f0de094750085f3207602e07257b03b7ce
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x800240080020009
  | 5, 0 => 0x100040018004002400800180040018004001000600180040018004001800900200060018006
  | 6, 0 => 0x86d41d509421b5825400480400d507541d5000e010000c00782560958040006000c0d500100d58654003865591584c00d064540010006095001a195645400300081500010001804025501400040018002844000684542550954004424000000220958456115825611086d400400101550556195
  | 7, 0 => 0x20000005000000000040030014000000c000000800200140000000000000000500040050014002000400000140050014000000000300040030000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 15) ||| (((v >>> 4) &&& 1) <<< 8) ||| ((v >>> 5) <<< 12)
def CN2 : Nat → Nat
  | 4 => 3
  | 5 => 8
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 4, 0 => 0xebb3b708d72f087eb5
  | 5, 0 => 0xa2daf681b832815fb980a3067633ce6557556494ba1ab27b
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 4, 0 => 0xc421a8635c22128430c421a8635
  | 5, 0 => 0x21a86250028884a00029086a50021a86250021a86250028086a50029086a50028086a5
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 4 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 15) ||| (((v >>> 4) &&& 7) <<< 8) ||| ((v >>> 7) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_12 roots_12 7 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 6 s ws hint
  | 2 => checkCutEntry dom_14 roots_14 6 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 4 => checkCutEntry dom_16 roots_16 5 s ws hint
  | 5 => checkCutEntry dom_17 roots_17 7 s ws hint
  | 6 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 7 => checkCutEntry dom_20 roots_20 5 s ws hint
  | 8 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 9 => checkCutEntry dom_22 roots_22 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 146)) 14 (i % 146)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 56)) 36 (i % 56))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_23 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 19 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 19 → Z 6 i = true := (range_split z6_0 z6_16)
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
def RootG (s : Nat) : Bool :=
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 9 := S_23.noCircuit

def isoMv_24 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_24 : Lower dom_24 roots_24 goal_24 4 :=
  lower_iso isoMv_24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2

theorem low_25 : Lower dom_25 roots_25 goal_25 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030300000000000000000, 21, 85)] (by decide +kernel) (by decide +kernel) low_24

theorem low_26 : Lower dom_26 roots_26 goal_26 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 81, 85)] (by decide +kernel) (by decide +kernel) low_25

theorem low_27 : Lower dom_27 roots_27 goal_27 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888888888888888888888888888, 86, 87)] (by decide +kernel) (by decide +kernel) low_12

theorem low_28 : Lower dom_28 roots_28 goal_28 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404000000000404040400000000, 26, 58)] (by decide +kernel) (by decide +kernel) low_1

theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040404040404040404, 56, 58)] (by decide +kernel) (by decide +kernel) low_28

def isoMv_30 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_30 : Lower dom_30 roots_30 goal_30 7 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12

theorem low_31 : Lower dom_31 roots_31 goal_31 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0, 60, 62)] (by decide +kernel) (by decide +kernel) low_30

def isoMv_32 : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_32 : Lower dom_32 roots_32 goal_32 4 :=
  lower_iso isoMv_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2

theorem low_33 : Lower dom_33 roots_33 goal_33 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00000000000000000000, 21, 85)] (by decide +kernel) (by decide +kernel) low_32

theorem low_34 : Lower dom_34 roots_34 goal_34 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff0000, 69, 85)] (by decide +kernel) (by decide +kernel) low_33

theorem low_35 : Lower dom_35 roots_35 goal_35 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55005500000000005500550000000000, 26, 58)] (by decide +kernel) (by decide +kernel) low_2

theorem low_36 : Lower dom_36 roots_36 goal_36 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88008800880088008800880088008800, 94, 95)] (by decide +kernel) (by decide +kernel) low_10

theorem low_37 : Lower dom_37 roots_37 goal_37 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000a000a000a000a000, 92, 93)] (by decide +kernel) (by decide +kernel) low_20

def isoMv_38 : List (Nat × Nat) := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_38 : Lower dom_38 roots_38 goal_38 4 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2

theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0000000f0000000f0000000, 89, 93)] (by decide +kernel) (by decide +kernel) low_38

def isoMv_40 : List (Nat × Nat) := [(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_40 : Lower dom_40 roots_40 goal_40 4 :=
  lower_iso isoMv_40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2

namespace S_41
def pairsG : List (Nat × Nat) := [(92, 93), (94, 95), (56, 58), (57, 59), (60, 62), (61, 63), (104, 106), (105, 107), (120, 122), (121, 123), (89, 93), (91, 95), (104, 108), (105, 109), (120, 124), (121, 125), (42, 58), (43, 59), (46, 62), (47, 63), (77, 93), (79, 95), (26, 58), (27, 59), (30, 62), (31, 63), (74, 106), (75, 107), (76, 108), (77, 109), (78, 110), (79, 111), (90, 122), (91, 123), (92, 124), (94, 126), (29, 93), (31, 95), (42, 106), (43, 107), (44, 108), (45, 109), (46, 110), (47, 111), (60, 124), (61, 125)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [51811523190591]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe1dd8976
  | 4, 0 => 0xd52dd61569073efb
  | 5, 0 => 0x5c578b9a2d733e9c229fa01f
  | 6, 0 => 0xe70b9fc0cabdd2c47f617bf35c876f3b5868acf5549484a5480623162ddbf91013fe60cd
  | 7, 0 => 0x6b10136f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00000000000000000000000000ff00ff0000000000ff00ff000000000000000000ff00ff00ff00ff00ff00000000000000ff00000000000000aa000000aa000000aa000000aa0000000000ff000000ff000000ff000000ff00cc00cc00cc00cc00cc00cc00cc00cc00f000f000f000f000f000f000f000f000ff00ff0000000000ff00ff0000000000ff00ff00ff00ff000000000000000000cc00cc0000000000cc00cc0000000000f000f000f000f0000000000000000000ff000000ff000000ff000000ff000000aa00aa00aa00aa00aa00aa00aa00aa00ff00ff00000000000000000000000000fc00fc00f000f000cc00cc0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x327605325145
  | 5, 0, 0 => 0x327564639247163825616
  | 6, 0, 0 => 0x38926717073896f607392646063892e6073892d6689273c706382756067893b6067892a6
  | 7, 0, 0 => 0x6738926
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 32
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2a830ae800000003ffff00c0300003ff003cf003c000030000000c33c0000203202808e2800000fc0fc3f30c000000cebcfef080200003f3cf33c003300003fc0000ff3fc0000000ffc30ffc300000cc0000f00000000000cf03000030000303f03c0cf3f00002ab2aabaaea8000000000000f3c000000cccf03f0003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2ab2a830ae830000003000300c030000000003cf003c0000300f03cfc33c0000203202ba8e2b00000fc0fc0030c000000cebcfef0bfe00003f3cf33cfc3300003fcfffcff3fc00003ffffc30ffc300000ccbcfcf03fc00003f3cf030fc030000303f03ffcf3f00002ab2aabaaeab00003fcffc00f3c000003fffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 20
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb46395303c9c
  | 5, 0 => 0xe9d4fdceb057a7b3e2a7376f9766f682b9c88260ef7e5ab278cf9568bba564433652e4a045367f422d613315202e075c2828cb1459c10ad20800f0d5
  | 6, 0 => 0xeaf92ae8e351dfd0b1dc1b4aca415fba893681a315787b0f6b1013561f114725c83ebd7e3886cc329e132219431862a9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xb08c
  | 5, 0 => 0x2001000ac09625b12c008005002801581280a0028019896000002800000b08c
  | 6, 0 => 0x80100000020008010006003000800c0060020028018000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 7) ||| (((v >>> 3) &&& 1) <<< 8) ||| ((v >>> 4) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 7) ||| (((v >>> 3) &&& 7) <<< 8) ||| ((v >>> 6) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 2 => checkCutEntry dom_36 roots_36 6 s ws hint
  | 3 => checkCutEntry dom_37 roots_37 6 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 5 => checkCutEntry dom_2 roots_2 4 s ws hint
  | 6 => checkCutEntry dom_40 roots_40 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 157)) 13 (i % 157)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_41 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_40 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_41 == dom_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
def RootG (s : Nat) : Bool :=
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 8 := S_41.noCircuit

theorem low_42 : Lower dom_42 roots_42 goal_42 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55550000000000005555000000000000, 26, 58)] (by decide +kernel) (by decide +kernel) low_3

namespace S_43
def pairsG : List (Nat × Nat) := [(84, 85), (86, 87), (92, 93), (94, 95), (56, 58), (57, 59), (60, 62), (61, 63), (112, 114), (113, 115), (120, 122), (121, 123), (81, 85), (83, 87), (89, 93), (91, 95), (112, 116), (113, 117), (120, 124), (121, 125), (50, 58), (51, 59), (54, 62), (55, 63), (26, 58), (27, 59), (30, 62), (31, 63), (82, 114), (83, 115), (84, 116), (86, 118), (90, 122), (91, 123), (92, 124), (94, 126), (21, 85), (23, 87), (29, 93), (31, 95), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (60, 124), (61, 125)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xccadff19
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff00000000000000000000ffff000000000000ffff000000000000ff000000ff000000ff000000ff000000f0f00000f0f00000f0f00000f0f00000cccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00fff0f0000ff0000ff0ff00000c0cf0f0cccfc0000fcfcccc000cf000033abbff0a00a0000aaf22aaafaa0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00fff0f0000ff0fffff0ff00000c0cf0ffcccfc0000fcfccccff0cf000033abbff0affa0000aaf22aaafaaf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xccadffb591638e915124ccb203615e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x48
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 1) <<< 8) ||| ((v >>> 3) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 7) <<< 8) ||| ((v >>> 5) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_42 roots_42 5 s ws hint
  | 1 => checkCutEntry dom_16 roots_16 5 s ws hint
  | 2 => checkCutEntry dom_3 roots_3 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 1024)) 2 (i % 1024)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_43 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_3 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
def RootG (s : Nat) : Bool :=
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

theorem low_44 : Lower dom_44 roots_44 goal_44 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030300000000000000000, 81, 85)] (by decide +kernel) (by decide +kernel) low_24

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888888888880000000000000000, 86, 87)] (by decide +kernel) (by decide +kernel) low_18

namespace S_46
def pairsG : List (Nat × Nat) := [(84, 85), (86, 87), (92, 93), (94, 95), (104, 106), (105, 107), (112, 114), (113, 115), (120, 122), (121, 123), (81, 85), (83, 87), (89, 93), (91, 95), (104, 108), (105, 109), (112, 116), (113, 117), (120, 124), (121, 125), (98, 106), (99, 107), (100, 108), (101, 109), (102, 110), (103, 111), (69, 85), (71, 87), (77, 93), (79, 95), (98, 114), (99, 115), (100, 116), (101, 117), (102, 118), (103, 119), (74, 106), (75, 107), (76, 108), (77, 109), (78, 110), (79, 111), (82, 114), (83, 115), (84, 116), (86, 118), (90, 122), (91, 123), (92, 124), (94, 126)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8f50d969
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff000000000000000000000000ffff0000ffff00000000000000000000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f00000000000000000cccccccccccccccc0000000000000000aaaaaaaaaaaaaaaa0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc3ffc3f00003fc00000f3fcf0003c3f0300cf33c000333cf3fc0000f0002ef3ceb30280a00008aaabeaabea0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffc3ffc3f00003fc0ffc0f3fcf0003c3f033fcf33c000333cf3fcffc0f0002ef3ceb302bfa00008aaabeaabeaf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 1 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8f50d97f117d55a9b52d7eb924c563
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x36
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 1) <<< 8) ||| ((v >>> 3) <<< 12)
def CN2 : Nat → Nat
  | _ => 0
def CH2 : Nat → Nat → Nat
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 1 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 3) ||| (((v >>> 2) &&& 7) <<< 8) ||| ((v >>> 5) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 1 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 3 => checkCutEntry dom_32 roots_32 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 1024)) 2 (i % 1024)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_46 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
def RootG (s : Nat) : Bool :=
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 7 := S_46.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88880000888800008888000088880000, 86, 87)] (by decide +kernel) (by decide +kernel) low_11

def isoMv_48 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_48 : Lower dom_48 roots_48 goal_48 4 :=
  lower_iso isoMv_48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2

theorem low_49 : Lower dom_49 roots_49 goal_49 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c00000c0c00000c0c00000, 60, 62)] (by decide +kernel) (by decide +kernel) low_48

theorem low_50 : Lower dom_50 roots_50 goal_50 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00000000000000000000, 69, 85)] (by decide +kernel) (by decide +kernel) low_32

theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa000000000000000000, 92, 93)] (by decide +kernel) (by decide +kernel) low_21

namespace S_52
def pairsG : List (Nat × Nat) := [(84, 85), (86, 87), (92, 93), (94, 95), (56, 58), (57, 59), (60, 62), (61, 63), (104, 106), (105, 107), (112, 114), (113, 115), (120, 122), (121, 123), (81, 85), (83, 87), (89, 93), (91, 95), (104, 108), (105, 109), (112, 116), (113, 117), (120, 124), (121, 125), (50, 58), (51, 59), (54, 62), (55, 63), (98, 106), (99, 107), (100, 108), (101, 109), (102, 110), (103, 111), (42, 58), (43, 59), (46, 62), (47, 63), (69, 85), (71, 87), (77, 93), (79, 95), (98, 114), (99, 115), (100, 116), (101, 117), (102, 118), (103, 119), (26, 58), (27, 59), (30, 62), (31, 63), (74, 106), (75, 107), (76, 108), (77, 109), (78, 110), (79, 111), (82, 114), (83, 115), (84, 116), (86, 118), (90, 122), (91, 123), (92, 124), (94, 126), (21, 85), (23, 87), (29, 93), (31, 95), (42, 106), (43, 107), (44, 108), (45, 109), (46, 110), (47, 111), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (60, 124), (61, 125)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfffffffffffffffffffff
def pool6G : List Nat := [51811523190591, 55157621680698, 56261445118779, 59572915433022, 60676738871103]
def xsM : List Nat := roots_52.map (· &&& dom_52)
def goalM : Nat := goal_52 &&& dom_52
def NN : Nat → Nat
  | 3 => 4
  | 4 => 19
  | 5 => 41
  | 6 => 121
  | 7 => 291
  | 8 => 268
  | 9 => 29
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe6e52f47c3836d774981acde223d531c
  | 4, 0 => 0xf7cbe384f630c7c5efe405adee0d3d0ae7b37621a8ff0c8497bac72882a39e517d8631a86959dd77514284e55031295a44a79c553e96bc7a390c371b24744b1e1db9068f1d5af8cb154804b5
  | 5, 0 => 0xfeaa6086fe5de680f05a264ee9df6247d50b2487c7303834c674c05bbbeacfd2b0c38131b02965e2afb0d630a8ee12b9a1b63a529c5e0d7e9c33b9468c80d30c8a36d56289a90d5e89307dac83f5476a7c6d6da87754449f6ae126db62a675a656ffd56255ed1524551b8bc151bd8b594b8bd39a4b81fcec4857cf994423b90642e76c1d3f4f17cb2e9b333d2468830b22ada3f721b2cd282129cf5018f3a99800cd0cf6
  | 6, 0 => 0x8a404c2c898390a582cb976e7f8672ae7ecb7fab7df1358a7d256c6a7a4f2678797ae1b17687586475ed940370571ff36dc6e66568c2dfab67d056d066e6de9563e4ddf9631b328e5de0670f5d67d75d59909b4b57632de45717c59d56da300c555a97c854b9f46952fd4491529142a7524bda1851121a9850998ae64dedd51a4c49a7314b8b9e50494e96fd4942a3644232c89e3ff74b3c3f94fcae3f3e1e003b96a0e836f53c66365537c4364602ee348c20d33173a4352a246ed52026ad201ff918a51f8088f31d56225e1898280813fab6d212f62ab6126344af114004e20f16fb550ec867210a3184870a2f024c060dc4a10495d92002d28cee0184a195
  | 6, 1 => 0xfdf4a789fbf95337fbf68dacfbb4b592faf93db9f6b22716f6044077f5d78a13ed4fe0a9ec3fe5f6ec3d206beaec39f0ea1481d8e74f41dfe728de21e6110092e53d3909e28a3bb9deaaa06bdea7dae0db044911daf6f65dd9fa6539d7995a85d772076dd0e28adccf71a7dfc7ec58a8c6487a51c4eb3e84c126144dbee0de68ba18a3ceb802d86fb779da97b5d908f7b37d4853afdb4d13ae0b1eb2ad928f00abe0eab7ab1b7e79ab053593a6904cbda2dc21cf9f9ed6f99e0b6ae59d43a1ad9ce2c6979bac2f8a9ba969ff9aa2d6cf9a2a471d967d07fb9658cc05913d1e6e8f7e85f4
  | 7, 0 => 0x3a12801f39c3ebeb388cd0873844886a3841150a3823a33e378e1405372e54cc36b585e2352d0951352a87163523bd5135146f913505b63934d7d74b345b762c33153461328181fc2fa98a592f915dea2f3605002ea2529b2cc663a72b4f1f4e29990f4126c89c58262cce4c262a02d823daaaca227eed502177fe5e1f7209a11c9b82401c748d341ae69e2419c2d881190d62d6173b6ac016b96edf15e7beba1596873b152e337515245098150d8963137577b1136cb7c3110c855c10b4a9cd0fdc72e50e53a81e0e150fb00c0d50d00b0bcbd809717e6807534d4605f27b27058b0cfc0456ab7303fd3d67034829b802f40cd002941f4d026b0ef800b52983
  | 7, 1 => 0x708c04e06fb99b076de78ef06ca2f2a26c68b0dc6aea4d066a71bd5469a9a1f7671f0b74669225b2665459e0662ab7876620dbfc65f8219365e6747365e3aee865d41fcc65c90ccd6574781f655ca04e64c897656150bc8e614187b8609310ee5f7585255f0b17885e9287d65e15d4c05ddd122b5dbaea565d9e0d7f5cdf973d5c759f385c3139435bb5aa9359fde2ca58de09b15821f3d656650c9954ab2a7e543448ec533c5098500371b34e4888c44de93e584d7353e94d05dc574c6437ef4ae38f754a1511f049d394c249d0cf3748471d1646e7c20d445e0ad8428bfec1425cbab841fe40163f6e21d43df1af803d8a41553d76b57e3c3e4f373c3b89ac
  | 7, 2 => 0xa4d3afe8a4c9cd0ba476667ba26d564ba102e92ea03995409f361b5e9e103f359d8277089d0baa739cd1cccc9abd2e65992298359916efcd98848f9f9879715f987606ad981f8bc4980bffed97fff7a597bb0c79979fafec97014a57967f034293d1fa3b93317d5f9318381992cbdb9a92b8edad91462c02903197728fb907c08f0e14ce8eef412e8a2f5261885e78c287ef607b87930151877f0cbd875bae16872d7d8586cc72ee86c9ad638687d5498647bd1d84e0a4b382688dbc81e3ab3c80c3d5ef7e501ce37d8cc7717d5c7fdc7d475ee27d1437bf7cdac3b17b57b2a27929a614776d562d7759196a7755539a747bc89a73a2ad4571d1ec5d71545458
  | 7, 3 => 0xdc8abbcedc203b73dad6d1ddd7a4dddfd6dc6f81d615db57d600ba5dd40d082cd3bef083d3bbcba1d39c51fed18bd187d030ace8d02de75dcf7d6142cf007eb0cdd7a699ccd76c62cc478247cb214f4fcb176c72cadd4963ca56512fca01c9b7c945605bc811a0bec7383d11c5938544c4a1cf13c2fb2b7ac1788cc5c0773fa7c0747a1cbfd866efbf5f408abe001364bde0dd51bc40f28bbb23dc22ba8f6825ba554d73b9375b9fb9147b69b75014ccb6d0dfbbb5bcc112b55bb435b4f6dcb0b47f156fb46dded8b34a013ab2b73e45b21ad128af72edb3af3ba2c2aee8334faedc33f9ae31beeaac5bd2c7ab114bd4aa98bc22a9c70475a9979555a8b2df49
  | 7, 4 => 0xff8e5b83ff68985bff665a65ff5f177afefe7fcefd8d0b63fb160008fa6d2ca9f7a0f4e2f6ea807df4307256f3c5ec1ef3b7e2a4f2a6f7f7f25056e8f1e5d68df143ff1bf12f6228f0b3f493eedfd45cee6744aaedb1d2a7ed828e9eebfe1282e9d2a346e9c8c069e9a35f3de8eb90d0e8321083e7d3faf8e7c77049e69a9e60e1db59c8e0dd078ce0ad0c15
  | 8, 0 => 0x458bae0944a1f912443d19be4424224d42233483403b100f3f565a033e70b6583de0fba83d4653de3b772aa238b59803378e462f37599ab233af252d32b0d2f1326090e231f62cad2e8161812e5e87332e1d54c32da4c5112d8fa4172ccb26342c76797b2c54b4db2b6edaf12b61d0852a03bd0c286ba29d27e9a6bc264ef7d7261184d22592bbe825782acd2500638c23d66c0120d44a151cf51ab41ceb37d7190c087618377b44182316f117beeb92176750a9168f19c11547859013741cbf12afea60113370611081f41a0f8b0a810ebc67fb0c7be21b0bfe0a830abeb7b10a4627ff09a6b3ac092eec6b072f7f9a072b4421048b09aa02364b0c011ae94c
  | 8, 1 => 0x7801612177f911f87780824676f5200b7610422375ae762f7470eef1719cf3e27124643071219ea56e9f6f316e4858996d7021b16d4e497e6be756ea6bd100ab6bb40d5d6b6945db6ab65cf36990f25068fd01ac66a83bea65a3f96a65a0717362e4a824623d59bb61ea5a3f61c4ca09614d9ffe6119ebcc610435b36087bb9c600ff45b5ffebdc45fe8db155e46c38d5e10b92b5dfdfb1f5d220a4f5b4549cd5b03cc9f5b0107145ab837c45aa50f235a5db14f5a3189ca5985c23758bc5bc65843cc1456fbbfa655b0691a551bf51d54faa4b653f686ff5132e2df4fd5168d4d654bd94d625a1e4d1f0d0a4b79a6c14974c04748be4be24881287348262bfc
  | 8, 2 => 0xb1c7f7b8b1835a13b0ba412eb074c118b066533bafb0dd90ae0204a9adb40031ac7ca0cbabdc3790abd1ae2faba72f48aa913bfaaa8f5ebaa8b166afa87d0737a82ce72ba7b45779a493f4f9a250b03a9e37d6e39d99e6009d62240a9d5b9bb69d5b548d9d31aa1e9b2729919af4a6149a6434249a1ae87b99eba47299b0d3c2980b9786973e17539631d63d95d4c3d694c203989430861d9354b5ac92b76c1d90e1f93d8ebcff4e8e446f9c8d6ad0bf8cf5db518bd5dd3d896c615488f3d1a288895147873abcfc872cbe0d86b12f5d84554d618335bccb81825f168160916380761e007f4caa8d7e6dab6a7c5cd0ed7be224367b6994847a37b46478684b4e
  | 8, 3 => 0xedf6b044edc5463eed4cb68ced235708ea5ac554ea35bd9cea205b2ae9f35729e9dfcb52e9ac4e8ae8d515bce857eb01e7c3012de4ec037ee48cb912e47b830ae3db6be9e2699555e18cd325e0829139dffc3c88dff6d8e6dfdc66f4df7e4a35df632782deea97d0dd4e61d9dcdb46dbda3bba91d92f797bd7575791d702bf77d2ef3c3dd2e7ae7fd1bae1c4d0a58c92cf304b41cee80324ce88a557c87dfbd2c8056c20c771ec86c749d4ecc6ff1725c5af4d4cc57678aac24a4dcbc24687fbc1c7c6d9c18d666cc0b1d38bbf932072bd29a123bc4588b9bc1bf5eebbec2fc5bb57e24fbaf6b536ba7e2584ba094e04b9a9397fb36f1e86b359fd8cb2eae545
  | 8, 4 => 0xff4ee851fea82cddfdae81a5fc6c8787fb741cc7fa615c89f60d202bf6028035f589f083f412b20ef063219fef5bd6af
  | 9, 0 => 0xf98822def4ea3e47ebbf6fd7e0183b01dec9a6b6dac79d07cd3d5fe9c9544dabc2f82f95b777c4cfb398956eaa179779904481bd7f7890766992b6f75c19f364475dbbe83f2081f1343d60ba31caa44b30be63352eaf1240227957f719d9378512859ef0120d0f3e0c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000ffffffffffffffff0000000000000000fcfcfcfcf0f0f0f0cccccccc00000000ffffff00000000000000000000000000ff00ff0000000000ff00ff0000000000fcfcfcfcf0f0f0f0cc00cc0000000000ffff0000000000000000000000000000fcfcfcfcf0f00000cccc000000000000ff000000ff000000ff000000ff000000fcfcfc00f0f0f000cccccc0000000000ffff0000ffff0000ffff0000ffff0000fcfcfc00f0f0f000cc00cc0000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00fcfcfc00f0f00000cccc000000000000
  | 0, 1 => 0xffffffffffff0000ffff0000ffff0000ffffff0000000000ff00ff0000000000cccccc0000000000cc00000000000000ffffff00ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffff0000ff00ff00ff000000ff000000ff000000ffffff00ff00ff00ff00ff00ff00ff00cccccccc00000000cccccccc00000000ffffff00ffffff00ff00ff00ff00ff00ffffff00ffffff000000000000000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff00000000000000000000ffffff0000000000ff00000000000000cccccccc00000000cccc000000000000
  | 0, 2 => 0xcccc0000cccc0000cccc0000cccc0000ffffff00ffff0000ff00ff00000000000000000000000000ffffffffffffffffa0a0a0a0a0a0a0a00000000000000000fcfcfcfc00000000cccccccc00000000ffffff0000000000ffffff0000000000ffffff00ffffff00ff000000ff000000ffffffffffffffffffff0000ffff000000ff00ff00ff00ff00ff00ff00ff00ffccccccccccccccccccccccccccccccccffffffff00000000ffff00000000000000000000fffffffffffffffffffffffff0f0f0f0f0f0f0f00000000000000000fcfcfcfc000000000000000000000000fcfc0000f0f000000000000000000000cccccc0000000000cc00cc0000000000
  | 0, 3 => 0xcccc0000cccc00000000000000000000ffffff00ffff00000000000000000000ffff000000000000ffff000000000000ff00ff0000000000ff00000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f00000f0f000000000000000000000fcfcfcfcf0f0f0f0000000000000000033333333333333333333333333333333cccccccccccc0000cccc0000cccc000000000000ffffffff0000ffffffffffffff00ff00ff00ff00ff000000ff000000cccccccc00000000cc00cc0000000000aaaa0000aaaa00000000000000000000ff00ff00ff00ff000000000000000000ffff000000000000ff000000000000000000ffff0000ffff0000ffff0000ffff
  | 0, 4 => 0xffff0000ffffffff0000ffff000000ff00ff00ff00ff00ffffff00ffffffff00000000000000ff0000000000000000ff00ffffffffff00ff00ffffffffff00000000ffffffff00000000fffffffff0f0f0f000000000f0f0000000000000cc00cc0000000000cc00cc0000000000ffffffff00000000ff00ff00000000000000ffff0000ffffffffffffffffffffcccc000000000000cccc000000000000f0f0f0f000000000f0f0f0f000000000030303030f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000ffff0000ff00000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcfcfcfcfccccccccccccccccc
  | 0, 5 => 0xffff00ffffff00ff00ff00ff00ff00ffaaaa0000aaaa0000ffffffffffffffff0000ff000000ff00ff00ff00ff00ff00cccccccccccccccccc00cc000000000000000000ffff0000ffff0000ffff000033333333333333333333ffff3333ffffaaaaaaaaaaaaaaaa0000000000000000cccccccccccccccc0000000000000000ffffff00ffff0000ffffff00ffff0000aaaaffffaaaaffff0000ffff0000ffff33333333ffffffff33333333ffffffffcccccccccccccccccccc0000cccc0000f0f0f0f0f0f0f0f0ffffffffffffffff3333333333333333ffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa0000fc00fc00f000f0000000000000000000
  | 0, 6 => 0xfffff0f0fffff0f0ffff0000ffff000000ff00ff00ff00ffffffffffffffffffcccccccc000000000000000000000000cc000000cc000000cc000000cc000000ff000000ff0000000000000000000000ffff0000ffff0000ffffffffffffffff3333ffff3333ffff3333ffff3333fffff0f0f0f0f0f0f0f00000f0f00000f0f00000ffffffffffff0000fffffffffffff0f0f0f0f0f0f0f0f0f00000f0f00000cc00cc00cc00cc00cc00cc00cc00cc00a0a0a0a0a0a0a0a0ffffffffffffffffcccccc00cccc0000cccccc00cccc0000ffffffffffffffffff00ff0000000000a0a0ffffa0a0ffffa0a0ffffa0a0ffff0f0f0f0f0f0f0f0fffffffffffffffff
  | 0, 7 => 0xffffffffffffffff0000ffff0000ffffcc00cc00cc00cc00000000000000000000ffffff00ffffff00ffffff00fffffff000f000f000f000f000f000f000f000f0f00000f0f00000f0f00000f0f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20c4884060838640608284406080804
  | 4, 0, 0 => 0x260c9113aa0c10d381d418d0404da831e383865063410534a0c1050219418d0414ca930660911506086852ea0c78d2c1d42831a54a28106082885260c91120a0c78e0a11418d0a046285060858a5
  | 4, 0, 1 => 0x4c192228140831a7c4a831a3829e5
  | 5, 0, 0 => 0x20c10d0a4980051cb15a75063c70502198983300891a6063868502a980831a0829f6260c79824a589835048f2060661182026d800506086a75063c68e0a5d89a606492916020c6820a258005020d20d506611820a69808330882a16
  | 5, 0, 1 => 0x1cb1585021d80011cb15b050a0c10d02c981821a1409c6260cc28247989a606487916020cc233e2589a6064863160608685021d800106086b05260c9174a4180ac56382926260d32f5c09800502b562b526981923c4582831a080946
  | 5, 0, 2 => 0x18f1a1409660a0c6820255828346085b46260c292188180134c0c911526981923c9589a65e3999e6063c70d381d898330949176
  | 6, 0, 0 => 0x6601230a043b80020cc0246c180831e61c8524e00281063d68d6004d3030415730026981a7249589a6061491e04e049833008f927000498370492b00024c1924a41809306487826ee000934c0c9366024d30324252b93063cc1202d5c005063c70d4ec00005023962b5
  | 6, 0, 1 => 0x29819226e92b93069978e1eb9c005020cc3944c4d3031e484b57260c7052479039306382a67e79c00506391ab4ec14198048c0b27000498330492b00269818b7cf580134c0c92578c000a626ec9256004d303245d2b2606382937479c0831e3470524e009a606a091e6
  | 6, 0, 2 => 0x4c0d18f0414d38026987056679818f1c342810ee000831e386b06004d3031e521326068c5820a25c083310410524e002a6068c5a4600140835a8d5b134c0c2923c31c00f0a396404ec4c19804043927003c9837049ab031e61c85021dc001063cc3960c149831c085b47
  | 6, 0, 3 => 0x4c0d18f0404db9306997921609c9834cbc7123ce0418f3015ca17004c18f3049ab00024d312669582831e3470164e3c0ac80382927003d3137649ab1306607020a69c18f1c3428138e1418f30e40b27004d303160a13001e140ad590180014c0e1924ac041a356382927
  | 6, 0, 4 => 0x418f721633001e981c324d587a626ec3b224e053032714925700140831e6223000a041821c3580134c0de8e5cc4c1981c0809b726981bd1c48f39306607052479c18e46ac2810ee000831c8d5b0626981921e08d3a626ec7052479c005020cc3904c3d303244dd357
  | 6, 0, 5 => 0x260c7985048bb8026981926b2d800f269819252c0530324949ca70014198048d3b001e4d31266d58026068c58260c002831ee40c96020cc2304144b800a04198488d82a6068c10b90e000934c0e3a56004d3031e49e30f1cb2005021dc00f023964060c4c18f301d9127
  | 6, 0, 6 => 0x2981a324f4138106601230a49c00f26981929cc049833038f89726981a8243cf380269818f7d3593031e4e2926ae4c1a65e3c5be7269818e24798b814c0d1bd047dc083308c1053ee00005020c10d5004d30316492b000a981a398098083463c1056ee05303463cf897
  | 6, 0, 7 => 0x1418f3005cd0726981bd0448bb930660105245dc9a60648b8f4ae3c9a65e399977003c9a6071dab000a0c798729d800f024d3039ec1419846080947
  | 7, 0, 0 => 0x15303469c7827003c0830abec23700387a6070d3b0700389a6062ebbd7003c0934c3985670038093063eab07020c7938a382d48004d30316382a5700153031e2d6d37003c281069a923700382831e620a77003c0934d4582d702981a31e08289800007934c0c935600140a6068c7a471e049a65e389338
  | 7, 0, 1 => 0x3c09306382da7004d30316381307260c2a61cfc78b800140831e620ad7003c2934d656a7702981a30af470280015303862c7027003c9a606382ce7024c1981c082898003c28127656b87003c2a6b2391a770014093066072470a0c79846380b280a4d3031c085c884c0c7938a382b5800002a6068c5826
  | 7, 0, 2 => 0x3c9a6069d412700389a6069d84b7003c9a6061d9127260c7981c140b58003c09306e14127003809306e184b700382a6070d3cb7020c7988238292802981a31e0829f8260c798021c7128024d303503c9098004d30316082927003c0a6070d82d70014983303812771e989bb021c7128004d3031c1491e7
  | 7, 0, 3 => 0x498370382a5700049831c1529070014983703c5ad70014093066012d70a981a31e080948003c2a61c8d627700149a60730702702981a30a48782800380831e621b07024c18e1e082b7800049a606382b67003c2834d611a77024c1a65e487828024d3031c3cf898024d3031c3c2db8001408330087237
  | 7, 0, 4 => 0xa4c1981c080948001409307547027024d3037a487028024c1980438292800049a606c25ad72698185245c782800053031c8d84b700140a6070e5ad700387814d458437004d3031e385c27004c18f16382d47004d3034e382a57003c2a6069d6d37003c2831c8e0277024d3037a3811f8024c1981c0829f8
  | 7, 0, 5 => 0x1e041a6b08c2928024d303243c11f800049831e614127003c0931d65c307260c78b1c153548003c2a61d661a77003c0a626ed4127003c9a606a0917700053034615e827003c28106b51c070038283304e2a77001530346b478b7003c2814cb51ac7004d3031e3859b71e4c1a65e480b2800149831e385dc7
  | 7, 0, 6 => 0xa4c18f1c2d35c80014083304e2ad700140831e607397003c9a606382dd71e041a380382928004d3031c152bc7000531376382a571e989bb02c829281e05323583829281c0c7988214087800380831e620b07269818b0a39e898003c9a61d653b07260d32f1c4878b81c4c1a65e15e8b8003c0934c382d67
  | 7, 0, 7 => 0x3c29306e13ad7003c0a6b2391b07003c2814d656c37003c28370391a771e0530350489ba84c0d185021c7828000530346c07827024d3037a1490280038983702c2bd7000498330382a57003c9a606382df700140831e616d37003c0934c1475e71e9818e0a4dd178269818164487bd8260c79802c82928
  | 7, 0, 8 => 0x4d3031615ead70a0c79882380b28260cc0e041408780038983703c5b07003c98370382b57000498330381307009818e462c2bd700387814c4d8617003c2a6063b0277003c9834e382d47001408330381437020cc138a3829281e4c18e0a99f978003c0934d656b07003c0a60b456d37000028106601236
  | 7, 0, 9 => 0x387930b45c277003c2814c0d6e070a981a302c87828003c9a606480b57003c0a6070d412700389831e145e37260c2af1d6078b800380a6070d84b71e049d11c1533f800049a606f4902700049833008292700049a606487a57003c2a6068d6a7700149a6063f1147003c28106e11ad7004d3031e145be7
  | 7, 0, 10 => 0x3829306e07cc7003c0a606c16d37003c0831c8e0307003c2814c4d6e47003c2a626ed3ad7003c9a61c159977004d3031e2d82d7001530346045827003c2a676391a771e9872358140878009818e463c5b07000530386382a57003c0a61c8d63070015303863c5ad71e0d35846140878003c0834d611b07
  | 7, 0, 11 => 0x3c0930b45c2d7003d305a2391a77003d31376382b570000281063cc3961c4c18f0a2d3638024c1a630082928001408331047027003c0934ca0933726981810e48782800149831e613ad70a4c19804380b28003c09376382d47001418f30391a7700149a6062f10271e0c72380140878003c2830396c237
  | 7, 0, 12 => 0x260c2a65e2c702800149a6062c724700049831e382907003c0a61d661b0700149a6063e62d7004d30316f471270000281063c70d600140831e611ad70038293063eaa7700153031c8c7cc700049a606a094b71c0cc138a1408780038083304e2b07004c18f30382b57003c2814ced1ad7003c9a60b453ad7
  | 7, 0, 13 => 0x20c798463829280039303862c2bd700000934c0c92560014983702c70271e0498e0acd33f800389a6063ebcd71e0533b46382928003c0a60b451ad71c4c1a65e3c5d78003d3034e382e6700380831f042c671e4c1a65e38917800140a6072d6d371c4c18b0af53468003879306e13b07269818b1c082898
  | 7, 0, 14 => 0x2981938a382a5800389a6062c2e77003c08386382d47003c09306e182d7003d3031c8d3b071e989bb1c1491780a0cc138a380b281e049d11c4932f8003c2a6070d3ad700382831f040c97003c08370391b0700389a6062d83d70014093063eaad7029818f27154128269818e1e0829a802981a31c487bd8
  | 7, 0, 15 => 0x387a626ed3b0700382831e621a77004d3031e382bc700149a6062c12d7260c7980a1c73280039303863c5b07003d30386382b57003829306e13cb7003c0a6063b03070015303462c7027003c0934c0d44771e989bb0a1c7328269818f7a389178260c7981c149178003c0934c156de7003c9a6069d82d7
  | 7, 1, 0 => 0x1e99d8e46140878003c0a676391b0700149a6069e5ad700387934d458277000028106391ab6001409306e25ad700153031c8d3cb7003878127458387003c0a606398687004d3031e382ae7269818e1e0809b800387a60b461a77269818e0a4879e800389831e613b07003c0a6068d6b0700389a607302bd7
  | 7, 1, 1 => 0x3c0a6a2c07237004d30316382897003c0a60b461ad7004d3031e2d4127004d3031c15acb700049831e6182d700389a6063e6307063cc0e461408781e049d10abc7588000418f30391b07260c726b02c2bd8003c0a626ed82d700140831e621ad7029818e0a949ca800382a6070c7cc700049831c16a4b7
  | 7, 1, 2 => 0x140a6068d6cb7003c2931d65c277000078502396406
  | 8, 0, 0 => 0x3809306e07857b000705260c0a61f26000e269818f161584001e041854cbc72380038781260c2a6d3000281260c7981cb60005024c18e4d625c001e4d30eb21408780000781269875960e049a6063c28e7a264701260d32f1e15ec800038785260dc277003c2814c4dd8e5b00000f0a0530eb30dc00e024c1854c3e34001c14983029b2cb8
  | 8, 0, 1 => 0x4d3031e2c7055100000f0a053031d81c0934c0c7051e484c8f024c1a65e3829290000781260c705a8e0000f0a4d3034eb5c0001e1409306e16b80003c2a606391a770000785020dc0e46e3d3031c4d185021e400f024d305a2396c001e053031c4d1b0800007134c0c5857ae007134c0d38f0af602a6063c9c51c0594801e049830a997ad8
  | 8, 0, 2 => 0x3c9a6069c7052500070f024e8854cbe000f024c1b81c14940000387854c4dda7700389a6061438f1700000e269818f16c1c0001e4d3031c15ab801c149831e2d3498003c2931d640a6cb0000934c0c7857ab6000f2698185023b5c001e049a606156ea8003c2934d64701650000a6063918f0af600001c15303863c5b801c049830abc7988
  | 8, 0, 3 => 0x281063cc0e46e0070f024c1b80ac2000f02981a31c149400003c2814c4ddad7003c093069978e2500000f0a0533b1c8dc0001c3c9a60b453b801e049a606c072d8024d3031ef470525200781260c7054d5200001c3c0930b45c3801e140a6070c72d800387930605305d9000785024ec8e4d6200001c149831e613b80003c2814c0d1ad7
  | 8, 0, 4 => 0x38781260d32f610007134c0c785175e000f02989bb1c149400003c0934c168ad7003829306e0781170007934c0c705245e00001e05305a2391b801c149834d9478b800389a6061408f9b0002934c0c78b1cca000e0a4c18f4c613c0e260c2a65e3c08b90000281260c7985ae0000e0a4d3031f31c00e1e4d3034e1584001e049a6061492d8
  | 8, 0, 5 => 0x24c1854cbc70f05200281269818e1e9200001c3c2a6070d3b801e049a6061582d8003c9a6069c70551000785269818e03ba0005024d30396396c000038281260c7d5700049a6063de8e25000093063cc0e0a4a0005260c726b03c5c001e4d3030a1c7328003c0a6063918561000781260dc0e0aa20005024c18f1c636c0e1e4c1a65e140879
  | 8, 0, 6 => 0x1e053031c14913752007014c0e18f0af600054c0c7231e045c000a049837038782800389a6063c28b9b000781269a88e0a4a00001c3c9a6069d8380003c0a606382e670014093063d3185b00070f260dc05021e000f0a049831c9a94000038781260dc3071c049831e15ea68d2007814c0c70547be000e1e4c181ca157c01269818e1e082899
  | 8, 0, 7 => 0x1e4c1854cbc701652007a60639185021e00001e053031c8d83801c049830a997cb800387a606149f04f00000f0a0530386b5c093063d3181c14948e26981810e3c2bd900380934c0d80f7b000701260c7980ac20005269818f022d6c0000149a6062c702700149a6069c70f050002934c0c78e178a000f024c1855e3ac4001c3c0a626ec2b08
  | 8, 0, 8 => 0x705020c79886e007814c0e18e0a4a00934c0c70f0414fc80024c18f30382a88000070526981a796e00281269818f04b6000f0a4c1b81c0594001e0531376382a880000705024c1b896e002814c0d18e1e0a000e024c18f0a6234001e149834d947328003c9a606140875b00000f024d30360b5c781260c7052499fc801c049a6063c2e78
  | 8, 0, 9 => 0x3c2a606049f15b0007854c0d18e02ca00000a053031c8e5b85269818e1e080949024d3030a4870f0520000e1e05305a30dc71306053651e15ec801e149831c9ac278269818e02c87857b200713063cc05021e00001c049831e6183801c149831e04c498003c0934c0d80e250007814c0c293e0b6000e1e989bb0a043c0000387814c4ddb07
  | 8, 0, 10 => 0x1c4c18f4c602810f200701260c7a630c2000f0a041a6b0391c001e0498eb21532f8024c18e4d607857b200785260c0a6cab607814c0c9f01c1494801e049a61c14933800387814c0e185610007134c0c08b0af6000f0a4d30302c96c001c153031e4e2a7800387934d442810f000005024d30396b5c0001c3c0934d4583801e141814d947238
  | 8, 0, 11 => 0x49a60615e8e050000934c0c7051e960005029818f27156c001c14983039479880000705020c79882e0000f0a4d30eb29dc005260c7981c0594001c15303863c08b81c4d3031e15e819b2002934c0c78b1cb600001e140931d65c380024d3031c1494b8003c9a6060438e250000934c0c7851c26000f0a989bb1c0594001e14093069ac2d8
  | 8, 0, 12 => 0x380934c0c2b09700000f0a053591c8dc00e1e4d303021d84001e1498302987738003c2a606389a34f00000502981a31e09c00e1e4c2d1029b2c001c3c9a606140f280014093063cc0eb100070f4c0e185021e00001c3c0a6070d838f024c1a6b0382929003c9a60b44701650007134c0c78116c2000f269818e0a05ac001e0530386382a88
  | 8, 0, 13 => 0x3c2814c0c9a35b000781269818e0b1e00012698185243c14001c3c0a6064f83080000705260dc0f16e00005024c1981c09c00e0a4d3031e0664134c0c2810e38782900049a606c070f050149831e98c0e02ca400f024d3031cc3a4001e04985a239358800389830a9978f1700000f0a049a6b2b5c00502981c31c3c14014c0c7938a382929
  | 8, 0, 14 => 0x3c2934c0d38e5b00070f260c0a6cac200001e140834d611b85260c726b03c08b9003c281260dc0e5b0007934c0c70164c20005269818f0238a400003c0934c0d412700389a606140879700000e024d303612dc005024c18f4c3b6c001c3d303024f8b08003c2a6070c7016500000e0a05303872dc001269818e0aa25c001e049a6b2382928
  | 8, 0, 15 => 0x29818f27147055123c9831c9ac05021e400f024c18e4d6184001e049a61d642b0800000934c0c7054ae14983029b28e1e0a400e0a4d3031e2e6400003c2814c0d6d370000785020c72380e007934c0c0b20a4a00000a4d3031e2d6b800a049834c6070280a4d30302c870f052000054c0c7231e2dc0001e140a61c8d638f029819346382929
  | 8, 1, 0 => 0x3c093061530e7f0002934c0c701652e000e1e4c1854cbd3c00003828106609c5700149a6063c70b290009a6063c58e0a4a000f0a4c181ca3ac40e4c0c7938a14087900380a6063c9c5610002934c0c08b1c0a07a606149f01c059481269818f0af472d9
  | 9, 0, 0 => 0x382934c0c78b71e140a606389a38003c281269875971c140a6063c9c581e14093063935881c3c293060536581e149a606380b28003828126981cb71c3c2a606049f181c3c0a606149f080a049a6063878281c3c9a606140878003878126981b07003878502981c371e049a606382a881c149a6063c08b8
  | 9, 0, 1 => 0x1c14093063d31881c3c0934c0c2b08003878126982d170038281260c79871e049a606382928003878502989bb7003c28126981ad7003c2814c0c72371c049a6063c2bd8003878526981a770038785024c1b871c3c093061532f81e140934c0c72d8
  | 10, 0, 0 => 0x38785024d3037
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 60
  | 8 => 67
  | 9 => 60
  | 10 => 53
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc00000fc3ffffc3ff00000000000000003fff0ffc3f0ffff0f0000000000033cc333c0ffffff00000f00000000000000000000000000fc3f0000000000000c0fc00000003c00cc33f00000000000000cc333c0fffff000000f00000000000000000000000000f03c0000000000000330033000fc03ff00000f00000000000c0033c00f000000c330fc0000000000033cc333c0033c0f00000f00000000000ff03ffc0f00000ff3fcff0000000000000cc333c0033c0000000f00000000000aaabc8aaaabeaaaabeaa000000000000000000000fc03f0fc3f0000000000000c0ff3c3ff033c00cf33fc0000000000033003300000000f00000f
  | 0, 1 => 0xff03ffc0ffc03ffffffff00000000000c0fc00000003c00fc3ff00000000000000000000000000000000000000000000fffffffff033c0fffffff00000000000ff03ffc0f00000fffffff00000000000c0033c00f000000cf33fc00000000000c0ff3c3ff033c00ff3ffc0000000000033cc00000cc3f3f00000000000000000c0ff3ffff033c00ffffff0000000000000003fff0030000ffff0f00000000000c0ff3c3ffff3ff0ff3ffc00000000000000000000000000cc330000000000000fcf3f33ccf3f3cc0000cf0000000000000003fc00000000f3fc0f00000000000c00000000000000fc3ff000000000000330000000cc033f000000
  | 0, 2 => 0x3302aec0f00000f02800a00000000000c0fc3fc00003c00ffffff00000000000ffffc000f003c0f0000f000000000000000000280a3c2800000000000000000033cc00000fc3fff00000000000000000fffc00000003c0ffc3ff000000000000c0033ffff030000ffffff00000000000ff03fffffffc3ffffffff000000000003f00c3c00fcc3ff30cc030000000000033ceaef3fcebf3f02800a00000000000ff0000000fc03fffc3ff000000000000fffffffff03fc0f03c0ff000000000000000333c0f3c3c000000f00000000000000000000fc03f00000000000000000000003300000000000000f0000000000000cc00000003c00000000
  | 0, 3 => 0x2ec0000000002800a0000000000000003fc00000000ffff0f00000000000ff000000000000ff03cf000000000000c00000000000000cc33f000000000000a8a3c0288a3e2880000800000000000000003300000000000000f000000000000000333c0ffc3f000000f00000000000cc31510c03140c0fd7ff5000000000003302aec0fcc033f02800a0000000000000fffffff03fc0003c00f00000000000c0033c3ff030000cf33fc0000000000000cc00000cc3f3000000000000000000000008800000000a3e8000000000000000003c3f0030000cf330c00000000000c00000000000000f03cf00000000000000fc003f0fffff00c0300
  | 0, 4 => 0xff03c03ffffc3ff0c03f0000000000003ffcc3c00fcffff30cc0300000000000c00000000000000c030f0000000000003f03fffffffc3ff33cc0f000000000000003fffff03c00003c00f00000000000fc0000000f003cc0000c00000000000000cc00000003c0000000000000000000c0fc00000fc3ff0fc3ff000000000000ffffc03ffffffff0c03f00000000000033000000000000f00000000000000000fcf000000f033cc0000c000000000000ffffccc3f003c0ffffff000000000000030c0cc330c0c33ffff3000000000000c0003fc00000000f3fcff00000000000fffff33ccffffff0000cf0000000000033cebffffffffff02800f
  | 0, 5 => 0x3f00ffc00fcc3fff3fc0f00000000000ffffc880f003c0fa3e8f000000000000c0ff003ff033c000c03f00000000000000cc2ef30cebf3002800a00000000000ff03ffc0f00000f03c0ff00000000000ccfd510c0317cc0fd7ff500000000000000008aa0abc2a0abea000000000000000002ef30ce833002800a00000000000ffffffc0f003c0fffffff0000000000000fc08bf0fffff0afeb0000000000000cc33fffff33c0c0ffffff000000000003302aef3fce833f02800a00000000000fffff33cff3ffcf0000ff00000000000ffffd10cf317ccffd7ff500000000000aa03c880a00000aa3e8a0000000000000000303c003000000000c
  | 0, 6 => 0xff03fffcff3c3cff3fcff00000000000ffffc3c0ffcffff30ccf300000000000000000000cc03300000000000000000000022c00f0000000200080000000000000003c000000000c3300c00000000000ffffffc0f003c0ff3fcff00000000000ccfd513f0fffff0fd7ff50000000000000f0333c0f3f3c000000f0000000000000ffffffffffff00fc30f00000000000fc03f33ccf3c3cc0000cf0000000000000ce2c33f023c0002000800000000000ffffc028fa3fe8f0000f00000000000033ceaec0f003c0f02800a00000000000c0fc3fff0fffff0ffffff00000000000a8ffc03f8fffff80c038000000000000ffffccc3f0c3c3ffffff0
  | 0, 7 => 0xfc3fff0fffff0ffff0f0000000000000002c330020000020008000000000003ffcc3ff0ffffff3ccf0300000000000c0f3303cc0330000000cc00000000000fc03f300c00000c0000cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc3fffffc3ffffc3ff000000000000ffffffff0ffc3f0ffff0f00000000000fffffffffffffffffffff00000000000fffc3fff0fc03f0fc3f0000000000000c0fc3c3ff003fffcc33f000000000000fffffffffffffffffffff00000000000ff003fc00fc0000f03c0000000000000fffffffffffffffffffff00000000000c0033c00f033c0fc330fc00000000000fffffffffffffffffffff00000000000ff03ffc0ffffc0ff3fcff00000000000fffffffffffffffffffff00000000000aaabc8aaaabeaaaabeaaf00000000000fffc3fff0fc03f0fc3f0000000000000c0ff3c3ff033fffcf33fc00000000000fffffffffffffffffffff
  | 0, 1 => 0xfffffffffffffffffffff00000000000fffc3fffffc3ffffc3ff00000000000033cc2ef3fcc3f3f003ff000000000000fffffffffffffffffffff00000000000fffffffffffffffffffff00000000000c0ff3c3ff033fffcf33fc00000000000ffff3ffffff3fffff3ffc0000000000033cc2ef3fcc3f3f003ff000000000000fffffffffffffffffffff00000000000ffffffff0ffc3f0ffff0f00000000000ffff3ffffff3fffff3ffc00000000000c0fc3c3f00003f0cc330000000000000fcf3f33ccf3f3ccffc0cf00000000000ff03ffc00ffc000f3fc0f00000000000fffc3fffffc3ffffc3ff00000000000033cc2ef3fcc3f3f003ff0
  | 0, 2 => 0x3302aec0fcebc0f02bcfa00000000000fffffffffffffffffffff0000000000000000000f003c0f0000f000000000000a8a3c0280a3c280abc00f00000000000fffc3fffffc3ffffc3ff000000000000fffc3fffffc3ffffc3ff000000000000fffffffffffffffffffff00000000000fffffffffffffffffffff000000000003f00c3c00fcc00030cc030000000000033ceaef3fcebf3f02bffa00000000000fffc3fffffc3ffffc3ff0000000000000003c000f03fc0f03c0ff00000000000fcf3f33c0f3c3c0ffc00f00000000000fffc3fff0fc03f0fc3f0000000000000ff03ffc00ffc000f3fc0f0000000000033cc2ef3fcc3f3f003ff0
  | 0, 3 => 0x3302aec00ce800002bc0a00000000000ffffffff0ffc3f0ffff0f00000000000ff003fc0ffc3c0ff03cf000000000000c0fc3c3ff003fffcc33f000000000000a8a3c0288a3e288abc08f00000000000fc03f3000f3c000f3c00f00000000000ffffffff0ffc3f0ffff0f00000000000cc31510c03140c0fd40050000000000033ceaef3fcebf3f02bffa000000000000003c000003c00003c00f00000000000c0ff3c3ff033fffcf33fc0000000000033cc2ef3fcc3f3f003ff000000000000aa03c8800abc000a3e80f00000000000c0ff3c3f00303f0cf330c00000000000ff003fc0ffc3c0ff03cf00000000000000fc003f00003f00c0300
  | 0, 4 => 0xfc003ff003fff0c03f0000000000003f00c3c00fcc00030cc0300000000000c0003c00f003c0fc030f0000000000003f03c3c00ffc00033cc0f000000000000003c000003c00003c00f00000000000fcf0333ccf033ccfc00c00000000000000cc2c33f003f3f0033f000000000000fffc3fffffc3ffffc3ff00000000000000fc003ff003fff0c03f00000000000033002ec0fcc3c0f003cf000000000000fcf0333ccf033ccfc00c00000000000000000000f003c0f0000f000000000000030c0cc330c0c33003f3000000000000ff03ffc0ffffc0ff3fcff00000000000fffffffffffffffffffff00000000000fffffffffffffffffffff
  | 0, 5 => 0xff03ffc00ffc000f3fc0f00000000000aa03c880fabfc0fa3e8ff0000000000000fc003ff003fff0c03f00000000000033ceaef3fcebf3f02bffa000000000000003c000f03fc0f03c0ff00000000000cc31510c03140c0fd400500000000000aaabc8aa0abc2a0abea0f0000000000033ceaef30ce833002bf0a00000000000fffffffffffffffffffff00000000000aaffc8bf0abc3f0afeb0f00000000000cc33d10c033c0c0ffc00f0000000000033ceaef3fcebf3f02bffa00000000000fcf3f33cff3ffcfffc0ff00000000000cc31510cf317ccffd40f500000000000aa03c880aabe80aa3e8af00000000000c0ff3c3f00303f0cf330c
  | 0, 6 => 0xfff3fffcfffffcffffcff000000000003f00c3c0ffcfc0f30ccf30000000000033cc2ef30cc0330003f000000000000000022c00f023c0f0230f800000000000c0033c000030000c3300c00000000000ff03ffc0ffffc0ff3fcff00000000000ccfd513f03143f0fd430500000000000fcf3f33c0f3c3c0ffc00f0000000000000ffc03f003c3f00fc30f00000000000fcf3f33ccf3f3ccffc0cf0000000000000ce2c33f023f3f0233f800000000000a8a3c028fa3fe8fabc0ff0000000000033ceaef3fcebf3f02bffa00000000000fffffffffffffffffffff00000000000a8ffc03f8a3e3f8afc38f00000000000030c0cc3f0c3c3f003ff0
  | 0, 7 => 0xffffffff0ffc3f0ffff0f0000000000000ce2c330020330023308000000000003ffcc3ff0fcc3f03ccf0300000000000c0f3303cc0333cccf00cc00000000000fc03f300cf3f00cf3c0cf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 256) (i / 16 % 16)) 128 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 256) (i / 16 % 16)) 128 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 117 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 117 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 117 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 117 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 104
  | 6 => 454
  | 7 => 1576
  | 8 => 1171
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf7a4d1e70cbfcddffe9b75c3939d1992bbfc4bf1e645634644c9572d888b269e06
  | 5, 0 => 0xc20223b45a70b28c98ad3bfaac8755ac2e7aab72e3a9dcbda903f5a8e86ba80929a5576ba4c1a2a045ab9faebc9eab159e710e9cf0d39b1fcc99eb4698631d97448c970d6f96ba399315c190547a8fd59b8c23ad890c9c8699be867e4d85dbf185be5e85af298186ac81829180d901806fd07f179e7ce8be771e4472650b705ecb6c12eb69f66b61303060f9e460346f5ea0a55a826f57d6c156516656079551fcbf4f199748606347c547468dbb44861a43b07643271b42e5c23ed31b3c37ca385d67324ce0322847307b2d2f613c2c087b2be1282a601c280050263364262d3a184f5516fcc01585b314bbe611aa4a0be4b9079faf06e9bb02b714023814
  | 5, 1 => 0xf4e72cf48e00f31e15efe9c5ea8605e9dc80e421ade04cc9deb8a2deaf6dde1391d9edf3d7bdd7d68066d2c6f4cd5a5ccaf941c88ea5c80f21
  | 6, 0 => 0x2e66142e3de92cd1452c03c22bed1529eb5d298c1328384e26fdb426b13b26abca2659b025c53c2564742496bb248a292420c82381ed21dc2921b465210cb020f58520cb0c2058062013d61f81c11eeaa61ea6ea1e76951e73cf1e5d981d9a651ccf641c97bd1bbb6c1b65bc1b27c819d26b1932661931ab19233118bd74184fe6184560182c6d17fdd717ed4817ab2217657b165a9d14e66014a0bb1427c1133d1f12fcd411cf2711398f1031100ffdb20fa9c40f71960f3a770eab080ea8420e786b0e12c30c20710bac4f09e9d909c240092e670919f2090f16090c7a08edc207367d06e5880686f404b95804466903a09203173a029f730030a1001493
  | 6, 1 => 0x5ab1005a819a5989d55963da58874c5880fa5824a357d18157b0e456eb6656a7c6567441566ac1555ba155068854b231546fdc542fb253713c52db6851cc4c51a684515728513d5c5128bf51201850a4154fde6e4fbfec4f44874e209e4dfdac4da5834ccfa24c6d614beb654b559e4ac87e4a85724a3f804a259a49064a489eae483c80477d1f47665446f06d46890c45eb4c455e67455ba2434f8242bf734241ee41d82541d2a140c2c6404a443f7c6f3ea5b03e279c3c82033c71653c6dca3c431c3b34003b28963a655c380dd736e03d36a75135a5a635678935032234142132c8cb31fd0431ab3831a59931402730ce082f4b802f047c2ee7702eb9c9
  | 6, 2 => 0x83c3b082f41382855781b9a4818fea81411581325d80f5138020d08015867f47087f058b7f02c67e2be57e28217e08307d89337d3b4f7d1fc57cd93d7b63e17a9bef7a151c7809f77662c975a519756f8175579d7513dc74bfc67435a073fbc973ed2673dca773b06c73860d73369c72e26e72c5f172c59271d8d2719af37180c3717046716d8070ab916f6cb46eab2b6e854d6e22a06e04e26cf3186cc00a6bb1d26b65ee6a8937698d6d68718d68675867bf0866acc566725b660297657d3a64d9cd63cf80638cb5637ad262dc6f62b56761a8ae60c14f606c64602a286027c35f1e0c5ecb3e5e7b8a5e05d05d75415c58105c057c5b9c9f5acd4e5abe27
  | 6, 3 => 0xb55cc6b48423b41127b30a23b2e6c6b2bebeb2462eb1d7aab1b76eb138e3b0b9e3b0aaaeb0a05aaea4ccae0898acd5ecac8b10ac8188ac7b94abfe80abd486ab10baaab7c0aa2fffa8d195a87a47a7e443a7ac06a771b3a7509ea6fe4ea693f3a65f45a4e194a4893da47fffa45b4aa3f62ea3c832a26f89a219c9a18264a14355a0feaa9fcfd69f375e9e022c9dfe189d66419d10c59bd8e99bca569963569896cc98933f983b6798132f9700c696323d95134993726492b87c9237838fbbc68f7fa98ee3828dd4318dd1108d50d78d42a18d334d8cb0368c8cbf8b9d758b93288a2d78899c2a8974d7888aed86ed4086dd1585ae7285366684e57c8491cd
  | 6, 4 => 0xec8163ebb965eb554feb3419ea9d2bea28d3ea233be9b10ce99fd5e92f51e837d8e6d794e4bbf7e452f8e4372be2787ce22f95e1ab6de1112fe0b625dea165de9e73de03feddbb4ddda1fcdd881cdd78e8dd27dedcdef7dc12dedbf562db2515d8377ed779bed75ce2d7521bd701d8d6f374d5f0fbd46812d44d5ed2f0a5d203c3d1cf88d10fc3d07de8cfd394cf9e4dcf380fcd92c2cd6256cc0598cb9c36cb91eccaaed4ca221fca060dc9a69ac7ec58c74cb7c6c42fc6b4fac61b50c60a8ec45b63c4211ec2e7cdc1a281c1291dbf596ebeac0dbe073fbdd425bd21e0bc1f91bbd87fbb4fffbb44b1bb0b91ba5595b96209b74d9eb70a80b6e168b6932d
  | 6, 5 => 0xff546fff453bfe9dc2fe8a62fe2b93fdb335fdb06ffd7dccfd1322fcd596faf2aafa987bfa391bf9fc5ef997b7f95c59f94d24f935aff932e9f73d87f3320af30aa6f1f198f1a596f054d1ee70baee3b7fed74c4ed0674
  | 7, 0 => 0xc33e20c22cb0bfd430b4a6a0afc210ae55f0acf430ab1d00a8e830a79ce0a35e00a15360998f6096c89093a7b090bc308ff0508cf4b08b6d1089d810891d30875670854b308439c08236307f8df07f00107da7c07c4230798680797980764a307028006f0e70672b6064f06064c4006374f05fc5205ecd205b0d505a3c10577810575470544040542e9053d09052b3205183604c274047e33045193043b660427d00419fa0406ef03f2f303f13c03b660038830031e7c02d6b502cf0e02cd6502a51d027c4502610002185001eef901de6c01db3a01c7c3017ca901552d0139ac01343101089e01041900ec8000ebc100dc4b008cad0070e700246e000338
  | 7, 1 => 0x1ba3201b9aee1b86671b5cdd1ae84c1ac69b1ab7841a7d181a69431a39eb19f69819cc681995c11992fc196c2e191b351910df19011d18fe1c18e2b118cd70188bb01883f61826f31815c017b24c16ff4716f6cd16e35f16c16b16be6c169e5a169b9416794816524816230415e834159bd41596ce15640a154965151ebf14e14c14b8cd1462a014453514186c13cca613a79313241113163512f9d712f79d12cd3312b33b12887b1286b912859e126936126361120d0f11d31911a4d51192bd1145211101aa106aac1067e6105dfc1052861004af0fa0690f7da80e9ae20e8fc40e391d0e03230d74010d37210d2b1a0d1f340d18980c83800c76970c51f0
  | 7, 2 => 0x2a40bf29e34829d0d32988482944a829221528e73428d8fa28c57528aeba28ac8728a985288b8e287951286a1c2822d227d11b27ceec27c38f27af13275b8327432726eb0b26c6bf26886426566d2642b3262c0226041925fbf825f97825dddd25c8bc25b50725b23a25103f25043e24e8c724db6f249cef2448a92432bd230f3d22c3542277642272cf21f97d21e86621cefa218f68214ddf21418620a4bb2027292022bf2014f61ff0361fbe1c1f67b41f44771f1cac1f06e11ee1491ed15e1ebccc1e88101e4a9d1e22fe1e106b1dff541dce001dcbd41d89e11d69b11d192c1d05521cfae21cf4f81ced1c1c831b1c71e41c6e701c0f841bf5e11bbeea
  | 7, 3 => 0x38ec0d387ce938561b38535638470a3844e838250f37b22c37ab4c37885937577437433836bd6c36a7d4363e06360b1d35fcf735e35f35e09935d2ac357f6c35641e353d4734fa4934c04334a3be344473343e7b342ae533a255338a3b3374ad334180332c4b33111c32e61532988c327dfa326fd1326df331e10d31db9e31d6e631980a3164e731448d30fda230be6330b37b309182305082303cd63036cc3016882fd3f92fc75e2ef76d2eea132ec3062ea3722e38642dcabd2dbe0a2dbaba2d762f2d457a2d20c92d0d3d2cff582cbdf92c14562beec12be83d2bdceb2b93622b895b2b22c02ae9eb2ad22e2ac3752aafe82a6e932a64012a5c922a4ff4
  | 7, 4 => 0x461e3946170d45df4c45cec545cb87459e64459b724595df458c88454fd944f1bd44effc44eacd44e90a44e2ea44de0844cb0444c56644241d44035843caf743a40e439fe443967e434ed342a344427f1b426a4042671d42331041e6ad41add9415622412a714128b8410b3c40f76440cb2740a42840865b4067324063a740611840583040273e401a203eb63d3ea4de3e959f3e92d93e812d3e70b03e6e243e3f713e3cab3e0a853dfa453de2803dcb413dc4c63d6d903d459d3d2d773cbf833c960f3c76323c6f7c3c35133c32223bdca73bca803bbfd13b38923a8f243a5c4d3a39f039e55339ab1139a68c3976a03961ef395d7339423b39273639170b
  | 7, 5 => 0x5566d955451b54d8d954d1365476fa5442c4543bb6541cd6540ce8540b2653e32153b74a53a4f4537e62536a91533ce5533a1f5333d35325fc52de27529eb85247ea521b0852030f51c8625188b3517e06514dc351413f51352a512349508cb8505ff8503a135033f44ff47d4fce384f92404f7b1c4f73854f59604f34d84f1fc14ebbc34e91934e901c4e851e4df5074df2424daf734d91304d8de24d745a4d599d4cef494cbfb14c4da14c2f9f4be2eb4ba64f4b659a4b4a134b0f5a4abc2c4a80844a3a0e49e62a49e3e049dc73498ef749721a496f5d495a95493bd0491e4a48f72048f14948a1a4480e2f47f4ff47e7c64771b547049246b6f1465bda
  | 7, 6 => 0x631adc630a1862f2ad62ef7562ec4662e09b62de7d62b300627e176233ea6227006214da61dffa616aa661361a612363611761610e0e60fcf760f5c760ec5060e78f60da1960c68d60c41960a12b603f845fd4cf5fd04e5fbbd85f57bf5f3e895f16305f13bd5ef7895ed92e5e1a8d5de5ef5dd98a5dc4335db8e85da7985da5505da3015d745a5d378f5d114a5c67595c47865c1e115c19f35c13c75bd2c55bcef75b21f85b14b15b0e715aeb6a5a3f1e5a1e5a59f34b59e76759e2f55999765991fb5986255966da5953045952e0593d4e58ce98587395586e0e57ccc957ae4b570ee056ff4756c95d56c69856c32956966b56587955eca355d15a559a11
  | 7, 7 => 0x7353497343f972fed172bce27291c17269b3725adf72395a722a8a71be6071b922719cff718ae371580171481e71310f71185570efcd70d40c70b3aa706a1670322a7007bf6fe2f16f3caa6ed9eb6ed4386eb5036dd5b56d82a86d3d736d1f3b6cf7ee6ceafa6cca986c84486ba6726ba4646b3ba76b299d6af9746ac0c56a9dab6a0fd96a0d28696b68696504693ffe6931d869233069232169215368c92068a98c68515b68265a680e8d67bafc67a9be675cdf6747946730a5670fe367058966e94866c92d66b81566afbd668c7c66817166411b65f8346587626560e1654391650c7664e4a664c25b643e7464206f63e0da63a10d6368656358c3633398
  | 7, 8 => 0x81f41e81a569818a24817ed1817c4a816fc68161458159c981382781226280ed6e80e05980c2d980c26a80b06280020d7fbab37fadb67f78907eea487ebd747e60e27e38f67e16417dff487debb57dbeb67d7f397d6baa7d43db7d0d2f7d05167cfae07cb1a17caee37c9beb7c99a77c8e667c52577c3a987c38e17bf1477bca7f7ba4ee7b8c8c7b86487b64287b4e077aec577ad63f79e74b79b24379770379527179494979241d791d0d78ecf878af367875dd7830f177cb2777ab7d77a72b77a161779996776116772f64772d1577015d76f25776dcff76a6e376a6c4769b827698bc7635aa7609b9758df97580f7754a76752592748499746eb073c660
  | 7, 9 => 0x904cd6903823901edd8ff2ca8f89be8f561c8f2e358f06178eaaa58e99768e883a8e6aee8e4e138e4ce38e2bbc8d32f18d2a908cfe0e8cda348caf7a8ca6f98ca20e8c6cb78c5bed8bd81e8bcf548bc26a8bbcd48b84f78b71048b41da8b25ad8ac43c8a344b8a14e089941f8975b98949df89231189160b89152a88e86788d3c68870c68825c7881a3287e64287c5dd87c41d87915487629a8750cf8739ef86f61886ce7286a6bf8698f6867d888675aa8671cc8645f286356185f63685eec885a3e98576cc85641784f122848f9184789284514f844b1c83a12d8352b183202882eee282edc082d3d682cd0682c79082666282649a825171823ff1820f1b
  | 7, 10 => 0xa05322a03ca09f73db9f52659f45e59f44899f1e219efc1a9ec2e99ebf389ebd979eacf59eaa309e16c79dc3089dc1769d8b789d77879d68349d5b9b9d35ba9d0f269d01b99cf8479c797e9c6c5b9c45019c2e879c0dd39b69b29b5a9e9ac1f79abe849a9ab89a552c9a41e89a16ea9a056199d60399a42199120598ff8998eee198d1329886f99883489852579802d297be1197a638978cdb97699f97623596ec29966c1a962dd8962c019618f895b9b29584bc9576a7956ac29541eb9530b494f20294b50b943b0094083e93dbdd93b2159390c79362dc933652931a5793031792f18f9272e192540192501c923e9991d7aa91a1f69113a29078bf9066ca
  | 7, 11 => 0xabf45cabf097abe173abd72eabb501aba331ab9df4ab9316ab77b3aae9a8aad162aac5ebaaadbbaaa477aa95e7aa54b5aa4c81aa1d5aaa1797aa0110a9dc25a9bf1da9bc72a9a9eca92d13a923a5a90286a8f94ba8f342a8bc13a8b65ba8add9a8ababa89f6ba884b8a87870a870b4a83e43a82ecba81cdfa7b04aa796a7a70c4aa701d3a6a8e4a66ecfa6692da63b1da638dca60813a5eb43a54b56a53089a52c2aa523a6a50417a4dd9da4d550a4a302a48b87a46037a43627a42107a4005fa3b1e8a37a4fa36f69a36544a3590ea3057ba2ca54a2c0e7a2b9c6a2a218a29fe9a287c5a248e5a23c6fa1f52ca1ebcda1ca1ca18944a0ea9da0d77ca09c5c
  | 7, 12 => 0xbb1996baf8dfbacb8ababdf1bab74bba9491ba170bb9c357b97db4b97cf4b969fab922e9b90d98b909f6b8f351b8e3c3b8e0a9b8448eb7efdeb7ec05b7b150b777c4b72a06b6c6c4b6bd53b63b86b60767b5fbe9b5c72fb5b29eb5ae01b5a3bbb5a174b5835ab573e3b56e39b5582cb54889b528fcb4ed7fb4dfcfb4a9bbb47ea1b461bfb42d16b3c5a6b39895b355c7b32dd0b326a7b2d8beb2d5cdb2a1d7b257ffb1c98cb1b495b1abf6b16a41b0f313b0c7f7b04a37b031eaafdad0afc83bafa095af95b2af8628af4b49af17beaeb51eaea819aea354ae96cdae9211ae7508ae6a5bae3052ae2d8dadf01aadd72aad8fe0ad7806ad7151acd456ac8b6f
  | 7, 13 => 0xc96ee0c9544dc9192cc87126c86772c7cf6ec76964c7211bc6bbd8c6b8a7c6ac3bc677a8c628f1c62714c60c14c5d110c59b41c59a6cc56630c55002c5387bc53154c524e9c4f5acc4c325c4ba16c4b9e6c4b7c6c4b4eec49f09c49493c490a2c48c2ac47e60c44c0ec4491cc4291dc4060ac3418cc336ecc2f82fc2cd0cc2b485c26cb8c2556ec24e5ac212bdc1f1b7c1dcdfc1d7d2c1ac1ec17e92c16096c12f4fc1206ac0b8bcc07719c05b82c047c2c02314c01882bfd912bfc0efbfa50ebf6cdbbedb95be9907be5a94be1d21be0045bde866bca8cbbc8a9cbc7270bc6f32bc68b6bc65a7bc5eb4bc346abc21c0bbe209bbc374bba60dbb907fbb8dba
  | 7, 14 => 0xd39f0dd36284d352cad335e5d33320d32390d314e0d3032fd2fc7ad2c1bcd2bf91d2b030d27b30d275bed2514cd24a3bd22c0cd202a0d1f036d1ea8fd1e7c9d18f78d16892d167fcd15ac9d1561bd15355d14c61d146d3d11793d0d56fd09f04d09ce1d04e8cd03bc8cfe1fbcfdc54cfa75ccfa497cf99e3cf803ccf4e17cf24efcf03fbcefcf6cef1b3ced100ce7074ce5bbace5268ce4845ce3195ce143bcdf140cde282cdc0b0cd6d08cd6a43cd3d5fcd2b7ecd1b0fccc90dccba9fccb9e9ccaad9cc6b54cc5fadcc3edacc3249cc1baecc0c76cbfe09cb7e83cb06bacae3e5ca955eca5c51ca53f9ca4b77c9f3fac9e27dc9a85cc99cacc999bac98b30
  | 7, 15 => 0xdeda54dec9a6de88c1de1941ddf32fddf068dda7b5dd9d01dd514cdd48e0dd43d3dd36acdd251cdd1950dcf117dcd106dca5f2dc9f5bdc8733dc71d6dc67a4dc3468dc03b2dbef14dbd51cdbcecddbbbd8dba999db9bdfdb80ecdb4bcbdb2ad6db1ce2db0f74dae8fadae8c4dac79dda7066da51edd9ec8cd9cec8d9c5ebd9bea2d969bdd9633cd945a8d90157d8ab8cd8a178d888c4d863f7d84081d81818d8157fd80342d800aed7eaf8d7dd3ed7b762d7b3abd77df4d75359d73b2cd739dcd72631d723b0d70b98d6cf9dd6cee2d6cb74d6b14bd69cffd65be1d6559ad6037ad5ffcdd58a40d582a7d551f0d543e1d540efd44e3bd42dbcd412acd40fa2
  | 7, 16 => 0xec24a2ec0c0aebefdeebbf6febadf6eb751aeb1b91eae193eaa7c6ea74c7ea551cea43e4e985a9e93124e8f881e8ec6ce8e2cae8df48e8b278e875cbe85276e7c3d6e776cae75866e72163e71b16e6f9eee6edbde6d404e6b6a9e668c3e646b7e60716e5fdd9e5e991e5d3c3e5bc30e5714ee570e8e5511ae53462e53026e52f1ae48cb9e4350be3fbeae3f062e3e840e3e11ee3d9d6e38800e33eb4e323dfe2f11ce2e77fe2e261e2df9ce2d3b7e2ce19e293dee283a4e26ee9e25b27e24434e23588e22c6fe218e4e1e567e1d7d1e19d1fe13de1e13c0ae10e2ee0f880e0893de0470ce02fe6e0183bdfe3c4dfb4cedfae26df9d6bdf5f29df358edee69a
  | 7, 17 => 0xf86e9cf85ddbf84907f7fd7ff7d501f7cbd7f7c468f7a944f78801f77d94f77c44f75ce0f6b013f69d10f697bbf626edf600fbf5661df5546df53ae9f52cdef4f618f4c72ff4b262f4a5a0f494a6f48dc4f472b2f44195f4392ef432f2f3df0cf3d97ff3ad35f37d05f3667cf34219f3229ef2de43f2cf55f2b0acf29a75f294f2f27044f264f6f2366ff22a66f1d963f1c035f15c58f10613f0db96f0c894f0a4b2f0759af06a3ff05c99f00ce7f00ca1efeb3aef5058ef27e4eeefd3eeea7feea4a3ee9ae5ee8964ee5747ee4b37edc8ddedc28eedb54eedab5eeda5aeed7f06ed6904ed63b4ed5297ed4896ecc85aecc768ec9538ec59f5ec4bcaec2821
  | 7, 18 => 0xffdf9fffd7a7ffb09fffa336ff5524ff1613fee271fec29efdec2afdaff2fd9c6afd97f1fd8595fd660ffd5a7dfd4bcefd3763fd2488fd038dfcce32fcc53efc29c4fbf213fb796dfb3c0ffb29b6fafd35faf2effacf19faa068fa98befa824dfa7513fa6f63fa5298fa0212fa0013f9d713f95e05f92588f90fd2f8d547f8b100f89431f88dcaf8760f
  | 8, 0 => 0x13525e133f3a13172b12409c121250120a6c1207001203cd11f96011f56d11aa6611a74f113f091134d910fb9810cf47102bab1006730ff72b0f3fa50f0eb80e5a470e0fad0e08150ddd630dd52f0dc84f0dadfa0d83d20d4b7f0d0bb30c773f0c61d30c39650c24090c08240bb5400ba7af0ba5420b2d4d0b06090af4c60af4110a944c0a7b810a6e170a332f0a2c150a1fa609de2209cffd099b0c088e2d0833f007eacc0777870757250711a006f852069910068a02068504066678060e4805deda0455b2044a3903fcdc03c5ab034fb3030b9f02e84102b2e702b1e702320f02211b01dbcf016353015855012c9500e49000ddf200d2860028e6002744
  | 8, 1 => 0x292cd52918a128f77b28d33c28c7ba27dc9627b71d2788a4277926277001274bc927335a26e82b26bb18263c192629e42603f2256c84254a6425050b2485da24582c2406282404342386ef23771c2337f322cbe422800a2272cf224ab5222e0621bccc21bca9216a7a2146ce211ed820fe5920d7c620d53b209f672073db1f598d1f54e01f521a1f37371f233d1e06151e03861dedaf1d6cc11d49251d48f21d2ad11cf7211cb6201c4f9d1c21cf1bfa5e1b840d1b7a5e1aea0a1ac0a61ab2701a691419cec2194ad9191da019056f18d24918c9b718668b17ba411783ea176351174832165c0715ecdf15dc6f151fd8143b4413e03d13d5d613b0aa137ead
  | 8, 2 => 0x3bc9023b7a383b64093b62033b20fb3ac0c33a4adc39def1394fb8392c4c38fc4838bbdb38066d37ea8637839d36dd7636b8da36a4a33681c036749036703f366502360b2635d682357b373570ed351f4b351f28351a7134f24134a6bb348e7e346eef3464a5342ef23415ef340a2d33fa8a3384f63380ff330fd5327bf032624d321af531aa4f31a90831a691316d4831646131361630f8a730ef0d30ba652f2a782f0cf32efb362eeb9d2ecb0a2eada92de2502ddbe42dc2df2d8ab22d5db32d4e2c2d32152d137b2c82af2c1fd22c07c32b44982ae1f82adb032ad9f82a8bda2a7f572a709c2a56ef2a39d62a23fc2a134a29cf9629c146299e182946da
  | 8, 3 => 0x4f3dc64f0b2e4eca5a4df2694dd07a4d7bc64d4d1a4d09264c976b4c56194c439c4c34134bf1984be5c74b8bd04b7de24ad6c44a91f74a80844a46c849d14a49d0df49b3ae4982a8497edb493fdd486d07485d3347fa0347f14947aa86479eb24732c74729fc47192046ab6f467d24465f83462e36462a8145c4a44585a5454ab3453a48451dae451c4945189045130444bce0447cc943ef3f4340ea43114543007a4273a141e73941a5e6416b8341270540fbaa40c7ab405751404f1c404bf13ff68f3fbedf3fb6053f96d43f6bf13f2f8f3ef8033ee9463ebff63ea9d63e1db43e110d3dd2343d421e3d32d43ce4cc3cd6583c82ca3c72e43c55483bef7f
  | 8, 4 => 0x5faa0f5f758b5f42f65f266a5f0aed5f00705efc725efb955ed8145ec0a05e8c5a5e76f45d5a6a5d2be65cd9d45ccd195c99a75c92135c83f25c0c4f5c09ab5b8e455b642e5b351e5b104e5ac7d15abc8e5a659f5a04d759f2f159ae2659abfa598c0c596d8759287c58d9d458b64358afec589f77582c6c5829b9581c4e57273c5709ee57071c56fefd56fe4c56f6da56d70d563eb456288855581754f5f654f32454e71254c40254b6e654b439547a3854645154552754019353af9a536d3653294e52f4ce52d9db52d7e452c7435288ad5259d351e8ca51bf7e51b6935184b15169f35148be5146ee511cac50cb1e50b08b50a4bc50361d4fb6564f4766
  | 8, 5 => 0x72cfc472973e728c92725b97723112716e18710a5171048370c988709f29709007706ee56ff8426fed426feab46fdeeb6fd30a6efb5b6ecdba6e6a8c6def1a6deb296ddf9b6ddf396dd68e6dc9ac6dbc6b6d24b26ce1db6cb8406c9c956c6fb56c3fb06c3b3f6c21c36c077a6be59f6bdfc96ba28d6b5c9d6af4996a90f469f76869a02069912369874569234168b014689a8b687be4686b7968204467f99567f6d0670c2766d0946684926633c4661c8965b7cf65ac0c658d4d650d0164fe0c64ac70648b31645a3e63e0da632cf862fdb362f571628b0a62562361cbcf61ba2e61acaf61aab76197dc61437d6123ef611f4c60e28360b4fd60800d606bdc
  | 8, 6 => 0x8166b8813e768137be80f86780bf2f8096d1809251806560802bb57fd0a07fc58d7f4e6f7f32187f2f867f19467e66cd7e29737e22d37dc5037dbe677cf8da7cd1c37cc8d37caee37c51397c29ac7c0d3f7be6457bad417b71e47b560a7b4f817b49067b34b17b04107ae03e7a915e7a7d517a741d7a73dc7a67677a4a8679eed879925e796de279413e792bee78f08c78eb9e78e8b0789c2a786d81781bbe77e7dc77e70277dfc577cb5377b1a977666f775fe276af6076994875835275799375735c7530fe7524f874ece874e5cf74b531744b2f7433b97432ac74202e741e5874134974049273f50973d65473c80673a171739aba73774073155172f084
  | 8, 7 => 0x9315d892586492251e920cf3916cbb913ca090f3b990bff990be5f90bdf790bb5e90448190063e8fd5b88fac9e8ed83c8e5e098e2a5d8e11978dc6678dbb178d94788d8d8c8d6e6b8d61968d4cfa8d217f8cf9d98cdbc88c723b8c2c638bf9ac8b4f4d8b45ad8b44b68b313f8af6998af1048a31c08a1e3489e55a89aa2089a805895fa789087088e6eb88d9bf887fc3887d9a8836d187ecca87d44a87b97987463d873a788699208679d8866a8f863e8d863dcb85d2e585a5fb85629b85618e85573e852a6c84cb2284a4eb848e73847427846c5884666b840c8e83f51b83f215838f118379858378db836bd58338b382912c8245fc81cb3c8190ac817a4a
  | 8, 8 => 0xa6132ca5e104a5979aa595d4a57b97a53e5da50cc8a4df64a4c972a443cea3bc95a3bc08a38f02a34944a2bcd0a2b591a28609a2856ca24970a2403fa22ad9a2289aa2123da1f939a1b7cca18170a1798ea12276a0cdf1a0588da0580ea02117a01ea39fdffd9f70839eb37d9eb0b89ea3999e937c9e7fec9e6b379ddc409d7dd39d74f39d43469d128b9ced269c702a9c6b799c59739c54509c35919be8039b83329aea329ac5a499e60599d19199601a99538099490798a02c9856c7984cbd97dd93977ecc973ed5972cc797157696f806969dce9676bd964c4d96109795d97395cf9f9510fd9501a0946db594228593ef5193ed3993e5ce93c248936e5d
  | 8, 9 => 0xb88bf1b88be1b873ddb82aeab7f366b78431b7683cb737a2b6e811b6d8d7b6b871b6ad52b68da7b60744b5f3d3b574d8b5582db4d74db4c678b428e0b3e7aeb3a736b3550bb32947b2fefeb2f97eb2de2eb2b08fb2957fb27161b1b9b8b1b063b1aaeab12b8ab0dcd2b02148afe637afc973af262caec60eadeac0adc630adba9dada8e0ada2c2ad5b52ad3774acfa78acf5c3acd12eacb370aca2e0ac905aac8570ac77cfac0707ac03c6abdbdeab5143ab31a2ab2423aae672aaab00aa57edaa5540a9e30ea9dcb0a997dea91674a89c5ea873eda85488a82497a7a525a78717a7451ca73257a6dab8a6ca2ca6c36ea69ea3a68bbca67510a657a7a641cd
  | 8, 10 => 0xcb0bf4cb0780caea6ecad798caada8ca6f60ca247ac9e4a8c9d63bc9c2ecc9bd6ac9a907c95ae3c9124cc8aa0bc88e04c87457c82810c78ef9c665abc61b6dc5d125c5abd2c54196c520b3c4fea4c4c3a9c47a57c4724ec401c7c3db67c3c94ec397cec3951cc28895c25b79c21dd3c21a02c2054bc1cbcec1c961c1c2c0c1a172c097c0c0722bc03a14c01f31bf604bbeb270bea0b3be46a9be447ebe11b7bde04fbdadf2bda79ebd63fdbceb6dbca947bca76cbc6e87bc61b3bc4c19bc4936bbe654bbb0fcbb73ecbb66a2bb3b46bb3148ba5dd0ba0fadba0e32ba0d32b9797eb94a71b92741b91e93b91526b8d967b8ca32b8be9db8a603b89cf8b893fc
  | 8, 11 => 0xdd2676dcc619dcae77dbe4cfdb9cc1db22e5db1011dafe6bdad655daac88daac66da8e8fda8e5bda3e43da139fda1171d9ce1ad9c0e0d9ab32d980a4d93790d90dbad8bf00d8a178d8a058d886add86398d85ec1d859a4d85153d8242dd77fa0d76b58d73819d72028d67b3ed64c5ed63242d60690d59f70d59336d57857d56e1bd56a21d5615fd54806d4a43cd46d5cd42898d4029ad355a8d32cb3d3261dd303e2d2cc32d22072d20732d173f7d13461d12c95d12bc0d11e1cd08b79d05e2ed05c51d01988d01121cfc39ccf7e00cf3c51cf2bfccf0f45cee4c0ce8acdcdfdc5cd8669cd7539cd087dccf725ccb144ccaea0cc2077cbf4dbcb9ed1cb4ccc
  | 8, 12 => 0xf02010efd70cefced2ef56e0ef463feeed9beec75bee9ef7ee68f2ee43f5ee2ab0ed4073ecdca2ec7a96ec49cbec0206ebedfaebe6e2eb9a01eb937feb6e52eb5d2deb55d4e9ece1e9c1dfe98d01e95177e92b49e90c61e8bfcbe8a033e87f2de7a23ee79942e79198e75a59e7484ee704aee6dd75e6c5ade6b6c0e646e8e6330ae60659e5ca17e5b9d1e5b976e5b334e591dce58ee1e566e2e5439be5010fe4f197e4ee52e48b24e48afae46ec6e3df48e3db12e2e225e2b31be2a438e1daa2e18ff6e15a89e1589ee10884e1063be08b28e07979e06f68e052c6e02ff8df37e1df3334df3041ded085dea42dde8fe5ddcd5cdd9f06dd8360dd5b12dd53d6
  | 8, 13 => 0xff05d0fe9888fe1aa2fe02d2fdcbb1fdb15cfd7c02fcd07dfc4815fc3050fc0a10fbd7cafbb7c0fbaff0fba678fb8c9afb7f6cfaea3ffac7f7fa3b72fa1589f9cf52f9ceebf98415f9652df958a4f929d4f8213cf81e76f7e6f7f7cc72f7965af77054f6cfe2f6b1a4f68821f67ddef65f52f65a61f5d284f5b7f4f50052f4ea3ef4d2faf4a87cf43ab3f42480f3e995f34812f318a2f2d5def2d275f2cdd8f2c717f1cdaff1c13bf1714cf1551ff13a3cf0fd7cf0ec92f0e506f0cb41f0ca01f0c94cf0ba74
  | 9, 0 => 0xfbb07cf7e6f7f1b3c9ddcd77d54d50d292facd087dcbc2a3c56e85be137cb2f317ac905aaa83b7a31abaa111919222e7867a8785e9ba7be7167b95116aa61563e0da5c4f4d586cdc4d8b8b4328eb3dd5d13d421e36c21e2efa422a92cb15d59313753d11f2fc0ebf39
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200021001b0020001f00200021604e0020001b0018
  | 5, 0 => 0x1e001f001f00140020001a001b0014001f001ca64600210019001b0014001e001f001f00180014001b001e001e0014001a0021a242001b0015001a0018001f001b001ba64a001f001e00180015001b00180021604e0014000e0018a24200140014001f001b001e0018a242a646001e001f86480015a24aa646604ea64a0014001400180018001f0014a646001ba64600180015a64a604d0021a24a001f0015001900210014001f001b00210018001f001f001f001e001a001b0015001f001b6044001e604400156044001f001f0015
  | 6, 0 => 0x84c960440006a64a001f86480007864986498247000a00150009a24aa242a64a001f001b0008404a09490019001ca64a8248a646a8470015a242a646001486498648404aa24a001482480014a64a8648000e82480014001fa64a001c001582490014000b0015a64a001405498649094982488648a048864886488249001c824784c9001f000b404886480013001400088248824900140019a64a001da6c8001e8648864800094048a24a42ca0008001f0019a24a001f001a4048001fa6c88648001f404a0014001c001584c900148648a24a864986498648a2420149a448404a8648864800140006001482496044000a804a824964c9864786496049404a8648
  | 6, 1 => 0x8604464c9001b644986480749a447a448001f8449014986498649a6c80015001f000a001b001586c9001b001f00150018001f0014a242000a82490014a647a24a86486044a64a00146044a64aa64686480749001f001f86c986c900148249404aa6c800158649001405490007a64aa646824982c30019a0480021a242a64a42ca0349001fa64aa64aa64a8648824800190014404a8247824786c9a647a0488248404884c9a64a001560498648a847a64a00068648001b4048001e05490014a24a8648a6c8001e0015a6460014864882480006a64a0749404aa64600150015001f8648a242a64a40488649001f001982490349a24a8649a24a094900020015
  | 6, 2 => 0xa6468449a24a000ca646804a0010001b0014a646a24a001e00210002a6468648a64a001e8648a64a404a0018001586480014a4478248a24a001c86480014864886ca0019404a000e001e864800198648a64a001400150014001b00140014001f001c64490749a64a8249a646001e0018001f001b864900190349a24200148648001e001c001b001c0006001400158649a64a001f0014a24a0015a64a000786c9845aa646a2430014a24aa242404a8449a048a24a0015a64a001486490001a242000ba24a8249001582490014000b001400148648a64600150002001f00198648a64a86ca0014001c8249001f00180019001f001fa6460019864905498248001f
  | 6, 3 => 0xa6460021a24aa64a86c986498649001e001f8648a6468648001c001f804aa64a404a82498249001601490018001c824800148248001f0014001f0014a4480014001b001b86490015604909498648001f00138649001f604482488248000e00140014001c001c001fa646a646001e86c9404840488249a646a6c8001ea64a86486047001f001a001e20c9000a
  | 7, 0 => 0xa64a0008a6c5000800090008000a8449a2408245000082458245001f001964408249a24a07400013001c0014000b094903490349a8470003001c000920c90b4182480013a640824807408248000782496047000a03400549054900146047000aa2438643a2410006a6c00551000280404049864905490008000a0006000607476045014901494048000a0b404048000b000700080006001400060008604960498247000586480b4164490014000400198440001f07490004054501414049001900190009a2400015a64500148041a6c30547001fa043001f00140008a243001aa64a0008a2416441404905406245001c0741001e001982470549a6c782490015
  | 7, 1 => 0x600210549001b000a00096443075182470347000960470743a640001e86c901498648a448a24282484049094709478649a8476449000684430149a043a2430749000a0008a6c0000940498449001f000786410006844300060743000009490949a24a000b824507498249a64103490b45a043a64740496247001f000a001b0949a24a604986c90b418249824960490004000907490014824786498449001c604909496445000a07450007a240001c034982498249604486486449a647a2410747844386498649404a0008a045054764478249000a804100140002000a86ca0b40000a86470006000a64496449001509490749001405494049a84040490015
  | 7, 2 => 0x16000800046443a641a048001c00088248a4478245624500088248844000028447000b824909470009a640000b6049000a8445001c001c000800028249000860430015a64a824809510009000a000807474048074000044048824940494049a64020c98647a64a8248a6c8000000040014a4480008000a000b844984490340000a8443001fa847000a0014000b001900190547000a8649000a82496443000a07430014001f8649000a0008864107470745a24386c9094000080008864884c98248a243a64a0015000884410745000ca6470003644086c9804a07400008a64082450004a645001e05490547001400050014000a000a000b000a00060008000a
  | 7, 3 => 0x749000303498247000200160947000ba6c08648844700146441000a0001014907418649864900150006001ca04784498247804a20c9a240644986478443864909430b438248000a00054047000a864805490007000964c9001f00020017a647001f864986490341000a604909450014000607400949001f0007a047000aa64a4048a64307410008001300080014000a000800188443014900080014000286494049000aa64a00190340001da24a00040149a6c30009001f6449844900080008001c000a0019001f0001001400198245034182498249001f824986c900068443000b00030b478440000960490949404800140943404a054900040014000a0009
  | 7, 4 => 0x90002000000040002000b000800080941001f00088649a04760400002000a6047844900140008054164490014001c0541074907498647824800090008000884c900060008094907450015000800150000074901418245a647001f01410741824900190949000a8643a24a0002000186486044001464498249804a0349034962456047001c0b4500048249000684c9001f64450949074586478648000a8249a6470002034900040014000282490007000600070341a64082476440a64a0000844982490740074920430543000809408649000a6041824886490019001c86480004000600150003000b8443001c0008014900150009000984490003a4470009
  | 7, 5 => 0x9864900196043000486400547000886480008054300148247a0480019000203490149001500140006844086c9034986c9604703514040001f8441000aa84720c90b410006a24200140b4100190014054900040015000600090019a047a4400002000805430015001e001f00060006000ba448a241604900140149624700060019844986496251001400020008001ea243000301490014604986498649001005400009a24a000b00152043054500086044000800090003824786418449000801400004000a054900196044864900020004a64a0b4309498249001ca24300028441000a64408247000360440015a6470008a2438249a043000200050008000a
  | 7, 6 => 0x824740490008864905490008a240000b000a00196447a243000b0019000a82498249000a000286490006000a0009604909490149000a0002000209510008001c0019a2430000000a000460430949001f00140019a8470b4342ca0008864900060009000b804160430016a8478443a641a64a8249000986470013000aa243000286430002000800140008074364400b4000140019a64a60490014404a00140b456049001ba048000a824900080006404986478248000a4049a24005450149a2430949000107476449864305400b4707498449000b000884406248824940498249a6c364490549074905496044a6438449404800140008a243001e0140000a000a
  | 7, 7 => 0xb45000486488648001fa4480008000800088649a447000a0008a043a643001b824900140549644900190347604000090749001086c9864900080015404984400008000b60454049a64320c9000a00088648001fa8476245074900150019804a40490541845a84490008000b0947604760408245000664496044000782490749000a84490349864140490009001ba64700020018001ca647000a0549a643a64386c900080349624700140007000ba4486247000a000700088249000900158648a6c7014900080008864080400008a6c300060b45000a0541a64060498245001586c900040b400004844501490004a24a0010000a000b0949001509496049000a
  | 7, 8 => 0x500158640014982480002644100090009001607416040001407410545a64a80410014a447094903478649001ca447000405490019864800080015a64a86486049000a84478249001f0009000786c90b410341000a034100020549054900068649000a000a0015a0480008644000028647001f00020009845186490008a447000a0002844101490540000a62470014000284436449000709490014074360430749a6460008000b001400190014000840498249a24300100002014000190b410014001c001c0540000482498443000a82490014000582498248001503490351604300048645a6458643864982470949000b0010001460496049864800064040
  | 7, 9 => 0x8449a64505450002000000018643000864c964c90347000900026044a64a00010540000800070001a24001490008000786498649a24a034962470015094909494047a047644086490740054903456047a64780418647824700150008604984430745000a00060140001c00088247844300140543001e64c9a641824982490b40000c86c9000b82450002644982458445404a0749001f404920c9a847844903408245a6474047604086490014000764498449000a0006a2408443a2400b400014014900094049001e05490015001c864900190009000a000a0951604000190001000805494040a64100190008604386c9824700030014a2406449844900160002
  | 7, 10 => 0x8001c00196449000a0009a24084c900180007000b00140b43000a00070149000900078649864964450010000a00190008074560470014000a0004001f0014824900080740094905400008001b094180406449a847864500086449000907498648a640000886478648a6c00b4386480014a6470014804a824901400006001400090545000409496443000600070743001f624800080007001f034060470006000a8247034782470000000a00020b47000a000ba2430349a6478648001a055100028249000aa64a000884490543000400108249000a4049824986c9864900080b45074984430545000a60440006824764430002a447001400150003000a6449
  | 7, 11 => 0x15054107400015a2406441604700060b400741a847a448000a82470015000503490149a4480002001e00090002a6436049000884c901410349a240604409430b470014a6c700060002644960408449001407498648001400144040001c8649824900140b45000705400949000a8247001564498647a4470008a6c1a4408247000a05410940a24aa6c386480019001c0002844101400b43a24309450349a64300040009000a864984430b4782470b45000200090008a24a0141844900000949604142450002a24000080008001c84c9001f0004a2430019a447a6450b4000040019404784400005001900098249404a60470749000a8648000900140008a64a
  | 7, 12 => 0xb40001fa0438247a64300028449604900066449000886c907490004014000060749001460478245000b604300140006054900026041000a804a0943a2400749a24060494047a640a440000200020018
  | 8, 0 => 0x541864080400000000a0009a64000040007000980418641844000010b408041a64162470141000000070004094507456441000a054307416041a240000b07410002625100040b45000b000900090949000800010009000100020341864700098640804000046041000305410005a6c1000300070008000a09438249000a0740804084470004864000006043000a84418445a6400b400000000800048441a24186450003000a000800146441000307410b410001a0450947000300000009a24000030002000300096440a04507400540a241a8400000000486416041001a0008a2430001a6c1000a8041864000030741a6410004000100000340a64386410545
  | 8, 1 => 0xb41844900040008a0430008a4478041000900090005a641a6c0a24162450941000a804100008440000000140b43000a0005a047000964410b41000000050741644300048647000507430b4100088440000a0000a2430009074186410001001c84400543a24100090009000980408440a04703410b4300000009a6400003844507418241a6c3a6c1a6c3864300030004a243000186410008001109408445644000090008000307400747000409410006000900038245844100030014a6450b418443a0430004000900080541000a8649094003478643034903400003a24100040003a047000800000141a6c00016000400096049000900110005000505430003
  | 8, 2 => 0x80005a8410141000900090004404100048441000a6245000260438445a64020430540a4418440000800010007a6c503490543000109430011000707436440000a824700044241074086c9864500088245a647644103510741000980418445001fa6416043000400080009404940474040000903400549000984430741001400018449a6c00341a4400003000200078041a643a6c1014900030b430005a6410008000100050007a0450002054500098645000500006241000084402043a243000a00048441000200030345000303436440a64307400003000400020b410004000700090000001c00140b476049001400040541a847864300030005a8412043
  | 8, 3 => 0x9000a864900048640a6c1000b40418645a44062470003000700090940000a000600000008a441000984430941824503430009864500050000844105456441a6450003074100040001a6c300054241000500088247000682410008000800058445000b0005000000040000000900090540844303410009000700046043014009510000a6c1000800090000014000000009a64505450004a04100000345644009490004074000000000000000006241844100030019000009400000001400078443a6c503458249604700080007000120430014604000110014034064450b456451074500070003000882496040a6c0844164490007a6430749000900006245
  | 8, 4 => 0x148647a6450003000586430005000a000a00090004000784416440000700030347804103438441000b0005000800070002001400040007824100000003a6c36041000300070004074762470007000505430007000b0014000900090006644100080741000584430000001f0940000909470b4084430000000b000aa0430002054762470b4000080b41a04100096245a6c76443000700050b45a2400743034140490b4300030002000464410347074160450945000ba6c10009a641a240000a84490b45001184416041000000090005000700078451000003430014000300078640000b001400030341000500090009644384408441000a0005a6c307434040
  | 8, 5 => 0x9001f000107492043000a0004a64700018649a447000462430003a6430008a2410009a4476041000a84d186430947001e84410011000984434047054500076445034900150b4707450941001400146040000086c900040003000900090345625186410008a6c786470001a447a2400008000900090943604500040009000909410b43a6c50002000909498440000b824760450000001900098647000000000000a24300040b47000364476245000384450008000780400541000800080009a640014000090b41a447000980400003a6408245864300140003000b0141001f0000000000090347a6456443a24107436040a84700010007824509410b450004
  | 8, 6 => 0x60400b40a24107406445000a8247074500038440604703400004a643a2400008a043644507458441000aa6c000078440000403408641000886410009000901412043a6c080418247000b00130008000700048447a641000800090000a6c500090004a64700058640000884400b456043000500070004001103410009a6c58440000140470006000984450007000582470b410003000660470b476441a6470005604184450541000b001f00000005000684404047000000000004000a00090004001f864503410b4300080141054000190008000300110014094300044251a6430551001f0749a24300040b4001400009000409450b4100028247a2410b476449
  | 8, 7 => 0x6443000aa6c7000607430019001100000945000700090008001564438640000284450340000605410000a64784410543000700070747000000078041000a0004604000090007001e0343a6410004001500090141a0430006a6c3000400096045824000198040000500080b41a640000600010547000800090000a6c100080004a6c70021000484418443a241000664490549000405408041094384400009a0470b4101410000604100040003000701490140000160430004000000010008000a0002001182458641a841000a000800140751a645844500050009000900040b41a043604700030008644000050740001400040009000900040008000864400008
  | 8, 8 => 0x14900030003844000098443000660400009000909418040a240094700080540000aa640000900070007000a00030741644505410009a6c500040003001b000b01400009624564430009000407438640000100140007000400030141604900090b41000400140b43844500060007000a0008844100030000644109410741a2410006034300120747a243a6c0a045a6c3000760406447054100098443804100050000001184416041624780410000000903410006000500140540000a05478641a6410007094986430b40074700058443a6c10008a6c70006094000000140000282490006a2408443a84700040006094000078441054700030945000600090000
  | 8, 9 => 0xa6c00341054900010003844100092043034564450006094307450009000800140b4000098443
  | 9, 0 => 0x110009000500030007000100030001000300010000000500090000000100000001000300090000000100010001000000050003000100070007000300070000000000050005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 63) ||| (((v >>> 6) &&& 1) <<< 8) ||| ((v >>> 7) <<< 12)
def CN2 : Nat → Nat
  | 4 => 6
  | 5 => 162
  | 6 => 405
  | 7 => 464
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 4, 0 => 0xdc7139d50b24cc468b7d22112ff4bc0ebb86
  | 5, 0 => 0x84ffcd835680831fcc819d3d7ed5e17ecb7f7e869a7e03817c2a487ba4187b03c979847a797ae17852bf77c6b275843471d7336e6d426dc289683dba679b82670eed648d7c6436c763e49963603e62e2de5fca1f5e2a055e0fa05a789058be235725cd568a73560c6d51ddb8515d694db4d44c70bf4ab52949b6ed49a76848dfba43c93242c059424a5241f7393fa27c3f9fb63da6e43d5d743967e9365537348c2032fa1331cd9c2f47362dd6752c12ad2bdc942ad9122a8dab2a65ab26d6f726c20f24d2b321e64320afba1f46781f19171d96b61a6e2d183500179a36142a6413fab60ec8670e2b650c7cf10b177709c28a03b26c02941f00cb0800c2d1
  | 5, 1 => 0xffa9e8ff2e40fcedebfb4558fb003bfa2895f818b4f5b242ee98bde8848fe6e13fe68134e4ada8e1475de01c3edf5558df5292dec357dea124ddd785ddabbedcb250db0449da7a29d5c7fbd5b059d4e6c7d3c2bad33d61d274f9d255a9d214bdd0775dd0025ecf6daacefa12cdb52bcd7464cd1112c8afe5c6b334c3ca86bf5f40beac84bdde79bcb959b81079b4e3d5b27d63b07795af1c83addbfeabb94fab54d4a81d95a76ba6a6f458a656d1a6136ba5c067a5a400a54fb0a44a54a1652c9d43a19bd94c9a79389988eb957cba953fd39435ab8cfb578cebcc8ae1798ad418889d6287dada
  | 6, 0 => 0x341cad340e4733bc523327b4327a7632615f31726930ed5430d62c2f86f82f1d732dbf3d2d8fa42c09bb2b84722b1fa92aa5252a78812a5e892a4beb2a43c72a30c3292ec92886e32640dd259333252dcc249cff23d66c21826d21242420eceb20adc620a819206bee1fd7fc1dafac1d05f11ba7ff1b7b5c1b61631b1de61afe101a767c1a48561a479f1991e217675013d9d513d9cc13d71013801413676b0f8c030eb7c70e717d0e52f70e057a0d442a0cbf390acbbd09c6dc09b97509a90109595a0940e5091bb408f938084737080ec005cc6d05933005816704041803ba6a037e9003491d03243f0303dc02bf3502941f0184ab01180500758e00588c
  | 6, 1 => 0x69d32b691f476497ec646c366469706421ca63e83c6207ce619a486150bc604b5e5f18d25e7daf5e126c5dc5ed5d3d975cf2ef5cc6c05c76525b5b75598138572ee2570e3256d819561bfd5608ac55d49755892f54626e53655d524337523adb51bd9451a65c509db24ff0354fce384de5614db6b24d792d4d6ad34d322f4d0a314cdf6a4bfb9e4b439e4aacb44a9b1d48e6bf48c80f47cf31471ed8464ed345ac6c4519ca44bb02449d504414e343cf654320a4420bb640f31040cec43fc4d63f6e213f0ed73c10723b80073a375839c3eb398cf138785238064537a73a377875371a3736fbde369c4236997d3615c23612fc354c7f34ef7b34cac6344642
  | 6, 2 => 0xa9821fa92181a77a51a774bba6eb17a6dcc1a5ff4ea47d57a47666a44721a3758aa23c6fa22cdda21f8ba2001da0c8699ea7509e58f29d49d69d24e79d17e39cf7859cb6179c69f79bf9c39aa66f9a63c09a41539a1caa99e6fd99a3849954379916ef98c08498be0e9802ee969a3c9591cb94adf192e3de92970692408492394591646090670d9053c08f89008a90ea86558385a2628455d18451a28326ca8266627fcc1a7e4f577debb37cacc67c192b7b2d5a78b7ca78a89578815e77518b774d607744d7770fa175c0b775b0ae71fcc27199677153f97010a5700d006f4ade6efde46e2fc36dd3de6d98536d71626bbbc16acc5f6a5f006a37ad69d5f7
  | 6, 3 => 0xd7669bd71377d65058d5fd7dd5f9d2d5e3add57562d502dfd4ac31d442cdd30fead2c949d29c6cd1d54fd10eefd09f85d0969ed04b35cf6ae2cee1b7cdc062cd6a9bcc60b1cc43e2cb1983cad358ca759bca72d6c9c450c9aab4c8f4b5c8d741c8ad36c829f5c78681c6247bc56ebac56cc7c50703c47136c45a16c445ddc34afac2e392c08479c04ab9bf5f40bf3130be3846be35a0be050cbd1580bbad82bab88eba567aba1a56b9a7f5b8e502b8dfebb81b69b7d5bab7cdb2b654e4b57eb6b53cf3b488d7b47a0bb3eb42b2f4e3b14d94b0a641affb52af3ba2aeab9bae850bad52caad136aac57d5abedd5abb501ab8319aaf825aa5e8faa2caea9c704
  | 6, 4 => 0xfe79c3fe72fcfe1dd1fe1b0bfd8b59fd707efd6e97fc8ff7fbc767fb0291fa692ef94cd4f8ca6df86f80f72021f6aa83f68018f64608f31c16f2f14cf25795f1a030f178dcf14540f0d070f0aff6eda14dec8630ec6c5aec3fc0eaab4dea5ac5e9fc8ee9671be83210e7b4dee764a1e70e6de678bee66a0fe3a956e392bee32dcee30bfee2c0cae1f8ede1dc2fe16820e14955e06b29df9e0ddf7e4adeda9fddfd83ddfba6dd22e1dc8916dbae28db9730db3d93db234bdab1d0d8789fd82f83d7e9c6
  | 7, 0 => 0x2d8fa42ccb262c52622b71122adb172a9ba629c92c2994a4282dc9279ef9278b7c27240e2710822605cd25fe162592bb251ff924cff723d66c22a62f221cba221ba521e89521d2c921418d2116c420d7c62015e91fa8391ebd8a1e2c8b1e18281e0dc91d6a091cfb091caf011c8f3f1c44de1c1b4f1a303e18d642189cd218626d17e4d4175e0d173a551694eb16603015caee15460214a55711744310201d0fd5c30dc0570d811d0cf4720cd7b40c8d030c79780c63a50c61020c45fb0c3d9f0c39650c18ba0bf3520b6ec20b36d80abe480a7c280785b007849b07778704267f032b0802761302369002364b0217f6020efc01872a01120100f78a002734
  | 7, 1 => 0x5e05015d22515be9bf5bd1b05bc73b5ad5995a27f25a25d25a1bef5a18f85952e4590ce558c4d357054056cab356a1305648d1563cbf556b89555817554a7f549807549770538267523c8e522f7252187850b701503e715029504f98844f64d24efafa4d654b4c7df24c59bb4be8704b46fa4b054f4a835349f811498c6b48e8a448ab3148a5ec482c68467d2446701845a95d4543db44f850448d664460364393cd436df643114541dca541bedf410bf54054793f8ec73f84e43f3c683e76e43bd9ab3ba5b53b8aa33a13be39bab439b0eb399d3e397030396d02386bca378e4635d1a13482b83454de33cd1d3390d6330a443224b730c7f22e90872db1ff
  | 7, 2 => 0x822a66818ab18104308096d1808ef37f49197f02f37ec94f7eb7d27e8a637e6dab7e090d7ddef67db4097db0c47d9d797d9ab37d3ebb7d3b797d2eea7ca1e17c61db7c35fc7acfe979a04279956c78cf45782db377805b774deb77184476f723769033763f2375a8397487c774328173c40173846772f08472e8a9726ec37199f2716ff4712ede70dfdc6ffef86ffc066fed426fe18a6dd8fd6d64b56d51386cc9836c85eb6c15586c0e6c6b57f86ad57c6ac05b6a794969c92568fd0168500a684cee68255a67f50e66d6c666798e66183a651a5e64bce1648876644762633fad63104b62c373624c846197c76107236016d05fe0005f75da5f41c75e7a70
  | 7, 3 => 0xb0de1cb028fdb0047daff3f7af36f2ae42d1acc4bdab8d39ab790fab22fda94adca7e15da77c40a67872a628dfa5c16ca470aca3e281a3a419a2d4b0a2d128a10758a0bab49f6bcb9f5d5d9f50dd9ef5819e55399e47f89e176e9e03419d600b9d19929cf90e9c614f9c4f7d9c41c49a92be9a383f9a1a2e99ef2899a3ea998ccf9964da987601986ce798482298469997d09f96b7469599f495716d9542e295392392b6b792888b9173029153ed913ca090f3b98fe7f68fac368f1d4f8ec2ce8e81038e51af8d906c8d6ad08d50098bb8348b96ae8a702b883da6883a1e87c24586a57786197085ef03845e7683b398839de2836bd582f77982bc65828287
  | 7, 4 => 0xdfdc66df9f26df845cdee6c7dedf35de8f2cde228cdd560cdd2407dd17d2dba1c6da7583d86e02d7ecbcd7dbb9d77adfd74b9fd70ce7d5f3aad5cb24d42898d41d06d40a4bd40576d36acfd3628dd30e6dd2ffffd1e88ed13461d09bb1d045cdceb4cace7080cd2ae8cc669ecb7611cb7526ca6f60ca247ac9a2d5c95c09c6fbb3c6f548c6b7e4c5ee99c5ba08c57972c55f45c44fbcc3bc08c31e78c29f59c245afc2054bc195c1c18604c05a50bf2df6bec65abe33e7bddf0dbda6d5bd3c08bc4403bb9bfbbb7544bb6292b9e29fb97341b8df8db89a4bb7dc89b6f824b6c1a4b5742cb4b139b3dd09b34f98b2df2db25f8db1a95ab1935db156acb10cb6
  | 7, 5 => 0xff4ee8fdcb63fd37affb741cf9ba42f98e5af97640f8e643f8a90bf7aedcf73281f6c242f6b7aff6af61f4548ef3257af2f19af29d48f241a0f1c9f7f12000ee1748ed970aecb2c2eb6391ea885dea5ac5e9f357e9b0e5e848fae64384e33e7ae2c937e280b8e25cf7e22256e11b01e09ff3dfdf8b
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 4, 0 => 0x7510d4318e003a0a6a98c7001d44350065000ea10a4032800750852019400398a8aa0c7
  | 5, 0 => 0x108312a6a9901001c85354c60000c80824032400001494311200000a4a1889001d05354c60000c421a86324000010d43113043a0a6a99018414d6254c80800c808260324007214d5318000398a8aa0c7000002148045000c421a86326105354c4220200000c4a888a8414d531008080000320a6a20007510d401940031086a18c98414d531448080000320a6a20007414d531820000086a1889001cd5414863c18caaa08440400001942151400000a0a0889001d462504638000029286224000014943113003a0a6a9901001901048064800e429aa63160d5414c402020032064990c9000005250c44800e429aa6300000010d40114003a8c4a08c7
  | 5, 1 => 0xc4a888a001d44350c63c10a6a9880406007414d53202002a0a4208c70018c425086480000320a6a200000085201140000086a1889001c85354c60428c6a18844040000150105130a1926420101001cd5414863800c421a86326085354c40202003a8c4a08c700000650854500000318a8a1e087414d53202003a0a6a98c3001c85354c60800c81926432400001414111306292a420101000005050444800c81926432400001944150600000ca21a8a8414d6254c80800c8192643240000149431120000086a1889000006454c45000e829aa631c0000189511150829aa621101000004350c4480000320a6a20000019441506003a0a6a98c7
  | 5, 2 => 0xa6a988700190104c064800002928623c007414d531810632aa821101001d05354c63800c421a86326105354c10206003a0a6a98c5000004350c44800e829aa631c00751894118e00000a819289000005210d44c20a6a988040400750852019400390a6a98c3000006510d43800002a064a26087414d5320200000c4a888a801d05354c80800e829aa63061053589532030429aa620101000005250c448000029286224000014d5310e0000086a1889000005250c448000032886a1c007414d5318a00000a4a1889001884350c64800002928622400001414111e00000ca21a8a8518d4310880800e829aa6304007414d5318e00000a021289
  | 5, 3 => 0xa82908231c00640413019200000a8290878214d5304081800ea3128231c000010d4311200390a6a98c5001884350c64800e829aa6300007214d5318200000c829a880015052104638000029884a24000014c4251200000c829a88000005250c448000029286224006210d4319200000a4a188f841895354c8080000312a222800640412019200000a0a0889000005414843800c62128432400001844210a002a0a4208c7000005250c448000028282224006210d4319200000ca21a8a000005350844800c621284324007414d5318e0031086a18c9000006315143800c808260324006210d431920031884a10c9
  | 6, 0 => 0x390a6a98c0000004350c44800e829aa6304000010c4210000000a4a1889001d46250463800002928622400001885350200000c0a88800000060544400000029aa6200007414d5318000000a0a088900000650c043800e82928430400001094211200000a4a1889000006014d40800001902020c007510d4318200390a6a98c1000000384041800002108221c00001894110e00000c4a9880001d05354c62800e429aa630400001905350000000c0a88800015043144608000021884214000018c5450e00000ca0808300000431084180000320a6a20000010d4311200390a6a98c10000054041448000021284224007214d531800029886210c1
  | 6, 1 => 0x6499089000005410443800002828222400001505210e00288a0180c1001c85354c60000ea19280304007414d5318200000c229a85000006214d40000e429aa630c0000191531140031ac6210c1000006408442800003204221400001902110a00000a808289000005250c448000028086a24007418151182003a0a6a98c3001c85344061800003128221c007214d5318200390a6a98c3000006014d40000c421a86324005414440182003a0a6a98c3000005210d4480000312a222800001941010600000a8290870014d53108608000029a8422400001903110a00000c81888500000640c4428000029aa621c000014141112003a0c4a98c1
  | 6, 2 => 0xa82908700195541086080000310a6a0000001094211200000c8188850015042144608000029a84224000010d43112003a884200c1000005010944800002a08221c000015010512003a0a6a98c5001d06254c608000018020a24000014d5310200390a6a98c1001c0535086080000300a6a0000001484110e00000ca08083000005310944800e0320a6b04007414d5318e0000064990890015052104638000028086a2400001885350a00000a0a0889001d06054460800a829886304005414c401820039aa8218c1001cd5410060800e829aa6300000014c425120000086a1889001d05354c6180000320a6a0000001505210e00000a0a0889
  | 6, 3 => 0xa6a9887001c05350860800a8210a2304007219053582002a0a2200c1000005250c44800002828222400001943010e00000a6a9880000005410443800c6a1884304007214d5318200000c810885000004350045000e829aa63040063109421a200000a421a89001d05350860800003204221400735505318200000c4a888a001d053500608000029286224000010d4311200298a4190c10000052104438000029086a24007214d5318000000a0a0889000002004144800e829aa230400541085118200000a6a988700000640c442800c6a1884304007414d5318a00000c4a888a001505210463800a6a9884304007214d5318a0029aa6200c1
  | 6, 4 => 0xa6a9883001d05354c61800cab2884304007414d5318200000a0192890014d53100608000029086a24000018d5410e00000a0a0889001d05354c628000021884204007414d5318000390a6a98c0000006214d400000021a86224005358953182002a0a6210c1001505310060800e829a84304000010d43112000008420887001d05354c60000002928622400735944218200000a808289001c06550860800002a084200000014d5310e00000c029a80001d05354c62800e429aa630c00001494311200000a021a89000004350c448000021a86224000015042100003a8c4a08c7001cc6550860800002928622400001494311200390a6a98c3
  | 6, 5 => 0xa6a1089000005354c43800e829aa63040000141411120000086a1889000005210d448000028282224007414d531860039aca210c1001c0655086080000312a222800001941010600398a8aa0c1001c85354c608000021884200007214d5318a00000a808289001844250868800002a0a421c00631854018200000c8a988a000004350c44800e829aa6304006555042182003a0a6a98c7001c85350060800e818084304006210d43192002a086288c1001505210463800e632a84304000019421514003a0a6a98c700000650c043800ea30a80304007214d5318a00380a6a10c1001c86414d608000029286224007214d5318a0000086a1889
  | 6, 6 => 0xa420887001d05354c63800e62a2a8304000010d4311200000a621289001d06054460800ea3128231c006218540182003a0a6a98c1000005010d448000029884a2400001494311200390a6a98c000000324c844800e829aa6300000014d53100000006008289001c85354c6280000320a6a04000014141112000000508083001505110060800002a0862000000194101060000086a1889000006454c4500000300a6a0000001404351200390a6a98c1000004350c44800e031a84304007214d4018200380c829ac1001d05354c60800cab288430400001414111200000c4a088700000650c0438000010a40228007518d4218200000c429a80
  | 6, 7 => 0x86a1889000005050444800e4320a6b0400701905358200000a6a9887000006414d408000031aa821c0000140435120021884288c1000006114d42800e429a8030400001414111200000a4a1889000005050444800002a08620000001504010000000ca21a87000005350844800002a0a421c006210d4319200000a0a0889001505310c60800e429aa630c007414d5318200000a6a9881000005410443800ea30a8030400000161010600000a6a108900000310c0438000028084a24000014d5310e002a084288c1000002004144800e829aa630400001905350a0021884288c1000005310944800002a020a2400001894110e0000086a1889
  | 6, 8 => 0x2a084288c100000650c043800e829aa630400001943010e00000c221085001cc52548608000032886a28007414d10186002a0a4208c7001d05354c60800e429aa630c007414d53186000008621083000005250c44800ea30a80304000014d531000031ac6210c1000005354c438000028086a2400741895318200390a6a98c10018c6150060800002a08221c000010c4210600000a4a1889001cc5250060800e031a84304005354c1018600000a4a1889000005414843800e829aa6300007414d4018200000a6080830015053108608000028086a24000014d5310e00000a6a98850000030041448000028084a24000014843512003a8c6a10c1
  | 6, 9 => 0x500c944800003282020c00001503251200000a819289000005354c438000029086a24000010d43112003a0a6a98c1000004250844800e429aa6304000014843512003a864990c100000540c9448000021884204007214d5318000000a421a89000005404144800e829aa6304000010c421000000084208870000050504448000028086a24000010d4311200000a8192890014c43108608000028086a24007414d53180003a886a18c1000005050444800002a0a421c00621854018200000c829a800019554108608000029aa621400001494311200000a421a89
  | 7, 0 => 0x901c81000006214d42800002106020400000120190200000621808700000400c0408000031080a040000190535020000086210810000043108408000029aa620000001845350a00000c829a81000006214d418000030a0b20400001815110200000c829a8300000420024080000298a420400001484110e00000c229a81000005410040800002188420000000164210200000640808300000038404180000318a0a0400001085110200000c429a8100000640024080000288a0204000014d1010600000ca21081000005354c418000032060204000014d5310200000c829a80000005354c41800002188421400001902010200000c819281
  | 7, 1 => 0xc429a80000000580e4080000300a6a04000000a0090200000c829a80000005354c4280000318a0a0400001905350200000c282c810000060544408000002c84204000018853502000000d28881000000580640800003206020400001805350200000052008100000421444080000310a6a0000001943010200000c4a0887000006414d40800002908221c00001940190200000840048100000431084080000288a0204000010c4210200000a821081000006510840800003286021c000014c4210200000a6a988100000601084080000300a6a04000001203902000008400c8100000650404180000320a6a0000001805350000000a418087
  | 7, 2 => 0xc029a8100000431084000000310a6a0000001504210200000c829a81000000280240800003206020400000160290200000caa188100000641494080000318a2a04000014d5310600000a82088700000058024080000014a2204000018c42502000000d28881000006114d43800002880120400001805350000000a021a890000005908408000029aa6204000010440102000008621083000006414d400000002c80204000018c2010200000842888100000511004080000310a6a0400001902010200000a6a9885000006414d42800002886020400001885350200000a6a988000000541484380000310a6a0400001804210200000c429a87
  | 7, 3 => 0xc61008100000058024080000014a220400001905350200000c818885000006414d40800002188420400001885350600000c620281000004310840000000148020400001440090200000a6a988000000654c8408000002ca2204000010c4210200000ca21a81000006414d4180000320a6a04000000a0190200000c029a8000000420c8408000001c8420400001885350200000c429a8300000601084080000312a620000001903210200000a421a8900000651084080000320a6a0c000014c4210200000862888100000420064080000298802040000016049020000080180810000053508408000029aa620c000001a5110200000c6a8081
  | 7, 4 => 0x84208870000063100408000029aa621400001885350000000c229a850000054144408000002c80204000001a42102000000721081000006214d408000028086a24000010c5110200000c6210810000064084428000021884204000014440102000000b00c810000053144408000021884200000000e42102000008400c8100000530c04080000320a6a1c00001905350600000a6a9885000006014d4000000034a2204000010c4210000000a821881000006014d40800002188421400001805350200000c620081000006414d4180000318a4a0400000160290200000c019281000006210d4080000310a6a0000001905350e00000a821080
  | 7, 5 => 0x72108100000631004080000300a6a04000001a401020000064200810000060108408000029886204000014c4010200000a419081000000390040800003108020400001885350000000c420081000006010d408000000c80204000014d5310200000c6a108100000420064080000320a6a140000006401020000084a10910000062504438000029a8420400001895310200000c429a850000053500408000028282224000014843512000008621080000004350c448000032a602040000180535000000084100810000043108408000029aa621c000018c5450200000052008100000640c8408000029084204000014d51102000000b28881
  | 7, 6 => 0xc829a8500000431084180000300a6a04000014d5310000000862108300000635484080000320a6a0400001954210200000ca21081000006214d41800003206420400001403010200000c62a281000005354c42800003108020400001085110200000c029a810000063108408000020880200000000e0290200000c229a81000006214d408000002c80204000010c42102000000d210810000003802408000031aa220400000c02010200000c8014810000054148438000028880204000000a0190200000a621291000005414c408000031aa8204000018505902000008621083000004310840800002106420400001805350200000a820081
  | 7, 7 => 0xc429a83000005354c4080000320a6a14000010d4311200000a6a988300000541084080000320a6a00000000e0290200000c229a81000006310040800002104020400001002010200000c2a0081000005250c448000001c0120400001504310000000a421081000000380a408000002c07204000018053500000000500c81000005210040800002988620400001905350000000c429a810000032144408000001c01204000000e5110200000c829a800000006908408000021884214000018505902000000d20081000006414d428000002c0320400000164210200000a829087000006214d41800002a08221c00001885350200000c229a87
  | 7, 8 => 0x901481000005354c40000002a084204000014d5310600000caa1081000005410040800000240120400001905350e00000c819081000004214440800002a08020000001885350a00000c621081000005354c408000029aa621c00000160390200000a021a8900000521044380000302a2200000019053506000000728881000000580e408000032864a0400000160190200000a6a9887000006114d4280000320a0a0400000c84010200000c829a87000000390040800000142020c00001884010200000072888100000320c44880000300a8a04000000e0190200000c42a2810000054108408000000c80204000014d4010200000c6a1081
  | 7, 9 => 0xa60808300000058124080000310a6a1c00001885350200000c029a80000006214d4080000320a6a04000014d5310000000c829a85000006014d4000000024a220400001002010200000c2a0081000006114d428000031aa8204000014840102000000b01481000006114d428000021884200000014c32102000000b004810000004806408000001c8020400001805350200000c602c81000006414d418000021884200000010c4210000000c429a850000003900408000002c2020c00000064010200000862108500000511094880000320a6a0400001905350e00000842088700000520c0438000021884214000018d0590200000a421a89
  | 7, 10 => 0x8621083000005414c40800002a086204000000e0190200000c0212810000054104438000021001204000019053502000008621081000006150040800002188421400001044010200000c229a87000006414d408000030a0b204000018c20502000008418081000005354c4080000320602040000190535020000086210830000041100408000002ca220400001805250200000a821080000006214140800003288420400001505210e00000c429a80000006414d40000002a0a2204000010c4210200000ca2108100000431084180000310a6a00000000e0190200000c429a85000005354c4380000310a6a14000014d5310200000c621081
  | 7, 11 => 0xca18081000006014d4080000308a6a1c00001944210200000ca21081000004310840000002a0a220400000164010200000c429a830000003806408000029aa620000001845350a00000c229a87
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 9 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 63) ||| (((v >>> 6) &&& 7) <<< 8) ||| ((v >>> 9) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_5 roots_5 8 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 9 s ws hint
  | 2 => checkCutEntry dom_26 roots_26 6 s ws hint
  | 3 => checkCutEntry dom_27 roots_27 8 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 5 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 6 => checkCutEntry dom_34 roots_34 6 s ws hint
  | 7 => checkCutEntry dom_41 roots_41 8 s ws hint
  | 8 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 9 => checkCutEntry dom_4 roots_4 7 s ws hint
  | 10 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 11 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 12 => checkCutEntry dom_14 roots_14 6 s ws hint
  | 13 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 14 => checkCutEntry dom_16 roots_16 5 s ws hint
  | 15 => checkCutEntry dom_17 roots_17 7 s ws hint
  | 16 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 17 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 18 => checkCutEntry dom_36 roots_36 6 s ws hint
  | 19 => checkCutEntry dom_47 roots_47 5 s ws hint
  | 20 => checkCutEntry dom_1 roots_1 4 s ws hint
  | 21 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 22 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 23 => checkCutEntry dom_49 roots_49 5 s ws hint
  | 24 => checkCutEntry dom_24 roots_24 4 s ws hint
  | 25 => checkCutEntry dom_33 roots_33 5 s ws hint
  | 26 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 27 => checkCutEntry dom_2 roots_2 4 s ws hint
  | 28 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 29 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 30 => checkCutEntry dom_3 roots_3 4 s ws hint
  | 31 => checkCutEntry dom_32 roots_32 4 s ws hint
  | 32 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 33 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 128)) 16 (i % 128)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 41)) 49 (i % 41))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_52 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_36 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_52 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_52 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_52 == dom_52) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_52 goalM u ys) : RunD dom_52 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_52 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 41 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 41 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 121 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 121 → Z 6 i = true := (range_split z6_0 (range_split z6_16 (range_split z6_32 (range_split z6_48 (range_split z6_64 (range_split z6_80 (range_split z6_96 z6_112)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 291 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 291 → Z 7 i = true := (range_split z7_0 (range_split z7_16 (range_split z7_32 (range_split z7_48 (range_split z7_64 (range_split z7_80 (range_split z7_96 (range_split z7_112 (range_split z7_128 (range_split z7_144 (range_split z7_160 (range_split z7_176 (range_split z7_192 (range_split z7_208 (range_split z7_224 (range_split z7_240 (range_split z7_256 (range_split z7_272 z7_288))))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 268 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 268 → Z 8 i = true := (range_split z8_0 (range_split z8_16 (range_split z8_32 (range_split z8_48 (range_split z8_64 (range_split z8_80 (range_split z8_96 (range_split z8_112 (range_split z8_128 (range_split z8_144 (range_split z8_160 (range_split z8_176 (range_split z8_192 (range_split z8_208 (range_split z8_224 (range_split z8_240 z8_256))))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 29 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 29 → Z 9 i = true := (range_split z9_0 z9_16)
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
def RootG (s : Nat) : Bool :=
  scr dom_52 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_52 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_52 roots_52 goal_52 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_52 goal_52 := by
    have h0 : isConstB dom_52 goal_52 = false := by decide +kernel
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

end S_52

theorem low_52 : Lower dom_52 roots_52 goal_52 11 := S_52.noCircuit

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_52_bits : ∀ r : Fin 128, roots_52.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_52_lt : ∀ r : Fin 128, dom_52.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_52 T)
    (hlow : Lower dom_52 roots_52 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_52, Avail mask256 roots_52 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_52 hfan 0 roots_52 roots_52 rfl hsup0
  set out := (execN C.gates roots_52).getD C.output 0
  have hout : out &&& dom_52 = T &&& dom_52 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_52_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_52 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_52_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_52).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_52)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_52.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have hN : dom_52 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_52).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdN : dom_52 &&& mask256 = dom_52 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_52 = T &&& dom_52 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_52, hdN, hout]
  have hnc_m : ¬ IsConst dom_52 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdN]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_52 roots_52 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_52, hdN]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdN hdN hnc_m hrun (show NatReach dom_52 roots_52 0 roots_52 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336279024963080726472349199820589629440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT7 : ∀ r : Fin 128, goal_52.testBit r.val = (336279024963080726472349199820589629440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336279024963080726472349199820589629440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (336279024963080726472349199820589629440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_52 11 hT7 (by unfold IsConst; decide) low_52

end PEqualNP.Outside.V_meta_113368__k11_aux

theorem PEqualNP.Outside.V_meta_113368__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336279024963080726472349199820589629440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336279024963080726472349199820589629440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113368__k11_aux.upper, PEqualNP.Outside.V_meta_113368__k11_aux.lower⟩
