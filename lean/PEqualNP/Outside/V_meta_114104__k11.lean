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

namespace PEqualNP.Outside.V_meta_114104__k11_aux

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





def dom_d4_01_10 : Nat := 0x2222222222222222
def goal_d4_01_10 : Nat := 0x2220200020000000
def roots_d4_01_10 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_41 : Nat := 0x5555000055550000
def goal_d4_00_41 : Nat := 0x5554000040000000
def roots_d4_00_41 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d4_00_10 : Nat := 0x1111111111111111
def goal_d4_00_10 : Nat := 0x1110100000000000
def roots_d4_00_10 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_11 : Nat := 0x4444444444444444
def goal_d4_00_11 : Nat := 0x4444400040000000
def roots_d4_00_11 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_01_11 : Nat := 0x8888888888888888
def goal_d4_01_11 : Nat := 0x8888800080000000
def roots_d4_01_11 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_21 : Nat := 0x5050505050505050
def goal_d4_00_21 : Nat := 0x5050500040000000
def roots_d4_00_21 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_00_31 : Nat := 0x5500550055005500
def goal_d4_00_31 : Nat := 0x5500500040000000
def roots_d4_00_31 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_01_41 : Nat := 0xaaaa0000aaaa0000
def goal_d4_01_41 : Nat := 0xaaa80000a0000000
def roots_d4_01_41 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d4_00_51 : Nat := 0x5555555500000000
def goal_d4_00_51 : Nat := 0x5554500000000000
def roots_d4_00_51 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_d4_01_51 : Nat := 0xaaaaaaaa00000000
def goal_d4_01_51 : Nat := 0xaaa8a00000000000
def roots_d4_01_51 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_d4_10_21 : Nat := 0x3030303030303030
def goal_d4_10_21 : Nat := 0x3030300020000000
def roots_d4_10_21 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_10_31 : Nat := 0x3300330033003300
def goal_d4_10_31 : Nat := 0x3300300020000000
def roots_d4_10_31 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d4_10_41 : Nat := 0x3333000033330000
def goal_d4_10_41 : Nat := 0x3330000020000000
def roots_d4_10_41 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d5_00 : Nat := 0x5555555555555555
def goal_d5_00 : Nat := 0x5554500040000000
def roots_d5_00 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_01 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_d5_01 : Nat := 0xaaa8a000a0000000
def roots_d5_01 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_10 : Nat := 0x3333333333333333
def goal_d5_10 : Nat := 0x3330300020000000
def roots_d5_10 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_41 : Nat := 0xffff0000ffff0000
def goal_d5_41 : Nat := 0xfffc0000e0000000
def roots_d5_41 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d5_21 : Nat := 0xf0f0f0f0f0f0f0f0
def goal_d5_21 : Nat := 0xf0f0f000e0000000
def roots_d5_21 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_31 : Nat := 0xff00ff00ff00ff00
def goal_d5_31 : Nat := 0xff00f000e0000000
def roots_d5_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffcf000e0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_d4_01_10
def pairsG : List (Nat × Nat) := [(13, 29), (13, 45), (21, 29), (21, 53), (25, 29), (25, 57), (37, 45), (37, 53), (41, 45), (41, 57), (49, 53), (49, 57)]
def r1sG : List Nat := [13, 13, 21, 21, 25, 25, 37, 37, 41, 41, 49, 49]
def r2sG : List Nat := [29, 45, 29, 53, 29, 57, 45, 53, 45, 57, 53, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_01_10.map (· &&& dom_d4_01_10)
def goalM : Nat := goal_d4_01_10 &&& dom_d4_01_10
def NN : Nat → Nat
  | 2 => 8
  | 3 => 23
  | 4 => 25
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x4e0052832f0c593c262968c420b820061e68e62b18d6489c08f8b927085f1b75
  | 3, 0 => 0xa1eace2e9a9f761d498f38cf3bc0ccd338cc6dc532b38b5927dbac27262d201222bb5f5d1fb11ef317d7bc781550d32a149318ec13c4fe9512cef6f80fba85310f349d8308f8b927085f1b7507ad9f5f0124abe10065554800391bf3
  | 4, 0 => 0x9a9f761d645cc5a36024e2b354554ffe53ba0d42479b00ab33d8cd67308318ff2e94e5902c8a758b25f58ea81fb11ef31bb49c9516f07209149318ec1262b9b01112606b0f349d830ecc5ae40c6b5c7d092dcfe9079f3e1904829cac003e4798003b8af1
  | 5, 0 => 0x9a9f761d645cc5a353ba0d422c8a758b1262b9b0
  | 6, 0 => 0x9a9f761d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22220000202000002222000020000000222200000000000022202220222022202220222000000000222022002220220022200000222000002200220222002202220022002200220022002200200020002200220020000000220022000000000022002000220020002200000022000000202020222020202220202020222222222020202020202020202020202020000020202020200020002020202000000000202020002020200020202000202000002020000020200000200020002000200020002000000000000202020222222222020202020000000002000200020002000022002200220022000002020000020200000000222222220000000022220000
  | 0, 1 => 0x222222222220222022222222220022002222222220202020222222222020000022222222020202022222222200000000222222200000000022222200000000002222202022222020222220200000000022222000222220002222200022220000222220000000000022220000222200002222000022000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2964832948b32248f31d5ca32050d31d54f31d5ce3216c83
  | 3, 0, 0 => 0xa635cf4a615cf49a55c94a215cf4a605cd475448f49615c94a6160f4a615d14b215cc4a5a48f4a5e5cf4a5f5cf4a593c849e148f4a655c94a6158f401d5ce30216c839d748f4a645c9485f5cc4b6150d4
  | 4, 0, 0 => 0xa615cf4299a15cf52985740f52ea615cf5298573c35298574cf5298573c75299a15c950084f0c14298573c95298573c2500b215cc4298573c55298573c0500a5f5cf4008573c14298573c4500a6158f42aa615cf52985c5c85298573ce52da605cf52ba615cf5298573c65298573095
  | 5, 0, 0 => 0xa615cf4299a15cf5298573c35298573c95008573c14
  | 6, 0, 0 => 0xa615cf4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 24
  | 3 => 28
  | 4 => 36
  | 5 => 36
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000c000000000000000c0000000000000003ff00000000000003c0000000000000033f000000000000003c000000000000033300000000000003330000000000000303000000000000030000000000000003000000000000000033000000000000003000000000000000cf00000000000000ff00000000000000cf00000000000000cc00000000000000c300000000000000c0000000000000000f000000000000000c000000000000000c000000000000000300000000000000000000000000000f3f0000000000000f0000000000000003300000000000000ccc0000000000000300000000000000003f000000000000003c
  | 0, 1 => 0xfff0000000000000ff30000000000000fcf0000000000000fcc0000000000000ff00000000000000fc00000000000000fc00000000000000f000000000000000cff0000000000000cc00000000000000c3f0000000000000c3c0000000000000c000000000000000c3c0000000000000c30
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebd0000000000000ebd0000000000000ea80000000000000fff0000000000000fea0000000000000fff0000000000000ebd0000000000000b770000000000000b770000000000000b770000000000000b770000000000000b620000000000000b770000000000000a3500000000000005df00000000000005df00000000000005df00000000000005df00000000000005df00000000000005ca00000000000005df00000000000005df000000000000049d000000000000015700000000000001420000000000000a350000000000000a200000000000000a200000000000000488000000000000000000000000000000150000000000000015
  | 0, 1 => 0xfff0000000000000fff0000000000000fff0000000000000fff0000000000000fea0000000000000fea0000000000000fea0000000000000fea0000000000000fff0000000000000fea0000000000000fff0000000000000fff0000000000000fea0000000000000ebd0000000000000ebd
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_01_10 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_01_10 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_01_10 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_01_10 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_01_10 == dom_d4_01_10) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_01_10 goalM u ys) : RunD dom_d4_01_10 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_01_10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 8 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 23 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 23 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 25 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 25 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_01_10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d4_01_10 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_01_10 roots_d4_01_10 goal_d4_01_10 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_01_10 goal_d4_01_10 := by
    have h0 : isConstB dom_d4_01_10 goal_d4_01_10 = false := by decide +kernel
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

end S_d4_01_10

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_01_10 : Lower dom_d4_01_10 roots_d4_01_10 goal_d4_01_10 7 := S_d4_01_10.noCircuit

namespace S_d4_00_41
def pairsG : List (Nat × Nat) := [(18, 50), (20, 52), (22, 30), (22, 54), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [18, 20, 22, 22, 24, 26, 26, 28, 28, 48, 48, 48]
def r2sG : List Nat := [50, 52, 30, 54, 56, 30, 58, 30, 60, 50, 52, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_41.map (· &&& dom_d4_00_41)
def goalM : Nat := goal_d4_00_41 &&& dom_d4_00_41
def NN : Nat → Nat
  | 3 => 6
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa60c045a804181c84bc97f6236412211194f7b4f0d4a1cc4
  | 4, 0 => 0x8e52fbc37e5eb5f1763da5de5c8d61985455049629b757b2194f7b4f08562e1802614a6b
  | 5, 0 => 0x194f7b4f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500005500000055550000444400005555000000000000555000005500000055500000505000005544000055440000550000005500000055000000000000005454000054540000505000005050000050500000404000004444000044440000444400000000000044000000440000004040000040400000111100001111000000550000005500000000000055550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x7ad2348a90647ace647b56647ad0647b9064
  | 4, 0, 0 => 0xf5a0c050f62d065005a0c04107ad065007a0c140f5a0c45007ad0640f5a0c250f5a0c55
  | 5, 0, 0 => 0x7ad064
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 24
  | 4 => 32
  | 5 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000e6d0000000000000e0000000000000001f0000000000000018e00000000000001fd00000000000001f0000000000000000000000000000001ef000000000000018e000000000000000c000000000000006d00000000000000000000000000000060000000000000000c0000000000000f920000000000000e0f00000000000001ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fff0000000000000f5b0000000000000dfe0000000000000dfe0000000000000bfd00000000000009f4000000000000095000000000000007ef00000000000005ae00000000000005ae00000000000002ed000000000000024900000000000000e400000000000000ac0000000000000d12000000000000060b00000000000000a4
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_41 == dom_d4_00_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_41 goalM u ys) : RunD dom_d4_00_41 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_00_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d4_00_41 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_00_41 roots_d4_00_41 goal_d4_00_41 6 := by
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
theorem low_d4_00_41 : Lower dom_d4_00_41 roots_d4_00_41 goal_d4_00_41 6 := S_d4_00_41.noCircuit

namespace S_d4_00_10
def pairsG : List (Nat × Nat) := [(12, 44), (20, 52), (24, 56), (28, 60), (36, 44), (36, 52), (40, 44), (40, 56), (48, 52), (48, 56)]
def r1sG : List Nat := [12, 20, 24, 28, 36, 36, 40, 40, 48, 48]
def r2sG : List Nat := [44, 52, 56, 60, 44, 52, 44, 56, 52, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_10.map (· &&& dom_d4_00_10)
def goalM : Nat := goal_d4_00_10 &&& dom_d4_00_10
def NN : Nat → Nat
  | 2 => 3
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb53fccef7afa7e90065290c9
  | 3, 0 => 0xffcaa178c585531974728f3f1e8506e2
  | 4, 0 => 0x1e8506e2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111100001111000011110000000000001100110011001100110011000000000010101010101010101010101000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x111315031183
  | 3, 0, 0 => 0xd194d584d514d594
  | 4, 0, 0 => 0xd594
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
  | 0, 0 => 0x3f0000000000000030e000000000000030000000000000000cd00000000000000c0000000000000003b0000000000000030
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff00000000000003ae00000000000003ae00000000000002dd00000000000002dd000000000000017b000000000000017b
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
def pairsG : List (Nat × Nat) := [(14, 30), (14, 46), (18, 50), (22, 30), (22, 54), (26, 30), (26, 58), (34, 50), (38, 46), (38, 54), (42, 46), (42, 58)]
def r1sG : List Nat := [14, 14, 18, 22, 22, 26, 26, 34, 38, 38, 42, 42]
def r2sG : List Nat := [30, 46, 50, 30, 54, 30, 58, 50, 46, 54, 46, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_11.map (· &&& dom_d4_00_11)
def goalM : Nat := goal_d4_00_11 &&& dom_d4_00_11
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xbde2bae5
  | 3, 0 => 0xccc0572bbde2bae5374e986f27e25497
  | 4, 0 => 0xccc0572b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x44444444000000004444000044440000440044004400440040404040404040404000400040004000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1183
  | 3, 0, 0 => 0x8d1411838c848d04
  | 4, 0, 0 => 0x8d14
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
  | 0, 0 => 0xf80000000000000007c0000000000000c63000000000000031b0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd60000000000000afd0000000000000d6b000000000000073b000000000000052b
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

namespace S_d4_01_11
def pairsG : List (Nat × Nat) := [(15, 31), (15, 47), (19, 51), (23, 31), (23, 55), (27, 31), (27, 59), (35, 51), (39, 47), (39, 55), (43, 47), (43, 59)]
def r1sG : List Nat := [15, 15, 19, 23, 23, 27, 27, 35, 39, 39, 43, 43]
def r2sG : List Nat := [31, 47, 51, 31, 55, 31, 59, 51, 47, 55, 47, 59]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_01_11.map (· &&& dom_d4_01_11)
def goalM : Nat := goal_d4_01_11 &&& dom_d4_01_11
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb4f2f4cc
  | 3, 0 => 0xc99ff602b5ed2b34b4f2f4cc45ad7523
  | 4, 0 => 0x45ad7523
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888000000008888000088880000880088008800880080808080808080808000800080008000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1183
  | 3, 0, 0 => 0x8c848d0411838d14
  | 4, 0, 0 => 0x8d14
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
  | 0, 0 => 0xf80000000000000007c0000000000000c63000000000000031b0000000000000003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd60000000000000afd0000000000000d6b000000000000073b000000000000052b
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_01_11 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_01_11 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_01_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_01_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_01_11 == dom_d4_01_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_01_11 goalM u ys) : RunD dom_d4_01_11 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_01_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_01_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_01_11 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_01_11 roots_d4_01_11 goal_d4_01_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_01_11 goal_d4_01_11 := by
    have h0 : isConstB dom_d4_01_11 goal_d4_01_11 = false := by decide +kernel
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

end S_d4_01_11

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_01_11 : Lower dom_d4_01_11 roots_d4_01_11 goal_d4_01_11 5 := S_d4_01_11.noCircuit

namespace S_d4_00_21
def pairsG : List (Nat × Nat) := [(12, 44), (14, 30), (14, 46), (20, 52), (22, 30), (22, 54), (28, 30), (28, 60), (36, 44), (36, 52), (38, 46), (38, 54)]
def r1sG : List Nat := [12, 14, 14, 20, 22, 22, 28, 28, 36, 36, 38, 38]
def r2sG : List Nat := [44, 30, 46, 52, 30, 54, 30, 60, 44, 52, 46, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_21.map (· &&& dom_d4_00_21)
def goalM : Nat := goal_d4_00_21 &&& dom_d4_00_21
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1bd16f5d09c7495e
  | 3, 0 => 0xc7bc563ebde546406912227962c348d4
  | 4, 0 => 0x62c348d4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050504040404050505050000000005050000050500000505000004040000050005000500050005000500040004000404040404040404040400000404000004000400040004000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x75437633
  | 3, 0, 0 => 0x76414764048764476424
  | 4, 0, 0 => 0x76424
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
  | 0, 0 => 0xf360000000000000f0000000000000000f8000000000000003000000000000000c700000000000000060000000000000c3600000000000000300000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fad0000000000000afa0000000000000afa00000000000005d700000000000005d70000000000000c7600000000000008720000000000000456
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_21 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_21 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_21 == dom_d4_00_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_21 goalM u ys) : RunD dom_d4_00_21 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_00_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_21 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_00_21 roots_d4_00_21 goal_d4_00_21 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_21 goal_d4_00_21 := by
    have h0 : isConstB dom_d4_00_21 goal_d4_00_21 = false := by decide +kernel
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

end S_d4_00_21

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_21 : Lower dom_d4_00_21 roots_d4_00_21 goal_d4_00_21 5 := S_d4_00_21.noCircuit

namespace S_d4_00_31
def pairsG : List (Nat × Nat) := [(12, 44), (14, 30), (14, 46), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (40, 44), (40, 56), (42, 46), (42, 58)]
def r1sG : List Nat := [12, 14, 14, 24, 26, 26, 28, 28, 40, 40, 42, 42]
def r2sG : List Nat := [44, 30, 46, 56, 30, 58, 30, 60, 44, 56, 46, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_31.map (· &&& dom_d4_00_31)
def goalM : Nat := goal_d4_00_31 &&& dom_d4_00_31
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd3db9f425dd6fb6b
  | 3, 0 => 0xc08aa918a766b7094dcef9ba11f4f84d
  | 4, 0 => 0xa766b709
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055004400440055005500000000005500000055000000550000004400000050005000500050005000500040004000440044004400440044000000440000004000400040004000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x75437633
  | 3, 0, 0 => 0x87644764247641476404
  | 4, 0, 0 => 0x76424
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
  | 0, 0 => 0xf360000000000000f0000000000000000f8000000000000003000000000000000c700000000000000060000000000000c3600000000000000300000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fad0000000000000afa0000000000000afa00000000000005d700000000000005d70000000000000c7600000000000008720000000000000456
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_31 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_31 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_31 == dom_d4_00_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_31 goalM u ys) : RunD dom_d4_00_31 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_00_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_31 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_00_31 roots_d4_00_31 goal_d4_00_31 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_31 goal_d4_00_31 := by
    have h0 : isConstB dom_d4_00_31 goal_d4_00_31 = false := by decide +kernel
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

end S_d4_00_31

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_31 : Lower dom_d4_00_31 roots_d4_00_31 goal_d4_00_31 5 := S_d4_00_31.noCircuit

namespace S_d4_01_41
def pairsG : List (Nat × Nat) := [(19, 51), (21, 29), (21, 53), (23, 31), (23, 55), (25, 29), (25, 57), (27, 31), (27, 59), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [19, 21, 21, 23, 23, 25, 25, 27, 27, 49, 49, 49]
def r2sG : List Nat := [51, 29, 53, 31, 55, 29, 57, 31, 59, 51, 53, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_01_41.map (· &&& dom_d4_01_41)
def goalM : Nat := goal_d4_01_41 &&& dom_d4_01_41
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xeb5e3dd016eb183c
  | 3, 0 => 0xfd78be35eb2a90169cb289ca428e90b7
  | 4, 0 => 0x9cb289ca
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000000000000aa880000aa880000aa880000aa000000aa000000aa000000a8a80000a8a80000a8a80000a0a00000a0a00000a0a0000088880000888800008888000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x85338623
  | 3, 0, 0 => 0x85424852048521487524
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
  | 0, 0 => 0xe0000000000000001f900000000000001e000000000000001e0000000000000019f000000000000001e000000000000001e00000000000001990000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf550000000000000bfb0000000000000bfb00000000000009ea00000000000007bf00000000000007bf00000000000004be00000000000003990000000000000311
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_01_41 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_01_41 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_01_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_01_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_01_41 == dom_d4_01_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_01_41 goalM u ys) : RunD dom_d4_01_41 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_01_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_01_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_01_41 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_01_41 roots_d4_01_41 goal_d4_01_41 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_01_41 goal_d4_01_41 := by
    have h0 : isConstB dom_d4_01_41 goal_d4_01_41 = false := by decide +kernel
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

end S_d4_01_41

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_01_41 : Lower dom_d4_01_41 roots_d4_01_41 goal_d4_01_41 5 := S_d4_01_41.noCircuit

namespace S_d4_00_51
def pairsG : List (Nat × Nat) := [(34, 50), (36, 44), (36, 52), (38, 46), (38, 54), (40, 44), (40, 56), (42, 46), (42, 58), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [34, 36, 36, 38, 38, 40, 40, 42, 42, 48, 48, 48]
def r2sG : List Nat := [50, 44, 52, 46, 54, 44, 56, 46, 58, 50, 52, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_00_51.map (· &&& dom_d4_00_51)
def goalM : Nat := goal_d4_00_51 &&& dom_d4_00_51
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x7a743de1056c0eba
  | 3, 0 => 0xb789a6e79accb86b5dcf70d839e833ff
  | 4, 0 => 0xb789a6e7
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055445544000000005544550000000000550055000000000054545454000000005454505000000000505050500000000044444444000000004444000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x86238533
  | 3, 0, 0 => 0x85214875248542485204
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
  | 0, 0 => 0xe0000000000000001f900000000000001e000000000000001e0000000000000019f000000000000001e000000000000001e00000000000001990000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf550000000000000bfb0000000000000bfb00000000000009ea00000000000007bf00000000000007bf00000000000004be00000000000003990000000000000311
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_00_51 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_00_51 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_00_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_00_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_00_51 == dom_d4_00_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_00_51 goalM u ys) : RunD dom_d4_00_51 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_00_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_00_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_00_51 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_00_51 roots_d4_00_51 goal_d4_00_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_00_51 goal_d4_00_51 := by
    have h0 : isConstB dom_d4_00_51 goal_d4_00_51 = false := by decide +kernel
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

end S_d4_00_51

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_00_51 : Lower dom_d4_00_51 roots_d4_00_51 goal_d4_00_51 5 := S_d4_00_51.noCircuit

namespace S_d4_01_51
def pairsG : List (Nat × Nat) := [(35, 51), (37, 45), (37, 53), (39, 47), (39, 55), (41, 45), (41, 57), (43, 47), (43, 59), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [35, 37, 37, 39, 39, 41, 41, 43, 43, 49, 49, 49]
def r2sG : List Nat := [51, 45, 53, 47, 55, 45, 57, 47, 59, 51, 53, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_01_51.map (· &&& dom_d4_01_51)
def goalM : Nat := goal_d4_01_51 &&& dom_d4_01_51
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xed1241a938ea745f
  | 3, 0 => 0xc40852f3b86f6b0cabbd0098269c89ab
  | 4, 0 => 0xabbd0098
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000000000000aa88aa8800000000aa88aa0000000000aa00aa0000000000a8a8a8a800000000a8a8a0a000000000a0a0a0a00000000088888888000000008888000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x86238533
  | 3, 0, 0 => 0x85424875248521485204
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
  | 0, 0 => 0xe0000000000000001f900000000000001e000000000000001e0000000000000019f000000000000001e000000000000001e00000000000001990000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf550000000000000bfb0000000000000bfb00000000000009ea00000000000007bf00000000000007bf00000000000004be00000000000003990000000000000311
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_01_51 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_01_51 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_01_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_01_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_01_51 == dom_d4_01_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_01_51 goalM u ys) : RunD dom_d4_01_51 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_01_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_01_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_01_51 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_01_51 roots_d4_01_51 goal_d4_01_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_01_51 goal_d4_01_51 := by
    have h0 : isConstB dom_d4_01_51 goal_d4_01_51 = false := by decide +kernel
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

end S_d4_01_51

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_01_51 : Lower dom_d4_01_51 roots_d4_01_51 goal_d4_01_51 5 := S_d4_01_51.noCircuit

namespace S_d4_10_21
def pairsG : List (Nat × Nat) := [(12, 44), (13, 29), (13, 45), (20, 52), (21, 29), (21, 53), (28, 29), (28, 60), (36, 44), (36, 52), (37, 45), (37, 53)]
def r1sG : List Nat := [12, 13, 13, 20, 21, 21, 28, 28, 36, 36, 37, 37]
def r2sG : List Nat := [44, 29, 45, 52, 29, 53, 29, 60, 44, 52, 45, 53]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_10_21.map (· &&& dom_d4_10_21)
def goalM : Nat := goal_d4_10_21 &&& dom_d4_10_21
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc255fd1ca521b5b5
  | 3, 0 => 0x661d990a3d4267b4245ae5480968bb10
  | 4, 0 => 0x3d4267b4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030302020202030303030000000003030000030300000303000002020000030003000300030003000300020002000202020202020202020200000202000002000200020002000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x76337543
  | 3, 0, 0 => 0x76404764248764476414
  | 4, 0, 0 => 0x76424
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
  | 0, 0 => 0xf360000000000000f0000000000000000f8000000000000003000000000000000c700000000000000060000000000000c3600000000000000300000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fad0000000000000afa0000000000000afa00000000000005d700000000000005d70000000000000c7600000000000008720000000000000456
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_10_21 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_10_21 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_10_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_10_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_10_21 == dom_d4_10_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_10_21 goalM u ys) : RunD dom_d4_10_21 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_10_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_10_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_10_21 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_10_21 roots_d4_10_21 goal_d4_10_21 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_10_21 goal_d4_10_21 := by
    have h0 : isConstB dom_d4_10_21 goal_d4_10_21 = false := by decide +kernel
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

end S_d4_10_21

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_10_21 : Lower dom_d4_10_21 roots_d4_10_21 goal_d4_10_21 5 := S_d4_10_21.noCircuit

namespace S_d4_10_31
def pairsG : List (Nat × Nat) := [(12, 44), (13, 29), (13, 45), (24, 56), (25, 29), (25, 57), (28, 29), (28, 60), (40, 44), (40, 56), (41, 45), (41, 57)]
def r1sG : List Nat := [12, 13, 13, 24, 25, 25, 28, 28, 40, 40, 41, 41]
def r2sG : List Nat := [44, 29, 45, 56, 29, 57, 29, 60, 44, 56, 45, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_10_31.map (· &&& dom_d4_10_31)
def goalM : Nat := goal_d4_10_31 &&& dom_d4_10_31
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb44e58dc872c746b
  | 3, 0 => 0xd93c9e3699539e8f798f33bd2af41059
  | 4, 0 => 0xd93c9e36
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033002200220033003300000000003300000033000000330000002200000030003000300030003000300020002000220022002200220022000000220000002000200020002000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x75437633
  | 3, 0, 0 => 0x76424764148764476404
  | 4, 0, 0 => 0x76424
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
  | 0, 0 => 0xf360000000000000f0000000000000000f8000000000000003000000000000000c700000000000000060000000000000c3600000000000000300000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fad0000000000000afa0000000000000afa00000000000005d700000000000005d70000000000000c7600000000000008720000000000000456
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_10_31 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_10_31 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_10_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_10_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_10_31 == dom_d4_10_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_10_31 goalM u ys) : RunD dom_d4_10_31 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_10_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_10_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_10_31 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_10_31 roots_d4_10_31 goal_d4_10_31 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_10_31 goal_d4_10_31 := by
    have h0 : isConstB dom_d4_10_31 goal_d4_10_31 = false := by decide +kernel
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

end S_d4_10_31

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_10_31 : Lower dom_d4_10_31 roots_d4_10_31 goal_d4_10_31 5 := S_d4_10_31.noCircuit

namespace S_d4_10_41
def pairsG : List (Nat × Nat) := [(20, 52), (21, 29), (21, 53), (24, 56), (25, 29), (25, 57), (28, 29), (28, 60), (48, 52), (48, 56), (49, 53), (49, 57)]
def r1sG : List Nat := [20, 21, 21, 24, 25, 25, 28, 28, 48, 48, 49, 49]
def r2sG : List Nat := [52, 29, 53, 56, 29, 57, 29, 60, 52, 56, 53, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_10_41.map (· &&& dom_d4_10_41)
def goalM : Nat := goal_d4_10_41 &&& dom_d4_10_41
def NN : Nat → Nat
  | 2 => 2
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc3387a1378e24e3b
  | 3, 0 => 0xfb8afb3cf3481706dd295396a83dbfc6
  | 4, 0 => 0xf3481706
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300002222000033330000000000003300000033000000330000002200000030300000303000003030000020200000222200002222000022000000220000002020000020200000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x75437633
  | 3, 0, 0 => 0x87644764247640476414
  | 4, 0, 0 => 0x76424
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
  | 0, 0 => 0xf360000000000000f0000000000000000f8000000000000003000000000000000c700000000000000060000000000000c3600000000000000300000000000000006
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000fad0000000000000afa0000000000000afa00000000000005d700000000000005d70000000000000c7600000000000008720000000000000456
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_10_41 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_10_41 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_10_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_10_41 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_10_41 == dom_d4_10_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d4_10_41 goalM u ys) : RunD dom_d4_10_41 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_10_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
  scr dom_d4_10_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_d4_10_41 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d4_10_41 roots_d4_10_41 goal_d4_10_41 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_10_41 goal_d4_10_41 := by
    have h0 : isConstB dom_d4_10_41 goal_d4_10_41 = false := by decide +kernel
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

end S_d4_10_41

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_10_41 : Lower dom_d4_10_41 roots_d4_10_41 goal_d4_10_41 5 := S_d4_10_41.noCircuit

namespace S_d5_00
def pairsG : List (Nat × Nat) := [(12, 44), (14, 30), (14, 46), (18, 50), (20, 52), (22, 30), (22, 54), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (34, 50), (36, 44), (36, 52), (38, 46), (38, 54), (40, 44), (40, 56), (42, 46), (42, 58), (48, 50), (48, 52), (48, 56)]
def r1sG : List Nat := [12, 14, 14, 18, 20, 22, 22, 24, 26, 26, 28, 28, 34, 36, 36, 38, 38, 40, 40, 42, 42, 48, 48, 48]
def r2sG : List Nat := [44, 30, 46, 50, 52, 30, 54, 56, 30, 58, 30, 60, 50, 44, 52, 46, 54, 44, 56, 46, 58, 50, 52, 56]
def mpG : Nat := 0xffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_00.map (· &&& dom_d5_00)
def goalM : Nat := goal_d5_00 &&& dom_d5_00
def NN : Nat → Nat
  | 5 => 9
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xef2965b0880bc0d278b9ff2d4fbab9ca4c17295e44a85b6437f771661bcc3b7f124076b7
  | 6, 0 => 0x5911a887569ac6563b0ed12129f7f087257b90e6
  | 7, 0 => 0x35c580f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555555550000000055550000555500005500550055005500545454544444444450505050505050505050505000000000500050005000500050005000000000004444444444444444111111111111111105550555055505550505050505050505005500555555555500550055005500550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xed6315edca7660dca505edcba960da6105edca626edca6460edc535edc9866
  | 6, 0, 0 => 0xedca9660edca55edca8660eda6150dca605
  | 7, 0, 0 => 0xedca65
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 28
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000e00ff800000000001e0f87000000000019f36e000000000001ec77000000000001e0000000000000000c070000000000000000000000000019936e0000000000e66c910000000000fff3f80000000000fe13880000000000e1ffff0000000000e1f0780000000000000fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffadd0000000000f55ffa00000000009eafa700000000007bff7f00000000004bed7700000000004be85500000000000aad2700000000000aa805000000000039976e0000000000c668910000000000f552d80000000000b41288000000000061557a00000000006150580000000000000522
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 9
  | 5 => 33
  | 6 => 19
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x7bcd0e7b6d16b25c6d042d885e1b3e9a4cf71a8e40ba8f8d3967ebf5172c945e035c580f
  | 5, 0 => 0xe9d9c43ddcaa61c2d7ea3305d2e238e1cb20a422c7ae544eb37d5208a8978d17966e08568cfac4db8b8b89ae80dac81b7ddd2d0c766da11975ca2cf4628b41d56057ef0c5e46c1f85bdb8f6b53f9db2f4711781a41c74dca4068f95b367d9f6534174d7d32e395bb23ed046d18c8ea1e187ac7ff0a0f349003ecc87803d8915f035c580f
  | 6, 0 => 0xefd6c490d6a7803bc1b31fc3b2219fc08ce7882485fdf5fa7ddd2d0c6d5bf1c16aec87d76a0f9a13628b41d55ebb8f444711781a3f09a1d939bc5694270f91ce26053dce1b71adf4035c580f
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x401020c1103000005000004000000000002000003000001000000
  | 5, 0 => 0x100000200000100000500000200000000000308410008410000210000000300e10000000100000300000400000500a1000c810000e1000c01010000030c81000000020c41000c4100000004006100000003084100000003000002000000000000
  | 6, 0 => 0x2000000000000000004000000000001000001000003000001000005000000000003000000000000000002000000000000000000
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 8 0 (CN1 s)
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
  | 0 => checkCutEntry dom_d4_00_41 roots_d4_00_41 6 s ws hint
  | 1 => checkCutEntry dom_d4_00_10 roots_d4_00_10 5 s ws hint
  | 2 => checkCutEntry dom_d4_00_11 roots_d4_00_11 5 s ws hint
  | 3 => checkCutEntry dom_d4_00_21 roots_d4_00_21 5 s ws hint
  | 4 => checkCutEntry dom_d4_00_31 roots_d4_00_31 5 s ws hint
  | 5 => checkCutEntry dom_d4_00_51 roots_d4_00_51 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_51 _ hc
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_00 == dom_d5_00) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_00 goalM u ys) : RunD dom_d5_00 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_00 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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

namespace S_d5_01
def pairsG : List (Nat × Nat) := [(13, 29), (13, 45), (15, 31), (15, 47), (19, 51), (21, 29), (21, 53), (23, 31), (23, 55), (25, 29), (25, 57), (27, 31), (27, 59), (35, 51), (37, 45), (37, 53), (39, 47), (39, 55), (41, 45), (41, 57), (43, 47), (43, 59), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [13, 13, 15, 15, 19, 21, 21, 23, 23, 25, 25, 27, 27, 35, 37, 37, 39, 39, 41, 41, 43, 43, 49, 49, 49]
def r2sG : List Nat := [29, 45, 31, 47, 51, 29, 53, 31, 55, 29, 57, 31, 59, 51, 45, 53, 47, 55, 45, 57, 47, 59, 51, 53, 57]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_01.map (· &&& dom_d5_01)
def goalM : Nat := goal_d5_01 &&& dom_d5_01
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x75385509
  | 5, 0 => 0x75385509
  | 6, 0 => 0x75385509
  | 7, 0 => 0x75385509
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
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
  | 0 => checkCutEntry dom_d4_01_10 roots_d4_01_10 7 s ws hint
  | 1 => checkCutEntry dom_d4_01_11 roots_d4_01_11 5 s ws hint
  | 2 => checkCutEntry dom_d4_01_41 roots_d4_01_41 5 s ws hint
  | 3 => checkCutEntry dom_d4_01_51 roots_d4_01_51 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_51 _ hc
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_01 == dom_d5_01) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_01 goalM u ys) : RunD dom_d5_01 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_01 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 0 → Z 7 i = true := by omega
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
  scr dom_d5_01 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d5_01 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d5_01 roots_d5_01 goal_d5_01 8 := by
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
theorem low_d5_01 : Lower dom_d5_01 roots_d5_01 goal_d5_01 8 := S_d5_01.noCircuit

namespace S_d5_10
def pairsG : List (Nat × Nat) := [(12, 44), (13, 29), (13, 45), (20, 52), (21, 29), (21, 53), (24, 56), (25, 29), (25, 57), (28, 29), (28, 60), (36, 44), (36, 52), (37, 45), (37, 53), (40, 44), (40, 56), (41, 45), (41, 57), (48, 52), (48, 56), (49, 53), (49, 57)]
def r1sG : List Nat := [12, 13, 13, 20, 21, 21, 24, 25, 25, 28, 28, 36, 36, 37, 37, 40, 40, 41, 41, 48, 48, 49, 49]
def r2sG : List Nat := [44, 29, 45, 52, 29, 53, 56, 29, 57, 29, 60, 44, 52, 45, 53, 44, 56, 45, 57, 52, 56, 53, 57]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_10.map (· &&& dom_d5_10)
def goalM : Nat := goal_d5_10 &&& dom_d5_10
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0xeb72542e
  | 5, 0 => 0xeb72542e
  | 6, 0 => 0xeb72542e
  | 7, 0 => 0xeb72542e
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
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
  | 0 => checkCutEntry dom_d4_01_10 roots_d4_01_10 7 s ws hint
  | 1 => checkCutEntry dom_d4_00_10 roots_d4_00_10 5 s ws hint
  | 2 => checkCutEntry dom_d4_10_21 roots_d4_10_21 5 s ws hint
  | 3 => checkCutEntry dom_d4_10_31 roots_d4_10_31 5 s ws hint
  | 4 => checkCutEntry dom_d4_10_41 roots_d4_10_41 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_41 _ hc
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_10 == dom_d5_10) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_10 goalM u ys) : RunD dom_d5_10 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_10 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 0 → Z 7 i = true := by omega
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
  scr dom_d5_10 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d5_10 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d5_10 roots_d5_10 goal_d5_10 8 := by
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
theorem low_d5_10 : Lower dom_d5_10 roots_d5_10 goal_d5_10 8 := S_d5_10.noCircuit

namespace S_d5_41
def pairsG : List (Nat × Nat) := [(18, 50), (19, 51), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 29), (28, 30), (28, 60), (48, 50), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [18, 19, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 28, 28, 28, 48, 48, 48, 49, 49, 49]
def r2sG : List Nat := [50, 51, 52, 29, 53, 30, 54, 31, 55, 56, 29, 57, 30, 58, 31, 59, 29, 30, 60, 50, 52, 56, 51, 53, 57]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_41.map (· &&& dom_d5_41)
def goalM : Nat := goal_d5_41 &&& dom_d5_41
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x3eb59e01
  | 5, 0 => 0x3eb59e01
  | 6, 0 => 0x3eb59e01
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | 6, 0 => 0x0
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
  | 0 => checkCutEntry dom_d4_00_41 roots_d4_00_41 6 s ws hint
  | 1 => checkCutEntry dom_d4_01_41 roots_d4_01_41 5 s ws hint
  | 2 => checkCutEntry dom_d4_10_41 roots_d4_10_41 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_41 _ hc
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_41 == dom_d5_41) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_41 goalM u ys) : RunD dom_d5_41 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 0 → Z 6 i = true := by omega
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
  scr dom_d5_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d5_41 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d5_41 roots_d5_41 goal_d5_41 7 := by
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
theorem low_d5_41 : Lower dom_d5_41 roots_d5_41 goal_d5_41 7 := S_d5_41.noCircuit

namespace S_d5_21
def pairsG : List (Nat × Nat) := [(12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (28, 29), (28, 30), (28, 60), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55)]
def r1sG : List Nat := [12, 13, 13, 14, 14, 15, 15, 20, 21, 21, 22, 22, 23, 23, 28, 28, 28, 36, 36, 37, 37, 38, 38, 39, 39]
def r2sG : List Nat := [44, 29, 45, 30, 46, 31, 47, 52, 29, 53, 30, 54, 31, 55, 29, 30, 60, 44, 52, 45, 53, 46, 54, 47, 55]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_21.map (· &&& dom_d5_21)
def goalM : Nat := goal_d5_21 &&& dom_d5_21
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x16fa13bf
  | 5, 0 => 0x16fa13bf
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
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
  | 0 => checkCutEntry dom_d4_00_21 roots_d4_00_21 5 s ws hint
  | 1 => checkCutEntry dom_d4_10_21 roots_d4_10_21 5 s ws hint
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_21 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_21 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_21 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_21 == dom_d5_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_21 goalM u ys) : RunD dom_d5_21 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_d5_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_21 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d5_21 roots_d5_21 goal_d5_21 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_21 goal_d5_21 := by
    have h0 : isConstB dom_d5_21 goal_d5_21 = false := by decide +kernel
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

end S_d5_21

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_21 : Lower dom_d5_21 roots_d5_21 goal_d5_21 6 := S_d5_21.noCircuit

namespace S_d5_31
def pairsG : List (Nat × Nat) := [(12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 29), (28, 30), (28, 60), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59)]
def r1sG : List Nat := [12, 13, 13, 14, 14, 15, 15, 24, 25, 25, 26, 26, 27, 27, 28, 28, 28, 40, 40, 41, 41, 42, 42, 43, 43]
def r2sG : List Nat := [44, 29, 45, 30, 46, 31, 47, 56, 29, 57, 30, 58, 31, 59, 29, 30, 60, 44, 56, 45, 57, 46, 58, 47, 59]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_31.map (· &&& dom_d5_31)
def goalM : Nat := goal_d5_31 &&& dom_d5_31
def NN : Nat → Nat
  | _ => 0
def HT : Nat → Nat → Nat
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def stateW : Nat → Nat
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 1 0) :: stateWires n (ids >>> 1)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 1 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 1)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 2, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 2 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 1 0 < 2 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 4, 0 => 0x2e634c68
  | 5, 0 => 0x2e634c68
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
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
  | 0 => checkCutEntry dom_d4_00_31 roots_d4_00_31 5 s ws hint
  | 1 => checkCutEntry dom_d4_10_31 roots_d4_10_31 5 s ws hint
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
theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_31 goalM u ys := by
  simp [autoCut0] at h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_31 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_00_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_10_31 _ hc
  · contradiction
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_31 == dom_d5_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_d5_31 goalM u ys) : RunD dom_d5_31 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_d5_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d5_31 goalM s xsM) : False := by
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
theorem noCircuit : Lower dom_d5_31 roots_d5_31 goal_d5_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d5_31 goal_d5_31 := by
    have h0 : isConstB dom_d5_31 goal_d5_31 = false := by decide +kernel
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

end S_d5_31

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_31 : Lower dom_d5_31 roots_d5_31 goal_d5_31 6 := S_d5_31.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (18, 50), (19, 51), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 29), (28, 30), (28, 60), (34, 50), (35, 51), (36, 44), (36, 52), (37, 45), (37, 53), (38, 46), (38, 54), (39, 47), (39, 55), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (48, 50), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57)]
def r1sG : List Nat := [12, 13, 13, 14, 14, 15, 15, 18, 19, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 28, 28, 28, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 48, 49, 49, 49]
def r2sG : List Nat := [44, 29, 45, 30, 46, 31, 47, 50, 51, 52, 29, 53, 30, 54, 31, 55, 56, 29, 57, 30, 58, 31, 59, 29, 30, 60, 50, 51, 44, 52, 45, 53, 46, 54, 47, 55, 44, 56, 45, 57, 46, 58, 47, 59, 50, 52, 56, 51, 53, 57]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [53975327186482, 54061410954296, 47343880773164, 30885935591966, 30903115199006, 43001467116852, 53975327448626, 29751963560989, 30885935193374, 30851575591454, 47447329485868, 42979992280370, 25353849547806, 30851575853598, 53996785114420]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 10
  | 6 => 43
  | 7 => 62
  | 8 => 11
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa6574ff68c53a04062380df261b0e91e613cf147592a771d41be9c5f2b5fa54f166c0f0f117f5f56
  | 6, 0 => 0xf57b252dec8625ffe83be487ca4bf96cb1a8acd1a29d145098ffa22c950673868ebdc07b8aa377e286ad36be7f34d8e76f3aa4806eff44ff688fae89668bce42627b4a1260ddb893504031084ce1809e4be21296462ac9ca41c1cdee3fcfb1823def49673778128e30c9426c2f15808a2ee7d7bb2de3fa0d21c58bc41dcc5d1e1ca37bc01c10855018cc8b3d0b2f0dec093ab8d008c918cd07b967b606b1bb72041542e70221771700150f75
  | 7, 0 => 0xfbb291def4f145d2f0690558d5b6168fbe37467bbcadaeceb90c46c9b7b16831b5c8990aae53db6da1f453ada0e84436982c71a18dc6a72788639262850c7801825ad7027d7982d879fd453e7869ce09771a26cf69b1cc5d697c62ac6716da7f65b89db761e2d73e595a46d258b170fc5829965057336f715691d2bd5298a4174fc1804b4bd56a7c4b829ffa49b68acc3fecceb13e06ffc93a9e10a93a21984b389c353b37bcaa8234a3069533f675c5319b9c25311401762c5a5fb224bf9b87236beb1621ff46a620f25b391feb21e01d5ac5381a80575218414e14148a079f0e2496a809cbc0b60548d69804cff244024dc656017b6c9d
  | 8, 0 => 0xf38f0373d8dc14aac11b2f8968de9bd255bea23252e77e664aaf6f6f37c904b027e599a21c8794ad086ed4b3
  | 9, 0 => 0xc4412da4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000fcfcfcfcccccccccfcfcccccccccccccfcccfcccccccccccf0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0000000f0f0f0f000000000f0f00000f0f00000f0f0000000000000f000f000f000f000f000f00000000000f0000000f0000000ccccccccccccccccaaaaaaaaaaaaaaaa0fff0fff0fff0fff0ff00ff00ff00ff00f0fffff0f0fffff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f00ff00ffffffffff00ff00ffff00ff0000ff00ff00ff00ff00330033333333330000ffffffffffff0000ffff0f0fffff0000ffff00ffffff0000ffff0000ffff00000000ffffffff00000000ffff000000000000f0f0f0f0
  | 0, 1 => 0xffffffffff00ff00ffffffffff000000fffffffff0f0f0f0fffffffff0f00000fffffffff000f000ffffffff0f0f0f0fffffffff00ff00ffffffffff00000000fffff000f000f000ffff0000ffff0000ffff0000ff000000ffff0000f0f00000ffff0000f0000000ffff000000000000fffcfffcccccccccfff0fff0fff0fff0fff0fff000000000fff00000fff00000ffccffccccccccccffcc0000cccc0000ff0fff0fff0fff0fff00ff00ff00ff00ff00ff00f000f000ff00ff00f0000000ff00ff0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x31bea5105c70be9450602e69140a502d5d14085031bd140e502e9a0690502b85a4505020691404502c8d7450502f6914095
  | 6, 0, 0 => 0xc69511403600b63691402600c6f9d4450600c6f8d8450600c5140b203631ae78da45070002d8d7450500be379a402600c6f8da407600c6faa3690600c6d8d7450631c2f8da450700deb8da450600c6f99a408600da35d1403600be2691402600d6f8d745062fae88da450700e2f81140b600c6f79a408600c6379a403600d2f8d7450600c63691405600bee81a450600e2f69140a600c6f8de510631beba54450700c6f897450600c6f8dd690600c6e8d140b600e2f9a0690600be36d14006
  | 6, 0, 1 => 0xc6c8da450600c6fa5140f600c6fa14450600c63651403600be9511402600c6f8dc690600bd140b2026008d140b0c2600c6f8d140c600ae07da450600c6f9636906
  | 7, 0, 0 => 0x31bda5d140870318da5d140370318da450203702f8da5914027031beb6914087c6f8e06974508000c6d8da4506031be35d44507000daf8d74506031be369140a7031bda5114087038be369140270318da5114037033c6f8da450702f8da4500807031be68e06907031be36954507031a63691403702f8da4502c27031be07da4507000c6f8de6906036c6f8d74507031bda5914087036c6f6914087031be369140d7031be78da4507035c6f8da4507031ae37da4507038c636914037031be35944507031be36914007000c6f89a4506
  | 7, 0, 1 => 0x34c6f8da4507031bda4502c870008da4500c260318da4500c27c6fae36944508031bdf6914087031be0691408702f8da4500817031be36934507c6fae98da4508031be369140f7031be36914067000be34502c26031be88da4507031be3691401702f8da5d14027000c6fa544506031be34502c2702fae36914027031bed8da4507031be48d140b7000c6f4502c86031be3692450702f8da5114027000c634502c3602f8db691402702fae381a4507031be36994507032c6f691408702fa636914027
  | 8, 0, 0 => 0xbe3691402631be3691402700c63691403600c6f8d140b631be3697450731be3691408731beb8da450731be3694450731be98da450731be3696450738c6f8da4507
  | 9, 0, 0 => 0xc6f8da4506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 48
  | 7 => 52
  | 8 => 48
  | 9 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff000000000f0ffc78f1f800000f0f0c78f1f800000f0f0c78f1f80000000ff3ffffff0000000ff380fe7f0000000ff380007f0000000ff38000000000000ff0000000000000000380fe000000000000000000000000000380007f0000000000000000000000000380000000000f0f0c78f1f800038cccc866cd660003fffffc7fff8000000ffff07ffe000003fffffc7f01ff0003fff00c7fff800003fff00c7f01800003f00fffffffff0003f00fffff007f0003f00ffc00ff800003f000f3870e0700000fffffffffff00000ffffc7f01ff00000ffffc00ffff00000ffffc00007f0000000003ffffff0000000003ffff80000000000380fe7f
  | 0, 1 => 0x3ffffffff007f0003ffffffff00000003ffffff80fe7f0003ffffff80fe000003ffffff80007f0003fffffc7f01800003fffffc00ff800003fffffc0000000003f0000380007f0003f00003ffff800003f00003ff00000003f0000380fe000003f000038000000003f0000000000000000ffffc78f1f800000ffff3fffe7f00000ffff00000000000000003fffe0000000fff0c78f1f8000000000078f1800003fff00fff01ff00000ff003ff007f00000ff00380007f00000ff00380000000000ff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24aa003ff542a0001bf5fff78fbfd0001bf0faf78fbf800009f5f5f78f1fd0001255ff3aafe7f0001255ff3aafe7f0001255ff3aafe7f0001255ff3aafe7f0001255ff200aa550001200aa3aafe2a0001200aa200aa000000055553aa547f00000555520000550000000003aa542a00009f0f0d78f1f800038cccc8e6cd660003faaaac55ab8000036aaaa055aa000002dff55c5501d50002daa00c5501800002daa00c5501800001b00aadaaffaa0001b00aadaaffaa0001b00aac00ab8000012000a0820e020000055551aa547f0000055550000055000005555000005500000555500000550000000001aa542a0000000001aa542a0000000001aa542a
  | 0, 1 => 0x3ffffffffffff0003ffffffffffff0003ffffffffffff0003ffffffffffff0003ffffffffffff0003fffffe55abd50003fffffe55abd50003fffffe55abd50003ffffffffffff0003faaaafffffaa0003faaaafffffaa0003faaaafffffaa0003faaaafffffaa0003faaaae55ab800003ffffff7dfbfd00036ffff3fffe7f00036ffff255aa5500036aaaa3fffe2a0002dfff5f7df1fd0002daaa0f7df1a80002dff55fff55ff00024ff553ff547f00024ff553ff547f00024ff553ff547f00024ff552550055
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
  | 6 => 40
  | 7 => 159
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 6, 0 => 0xfe398350f72cef68f38f0373f277594aeabacb20da7cd3c9cab50012ca857634c4b91b7eb846f736b6e275be9e32e44785b9a9a86e5c5fff6c7c87c768cb3f2f67c6f1a967172a4e5eec39675ea5e207568dcd2c5535ddd55345d5be46425079400498713c85cd063ac843973119e42728462eef281327e822c209eb1b47200b199019ae181a6cce11b186121183b6d30e0b27c20a11f91c02b6770a029f3ee3
  | 7, 0 => 0xab57cc7fa5dadb1ca3543ceaa25d906d9f97d9159e6da5be9e359d0f9de1f26d9ba359da9aa59463999dd41b95fc082294541aa69355bcee918a1bb0914e91f690fb09dc909427178fb46e078eef222f8e1c536d8d670e778c0dda5088dfa6de876fc4e48654d4f785c5c3237f865e667dadbc587beaf28277ae5aa37712d30176481b1375601f6c72f7503f7171360b7072b5e4703da9186dca514a6c78b7f76bdcb5206b12d45a68e91b7e657cb45e64aae4e863f2d9615c7b4e455bece9ac5b5dd7d85a65019a5a0a32ca599a066658f51fa058e3a69e57c9dc73574b1ddf566bd2f455a51ca75351ef3952f2614851fe20a74e538c5b4e113df34cd792794a6fd5ee4a63bc734997c54647b25a634605ef6f45fd3bdf453a86b944a9e2d341f2c02e41d2bf0740aae90f3c4165823bb253ae3b66f0a53a02ccef399ab0103973bb1b3911fe3f38f1d1a1381e5849376e355c3619d0d135dfbfb634cbefa432bdf15131b5300331261e2f2e04a48b2ce332942abbcbdc291e0d5f28ea03ee28e604b027bc70f8273a726626b4455123a952a820ff64e520ac6fc3207e8d5e2007eaa31ec0cc521817761816d0da4316a30be216732f660d37ae6a0c8dd7b70b72d54e0af915d70959424e093e7fc408f390180898676806ffe731064aa23b0571bfa703fdce7e02ab78eb02524c7601c33aa201bf35eb015d72af005c6679
  | 7, 1 => 0xf7291f98ee389bd9ebb7bd31e95649a8e7104bd9e4ba9a6be27a4414dce62f1fda53d4c7d8dc14aad787fa1ad5350b19cf4f66b8cf37d219cea35adfc9ffc460c8810bfec7c7554bc551a00bc4b54baec3c265e0c125af35c0902757bc69e762ba1c5952b27e43d4b246c681b101ec0db006702aad60b279ad22e011
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 6, 0 => 0x1210001210001210001210101210000a10001210300610000e10000e10000e10000a10001210101210300610000610100610101210300a10100610001210001210000e10101210300a10301210100a10301210200e10200a10000e10001210000a10301210000e10300a10200a10100e10100610100a102
  | 7, 0 => 0xe1031091000061000c410208410000610200a10310410010410110910210410200610000a10010410200610000e10001210010c10108510001210000e1000061000121020121000121020061020121020c41000841010c410201210000610101210008410201210300a1010121001091000851010061020121020121020061020851020c410010410100e10000610001210000a10000610200e10200a10210c10100610000a10200e10010810000e1020121020061021091010c810200a10310810210810110c10110c10010910208410100e10010410000610000a10001210000610001210008410000610110c10001210100610000610000610001210208510100610008410010c10200610201210201210000a1000c410101210200e10001210310c1021041020841000c810001210001210000e10210810001210101210008510010910101210200a10000e1030c410000a10108410200e10000a10210510000e1010061001091000c810000a1020061010121010c8101006102108100
  | 7, 1 => 0x1210200e10001210201210001210101210201210010c10208410201210001210308410000e10101210301210008410201210001210008510000e10201210000e10201210001210208510210c10000e10200610000e10000610200a102
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 10 0 (CN1 s)
def CN2 : Nat → Nat
  | 5 => 12
  | 6 => 84
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 5, 0 => 0xa90108ce7dbb924e7419606372864b95727a321a6f11efc24fc8f934481e604a2634438d1de6a6a10cb2fb780945fd77
  | 6, 0 => 0xfe9d3c87fbe88c0dea29ab67e6304b8de04fc1dcdd58d51ad6602fe2d2238e61d180a0c2c83f8eaabff1f1bebe5e61a2bc5d3828baca3671af968405ae064b32addbedf2a7bba316a748e719a26ce50ea0bf0bda908f0e318df3b7d68bdb444c88c12f9e886e464b85f8c2f785d1865983ebb77182c160e4829fc5088082c8517f4dfd8b7d83e96d78352b6577e6038c73ecd4e6714617a36e4b37f06addfdf066b4b7515fa8b7375c7abfad5c3108635837d9bd54251fc450d358474fb0785e4e2105e04c3b36f84ab4a9ec499ebcd848d247d83c8584393a46eba63a1f03d0388c5593364dbd003598780a3540cbec31f94eba30e2ab3d2f2692682ed80f522a63315129bd34792989514a26b292481fc6dd6b1df5462d1b7d4b8f1b71321419a42303160ea439149196b21356af2f130429730fdd9bda0fafa3cc0b0912430a11b04f07d317bc071dd2c602966b2d
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 5, 0 => 0x18c4150430018c4250830018c2148430218c4250830218c4250830118c4150430118c4150430018c4250830018c4250830118c4250830218c4250830218c42508300
  | 6, 0 => 0x480a2010002148420100004806200000531092020005050420000053109200000214842000005310520100041084201000415042000000480e202000415042010000480e20100053105202000415042020000280620100003806201000214842000000380a201000511092000000280620000051109202000531092000000480a2000000480e2000000380a2020000380a201000430c820100053105201000410842010003108420100052105200000415042010000480a2000000480a201000505082000000480e2000000480e20100004806200000511092000000480a202000505082010005050420100053105200000048062020000380a20000041504200000425082000002148420000050504200000425082020004250820100053085202000028062010002148420200051109201000310842010005050420000052105201000511092020000380a2000000380a201000028062000000480a201
  | 6, 1 => 0x480e20100002806202000214842000000480e20000004806200000531052000003108420200053105202000028062000002148420100021484202000505042000005110920000050504201000028062010005210520000003806200000531052000000280620200041504200
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 9 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_00 roots_d5_00 8 s ws hint
  | 1 => checkCutEntry dom_d5_01 roots_d5_01 8 s ws hint
  | 2 => checkCutEntry dom_d5_10 roots_d5_10 8 s ws hint
  | 3 => checkCutEntry dom_d5_41 roots_d5_41 7 s ws hint
  | 4 => checkCutEntry dom_d5_21 roots_d5_21 6 s ws hint
  | 5 => checkCutEntry dom_d5_31 roots_d5_31 6 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  checkCutEntry dom_d5_21 roots_d5_21 6 s ws 0 ||
  checkCutEntry dom_d5_41 roots_d5_41 7 s ws 0 ||
  checkCutEntry dom_d5_00 roots_d5_00 8 s ws 0 ||
  checkCutEntry dom_d5_31 roots_d5_31 6 s ws 0 ||
  checkCutEntry dom_d5_10 roots_d5_10 8 s ws 0 ||
  checkCutEntry dom_d5_01 roots_d5_01 8 s ws 0
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_10 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_31 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_00 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_41 _ hk
  exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_21 _ h
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_63 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_00 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_01 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_31 _ hc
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 43 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 43 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 62 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 62 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 11 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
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
def goal_7 : Nat := (((0xfffffffaff000000 : Nat) <<< 64) + (0xfc00000000000000 : Nat))
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_7_x00 : Nat := (((0x5555555555555555 : Nat) <<< 64) + (0x5555555555555555 : Nat))
def goal_7_x00 : Nat := (((0x5555555055000000 : Nat) <<< 64) + (0x5400000000000000 : Nat))
def roots_7_x00 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def ms7to6 : List (Nat × Nat) := [
  ((((0x2222222222222222 : Nat) <<< 192) + ((0x2222222222222222 : Nat) <<< 128) + ((0x2222222222222222 : Nat) <<< 64) + (0x2222222222222222 : Nat)), 1),
  ((((0xc0c0c0c0c0c0c0c : Nat) <<< 192) + ((0xc0c0c0c0c0c0c0c : Nat) <<< 128) + ((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + (0xc0c0c0c0c0c0c0c : Nat)), 2),
  ((((0xf000f000f000f0 : Nat) <<< 192) + ((0xf000f000f000f0 : Nat) <<< 128) + ((0xf000f000f000f0 : Nat) <<< 64) + (0xf000f000f000f0 : Nat)), 4),
  ((((0xff000000ff00 : Nat) <<< 192) + ((0xff000000ff00 : Nat) <<< 128) + ((0xff000000ff00 : Nat) <<< 64) + (0xff000000ff00 : Nat)), 8),
  ((((0xffff0000 : Nat) <<< 192) + ((0xffff0000 : Nat) <<< 128) + ((0xffff0000 : Nat) <<< 64) + (0xffff0000 : Nat)), 16),
  ((((0xffffffff00000000 : Nat) <<< 128) + (0xffffffff00000000 : Nat)), 32)
]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_7_x00 : Lower dom_7_x00 roots_7_x00 goal_7_x00 10 :=
  lower_iso ms7to6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_7 : Lower dom_7 roots_7 goal_7 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(xs256.getD 0 0 &&& dom_7, (96, 97))] (by decide) (by decide +kernel) low_7_x00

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_114104__k11_aux

theorem PEqualNP.Outside.V_meta_114104__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524488165900390088092881518592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524488165900390088092881518592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_114104__k11_aux.upper, PEqualNP.Outside.V_meta_114104__k11_aux.lower⟩
