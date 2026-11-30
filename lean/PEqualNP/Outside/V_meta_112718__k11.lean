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

namespace PEqualNP.Outside.V_meta_112718__k11_aux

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




def dom_d4_01_31 : Nat := 0xaa00aa00aa00aa00
def goal_d4_01_31 : Nat := 0xaa00a800a8008000
def roots_d4_01_31 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_01 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_d5_01 : Nat := 0xaaaaa8a0a8008000
def roots_d5_01 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_31 : Nat := 0xff00ff00ff00ff00
def goal_d5_31 : Nat := 0xff00fc00fc008000
def roots_d5_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_00 : Nat := 0x5555555555555555
def goal_d5_00 : Nat := 0x5555545054000000
def roots_d5_00 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_11 : Nat := 0xcccccccccccccccc
def goal_d5_11 : Nat := 0xccccccc0cc008000
def roots_d5_11 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def dom_d5_40 : Nat := 0xffff0000ffff
def goal_d5_40 : Nat := 0xfcf000008000
def roots_d5_40 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]
def dom_d5_50 : Nat := 0xffffffff
def goal_d5_50 : Nat := 0xfc008000
def roots_d5_50 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]
def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffcf0fc008000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_d4_01_31
def pairsG : List (Nat × Nat) := [(11, 15), (11, 27), (11, 43), (13, 15), (13, 29), (13, 45), (25, 27), (25, 29), (25, 57), (41, 43), (41, 45), (41, 57)]
def r1sG : List Nat := [11, 11, 11, 13, 13, 13, 25, 25, 25, 41, 41, 41]
def r2sG : List Nat := [15, 27, 43, 15, 29, 45, 27, 29, 57, 43, 45, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_d4_01_31.map (· &&& dom_d4_01_31)
def goalM : Nat := goal_d4_01_31 &&& dom_d4_01_31
def NN : Nat → Nat
  | 2 => 3
  | 3 => 14
  | 4 => 19
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => (((0xe25d113 : Nat) <<< 64) + 0x9f7dcf9057cb2d7)
  | 3, 0 => (((((((((((((0xbcf080d154879490 : Nat) <<< 64) + 0x3cd9e2e62b04d8c1) <<< 64) + 0x237666e515acf506) <<< 64) + 0x1392d69c126a84b8) <<< 64) + 0xab7a9dc07b5c0af) <<< 64) + 0x676e93f05c3bde8) <<< 64) + 0x5b59b6e057cb2d7)
  | 4, 0 => (((((((((((((((((((0xbcf080d1 : Nat) <<< 64) + 0x83a6b8a559d8ec16) <<< 64) + 0x533bc1293dd4194e) <<< 64) + 0x3cd9e2e6349e8de5) <<< 64) + 0x33636b1f310f4a19) <<< 64) + 0x25f80ce71e388182) <<< 64) + 0x19efec6f19d3185a) <<< 64) + 0x16aba16e16a72b6e) <<< 64) + 0x15acf506109bc7b7) <<< 64) + 0x10687ade006cd0db)
  | 5, 0 => (((((0xbcf080d1 : Nat) <<< 64) + 0x59d8ec16533bc129) <<< 64) + 0x25f80ce719d3185a)
  | 6, 0 => 0xbcf080d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xaa00aa0088008800 : Nat) <<< 64) + 0xaa00aa0080008000) <<< 64) + 0xaa00aa0000000000) <<< 64) + 0xaa00a000aa00a000) <<< 64) + 0xaa00a000a800a000) <<< 64) + 0xaa00a000a000a000) <<< 64) + 0xaa008800aa008800) <<< 64) + 0xaa008800aa000000) <<< 64) + 0xaa00880088008800) <<< 64) + 0xaa000000aa000000) <<< 64) + 0xaa000000a8000000) <<< 64) + 0xaa00000000000000) <<< 64) + 0xa800a800a800a800) <<< 64) + 0xa800a800a000a000) <<< 64) + 0xa800a80088008800) <<< 64) + 0xa800a000a000a000) <<< 64) + 0xa000a000a000a000) <<< 64) + 0xa000a00000000000) <<< 64) + 0x88008800aa00aa00) <<< 64) + 0x8800880088008800) <<< 64) + 0x8800880088000000) <<< 64) + 0x8800880080008000) <<< 64) + 0x8800880000000000) <<< 64) + 0x8000800080008000) <<< 64) + 0x8000800000000000) <<< 64) + 0x2a002a0000000000) <<< 64) + 0x22002200aa00aa00) <<< 64) + 0x2200220022002200) <<< 64) + 0x2200000022000000) <<< 64) + 0xa000a000a000a00) <<< 64) + 0x200020002000200) <<< 64) + 0xaa00aa00)
  | 0, 1 => (((((((0xaa00aa00aa00a000 : Nat) <<< 64) + 0xaa00aa00aa000000) <<< 64) + 0xaa00aa00a8000000) <<< 64) + 0xaa00aa00a000a000)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => (((0x22 : Nat) <<< 64) + 0x69732164f3225cf3)
  | 3, 0, 0 => (((((((((((((0x75 : Nat) <<< 64) + 0x63cc47553cc47564) <<< 64) + 0x4f475640c475848c) <<< 64) + 0x47d63c9475b58c48) <<< 64) + 0x9750f47dd59247d6) <<< 64) + 0x3cb48973cc458f30) <<< 64) + 0x6475c65340225cf3)
  | 4, 0, 0 => (((((((((((((((((((((0x7563cc41d : Nat) <<< 64) + 0x58f30751d58f3045) <<< 64) + 0x75630241d5913c) <<< 64) + 0xc50075644f423756) <<< 64) + 0x3cc51d58f3015005) <<< 64) + 0x8c08041d5933cc52) <<< 64) + 0x75c58c51d58f303) <<< 64) + 0x51d58f38c51d58f3) <<< 64) + 0x4c51f58f3095007d) <<< 64) + 0x63c941d58f30a51e) <<< 64) + 0x58f30851d58f3055)
  | 5, 0, 0 => (((((0x7563cc41d58 : Nat) <<< 64) + 0xf30450075630241d) <<< 64) + 0x5933cc51d58f38c5)
  | 6, 0, 0 => 0x7563cc4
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
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xe07 : Nat) <<< 64) + 0xe00) <<< 64) + 0xe00) <<< 64) + 0x1f8) <<< 64) + 0x38) <<< 64) + 0x38) <<< 64) + 0x1c7) <<< 64) + 0x1c0) <<< 64) + 0x7) <<< 64) + 0x1c0) <<< 64) + 0x0) <<< 64) + 0x0) <<< 64) + 0x3f) <<< 64) + 0x38) <<< 64) + 0x7) <<< 64) + 0x38) <<< 64) + 0x38) <<< 64) + 0x0) <<< 64) + 0x1ff) <<< 64) + 0x7) <<< 64) + 0x0) <<< 64) + 0x0) <<< 64) + 0x0) <<< 64) + 0x0) <<< 64) + 0x0) <<< 64) + 0xe00) <<< 64) + 0xfff) <<< 64) + 0xff8) <<< 64) + 0x1c0) <<< 64) + 0xfc7) <<< 64) + 0xfc0) <<< 64) + 0x1ff)
  | 0, 1 => (((((((0xff8 : Nat) <<< 64) + 0xfc0) <<< 64) + 0xe00) <<< 64) + 0xe38)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xf6f : Nat) <<< 64) + 0xf2d) <<< 64) + 0xf24) <<< 64) + 0xdfb) <<< 64) + 0xdfb) <<< 64) + 0xdb9) <<< 64) + 0xbdf) <<< 64) + 0xbd6) <<< 64) + 0xb4f) <<< 64) + 0x9d2) <<< 64) + 0x9d2) <<< 64) + 0x900) <<< 64) + 0x6ff) <<< 64) + 0x6bd) <<< 64) + 0x66f) <<< 64) + 0x4b9) <<< 64) + 0x4b9) <<< 64) + 0x420) <<< 64) + 0x2df) <<< 64) + 0x24f) <<< 64) + 0x246) <<< 64) + 0x20d) <<< 64) + 0x204) <<< 64) + 0x9) <<< 64) + 0x0) <<< 64) + 0xf24) <<< 64) + 0xdfb) <<< 64) + 0xdb0) <<< 64) + 0x990) <<< 64) + 0xb46) <<< 64) + 0x900) <<< 64) + 0xdb)
  | 0, 1 => (((((((0xfff : Nat) <<< 64) + 0xff6) <<< 64) + 0xff6) <<< 64) + 0xfbd)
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
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 6 0 < 64 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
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

theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d4_01_31 goalM u ys := by
  simp [autoCut0] at h
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d4_01_31 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d4_01_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d4_01_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0xffff0000 : Nat) <<< 64) + 0xffff0000) <<< 64) + 0xffff0000) <<< 64) + 0xffff0000), 16)], [((((((((0xf0f00000f0f0 : Nat) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xf0f00000f0f0), 12)], [((((((((0xf0f00000f0f0 : Nat) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xf0f00000f0f0), 12), ((((((((0xf0f0f0f0 : Nat) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xf0f0f0f0), 28)], [((((((((0xf0f0f0f0 : Nat) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xf0f0f0f0), 28), ((((((((0xf0f00000f0f0 : Nat) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xf0f00000f0f0), 12)], [((((((((0xf0f0f0f0 : Nat) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xf0f0f0f0), 28)], [((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2)], [((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2), ((((((((0xffff0000 : Nat) <<< 64) + 0xffff0000) <<< 64) + 0xffff0000) <<< 64) + 0xffff0000), 16)], [((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2), ((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14)], [((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2), ((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14), ((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30)], [((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2), ((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30), ((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14)], [((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2), ((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30)], [((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14), ((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2)], [((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14), ((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30), ((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2)], [((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14)], [((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14), ((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30)], [((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14), ((((((((0xf0f0f0f0 : Nat) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xf0f0f0f0), 28)], [((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14), ((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2), ((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30)], [((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30), ((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14), ((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2)], [((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30), ((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2)], [((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30), ((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14)], [((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30)], [((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30), ((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2), ((((((((0xcccc0000cccc : Nat) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcccc0000cccc), 14)], [((((((((0xcccccccc : Nat) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc) <<< 64) + 0xcccccccc), 30), ((((((((0xf0f00000f0f0 : Nat) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xf0f00000f0f0), 12)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_01_31 == dom_d4_01_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_d4_01_31 goalM u ys) : RunD dom_d4_01_31 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d4_01_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
private theorem z3 : ∀ i, 0 ≤ i → i < 14 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 19 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_d4_01_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d4_01_31 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_d4_01_31 roots_d4_01_31 goal_d4_01_31 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d4_01_31 goal_d4_01_31 := by
    have h0 : isConstB dom_d4_01_31 goal_d4_01_31 = false := by decide +kernel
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

end S_d4_01_31

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d4_01_31 : Lower dom_d4_01_31 roots_d4_01_31 goal_d4_01_31 7 := S_d4_01_31.noCircuit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_01 : Lower dom_d5_01 roots_d5_01 goal_d5_01 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 7, 15)] (by decide +kernel) (by decide +kernel) low_d4_01_31

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_d5_31 : Lower dom_d5_31 roots_d5_31 goal_d5_31 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00, 14, 15)] (by decide +kernel) (by decide +kernel) low_d4_01_31

namespace S_d5_00
def pairsG : List (Nat × Nat) := [(4, 36), (6, 38), (10, 26), (10, 42), (12, 28), (12, 44), (14, 30), (14, 46), (16, 48), (18, 26), (18, 50), (20, 28), (20, 52), (22, 30), (22, 54), (24, 26), (24, 28), (24, 56), (32, 36), (32, 48), (34, 38), (34, 42), (34, 50), (40, 42), (40, 44), (40, 56)]
def r1sG : List Nat := [4, 6, 10, 10, 12, 12, 14, 14, 16, 18, 18, 20, 20, 22, 22, 24, 24, 24, 32, 32, 34, 34, 34, 40, 40, 40]
def r2sG : List Nat := [36, 38, 26, 42, 28, 44, 30, 46, 48, 26, 50, 28, 52, 30, 54, 26, 28, 56, 36, 48, 38, 42, 50, 42, 44, 56]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_00.map (· &&& dom_d5_00)
def goalM : Nat := goal_d5_00 &&& dom_d5_00
def NN : Nat → Nat
  | 2 => 3
  | 3 => 15
  | 4 => 47
  | 5 => 33
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => (((0xff2d4c3f : Nat) <<< 64) + 0x90c6cee714f515bc)
  | 3, 0 => (((((((((((((((0xf4a0a5a1 : Nat) <<< 64) + 0xee0b29b4e79620fb) <<< 64) + 0xe3a94902ccb5cde8) <<< 64) + 0xbadaee988d6a0446) <<< 64) + 0x7216e3e46c58cdb7) <<< 64) + 0x6a878c3b5b82eff7) <<< 64) + 0x3143d54613eae5d1) <<< 64) + 0x9aa38f40848a53d)
  | 4, 0 => (((((((((((((((((((((((((((((((((((((((((((((((0xfc53ba8d : Nat) <<< 64) + 0xfc4b8f03fa056952) <<< 64) + 0xe90b371de53c37c4) <<< 64) + 0xe3a94902d7c33ed9) <<< 64) + 0xd48725edd3a17567) <<< 64) + 0xd3704fefd09e9f34) <<< 64) + 0xd032a471cc121dbe) <<< 64) + 0xc6fa5066c33f3296) <<< 64) + 0xc22b6714c193990b) <<< 64) + 0xbef89a62b51ea2a4) <<< 64) + 0xa3d90ee7a343c354) <<< 64) + 0x9d64062e9afb32b4) <<< 64) + 0x9a53c9629829bb99) <<< 64) + 0x92187da091c9f2f1) <<< 64) + 0x8b8b89ae80d4e6de) <<< 64) + 0x7c39155b766da119) <<< 64) + 0x71e9ec626db22501) <<< 64) + 0x6a878c3b5e1b3e9a) <<< 64) + 0x5bb9df0c55cdea10) <<< 64) + 0x46198b0b3714eec7) <<< 64) + 0x2ecdf21c2970bc2d) <<< 64) + 0x24da1b2f24ab9756) <<< 64) + 0x192692a50aebafb8) <<< 64) + 0x796cd6f035c580f)
  | 5, 0 => (((((((((((((((((((((((((((((((((0xf3548474 : Nat) <<< 64) + 0xefd6c490e6681695) <<< 64) + 0xdc4bac72d6a7803b) <<< 64) + 0xce7c4efdcc121dbe) <<< 64) + 0xc88dcd38c287bce0) <<< 64) + 0xc1b31fc3b2219fc0) <<< 64) + 0x8ce7882485fdf5fa) <<< 64) + 0x7ddd2d0c7cc83599) <<< 64) + 0x6d5bf1c16aec87d7) <<< 64) + 0x6a0f9a13628b41d5) <<< 64) + 0x5f4bf9cf5911a887) <<< 64) + 0x569ac6564711781a) <<< 64) + 0x46198b0b3f09a1d9) <<< 64) + 0x3b0ed12139bc5694) <<< 64) + 0x29f7f087270f91ce) <<< 64) + 0x26053dce257b90e6) <<< 64) + 0x1b71adf4035c580f)
  | 6, 0 => 0x35c580f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x5454545454545454 : Nat) <<< 64) + 0x5454545444444444) <<< 64) + 0x5454545054545450) <<< 64) + 0x5454505054545050) <<< 64) + 0x5454444454544444) <<< 64) + 0x5450545054505450) <<< 64) + 0x5450545054005400) <<< 64) + 0x5444544454445444) <<< 64) + 0x5400540054005400) <<< 64) + 0x5400440054004400) <<< 64) + 0x5050505050505050) <<< 64) + 0x5050505050500000) <<< 64) + 0x5050505050005000) <<< 64) + 0x5050505000000000) <<< 64) + 0x5050000050500000) <<< 64) + 0x5000500050005000) <<< 64) + 0x4455445544554455) <<< 64) + 0x4444444444444444) <<< 64) + 0x4444444444440000) <<< 64) + 0x4444444444004400) <<< 64) + 0x4444444400000000) <<< 64) + 0x4444440044444400) <<< 64) + 0x4444000044440000) <<< 64) + 0x4440444044404440) <<< 64) + 0x4400440044004400) <<< 64) + 0x4040404040404040) <<< 64) + 0x1111111111111111) <<< 64) + 0x505050505050505) <<< 64) + 0x404040404040404) <<< 64) + 0x55005500550055) <<< 64) + 0x555500005555) <<< 64) + 0x55555555)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((0x5555555555550000 : Nat) <<< 64) + 0x5555555555005500) <<< 64) + 0x5555555550505050) <<< 64) + 0x5555555544444444) <<< 64) + 0x5555555500000000) <<< 64) + 0x5555550055555500) <<< 64) + 0x5555550055005500) <<< 64) + 0x5555505055555050) <<< 64) + 0x5555505055550000) <<< 64) + 0x5555505050505050) <<< 64) + 0x5555444455554444) <<< 64) + 0x5555444444444444) <<< 64) + 0x5555000055550000) <<< 64) + 0x5555000055000000) <<< 64) + 0x5555000000000000) <<< 64) + 0x5550555055505550) <<< 64) + 0x5550555055005500) <<< 64) + 0x5544554455445544) <<< 64) + 0x5500550055005500) <<< 64) + 0x5500550055000000) <<< 64) + 0x5500550000000000) <<< 64) + 0x5500440055004400) <<< 64) + 0x5500000055000000)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => (((0x32 : Nat) <<< 64) + 0xb97332a5a332a993)
  | 3, 0, 0 => (((((((((((((0xcaa81a4ca : Nat) <<< 64) + 0xa99f4cae91f4caa5) <<< 64) + 0xd54caa9d74caa5d2) <<< 64) + 0x4caa91d4caa6974c) <<< 64) + 0xa95474caa91a4d72) <<< 64) + 0xa9a4caa5954cafa9) <<< 64) + 0x74caa6904caa4c74)
  | 4, 0, 0 => (((((((((((((((((((((((((((((((((((0x32a6454e532c2a54 : Nat) <<< 64) + 0xe532aa450e532aa7) <<< 64) + 0x91f532aa654e532a) <<< 64) + 0xa47d2532ba454e53) <<< 64) + 0x2aa4543535aa254e) <<< 64) + 0x532aa454f536a245) <<< 64) + 0x4e532aa468e532aa) <<< 64) + 0x740e532aa5547532) <<< 64) + 0xaa45d5534aa448e5) <<< 64) + 0x32aa470e532aa454) <<< 64) + 0xa500caa91a432aa4) <<< 64) + 0x4ce532aa154e532a) <<< 64) + 0xa454c532aa454753) <<< 64) + 0x5caa547532aa354e) <<< 64) + 0x533aa454b532aa45) <<< 64) + 0x48532b6a90e532aa) <<< 64) + 0x4615532a9754e532) <<< 64) + 0xbe444e532aa454e5)
  | 4, 0, 1 => (((((((((((((((((0x32bea91 : Nat) <<< 64) + 0xf532aa46d5532aa4) <<< 64) + 0x795532aa4695532a) <<< 64) + 0x95407500caa5d543) <<< 64) + 0x2aa454d532aa4687) <<< 64) + 0x532a9f5d5532aea9) <<< 64) + 0x15532c6054e532aa) <<< 64) + 0x547532aa47d5532) <<< 64) + 0xaa47c6532b245495)
  | 5, 0, 0 => (((((((((((((((((((((((((((((((((((((((0xcacaa454e6caa922 : Nat) <<< 64) + 0x54e6d32aa454e6ca) <<< 64) + 0xa96454e6cb1aa454) <<< 64) + 0xe6032aa47d55032a) <<< 64) + 0xa43845caa9153826) <<< 64) + 0xcaa9153816cafaa4) <<< 64) + 0x54e6d72aa454e6ca) <<< 64) + 0xa9153896caa91538) <<< 64) + 0x56caa9153866caa9) <<< 64) + 0x153876caa9e454e6) <<< 64) + 0xcaa91538b6caa915) <<< 64) + 0x3806caa91544e6ca) <<< 64) + 0xa91548e6032aa454) <<< 64) + 0x55caa9153846032a) <<< 64) + 0xa45475db2aa454e6) <<< 64) + 0xcaa91540e6032915) <<< 64) + 0x3815032a953825cf) <<< 64) + 0x2aa454e6caa92054) <<< 64) + 0xe602a9153805caaa) <<< 64) + 0x2454e6032aa454e5)
  | 5, 0, 1 => 0xcaa91f54e6
  | 6, 0, 0 => 0x32aa454e5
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
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x707eff : Nat) <<< 64) + 0x7066ce) <<< 64) + 0x7eff) <<< 64) + 0x7ef3) <<< 64) + 0x707ece) <<< 64) + 0x78ff) <<< 64) + 0xfc) <<< 64) + 0x7066fe) <<< 64) + 0xfc) <<< 64) + 0xcc) <<< 64) + 0x78f3) <<< 64) + 0x7800) <<< 64) + 0xf0) <<< 64) + 0x0) <<< 64) + 0x7800) <<< 64) + 0xf0) <<< 64) + 0x7c7fcf) <<< 64) + 0x7066ce) <<< 64) + 0x706600) <<< 64) + 0x7000cc) <<< 64) + 0x700000) <<< 64) + 0x66cc) <<< 64) + 0x6600) <<< 64) + 0x60ce) <<< 64) + 0xcc) <<< 64) + 0x60c2) <<< 64) + 0x38f9931) <<< 64) + 0x3ff870c) <<< 64) + 0x70060c) <<< 64) + 0x7c7f03) <<< 64) + 0x3fc00ff) <<< 64) + 0x3ffff)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((0x3ffff00 : Nat) <<< 64) + 0x3ff80fc) <<< 64) + 0x3fc78f3) <<< 64) + 0x3fc66ce) <<< 64) + 0x3fc0000) <<< 64) + 0x383fffc) <<< 64) + 0x38380fc) <<< 64) + 0x3fff3) <<< 64) + 0x3ff00) <<< 64) + 0x78f3) <<< 64) + 0x73ffce) <<< 64) + 0x7066ce) <<< 64) + 0x3ff00) <<< 64) + 0x38000) <<< 64) + 0x0) <<< 64) + 0x383f8ff) <<< 64) + 0x38380fc) <<< 64) + 0x3f3e6fe) <<< 64) + 0x38380fc) <<< 64) + 0x3838000) <<< 64) + 0x3800000) <<< 64) + 0x380cc) <<< 64) + 0x38000)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x1f5feff : Nat) <<< 64) + 0x1f4f6ef) <<< 64) + 0x1f5feff) <<< 64) + 0x155fef7) <<< 64) + 0xf1fede) <<< 64) + 0x1b5faff) <<< 64) + 0x1b5faff) <<< 64) + 0x1f1eefe) <<< 64) + 0x1a1aafc) <<< 64) + 0xa1aadc) <<< 64) + 0x11578f3) <<< 64) + 0x11578f3) <<< 64) + 0x11578f3) <<< 64) + 0x11450a3) <<< 64) + 0x17850) <<< 64) + 0x10128f0) <<< 64) + 0xfcf7cf) <<< 64) + 0xf0e6ce) <<< 64) + 0xf0e6ce) <<< 64) + 0xf0e6ce) <<< 64) + 0xf0448a) <<< 64) + 0xe0e6cc) <<< 64) + 0x40e644) <<< 64) + 0xb0e2ce) <<< 64) + 0xa0a2cc) <<< 64) + 0x1060c2) <<< 64) + 0x30f1931) <<< 64) + 0x2ea870c) <<< 64) + 0xe0860c) <<< 64) + 0x5c5503) <<< 64) + 0x1b400ab) <<< 64) + 0x1aa54)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((0x3ffffff : Nat) <<< 64) + 0x3ffffff) <<< 64) + 0x3ff7dfb) <<< 64) + 0x3fef7ef) <<< 64) + 0x3fe55ab) <<< 64) + 0x3ebfffc) <<< 64) + 0x3ebfffc) <<< 64) + 0x35ffff7) <<< 64) + 0x35ffff7) <<< 64) + 0x35f7df3) <<< 64) + 0x2fbffde) <<< 64) + 0x2faf7ce) <<< 64) + 0x24bff54) <<< 64) + 0x24bff54) <<< 64) + 0x24a5500) <<< 64) + 0x3b7faff) <<< 64) + 0x3b7faff) <<< 64) + 0x3f3eefe) <<< 64) + 0x3a3aafc) <<< 64) + 0x3a3aafc) <<< 64) + 0x3a200a8) <<< 64) + 0x2a3aadc) <<< 64) + 0x203aa54)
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
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 6 0 < 64 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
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

theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_00 goalM u ys := by
  simp [autoCut0] at h
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_00 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_00 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_00 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_00 == dom_d5_00) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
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
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 15 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 47 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 33 0 = true)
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
  scr dom_d5_00 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d5_00 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_d5_00 roots_d5_00 goal_d5_00 7 := by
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
theorem low_d5_00 : Lower dom_d5_00 roots_d5_00 goal_d5_00 7 := S_d5_00.noCircuit

namespace S_d5_11
def pairsG : List (Nat × Nat) := [(6, 38), (7, 15), (7, 39), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (14, 15), (14, 30), (14, 46), (18, 26), (18, 50), (19, 27), (19, 51), (22, 30), (22, 54), (23, 31), (23, 55), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51)]
def r1sG : List Nat := [6, 7, 7, 10, 10, 11, 11, 11, 14, 14, 14, 18, 18, 19, 19, 22, 22, 23, 23, 34, 34, 34, 35, 35, 35]
def r2sG : List Nat := [38, 15, 39, 26, 42, 15, 27, 43, 15, 30, 46, 26, 50, 27, 51, 30, 54, 31, 55, 38, 42, 50, 39, 43, 51]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_11.map (· &&& dom_d5_11)
def goalM : Nat := goal_d5_11 &&& dom_d5_11
def NN : Nat → Nat
  | 2 => 6
  | 3 => 34
  | 4 => 70
  | 5 => 36
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => (((((0xe11669986c3e977a : Nat) <<< 64) + 0x6ad797a2586f333a) <<< 64) + 0x2c4434bf2a786bd5)
  | 3, 0 => (((((((((((((((((((((((((((((((((0xfaabce42fa1c9278 : Nat) <<< 64) + 0xd9df96a1d9870f84) <<< 64) + 0xcbfbf221bd6548c3) <<< 64) + 0xb8979cf6b5a6c96b) <<< 64) + 0xaef0903caccf8492) <<< 64) + 0xa9cac0a193c2dfff) <<< 64) + 0x88695b8582c5bc35) <<< 64) + 0x7f12ef6d6e579dbe) <<< 64) + 0x6a3b905768414076) <<< 64) + 0x6638f852600775c1) <<< 64) + 0x4e5ee1a24970a598) <<< 64) + 0x4813a8f13a134b7b) <<< 64) + 0x2d8f726d2b2af4c7) <<< 64) + 0x2a786bd528d15622) <<< 64) + 0x2250357b2154716b) <<< 64) + 0x17b5f3fe1796c1f3) <<< 64) + 0xde78fa005c98034)
  | 4, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfcca94fcfb67d026 : Nat) <<< 64) + 0xf76f27dbebce9658) <<< 64) + 0xeaf42be4e2ad7e9a) <<< 64) + 0xdf35fdb1de9f05a4) <<< 64) + 0xde452e2fdd2b11f0) <<< 64) + 0xd5fce2a1d453cd17) <<< 64) + 0xd3294d4ecf9f8379) <<< 64) + 0xcbfbf221c80bc808) <<< 64) + 0xc0a10249b9e2daa4) <<< 64) + 0xb6e9e5f5b51c6389) <<< 64) + 0xae1ac240a4882762) <<< 64) + 0xa1a7700d9e2fa16c) <<< 64) + 0x9c2f548e9c0b1169) <<< 64) + 0x9b8f263899efad41) <<< 64) + 0x96fed3d391bfd8dc) <<< 64) + 0x8fda2e4e8f9e0c62) <<< 64) + 0x8f7314a28ace83a1) <<< 64) + 0x88d5bb1c84d84b22) <<< 64) + 0x8410f9e3805e2d1b) <<< 64) + 0x7ee8918d7e0d0e0e) <<< 64) + 0x7d96bc7d716c6c1f) <<< 64) + 0x6a3b905769905538) <<< 64) + 0x698c7e2467843600) <<< 64) + 0x5e83384a5b011d85) <<< 64) + 0x53c601754d463a13) <<< 64) + 0x4a3fbde049d47e00) <<< 64) + 0x49a8b21d41d59681) <<< 64) + 0x3fc2d5e03c128eea) <<< 64) + 0x3b5e89293b588a20) <<< 64) + 0x3a6ef2c43a031c16) <<< 64) + 0x30a493da307cbf4d) <<< 64) + 0x1c405fea1a4052a3) <<< 64) + 0x1090ef7e0714bde2) <<< 64) + 0x5c9803401ff8eed) <<< 64) + 0x18afc0d010b5809)
  | 5, 0 => (((((((((((((((((((((((((((((((((((0xffe83f8bfb7d1a39 : Nat) <<< 64) + 0xf3705741f220c32c) <<< 64) + 0xd748204fcf159772) <<< 64) + 0xce407d13c593ebc0) <<< 64) + 0xc569383ac1f9cf9b) <<< 64) + 0xbab950a6b83523a3) <<< 64) + 0xb2db5c8ab2d0dcde) <<< 64) + 0xb0bc944ca4553e5c) <<< 64) + 0x9c0b116991bfd8dc) <<< 64) + 0x911931f48fda2e4e) <<< 64) + 0x7e0d0e0e7488a0c9) <<< 64) + 0x6cdd62636c3e73d6) <<< 64) + 0x6c2870e061f33b49) <<< 64) + 0x527d0bca502e6cd0) <<< 64) + 0x4e40707b4d463a13) <<< 64) + 0x4b8afb8e3ae9e923) <<< 64) + 0x28ff612d210008df) <<< 64) + 0x11dc2d2c0714bde2)
  | 6, 0 => 0x4d463a13
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xc8c88888c8c88888 : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c0) <<< 64) + 0xc0c0c0c0c0c08080) <<< 64) + 0xc0c0c0c0c000c000) <<< 64) + 0xc0c0c0c080808080) <<< 64) + 0xc0c0c0c080008000) <<< 64) + 0xc0c0c0c000000000) <<< 64) + 0xc0c08080c0c08080) <<< 64) + 0xc0c00000c0c00000) <<< 64) + 0xc000c000c000c000) <<< 64) + 0x8c8c8c8c8c8c8c8c) <<< 64) + 0x88cc88cc88cc88cc) <<< 64) + 0x8888888888888888) <<< 64) + 0x8888888888008800) <<< 64) + 0x8888888880808080) <<< 64) + 0x8888888800000000) <<< 64) + 0x8888880088888800) <<< 64) + 0x8888808088888080) <<< 64) + 0x8888000088880000) <<< 64) + 0x8880888088808880) <<< 64) + 0x8800880088008800) <<< 64) + 0x80c080c080c080c0) <<< 64) + 0x8080808080808080) <<< 64) + 0x8000800080008000) <<< 64) + 0x4444444444444444) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xcc00cc00cc00cc) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xc0c00000c0c0) <<< 64) + 0x888800008888) <<< 64) + 0xcccccccc) <<< 64) + 0x88888888)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xcccccc00cc00cc00 : Nat) <<< 64) + 0xccccc0c0ccccc0c0) <<< 64) + 0xccccc0c0cccc8080) <<< 64) + 0xccccc0c0cccc8000) <<< 64) + 0xccccc0c0cccc0000) <<< 64) + 0xccccc0c0c0c0c0c0) <<< 64) + 0xccccc0c088888080) <<< 64) + 0xcccc8888cccc8888) <<< 64) + 0xcccc888888888888) <<< 64) + 0xcccc8800cccc8800) <<< 64) + 0xcccc80c0cccc80c0) <<< 64) + 0xcccc8080cccc8080) <<< 64) + 0xcccc8000cccc8000) <<< 64) + 0xcccc0000cccc0000) <<< 64) + 0xcccc0000cc000000) <<< 64) + 0xcccc000000000000) <<< 64) + 0xccc0ccc0ccc0ccc0) <<< 64) + 0xccc0ccc0cc00cc00) <<< 64) + 0xccc0ccc0c0c0c0c0) <<< 64) + 0xccc0c0c0ccc0c0c0) <<< 64) + 0xcc88cc88cc88cc88) <<< 64) + 0xcc88cc8888888888) <<< 64) + 0xcc888888cc888888) <<< 64) + 0xcc00cc00cc00cc00) <<< 64) + 0xcc00cc00cc008800) <<< 64) + 0xcc00cc0088008800) <<< 64) + 0xcc00cc0000000000) <<< 64) + 0xcc008800cc008800) <<< 64) + 0xcc000000cc000000) <<< 64) + 0xc8c8c8c8c8c8c8c8) <<< 64) + 0xc8c8c8c888888888) <<< 64) + 0xc8c8c0c0c8c8c0c0)
  | 0, 2 => (((((((((((((((((((((((0xcccccccccccc8888 : Nat) <<< 64) + 0xcccccccccccc0000) <<< 64) + 0xcccccccccc00cc00) <<< 64) + 0xcccccccccc000000) <<< 64) + 0xccccccccc0c0c0c0) <<< 64) + 0xcccccccc88888888) <<< 64) + 0xcccccccc88008800) <<< 64) + 0xcccccccc80808080) <<< 64) + 0xcccccccc80008000) <<< 64) + 0xcccccccc00000000) <<< 64) + 0xcccccc00cccccc00) <<< 64) + 0xcccccc00cccc0000)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => (((((0x11192e3109 : Nat) <<< 64) + 0xa2e3109e283109aa) <<< 64) + 0x83109f273109ea83)
  | 3, 0, 0 => (((((((((((((((((((((((((((((((0x84c941d484d14194 : Nat) <<< 64) + 0x84c941b494fcf134) <<< 64) + 0x84f9b28484d17a84) <<< 64) + 0x84f541b484f9a284) <<< 64) + 0x84c941a484c97094) <<< 64) + 0x86c941e484f94244) <<< 64) + 0x84f9418484f59284) <<< 64) + 0x84d141e484f94a84) <<< 64) + 0x90f9413484f541e4) <<< 64) + 0x88c941948d09ea84) <<< 64) + 0x9300f13484f941f4) <<< 64) + 0x84c939e484ed4094) <<< 64) + 0x109ea839104f134) <<< 64) + 0x84d1422484c940a4) <<< 64) + 0x84cd41e484e14204) <<< 64) + 0x84e5928484f9c284)
  | 3, 0, 1 => 0x84f541349709f284
  | 4, 0, 0 => (((((((((((((((((((((((((((((((((((((((0x4268a0f0954264a0 : Nat) <<< 64) + 0xf0b54264a0f12542) <<< 64) + 0x70a0f0d50084d141) <<< 64) + 0xe44264a0f1154264) <<< 64) + 0xa541e54864a0f135) <<< 64) + 0x4264a098354264a9) <<< 64) + 0x41e54264a109e542) <<< 64) + 0x64a0f135427ca0b9) <<< 64) + 0x354264a11095427c) <<< 64) + 0xe192854264a0f155) <<< 64) + 0x4264b541354262a0) <<< 64) + 0xf1354264a0f9e542) <<< 64) + 0x7ce141e54268a0f1) <<< 64) + 0x35427cc940e54264) <<< 64) + 0xacf0b5426ec941e5) <<< 64) + 0x4276a0f1354664a0) <<< 64) + 0xf105427ca1193542) <<< 64) + 0x70c941e50084f9c2) <<< 64) + 0x844264a0f0854264) <<< 64) + 0xa0f1b54264a0c895)
  | 4, 0, 1 => (((((((((((((((((((((((((((((((((((((((0x4584c941e54684f9 : Nat) <<< 64) + 0x92854280a0f13542) <<< 64) + 0x64bd4095427ce141) <<< 64) + 0x35427cc940954282) <<< 64) + 0x8cf1354264a0f005) <<< 64) + 0x84c941b44264a0) <<< 64) + 0xe135427cc940b542) <<< 64) + 0x6cc941e54a84f941) <<< 64) + 0x354274c941354268) <<< 64) + 0xc941e54264b14135) <<< 64) + 0x4264a101354264a0) <<< 64) + 0xf0254264a0d93546) <<< 64) + 0x84c941e54264bcb1) <<< 64) + 0x35427ec8f1354264) <<< 64) + 0xa0f0c54264a0f095) <<< 64) + 0x427cc941354a60a0) <<< 64) + 0xf1354264a0f14549) <<< 64) + 0x6494f1354264a0f0) <<< 64) + 0xf54264b8f1354264) <<< 64) + 0xa121e54264a0f185)
  | 4, 0, 2 => (((((((0x4764a0c9354b : Nat) <<< 64) + 0x84c941e54264a0f0) <<< 64) + 0xe54264a131e54684) <<< 64) + 0xc941b54484c941e5)
  | 5, 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((0x213864a0f1362132 : Nat) <<< 64) + 0x5078990621325ea0) <<< 64) + 0xf136213250789816) <<< 64) + 0x213e64a0f1360032) <<< 64) + 0x5078981524c264a0) <<< 64) + 0xf136254264a0f136) <<< 64) + 0x2132507898560042) <<< 64) + 0x6478985521325078) <<< 64) + 0x9846004264a0f075) <<< 64) + 0x4684c941e50042) <<< 64) + 0x64a0f09523c264a0) <<< 64) + 0xf13600427cc94135) <<< 64) + 0x4264a0f0b52132) <<< 64) + 0x5078987600425078) <<< 64) + 0x9845234264a0f136) <<< 64) + 0x213260a0f1362132) <<< 64) + 0x50789896214164a0) <<< 64) + 0xf13621325078b136) <<< 64) + 0x2132507898b60042) <<< 64) + 0x64a0f13521325078) <<< 64) + 0xb93621325088f136) <<< 64) + 0x2132507898662132) <<< 64) + 0x5094f1362132508c) <<< 64) + 0xf136004270c941e5)
  | 5, 0, 1 => (((((0x213256a0f1362132 : Nat) <<< 64) + 0x507898d6004264a0) <<< 64) + 0x986521325078c936)
  | 6, 0, 0 => 0x4264a0f135
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 28
  | 3 => 32
  | 4 => 40
  | 5 => 48
  | 6 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x1c7e0e6 : Nat) <<< 64) + 0x78707) <<< 64) + 0x78006) <<< 64) + 0x700) <<< 64) + 0x60006) <<< 64) + 0x0) <<< 64) + 0x0) <<< 64) + 0x78006) <<< 64) + 0x78000) <<< 64) + 0x700) <<< 64) + 0x1fe78fe) <<< 64) + 0x1fff8e7) <<< 64) + 0x1c660e6) <<< 64) + 0x1c000e0) <<< 64) + 0x1c60006) <<< 64) + 0x1c00000) <<< 64) + 0x660e0) <<< 64) + 0x66006) <<< 64) + 0x66000) <<< 64) + 0x600e6) <<< 64) + 0xe0) <<< 64) + 0x78007) <<< 64) + 0x60006) <<< 64) + 0x0) <<< 64) + 0x399f19) <<< 64) + 0x1f878f8) <<< 64) + 0x1fff807) <<< 64) + 0x1f807ff) <<< 64) + 0x707) <<< 64) + 0x1c000e6) <<< 64) + 0x7ffff) <<< 64) + 0x660e6)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x7f8 : Nat) <<< 64) + 0x7ff07) <<< 64) + 0x7f806) <<< 64) + 0x7f800) <<< 64) + 0x7f800) <<< 64) + 0x78707) <<< 64) + 0x66006) <<< 64) + 0x1c7f8e6) <<< 64) + 0x1c660e6) <<< 64) + 0x7f8e0) <<< 64) + 0x7f807) <<< 64) + 0x7f806) <<< 64) + 0x7f800) <<< 64) + 0x7f800) <<< 64) + 0x0) <<< 64) + 0x0) <<< 64) + 0x787ff) <<< 64) + 0x7f8) <<< 64) + 0x78707) <<< 64) + 0x78707) <<< 64) + 0x1c667fe) <<< 64) + 0x1c660e6) <<< 64) + 0x1c660e6) <<< 64) + 0x7f8) <<< 64) + 0xe0) <<< 64) + 0xe0) <<< 64) + 0x0) <<< 64) + 0xe0) <<< 64) + 0x0) <<< 64) + 0x1c7e7e7) <<< 64) + 0x1c660e6) <<< 64) + 0x7e707)
  | 0, 2 => (((((((((((((((((((((((0x1fff8e6 : Nat) <<< 64) + 0x1fff800) <<< 64) + 0x1f807f8) <<< 64) + 0x1f80000) <<< 64) + 0x1ff8707) <<< 64) + 0x1fe60e6) <<< 64) + 0x1f800e0) <<< 64) + 0x1fe0006) <<< 64) + 0x1f80000) <<< 64) + 0x1f80000) <<< 64) + 0x7fff8) <<< 64) + 0x7f800)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x1c7e3e6 : Nat) <<< 64) + 0x4f8727) <<< 64) + 0x4f8727) <<< 64) + 0x4f8727) <<< 64) + 0x4f0527) <<< 64) + 0x4f0527) <<< 64) + 0x4d0405) <<< 64) + 0x478326) <<< 64) + 0x78200) <<< 64) + 0x28722) <<< 64) + 0x1f679fe) <<< 64) + 0x1ef71e7) <<< 64) + 0x1c661e6) <<< 64) + 0x1c661e6) <<< 64) + 0x1c641a6) <<< 64) + 0x1c44084) <<< 64) + 0x18661e2) <<< 64) + 0x1466166) <<< 64) + 0x1066040) <<< 64) + 0xc621e6) <<< 64) + 0x8221e2) <<< 64) + 0x4f0127) <<< 64) + 0x460126) <<< 64) + 0x20122) <<< 64) + 0x399e19) <<< 64) + 0x1b078d8) <<< 64) + 0x16d5005) <<< 64) + 0xd805b7) <<< 64) + 0x480527) <<< 64) + 0xc001a6) <<< 64) + 0x2ab6a) <<< 64) + 0x22162)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x1b7fffa : Nat) <<< 64) + 0x16fff6f) <<< 64) + 0x16fff6f) <<< 64) + 0x16fff6f) <<< 64) + 0x16ffe4d) <<< 64) + 0x16fd727) <<< 64) + 0x16f7567) <<< 64) + 0x1e7fbee) <<< 64) + 0x1e771e6) <<< 64) + 0x1a7fbea) <<< 64) + 0x16ffb6f) <<< 64) + 0x167fb6e) <<< 64) + 0x127fb6a) <<< 64) + 0x127fa48) <<< 64) + 0x127fa48) <<< 64) + 0x1255000) <<< 64) + 0xdfafff) <<< 64) + 0xdfafff) <<< 64) + 0xdf87b7) <<< 64) + 0x4faf6f) <<< 64) + 0x1d6effe) <<< 64) + 0x1d665f6) <<< 64) + 0x1c6ebee) <<< 64) + 0x92affa) <<< 64) + 0x92affa) <<< 64) + 0x9225f2) <<< 64) + 0x900490) <<< 64) + 0x82abea) <<< 64) + 0x2aa48) <<< 64) + 0x1cfe7e7) <<< 64) + 0x1cf65e7) <<< 64) + 0x14fe767)
  | 0, 2 => (((((((((((((((((((((((0x1ffffff : Nat) <<< 64) + 0x1fffedd) <<< 64) + 0x1ffffff) <<< 64) + 0x1fffedd) <<< 64) + 0x1ffd7b7) <<< 64) + 0x1ff75f7) <<< 64) + 0x1ff75f7) <<< 64) + 0x1ff55b7) <<< 64) + 0x1ff55b7) <<< 64) + 0x1fd5495) <<< 64) + 0x1b7fffa) <<< 64) + 0x1b7fed8)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 7 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 128, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 128 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 7 0 < 128 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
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

theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_11 goalM u ys := by
  simp [autoCut0] at h
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_11 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_11 == dom_d5_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_d5_11 goalM u ys) : RunD dom_d5_11 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 6 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 34 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 34 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 70 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 70 → Z 4 i = true := (range_split z4_0 z4_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 36 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 36 0 = true)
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
  scr dom_d5_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d5_11 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_d5_11 roots_d5_11 goal_d5_11 7 := by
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
theorem low_d5_11 : Lower dom_d5_11 roots_d5_11 goal_d5_11 7 := S_d5_11.noCircuit

namespace S_d5_40
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (7, 15), (7, 39), (10, 42), (11, 15), (11, 43), (12, 44), (13, 15), (13, 45), (14, 15), (14, 46), (32, 36), (33, 37), (34, 38), (34, 42), (35, 39), (35, 43), (40, 42), (40, 44), (41, 43), (41, 45)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 10, 11, 11, 12, 13, 13, 14, 14, 32, 33, 34, 34, 35, 35, 40, 40, 41, 41]
def r2sG : List Nat := [36, 37, 38, 15, 39, 42, 15, 43, 44, 15, 45, 15, 46, 36, 37, 38, 42, 39, 43, 42, 44, 43, 45]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_40.map (· &&& dom_d5_40)
def goalM : Nat := goal_d5_40 &&& dom_d5_40
def NN : Nat → Nat
  | 2 => 2
  | 3 => 7
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xca731ef808236ba1
  | 3, 0 => (((((((0xd18e8328 : Nat) <<< 64) + 0xa4ecda439871fd64) <<< 64) + 0x7e72186f792c9ec7) <<< 64) + 0x4d48495031ae3560)
  | 4, 0 => (((((0xac083e739f8d6194 : Nat) <<< 64) + 0x858d7c9f804802f7) <<< 64) + 0x7e72186f77246061)
  | 5, 0 => 0x858d7c9f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((0xffff0000aaaa : Nat) <<< 64) + 0xffff00000000) <<< 64) + 0xff000000ff00) <<< 64) + 0xff000000aa00) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xf0f00000a0a0) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xcc000000cc00) <<< 64) + 0xcc0000008800) <<< 64) + 0xaaaa0000aaaa) <<< 64) + 0xa0a00000a0a0) <<< 64) + 0x888800008888) <<< 64) + 0x880000008800)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb753b843
  | 3, 0, 0 => (((((0xba7 : Nat) <<< 64) + 0x64cb854b8514b853) <<< 64) + 0x4b8524b8504b9864)
  | 4, 0, 0 => (((((0xcba8 : Nat) <<< 64) + 0x65ba8615ba8635ba) <<< 64) + 0x86250b8534ba8535)
  | 5, 0, 0 => 0xba8635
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
  | 0, 0 => (((((((((((((((((((((((((0x7fe6da : Nat) <<< 64) + 0x7fe000) <<< 64) + 0x781fe0) <<< 64) + 0x7806c0) <<< 64) + 0x1f1f) <<< 64) + 0x61a) <<< 64) + 0x798fc) <<< 64) + 0x18e0) <<< 64) + 0xc0) <<< 64) + 0x6646da) <<< 64) + 0x61a) <<< 64) + 0x600d8) <<< 64) + 0xc0)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((0x7fffff : Nat) <<< 64) + 0x7ff5b7) <<< 64) + 0x7d1fe8) <<< 64) + 0x7d1fe8) <<< 64) + 0x52ff5f) <<< 64) + 0x52ff5f) <<< 64) + 0x2f9afc) <<< 64) + 0x2d1ae8) <<< 64) + 0x2d1ae8) <<< 64) + 0x664eda) <<< 64) + 0x424e5a) <<< 64) + 0x260ad8) <<< 64) + 0x240ac8)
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
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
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

theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_40 goalM u ys := by
  simp [autoCut0] at h
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_40 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_40 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_40 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0xcc00cc00cc00cc : Nat) <<< 64) + 0xcc00cc00cc00cc) <<< 64) + 0xcc00cc00cc00cc) <<< 64) + 0xcc00cc00cc00cc), 6)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_40 == dom_d5_40) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_d5_40 goalM u ys) : RunD dom_d5_40 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_40 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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

namespace S_d5_50
def pairsG : List (Nat × Nat) := [(7, 15), (10, 26), (11, 15), (11, 27), (12, 28), (13, 15), (13, 29), (14, 15), (14, 30), (18, 26), (19, 27), (20, 28), (21, 29), (22, 30), (23, 31), (24, 26), (24, 28), (25, 27), (25, 29)]
def r1sG : List Nat := [7, 10, 11, 11, 12, 13, 13, 14, 14, 18, 19, 20, 21, 22, 23, 24, 24, 25, 25]
def r2sG : List Nat := [15, 26, 15, 27, 28, 15, 29, 15, 30, 26, 27, 28, 29, 30, 31, 26, 28, 27, 29]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := []
def xsM : List Nat := roots_d5_50.map (· &&& dom_d5_50)
def goalM : Nat := goal_d5_50 &&& dom_d5_50
def NN : Nat → Nat
  | 3 => 5
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => (((((0xbcbe3010 : Nat) <<< 64) + 0xb8cfb5c2a16e831e) <<< 64) + 0x78716cf16b850fa0)
  | 4, 0 => (((((0xd0c5e3a0ccd76952 : Nat) <<< 64) + 0xb6ae95789ae692ef) <<< 64) + 0x708f8c512a6510c0)
  | 5, 0 => 0x9ae692ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((0xffffaaaa : Nat) <<< 64) + 0xffff0000) <<< 64) + 0xff00ff00) <<< 64) + 0xff00aa00) <<< 64) + 0xff000000) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xf000f000) <<< 64) + 0xcccccccc) <<< 64) + 0xcccc8888) <<< 64) + 0xcc00cc00) <<< 64) + 0xaaaaaaaa) <<< 64) + 0xaa00aa00) <<< 64) + 0x88888888)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => (((0x873248751 : Nat) <<< 64) + 0x4b9754ba744b6324)
  | 4, 0, 0 => (((((0xba73 : Nat) <<< 64) + 0x25ba7515cba755ba) <<< 64) + 0x7525ba7505a87525)
  | 5, 0, 0 => 0xba7525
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
  | 0, 0 => (((((((((((((((((((((((((0x7fe6d : Nat) <<< 64) + 0x7fe00) <<< 64) + 0x781fe) <<< 64) + 0x7806c) <<< 64) + 0x78000) <<< 64) + 0x79f1) <<< 64) + 0x1f0) <<< 64) + 0x678f) <<< 64) + 0x660d) <<< 64) + 0x18e) <<< 64) + 0x6546d) <<< 64) + 0x6006c) <<< 64) + 0x440d)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((0x7ffff : Nat) <<< 64) + 0x7ff5a) <<< 64) + 0x7ffff) <<< 64) + 0x7ffff) <<< 64) + 0x7ff5a) <<< 64) + 0x579f5) <<< 64) + 0x579f5) <<< 64) + 0x2e7af) <<< 64) + 0x2e7af) <<< 64) + 0x2e7af) <<< 64) + 0x654ed) <<< 64) + 0x654ed) <<< 64) + 0x244ad)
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
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 4 0 < 16 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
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

theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_d5_50 goalM u ys := by
  simp [autoCut0] at h
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_d5_50 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_d5_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_d5_50 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[((((((((0xc0c0c0c0c0c0c0c : Nat) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0xc0c0c0c0c0c0c0c), 2)]]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_50 == dom_d5_50) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
theorem ori_ok {u ys} (h : RunD dom_d5_50 goalM u ys) : RunD dom_d5_50 goalM u (ori ys) :=
  pickMin_runD 2654435769 ys h symsG ys (hk 2654435769 ys) symsG_ok h

def Z (s : Nat) := bar dom_d5_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 2654435769 pool6G cutHitH s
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
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (7, 15), (7, 39), (10, 26), (10, 42), (11, 15), (11, 27), (11, 43), (12, 28), (12, 44), (13, 15), (13, 29), (13, 45), (14, 15), (14, 30), (14, 46), (16, 48), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 36), (32, 48), (33, 37), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 24, 25, 25, 25, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41]
def r2sG : List Nat := [36, 37, 38, 15, 39, 26, 42, 15, 27, 43, 28, 44, 15, 29, 45, 15, 30, 46, 48, 49, 26, 50, 27, 51, 28, 52, 29, 53, 30, 54, 31, 55, 26, 28, 56, 27, 29, 57, 36, 48, 37, 49, 38, 42, 50, 39, 43, 51, 42, 44, 56, 43, 45, 57]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [38543425543210, 27587164906524, 27535726357018, 27548140179226, 45136233896996, 38530539851562, 38581928466992, 27543811526428, 14341317073423, 25336602438159, 45127643961898]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 12
  | 6 => 105
  | 7 => 128
  | 8 => 18
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => (((((((((((0xd5944e2ecb81a103 : Nat) <<< 64) + 0xc5443f19899d62ec) <<< 64) + 0x85a19f4b77f3c54c) <<< 64) + 0x69f5474e63df4cbe) <<< 64) + 0x604c8a2438096d8f) <<< 64) + 0x366f00b801170844)
  | 6, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xf8184676 : Nat) <<< 64) + 0xf7ef5d67f6e87e61) <<< 64) + 0xf252aee2ed6bf04c) <<< 64) + 0xed673c84e8d7e3e3) <<< 64) + 0xe85fff59e6304b8d) <<< 64) + 0xe5b9164ce4a81089) <<< 64) + 0xe2c933c2e1817638) <<< 64) + 0xe14367d2e014c455) <<< 64) + 0xd795db38d37c5e7b) <<< 64) + 0xd35267ced14549e0) <<< 64) + 0xcf1ac7baccd4d059) <<< 64) + 0xbfdedaf8bf3d5ec0) <<< 64) + 0xbb3bee34b7aa6997) <<< 64) + 0xb57bc3b5b25d25ae) <<< 64) + 0xaf853ed0aecf93e8) <<< 64) + 0xa729d40da543bb19) <<< 64) + 0xa3a09a83a3151537) <<< 64) + 0xa2c7de98a2bf685c) <<< 64) + 0xa1533147a03fbc80) <<< 64) + 0x9f178974979ec7a8) <<< 64) + 0x952f5c9595067386) <<< 64) + 0x8df3b7d688c81a4a) <<< 64) + 0x882580618766a1f0) <<< 64) + 0x85a87ec583b506da) <<< 64) + 0x82c8ae17829fc508) <<< 64) + 0x81500a8b7ef65220) <<< 64) + 0x7b8d0958757d81fd) <<< 64) + 0x71fef63870cb480b) <<< 64) + 0x70697ded6f48f942) <<< 64) + 0x6e5c5fff6e2cac02) <<< 64) + 0x6c31ddd968b03337) <<< 64) + 0x67a2474162bb88ab) <<< 64) + 0x5cad6fbb59f54bb8) <<< 64) + 0x595936b55666d807) <<< 64) + 0x5204d4315054da2d) <<< 64) + 0x4f48673c4cda3318) <<< 64) + 0x48edb481468ba8bd) <<< 64) + 0x425ad1383fdb2720) <<< 64) + 0x3eea23f83d80d85e) <<< 64) + 0x3c11752439be09ef) <<< 64) + 0x397ffb8937a0fb9d) <<< 64) + 0x3778128e368f8ba9) <<< 64) + 0x3687060334605cca) <<< 64) + 0x30ab8c2b308b8693) <<< 64) + 0x2fd4c3812a633151) <<< 64) + 0x281ce54426efdb9d) <<< 64) + 0x26d257342681c355) <<< 64) + 0x25ed78b920a45b5c) <<< 64) + 0x1f9069b8171f486f) <<< 64) + 0x1582780c13e80b35) <<< 64) + 0xfe6fd4e0de1407b) <<< 64) + 0xc1fdf2c019f60ac) <<< 64) + 0x2c6c5a0015647a)
  | 7, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfda61d6efb155b82 : Nat) <<< 64) + 0xfa5c1060f6d32284) <<< 64) + 0xf6aa3975f69b19d5) <<< 64) + 0xf39b9225f18d23f3) <<< 64) + 0xf1511a7cf121003b) <<< 64) + 0xf0f8172cf091ee67) <<< 64) + 0xf0690558ef4cdd9d) <<< 64) + 0xe95649a8e7f561e2) <<< 64) + 0xdce62f1fdccd45ab) <<< 64) + 0xdabf0b06d9d271c3) <<< 64) + 0xd893e3f3d787fa1a) <<< 64) + 0xd6797387d645f2bc) <<< 64) + 0xd5deff9ed5b6168f) <<< 64) + 0xca4e03a5c6dd4d37) <<< 64) + 0xc5dd8a1ec4de34bd) <<< 64) + 0xc4b54baec304d913) <<< 64) + 0xc12502dbbe4a94f5) <<< 64) + 0xbe1e1a7db7c29b99) <<< 64) + 0xb7b16831b55a3aba) <<< 64) + 0xb50ee5b5b1f59203) <<< 64) + 0xaebe545dacbdcdbb) <<< 64) + 0xabe3e677a7b220aa) <<< 64) + 0xa78786e8a75e9dd9) <<< 64) + 0xa53d0f3fa5142630) <<< 64) + 0xa45046539ffa54be) <<< 64) + 0x9ed598639e6da5be) <<< 64) + 0x9e359d0f9907dc5c) <<< 64) + 0x982c71a193c665a0) <<< 64) + 0x8e7d929b8bee1865) <<< 64) + 0x8bceee918760cc8a) <<< 64) + 0x8654d4f785c5c323) <<< 64) + 0x8596fff083e18d3e) <<< 64) + 0x7d7982d87d2b3f84) <<< 64) + 0x76adddc674b11ba2) <<< 64) + 0x6c78b7f76bdcb520) <<< 64) + 0x6b12d45a65e186c6) <<< 64) + 0x65b89db7659e8ade) <<< 64) + 0x62c41cf861b8ecfc) <<< 64) + 0x5c6009c756009343) <<< 64) + 0x54f9ef89537ad848) <<< 64) + 0x5351ef3952c18d26) <<< 64) + 0x5298a4174f220a22) <<< 64) + 0x4cd792794bd56a7c) <<< 64) + 0x48fafc9647b25a63) <<< 64) + 0x4497c2ec42af2512) <<< 64) + 0x411ba81e4099b42f) <<< 64) + 0x3f0e8a303d350b78) <<< 64) + 0x3ce4080a3cbb5ba4) <<< 64) + 0x3ca5f9a43c8edf51) <<< 64) + 0x3c642bcb3a9e10a9) <<< 64) + 0x3a70e3fb376e355c) <<< 64) + 0x36ea42a233f675c5) <<< 64) + 0x319b9c252f301734) <<< 64) + 0x2d5b9faa291e0d5f) <<< 64) + 0x28e604b027b787dd) <<< 64) + 0x259abedb249189c2) <<< 64) + 0x23c2c592236beb16) <<< 64) + 0x21f30adb209cc777) <<< 64) + 0x198a7fa116b011bb) <<< 64) + 0x168728ac130cfb69) <<< 64) + 0x129fe5d110de5587) <<< 64) + 0xf4186f20e2496a8) <<< 64) + 0xa3225ba08142585) <<< 64) + 0x5234a81024dc656)
  | 8, 0 => (((((((((((((((((0xf9d03790f9982ee1 : Nat) <<< 64) + 0xf41e1547f38f0373) <<< 64) + 0xd8dc14aac7db49c9) <<< 64) + 0xc1441898c11b2f89) <<< 64) + 0xaa849bf4a83a244b) <<< 64) + 0x68de9bd25677ed54) <<< 64) + 0x55bea2324aaf6f6f) <<< 64) + 0x1c8794ad19ad26c7) <<< 64) + 0xd5823d508205f8d)
  | 9, 0 => 0xc4412da4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xaaaaa0a0a0a0a0a0 : Nat) <<< 64) + 0xa8a8a0a0a8a8a0a0) <<< 64) + 0xa0a0a0a0a0a0a0a0) <<< 64) + 0x8f8f8f8f8f8f8f8f) <<< 64) + 0x8888888888888888) <<< 64) + 0x8080808080808080) <<< 64) + 0x3f3f3f3f3f3f3f3f) <<< 64) + 0x3333333333333333) <<< 64) + 0xf0f0f0f0f0f0f0f) <<< 64) + 0xf0f0f0f00000000) <<< 64) + 0xf0f00000f0f0000) <<< 64) + 0xc0c0c0c0c0c0c0c) <<< 64) + 0x3030f0f03030f0f) <<< 64) + 0xffff0000ffff) <<< 64) + 0xffff00000000) <<< 64) + 0xf0f00000f0f0) <<< 64) + 0xcccc0000cccc) <<< 64) + 0xaaaa0000aaaa) <<< 64) + 0x777700007777) <<< 64) + 0x5f5f00005f5f) <<< 64) + 0xf0f0f0f0f0f) <<< 64) + 0xf0f0000ffff) <<< 64) + 0xf0f00000f0f) <<< 64) + 0xffffffff) <<< 64) + 0xffff0000) <<< 64) + 0xf0f0f0f0) <<< 64) + 0xcccccccc) <<< 64) + 0xaaaaaaaa) <<< 64) + 0x77777777) <<< 64) + 0x5f5f5f5f) <<< 64) + 0xf0f0f0f) <<< 64) + 0xffff)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfcfcfcfcf0f0f0f0 : Nat) <<< 64) + 0xfcfcf0f0fcfcf0f0) <<< 64) + 0xf8f8f8f888888888) <<< 64) + 0xf8f88888f8f88888) <<< 64) + 0xf3f3f3f333333333) <<< 64) + 0xf3f33333f3f33333) <<< 64) + 0xf0f0f0f0f0f0f0f0) <<< 64) + 0xf0f0f0f0f0f08080) <<< 64) + 0xf0f0f0f0f0f00000) <<< 64) + 0xf0f0f0f080808080) <<< 64) + 0xf0f0f0f00f0f0f0f) <<< 64) + 0xf0f0f0f000000000) <<< 64) + 0xf0f08080f0f08080) <<< 64) + 0xf0f00f0ff0f00f0f) <<< 64) + 0xf0f00000f0f00000) <<< 64) + 0xececececa0a0a0a0) <<< 64) + 0xececa0a0ececa0a0) <<< 64) + 0xcfcf0f0fcfcf0f0f) <<< 64) + 0xcccccccccccccccc) <<< 64) + 0xccccccccccccc0c0) <<< 64) + 0xcccccccccccc8080) <<< 64) + 0xcccccccccccc0000) <<< 64) + 0xccccccccc0c0c0c0) <<< 64) + 0xcccccccc80808080) <<< 64) + 0xcccccccc00000000) <<< 64) + 0xccccc0c0ccccc0c0) <<< 64) + 0xcccc8080cccc8080) <<< 64) + 0xcccc0000cccc0000) <<< 64) + 0xc0c0c0c0c0c0c0c0) <<< 64) + 0xaaaaaaaaaaaaaaaa) <<< 64) + 0xaaaaaaaaa0a0a0a0) <<< 64) + 0xaaaaa0a0aaaaa0a0)
  | 0, 2 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xffffffffffff0000 : Nat) <<< 64) + 0xfffffffff0f0f0f0) <<< 64) + 0xfffffffff0f00000) <<< 64) + 0xffffffffcccc0000) <<< 64) + 0xffffffffc0c0c0c0) <<< 64) + 0xffffffffa0a0a0a0) <<< 64) + 0xffffffff88888888) <<< 64) + 0xffffffff0f0f0f0f) <<< 64) + 0xffffffff0000aaaa) <<< 64) + 0xffffffff00000000) <<< 64) + 0xfffff0f0fffff0f0) <<< 64) + 0xfffff0f0ffff8080) <<< 64) + 0xfffff0f0ffff0000) <<< 64) + 0xfffff0f0f0f0f0f0) <<< 64) + 0xffffccccffff0000) <<< 64) + 0xffffc0c0ffffc0c0) <<< 64) + 0xffffa0a0ffffa0a0) <<< 64) + 0xffffa0a0a0a0a0a0) <<< 64) + 0xffff8888ffff8888) <<< 64) + 0xffff888888888888) <<< 64) + 0xffff8080ffff8080) <<< 64) + 0xffff333333333333) <<< 64) + 0xffff0f0fffff0f0f) <<< 64) + 0xffff0f0f0f0f0f0f) <<< 64) + 0xffff0000ffffaaaa) <<< 64) + 0xffff0000ffff0000) <<< 64) + 0xffff00000000ffff) <<< 64) + 0xffff000000000000) <<< 64) + 0xff00ff00ff00ff00) <<< 64) + 0xff00ff00ff00f000) <<< 64) + 0xff00ff00ff00a000) <<< 64) + 0xff00ff00ff008800)
  | 0, 3 => (((((0xfffffffffffff0f0 : Nat) <<< 64) + 0xffffffffffffa0a0) <<< 64) + 0xffffffffffff8888)
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => (((((((((((((((0x568d05ca : Nat) <<< 64) + 0xd5568d0ce1455686) <<< 64) + 0xc96a25568d0dc2d5) <<< 64) + 0x568d01cad556a90d) <<< 64) + 0xcad5569f0dbad556) <<< 64) + 0x8d0dcab54686d56a) <<< 64) + 0x2556ab0d9ad556ab) <<< 64) + 0xde2d54586e56a25)
  | 6, 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((0x2d4686e5688600 : Nat) <<< 64) + 0x2b4686f969e60022) <<< 64) + 0x4372b51006002b46) <<< 64) + 0x86edca26002b5586) <<< 64) + 0xc569d6002b4f86e5) <<< 64) + 0x69260021b95a6c90) <<< 64) + 0x86002f4686d169d6) <<< 64) + 0x2f4368b5112600) <<< 64) + 0x2b4686e56836002b) <<< 64) + 0x5386e51186002b4b) <<< 64) + 0x86e56a36002ed6ab) <<< 64) + 0xd6a26002cd68d0d) <<< 64) + 0x6976002b4e8d0dca) <<< 64) + 0xd60023434460b886) <<< 64) + 0x2b4686f5cad600) <<< 64) + 0x2b4686e9ca26002b) <<< 64) + 0x4686dd69d6002b46) <<< 64) + 0x86b51136002b4686) <<< 64) + 0xb4e176002b528d0d) <<< 64) + 0x69f6002b528d0d69) <<< 64) + 0xb6002b4686b96a26) <<< 64) + 0x2b4686e59ad600) <<< 64) + 0x2b4686f1cad6002d) <<< 64) + 0x5686e56926002fc4) <<< 64) + 0x86e569d6002b4c8d) <<< 64) + 0xdcad6002b4372b5) <<< 64) + 0x10a6002b4686e568) <<< 64) + 0xd60023c686e56886)
  | 6, 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((0x23435a5c404600 : Nat) <<< 64) + 0x2cd686e56926002b) <<< 64) + 0x5586c569b6002b46) <<< 64) + 0x866cb946002b4686) <<< 64) + 0xe56226002f4686d1) <<< 64) + 0x69b60023437274c0) <<< 64) + 0x860021b944609086) <<< 64) + 0x2b4686e569c600) <<< 64) + 0x30d68d0dcad60023) <<< 64) + 0x4372604046002bd6) <<< 64) + 0x86e56926002b4686) <<< 64) + 0xe551b6002b559b0d) <<< 64) + 0xcad60021b95a4870) <<< 64) + 0x86002b5586c56a06) <<< 64) + 0x2ac362b5108600) <<< 64) + 0x2b4686e56a560027) <<< 64) + 0xc686e56886002b52) <<< 64) + 0x8d0d1186002b4d8d) <<< 64) + 0xd6976002b435a74) <<< 64) + 0xb926002b4f86e58a) <<< 64) + 0xd6002fc486e569b6) <<< 64) + 0x2b4686e57ad600) <<< 64) + 0x2b4686e582d6002b) <<< 64) + 0x4986b51156002b43) <<< 64) + 0x7274c126002b4684) <<< 64) + 0xe56a260030568d0d) <<< 64) + 0xcad6002b5386b511) <<< 64) + 0x76002f4686d16a16)
  | 6, 0, 2 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((0x2b435a5c90e600 : Nat) <<< 64) + 0x23437cb51086002b) <<< 64) + 0x4686e4d946002b4f) <<< 64) + 0x8d0d69760023435a) <<< 64) + 0x6cb886002b4686e5) <<< 64) + 0x68c6002b5586dd6a) <<< 64) + 0x26002b528d0d69d6) <<< 64) + 0x2b43726090e600) <<< 64) + 0x2b5586c51186002b) <<< 64) + 0x4f8d0dc986002f46) <<< 64) + 0x86d11186002b4d86) <<< 64) + 0xe56926002d4686e5) <<< 64) + 0xa2d6002cc686e568) <<< 64) + 0x86002d568d0d6976) <<< 64) + 0x2fc486b5117600) <<< 64) + 0x2b4686f969d6002c) <<< 64) + 0x4686b51166002b43) <<< 64) + 0x5a6cb926002b4362) <<< 64) + 0xb51096002d568d0d) <<< 64) + 0xc986002b4686e5b2) <<< 64) + 0xd6002fc486e51186) <<< 64) + 0x2b4a8d0dca2600) <<< 64) + 0x2b4686e56a86002b) <<< 64) + 0x5386e569d6002b46) <<< 64) + 0x86e5682617eb5586) <<< 64) + 0xe569b700234368b5) <<< 64) + 0x10160023435a74b8) <<< 64) + 0x860021ad445c9086)
  | 6, 0, 3 => (((((((((((((((0x2b468674c176 : Nat) <<< 64) + 0x2b434460b92600) <<< 64) + 0x2b488d0d6a260026) <<< 64) + 0xc686e568860021b9) <<< 64) + 0x5a749086002b5386) <<< 64) + 0xe569b6002b4686b5) <<< 64) + 0x10b6002fd69f0dca) <<< 64) + 0xd60021b95a484046)
  | 7, 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x234372b4d8860 : Nat) <<< 64) + 0x15a34372b5105701) <<< 64) + 0x5a34372b53227000) <<< 64) + 0x2f4686d16a26017e) <<< 64) + 0xb4686e51187011a1) <<< 64) + 0xb95a9110870172b4) <<< 64) + 0x686e56a270162b46) <<< 64) + 0x86e56a27011a1b95) <<< 64) + 0xa884067015a34372) <<< 64) + 0xb55227015a3437ee) <<< 64) + 0x56a27011a1b95a8d) <<< 64) + 0x1087011a1b95a889) <<< 64) + 0x87015a34372b510) <<< 64) + 0xf7017ab4686e56a1) <<< 64) + 0x7015a1b95a8890f7) <<< 64) + 0x15a34372b511070) <<< 64) + 0x11a1b95a88b88701) <<< 64) + 0x5a34372b4d887015) <<< 64) + 0xa1b95a889107015a) <<< 64) + 0x34372c569d7017ab) <<< 64) + 0x4686e569d7017ab4) <<< 64) + 0x372b511270002d56) <<< 64) + 0x8d0dcad6015a3437) <<< 64) + 0x2b510970002fc486) <<< 64) + 0xe56a26015a34372b) <<< 64) + 0x511970176b4686e5) <<< 64) + 0x6a270002b4372b4d) <<< 64) + 0x926015a34372b54a) <<< 64) + 0x27015a34372b521d) <<< 64) + 0x7015a34372b51067)
  | 7, 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x15a3435a88b8870 : Nat) <<< 64) + 0x15a8c686e56a2701) <<< 64) + 0x5a34372b51017017) <<< 64) + 0xab558d0d6a27015a) <<< 64) + 0x3435a9d1177011a1) <<< 64) + 0xb95a884057015a34) <<< 64) + 0x37288c0870002b46) <<< 64) + 0x86b4e9760002b435) <<< 64) + 0xa88b926015a34372) <<< 64) + 0xc569b7017ab4686e) <<< 64) + 0x569b7015a94686e5) <<< 64) + 0x6a27015a4c686b51) <<< 64) + 0x177017eb5586e56a) <<< 64) + 0x27015a3435a88b96) <<< 64) + 0x70002b4686e4e986) <<< 64) + 0x2b437288c1260) <<< 64) + 0x15a34372d169d701) <<< 64) + 0x5a1b968b51127015) <<< 64) + 0xaac686b51177017e) <<< 64) + 0xb4686b51177011a1) <<< 64) + 0xb962b51087017a34) <<< 64) + 0x372b51087015a344) <<< 64) + 0x86e569d7015a3435) <<< 64) + 0xa88b947015a34372) <<< 64) + 0xb4d9270002b4372b) <<< 64) + 0x490e6015a3437ce5) <<< 64) + 0x6a270002b5586c56) <<< 64) + 0xa26015a34372b4d9) <<< 64) + 0x770002b4f8d0dcad) <<< 64) + 0x6015aac686e51187)
  | 7, 0, 2 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x15a34362b511770 : Nat) <<< 64) + 0x17ab4686b5117700) <<< 64) + 0x2b4372b4e926015) <<< 64) + 0xa4c686e56a27011a) <<< 64) + 0x1b95a8840770002b) <<< 64) + 0x4686f96a26015a34) <<< 64) + 0x372dd6a270002b46) <<< 64) + 0x86b4d976015a3437) <<< 64) + 0x2c51187015a3435a) <<< 64) + 0x911177017ab4686e) <<< 64) + 0x51187015a84686e5) <<< 64) + 0x6a27015aac686e56) <<< 64) + 0x9d7015aac372b511) <<< 64) + 0x27017eb4686e569d) <<< 64) + 0x7017eb4372b51127) <<< 64) + 0x2b5386e56a260) <<< 64) + 0x15a34372b5114701) <<< 64) + 0x5a34372d169b7015) <<< 64) + 0xa3435a8d1177015a) <<< 64) + 0x3435a88b927bf5a3) <<< 64) + 0x4372dd6a28000234) <<< 64) + 0x35a88b886015a344) <<< 64) + 0x86e569b7bf5aac68) <<< 64) + 0x6e56a280002cd68d) <<< 64) + 0xdcad6015a343728) <<< 64) + 0x8c127015a34372b5) <<< 64) + 0x19a7015a3437288c) <<< 64) + 0x17700023437288c0) <<< 64) + 0x86018ab4686e56a2) <<< 64) + 0x7015a1b95a889117)
  | 7, 0, 3 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xbf7ab4686e56a280 : Nat) <<< 64) + 0x2b468688c17601) <<< 64) + 0x5a34368b51177015) <<< 64) + 0xa34372b519d7015a) <<< 64) + 0x1b95a8d1127015a3) <<< 64) + 0x4372b4e927015aac) <<< 64) + 0x686e569b7016eb46) <<< 64) + 0x86e56a27017eb468) <<< 64) + 0x6e569b7015a34372) <<< 64) + 0xb4e977015a1b95a8) <<< 64) + 0x8b927000234372b4) <<< 64) + 0xe88600021b95a889) <<< 64) + 0x86015a34486b511) <<< 64) + 0x77000234372b4404) <<< 64) + 0x6015a34372d11187) <<< 64) + 0x15a34486e511870) <<< 64) + 0x15a9c686e56a2701) <<< 64) + 0x5aac686e56a07015) <<< 64) + 0x634372b510870162) <<< 64) + 0xb4686b51177017e3) <<< 64) + 0x4372b510870002b5) <<< 64) + 0x28d0d6a26015a343) <<< 64) + 0x72b51007015a3437) <<< 64) + 0x2b4e887015a1b95a) <<< 64) + 0x889087015aac372c) <<< 64) + 0x56a27015a3435a88) <<< 64) + 0xb957017a34372d16) <<< 64) + 0xa27015a34372b539) <<< 64) + 0xd7015a1b95a9d112) <<< 64) + 0x70002b4d8d0dcad6)
  | 8, 0, 0 => (((((((((((((((((((((((((((((((0x15a34372b51a : Nat) <<< 64) + 0x2715a34372b51127) <<< 64) + 0x15a34372b5117700) <<< 64) + 0x234372b5108615a3) <<< 64) + 0x4372b5108715a343) <<< 64) + 0x72b53a27002b4686) <<< 64) + 0xe569d6002b4372b5) <<< 64) + 0x112615aac686e56a) <<< 64) + 0x2717eb4686e56a27) <<< 64) + 0x2b4686b5117600) <<< 64) + 0x2b4686e5118615a3) <<< 64) + 0x4372d16a2715a344) <<< 64) + 0x86e56a2715a34372) <<< 64) + 0xc56a2717ab4686e5) <<< 64) + 0x6a27002b4686e569) <<< 64) + 0xb615a34372b52227)
  | 9, 0, 0 => 0x2b4686e56a26
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 56
  | 7 => 60
  | 8 => 56
  | 9 => 48
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateWires (packed &&& 15) (packed >>> 4)
def dictP1B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xcc00701a : Nat) <<< 64) + 0xccc0701a) <<< 64) + 0xcc00701a) <<< 64) + 0x3fffffc0fc03f8) <<< 64) + 0xe000c0c00398) <<< 64) + 0xc0000018) <<< 64) + 0x3fffff0ffc7fe3) <<< 64) + 0x3f03ff0f0c7c03) <<< 64) + 0x3fffff00fc03e0) <<< 64) + 0x3fffc000000000) <<< 64) + 0x3f00fc0000) <<< 64) + 0xfc0000f003e0) <<< 64) + 0x3fffff000c03e0) <<< 64) + 0x3fffc00003ffff) <<< 64) + 0x3fffc000000000) <<< 64) + 0x3fc1f) <<< 64) + 0xfc00000383fc) <<< 64) + 0x38e3000000739a) <<< 64) + 0x3f1fc00003fc67) <<< 64) + 0x3fffc000038fe5) <<< 64) + 0x3fffff00fc03e0) <<< 64) + 0x3fffc00003ffff) <<< 64) + 0x3fffc0000003e0) <<< 64) + 0x3fffffffff) <<< 64) + 0x3ffffc0000) <<< 64) + 0xff03fc1f) <<< 64) + 0xf0f383fc) <<< 64) + 0x38ccc8739a) <<< 64) + 0x3f3f3ffc67) <<< 64) + 0x3f33ff8fe5) <<< 64) + 0x3f00fc03e0) <<< 64) + 0x3ffff)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfc00ff03fc1f : Nat) <<< 64) + 0xfff3fc1f) <<< 64) + 0xe000c0c00398) <<< 64) + 0xe000ffc00398) <<< 64) + 0x3f03ff0f0c7c03) <<< 64) + 0x3f03ffff0c7c03) <<< 64) + 0xff03fc1f) <<< 64) + 0xff000018) <<< 64) + 0xff000000) <<< 64) + 0xc0000018) <<< 64) + 0x3f00fc03e0) <<< 64) + 0x0) <<< 64) + 0xff000018) <<< 64) + 0x3fffc0ff0003e0) <<< 64) + 0xff000000) <<< 64) + 0xfc00cc00701a) <<< 64) + 0xfcf0701a) <<< 64) + 0x3ffffff0fc03e0) <<< 64) + 0xfc00f0f383fc) <<< 64) + 0xfc00f0f3801c) <<< 64) + 0xfc00f0f00018) <<< 64) + 0xfc00f0f00000) <<< 64) + 0xfc00f003801c) <<< 64) + 0xfc00c0000018) <<< 64) + 0xfc0000000000) <<< 64) + 0xf0f3801c) <<< 64) + 0xf0f00018) <<< 64) + 0xf0f00000) <<< 64) + 0xf003801c) <<< 64) + 0x38e338ccc8739a) <<< 64) + 0x38e300cc00701a) <<< 64) + 0x38ccc8701a)
  | 0, 2 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x3ffffffffc0000 : Nat) <<< 64) + 0x3fffc0ff03fc1f) <<< 64) + 0x3fffc0ff000000) <<< 64) + 0x3fffc0f0f00000) <<< 64) + 0x3fffc0f003801c) <<< 64) + 0x3fffc0cc00701a) <<< 64) + 0x3fffc0c0c00398) <<< 64) + 0x3fffff00fc03e0) <<< 64) + 0x3fffc00000739a) <<< 64) + 0x3fffc000000000) <<< 64) + 0x3ffffffc1f) <<< 64) + 0x3ffffc0018) <<< 64) + 0x3ffffc0000) <<< 64) + 0xff03fc1f) <<< 64) + 0xfc3ffffc0000) <<< 64) + 0x3fffff801c) <<< 64) + 0x3ffffc701a) <<< 64) + 0xcc00701a) <<< 64) + 0xe03ffffc0398) <<< 64) + 0xe000c0c00398) <<< 64) + 0x3ffffc0018) <<< 64) + 0x3f03ff0f0c7c03) <<< 64) + 0x3ffffffffc03e0) <<< 64) + 0x3fffff00fc03e0) <<< 64) + 0x3ffffc739a) <<< 64) + 0x3ffffc0000) <<< 64) + 0x3ffff) <<< 64) + 0x0) <<< 64) + 0x3f003f0003ffe0) <<< 64) + 0x3f003f0003fc00) <<< 64) + 0x3f003f00007000) <<< 64) + 0x3f003f00000380)
  | 0, 3 => (((((0x3ffffffffffc1f : Nat) <<< 64) + 0x3ffffffffc701a) <<< 64) + 0x3ffffffffc0398)
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x30a330cc88f09a : Nat) <<< 64) + 0x10a118ccc0f19a) <<< 64) + 0x102110cc00f09a) <<< 64) + 0x2dfaadc0fc93f8) <<< 64) + 0x8e008c0c09398) <<< 64) + 0x2000c0009098) <<< 64) + 0x3fdbff0ffc6f63) <<< 64) + 0x3603f60f0c6c03) <<< 64) + 0x2ddaad00fc0360) <<< 64) + 0x2ddaa400ac0240) <<< 64) + 0x2492ad00fc0120) <<< 64) + 0x9d80900f00360) <<< 64) + 0x2d4aa4000c0240) <<< 64) + 0x1b6d400002dadf) <<< 64) + 0x1b6d4000024a57) <<< 64) + 0x1225400002d89f) <<< 64) + 0x96c00000292dc) <<< 64) + 0x1861000000d29a) <<< 64) + 0x130d4000024847) <<< 64) + 0xb4c4000020a45) <<< 64) + 0x9480900500360) <<< 64) + 0x94800000092c8) <<< 64) + 0x9480000000240) <<< 64) + 0x1b5551b5a8) <<< 64) + 0x1b55512520) <<< 64) + 0x125501b488) <<< 64) + 0x9505191a8) <<< 64) + 0x184440b188) <<< 64) + 0x1315112420) <<< 64) + 0xb11510520) <<< 64) + 0x900500120) <<< 64) + 0x9088)
  | 0, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x1bfd52ffa3fedf : Nat) <<< 64) + 0x12b55bfff3fdbf) <<< 64) + 0x1ae548eac2db9f) <<< 64) + 0x8e01affc1b798) <<< 64) + 0x3627f6af0e6c17) <<< 64) + 0x3603f6ff0d6c03) <<< 64) + 0x122552ff03fc9f) <<< 64) + 0x122552ff03fc9f) <<< 64) + 0x122552ff036c17) <<< 64) + 0x122540ea02d89f) <<< 64) + 0x122549aa524937) <<< 64) + 0x122540aa024817) <<< 64) + 0x2012ff01b498) <<< 64) + 0x94812ff012640) <<< 64) + 0x12ff012400) <<< 64) + 0x19fd10eca2f2de) <<< 64) + 0x10b119fcf1f1ba) <<< 64) + 0x2ddaadf0fd0360) <<< 64) + 0x9fc09f0f393fc) <<< 64) + 0x9fc09f0f393fc) <<< 64) + 0x9fc09f0f393fc) <<< 64) + 0x9fc09f0f30374) <<< 64) + 0x9fc00f0a392dc) <<< 64) + 0x9fc00e0a292dc) <<< 64) + 0x9fc00a0a20254) <<< 64) + 0xb409f0f391bc) <<< 64) + 0xb009f0f191b8) <<< 64) + 0x9009f0f10120) <<< 64) + 0x2400f003909c) <<< 64) + 0x38e338ccc8f39a) <<< 64) + 0x38e330cc88f29a) <<< 64) + 0x30a338ccc8f19a)
  | 0, 2 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x3fffffffff6f77 : Nat) <<< 64) + 0x3ffff6ffaffedf) <<< 64) + 0x3ffff6ffaf6e57) <<< 64) + 0x3fffedfaff4b77) <<< 64) + 0x3fffe4faafdadf) <<< 64) + 0x3ffff4eeaefadf) <<< 64) + 0x3fffeceaeedbdf) <<< 64) + 0x3fffedaafe4b77) <<< 64) + 0x3fffe4aaaedadf) <<< 64) + 0x3fffe4aaae4a57) <<< 64) + 0x36b7fffffffdbf) <<< 64) + 0x36b7fffffffdbf) <<< 64) + 0x36b7ffffff6d37) <<< 64) + 0x36b7f6ffaffc9f) <<< 64) + 0x2dfebfffff2774) <<< 64) + 0x24b6bfffffb5bc) <<< 64) + 0x34b3bffffdf5ba) <<< 64) + 0x34b3b4eeacf09a) <<< 64) + 0x2cf2bffffdb7b8) <<< 64) + 0x2cf2aceaec9398) <<< 64) + 0x24b2bffffdb5b8) <<< 64) + 0x3693f6afac6c03) <<< 64) + 0x2ddabffffd2760) <<< 64) + 0x2ddaadaafc0360) <<< 64) + 0x2492bffffdb5a8) <<< 64) + 0x2492bffffd2520) <<< 64) + 0x2492a4aaac9088) <<< 64) + 0x2492a4aaac0000) <<< 64) + 0x3f483f5553ffe8) <<< 64) + 0x3f483f5553ffe8) <<< 64) + 0x3f483f5553ffe8) <<< 64) + 0x3f483f5553ffe8)
  | 0, 3 => (((((0x3fffffffffffff : Nat) <<< 64) + 0x3fffffffffffff) <<< 64) + 0x3fffffffffffff)
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 512) (i / 32 % 16)) 64 (i % 32)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 512) (i / 32 % 16)) 64 (i % 32)
def stateData : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids =>
    let idx := fld ids 7 0
    (wireAt idx, p1At idx, p2At idx) :: stateData n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 512) (j / 32 % 16)) (stateW s) (j % 32)
  stateData (packed &&& 15) (packed >>> 4)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem dictP_eq : ∀ i < 128, p1At i = projBit r1sG (wireAt i) ∧ p2At i = projBit r2sG (wireAt i) := by
  have h : span (fun i => decide (p1At i = projBit r1sG (wireAt i)) && decide (p2At i = projBit r2sG (wireAt i))) 128 0 = true := by decide +kernel
  intro i hi; have h1 := span_ok h i (Nat.zero_le i) hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
theorem stateData_eq : ∀ n ids, stateData n ids = (stateWires n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro ids; simp only [stateData, stateWires, List.map_cons, ih]
    have hlt : fld ids 7 0 < 128 := by unfold fld; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    obtain ⟨h1, h2⟩ := dictP_eq _ hlt; rw [h1, h2]
def SS (s j : Nat) : List Nat := S s j
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := stateData_eq _ _
def htAt (s i : Nat) : Nat := fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 2654435769 zs)
def CN1 : Nat → Nat
  | 5 => 1
  | 6 => 103
  | 7 => 217
  | _ => 0
def CH1 : Nat → Nat → Nat
  | 5, 0 => 0xa03cd744
  | 6, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xff7c9b87 : Nat) <<< 64) + 0xfe7130ebfe3911ea) <<< 64) + 0xfac5f15df79248f1) <<< 64) + 0xf66f30ccf2889f40) <<< 64) + 0xf1559e9bf04fc88c) <<< 64) + 0xecf7697aebf8906f) <<< 64) + 0xe8df1467dde7bdca) <<< 64) + 0xdd0e7a7bdc1e9524) <<< 64) + 0xd67865e9d3178531) <<< 64) + 0xcedcb954ce670ba4) <<< 64) + 0xcd0c9b29cd08c79d) <<< 64) + 0xcb634f0fca74a351) <<< 64) + 0xca4bba42c611c7f9) <<< 64) + 0xc58fc967beff430a) <<< 64) + 0xb772028db6e275be) <<< 64) + 0xb1d56565addb05e3) <<< 64) + 0xaa9aa691aa3b2353) <<< 64) + 0xa50b540fa4cb43c8) <<< 64) + 0xa147a3ad9f6eb6e7) <<< 64) + 0x9c68e56a99190ae4) <<< 64) + 0x9918643495c253e5) <<< 64) + 0x93bbfcb892eb1d0b) <<< 64) + 0x8ee0f52f8e191823) <<< 64) + 0x8c89e04886b25c66) <<< 64) + 0x835ba567811f986d) <<< 64) + 0x7fa4fe9f7b6731f9) <<< 64) + 0x77307d7774cc33e6) <<< 64) + 0x738f7c08720f268b) <<< 64) + 0x6db4831a68de9bd2) <<< 64) + 0x68cb3f2f67c6f1a9) <<< 64) + 0x66cda34365c87832) <<< 64) + 0x626585685ea5e207) <<< 64) + 0x5d2be1755b1b8d13) <<< 64) + 0x5af30ac15a3ef56d) <<< 64) + 0x5560432b553b98c3) <<< 64) + 0x54eb44c1525e12da) <<< 64) + 0x4eabc4834d5a13c4) <<< 64) + 0x4d312ab54c3f3389) <<< 64) + 0x4a2283654790fa6a) <<< 64) + 0x46d52b50442c51b3) <<< 64) + 0x425c338842226a2e) <<< 64) + 0x40b2e76e3c85cd06) <<< 64) + 0x3bd62e7635dc846c) <<< 64) + 0x2c736ead2bf80b4e) <<< 64) + 0x23c97285232a9e42) <<< 64) + 0x1e7744bf1e6c6459) <<< 64) + 0x1e24d8151df5462d) <<< 64) + 0x1dcc5d1e174b2f36) <<< 64) + 0x160c28b110c3efc4) <<< 64) + 0xfae96440c82a7ce) <<< 64) + 0xa11f91c04ef4dbe) <<< 64) + 0x2b6770a01d978a7)
  | 7, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x971534d495fc0822 : Nat) <<< 64) + 0x92d2bfaa92ccf98b) <<< 64) + 0x914e91f690ed8e6c) <<< 64) + 0x905aec009048a62d) <<< 64) + 0x8f4e8cd48eef222f) <<< 64) + 0x8e1c536d8d670e77) <<< 64) + 0x8c3549868c0dda50) <<< 64) + 0x88dfa6de876fc4e4) <<< 64) + 0x84566912839559a4) <<< 64) + 0x82355435817bfb2c) <<< 64) + 0x7bba0ff47ba83699) <<< 64) + 0x7b347ea57b005ff9) <<< 64) + 0x77ae5aa3771a26cf) <<< 64) + 0x7712d30174746465) <<< 64) + 0x72f7503f7072b5e4) <<< 64) + 0x6fef33f269b1cc5d) <<< 64) + 0x69a0ed3b68e91b7e) <<< 64) + 0x67c75f056716da7f) <<< 64) + 0x64ac248364aae4e8) <<< 64) + 0x62a10451628626bb) <<< 64) + 0x61d07702619f0bf5) <<< 64) + 0x616703466077ec71) <<< 64) + 0x5dddd0d05cd6846c) <<< 64) + 0x5c7b4e455bece9ac) <<< 64) + 0x5b9359275b5dd7d8) <<< 64) + 0x5a0a32ca59c2ef75) <<< 64) + 0x599a066657c9dc73) <<< 64) + 0x574b1ddf57336f71) <<< 64) + 0x5691d2bd566bd2f4) <<< 64) + 0x5524da0954fbf0fa) <<< 64) + 0x52f2614851fe20a7) <<< 64) + 0x50ed1db45043afc8) <<< 64) + 0x4fc1804b4f810ab1) <<< 64) + 0x4e113df34b829ffa) <<< 64) + 0x4a6fd5ee45632df5) <<< 64) + 0x453a86b944a9e2d3) <<< 64) + 0x4471d7ee41f387cb) <<< 64) + 0x41f2c02e41bb7f1c) <<< 64) + 0x40aae90f40837c55) <<< 64) + 0x4082ff933e06ffc9) <<< 64) + 0x3d14deda3c416582) <<< 64) + 0x3bb253ae399ab010) <<< 64) + 0x3911fe3f38f1d1a1) <<< 64) + 0x381e584937bcaa82) <<< 64) + 0x35dfbfb634a30695) <<< 64) + 0x2faa1e2e2f8c11b0) <<< 64) + 0x2ef4dacc2e04a48b) <<< 64) + 0x2abbcbdc28ea03ee) <<< 64) + 0x27e15df625b7a9cb) <<< 64) + 0x24bf9b8720ff64e5) <<< 64) + 0x207e8d5e1d5ac538) <<< 64) + 0x1c37d0ae1bc1fb57) <<< 64) + 0x1a80575218177618) <<< 64) + 0x165496bc1649fd2c) <<< 64) + 0x136f8f4612537059) <<< 64) + 0x114677661008f8b0) <<< 64) + 0xffe9a040b72d54e) <<< 64) + 0x9d12230093e7fc4) <<< 64) + 0x917d70e08f39018) <<< 64) + 0x898676808046ebf) <<< 64) + 0x7cc66100753a461) <<< 64) + 0x548d698043eba8e) <<< 64) + 0x2524c7601e2c80c) <<< 64) + 0x1c33aa2015d72af)
  | 7, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xfe2f3f3d : Nat) <<< 64) + 0xfcbf5d43fb90d0a1) <<< 64) + 0xfaa3681bfa6b5f6c) <<< 64) + 0xf784ec94f70ba02e) <<< 64) + 0xf4f145d2f46233fe) <<< 64) + 0xf41e1547f399831f) <<< 64) + 0xf392a00ff35a9760) <<< 64) + 0xf2a7ec2ff1d80c10) <<< 64) + 0xf05d7486ee389bd9) <<< 64) + 0xede07dc6ed516bf2) <<< 64) + 0xecfdf302ebc890bf) <<< 64) + 0xeb285412e8bb7831) <<< 64) + 0xe8836f82e846e89e) <<< 64) + 0xe51e3e16e4ba9a6b) <<< 64) + 0xe30955e8e27a4414) <<< 64) + 0xdc6672dedb9d8555) <<< 64) + 0xda974484d9af4535) <<< 64) + 0xd5e03a20d39248fa) <<< 64) + 0xd29e7d29d0ad7037) <<< 64) + 0xcf4f66b8cd065ba3) <<< 64) + 0xcca327cfcc8307d0) <<< 64) + 0xc9ffc460c8ae7a54) <<< 64) + 0xc841f9a7c838145a) <<< 64) + 0xc7c7554bc7296061) <<< 64) + 0xc3c265e0c2cebfea) <<< 64) + 0xc1ee6014c19db248) <<< 64) + 0xc125af35c0902757) <<< 64) + 0xbe46c1b9bd8d7697) <<< 64) + 0xbcf37596badd9808) <<< 64) + 0xba1c5952b9cd777b) <<< 64) + 0xb8b8d323b6c68a6a) <<< 64) + 0xb66e5b7ab5131823) <<< 64) + 0xb27e43d4b26faf90) <<< 64) + 0xb246c681b1d56565) <<< 64) + 0xb101ec0db006702a) <<< 64) + 0xad296c6cad0c42e1) <<< 64) + 0xab57cc7faa8f1ba0) <<< 64) + 0xa9529a7aa929b16b) <<< 64) + 0xa90d54d6a844a3f7) <<< 64) + 0xa7774a23a6e8384f) <<< 64) + 0xa4470473a3543cea) <<< 64) + 0xa31a46bba1fc8cca) <<< 64) + 0x9e9b3d8f9de1f26d) <<< 64) + 0x9aa594639a2f53e5) <<< 64) + 0x996fdc95972564ec)
  | _, _ => 0
def CV1 : Nat → Nat → Nat
  | 5, 0 => 0x6100
  | 6, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x121030c51 : Nat) <<< 64) + 0x40c510400e10000) <<< 64) + 0x6104006103006101) <<< 64) + 0xe1030021000061) <<< 64) + 0xe10400610304) <<< 64) + 0x10401210300e100) <<< 64) + 0x210310d1040121) <<< 64) + 0x40c110401210000) <<< 64) + 0xe103012104040104) <<< 64) + 0xe1040061040061) <<< 64) + 0x401210300610000) <<< 64) + 0xe103006100012100) <<< 64) + 0xe1031011040021) <<< 64) + 0x30c110400610000) <<< 64) + 0x210000e104006103) <<< 64) + 0x4010400a1010061) <<< 64) + 0x40c510400210000) <<< 64) + 0xe100012104002103) <<< 64) + 0x61010121030121) <<< 64) + 0x400e10001210000) <<< 64) + 0x6103012103006104) <<< 64) + 0x1011040061000061) <<< 64) + 0x610001210000) <<< 64) + 0x6104002103006103) <<< 64) + 0xe10100e10300e1) <<< 64) + 0x401040021000c) <<< 64) + 0x1104006100006103) <<< 64) + 0xe10304010400e1) <<< 64) + 0x40021030c51040c) <<< 64) + 0x5104012103006104) <<< 64) + 0x61000121030061) <<< 64) + 0x401210000e10300) <<< 64) + 0x6100006100012100) <<< 64) + 0x121030061000401) <<< 64) + 0x401210410110404) <<< 64) + 0x10400e104040104) <<< 64) + 0x10d10400210000e1) <<< 64) + 0x300610000e10000) <<< 64) + 0xa101006100006104)
  | 7, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x1210100610010c1 : Nat) <<< 64) + 0x10c910100e10000) <<< 64) + 0x210000e10010d104) <<< 64) + 0x10910101210000e1) <<< 64) + 0x610001210001) <<< 64) + 0x2104012100012104) <<< 64) + 0xc41000021000121) <<< 64) + 0x11051000061000c) <<< 64) + 0x4101100100002100) <<< 64) + 0x1210000a1010061) <<< 64) + 0xe10001210101) <<< 64) + 0x21000c010000a101) <<< 64) + 0xc910100a1010121) <<< 64) + 0x10121010021000c) <<< 64) + 0x810100a10110d100) <<< 64) + 0x10910104010000e1) <<< 64) + 0xa1010c510000) <<< 64) + 0xa10100e100006100) <<< 64) + 0x10d1000121000061) <<< 64) + 0x404010400e10400) <<< 64) + 0x6100006101012101) <<< 64) + 0x10810100e1000401) <<< 64) + 0x400e10401210100) <<< 64) + 0x61040061040c4101) <<< 64) + 0xe1011081010061) <<< 64) + 0x110c10100610100) <<< 64) + 0x210000e100104100) <<< 64) + 0x10c1010841010061) <<< 64) + 0xe10101210000) <<< 64) + 0xe1010c9101108101) <<< 64) + 0x610000a1010121) <<< 64) + 0x110c10000610000) <<< 64) + 0x6100006100012101) <<< 64) + 0x610000e1011001) <<< 64) + 0x210000a10101) <<< 64) + 0x21000c410000e100) <<< 64) + 0x10510000210000e1) <<< 64) + 0x101210100e1010c) <<< 64) + 0x810100610010d101) <<< 64) + 0x1091010121000c01) <<< 64) + 0xc81011091010c) <<< 64) + 0x510010910110d100) <<< 64) + 0x1041010c41000021) <<< 64) + 0xe1011041000c) <<< 64) + 0x4101105100040100) <<< 64) + 0xe1000c510400e1) <<< 64) + 0x10061000061000c) <<< 64) + 0x4101012100006104)
  | 7, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x6100 : Nat) <<< 64) + 0x610400e1000841) <<< 64) + 0x100e10100a1010c) <<< 64) + 0x10000a101012101) <<< 64) + 0x61000121010841) <<< 64) + 0x100e1010c910100) <<< 64) + 0x210010d10100e100) <<< 64) + 0xa1010121010061) <<< 64) + 0x210001210104) <<< 64) + 0x10000e10000a101) <<< 64) + 0x61010121040061) <<< 64) + 0x1210000a10101) <<< 64) + 0x2104002100012101) <<< 64) + 0x610100a1010121) <<< 64) + 0x100610000e10010) <<< 64) + 0x510001210000a101) <<< 64) + 0x610110410100a1) <<< 64) + 0x100e10001210008) <<< 64) + 0x4101012100012100) <<< 64) + 0xe10110410100e1) <<< 64) + 0x101210000210010) <<< 64) + 0x410000e10100e101) <<< 64) + 0x610100e1010c51) <<< 64) + 0x10010010d10000) <<< 64) + 0xe10110c100040104) <<< 64) + 0xe10400610000a1) <<< 64) + 0x100e10004010000) <<< 64) + 0xa1010c91010c9101) <<< 64) + 0x4010400e10410d1) <<< 64) + 0x110d10100610001) <<< 64) + 0x21000c9101006100) <<< 64) + 0x10d10110d1010061) <<< 64) + 0x110810100610100) <<< 64) + 0xe1000c510010d100)
  | _, _ => 0
def ch1At (s i : Nat) : Nat := fld (CH1 s (i / 128)) 32 (i % 128)
def cidx1H (s h : Nat) : Nat := bsr (ch1At s) h 10 0 (CN1 s)
def CN2 : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 129
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 4, 0 => 0xce7ab68c
  | 5, 0 => (((((((0xfa278bc3 : Nat) <<< 64) + 0xe22267d8dc3b544e) <<< 64) + 0xc752394bc34856ee) <<< 64) + 0xae74e1a18ae74e0a)
  | 6, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0xffc99628fe9d3c87 : Nat) <<< 64) + 0xfd7d8af5fc005951) <<< 64) + 0xfbe88c0dfb1b7d4b) <<< 64) + 0xf72cef68f1651ef2) <<< 64) + 0xf13c35e3edf74585) <<< 64) + 0xed949788ec73968e) <<< 64) + 0xeb1382fbea5456e6) <<< 64) + 0xea2b6dd7ea297a33) <<< 64) + 0xe318b227e2bc65fe) <<< 64) + 0xe1233b34e04fc1dc) <<< 64) + 0xd74ca412d1265ee0) <<< 64) + 0xd03bdc06cde9135e) <<< 64) + 0xcd87721ccb2a57f7) <<< 64) + 0xc564b428c4b91b7e) <<< 64) + 0xc3d8099ec38e71e9) <<< 64) + 0xc010147dbef14b08) <<< 64) + 0xbcef799bbcc74192) <<< 64) + 0xbb20c39eb7e082fc) <<< 64) + 0xb62d6b45b2c8c28e) <<< 64) + 0xaf1ca339aeaf674a) <<< 64) + 0xae6e905eaddbedf2) <<< 64) + 0xabb7fa82a6dd5e95) <<< 64) + 0xa660a8d0a52376de) <<< 64) + 0xa4457b5ba3c23a34) <<< 64) + 0xa26ce50e9eff77be) <<< 64) + 0x9e12aed29b753f74) <<< 64) + 0x98ffa22c9847ca23) <<< 64) + 0x93f9fa52933b86f4) <<< 64) + 0x91eeda208ce02413) <<< 64) + 0x8cc148f08c98a3ea) <<< 64) + 0x8aa48ec08a7ba5b1) <<< 64) + 0x8731da6b8698f3ae) <<< 64) + 0x85b080e482c160e4) <<< 64) + 0x7bb69f3d78ad29ec) <<< 64) + 0x73ecd4e66d6ccd9f) <<< 64) + 0x6c7c87c766b4b751) <<< 64) + 0x668bce4262e42fe7) <<< 64) + 0x618626685fa3ef45) <<< 64) + 0x5f7b06365bd6c681) <<< 64) + 0x5a15d9495901a5c2) <<< 64) + 0x5837d9bd57a97b2f) <<< 64) + 0x544e08d354251fc4) <<< 64) + 0x5115e7c04d42c15f) <<< 64) + 0x4b85a67d440c2515) <<< 64) + 0x4338abbd41eed8a9) <<< 64) + 0x410c20913fe1babb) <<< 64) + 0x3e4847ec3db73895) <<< 64) + 0x3d792a2f3b714134) <<< 64) + 0x3af8f9b53ade109d) <<< 64) + 0x391ef7ff38d0f2af) <<< 64) + 0x388c559336a67089) <<< 64) + 0x36686223355d46a6) <<< 64) + 0x34607928323f11fa) <<< 64) + 0x30acab212df9cad1) <<< 64) + 0x2989514a2962f297) <<< 64) + 0x228e562e1e9cc3c2) <<< 64) + 0x1d290f1f1b47200b) <<< 64) + 0x1911d29313e02bf4) <<< 64) + 0x13177b1511b18612) <<< 64) + 0x104c95b30ccf63e8) <<< 64) + 0xc1f1ab80b055645) <<< 64) + 0xaa64c080aa0be06) <<< 64) + 0x959c81f094992b1) <<< 64) + 0x6ab241503f48e39)
  | 6, 1 => 0xfffb4606
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 4, 0 => 0x18d51101304
  | 5, 0 => (((((((((0x5110120414 : Nat) <<< 64) + 0xd434803010005344) <<< 64) + 0x204000314c12040) <<< 64) + 0x53440204000534) <<< 64) + 0x4020400053440204)
  | 6, 0 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x5444020100042 : Nat) <<< 64) + 0x5082010005000e20) <<< 64) + 0x10004350c2000000) <<< 64) + 0x3806200000048402) <<< 64) + 0x100002880201000) <<< 64) + 0x28802010000380a) <<< 64) + 0x2010000180220000) <<< 64) + 0x38022000000288) <<< 64) + 0x2010000380a2010) <<< 64) + 0x4802200000018) <<< 64) + 0x802010004350c201) <<< 64) + 0x480e20000053) <<< 64) + 0x5042000000188020) <<< 64) + 0x1000038062010005) <<< 64) + 0x3504200000314c42) <<< 64) + 0x4806200000) <<< 64) + 0x180220000002806) <<< 64) + 0x2010005000e20100) <<< 64) + 0x54440201000324c) <<< 64) + 0x82010005150c2000) <<< 64) + 0x53480201000048) <<< 64) + 0x4020100042508201) <<< 64) + 0x384020100050) <<< 64) + 0xe2010000480220) <<< 64) + 0x324c82010000) <<< 64) + 0x480e201000534802) <<< 64) + 0x100004840201000) <<< 64) + 0x5448020100042508) <<< 64) + 0x2010000280620100) <<< 64) + 0x544c4201000314c) <<< 64) + 0x4200000415042000) <<< 64) + 0x3802200000534) <<< 64) + 0x402000005250c201) <<< 64) + 0x514c020000050) <<< 64) + 0x122010000380620) <<< 64) + 0x544802010005) <<< 64) + 0x44802010004350c2) <<< 64) + 0x1000434c5200000) <<< 64) + 0x5448020100053504) <<< 64) + 0x2000000384020100) <<< 64) + 0x544802010004350) <<< 64) + 0xc201000434c52000) <<< 64) + 0x1802200000038) <<< 64) + 0x220000003840201)
  | 6, 1 => (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((0x4350c20000004 : Nat) <<< 64) + 0x80e200000524c420) <<< 64) + 0x1000534802010000) <<< 64) + 0x2806201000544402) <<< 64) + 0x400004880201000) <<< 64) + 0x48802010000480e) <<< 64) + 0x2010004150420000) <<< 64) + 0x48022000005350) <<< 64) + 0x8201000434402010) <<< 64) + 0x4880201000048) <<< 64) + 0xe20100050012201) <<< 64) + 0x5001220100002) <<< 64) + 0x8402010000480620) <<< 64) + 0x480a2010005) <<< 64) + 0x250c201000018022) <<< 64) + 0x5250c201000) <<< 64) + 0x480620100003806) <<< 64) + 0x2000004350c20000) <<< 64) + 0x5150c2000000388) <<< 64) + 0x201000534402010) <<< 64) + 0x514c0200000534) <<< 64) + 0x4020100003880201) <<< 64) + 0x480620100053) <<< 64) + 0x4402010000380220) <<< 64) + 0x38802010005) <<< 64) + 0x24c4201000028402) <<< 64) + 0x1000524c4201000) <<< 64) + 0x380620000001802) <<< 64) + 0x2000000380a20100) <<< 64) + 0x2840201000314c) <<< 64) + 0x4200000048062000) <<< 64) + 0x53508201000514) <<< 64) + 0xc02000000480e200) <<< 64) + 0x4150420000043) <<< 64) + 0x4802010005350820) <<< 64) + 0x1000038062010000) <<< 64) + 0x480a201000534402) <<< 64) + 0x400004802200000) <<< 64) + 0x535042000000480a) <<< 64) + 0x2010005348020100) <<< 64) + 0x544402010005350) <<< 64) + 0x8201000018802010) <<< 64) + 0x3806201000324) <<< 64) + 0xc820100004806201)
  | 6, 2 => 0x4806200
  | _, _ => 0
def ch2At (s i : Nat) : Nat := fld (CH2 s (i / 128)) 32 (i % 128)
def cidx2H (s h : Nat) : Nat := bsr (ch2At s) h 10 0 (CN2 s)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_01 roots_d5_01 8 s ws hint
  | 1 => checkCutEntry dom_d5_31 roots_d5_31 8 s ws hint
  | 2 => checkCutEntry dom_d4_01_31 roots_d4_01_31 7 s ws hint
  | 3 => checkCutEntry dom_d5_00 roots_d5_00 7 s ws hint
  | 4 => checkCutEntry dom_d5_11 roots_d5_11 7 s ws hint
  | 5 => checkCutEntry dom_d5_40 roots_d5_40 6 s ws hint
  | 6 => checkCutEntry dom_d5_50 roots_d5_50 6 s ws hint
  | _ => false
def autoCut0 (s : Nat) (ws : List Nat) : Bool :=
  checkCutEntry dom_d5_40 roots_d5_40 6 s ws 0 ||
  checkCutEntry dom_d5_01 roots_d5_01 8 s ws 0 ||
  checkCutEntry dom_d5_50 roots_d5_50 6 s ws 0 ||
  checkCutEntry dom_d5_00 roots_d5_00 7 s ws 0 ||
  checkCutEntry dom_d5_11 roots_d5_11 7 s ws 0 ||
  checkCutEntry dom_d4_01_31 roots_d4_01_31 7 s ws 0 ||
  checkCutEntry dom_d5_31 roots_d5_31 8 s ws 0
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i1 := cidx1H s h
  let i2 := cidx2H s h
  (decide (i1 < CN1 s) && (ch1At s i1 == h) && checkCutByIdx s ws (fld (CV1 s (i1 / 128)) 24 (i1 % 128))) ||
  (decide (i2 < CN2 s) && (ch2At s i2 == h) && checkCutByIdx s ws (fld (CV2 s (i2 / 64)) 44 (i2 % 64))) || autoCut0 s ws
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 2654435769 ws) ws

theorem autoCut0_sound {u ys} (h : autoCut0 u ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold autoCut0 at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_31 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_31 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_11 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_00 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_50 _ hk
  rcases h with h | hk
  swap
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_01 _ hk
  exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_40 _ h
theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_63 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_01 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d4_01_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_00 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_40 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_50 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 2654435769 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | ha
  · simp only [Bool.and_eq_true] at h1; exact checkCutByIdx_sound h1.2
  · simp only [Bool.and_eq_true] at h2; exact checkCutByIdx_sound h2.2
  · exact autoCut0_sound ha
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := []
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 2654435769 zs symsG zs (hk 2654435769 zs)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 105 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 41 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 105 → Z 6 i = true := (range_split z6_0 z6_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 128 → Z 7 i = true := (range_split z7_0 z7_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 18 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 18 0 = true)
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
def goal_7 : Nat := ((0xfffffcf0fc008000 : Nat) <<< 64)
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_7_x6 : Nat := ((0xffffffffffffffff : Nat) <<< 64)
def goal_7_x6 : Nat := ((0xfffffcf0fc008000 : Nat) <<< 64)
def roots_7_x6 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def ms7to6 : List (Nat × Nat) := [((((0xffffffffffffffff : Nat) <<< 128) + 0xffffffffffffffff), 64)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_7_x6 : Lower dom_7_x6 roots_7_x6 goal_7_x6 10 :=
  lower_iso ms7to6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem low_7 : Lower dom_7 roots_7 goal_7 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(xs256.getD 6 0 &&& dom_7, (63, 127))] (by decide) (by decide +kernel) low_7_x6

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112718__k11_aux

theorem PEqualNP.Outside.V_meta_112718__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112718__k11_aux.upper, PEqualNP.Outside.V_meta_112718__k11_aux.lower⟩
