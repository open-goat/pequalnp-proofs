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

namespace PEqualNP.Outside.V_meta_100305__k11_aux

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

def dom_1 : Nat := 0x2020202020202020202020202020202
def goal_1 : Nat := 0xffffffffffff0000ff000000ff000000
def roots_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_2 : Nat := 0x22222222222222222222222222222222
def goal_2 : Nat := 0xffffffffffff0000fff0f0f0ff000000
def roots_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_3 : Nat := 0x8888888888888888
def goal_3 : Nat := 0xfff0f0f0ff00f000fff0f0f0ff00f000
def roots_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_4 : Nat := 0x88888888888888888888888888888888
def goal_4 : Nat := 0xfffffffffffffffffff0f0f0ff00f000
def roots_4 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_5 : Nat := 0xaaaaaaaaaaaaaaaa
def goal_5 : Nat := 0xfff0f0f0ff00c000fff0f0f0ff00c000
def roots_5 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_6 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal_6 : Nat := 0xffffffffffffccccfff0f0f0ff00c000
def roots_6 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_7 : Nat := 0x33333333333333333333333333333333
def goal_7 : Nat := 0xfffafafaffaa0000fff0f0f0ff000000
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_8 : Nat := 0xcccccccccccccccccccccccccccccccc
def goal_8 : Nat := 0xfffffffffffffffffff0f0f0ff00a000
def roots_8 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_9 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def goal_9 : Nat := 0xffffffffffffccccff000000ff000000
def roots_9 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_10 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_10 : Nat := 0xffeeeeeeffeeccccff000000ff000000
def roots_10 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_11 : Nat := 0xf0f0f0f000000000f0f0f0f0
def goal_11 : Nat := 0xffeeccccffeeccccff008800ff008800
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_12 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def goal_12 : Nat := 0xffffffffffeeccccffffffffff008800
def roots_12 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_13 : Nat := 0x220022002200220022002200220022
def goal_13 : Nat := 0xffffffffffff0000f0f0f0f000000000
def roots_13 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_14 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def goal_14 : Nat := 0xffffffffffffccccf0f0f0f000000000
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_15 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_15 : Nat := 0xfefefefeeeeeccccf0f0f0f000000000
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_16 : Nat := 0xff000000ff000000ff000000ff00
def goal_16 : Nat := 0xfefefefeccccccccf0f0f0f080808080
def roots_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_17 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal_17 : Nat := 0xfffffefeffffccccfffff0f0ffff8080
def roots_17 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_18 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_18 : Nat := 0xfefefefeccccccccf0f0f0f080008000
def roots_18 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_19 : Nat := 0xffffffff00000000ffffffff
def goal_19 : Nat := 0xffeeccccffeeccccff008000ff008000
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_20 : Nat := 0xffffffffffffffff
def goal_20 : Nat := 0xfff0f0f0ff008000fff0f0f0ff008000
def roots_20 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_21 : Nat := 0x3030303030303030000000000000000
def goal_21 : Nat := 0xffaaaaaaffaa0000ffaaaaaaffaa0000
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_22 : Nat := 0x33333333333333330000000000000000
def goal_22 : Nat := 0xfffafafaffaa0000fffafafaffaa0000
def roots_22 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xffffffffffffffff0000000000000000
def goal_23 : Nat := 0xfffefefeffeeccccfffefefeffeecccc
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_24 : Nat := 0x3030303030303030303030303030303
def goal_24 : Nat := 0xffaaaaaaffaa0000ff000000ff000000
def roots_24 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_25 : Nat := 0x330033003300330033003300330033
def goal_25 : Nat := 0xfafafafaaaaa0000f0f0f0f000000000
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_26 : Nat := 0xcccccccccccccccc
def goal_26 : Nat := 0xfff0f0f0ff00a000fff0f0f0ff00a000
def roots_26 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xa0a0a0a000000000a0a0a0a
def goal_27 : Nat := 0xffffccccffffccccff000000ff000000
def roots_27 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_28 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_28 : Nat := 0xffeeccccffeeccccff000000ff000000
def roots_28 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_29 : Nat := 0xf0f0f0f0f0f0f0f0000000000000000
def goal_29 : Nat := 0xffeeeeeeffeeccccffeeeeeeffeecccc
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0xaa000000aa000000aa000000aa
def goal_30 : Nat := 0xffffffffccccccccf0f0f0f000000000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_31 : Nat := 0xff000000ff000000ff000000ff
def goal_31 : Nat := 0xfefefefeccccccccf0f0f0f000000000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_32 : Nat := 0x330033003300330000000000000000
def goal_32 : Nat := 0xfafafafaaaaa0000fafafafaaaaa0000
def roots_32 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_33 : Nat := 0xff00ff00ff00ff0000000000000000
def goal_33 : Nat := 0xfefefefeeeeeccccfefefefeeeeecccc
def roots_33 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_34 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_34 : Nat := 0xfffefefeffeeccccfff0f0f0ff008000
def roots_34 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_1
def pairsG : List (Nat × Nat) := [(17, 25), (49, 57), (9, 25), (41, 57), (65, 81), (73, 89), (65, 97), (73, 105), (17, 81), (33, 97), (41, 105), (49, 113)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0xfff
def pool6G : List Nat := []
def xsM : List Nat := roots_1.map (· &&& dom_1)
def goalM : Nat := goal_1 &&& dom_1
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x88544f84
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2020202020202020000000000000000020202020000000002020202000000000202000002020000020200000202000002000200020002000200020002000200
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
  | 0, 0 => 0xf000000e0a00000903000004ac
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff000000eca0000093f000004af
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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
theorem rootChecked : span RootG 1 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_1 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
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

theorem low_2 : Lower dom_2 roots_2 goal_2 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x20202020202020202020202020202020, 33, 37)] (by decide +kernel) (by decide +kernel) low_1

def isoMv_3 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_3 : Lower dom_3 roots_3 goal_3 4 :=
  lower_iso isoMv_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_4 : Lower dom_4 roots_4 goal_4 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888888888880000000000000000, 3, 67)] (by decide +kernel) (by decide +kernel) low_3

theorem low_5 : Lower dom_5 roots_5 goal_5 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 13, 15)] (by decide +kernel) (by decide +kernel) low_3

namespace S_6
def pairsG : List (Nat × Nat) := [(13, 15), (65, 67), (69, 71), (73, 75), (77, 79), (11, 15), (33, 37), (35, 39), (41, 45), (43, 47), (49, 53), (51, 55), (7, 15), (17, 25), (19, 27), (21, 29), (23, 31), (49, 57), (51, 59), (9, 25), (11, 27), (13, 29), (41, 57), (43, 59), (65, 81), (69, 85), (73, 89), (77, 93), (5, 37), (7, 39), (13, 45), (21, 53), (23, 55), (65, 97), (69, 101), (73, 105), (77, 109), (3, 67), (7, 71), (11, 75), (17, 81), (19, 83), (21, 85), (23, 87), (33, 97), (35, 99), (41, 105), (43, 107), (49, 113), (51, 115)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_6.map (· &&& dom_6)
def goalM : Nat := goal_6 &&& dom_6
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x35cb7cbb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaa00000000aaaaaaaa00000000aaaa0000aaaa0000aaaa0000aaaa0000aa00aa00aa00aa00aa00aa00aa00aa00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a088888888888888888888888888888888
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
  | 0, 0 => 0x1e0f00001e0003f00000c60fc000030f018007ec000000c0984cf8033900000c55fa2190150002aae120955aa0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffe0f00001e0003f01ff0c60fc000030f018fffec000000c0984cfff33900000c55fa219ff50002aae120955abf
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x57529835cb7c0f2eae
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x21
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 2 0 (CN s)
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
  | 0 => checkCutEntry dom_2 roots_2 5 s ws hint
  | 1 => checkCutEntry dom_4 roots_4 5 s ws hint
  | 2 => checkCutEntry dom_5 roots_5 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 1024)) 2 (i % 1024)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 2048)) 1 (i % 2048))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_6 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_5 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_6 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_6 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_6 == dom_6) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_6 goalM u ys) : RunD dom_6 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_6 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_6 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_6 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_6 roots_6 goal_6 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_6 goal_6 := by
    have h0 : isConstB dom_6 goal_6 = false := by decide +kernel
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

end S_6

theorem low_6 : Lower dom_6 roots_6 goal_6 7 := S_6.noCircuit

theorem low_7 : Lower dom_7 roots_7 goal_7 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 80, 81)] (by decide +kernel) (by decide +kernel) low_2

theorem low_8 : Lower dom_8 roots_8 goal_8 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x88888888888888888888888888888888, 14, 15)] (by decide +kernel) (by decide +kernel) low_4

theorem low_9 : Lower dom_9 roots_9 goal_9 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8080808080808080808080808080808, 65, 67)] (by decide +kernel) (by decide +kernel) low_1

theorem low_10 : Lower dom_10 roots_10 goal_10 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 80, 81)] (by decide +kernel) (by decide +kernel) low_9

namespace S_11
def pairsG : List (Nat × Nat) := [(14, 15), (84, 85), (13, 15), (68, 70), (69, 71), (76, 78), (77, 79), (84, 86), (7, 15), (20, 28), (21, 29), (22, 30), (23, 31), (84, 92), (12, 28), (13, 29), (14, 30), (69, 85), (76, 92), (77, 93), (6, 70), (7, 71), (14, 78), (21, 85), (22, 86), (23, 87)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 13
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x3cc6ceba
  | 3, 0 => 0x83f2d9507d0c5738292a64830d2720e8
  | 4, 0 => 0x9875361179b9e59a746398a05eddd04c5e48121e5c7bb625328d58762fc58838281cfd4c2398022512c5f4f00885e3df0107a60b
  | 5, 0 => 0xee60c3fb6669fe7061a4b82854a4dc964f17698d420369d23c8ffa1834d3540a0885e3df05deeb9b05368d830434d93c02c55c4c
  | 6, 0 => 0x885e3df
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000000000000000000000000000a0a0a0a000000000a0a0a0a000000000e0e0c0c000000000e0e0c0c000000000f000000000000000f000000000000000a0a0a00000000000a0a0a00000000000f0a0000000000000f0a0000000000000a000a00000000000a000a00000000000c0c0c0c000000000c0c0c0c000000000f0f0f0f000000000a0a0a0a000000000f0f0f0f0000000000000000000000000f000f00000000000f000f00000000000f0f0c0c000000000f0f0c0c000000000e0e0a0a000000000e0e0a0a000000000f0f0000000000000f0f0000000000000c0c0c0c0000000008080808000000000f0a0f0a000000000f000f000
  | 0, 1 => 0xc0c0c0c0000000000000000000000000f0a0f0a000000000f0a0f0a000000000505050500000000050505050000000000000000000000000f0f0f0f000000000c0c0000000000000c0c0000000000000f0f0f00000000000f0f0f00000000000f0a0a0a000000000f0a0a0a000000000a0a0808000000000a0a0808000000000f000c00000000000f000c00000000000f000a00000000000f000a00000000000f0c0c0c000000000f0c0c0c000000000e0e0e0e000000000e0e0e0e00000000080808080000000008080808000000000f0f0f0f000000000f0f0000000000000f0f00000000000000000000000000000f0f0f0f000000000f000f000
  | 0, 2 => 0xf0c0f0c000000000f0c0f0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x20403
  | 3, 0, 0 => 0x18830b418828942021c041851034
  | 4, 0, 0 => 0x6142203518839a314620215951880852d46142218518e2025d48182396518e08555460855135148392454220e40f5182148394518238d5
  | 5, 0, 0 => 0x608521d5182385220608538621f618838215a6185382204608620539e61483860916086205389600608520e518214839d620508e19c600814239c518538221b6
  | 6, 0, 0 => 0x608520e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x37dd9650000000002efd57501556aab03f1df050300180003cdfee702aa955402a0150000410001000880440371190103fb9d5502201100038e3efa00002082004fe0ff000c006002aa955403f11d01000000000288944402801400000880440371190102aeb5fe000e20fa004dc06503f13f8303aa9d5403803e8202201100004fc075
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x37dfffd037000f802efff7701556aa80001df050301188003cfffe702afff5702aa9557004dff65000dff45037dfffd03fb9dff0220115503fffefa038e208203ffffff004c206002aa955703fb9dff000dfe00028a9547028ffe0200089545037119fd03feb5ff03fe20fa004dff6503ffffff03ab9dd7038ffe82037011fd02efff77
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 1024) (i / 64 % 16)) 32 (i % 64)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_11 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 7 := S_11.noCircuit

theorem low_12 : Lower dom_12 roots_12 goal_12 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000f0f0f0f000000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_11

def isoMv_13 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_13 : Lower dom_13 roots_13 goal_13 4 :=
  lower_iso isoMv_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_14 : Lower dom_14 roots_14 goal_14 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x880088008800880088008800880088, 65, 67)] (by decide +kernel) (by decide +kernel) low_13

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 80, 81)] (by decide +kernel) (by decide +kernel) low_14

def isoMv_16 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_16 : Lower dom_16 roots_16 goal_16 7 :=
  lower_iso isoMv_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

theorem low_17 : Lower dom_17 roots_17 goal_17 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff000000, 8, 24)] (by decide +kernel) (by decide +kernel) low_16

theorem low_18 : Lower dom_18 roots_18 goal_18 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 7, 15)] (by decide +kernel) (by decide +kernel) low_16

theorem low_19 : Lower dom_19 roots_19 goal_19 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000f0f0f0f0, 11, 15)] (by decide +kernel) (by decide +kernel) low_11

theorem low_20 : Lower dom_20 roots_20 goal_20 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 14, 15)] (by decide +kernel) (by decide +kernel) low_5

def isoMv_21 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xffffffffffffffff0000000000000000ffffffffffffffff, 64), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_21 : Lower dom_21 roots_21 goal_21 4 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_22 : Lower dom_22 roots_22 goal_22 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030300000000000000000, 96, 100)] (by decide +kernel) (by decide +kernel) low_21

theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc0000000000000000, 64, 66)] (by decide +kernel) (by decide +kernel) low_22

theorem low_24 : Lower dom_24 roots_24 goal_24 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020202020202020202, 80, 81)] (by decide +kernel) (by decide +kernel) low_1

theorem low_25 : Lower dom_25 roots_25 goal_25 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 80, 81)] (by decide +kernel) (by decide +kernel) low_13

theorem low_26 : Lower dom_26 roots_26 goal_26 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x8888888888888888, 14, 15)] (by decide +kernel) (by decide +kernel) low_3

def isoMv_27 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem low_27 : Lower dom_27 roots_27 goal_27 4 :=
  lower_iso isoMv_27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_28 : Lower dom_28 roots_28 goal_28 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000a0a0a0a, 80, 81)] (by decide +kernel) (by decide +kernel) low_27

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0000000000000000, 64, 66)] (by decide +kernel) (by decide +kernel) low_21

def isoMv_30 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_30 : Lower dom_30 roots_30 goal_30 4 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_31 : Lower dom_31 roots_31 goal_31 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa000000aa000000aa, 96, 97)] (by decide +kernel) (by decide +kernel) low_30

def isoMv_32 : List (Nat × Nat) := [(0x3333333333333333333333333333333333333333333333333333333333333333, 2), (0xffffffffffffffff0000000000000000ffffffffffffffff, 64), (0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_32 : Lower dom_32 roots_32 goal_32 4 :=
  lower_iso isoMv_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_1

theorem low_33 : Lower dom_33 roots_33 goal_33 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc0000000000000000, 64, 66)] (by decide +kernel) (by decide +kernel) low_32

namespace S_34
def pairsG : List (Nat × Nat) := [(14, 15), (80, 81), (84, 85), (96, 97), (104, 105), (112, 113), (13, 15), (64, 66), (65, 67), (68, 70), (69, 71), (72, 74), (73, 75), (76, 78), (77, 79), (80, 82), (84, 86), (96, 98), (104, 106), (112, 114), (11, 15), (32, 36), (33, 37), (34, 38), (35, 39), (40, 44), (41, 45), (42, 46), (43, 47), (48, 52), (49, 53), (50, 54), (51, 55), (96, 100), (104, 108), (112, 116), (7, 15), (16, 24), (17, 25), (18, 26), (19, 27), (20, 28), (21, 29), (22, 30), (23, 31), (48, 56), (49, 57), (50, 58), (51, 59), (80, 88), (84, 92), (112, 120), (8, 24), (9, 25), (10, 26), (11, 27), (12, 28), (13, 29), (14, 30), (40, 56), (41, 57), (42, 58), (43, 59), (65, 81), (69, 85), (72, 88), (73, 89), (76, 92), (77, 93), (104, 120), (4, 36), (5, 37), (6, 38), (7, 39), (12, 44), (13, 45), (14, 46), (20, 52), (21, 53), (22, 54), (23, 55), (65, 97), (68, 100), (69, 101), (73, 105), (76, 108), (77, 109), (84, 116), (2, 66), (3, 67), (6, 70), (7, 71), (10, 74), (11, 75), (14, 78), (17, 81), (18, 82), (19, 83), (21, 85), (22, 86), (23, 87), (33, 97), (34, 98), (35, 99), (41, 105), (42, 106), (43, 107), (49, 113), (50, 114), (51, 115)]
def r1sG : List Nat := pairsG.map Prod.fst
def r2sG : List Nat := pairsG.map Prod.snd
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := []
def xsM : List Nat := roots_34.map (· &&& dom_34)
def goalM : Nat := goal_34 &&& dom_34
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 7
  | 6 => 43
  | 7 => 232
  | 8 => 242
  | 9 => 23
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x17fee10c
  | 4, 0 => 0x8da831306da7d9ce
  | 5, 0 => 0xa8f45f6d88aa234a56d1e0fe5572fd512ebeb8e20c1ef81a00be88cf
  | 6, 0 => 0xffc0ed8ce9fe5642e90c3f27e6c9c847e4431f5cda524c86d71d5b42cc6e83b4c8fe9ef7c067cfb8beb09457be74452db1c02771b09b4353a76e5436a03cb75c9eac92fe9e36307d9c4d230195e6e68c8c21d11f820d92fe7c8810d376f1a2c36f6fa57e6a3b41996a0438156650b94665f0e2da64ac08cb5a2dd8fd507d74534ca5cd304c64e87740f762423b519c1d37be6c1531a8603622021b0320a25f1219b40086198355c2025458cc
  | 7, 0 => 0x2a52b62929fdf00929118cb728f126a7282f6e7b24e08d7224799cbc243212c923f4142323daaaca2190ddfa2086e9f01fcb2d161ea42c081d6518271cf51ab41c1b4f211be5404a1bd7173a1b68deb61abab82518e3e84518ded13b189dec82184653ba17f2add517bf34b41677a17615bdb96713cb428413a9910b12378f801205557111d5ebdf11a581a2105f2a140fcf84830facef040f8507840eb4685e0e7ab16f0c629d610c110c300bd42d180b26d09a0af0cca80abbcea30a6e173a0a35e04f09380fd4086f3aa9061fa53005d95f52054369d104c0302b04bc783904b72d070401179902729c97012a99ce0127e61400ddacaa00dcbcf700caad78
  | 7, 1 => 0x653b971b639ff5ea60b4ef9f5f827a795f447db95e0501665c126c6e5bc1c96e5bb265c85b5bdba75a25d20559df749a59cbb91358e63e3958d65031577cac46563160945460c2dd540530c0531b31dc51eababc51a9d60351430ff2508cb8124ddd2f934ca5cd304c6cf6924b96cca04b27ccb04a0690e748a7e7ea48471d164607668545c91b5f446036eb42610e8441c7b21c3f5fe3633eee71413ea7d4c23d306db33bfa4fbe3b6da7023b4aeb91385dfb3d37754f5e36b60ac03598049d3535c06534d7daf73491e322332932dc32e0605b3263c0e5322d611f30f6cd0c30ae29402ea2529b2e26603a2dc2dfc42d9052db2d81fb0b2cda109a2b6264c4
  | 7, 2 => 0xbc29eb88b89a4bd5b78720fab739b4d9b5f12616b57a3f1fb5385fb1b3615525b357b0b5b1e156bfb096b845afa095e0ac2c10a9aac1d3c5aa2adcf2a9f4ce58a7d3d57ba7282ffda70a74b3a6e74b44a5b70c88a450281ba17419bfa0d0ad3b9ef5815a9d94ea5e9d1992669cd4ac6199cc3dd1973c8cc792e4f95292bf51af8ff1716e8ec3545f8c8c2e15878efa4786a894a08159c9f080c1609a7e21afe67d6d98b07d4629a07ba631857b694c667b09463f7a1e2ca27933c05978422360774e850774ae3a0a7431651f740683b573cdc437708c04e0705717866da735336be5b1306bd47aa56bb7cb9c6bb74b316af39715698594816615b50d65e36b2e
  | 7, 3 => 0xfa66c5d8fa61d661f8766982f860be5ef7b54b2cf768f29df72cb833f1910b3ef0c94cbfefa6ab3bee28c7bfecb0f16cec34e7f2ebf8487bea43a18ae825346ae7bab1f1e0943642e01c9ac7df62b702debbf3e3debad3e1dd8dea65dcc2863adbef145fdb89aee9db640746d721fc4ad4aeeb49ccfc7b30cb214f4fca8ef69fc945605bc31dbbbfc2b05731c18604b2c0c4d288c08981e5c0666588bc57628b
  | 8, 0 => 0x2dc2dfc42badc3472b7b79682b61d0852a2ee966277001772629e4ba2617efd524ebbc02247054db2337f35b22a83ace224ab55920d44a15209f67771f7b8ed61f233dd11cf51ab41c4f9d401b876f751b7a5e6c19056fde18f6971717beeb92179e9253166637bb1526407d13e03d4013753dcd126580f811f56dd811aa665d1134d98b10cf47f70fccaf800f3fa5900e0eabe20dd52f760dcb36fc0cdb76c20c2eb5470c0f84510bfe0a830a6e173a0a39349c09de22d109d68ccf07c4f17b078c2302072f7f9a069910f8068a022606313f6305dedabf053879fc04b659880335e21d02c61e3b02aad2c5029f3d0301585518011ae94c00e490f200ddf2a3
  | 8, 1 => 0x650d0185639ff5ea63794d07632cf89861ea5a3f61c4ca09611f4c9560de9ed75fe8db155f4e23435dfdfb1f5cf92bd15a3189ca5a181b2458afec955726bd8c57071c3855ca6f1f53064a7250a5f51e4f47666b4f3dc68f4ddd2f934ca88dbe4b68370a4999d4f84982a83a47aa86504747e7a84732c7a147007dc2466ebc0144e8ce4a44bce07c44179fee43007ac441b74a9a41063c8740c7e707404f1c0b3f2081f13ef803273edf9d383e70b6583d4653de3c5a87423bef7fd43ab903833a5d6d8d3958a0f338e1339038b598033674907336650291360eea82360b2631351f28e734fa3e95340a2dc330ef0df92fa4cdee2efa42272ecb0af82de25075
  | 8, 2 => 0xab2c30bbaaaa1b96a87d0737a854886da84abd58a8249728a54897d8a11191f49f0fb9b49d88b8ae9c94d7af9b27299198a02c339856c76d980b978695a5e402936e5d7d92e93b1e92b76c1d90bdf752904481bd8f0439188ed83cbc8836d176873e452386ca8c49869920c384554d6182912c5381825f1680bf2f297f3218677f07cb617eb1fcf27e66cd0b7df89e587cd1c3137c5139427b6994847b34b1e67a915ed178e4da72789c2ad676cb20bd759d19207546e97a74c2d76b748f851c7433b9e773f5bfea739aba4d736600f4707317f86fe72bac6efb5b9c6ddf391b6db13d6a6c3fb0cc6c2af9786bdfc9916a43e06667fd978d670c27f9658d4dec
  | 8, 3 => 0xf50052a3f4d53b27f4062968f0ca0198f0c94cbff023cf4bef602a22ea993629ea6b2033e5439b84e50eb8e6dffc3c88deea97d0de43756add836026dd2676c2dcc9e4dedc73032bd6928258d619b7ccd5785759cd75390ecd3d5fe9cd087d4bcbf8a2e1cb9ed109caf95395caf439b9cacc134fc807aeddc4fea445c4c3a943c23db30dc1c961a3c1a17268bf932072be46a967bd803bb0bd29a123b917cd8fb8d96746b398956eb2f317fab2eae545b288bb04b1c03c6dadac1f9dad3efc7bab623f55ab44df69
  | 9, 0 => 0xd292fa8ecd3d5fe9cd087d4bc56e85b2be137c31b398956eb2f317faa11191f4904481bd7be7163e63e0daa3586cdc5d3f2081f13dd5d1c1343d60ba31caa44b2efa42272eaf124015d5932113753dcd120d0f3e0c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeeeeeeeeeeeeeeeaa00aa00aa00aa00ffccffccffccffccff00ff00ff00ff00ffffccccffffccccffff0000ffff0000aaaaaaaaaaaaaaaa8888888888888888f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eeeeeeeeeeeeeeee0000000000000000ffffffff88888888ffffffff88888888ff00ff00ff00ff00ff00ff00ff00ff00ffffffffff00ff00ffffffffff00ff00ffff0000ffff0000ffff0000ffff0000cccccccccccccccc8888888888888888ffaaffaaffaaffaaff00ff00ff00ff00ffffffff00000000ffffffff00000000fafafafafafafafaf0f0f0f0f0f0f0f0cccccccccccccccc8800880088008800ffaa0000ffaa0000ff000000ff000000
  | 0, 1 => 0xffffffffffff0000ffffffffffff000000ff00ff00ff00ff00ff00ff00ff00ffffffa0a0ffffa0a0ffffa0a0ffffa0a01111111111111111ffffffffffffffff88888888888888888888888888888888ffff8888ffff8888ffff8888ffff8888ffffaaaaffffaaaaffff0000ffff0000ffffffffccccccccffffffff00000000cccccccccccccccc000000000000000000000000ffffffff00000000ffffffffaaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaa0000000000000000ffffffffaa00aa00ffffffffaa00aa00ffffffffccccccccffffffffccccccccccccccccccccccccccccccccccccccccfefefefefefefefef0f0f0f0f0f0f0f0
  | 0, 2 => 0xffffffffffffffffaa00aa00aa00aa000000ffff0000ffff0000ffff0000ffffaaaaaaaaaaaa0000aaaaaaaaaaaa0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffccccffffccccffffccccffffccccffffeeeeffffeeeeffff0000ffff00003333333333333333ffffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee77777777777777777777777777777777aa00aa00aa00aa00aa00aa00aa00aa00ffffffffffffffffccccccccccccccccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ff00f000ff00c000ff00f000ff00c000
  | 0, 3 => 0xffffffffffffcccc0000000000000000ffffe0e0ffffe0e0ffffe0e0ffffe0e0000000003333333300000000ffffffffaaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffffffff5555ffffffffffff5555555555555555555577777777777777775555555555555555aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee8888888888888888aaaaaaaaaaaaaaaa8080808080808080ffffffffffffffffaaaaaaaaaaaaaaaa3333333333333333cccccccccccccccc5555555555555555ffffffffffffffff66666666666666666666666666666666cccccccccccccccc333333333333333333333333333333337777777777777777ff00ff00ff00aa00ff00ff00ff00aa00
  | 0, 4 => 0xffffffffffff0000aaaaaaaaaaaa0000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ff00a000ff00a000ff00a000ff00a000ccffccffccffccff00ff00ff00ff00ff0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3feeeeeeeeeeeeeeeeeeee0000eeee0000f0f0f0f0a000a000f0f0f0f0a000a000afafafafafafafaf0f0f0f0f0f0f0f0f00000f0f00000f0f0000ffff0000ffff555555555555555555555555555555550000000000000000ffffffffffffffff333333333333333333333333333333330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f33333333333333332222222222222222ffffffffffffaaaaffffffff00000000aaaaaaaaaaaaaaaaaaaa8888aaaa8888
  | 0, 5 => 0xcccccccccccccccccccccccc00000000ffffffffffffffffc0c0c0c0c0c0c0c0aaaaa0a0aaaaa0a0aaaa0000aaaa0000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ff00ff00ff00ff00ff00cc00ff00cc00000000000000aaaa000000000000aaaa00005f5f00005f5f00005f5f00005f5fff00cc00ff00cc00ff00cc00ff00cc00ffffffffc0c0c0c0ffffffff0000000000003333000033330000ffff0000ffffffffffffff00ff00ffffffffaa00aa00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffaaaaaaaaffffffff00000000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 0, 6 => 0x5500550055005500ff00ff00ff00ff00faf0faf0faf0faf0aa00aa00aa00aa00ffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaa8080aaaa8080aaaa8080aaaa8080ffffffffeeeeeeeeffffffff00000000ffffffff88008800ffffffff88008800ffffffffffffffffa000a000a000a000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0f0f080808080f0f0f0f0808080803300330033003300ff00ff00ff00ff00ffffffff00000000ffffffffff00ff00aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaadddddddddddddddd5555555555555555eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 0, 7 => 0xffffaaaaffffaaaaffffaaaa00000000fffff0f0ffffc0c0fffff0f0ffffc0c0ffffffffffffccccffff0000ffff0000ffff0000ffff3333ffff0000ffff333300000000000000003333333333333333f0f0f0f0c000c000f0f0f0f0c000c000ffffffff88888888ffffffff00000000aaaa8888aaaa8888aaaa0000aaaa0000ffffffff33003300ffffffff33003300ff00aa00ff00aa00ff00aa00ff00aa00ffffffffcc00cc00ffffffffcc00cc0055555555555555555555ffff5555ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffffccccffffcccc0000000000000000ffffffffffffffffffff0000ffff0000ffffffffffffaaaaffffffffffffaaaa
  | 0, 8 => 0xaaaaaaaaaaaaaaaaa000a000a000a000ffffffffcc00cc00ffffffff00000000eeaaeeaaeeaaeeaacc00cc00cc00cc00eeeeeeeeeeeeaaaaeeeeeeeeeeeeaaaa000000005555555500000000ffffffffffff8888ffff8888ffff0000ffff0000ffffffffccccccccffffffffcccc0000ffffffffffffccccffffffffffffcccccccccccccccc0000cccccccccccc0000ffffccccffffccccffffcccc00000000ffff0000ffff0000ffff0000fffffffff0f0f0f000000000f0f0f0f0f0f0f0f0ffffa0a0ffffa0a0ffff0000ffff0000ffff0000ffff0000ffff3333ffff3333eeeeeeeeeeeecccceeeeeeeeeeeecccceeeeeeeeeeeeeeeecccccccccccccccc
  | 0, 9 => 0xeeeeeeeeeeeeeeeeffffffffffffaaaaffffffffffff0000faaafaaafaaafaaaf000f000f000f0000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccffffaaaaffffaaaaffffaaaaffff0000fffff0f0ffffa0a0fffff0f0ffffa0a0555555555555ffff555555555555ffffffffffffffffffffffffffffffff0000ffffffffffff000000000000000000000000000033ff33ff0000000033ff33ffffffffffffffffff8888888888888888ccccccccccccccccc000c000c000c000ffffffffffffccccffffffffffff0000ffffffffff00ff00ffffffffcc00cc00
  | 0, 10 => 0xfcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eecceecceecceecceecceecceecceeccf0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffffffffffffffff00000000ffffffffaaaaaaaa000000000000000000003333000033330000333300003333f0f0f0f0f0f0f0f00000000000000000fffff0f0fffff0f0ffff0000ffff0000cc00cc00cc00cc00cc00cc00cc00cc00a000a000a000a000a000a000a000a0002222222222222222aaaaaaaaaaaaaaaaffffffffffff0000cccccccccccc0000eeeeeeeeeeee0000eeeeeeeeeeee0000ffffffffffffffff333333333333333333333333333333330000000000000000
  | 0, 11 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00ff00aa00aa00aa00aa00a0a0a0a0a0a0a0a00000000000000000ffffffffaaaaaaaaffffffffaaaaaaaa0000000000000000f0f0f0f0f0f0f0f0ffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffffffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0aaaaaaaa88888888aaaaaaaa88888888ffff3333ffff3333ffff3333ffff33330000000000000000ff00ff00ff00ff005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f00000000000000000000ffff0000ffff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f88888888888888880000000000000000
  | 0, 12 => 0xffccffccffccffcccccccccccccccccc80808080808080808080808080808080ffffffffffffffffffffccccffffccccffff5555ffff5555ffff5555ffff5555cccc8888cccc8888cccc8888cccc8888ff00ff00ff00ff000000000000000000ffffffffff00ff00ffffffff00000000f000f000f000f000f000f000f000f000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a000ff00ff00ff00ffffffffffffffffffdddddddddddddddddddddddddddddddd000000000000ffff000000000000ffffaaaaaaaaaaaaaaaaaaaa0000aaaa0000f000f000f000f0000000000000000000ffffffffffffffff5555555555555555cccccccccccccccccccc0000cccc0000
  | 0, 13 => 0xfffffffffffffffff000f000f000f0000fff0fff0fff0fff0fff0fff0fff0fffcc00cc00cc00cc000000000000000000c000c000c000c000c000c000c000c00033003300330033003300330033003300ffffffff33333333ffffffff33333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x30201004
  | 4, 0, 0 => 0x603020104503020504005
  | 5, 0, 0 => 0x60304020550603081402016060b0a081312603061110080f6030602050804600030b0e0d0c5060b0a0908076
  | 6, 0, 0 => 0x306110a1008267000608222524186080b170c03061f70003060817240c6232203110621207000306080b170c60003080b170d0c6080b0a1b03061f70006030b14051e60308110a0b061d7000306080b1c1b60003080b0a061a603080b061419057060b080317180c700060b08170c1660003080b0a06156
  | 6, 0, 1 => 0x230306080b336000306080b22326000306080b14316230b1106032d3070006030b170c1e6060311082f1402706030b11080a0f70006030b14040560003080b14052e6080b230503062d703080a0b2c062b70006030b0a1b1e603080b060a2a1b7000306080b290c623060b280813127000306080b0a276
  | 6, 0, 2 => 0x80b140503061f7000306080a101b6000306080b173a6000306080b11396000306080b17386000306080b173760003080b0a1b2e60006030b0814016000603113604026000306080b22356000306080b34056
  | 7, 0, 0 => 0x2303082244432e70023060b08281b1670023060b0828030970006030b2322051e7000306080b2322427080b110622230341800060b2223110e1870003080b061123407080b2203061f113f8000306080b17220c723030811220b063e8000306080b141105700060b082223113d700230b080311063c723080b112206033b823060b28082603128
  | 7, 0, 1 => 0x23081103061f22508080b11232203064f80023081103224e2e703080b222506170d82303110b22061d4d8000306080b23170c70006030b2223114c7002306082203114b703080b112223064a8000306222311240e70003082223110d437230611082203264980003080b220a062b70003060811232248703081122230b06478000306080b1146457
  | 7, 0, 2 => 0x23080b11462e167000306080b224505700230322061143587000608220b112357700060b0823110c16723080b03061f113c803080b2223110656803080b2223110d568060b1123220803558000b08222311182e7000306080b17250c700030608110b54147002303080b2806157060b081136031453800230306080b5251700060822231118437
  | 7, 0, 3 => 0x306080b23116170006030b23110e607002308220311212e700000306080b0a1b6080b22062b23035f800030608220b5e177060b1123220403538030811230b06225d8002308220611035c70003081122432e45700030608110a0b2c700030b220611235b7080b11361403061f823080b110306225a8230308110b2206598000306080b2244457
  | 7, 0, 4 => 0x30b22062317587080b11066d23036c82303080b1106226b8060b081122030a6a823060b112208036980006031108220b68723032206110b6758800230608112203667080b2223110d031880023080b22442e1670006030b222311657000306080b2225177060b11222308036480003080b2225170d723060822260311218000306080b1163627
  | 7, 0, 5 => 0x3080b11230622748080b22251703061f8002306030b46441e7000306080b0a111b7080b11030623227382303080b221d112b80306110b2c2314048060b11080313231480003080b2311602e723082203061f115c80003080b2211727170003060822251724723080b110306702d8000306082311604370006030b1123226f70603110822230b6e8
  | 7, 0, 6 => 0x60b081122230379823080b281b03061f8030822231124060d80003060811220a43703080b2311062278803080b23110d2278803080b11220a06718000306080b2225297000306080b23110c700000306080b170c623060b221108037780023030b06224476723030811280b061d8060b220803752317800060b082212235f700080b11222e16457
  | 7, 0, 7 => 0x30b110622764570003080b2223110d70003080b2322052e70b0822031123067d8230b08220311067c80006030b11461e457060b0823110318608000306080b227b177000608110323144e70006030b1136141e7000306080b464445700230611082203497002306220811037a7000306080b25176070003080b11220a2e7000306080b3614447
  | 7, 0, 8 => 0x608222311241870b081122230306858000608112223038470308110b22230683803080b222311068280006030b22441e45723080b0306222d818000306080b1b23807080b11062223037f8230822031106217e80023060b1122086970003060811220a107000306080b462517700080b2223110d187000306080b11170c7080b23110c03061f8
  | 7, 0, 9 => 0x2306030b281b1e70003080b23110d60723080b111b03062d8060b22081123038e806030b232208118d80006030b2225171e723080b03061f118c8230622081103757a800230306080b28277060b08112322038b8080b2223110d031f8000306080b23223170003080b1122238a7080b222306110389823080b22030688878080b2206112303868
  | 7, 0, 10 => 0x30622080b239270b082223110306918080b23116003061f8080b222311030d918000306080b281b457002303110622437670006030b23110c1e70003080b4623110d7002303080b46442e7000306080b44230c7002303061146431e7060b222311080390806030b11082f221480006030b0822230170306080b112322378030611080b23228f8
  | 7, 0, 11 => 0x2308110322064e9880003080b11462e45723080b11030622978000306080b11450c70003080b1136142e7080b112203069695823060b22081103948000306080b11221c70003080b2244230d703080b112223062a80023030b4606115870023060322441e437080b11233603062d8000306080b2314057000306080b2293177000306080b1b14177
  | 7, 0, 12 => 0x3080b2225172e7000306080b112337700030611080b238f700060b08031223607000603112322040270003080b22110d4570003080b22442e457080b23220503061f80003061122431e4570023030b224406587080b11220a03061f80023060b11461e1670b0811232253061f80b08112303220699800060b220811238e70006030b113614047
  | 7, 0, 13 => 0x230306080b464470b0811232203069e8000306080b2280177000b08220311063f70306112322080b9d8000306080b230a1b7000306080b23113a7002306081103229c700000306080b14056000306080b1193147000306080b229b9a70023080b030622817000306080b4423607000306080b11363470006081122034584700030b22061158457
  | 7, 0, 14 => 0x306080b2311a47000306080b220a447080b2223110306a38000306080b114560723080b11220306a2823080b03061f22818000306080b22a1a07000306080b11229f7
  | 8, 0, 0 => 0x2306030b082211ad800002306030b22441e7002303080b1122462e8002306030b11221b1e80023060b08222803128000308112223060bac8000306080b2311220c8060b081122282303ab900060b0811032223aa8002303080b220611a9800230306080b221b4480023060b0846031112803081122230b06a8a790023060b220811a6168002306031108220ba580023030608112246438
  | 8, 0, 1 => 0x306080b2223119b80003080b11222306b280023030608220b11b18000306080b2223119a80006030b11082623148000306080b112223b0800230306080b222844823080b1103061f222d9060b0822231103171892303080b222c06112b900060b082223111716800000306080b114645700230306080b46114480023030622080b11af8002303060811220bae800000306080b1136147
  | 8, 0, 2 => 0x6030b11222308b4800000306080b2244457000306080b11221b458060311082226230ba89002303080b06226d4480023060b220311121e8000306080b2311250c80003081122230ba82e800080b11220306239580023030608110b22b380023060b0822440312800060b08112203ab458000306080b112322148080b1106226d2303ab9000306080b222344a18002306030b1122281e8
  | 8, 0, 3 => 0x306080b2225177000306080b221411178080b1123221403061f90003080b11220645b98230308220b1106b8b79000306080b1122284580006030b112322361e800030608220b11235e80023060b08031122b68080b2206112b2303ab9002303080b220644b58002303082206110b678000306080b232236448000006030b11221e457002306030b2211441e8060b081123220314539
  | 8, 0, 4 => 0x306082223110bbf80006030b11232208be80023030608460b11b88000306081122432345800030608110b2223bd8000306080b22114445800060b081103bc231480003060811220b45bb80003080b1106226d458002303060811280b2c8000306080b11224563800060b0822231103188080b11220306231f959000306080b22231125800060b082203111245800060b0811222303ba8
  | 8, 0, 5 => 0x60b0822111223ab80003080b11230622c382306031108260b222c90003061122080b23c28030608110b2c232214900230306080b1122518000306080b112223c1800230308110b222c2e8000306080b222311178000306080b1123226280003080b222311170d80003080b11222e234580003080b22230611c080000230306080b281b7000306080b1122364580003080b22061123728
  | 8, 0, 6 => 0x230306080b224452800230306080b28111b8002306030b114608268000306080b11462314800230306220b11b81e800002303080b11462e700000306080b23110c70003060822231117248002303060822440bb8800230306080b2211c5800002303060811464370003080b114623067180023080b11220306c48000306080b222511178080b2223112503061f90023060b11082203138
  | 8, 0, 7 => 0x30608220b11b8458000003080b2223110d700002306081103224e7000306080b232214448000306080b22231129800002303080b22442e7002303080b11221b2e800230b082203110688800002303061122431e723080b112203061fc490006030b11222308c68000306080b2223117b80003080b22442306718060b081122142303ab900080b11222e2303ab8080b2223111703061f9
  | 8, 0, 8 => 0x2303081106226d438002303080b062211cb800230b08220311122e8000023030b22061158723080b11224603061f900060b08112322035380006030b11462308ca800060b1122230803c98000306080b1122230a8002303080b1122282e8000306080b462311258002303061146080bc88000306080b231117608002303081106220bc780006030b112322141e8002306030b082226448
  | 8, 0, 9 => 0x23060b08112203098000306080b224423258002303062244080bc88000306080b112346c18000306080b112214458000306080b462311178000003080b11222e457002303080b2211442e8000306080b2211459b823080b2203061f11889000306080b2211459a823080b1103061f22709230308220bb806112b9000306080b221123a08000306080b221b23178002303080b112206cc8
  | 8, 0, 10 => 0x6030b22230811cf8002303060811220bce80006030b222311171e800230306080b2244518000306080b11222345800000306080b2311607000306080b2244231780023060b2208110375800060b082203122317800230306080b1146c580003080b22061123cd8000023060b11221e1670006030b222311251e80006030b22442308ca80003080b112322362e80006030b11082226458
  | 8, 0, 11 => 0x306080b111b2314800000306080b11220a7000306080b221117458000306080b112245628080b112203061f2345900230306080b2246448002306030b221108d180000230306080b11467060b081122462303ab90023060b08221103d082303082206112b0b6790006030b112208ca4580023080b1106226d168000306080b2211254580003061122080bc84580023080b22030611878
  | 8, 0, 12 => 0x3080b112322142e80006030b22081123d38002306031108222643800030608220bb82317800060311221e230ba880023080b114603061f8002306032208110bd280000230306080b2244700230306080b11221b8000308112243230671800000306080b2322057002303080b110646cc823080b2203061f118790006030b110822232f8000306080b1122239380306082322140b11b89
  | 8, 0, 13 => 0x230308110b22062c1d923080b11222803061f9002303061122080bd48000306080b11462345800000306080b112245700230306080b2211448000306080b2322110580023080b224403061f823080b11221b03061f9060b08112303ab226c9000306080b1136231480006030b11232214048000306080b222344a0800080b1122030623968000306080b221123a18000306080b112246458
  | 8, 0, 14 => 0x230306080b1122278000306080b2225231780000230306080b4644700230306080b46111b8000306080b232211808080b1123223603061f9000306080b11232234800080b112203061f45823080b22114403061f9000306080b224423458000023080b11222e167030611232214080bc890003061122080b23d580003080b222311252e8080b11220306231f9690023060822031112218
  | 8, 0, 15 => 0x2306030b220844d180023080b110306222d8
  | 9, 0, 0 => 0x230306080b114670306080b11222345823080b112203061f800230306080b11227230306080b11224680306080b22231117823060b08110322bc82306030b220811a6806030b11222308ca80306080b2223112582303061122080bc882306030b1108222680306080b112322148002303080b11222e70023030608112243703080b11222306718
  | 9, 0, 1 => 0x306080b112322368000306080b1122457230306080b221144823060b08220311128230306080b112228800230306080b22447230306080b11221b8
  | 10, 0, 0 => 0x230306080b11227
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 36
  | 4 => 44
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 256) (i / 16 % 16)) 128 (i % 16)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x500205a0815d2a00000141055400000070070701c3e7ff000041e1478510000381f8081e000000fffe9e0098026000024922a5b0215c0811111111055000000001c4cedffd907041e100001664500000000005a0015800000000000550000003ff22a0102207889f11ffffe00380000070070701c3e7ff000041e14785100003fe070701c3e7ff9e00ffffe78790000381f8081e000000fffe9e0098026000024922a010200408111111110000000000700707a1c3ffff000041e147d5100003fe0000000207809e00fffee00380000001c4cffffdd87041e10000177450000040020000000408000001010000000000000000000000000000000000000
  | 0, 1 => 0x3fff8081e020780fffefffef803e000038ff8f8fe3c1800ffffbe1eb87ae0000381f88c9ea91020ffff9e009c46600003fffffa5ffea7fffffffffffaaff000024922a010200408111111110000000003c9faa81e200408ffff9f11980260000381f80dbe015800fffe9e009d52600003fe0000000207809e00fffee0038000000000000000000000000000000000000001fffffffdf87f61ff00011ffc700002c96aa014200408155515110000000000000005a0015800000000000550000003fe0205008347aa9e00ffffe507800003ffb7f0193207cc9f99ffffe0039000036db7f01930064c19991999000010000001c4cffffdd87041e1000017745
  | 0, 2 => 0x50020fe083fd2ae000e141ffffe000007e07f7e1ffffff000161ff67fd900002db68001400050015541554000000000001408494a91020014100000444000003edfff81f30064cffff9f99980270000381f80dbe015800fffe9e009d52600003fffffffffffffffffffffffffff00003fffff5bdb95f6e1ddd1ddd0554100001b6dd5fefdffbf7eeeeeeeefffff000005002050081452a0000014105040000036db7fff933fe4cf999f999fffbf0000001c4cedffd907041e10000166450000000000fe003f800e000e000fffbe00002db6aa5b4a95d2a1555155505540000000184c019300040018100000000100000000400010000400000000000001
  | 0, 3 => 0x800020000e000e000f803e0000381fccc9fb91060ffff9e009c4670000001fffffffdf87f61ff00011ffc700002db6aa014200508155515550000000003fffd5a5f56a7d5fffefffefaabf00001b6dd5a4fdea3f7eeeeeeeefaaff00002db6aaa54aaa52af555f555faafe000024922a5b0215c08111111110550000000010085b0215800010100000550000002db6aaff4abfd2af555f555ffffe000036db7fff933fe4cf999f999fffbf00003fffffa5ffea7fffffffffffaaff00001b6dd55ad995b660ccc0ccc055410000092480006cc01b3066606660004000001b6dd5fefdffbf7eeeeeeeefffff00000700205008347aa000041e145050
  | 0, 4 => 0x2db680814020500f554f554f803e0000001408494a91020014100000444000000000004008100200000000004040000038ff8f8fe3c1800ffffbe1eb87ae00003fe7b3fe6cfffbffe7effffffffe0000381f805bc0158001ddc1c00055000000000000400810020000000000404000003fe3b35a0037f8fbe1effffeddba000007e07f121fe6fff000161ff619d90000124955a4b56a2d5eaaaeaaafaabf00003fffff01ffc07ff1fff1fff000410000092480fe6cff9b3e666e666ffffe00003fe3b3120026f8fbe1effffe99ba0000092480fe48bf922e444e444ffffe00003fe000da0035f80fe00fffefd53e00002c96aa5b4215c081555151105500
  | 0, 5 => 0x36c0000000006001800199800000000000184cff933f840e181e000fffbf000028168049401100015541400044000000001c4c81f30004041e1000010005000006007070103e64c0000418147811000000002a5a0a9582a0001000105540000007e07736156efdf000061ff63b99000006007000100064c000001810000100003fe0000000207809e00fffee0038000007e07f7e1ffffff000161ff67fd900003fe02070083e7aa9e00ffffe78780000001408ff4abf820e141e000ffffe00003fe0005a0035f809e00fffee553800002db6aaff6effdbbf777f777ffffe00000924805a489592204440444055400000001c08c9ea9102041e1000014444
  | 0, 6 => 0x70070201c2a7ff000041e1428510000050020fc081d52a400001411764400003dbfaadbea95d2affff9f559d56600002da0005a0015d0014001554055000000281688014200000155514000000000003fe0005a0035f809e00fffee553800003fe0200000207889e00ffffe00380000000000fe083f820e000e000ffffe0000001c4c81f30004041e1000010005000000100801020000001010000000000000070070701c3e7ff000041e14785100003fe070001c207ff9e00ffffe007900003fffff5bffd5fff1fff1fff0554100002db6aa014a8052a15551555000400000124955a4b56a2d5eaaaeaaafaabf00002db6aa5b4a95d2a1555155505540
  | 0, 7 => 0x3da000da0015d00fe009f549d5260000381fcc81f300040ffff9e00980270000381f8081e020000fffefe00f803e0000381f80ffecdf833fffe9e009ffe60000092480006cc01b306660666000400000000040001000040000000000000100003fe0000000207809e00fffee00380000281680014000000155414000000000003fe000700c3e7b39e00fffee7878000005002050081452a000001410504000003fe0700010207cc9e00ffffe0039000017e97fa4bfea7ffeaabebfffaaff00002db6805b4015d0015541554055000000000000800000000e0008000980260000381f80ffe03f800fffefe00fffbe00003fffaadbeab5faafffffffffd57e
  | 0, 8 => 0x5a0815820000000000554000003fe0000000207809e00fffee003800000600705a1015e4c000001810550100003fffaa5bca95f2a1ddd1ddd055400000001fffa5ffca07f61ff00011aac70000381f8081e000000fffe9e009802600003ffb000180207809f98fffee003800003fffff81f3207ccfffffffff803f000036db00018000600199819980000000003ec000800000600fe009f98980260000381fff81ffc007fffff9e01980670000001c4c01ffc007001e10000000410000381f80c9e011000fffe9e009c4260000393f8081ecc01b3fffe9e669806600003fffff01d30074c1ddd1ddd00001000036db7f5b9315e4c1999199905501
  | 0, 9 => 0x3fffff01db8076e1ddd1ddd0004100003fff80dbe035f80fffefffefd53e00000000407a1c1d870000000000754100003febf7b6b56efdffebefffffbbbf00003fffff01ffc07ff1fff1fff00041000036db7f01930064c199919990000100003dbf80dbe015d00fffe9f549d5260000381f88c9ea91020ffff9e009c466000012497ffebfffaffeaabeaabfffff00003fff80ffe03ff80fffefffefffbe0000000000800020000e000e000f803e0000001f8fffefdf83361ff00001ffc6000024922aff023fc08f111f111fffbe0000000040001000040000000000000100003fff8081e020780fffefffef803e00003fe07070103e7cc9e00ffffe7839
  | 0, 10 => 0x36db7f619f1867c19991999060410000001c4c49db9106001c1000004441000037db7f519b1476e199919d9050410000001c00ede01900041e000001660400003fe000fe003ff80fe00fffefffbe00000000005a00358008000e000e553800000120007e0cff9b30000606667fd80000000000ec001900040000000166040000381f80ede019000fffe9e009e626000006007000100064c00000181000010000000000400810020000000000404000002db6aa5b4a95d2a1555155505540000036db00818020600f998f998f803e00003fff8001c0007001ddc1ddc000000000092480fe6cff9b3e666e666ffffe0000000000fe003f800e000e000fffbe
  | 0, 11 => 0x184ced93190404181000016605000005002070083e52a00004141478500000000000480011000000000000440000003ff6aa5b4ab5faa9f55ffffe55780000001c4c01ffc007001e100000004100003fffff01ffe07ff9fffffffe007900003fffff81ffc07ffffff9fff98067000000184c01930004001810000000010000381fcc81f300040ffff9e009802700002db22a01020050815111555000000000393f80ffecff9b3fffefe66ffffe0000070070001c007ff000001e10004100003febf7b6b56efdffebefffffbbbf000007e07f001fc07ff000101ff0004100003fe7b3fe6cfffbffe7effffffffe00000000000000000000000000000000
  | 0, 12 => 0x36db7f71933e64c19995999478110000001008010200000010100000000000003edffffff33fe4cffffff99fffbf00003a5fd5a5f56a2d5fffefeaafaabf0000349b2a0182004081999191100000000000000070003e000000040004781000003fe00070003e7809e00fffee78380000000040601c1807000000000060410000001c08c9ea9102041e100001444400003fffff8fffc1fffffffbfffb87ef000036db7fa5b76a6ddfbbbfbbbfaabf000000007f7e1fdf87f0001000107fc100002816805b40158001554140005500000000000060001800000000000060000000124955feb57fad5eaaaeaaafffbf0000301b000180000001998180000000
  | 0, 13 => 0x40fe1c3f870e000e000fffff00003fffbf9fe3e7f8ffffffffff9fbe00000000000000000000000000000000000000004000100004000000000000010000010000700c3e1b3000040604785000003fe480fe6cfffb3fe66fffeffffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffff5a0815d2a15550141fffff000037db7f701c3e7ffffff41e1fffd100003edfff81e03fffffffe9e00fffa600002db6aa5b0215c08111111110557f0000001c4cedffd907041e1ffff1664500003fffff5a001580000000000fffbe00003ff22affffe07889f11ffffe55790000070070701c3e7ffffff41e14785100003fe070fffffe7ffffffffffe78790000381f8081e03fffffffe9e0098026000036db7f01020040811111111fffc100002fb6fa7a1c3ffffffff41e147d7f00003fe000ffffe07809e00fffee003800002dbeeeffffdd87041e1ffff1777f000036db7f00000040811110101fffc1000028168000003fffffffe000000026
  | 0, 1 => 0x3fff80ffffffffffffefffef803e000038ff8f8fe3c18000000be1eb87ae0000381f88c9eabffffffff9f559c4670000000000a5ffea7ffffffffff00041000024922a010200408111111110554100003c9faa81e23ffffffff9f119d56700003dbfaadbe03fffffffe9e009d53e00003ffb7fffffe07809e00fffefffb8000036db7f00000000000000000fff800000001fff00001f87f61ff00011ffc700002c96aa014215d2a155515110556700002db6aa5a0015800000000000553e00003fe020fffff47aa9f55ffffe507900003ffb7fffffe07cc9f99ffffffff9000036db7f01930064c19991999fffc100003fffffffffdd87041e1fffffffff
  | 0, 2 => 0x3ffffffe083fd2af555e141fffff000007e07f7e1fc0000000161ff67fd900002db6805b4a95d2a155415540003e0000001408494a91020014115550444500003edfff81f33ffffffff9f99fffe700003fffffdbe03fffffffe9e00fffbe0000092480fffffffffffffffff0007f00003fffff5bdb95f6e1ddd1dddfffff00001b6dd5fefdffbf7eeeeeeeefaabe000005002050081452a155501410505100003fffffff933fe4cf999f999fffff000036df7fedffd907041e1fffffffc500003ffffffe003f800e000e000fffbe00002db6aa5b4a95d2a155515550557f000000184cedffc00400181ffff166410000000040601c3e7ffffff41e106041
  | 0, 3 => 0x3ffffffe003f800e000e000fffbe0000381fccc9fbbffffffff9fdd9e667000000048000001f87f61ff00010004700002db6aa5b4a95d2a155515550557f00003fffd5ffffffffffffefffefaabe0000124955a4fdea3f7eeeeeeeefaa800000124955a54aaa52af555f555faac100003fffff5b0215c0811111111fffff00002db6aa5b0215800010111110557f00003fffffff4abfd2af555f555fffff0000092480ff933fe4cf999f9990007f0000124955a5ffea7fffffffffffaac100001b6dd55ad995b660ccc0cccfaabe000036db7f006cc01b306660666fff800000092480fefdffbf7eeeeeeee0003e0000070020701c3e7ffffff41e145051
  | 0, 4 => 0x3fff80ff4abfd2af554f554f803e0000001408edffd10200141ffff04445000000000040083e7ffffff01410404100003effff8fe3c18000000be1efffae00003fe7b312003ffbffe7e0000e99be00003fffff5bc015f6e1ddc1c00fffbe0000000000edffd00200141ffff0404100003ff7bb5a0037f8fbe1e0000eddbe000007e033121fc0000000101ff619d90000124955a4b56a2d5eaaaeaaafaa80000000000001ffc07ff1fff1fff000410000092480fe6cff9b3e666e6660003e00003fe3b3120026f8fbe1e0000e99ba0000092480fe48bf922e444e4440003e00003fffaafffffff80fe00fffefd53e00002db6aa5b4215d2a155515110557f
  | 0, 5 => 0x36db7f01930060018001998fff8000003fffffff933f840e181f999fffff0000281688494015d2a15541400044260000001c4cedffd907041e1ffff16645000007007070103e7ffffff418147851000000002a0000000000001000105541000007e077361540000000060aa63b98000006007000103e7ffffff01814784100003ff84cffffe07809e00fffef663800000120007e1fc0000000161ff0005900003fe070fffffe7aaff55ffffe787900003fffffff4abf820e141f555fffff00003ff6aafffff5f809e00fffee553e00002db6aaff6effdbbf777f7770557f00000924805a4895922044404440003e0000001c08edffd907041e1ffff14445
  | 0, 6 => 0x20050201c2a7ffffff41e1428410000051c6cfc081d52a5555e1411765500003dbfaadbeabffffffff9f559d57f00002db6aa5b4a95d00140015540553e0000281688014215d2a155515110446700003ffffffffff5f809e00fffefffbe00003fe020ffffe07889f11ffffe507900003ffffffe083f820e141e141fffff0000001c4c81f31907041e19f99166450000001008edffc00000101ffff044410000010000701c3e7ffffff41e10005100003fe000ffffe07ff9fffffffe007900002db6aa5bffd5fff1fff1fff0557f0000000000014a8052a1555155500041000036db7fa4b56a2d5eaaaeaaafff8000003fffff5b4a95d2a15551555fffff
  | 0, 7 => 0x3dbfaadbeabff80fe009f549d53e0000381fccedfffffffffffffff9e66700003fffffffe03fffffffefe00fffbe0000381f8081e03fffffffe9e00980260000000000006cc01b306660666000000000000040edffc00400181ffff0604100003ff22affffe07809e00fffee553800002c96aa014015d2a155414000552600003fe000fffffe7b3fe66fffee0038000005002050083e7ffffff01410505100003fe070ffffe07cc9f99ffffe78790000124955a4bfea2d5eaabebfffaac100002db6aa5b4a95d2a155415540553e00003edfff80003f800e0008000fffa600003fffffffe03fffffffefe00fffbe00003fffaaffffffffffffffffffd57f
  | 0, 8 => 0x2db6aa5a0815820014101410557f00003fe070ffffe07809e00fffee783800002fb6fa5a1015e4c1999018147d7f00003fffaa5bdb95f6e1ddd1dddfd57f000000095500000a07f61ff00011aac100003c9faa81e03fffffffe9e009d52600003ffb7fffffe07cc9f98fffefffb800003fffffffffffffffffffffffffff000036db0001930064c19981998f800000003edfff81f33ff80fe009f98fffa60000381f8081e03ffffffff9e01980670000000000edffc007001e1ffff000410000381f88c9e03fffffffe9e009c4260000381f8081ecffffffffe9e669802600003fffff5bdb95f6e1ddd1dddfffff00003fffff5b9315e4c19991999fffff
  | 0, 9 => 0x1db8076e1ddd1ddd0004100003fffaaffffffffffffefffefd53e00002db6ea7a1c1d87041e141e10757f00003febf712002efdffebe0000fbbba000036db7f01ffc07ff1fff1ffffffc1000000000001930064c199919990004100003dbfaadbeabfffffffe9f549d53e0000381f88edfffffffffffffff9c467000012497fa4b56a2d5eaabeaabfffc100003fffffffffffffffffefffefffbe00003fff80fe003f800e000e000f803e0000001f8f00001f833606600001878600003fffffff023fc08f111f111fffff000036db7f00100004001810181fffc100003fffffffffffffffffefffefffbe00003fe070fffffe7ccff99ffffe7879
  | 0, 10 => 0x36db7f619f1867c59f959f9fffc10000001c4c49db9106001c11ddd16645000037db7f519b1476e1ddd19d9fffd10000001c4cede01907041e0fe001660400003ffffffffffff80fe00fffefffbe00003ff6aafe00358008000e000e553e00000120007e0cc000000006066000180000001c4cec00190004000e000166040000381fccede03fffffffefe009e626000006007000100064c19990181478410000000000400810020014101410404100000924805b4a95d2a155515550007f00003fff80ff933fe4cf998f998f803e00003fff805bdb95f6e1ddc1ddcf803e00003ffffffe6cff9b3e666e666fffbe0000092480fe003f800e000e0000003e
  | 0, 11 => 0x1c4ced93190404181f99916645000007007070083e52af5554141478510000001408480011000000000000440400003ff6aafffff5faa9f55ffffe557f000000000001ffc007001e11fff0004100003fe000ffffe07ff9fffffffe00790000381f8081fffffffffff9fff98067000000184c01930004001811999166410000381fcc81f33ffffffff9f999e66700002db22a5b4a8050815111555055790000393f80ffecffffffffefe669803e0000000000001c007ff1fff01e10004100003febf7b6b56efdffebeeaaafbbba0000000000001fc0000000101ff0004100003fe7b3fe6cfffbffe7ee666e99be000024922a0000000000000000005500
  | 0, 12 => 0x37db7f71933e64cf9995999fffd10000001008010200000010111110444100003ffffffff33ffffffffff99fffff00003a5fd5a5f57fffffffefeaafaaa60000349b2a01820064c199919119d541000007007070003e000e00040004781000003fe070fffffe780fe00fffee78380000000040601c1807041e141e1060410000001c08c9ea9907041e19f5514445000038ff8f8fffc1fff1fffbfffb87ef000036db7fa5b76a6ddfbbbfbbbfffc1000000007f0000000000001000107fc100002db6aa5b4015d2a155414000553e0000000040600018000400040000600000003ffffffeb57fad5eaaaeaaafffbe000036db7f01800064c19981800fff80
  | 0, 13 => 0x3ffffffe1c3f870e1e1e1e1fffff00003fffbf9fe3e7f8fbe1ebe1ef9fbe00000600700000000000000000047800000000004000100004001810181060410000010000700c3e1b3e66640600001000003fe480fffffffb3fe66fffee003e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 256) (i / 16 % 16)) 128 (i % 16)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 256) (i / 16 % 16)) 128 (i % 16)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 214 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 214 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 214 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 214 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 42
  | 6 => 324
  | 7 => 1392
  | 8 => 841
  | 9 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb02b2c6a4299
  | 5, 0 => 0xf5278fe7bab1e4431fe4023ae037ebda1167cdc459cdace2cbf3dbc26447c0ec57b0a7cb91fbd08d256881c6eb7f3cd67dabfa7a45d3754c0371d7cb67683a6013775c404d5bf6fa5acde05a2dd859ecf45888c2524a874fed374ca5cd4c64e83c2f1a34da8228f12626aa8325123922021b1882520fa79f0c934e095bc0
  | 6, 0 => 0x2dc07d2d878b2d81fb2c43c22beddd2b3f932ac62c2a80e22a009c292fe528f80428f1262883f426cdd7269ac425474024f6c9249fa823226022eb7722573121c30120afa32090b31f940a1ef6f81e60ae1deb3d1d34fa1d02531c3dc91b9e061b9b781b1cd71a8f96194c2618b30b18734b17bf34177e4f17740416fd7216e73d15cca515618b149b29141e5913499112e90011892310c2741044d60facef0f6c0a0e8f220e75c10df4170d230e0c50b00c131f0b0bf20aff420a686d0a28dc09cc5c088cb2086f3a08393707c4f107787306abf2052d5f0511230430cd04082e04011703c03203b5a1036e3e023b320204d4012a99010f6b00ddac003d1c
  | 6, 1 => 0x61e61860591e6016285fac655f54445f16615efbe95e873f5df0ec5c86fa5b3e2b58e63e58a55957f987571d59569c445554cd54806054568b528eaf524bde52451552188d50e254501d6e5003eb4f96364f387b4ddd2f4c96d94c80c44c69974c49014aaf4c49485d485bae47c92c46b77045be1e45249344ee8544a9d344181742cd8c42bdcc42a54c423aca4131ce41308a406cd43fcfe43d52483c5a873bbdec3b78c23b4aeb3b1b5e3b0a063adae939bbe838afa6379d5236ccef36b60a34f4db343c0234226233679932a63d3268993263c0323643321e9b311a543042c830342b2f3c162f24762ea3022e5d8f2e4d182e3b232e26602df16e2dc2df
  | 6, 2 => 0xa1f739a159a09d596e9bb80a9b9e699b54d296daa996b98c956f339526a79427319348aa92dc8a9287019218c991af0691ad969052878f75a58f04398e37f78daf338cc1bc8c1a378c05c08b8afc8a7ed18a7aa58a63de89eaf189227e88063187e983870f05859abe85713285356983c9ce81fa578051897f8a537df4527c5f897c40f57bd3d37b09467ae7d979097478a5d07893027719a9764a1d760981743165736600733a0172b6d9729215724227721bb370c73070728b6f94036f5e136f27e36e44f76e37406c65de6bb7cb68bb2467088f666e4a6615b565d4d065afee653ce5650f8a64f44963f0e463e0da63dbc6639ff563794d636bd4626f57
  | 6, 3 => 0xfdb307fc3a30fa66c5f69a22f3bf5ef39c8cee32dbee2679ede7e3ece770ecb0f1ec700cebf848e7bab1e12dbae103cbe0849bdf62b7dd6b34dd079ad994ffd88589d8251cd721fcd6e117d644a2d58c95d54e3bd53b18d2e57bd207c3d1d65ed0ae40cbdae9c9b5dfc6c1c8c61354c4112cc2fa59c2ad6cc25febc1694ac0c0c8c016f7ba4e67b91675b80cfbb7475ab5cd6fb5bd0ab5a47bb47076b3d50eb288e9b288bbb25f91b1e843b0cdb8af5c86ae3378ad0578aaaa1ba9e9f8a9e6eda9b3e9a85812a7b995a74a41a73817
  | 7, 0 => 0x8cc8e08cb3f089092088b800871c00860bc0852be08444f07db9707da0a07c4f107c21e07b7d607b11a0798af078c230778730773ee074f61074b3c07488f073240072f7f0728be071cab06b88d0693d806702c06624b0651720650a4060a6a06070005deda0568300542e9053f90053d9705387905360e05348604dcbd04db5c04d92604ad26046f64046d3b0447c4043f7204285a03e71a03b84803952b0394b2038220037daf036fd903434d0340fd0335e202ed9a02d6b502bd3002b379023a7802073801e8bc019e32019c70019c3c019af801961a0192160190ee0183c40177c501775301203c00e49000e34d00e34500e16f00c50700b66d003c37
  | 7, 1 => 0x120d0f11fbae11f9d611f51111a74f11979111645b113fbf1134d91129871102ae108ca0107ed0107485105f6d105e05104188102c720ff23b0fed180feb030fe0d60fd4450fd07c0fbc8e0f5d9a0f4f8a0f3fa50f3ad10ecb550ebf390e929d0e60920e2e280e2a780e150f0e0eab0dd52f0db7360dadfa0d944a0d7c720d76cd0d69f80d673d0d32680d1dbe0d0af00cdaa00cd6f40cbb5c0cb70d0c76580c51f00c4a500c384e0c37c60be4c40b69940b35a20b28880af2460ad4ee0a7c280a79ce0a6b560a4c410a47740a44500a38ea0a332f0a27b20a16060a12410a00ae09d68c09cc2909a383097613093cb8092d44091f3509166108f0d508e301
  | 7, 2 => 0x1bbb311bb7931bb05d1ba2971b8c8c1b74391b6e671b5d3b1b433b1b2b771aeb771aea651ae68e1aa0441a97791a8d721a887d1a6aa21a6a841a3f091a197219fef519d93719874f1973f31971a9196769195c3b19352019299f18f69718ab67188cc118734b182ed017a574179a2e176ee7176aef1767ed1763e11733f516e0cd16cd17167d201660301614d2160d5d15d59315c9f815af781594ae15792e156e05153dc715116314d42d14d25414bc4c148283146fce145fb41435401416661401f213e54d13d1be139f6e139349137d1513753d136267133bec1334591314ed130db0130cb912ca1712b4f9129895128be4124b441244ba12373f120f5f
  | 7, 3 => 0x2459c224521423f06523e0f523c8f723acc1238a1d2342d523407f23141b22ff3222fa6422d1c122b23022ae5e22a83a22858b224ee12237fc223513221d02220ac521df2221b3fd219aae219235217e4c21765a213ada21307e21164520f1d820e89220e76f20d53b20d44a20a8362073db203932202e1a20166f2014f61fee751fdda51fbed61f951b1f233d1f21171f17761ee5721eb0641ea48d1e86af1e6e511e4ad61e44be1e39b51e37bb1e30041e1f221da5821d99661d923c1d70ff1d5e1e1d3b981d35bc1d2a2f1d24d41ccdd31cc06e1cbc461c5eb61c47f21c47671c429a1c3bf91c37f01c2cf91c28241c18ab1c084f1bf2ba1bed601bc6f9
  | 7, 4 => 0x2e6e2d2e39dd2e1c932e0eca2df7d72df66b2de2502db3432da1c62d80602d2ec22d253f2ca6342c72092c5b0a2c2fdf2c22cb2c06cf2c06412bf8402bdcb12bcc5f2bb7942badc32ba14e2b821c2b73922b6cde2b5d4f2afa622ae32c2a66d32a4e7d2a43832a3b702a283f2a23fc29e34829befb29bd3729bb56299e97298a64292031291cd628e73428caec28a9852842b8281ef727f67f27d22627b98f2779a42774be27475627464427458d2744e92743272733a626dc0726db3026d3da26c75326bde4267d42265d762647312618872617ef26041925eeee2584a9256c2525666825081225027f24fd9b24fabd24ee0a24ebbc24deaa24ab8124a7b2
  | 7, 5 => 0x3870083855103833a83820e937edce37b0423792db377ded375cae3741a5373c4337311b36ccb036c21e367490364f5636296b360eea3606fe35eafc35eaaf35c57f35c09235a75c359d2d3585e8355bae353ad835272e34e55734d424348f56345951343d60343bb734317334289834204e34152133f2de33d5d33374bc336b0332ecc432e62832870d328181322213320b0a31f61c31caa431bef23191b93189bf315541312f1c31189730ef0d30ddb430cf8530cee530bda630b97630b37b307eff3079873076a330642b3056d530458e3009dd2fd8982fd7172fa6732f95c72f85552f847a2f2da12f2ce42efa422ebe6d2eb95d2eaf122ea0962e92b4
  | 7, 6 => 0x4279bd426931421dfd4215ce42127142124b41eeec4140084129dd410bf541063c4102d540d78a40c7e74063a74062af40571a4016ac3ff49d3f96dc3f564e3f403a3f20813f172a3f12083ef8033eeeb83edf9d3edbe43eb8f43e90513e8e343e89ab3e7f683e77193e50753e466f3e32da3e2e273dd5d13da1923d94ed3d6e443d5b383d57933d52633d46533d429f3d2e783d056f3ce5703cdcc83c93693c8f9d3c5a873c23d03c1a0e3c0e9d3c0b483bf0393ba8313ba81c3b9faa3b91893b8dc93b8cea3b79483b18f13b15743ab9033aa9bc3a96ed3a781e3a5d6d3a22ff39d97839cee33996f83992463958a03939913935cf3928b0390fc938bda5
  | 7, 7 => 0x4e79174e67ce4e5e874e476f4e39964e26094e1f3a4df5224daddf4d5af84d15044cfa804cafc44ca88d4c67a94bccc14bb40c4b61c14b3e5e4b00cf4af14f4ad9d74a75a24a696b4a585c4a3e294a369c4a08d149d9824999d44982a84969bd494cff48f12848eba948d1af48cf2148818f4868e0483fcf4830034825a2481f36481a1e4818b348011247f4f94757244732c746f62e46f58046f1e246d72f46b55846979f4693f4466ebc465f834647cc462aea462236461e9e46127346098845eb7645882545189044fd6244effc44c53b44bce044b9ae4480fe4430c543e9c343c6c943bb70437cc843750b4348a0433f304328eb42cb4942b626428bfe
  | 7, 8 => 0x5cf92b5cee025caf015c9ed45c815b5c62e65c3f705c04ec5bed4b5b33765b309a5afddd5af6665aa20e5a3e7e5a2d685a26865a1da05a091059e7a059d27059c51259529c5932f85921af59152759006c587f42586cdc583bc2582bf758054e57fd2b57c64b57817857803f57546056fdfd56d67e56d12156be1556bc1456b584567a7a566cd15611b355ca6f55a403557f3c556012553e1c551d7c55068c54da4f54bad354b8fa54a61a548bf054757e545bbe53e78f53cdd353251252ed1952d7e4528e2c51fbe651cf5d51b693512a4351163c50e96450ac2b507b255016534fc2234f97924f6a6f4f4b224f3dc64f13444ec4234ea5a84e924c4e8cd4
  | 7, 9 => 0x6b04936af2906aca886a91316a8d9c6a872f6a43e06a3e876a22f46a02fb6982d869529c6937a968c2aa68be2e68bb2468a504687be4684aab683ff1683716682b0667fd9767fd2667f20267cc1867c39e67675966faa866bf576687a2664cd46646ec664029663a4866028f65f1d365e6b265ae756506b464e7d464e166647d7363e67d63e0da639fe963623363204262bdb06298e362704b62663e62330b621d1e6217cf6206956200f161ea5a61cd0f61c4ca61c48361bb4461a975617ece61501861221f611f1b608ef86088436036b05fbea15f89065f57465f16295e28975e26dd5dfd775d93135d840b5d81b65d6cbc5d5d465d5c4e5d3a815d0f99
  | 7, 10 => 0x7c1f3c7c01d87be7167be41a7bc37f7b95117b917a7b69947b0ad47add677aa9267a7fb77a40d679e284795c3978aeb37893e5788e2d7810d777cba177847a776a137767417740e476fb3876687675d85c75cbae75c38375a90a7578537546e974c2d774bcbd749933748f857481f27465bd740afc73f99c73f5bf73cb8673b36473b2ac737a6073587872e8a97256267168e6712f0d711e89711aac70ec947095757090a6706e717063c57054866fea426fe72b6fdcb96fbfd16f72666f559b6efbd26ecffa6e43f46e295e6ddf396db13d6daf1d6d31fe6d22d96cfbf06cf2896cc48d6c6fb56c2ed86c21c36c20fa6c14826bbbfd6b64cc6b62e76b23df
  | 7, 11 => 0x8d0db88ce8758cbb298ca10e8c9fa18c32a58bc3b88ba1038b9b408b6c3c8b2b488b22538aed078ac7318aa6c88a62a38a5c8e8a54bc8a54988a49f689f22b897525893611892e5e89296c888862883ddc8836d1882ae8882a79880fa987f581878bfb873e4587171d86fd60869920868e908605ee85e9c285e5bf85e0c185c11085ab8784e28d84c97084789284434e83e41c83dbeb839e6b839ba883863d8323c882fd6482fa0082dfeb82bdd082ab8482914482883682649a81cfd0817ab0815cce80e75280b06280728480375b800ae47f7db27f5e847f107a7f07cb7eeaca7e9f577e439c7da2227d9f1e7d9be57d56f27d533f7cd51d7c93037c6e99
  | 7, 12 => 0x9e3da59e2b759de8329de14a9dbd2a9d88b89d2ad09cef6c9c93b09c74ff9c2db89c099f9bd5d39b83679b7ba59b5a0c9b3a4d9b32139b14989a8e659a89619a802e9a552c9a489f9a204a9a161299563c98d49b98cdea988a94984f17981f3197ef8097e9da97e1bd979656974c6296ea8296a8f295beaa956f99956f33955e94952eb495201e95076394efac94d93494a2f294800c94697b94374093a80193a5fb936e5d93444093153c92e93b92998f928978927c8092470a91db7691bb599113a29106d790eab490ea6d90e7e890448190039d8fe6c58f94938f508a8f3c628f098d8f04398e7d468e4f378dcd518dc8628d7f6e8d7d2b8d28c48d23e3
  | 7, 13 => 0xb42eb2b41747b39895b2f317b2b233b288bbb261a3b22719b2099db1ed20b1c210b1b946b18399b169dfb12fe9b10d21b10c28b0ac74b0a0c9b042edb03f6daffd36afb813af6adaaf62b7af49efaee0e0aecaf4add229ad3efcac52b2ab623fab5143ab2c30aaf72daaaa1baa2a5aaa1797aa0d7da9d6b2a890d6a83f20a831a3a80fd1a7e266a7c1c2a7510ea74ba7a73066a714bca6eb09a6b6ffa641cda5b903a5a52ea58229a57815a55fc9a54897a497e8a472b1a4389aa3f29ba3bbe8a39b58a39057a35392a3188ea28874a27806a23d4fa20faba1a158a19eeba13bc2a111919fe6359fc9a89faac79f94939f361d9f15fc9efd919e42c29e3dbc
  | 7, 14 => 0xcb4268cb0bf4cad860cacc13caada8ca4ff8ca3cf2c9d271c86e82c807aec7e73ec78854c70839c69f80c59281c578bfc56e85c52da0c50d76c4a68ec431bbc42dffc419c5c39ac4c365dac364b6c3246cc2f460c2de59c2b74ac2783ec267a0c25e52c23db3c1ed07c1bbb8c182eec143bdc0db5bc0d1d8c09935c072cec05a50c02da0c01287bfca85bf9320bf523bbf203bbf1f41bed3bebeaa9bbe137cbdf9f4bdd297bd8814bd803bbd3f56bd31b7bcbe5abca76cbc8f4fbc3cbebc27e4bb9f9ebb67e0bb0019b9fcd1b98ec9b91a33b8ebc0b885e4b838f7b7f511b7ec1bb79dc9b7285fb704d2b66da0b631f2b5cf00b5c72fb5aef6b48d29b4739f
  | 7, 15 => 0xec72e5ebb09dea6b20ea4cbde9aeb5e936dae7dad2e7a244e7261be6c9ade64edce5fa03e4b65fe4a2a8e38114e34183e33400e30498e2b6c9e21820e1d3bbe1cf5ae1b3d2e08d0ae04ec8e04c71e04034df995cdf9255df4b49deec62de1f7dddc3a7ddac19dd5742dd4e61dd3cb7dce599dc8da3dc7303dc2ff8db70f1dac656da08dbd97a93d95c7fd8bd2fd7b734d71f66d70dc2d627b3d61ae3d5f7c8d5e9e0d5d8dad5cd7ad4f3acd45cf6d430d6d2de58d2ae89d29329d292fad27d55d25215d20f6fd10f65cf6777cf1a7fce48aece279ace143bcd98a2cd6790cd5a1fcd3d5fcd087dccc798cc7fd6cc7b23cbf8a2cbd28acb933acb5b16cb5424
  | 7, 16 => 0xffa420fddb70fdb659fd7192fc5978fc120efa9e8afa0a1ff9bc58f93d1af91da9f8d29ef89117f87045f85d12f82bdbf71c01f5bbe5f56ae2f4a959f42589f40629f3e928f3b5d1f11ca2f0ca01f0891cefbe64efb972ef602aeecbb8ecc3b0
  | 8, 0 => 0xf0eb80ebf390e703a0e65390e55960e44050e42520e32570e1e050df7220dceb20d9ea40d25b90d0bb30d0a4b0cf0790cb7f90c773f0c51f00c425c0c11630be3b00bbf9b0ba5420b66860b2d4d0b2be70b06090afc830af4c60ade4b0ac4c70ab35a0a944c0a7c280a7b810a79ce0a61940a39e90a311e0a1fa609eeb909e36e09ba0409b19a099b0c08f35a08ef3908a409085b850833f008105508013f07eacc074f61071ea40711a006c2fb06b05b067efe0642e705d2730576d50542e904dcbd04abe704a8650487c3044a3904497403b7b6038f5d034b3a02e8410275b601dbcf01db8501b0f801905501625800d50700cfb30085bd0028e6002744
  | 8, 1 => 0x1f1ecd1e68921e17701dedaf1de8111d8ec81d6cc11d49251d2ad11d1de21d07571cca141cb6201c9acd1c429a1c1aba1bfa5e1bf02e1b75551b427a1b2c931b23c11aea0a1ad4e01a691419e9d519d93719cec219adf71935d719271a19157918d24918c9b71881c518734b18104817c72617ba4117a4d8170559168f191657bc15ecdf15d59315b7fc1547851480c314722314711513d5d613b9b213b6b713ab5a13857113741c1364b3133f3a13172b12afea12859e127e08127723122bf3120d0f120a6c1203cd12034b1201c511f96011f2fc11ccda11a74f118e5e113f091133701112b410ea4410b715102bab1006730fd78a0fc3b10f87b70f7d08
  | 8, 2 => 0x30f8a73044a82f7ff22f269d2ee4802eaf122e96282e81612e4d592ddbe42ddbce2dbc722d89ca2d504e2d32152cc59c2c82af2c54b42c1fd22be7c42b76062b6eda2b65552b4e1f2b3df02b29752adb032ad9f82ab8dc2a92cb2a8bda2a43832a39162a134a29f93829f28929c14629bd37299e1828c962282b34281f5428142328129327ca2f27b71d27808227780a2768b4273b1e271d8426c574267cf72656a6263c192629042603f225f54525ebc9256c842517b525050b2485da245f8e24582c240628240434240101238643233b13232c4b229d6322800a222e0621a537219f2a2152b3214de5213ada20e76f20d53b1ff5d51fa1271f8b131f598d
  | 8, 3 => 0x43186642f3fa4273a142535942393a4210a941e739416b8341270540fbaa40c7ab40c606405751404bf1403509402b003ff68f3fd8e43f6bf13f5b223eeef43ee9463eaffd3ea9d63e95da3e89d53e74f33e56a33e25d63dd5d13d98803d6e443d48c33d421e3d2f193d2a013d01463c82ca3c266c3bba9d3ba34c3b8d1b3b029b3aea5b3ac2403aaac23a93fd3a74c339ef3d38fc4838d28f38bbdb38b9dc388fdf3856a637de7337b4ec378ef4378e46377c8036dd7636dafc36c21e36b8da36703f364444357e1d3553e834ea4634ac1e3460ee343d603420a533ac833384f632f7a63261d3326090321af531df7331ce1f31caa431aa4f31a691316461
  | 8, 4 => 0x58b6435895d9586cdc581c4e57897d56d4b956cab35677e956464055e31d55dc0d556216554859550f7254faa4547a3854552753dfbb53a13853417453294e52f4ce52c74351e8ca51b2885169f3511cac50f88b50db4e50bb6450a9084fd8604fb6564f39ed4f23b34f1cdf4efbd64ef8d94ec8594dd2084d7bc64d38e24d1f0d4d0f984c976b4be66a4be5c74bb2904b8bd04b86e44b7de24ac2b94a3e1249d0df49b3ae497edb495d04493fdd48dac7489a6048812848262b481b4447f14947aeab47192046b54d46ae7946ab6f466349465f83460f7345af40457596454ab3451dcd45189044a84444a1f9449b0c43ff7043fc7b43d5594387ae4328eb
  | 8, 5 => 0x6d24b26d1cf26ce1db6cb8406c259e6c17de6ba0666b84296b5baa6b54d76a629c6a397869a5c569a020698745691c35691b866905f168fc36687be4686b7966d0946633c465f31665a3f9653f8365042a64e7d064d81e6486d2640b0b64092e63e43b63e0da639c5e6325c562877b627f6d625623623d5961aab76197dc6184736169eb615827610539607c146065e95fe4925fdeb15fc8c05f758b5f266a5f00705ec4e55e8c5a5e85125e46c35e2e4b5e11e05d3e275d3c4e5cf11f5ce76c5ccd195ccc075c4f4d5c24bd5ba13c5b89965b5de95b2f265b12b95b104e5adb6b5ac7d15a659f5a45f759f2f159bbd959abfa598c0c5974a359287c58d4d8
  | 8, 6 => 0x84e1b484d08384762583a79e83798582b498826bd28245fc82275d81bb008137be80f86780dce180a51c8059a27f2f867efd357e439c7e0c7f7dc14f7d7af27d64fb7d0fb17cece07ccc517cb2bb7c9ce07be7167be2247bcd987bad417b95117b57067b4f817b1a9f7ae03e7a741d7a72d579eac479d4c5796de278016177fa70776140775fe276f52076a10276994876104275f420759fc8759d1f756a517551ef7530fe7502e874ece874e5cf74558874134973f50973f2d57380a7731cf7728c92725b977168e67135a9712ede71048370c409707704702e637021137008346ffad16fe3346fdeeb6f8c926e9f6f6e99fa6e6a8c6da7df6d70216d628e
  | 8, 7 => 0xa1482ca12276a10fe7a0ae2da07cc4a066b8a0468ea02117a01ea3a01b889fe9c09fdffd9ef48d9ea3999e3da59e37d69dac629d74f39d61329d5b8c9d128b9c1f299af4a69af2469ad2c799ff83998d2299800499538099532398f5a3984fc99821e497d6b497d4c3971b7896d074967b3d95beaa94f4e1942e69942acd939b4d93584f93401992e0a5927494925af4923b28913ca090f4bf90e1f99087ed903cbd8fc2308fb6998e5e098e32bf8e11978e00998dc6678d7cea8cf9d98cb9df8c723b8c545b8bfd458bf9ac8a96318a5b208a4aab8a31c089836a892ce388e1b388b2f487e97087d44a87ccc0875efc8685518679d885d45b85c35f85573e
  | 8, 8 => 0xc2f82fc2d407c26c49c21a02c2104fc1fb12c1947fc1875fc077cac01f31c003a5bfb875bf203bbe137cbddcf8bdadf2bd6992bd1587bccd30bca76cbc8200bc6e87bc61b3ba48f9ba094eb9fa87b980dbb8c5c9b88e09b8585eb78431b6b871b681eeb5f3d3b54ee1b54163b4d74db4c193b42bc7b36f1eb29f7db1db0ab08cf8b03594afc973afb0ccaf3f84af262caf1936add2a1adc630ac8570ac508dac4675ac0707abb741aba72fab7cdbab618aaa2ddfaa1797a9e30ea9cd65a9c29ea997dea9950ca91674a85197a84824a80ac0a7f8b9a79c51a77f19a641cda6132ca5b79aa5a9d7a5743ea4b696a47ea1a3a5a0a39e54a39057a22ad9a1f939
  | 8, 9 => 0xfef6a1fb4433fa747cf9c879f96c24f765a5f7114ff55cebf4ea3ef3b5d1f3a2eef2721af11ca2efca8aef5bd6eeb4e5ed32a3ea7723e97640e914d6e90b13e78458e65681e5a8a3e47b83e3db12e08291dfdc66df995cdf6327df56bfdf2d5dde8ea5de6e8cddacaddd74c1dd4e61dd0c64dcdb46dcc134daff2ddafe6bdad267d980a4d8a058d64c5ed5c7b3d4ac5ad4255ed2ef61d292fad0cad5d05c51d051e1d029e5d01121ce3259ce1a08cc8c98cc33c0cc0d02cbb2c8cb4ccccb016ccaada8caa74fc88e04c7e3dec749d4c71efcc6c9e3c67eb3c5d0c1c5abd2c576efc56e85
  | 9, 0 => 0xf4ea3ec2f82faa17977b95115c4f4d4328eb3d421e36c21e2a92cb19d93712859e11f2fc0ebf390542e9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1037306d
  | 5, 0 => 0x28108000a0434086810d0210018003000d001320520030006001aa0434085836800ca042004e810d0210026004c0075021a04240a68108012a0434084005c030000140860183060a04300c6810d021
  | 6, 0 => 0x18000d8330013000400068108003001800040088009000e002c000800900060040000000320520004008800100200032810800c000000140088001001800040000001000600069303060000e40a4005000b2052002a018000100034084000b060000200040060002000200040073066002c0024000000a0006002c0090004000300c0006502100260030002800b00154d9a0301029a04345800008010001840a4004d021a4c0000800940300000000c0054060000240a400080030016002c00790292052000400630600002002c0035021a4c0001681080020007018000100000000000400b0003a0420030005800b0006004c0058001000140840015021
  | 6, 1 => 0x260034000000000020028006000220520000000800aa04340840029029000200468b0000aa042002e894516000190180009800a00154084008d021a042002c006800a00000008006001200260024000800200260032810800900060048005000c0016003c005800180c14084008800200040004000c0302052000400480020026006800180020018002c006001300260024006001200054084814800e002600040000002000340868108005002700c000c8012000000240008000a4c000440060011000000408148013001840a4009b060000a0004000d02100020048814801300120008003c060002d4086810800180c101800013166002000000065021
  | 6, 2 => 0xa04240a4000d021001b00c0000000c00120024001000900000000006000a001a00080008013001e00000014060002600040048001001b4084006000100220030009800ba042003281080130002001681080112053408400d3166a042004c8148002
  | 7, 0 => 0xae281300010000002000080090012169000080020002000800300010000000400100040013449c001000c0016004689400020000001e9b200040026002400700120000000c0008016000e00000060008000800180028004000800300040002000200040010001204e0014009800300140000001000b002400080010000000400000060002002806980068001002484a00d2000a0004000000000050006004a112000c000200300020001000080a0000a027624e00000060010000200180020001001000040008001000000440000002054c0000004800a0004004c0008008000000000008005001a000000180090010000c00301a4a4480000001d128
  | 7, 1 => 0x26000400202a6000e001509400040006409c001000900020048004000900260044001000100040010001800900020030001800100020000002000500020018001800060c0c49d893d42400000001014000900000a9c83c0002002c00040030014000a000601400170010002c002c3660000002805a80030028000000300060022004c00000030002000000500060018000c2538002001800098138002a04800000540000000000000048004000000180040003000400000015127074800081d2000a001800140020002000000000014028000084a29b20006002400080058001000a000c0010002000b44a00008001000c00040020002000800280028003
  | 7, 2 => 0x4001c00140670002000000481a600280000004800100000028000000400000014008000707500014000000a000600100028012036b0180254000f000b409c0060002002200080028009000000042530007000400080008002035000282d24031000545900d40000014e00200010000001800068330004205016900008002002c00040018007000a00080028002000400000010013a2cc0014009800320d0002c0098003624e001400600000000c49c00b000a00000006a3400020006000800205a6000a00080008003000016900010007a2500e900028004001c0000001000b0006002a893800500240000002800300040008000800b0010004c0010008
  | 7, 3 => 0x204e000c0018000000a001000300a6001800280018011000c0008001000200000012893800c0026002400180010000002800100070000000c00480030000000c0018006000200000008009000800080030004624e002400242640006001400100000000c5e00048001000200000090008000000100068004a04e001c0038001000800040048000034950a000580090014000000400040770000c0010006a448002400c8009000c0008001d12842510dd400180060004005c83443660004000501400000007409c004800ca04c001400b0002034c00080048012000640a00060010a4c0005c00b800082ce16a000080050010000c001416760500000000c035
  | 7, 4 => 0xb480028002000b00180068000b06000060030001c060034e000400080030000000c00400050000000400180110002004c2d40000002e0000052000000034d9000005a6002600200050005000200080028004000a003000100020002000c00100010018809a812000680cc000000780000002002c00080000000000c000d164000e00068138016000a000400100010016001c0008001000400080014064096a002c0060000604e000400100052050c1820b3800282cc006800000070b50029c0010005002f00e00008001000c00500050003000200040058001000c0058001413500021290004c0680000129c0058000000600080050001000200300008009
  | 7, 5 => 0x20000002800380c0002c053800a0000069c000000b001280920938008000a000c0028000000200000000001000a069c00b8006000200480058005001400040000016002600198b354660002849c0008008000c0a9000600020b4e0004004000200134ca0000000600140044008001300140000002b027000a0000001000900180000001000d82c80008000000a0004002c00180000000002c00000010018003000480010000001c0048009000c0004003000000000000053000100000024005000a425000040008002000c0008005000b000c00080000000000200080045466000a0014003800200040048001800300094d90053800160cc00440d3000a
  | 7, 6 => 0x1e409e09c0009a2cc40a000c80010004002aa340003001a00140008000000200580004364000c000000000000b4f409000100010000002a01c000a000000240078006204e0020001b064003400040048006604e0008003000d0004000400080060000000400500000002000000982a4a4c0002000080010002001000280050002002c0010000000000080008000a0500000009000100100030000000b014f519800000020014002081485a80018000800900000008c59181ad1270002000c0020005002800000020006000200000048001001000300020003001e00000008008003800082d301a60000c1e00060002000e002800354640003409000d8003
  | 7, 7 => 0x2002000500010002169c00081a700060020000302700040004000000c000e0010053307800020030000000500100028008800a0000002000080040014001a0300004000200080060001000284a18b200000013519c00005a70002069800100070b48002400080120004000c000000080c0002400100010003009c00000130002c09e8130000a0c8002c00480020018c49c833801220ea0004004000000000028003800300040004001000a00140030001c166000a00000090002000344a0001001300040a900008009000540a0004801300020014254000900000030002000600040000009000500060010003800186f0169c2d35128000c00100d3800e
  | 7, 8 => 0x80000004800b80c0000400080090002002000500020004000400480110004000189380010000003000300040000000c001000a0012004c00300030032005c000000f03480000000800000260004001800900160024000b06400120025894000100028498005000100120008004000b0000002c002d066094c002a09380120000000000000010016000405300040008000a8b2000a00100a980008000a050003000000080002000400500010004000c0010006002600340050001000000000053027000e0000001000c014800000008013a0ce002c00000000012004c0010006001200080028009000200000060000001400040010000001400000005428
  | 7, 9 => 0x800480020004000000000010004129c0008002a84e0000000800600020024000800c0012003c002d027806a00000048000000a001800500018250000000480010000000800100020000001c00500030004000800080010014002400180000012000c001000000040024005000a00020034000312700160004000800300180e9000003a80004169000385a40002000400080000000000c00100000026000c00000a800000000000800000120022813000562ea003c1d3000100020008009800c00000048002800c0002000681080000016000a893800c00120000000c027000a001400080030014001a8145027000000060300001000200000028000
  | 7, 10 => 0x1200080000013094f459c004800a0000000400b0002002000040058001000000400055127000400040520000000000240048001000000080028000
  | 8, 0 => 0xa24c001a81420266250001005383a70028169000301a4a65000318320004000e000000a8012000c169d0940001054c069c00300a6a2d0000c00390270008001a8930007000800000020008a6cc0020003000580cc0058253000000000058000800700080008054001200000008005c164000c000c0028000404e002400380010b4e00100d380080000003a0b3800a0b4e00140038000a4510d900018008000e001c1d200070000004800984a6002000021b20008a8ce0000006000da2cc069800280000002000000300a720c80004052000ca24c00580030000000d059e03310670008005501300a4a6c88498003d1660b4c001800180000030000805382a4
  | 8, 1 => 0x16004c00180060018002d014000400000e9c0538008014c001a83385a80030001e9131066000602900020002034e000081380180148c0a0006000a00014d902d381a7000a00000038001014c00028140000000e0004003000700014890003c364000612a000003a60016000c0000012000480a0003c064000b4590001000486c8c5900070018405016a000005a8a8ce00240d34167204c0054154000700000030006a027a250001ea340000001600202d38000001000100020002a450006005351260b4800110920000000c0020833c066000e0000000000000080004053d466a4494190000001500100000252000100100e90000000a0012002c1d35067
  | 8, 2 => 0x1e0b25364002a129000380020008002800000000006000400200a762cc02908338000000d0d9a81350670b480ea0001800720c8002109202a700140ea000080060030001e99400020351489800083a70b4e80a00d38007000800568b4000764500000000000700260a9291300070006069c0005066204f45a000680060003489805400120032001800081a4000e0011013902482ce069c00200080010002400300024250169d81385a6002a00200d305a400000000004800000040019833000100080010001800b0015519c00321270000000000200000020419c00100160000001aa322024014d449000380090015059800300a8002a00028120000
  | 8, 3 => 0x14000000ad1670026c09d913c36482cf41a005341640031409c0038004a8cc001e9938007000200040000000000c005400405a60b5000000d400000750004203421260548419c832000062c8002400510240016003c2d300070009519c00000080002002000200080010000000c0006404c00440008000000800000000004a0ce169800d00100548069c0d21027000101a0008902400114192893406480d041a000b801500014d9101205a70012069c00a801600060004003000700014090005801400150d9800b05a40348849c00300090030000a81380120011519d0130007a8c80002a343227a250001e0b3a12400160022a324366604e06a00031028
  | 8, 4 => 0xa0480a900070013001d4598001d4680b4c00180d303a40026029c00351270014002000680024250002c1d400110002002400000000010002c0004166000400400018006000151900000000a8c800040040013000606998335464204c006083353270004005400c2128a04e00068b38008644e00140d32127000e40980070007000a001c00005a40008000800685a4002a0018005001480c80698813001200034098007800000060e9a1b20000000c00020345067000e004683200a682d00044002000c00200012a330000424800140010013000e169c00201a7001000002d201a400240004053000060c81292993801900100018253b064424e0e9c0090003
  | 8, 5 => 0xa6cd44a00040000094e00480018013000400000040008a2c800600025226000e000c15200060010000000800000000000000251680019449c002800a001951920b30001000606a0000000020500054000000700000048001d3280b4806900040007a64e000a813a1240006002e81200000749459d91380000001059000c000900054590004000400300018001d12700180044054000182ce029c00200000008001c0005028000000102540000a0cd449800ad227000101a1893c164001600142d300020000069000984a7605000000010007a2ce00000023227000e001c00b0001000016a00008000000012a00000006a0cc000a813b1660004001025302a8
  | 8, 6 => 0xa0000003000b00120008002400100070000000000000000000169c004d124001e029c00085a8001b40980005227
  | 9, 0 => 0x38007000e00200020006000c00180030008000e00100020008
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 85)) 24 (i % 85)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def hint (v : Nat) : Nat := (v &&& 31) ||| (((v >>> 5) &&& 1) <<< 8) ||| ((v >>> 6) <<< 12)
def CN2 : Nat → Nat
  | 5 => 19
  | 6 => 115
  | 7 => 157
  | _ => 0
def CH2 : Nat → Nat → Nat
  | 5, 0 => 0xf608f3b73e17b61309b4d27ea3aaa0968dec8db21989c9678100f461009d4bfc65440f41313cb520d57419bd9917a67f115a26041e0c00683f
  | 6, 0 => 0x970364965f7695ccd39104138ff6788a9440891cc188087b85a98182a623810adc8059e98008e27fa0877d8cf87d30d87c318a78c41577c1e87783a6758da0743e476d69dd6a8bd0681f0564cf55645a0462a37e6180e46065765da7f15c39c15c1c055b5efa5927285649794ec8f84b95ad48ae5d46d20645143f427ccc3c3d0335d2f1356a67306a313022ae2e45512d197728fe1627bc9a26071024284b221fe522177c20727e1f87101f29551d31f91af4fc1881431828981711421427e91357be129bd710df010f1c2b0e9e610d6edc0ca5e70c6e070b4b5e0b3e4a09c39109725409053d062f4c05c03e043e72029e2a02526a01fc630133100088f6
  | 6, 1 => 0xfadaacfab7efed6f8cddaf30db89aedb6407d70348d4dcbecdf579caa777ca5335c5c835be1243bb4883ba9bf5b9fa8ab9c8beb6c415ad3f47ac7a83abbd22ab2a4caaa95fa6737aa3d9f29aed0a9a76b59a5d9c99626597c54e
  | 7, 0 => 0x4d81c64c0c2a490e89464ba145771743921e4327bc42e806429df74221bc413b7f405ba94051633da8fd3d165b3d01393cda903ccaae3ca7bc3c67773bb37f387d0a36e916368139365a90315a1030786a3066482daa3e2d71872cc00b2b337f2a51e72a2b3e29cdd1298a1c295e5d273e732631522600402592e724b78424842223f53122904020be73200d9c1fd7681e445f1de7f11d0e551cd7271c1691199852186b3d178cee15bbca14a4d7148f20128933121e1111b21711a00f11666b113fc10f3bca0e7e540ddd4a0c75ac0c5ffb09ed0509c170090d49076c1e076276072423065dca05020503d58c030c780258e60138ef00beb300a4230070af
  | 7, 1 => 0xfbef51f7a613ee1b8eea6ca9dee693ddbc96dbd501daa634cf24efcd63eabf49a5becc43bb95ceb74353b669b5b5d713b1d76eb1113cadc6fdacf484acca51a92700a8ababa6bd709f2f569b71dc98ce559597e09413ec923b75922cf691d0cb91865a8fe52f8faaff8cda348be9fe8b1a388ac07a86ccf18569fe840b5f82adbd7d8b5f7b542d7931677838b67455ac6f49266e4c496dcf306ce0466bd47369566768657c66dc4665916662b8466234eb61e57c612d7f609add5c0e685a7944594edf58bc3d54469b53eaca5074714e86f04dfbae4dc69b
  | _, _ => 0
def CV2 : Nat → Nat → Nat
  | 5, 0 => 0x750411019fa820880d1901044075e2282a033f25405059b80a2a88c9c95014166ea0822033711415019b88a0a80cd804150475c8082203c7504110193a820880cfc0515446700292a2a075041101a388a0a80cf844050075
  | 6, 0 => 0x711415019c00c8a888e0060544470032820a4711415019800a2980abc9501416600312a022001941051b88a0a80cfc051544640031062a2001805251000c0a088e006054844e2282a03270145511a00082a088e004150455ea08220330018c2011f80a2a88cc005054047ea082203471141501980080a00abc051544660032882a4001804152000c028a8e0063040470032820a40019410513a220082cdc05154466ea0822032001404156000ca0829000520c1550031060a2701455119fa820880d1d53014067e028aa233f11415019000208808e006510548e8a88a2b2001501056000a0212b1c05154468ea0822033001854012000208808e00520c155
  | 6, 1 => 0x18052513a820880c80050540470030082a38004110123a820880d0005404158e028aa233001815111f88a0a80cdd410440670032882a3f50411019000c620a8e006150047e028aa233801854011c00a418ab0006548044ea08220338018c4051c00c418289d4104406600312a023001805151000a0a808dc45054067e2282a032701455119000c02928c006504144e2282a034750411019fa820880cc00520c55800282a023001495150000c4a808800611414700322a223801952011000ca0828dc450540670032820a3801501055788a0a80c8006254044e028aa233001515411faa42288d1d41048068e028aa234711415019f80a2a88d1c45054066
  | 6, 2 => 0x5154447e028aa232001014011f80a2a88ce006014544
  | 7, 0 => 0x1514151000c22828c0063544460031080a3001415011000c420a8e00631054800300a2a3001455111000c418a8800650414700312a024001952012000c22828c00650c54400300a2a3001815111c00208809000620c5440031060a20018d5012000c0a888800650414600322a224001915111c00c8a888800104404600322a222001805151800c8a88900062101470031aa222001845051c00c6a88880051544480008220230018d5111000c028a8e00601454700282a024001815111c00ca0828e0063105480031882a4001941051800a2a888c00654c84700322a224001805152000208808c00620c1440031062a2001442112000a2a888c006054446
  | 7, 1 => 0x1804151800c89808e0060544460031082a3801915111800c418a8800654844800302a223001415011c00c028a9000601454800322a222001815111800c22828e0061141440031aa222001895011800ca0828e0065041440031082a3001845052000a0a808800515444600282a023801884151800a8a0a8800650414800322a223001805151000a2a889000611414700322a2230018d5111800a2a88900050540460032820a3801845051000ca0829000605444700302a2220018d5111800c42028c00605444400322a223000411011800ca0828e0065041440028060238018d5111800c42028c00601454800322a223001815112000ca20a90006114147
  | 7, 2 => 0x1805151000c8a8890006054447000822022001805151c00208809000515444400282a023001455112000208808e0060145460028aa223801455111000208808e00505404700282a0220018c4052000c89888e00104404600300a2a3801804151c00a0a80900051544470031060a2001455111800208808e00505404700282a022001805151c00c028a8800625444600308a0a30018c4052000c6202900065480460028aa223801845051800c620a9000644404600322a222001845051800ca0828c0050540470032820a3001915112000a0a808c002004148
  | _, _ => 0
def chAt2 (s i : Nat) : Nat := fld (CH2 s (i / 85)) 24 (i % 85)
def cidxH2 (s h : Nat) : Nat := bsr (chAt2 s) h 8 0 (CN2 s)
def hint2 (v : Nat) : Nat := (v &&& 31) ||| (((v >>> 5) &&& 7) <<< 8) ||| ((v >>> 8) <<< 12)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_6 roots_6 7 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 6 s ws hint
  | 2 => checkCutEntry dom_8 roots_8 6 s ws hint
  | 3 => checkCutEntry dom_10 roots_10 6 s ws hint
  | 4 => checkCutEntry dom_12 roots_12 8 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 6 => checkCutEntry dom_17 roots_17 8 s ws hint
  | 7 => checkCutEntry dom_18 roots_18 8 s ws hint
  | 8 => checkCutEntry dom_19 roots_19 8 s ws hint
  | 9 => checkCutEntry dom_20 roots_20 6 s ws hint
  | 10 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 11 => checkCutEntry dom_2 roots_2 5 s ws hint
  | 12 => checkCutEntry dom_4 roots_4 5 s ws hint
  | 13 => checkCutEntry dom_9 roots_9 5 s ws hint
  | 14 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 15 => checkCutEntry dom_5 roots_5 5 s ws hint
  | 16 => checkCutEntry dom_24 roots_24 5 s ws hint
  | 17 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 18 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 19 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 20 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 21 => checkCutEntry dom_11 roots_11 7 s ws hint
  | 22 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 23 => checkCutEntry dom_31 roots_31 5 s ws hint
  | 24 => checkCutEntry dom_16 roots_16 7 s ws hint
  | 25 => checkCutEntry dom_33 roots_33 5 s ws hint
  | 26 => checkCutEntry dom_3 roots_3 4 s ws hint
  | 27 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 28 => checkCutEntry dom_32 roots_32 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  (let i := cidxH s (h >>> 8)
   decide (i < CN s) && (chAt s i == h >>> 8) && checkCutByIdx s ws (hint (fld (CV s (i / 136)) 15 (i % 136)))) ||
  (let i := cidxH2 s (h >>> 8)
   decide (i < CN2 s) && (chAt2 s i == h >>> 8) && checkCutByIdx s ws (hint2 (fld (CV2 s (i / 55)) 37 (i % 55))))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem checkCutByIdx_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_34 goalM u ys := by
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_24 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_32 _ hc
  · contradiction
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_34 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact checkCutByIdx_sound h.2
  · exact checkCutByIdx_sound h.2
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_34 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_34 == dom_34) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_34 goalM u ys) : RunD dom_34 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_34 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 43 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 43 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_224 : ∀ i, 224 ≤ i → i < 232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 224 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 232 → Z 7 i = true := (range_split z7_0 (range_split z7_16 (range_split z7_32 (range_split z7_48 (range_split z7_64 (range_split z7_80 (range_split z7_96 (range_split z7_112 (range_split z7_128 (range_split z7_144 (range_split z7_160 (range_split z7_176 (range_split z7_192 (range_split z7_208 z7_224))))))))))))))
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
private theorem z8_240 : ∀ i, 240 ≤ i → i < 242 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 240 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 242 → Z 8 i = true := (range_split z8_0 (range_split z8_16 (range_split z8_32 (range_split z8_48 (range_split z8_64 (range_split z8_80 (range_split z8_96 (range_split z8_112 (range_split z8_128 (range_split z8_144 (range_split z8_160 (range_split z8_176 (range_split z8_192 (range_split z8_208 (range_split z8_224 z8_240)))))))))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 23 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 23 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_34 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_34 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_34 roots_34 goal_34 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_34 goal_34 := by
    have h0 : isConstB dom_34 goal_34 = false := by decide +kernel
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

end S_34

theorem low_34 : Lower dom_34 roots_34 goal_34 11 := S_34.noCircuit

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_34_bits : ∀ r : Fin 128, roots_34.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_34_lt : ∀ r : Fin 128, dom_34.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_34 T)
    (hlow : Lower dom_34 roots_34 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_34, Avail mask256 roots_34 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_34 hfan 0 roots_34 roots_34 rfl hsup0
  set out := (execN C.gates roots_34).getD C.output 0
  have hout : out &&& dom_34 = T &&& dom_34 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_34_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_34 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_34_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_34).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_34)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_34.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have hN : dom_34 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_34).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hdN : dom_34 &&& mask256 = dom_34 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_34 = T &&& dom_34 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_34, hdN, hout]
  have hnc_m : ¬ IsConst dom_34 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hdN]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_34 roots_34 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_34, hdN]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hdN hdN hnc_m hrun (show NatReach dom_34 roots_34 0 roots_34 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262421368949399053905814388736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT7 : ∀ r : Fin 128, goal_34.testBit r.val = (340277154262421368949399053905814388736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt7 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262421368949399053905814388736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit7 (fun x : Fin 7 → Bool => (340277154262421368949399053905814388736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_34 11 hT7 (by unfold IsConst; decide) low_34

end PEqualNP.Outside.V_meta_100305__k11_aux

theorem PEqualNP.Outside.V_meta_100305__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262421368949399053905814388736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262421368949399053905814388736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100305__k11_aux.upper, PEqualNP.Outside.V_meta_100305__k11_aux.lower⟩
