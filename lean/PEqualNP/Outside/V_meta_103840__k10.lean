import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_103840__k10.Core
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

structure Certificate where
  positions : List Nat
  target : Nat
  roots : List Nat
  pairs : List (Nat × Nat)
  counts : List Nat
  pages : List (List Nat)
  width : Nat
  rows : Nat
  domain : Nat
  identity : Bool
  hashCaps : List Nat
  hashPages : List (List Nat)
  cacheRoots : Nat
  cachePairs : Nat
  cacheCount : Nat
  cachePages : List Nat

def dom (C : Certificate) : Nat := C.domain

def moveTo : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, w => (if w.testBit 0 then 1 <<< p else 0) ||| moveTo ps (w >>> 1)

def ins (w : Nat) : List Nat → List Nat
  | [] => [w]
  | x :: xs => if w ≤ x then w :: x :: xs else x :: ins w xs

def code (bits : Nat) (ws : List Nat) : Nat :=
  (ws.foldr ins []).foldl (fun num w => (num <<< bits) ||| w) 1

def key (C : Certificate) (s i : Nat) : Nat :=
  fld ((C.pages.getD s []).getD (i / 40) 0) C.width (i % 40)

def count (C : Certificate) (s : Nat) := C.counts.getD s 0

def unpackWords (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => if x ≤ 1 then [] else fld x bits 0 :: unpackWords bits k (x >>> bits)

def state (C : Certificate) (s i : Nat) : List Nat :=
  let ws := unpackWords C.rows 12 (key C s i)
  if C.identity then ws else ws.map (moveTo C.positions)

def hashWord (w : Nat) : Nat :=
  let r := w % 9223372036854775783
  let a := ((r ^^^ (r >>> 30)) * 0xbf58476d1ce4e5b9) &&& 0xffffffffffffffff
  let b := ((a ^^^ (a >>> 27)) * 0x94d049bb133111eb) &&& 0xffffffffffffffff
  b ^^^ (b >>> 31)

def lookupSlot (C : Certificate) (s needle : Nat) : Nat → Nat → Nat
  | 0, _ => count C s
  | fuel+1, i =>
    let page := (C.hashPages.getD s []).getD (i / 64) 0
    let q := fld page 11 (i % 64)
    if q == 0 then count C s
    else if key C s (q-1) == needle then q-1
    else lookupSlot C s needle fuel ((i+1) % (C.hashCaps.getD s 1))

def present (C : Certificate) (s : Nat) (ws : List Nat) : Bool :=
  let needle := code C.rows (if C.identity then ws else ws.map (projBit C.positions))
  let i := lookupSlot C s needle 40 (hashWord needle % (C.hashCaps.getD s 1))
  decide (i < count C s) && ws.isPerm (state C s i)

theorem present_run {C s ws} (h : present C s ws = true)
    (hr : RunD (dom C) (C.target &&& dom C) s ws) :
    ∃ i < count C s, RunD (dom C) (C.target &&& dom C) s (state C s i) := by
  unfold present at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at h
  exact ⟨_, h.1, Run.perm h.2 hr⟩

def cacheEntry (C : Certificate) (i : Nat) : Nat :=
  fld (C.cachePages.getD (i / 32) 0) (C.cacheRoots + 2*C.cachePairs) (i % 32)

def cacheKey (C : Certificate) (i : Nat) : Nat := fld (cacheEntry C i) C.cacheRoots 0

def cacheA (C : Certificate) (i : Nat) : Nat :=
  fld (cacheEntry C i >>> C.cacheRoots) C.cachePairs 0

def cacheB (C : Certificate) (i : Nat) : Nat :=
  cacheEntry C i >>> (C.cacheRoots + C.cachePairs)

def cacheTest (C : Certificate) (i : Nat) : Bool :=
  let w := cacheKey C i
  (cacheA C i == projBit (C.pairs.map Prod.fst) w) &&
    (cacheB C i == projBit (C.pairs.map Prod.snd) w)

def cachedWire (C : Certificate) (w : Nat) : Nat × Nat × Nat :=
  let i := bsr (cacheKey C) w 14 0 C.cacheCount
  if i < C.cacheCount && cacheKey C i == w then (w, cacheA C i, cacheB C i)
  else (w, projBit (C.pairs.map Prod.fst) w, projBit (C.pairs.map Prod.snd) w)

def decorate (C : Certificate) (ws : List Nat) : List (Nat × Nat × Nat) :=
  ws.map (cachedWire C)

theorem cache_ok {C} (hc : ∀ i < C.cacheCount, cacheTest C i = true) (w : Nat) :
    cachedWire C w = (w, projBit (C.pairs.map Prod.fst) w, projBit (C.pairs.map Prod.snd) w) := by
  dsimp only [cachedWire]
  split
  · rename_i hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    have h := hc _ hp.1
    simp only [cacheTest, Bool.and_eq_true, beq_iff_eq, hp.2] at h
    rw [h.1, h.2]
  · rfl

def testState (C : Certificate) (cut : Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(state C 0 i == [C.target &&& dom C])
  | s+1, i =>
    let ws := state C (s+1) i
    !(nextD_cov (dom C) (maskP C.pairs.length) s (s + 2 - ws.length) (decorate C ws)
      (fun zs => let ws' := zs.map Prod.fst
        !(cut s ws') && !(present C s ws')))

theorem goodState {C cut cap}
    (hd : dom C &&& mask256 = dom C)
    (hpairs : C.pairs.all (fun p => (dom C).testBit p.1 && (dom C).testBit p.2 &&
      !(C.target &&& dom C).testBit p.1 && (C.target &&& dom C).testBit p.2) = true)
    (hcut : ∀ s ws, cut s ws = true → ¬ RunD (dom C) (C.target &&& dom C) s ws)
    (hCache : ∀ i < C.cacheCount, cacheTest C i = true)
    (check : ∀ s ≤ cap, ∀ i < count C s, testState C cut s i = true) :
    ∀ s ≤ cap, ∀ i < count C s, ¬ RunD (dom C) (C.target &&& dom C) s (state C s i) := by
  have hr1 : ∀ r ∈ C.pairs.map Prod.fst, (dom C).testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    have h := List.all_eq_true.1 hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  have hr2 : ∀ r ∈ C.pairs.map Prod.snd, (dom C).testBit r = true := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    have h := List.all_eq_true.1 hpairs p hp
    simp only [Bool.and_eq_true] at h
    exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hrun
    have hv := check s hs i hi
    cases s with
    | zero => simp [testState, zero_done hrun rfl] at hv
    | succ s =>
      let F : List Nat → Bool :=
        fun ws => coversP C.pairs s ws && (!(cut s ws) && !(present C s ws))
      have hF (ws) (hw : RunD (dom C) (C.target &&& dom C) s ws) : F ws = true := by
        have h1 : cut s ws = false := by
          cases h : cut s ws
          · rfl
          · exact (hcut s ws h hw).elim
        have h2 : present C s ws = false := by
          cases h : present C s ws
          · rfl
          · obtain ⟨j, hj, hrj⟩ := present_run h hw
            exact (ih s (by omega) (by omega) j hj hrj).elim
        simp [F, coversP_ok hd C.pairs hpairs hw, h1, h2]
      have hstep := nextD_complete hrun s rfl _ (List.Perm.refl _) F hF
      have decomp (ws : List Nat) : decorate C ws =
          ws.map (fun w => (w, projBit (C.pairs.map Prod.fst) w, projBit (C.pairs.map Prod.snd) w)) :=
        List.map_congr_left (fun w _ => cache_ok hCache w)
      dsimp only [testState] at hv
      rw [decomp] at hv
      rw [nextD_cov_eq, nextD_decor_eq hd C.pairs hr1 hr2] at hv
      have he : (fun ws =>
        coversD (maskP C.pairs.length) s
          (ws.map fun w => (w, projBit (C.pairs.map Prod.fst) w, projBit (C.pairs.map Prod.snd) w)) &&
        (let ws' := (ws.map fun w => (w, projBit (C.pairs.map Prod.fst) w,
          projBit (C.pairs.map Prod.snd) w)).map Prod.fst
         !(cut s ws') && !(present C s ws'))) = F := by
        funext ws
        have hw : ((ws.map fun w => (w, projBit (C.pairs.map Prod.fst) w,
          projBit (C.pairs.map Prod.snd) w)).map Prod.fst) = ws := by
          simp [List.map_map, Function.comp_def]
        simp only [coversD_eq, hw, F]
      rw [he, hstep] at hv
      exact (by decide : (!(true : Bool)) ≠ true) hv

theorem verifiedLower {C cut cap start}
    (hd : dom C &&& mask256 = dom C)
    (hpairs : C.pairs.all (fun p => (dom C).testBit p.1 && (dom C).testBit p.2 &&
      !(C.target &&& dom C).testBit p.1 && (C.target &&& dom C).testBit p.2) = true)
    (hcut : ∀ s ws, cut s ws = true → ¬ RunD (dom C) (C.target &&& dom C) s ws)
    (hCache : ∀ i < C.cacheCount, cacheTest C i = true)
    (check : ∀ s ≤ cap, ∀ i < count C s, testState C cut s i = true)
    (root : span (fun s => cut s C.roots || present C s C.roots) (cap+1-start) start = true)
    (hstart : C.roots.length = start + 1)
    (hnc : isConstB (dom C) C.target = false) (hnd : C.roots.Nodup)
    (proper : ∀ zs ∈ C.roots.sublists, zs ≠ C.roots → unorientedCov C.pairs zs = false)
    (maskRoots : C.roots.map (· &&& dom C) = C.roots) :
    Lower (dom C) C.roots C.target (cap+1) := by
  intro q bank hreach hav
  by_contra! hs
  have hn : ¬ IsConst (dom C) C.target := by
    intro h
    rw [(isConstB_iff _ _).2 h] at hnc
    contradiction
  obtain ⟨s, ws, hq, hwsnd, hsub, hrun⟩ := reach_to_run hd hn hreach hav
  rw [maskRoots] at hsub
  have hp : ∃ zs, zs.Sublist C.roots ∧ ws.Perm zs := by
    refine ⟨C.roots.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hwsnd (List.Nodup.filter _ hnd)).2 ?_
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hz, hp⟩ := hp
  have hrun' := Run.perm hp hrun
  by_cases heq : zs = C.roots
  · subst heq
    have hle := run_len hrun'
    rw [hstart] at hle
    have hr := span_ok root s (by omega) (by omega)
    rw [Bool.or_eq_true] at hr
    rcases hr with hc | hc
    · exact hcut s _ hc hrun'
    · obtain ⟨i, hi, hh⟩ := present_run hc hrun'
      exact goodState hd hpairs hcut hCache check s (by omega) i hi hh
  · have hcov := unorientedCov_ok hd C.pairs hpairs hrun'
    have hb := proper _ (List.mem_sublists.2 hz) heq
    rw [hb] at hcov
    exact (by decide : (false : Bool) ≠ true) hcov

end PEqualNP.Outside.V_meta_103840__k10.Core

namespace PEqualNP.Outside.V_meta_103840__k10.Data
open PEqualNP.Outside.V_meta_103840__k10.Core PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def dataP0 : List Nat := []

def hashP0 : List Nat := [0x0]

def dataP1 : List Nat := []

def hashP1 : List Nat := [0x0]

def dataP2 : List Nat := []

def hashP2 : List Nat := [0x0]

def dataP3 : List Nat := [0x1103d6f5777037c016701f3900000000000000000000000881eb7ab3b81c07ce7ff01600000000000000000000000440f52d59dc0e03e73ff80f8000000000000000000000022000daacefce61eadfffe000000000000000000000000110006d5674e730f56ffffc0]

def hashP3 : List Nat := [0x1004000000000000000040000000601400000]

def dataP4 : List Nat := [0x19333ed77770330f56f01f39ffc07c00000000000000000c99936aaa973987ab780f9cffff000000000000000000064c01b55ddf9cc0059c07ce7fffe0000000000000000002207adeaeefcef802ce03e73ffff0000000000000000001103d6f5777037cff6f01f39ffc07c00000000000000000881eb7abbb819e7ff780f9cffe02c00000000000000000440f5bd59df9ec3e59ff80fbfffe0000000000000000002207adeacefcf01f39ffc059ffff0000000000000000001103d6f5677e730f56ffe03efffe0000000000000000000881eb7ab3b81c07ce7ff01f7fffed00000000000000000440f5bd59d39cc3d5bff80fbfffe0000000000000000002207a96aeee0679ffde03e73ff80f800000000000000001103d4b5677e780f9cffe03effff8000000000000000000880036abbbf39e00b380f9cffffc00000000000000000044001b55ddf9cc3d5bde7cf7fffe00000000000000000022000daaeefce61eade33ff3fffc000000000000000000110006d5777e730016719f39ffff8000000000000000000880036abba73987ab78cffcffffc00000000000000000044001b559df9cc3d5bfffcfffffe00000000000000000022000da8cefcd554b9cc3d5bfffc000000000000000000110006d0667e6aaa5cf61fadfffe00000000000000000008800368333f35052e730f56ffff00]

def hashP4 : List Nat := [0x800a006008060000000000b0130000000001402403804011000000000070000000000f000000000000000000000000a0000000000000000009000000000150160040200d0000000000000001800000]

def dataP5 : List Nat := [0x22000da0ccfcd554b9ec3f5bfffcfbfffe000000000000110006d0667e6aaa5cf61f2cffc07dffff00000000000008800368333f35552e780f80761fadffc0000000000000044001b4199f9aaa9739e00b380f9cffffc00000000000022000da0ccfcd554b9cc3d5be07efffff8000000000000110006d0667e6aaa5ce61eadf03e7ffffc00000000000008800368333f35552e730f56f81f00ffc0000000000000044001b4199f9aaa973987ab7bcf9effffc00000000000022000da0ccfcd554b9cc3d5bd87ef7fff8000000000000110006d0667e6aaa5ce61eade33ff3fffc00000000000008800368333f35552e730f56f01f39fffe000000000000044001b4199f9aaa973987ab780f807fff000000000000022000da0ccfcd554b9cc3d5bc07c03ff00000000000000110006d0667e6aaa5ce61eade00071fffc00000000000008800368333f35552e730f16f01f39fffe000000000000044001b4199f9aaa9739800b38cf9cffffc00000000000022000da0ccfcd554b9cc0059c07ce7fff8000000000000110006d0667e6aaa5ce6002ce03e01ff8000000000000008800368333f355520330f56f01f39fffe000000000000044001b4199f9aaa901987ab780f807fe0000000000000022000da0ccfcd55439cc3d5bc07ce7fff8000000000000110006d0667e6aaa00661eade03e73fffc00000000000008800368333f35052e730f56ffff3fffff800000000000044001b4199f9a03a735700e330f56ffffc00000000000022000da0ccfcd01439aaa973987ab7fff8000000000000110006d066702eaa40661eade03e73ff80f8000000000008800368333815552e73c016701f39ffff800000000000044001b4199c0aaa973987ab780f9cffff000000000000022000da0cce05554b9cc3d5bc07c03ff00000000000000110006d066702aaa40661eade03e73ff8000000000000008800368332735552e730f56f01f39fffe000000000000044001b419939aaa9739878b780f9cffffc00000000000022000da0cc9cd554b9cc0059c07ce7fffe000000000000110006d0664e6aaa1ce61eade03e73ffff00000000000008800368332015552e730f56f01f39fffe000000000000044001b418038abbbf39800b380f9cffffc0000000000002007a9440f5bd59df9e03e73ff80fbfffe0000000000000000002207adeaeefce7802ce03e73ffff0000000000000000001103d6f5777e730f56f19f38ffff8000000000000000000881eb7abbbf39800b38cf9cffffc0,
0x2207ade0ccfcd41d39cc3d5bff80fbfffe0000000000001103d6f0667e6a0e9ce6002cffc07dffff0000000000000881eb78333f35052e780f9cffe02cffff8000000000000440f5bc199f9a82973987ab7ff01f7fff00000000000002207ade0ccfcd41428ec3e59ff80fbfffe0000000000001103d6f0667e680e9cdddfc0cc3d5bff80f800000000000881eb78333f34074e6ee01f661eadffff8000000000000440f5bc199f9883d5b4074e7ff01f7fffc0000000000002207ade0cce05df5c0cc3d5bc07ce7ff01f000000000001103d6f066702eaa40661eade03e73ff80f800000000000881eb78333815552e7b0f967fe03effff8000000000000440f5bc199c0aaa9739800b380f807fe000000000000002207ade0cce0555480dc3d5bc07ce7ff01f000000000001103d6f066702aaa40661eade03e73ff80b000000000000881eb783338155520330016701f39ffc00000000000000440f52d5ddf9cf3ffbc07ce7ff01f7fffc0000000000002207a962cefcd554b9e03e73ff80fbfffe0000000000001103d4b0667e6aeee0661eade03e73ff80f800000000000881ea58333f35552e7b0f9effe03effff8000000000000440f52c199f9a82973c07ce7ff01f7fffc0000000000002207a960cce0555480cc3d5bc07ce7ff01f000000000001103d490667e6aaa5cf61f3dffc07dffff0000000000000880036abbbf39e7fb780f9cffe03effff800000000000044001b55ddf9cc3d5bc67fe7fff9fffffc00000000000022000daaeefce61eade33e73ff80fbfffe000000000000110006d5777e730f56e7803ce03e73ffff0000000000000880036ab3bf3987ab780f9cffe03effff800000000000044001b519df9aaa973987ab7fff9fffffc00000000000022000da4ccffddddc0cc3d5bc07ce7ff01f00000000000110006d2667feaaa5ce61eade03e73fffc00000000000008800369333ff5552e730f56f01f00ffc0000000000000044001b4999c0aaa901987ab780f9cffe03e0000000000022000da0ccfcddddc0cc3d5bc07ce7ff01f00000000000110006d0667e6eaa5fe61eade03e73fffc00000000000008800368333f37552ff30f56f01f00ffc0000000000000044001b4199f9abbbf3987ab780f9cffff000000000000022000da0ccfcd5ddf9cc3d5bc07c03ff00000000000000110006d0667e6aeee0661eade03e73ff8000000000000008800368333f35774e730f56f01f39ffff800000000000044001b4199f9aaa973d87eb7fff9fffffc0,
0x2207adeacefce61eadffc07dfffcfffffe0000000000001103d6f5677e730f56f61f3dffc07dffff0000000000000881eb7ab3bf3987ab780f9cffe03effff8000000000000440f5bd59df9cc3d5bc07c03ff01f7fffc0000000000002207adeacefce6002cec3e7bff80fbfffe0000000000001103d6f5677e730016701f39ffc07dffff0000000000000881eb7ab3b81987ab780f9cffe03effff8000000000000440f5bd19df9aaa973987ab7ff01f7fff00000000000002207ade8ce9cd5ddf9cc3d5bff80fbfffe0000000000001103d6f4674e6aaa5ce61eadffc07dffff0000000000000881eb7a03a735777e73cff6ffe03effff8000000000000440f5bd01d39ab3bf3987ab7ff01f7fffc0000000000002207ade4cfe055ddc0cc3d5bc07ce7ff01f000000000001103d6f2667feeeee0661eade03e73ff80f800000000000881eb793338155520330f56f01f39ffc07c00000000000440f5bc9803eabbbf39800b380f9cffffc0000000000002207ade2cefcd554b9e03e73ff80b3fffe0000000000001103d6f1677e680e9ce61eadffc07dffff0000000000000881eb7883d5b4677e780f9cffe03effff8000000000000440f5bc199f9bbfb81987ab780f9cffe03e000000000002207ade0ccfcddf5c0cc3d5bc07c03ff01f000000000001103d6f0667e6eeee0661eade03e73ff80f800000000000881eb78333f35777e7b0f967fe03effff8000000000000440f5bc199f9abbbf39800b380f807fe000000000000002207ade0ccfcd5ddc0dc3d5bc07ce7ff01f000000000001103d6f0667e6aeee0661eade03e73ff80b000000000000881eb78333f357770330016701f39ffc00000000000000440f5bc199f9aaa973d87eb7ff01f7fff00000000000002207ade0ccfcd554b9ec3e7bff80fbffff2000000000001103d6f0667e6aaa5cf61f3dffc059ffff0000000000000881eb78333f35552e7b0f96ffe03effff8000000000000440f5bc199f9aaa973d87cb3ff01f7fffc0000000000002207ade0ccfcd554b9e03e01d800b3ff000000000000001103d6f0667e6aaa5cef802ce03e73ffff0000000000000881eb78333f35552e730f56f8003efffe0000000000000440f5bc199f9aaa973987ab780f807fe024000000000002207ade0ccfcd554b9cc0059d87c03ff000000000000001103d6f0667e6aaa5ce6002ce03e01ff800000000000000881eb78333f3555203b0f967fe03effff8000000000000440f5bc199f9aaa9019800b380f807fe000,
0x32667daaeefce61eade03e73ff80fbfffe00000000000019333ed5552e73cff6f01f39ffc07dffff0000000000000c999f6aaa973987ab7c0f9fffe03effff800000000000064ccfb5554b9cc3d5bc07ce7fff9fffffc00000000000032667daaaa5ce61eade03e73ff80fbfffe00000000000019333ed5552e730f56f01f00ffc07dffff0000000000000c999f6aaa9739800b380f9cffe03effff800000000000064ccfb555480cc3d5bc07ce7ff01f7fffc00000000000032600daaeefce61eade03e73ff80fbfffe00000000000018333f37552ff30f56f81f36ffc07dffff0000000000000c199f9baa96d987ab7c0f9fffe03effff800000000000060ccfcc98036aaa9739800b380f9cffffc00000000000030667024c01b5554b9cc0059c07ce7fffe0000000000001133fef5777e730f56f01f39ffc07dffff0000000000000899ef7abbbf3987ab780f9cffe03effff8000000000000440f5bd5ddf9e03e73de7fb7ff01f7fffc0000000000002207adeaeefcef9fede03e73ff80fbfffe0000000000001103d6f5777e73cffef01f39ffc059ffff0000000000000881eb7abbbf39e7fb780f9cffe03effff8000000000000440f5bd5ddf9cf3fdbc07c03ff01f7fffc0000000000002207adeaeefce79eede03e73ff80fbfffe0000000000001103d6f5777e73cf56f01f39ffc07dffff0000000000000881eb7abbbf39e67b380f9cffe03effff8000000000000440f5bd5ddf9cf0059c07ce7ff01f7fffc0000000000002207adeaeefce61eadf33e7fff80fbfffe0000000000001103d6f5777e730f56f79f3dffc07dffff0000000000000881eb7abbbf3987ab78cffcffe03efffe0000000000000440f5bd5ddf9cc3d5bc67ce7ff01f7fffc0000000000002207adeaeefce61eade33e71ff80fbfffe0000000000001103d6f5777e730f56f19f00ffc07dffff0000000000000881eb7abbbf3987ab77c01f701f39ffff8000000000000440f5bd5ddf9cc0059c67ce7ff01f7fffc0000000000002207adeaeee0679ffde03e73ff80fbffff6800000000001103d6f5777033cff6f01f39ffc07dffff0000000000000881eb7abbb81987ab78cf9cffe03effff8000000000000440f5bd5ddb9cc3d5bc67ce7ff01f7fffc0000000000002207adeaee9ce61eade33ff3ff80fbfffe0000000000001103d6f5677e780f9cffe03effff81ffffb400000000000881eb7ab3bf3c07ce7b0fd6ffe03effff8000000000000440f5bd59df9e03e01d87eb7ff01f7fffc0,
0x1933fff5777e730f56f01f39ffc06dffff0000000000000c99fffabbbf3987a9780f9cffe03effff800000000000064cffbd5ddf9cf3fdbc07ce7ff01f7fffc0000000000003267fdeaeefce61eade03e73ff80fbfffe0000000000001933fef5777e730f56f01f00ffc07dffff0000000000000c99ff7abbbf39800b380f9cffe03effff800000000000064cffbd5ddc0cc3d5bc07ce7ff01f7fffc0000000000003267fdeaaedce61eade03e73ff80fbfffe0000000000001933fef5552e73ccf6701f39ffc07dffff0000000000000c99ff7aaa973987ab780f9cfff93effff800000000000064cffbd01d39abbbf3987ab7ff01f7fffc0000000000003267fde80e9cd554b9cc3d5bff80fbfffe0000000000001933d6f5777e730f56f01f39ffc07dffff0000000000000c99df7aaa973987ab780f9cffe03effff800000000000064ccffdd54b6cc3d5bc07ce7ff01f7fffc00000000000032667feaaa5ce61eadf03e6dff80fbfffe00000000000019333ff5552e730f56f01f39ffc07dffff9000000000000c999ffaaa973987ab780f9cffe036ffff800000000000064ccffd554b9cc3d4bc07ce7ff01f7fffc00000000000032667feaaa5ce61ea4e03e73ff80fbfffe00000000000019333ef5552e730f56f01f39ffc07dffff0000000000000c999f6bbbbff987ab780f9cffe03effff800000000000064ccfb5d54bfcc3d5bc07ce7ff01f7fffc0]

def hashP5 : List Nat := [0xe4048260b704c1d8330000002c80004e0000003d8541600000000605a000000470001fc00000000000000631522b00001700000000000000000000000000fc410ae0000005306b0ae120000b40000000005f00000000096,
0x10800000000000000000001c0000000000000700015a0e850000000000000000000a8000000a40000005b00000000000000000000100000004c80000000000000000000000000001900000001207c0000000000000037,
0x480000fa1880500508a0b00e0000000004a8000000682e0000000000006a00000042874000000588000000001804d00400034000000000000001162000000012600000000000000000000ee2180008c0e610000000,
0x2380000000000000000000000000001060c85a8000000000c000000000000000000002c81400002c250000000005b0000000000000006c0005583104a25c0000014e0000000c0000000000000000000000,
0x550000000000000000000000000000000000650000000c8000000000000000000000000044034280530b41601e80000000019800000000000000f8000098280000bc13846070000000a20ce0000000000000000000,
0x348241460000000014800000000000000000790001bc4787a0fc08400000000000020000000000006e0c001c4908a1022cc2e80000000000000130000000af0da03c0002b000000000a11102742a81605225000800,
0xbc2102582e0400004f000010000000000001e0000000000000000000000000000134000388000000000000000026c24823000078018000000f800000000000000001382a0000000002442b0000c2054000430000003a86c,
0x445289f0880001e0000000000000008200000000000000000000000000000003a00000000000000000000000000000000000000000000000000391121441d8000360002780006a0001a000000000000870000000008d]

def dataP6 : List Nat := [0x2207ade0cc5c5554b9cc3d5bc07ce7fffe0000000000001103d6f0600e2aeefce61eade33e73ffff0000000000000881eb78300715777e730f56f01f39ffff8000000000000440f5bc18038abbbf3987ab780f807fffc0000000000002207ade0c01c55ddf9cc0059c07ce7fffe0000000000001103d6f0600e2aeee0661eade03e73ffff0000000000000881eb78300715576e730f56f01f39ffff8000000000000440f5bc18038aab973987ab780f9cffffc0000000000002207ade0c01c5554b9cc315bc07ce7fffe0000000000001103d6f0600e280e9cd5ddf9cc3d5bffff0000000000000881eb78300714074e6aaa5ce61eadffff8000000000000440f5bc180388b3bf3987ab780f9cffffc0000000000002207ade0c01c441ca9cc3d5bc07ce7fffe0000000000001103d6ef9ff1eaeefce61eade03e73ffff0000000000000881eb77ccc015552e730f56f01f00ffc07c00000000000440f5bba6206cc3d5bc07ce7ff01f7fffc0000000000002207add555a04199f9cc3d5bc07c03ff01f000000000001103d6ea8881a0c01c661eade03e73ffff0000000000000881eb733c2a51677e780f9cffe03effff8000000000000440f5b99e1528300715777e780f9cffffc0000000000002207adc7f063459df9cc3d5bff80fbfffe0000000000001103d6e3f831a0c01c55ddf9cc3d5bffff0000000000000881eb68333f35552e730f56f01f39ffc00000000000000440f52c199f9aaa973987a0380f9cffe03e0000000000022062de0c01c5554b9cc3d5bc07ce7fffe000000000000110006d1677e730f56f01f39ffc07dffff00000000000008800368333f35752e730f56f01f39ffff800000000000044001b4199f9aaa973987fb780f9cffffc00000000000022000da0ccfcd554b9cc3d5be07c03ff01f00000000000110006d0667e6aaa5ce61eade33e73ffff00000000000008800368333f35552e730f56f01f39fffe000000000000044001b4199f9aaa973987ab780f9cfffe800000000000022000da0ccfcd554b9cc3d5bc07ce7ffa4000000000000110006d0667e6aaa5ce61eade03e01ff8000000000000008800368331735552e730f56f01f39ffff800000000000044001b19e0128333f35552e780f9cffffc0000000000002007f0440f5bc59df9cc3d5bc07ce7fffe00000000000010031632600faaaa5ce61eade03e73ffff000000000000080003f103d6f1677e730f56f01f39ffc07c0000000000040001f881eb78300715777e730f56f01f39,
0x2207adeaeefce61eade03e73c600e3fffe0000000000001103d6f5777e730f56e7803ce03e73ffff0000000000000881eb7ab3bf3987ab780f9cffe03effff8000000000000440f5bc99fc0abbbf3987ab780f9cffe03e000000000002207ade4c01f55ddf9cc3d5bc07ce7fffe0000000000001103d6f1677e730f56f01f39ffc07dffff0000000000000881eb78b3bf3987ab780f807fe03effff8000000000000440f5bc59df9cc0059c07ce7ff01f7fffc0000000000002207ade2cef4e61eade03e73ff80fbfffe0000000000001103d6f16770330f56f01f39ffc07dffff0000000000000881eb78b00711677e730f56f01f39ffff8000000000000440f5bc199ffaaa973987ab780f807fe03e000000000002207ade0ccfce61eadd77781c07ce7ff01f000000000001103d6f0667e6aea5ce6002ce03e73ffff0000000000000881eb78333f35752e330f56f01f39ffff8000000000000440f5bc199f9aaa97f987ab780f807fe03e000000000002207ade0ccfcd554b9ec3f5bfffcfbfffe0000000000001103d6f0667e6aaa5cf61f2cffc07dffff0000000000000881eb78333f35552e770f56f01f00ffc07c00000000000440f5bc199f9aaa9739e00b380f9cffffc0000000000002207ade0ccfcd554b9cc3d5be07c03ff01f000000000001103d6f0667e6aaa5ce61eade33e71ffff0000000000000881eb78333f35552e730f56f01f38ffc00000000000000440f5bc199f9aaa973987ab780f807fe038000000000002207ade0ccfcd554b9cc3d5bc07c03ff016000000000001103d6f0667e6aaa5ce61eade00071fffc0000000000000881eb78333f35552e730f56701f39ffc00000000000000440f5bc199f9aaa973987a0380f9cffe02c000000000002207ade0ccfcd554b9cc0059c67ce7fffe0000000000001103d6f0667e6aaa5ce6002ce03e73fffc0000000000000881eb78333f35552e730016701f39fffd0000000000000440f5bc199f9aaa9739800b380f9cfff480000000000002207ade0ccfcd554b9cc0059c07c03ff000000000000001103d6f0667e680e9cd5c038cc3d5bffff0000000000000881eb78333f31052a73c01e701f39ffff8000000000000440f5bc199c0aaa9739e00b380f9cffffc0000000000002207ade0cc9cd554b9cc0059c07ce7fffe0000000000001103d6f0664e2aaa5ce61eade03e73ffff0000000000000881eb78332715552e730f56f01f00ffff8000000000000440f5bc198b9aaa9739800b380f9cffffc0,
0x110006d0600e2aeefce61eade03e73ff80fbfffe00000008800368300710667e6aaa5ce6002ce03e73ffff000000044001b1444008333f3987ab780f9cffe03effff800000022000d87f0034199f9aaa973987ab780f9cffffc000000110006c207ade0ccfcd554b9cc3d5bc07ce7fff80000000880036103d6f0667e6aaa5ce61eade03e01ff8000000004400124199f9aaa973987ab780f9cffe03effff800000022000920ccfcd554b9cc3d5bc07ce7ff0167fffc00000010c3d4a207ade0ccfcd554b9e03e73ff80fbfffe00000008600ad103d6f0667e6aaa5cf01f39ffc07dffff0000000430056881eb78333f35552e780f807fe03effff800000020667c440f5bd554b9cc3d5bc07ce7ff01f7fffc00000010333a2207adeaaa5ce61eade03e73ff80fbfffe00000008199d1103d6f5552e730016701f39ffc07dffff000000040cce0881eb7aaa973987ab780f9cffe03effff8000000206270040f5bd554b9cc3d5bc07ce7ff01f7fffc00000010312a0207adeaaa5ce61eade03e73ff80fbfffe0000000818150103d6f5777e730f56f01f39ffc07dffff000000040c060081eb7abbbf3987ab780f9cffe03effff80000002007a964cfffd5ddf9cc3d5bc07ce7ff01f7fffc0000001003d4b2667feaaa5ce61eade03e73ff80fbfffe0000000801ea58333f3307afeaaa5cf01f39ffc07dffff0000000400f52881eb7abbbf39e7ff780f9cffe03effff80000002007a9440f5bc59df9aaa973c07ce7ff01f7fffc0000001003d4a207ade0ccfcd554b9ec3e7bff80fbfffe0000000801ea5103d6f0667e6a0a5cf01f39ffc07dffff00000004000124999ffaaa973987ab780f9cffe03effff8000000200009040f5bc199f9aaa973d87cf7ff01f7fffc0000000000003267fdeaeefce61eade03e73ff80fbfffe00000000000019333ed5552e730f56f01f39ffc07dffff0000000000000c59df9cc3d5bc07ce7bf0a47fe03effff800000000000060ccfcd554b9cc3d5be07edffff9f7fffc00000000000030667e6aaa5ce61eadf03e6dff80fbfffe00000000000018333f35552e730016701f39efc011ffff0000000000000c199f993006d5552e730f56f01f39ffff800000000000060cce0498036aaa973987ab780f9cffffc00000000000030600e2aeefce61eade03e73df8523fffe0000000000001103fef0667e6aaa5ce6002ce03e73ffff0000000000000881eb7abbbf39e7fb780f9cffe03effff8000000000000440f5bd5ddf9cc3d5bc67ce7ff01f7fffc0,
0x110006d0667e6aaa5ce6002ce03e73ff8003fffe00000008800368333f35552e730016701f00ffc07dffff000000044001b4199f9aaa9735700e330f56f01f39ffff800000022000da0ccfcd554b8cc3d5bc07ce7ff01f7fffc000000110006d0667e6aaa58e61eade03e73ff80fbfffe00000008800368333f35552c330f56f01f39ffc07dffff000000044001b4199f9aaa953987ab780f9cffe03effff800000022000da0ccfcd55489cc3d5bc07ce7ff01f7fffc000000110006d0667e6aaa40661eadf03e7fff80fbfffe00000008800368333f355520330f56f01f39fffe7fffff000000044001b4199f9aaa901987ab780f9cffe03effff800000022000da0ccfcd55480cc3d5bc07ce7ff0007fffc000000110006d0667e6aaa40661eade03e01ff80fbfffe00000008800368333f355520330016701f39ffc07dffff000000044001b4199f9aaa873987ab780f9cffff3fffff800000022000da0ccfcd55439cc3d5bc07ce7ff01f7fffc000000110006d0667e6a0a5ce61eade03e73ff80fbfffe00000008800368333f34074e6aeefce61eadffc07dffff000000044001b4199f9a03a735552e730f56ffe03effff800000022000da0ccfcd01439aaa973987ab7fff9fffffc000000110006d0667e620f56d554b9e03e73ff80fbfffe00000008800368333f31052b6eaa5ff01f39ffc07dffff000000044001b4199f988295b5552e780f9cffe03effff800000022000da0ccfc5554b9cc3d5bc07ce7ff01f7fffc000000110006d0667c6aaa5ce61eade03e73ff80fbfffe00000008800368333e15552e730f56f01f39ffc07dffff000000044001b4199e9aaa973987ab780f9cffe03effff800000022000da0cce4d554b9cc3d5bc07ce7ff01f7fffc000000110006d066702eaa5fe61eade03e73ff80fbfffe00000008800368333815777e730f56f01f39ffc07dffff000000044001b4199c0aaa9739e7fb780f9cffe03effff800000022000da0cce05554b9cc3d5be07cffff01f7fffc000000110006d066702aaa5ce61eade03e73fffcfffffe00000008800368333815552e730f56f01f39ffc07dffff000000044001b4199c0aaa973987ab780f9cffe000ffff800000022000da0cce05554b9cc3d5bc07c03ff01f7fffc000000110006d066702aaa5ce6002ce03e73ff80fbfffe000000088003683338155520330f56f01f39ffc07dffff000000044001b419939aaa973987ab780f9cffff3fffff800000022000da0cc9cd554b9cc3d5bc07ce7ff01f7fffc0,
0x110006d0667e6aaa5ce61eade03e73fffce7fffe00000008800368333f35552e730f56f01f39fffe01ffff000000044001b4199f9aaa973987ab780f9cffff00fffe7e0000022000da0ccfcd554b9cc3d5bc07ce7fff1fffffc000000110006d0667e6aaa5ce61eade03e73ffe4fffffe00000008800368333f35552e730f56f01f39ffe87fffff000000044001b4199f9aaa973987ab780f9cffe63effff800000022000da0ccfcd554b9cc3d5bc07ce7ff01fffffc000000110006d0667e6aaa5ce61eade03e73ff80fbffff20000008800368333f35552e730f56f01f39ffc07dffff000000044001b4199f9aaa973987ab780f9cffe03efffe000000022000da0ccfcd554b9cc3d5bc07ce7ff01c7fffc000000110006d0667e6aaa5ce61eade03e73ff80dbfffe00000008800368333f35552e730f56f01f39ffc059ffff000000044001b4199f9aaa973987ab780f9cffe000ffff800000022000da0ccfcd554b9cc3d5bc07ce7bf0047fffc000000110006d0667e6aaa5ce61eade03e71ff80fbfffe00000008800368333f35552e730f56f01f31ffc07dffff000000044001b4199f9aaa973987ab780f987fe03effff800000022000da0ccfcd554b9cc3d5bc07ca7ff01f7fffc000000110006d0667e6aaa5ce61eade03e13ff80fbfffe00000008800368333f35552e730f56f01f00fffe7fffff000000044001b4199f9aaa973987ab780f807fff3effff800000022000da0ccfcd554b9cc3d5bc07c03ff01f7fffc000000110006d0667e6aaa5ce61eade03e01ff8003fffe00000008800368333f35552e730f56f01f00ffc001ff80f80000044001b4199f9aaa973987ab780f80701f39ffc0000000022000da0ccfcd554b9cc3d5bc000e3fff9fffffc000000110006d0667e6aaa5ce61eadcf0079c07ce7fffe00000008800368333f35552e730f56701f39ffc07dffff000000044001b4199f9aaa973987a9780f9cffe03effff800000022000da0ccfcd554b9cc3d49c07ce7ff01f7fffc000000110006d0667e6aaa5ce61e2de03e73fffcfffffe00000008800368333f35552e730f16f01f39ffc07dffff000000044001b4199f9aaa9739862b780f9cffe03effff800000022000da0ccfcd554b9cc295bc07ce7ff01f7fffc000000110006d0667e6aaa5ce6002cf03e7fff80fbfffe00000008800368333f35552e730016761f3dffc07dffff000000044001b4199f9aaa9739800b380f9cffff3fffff800000022000da0ccfcd554b9cc0059c07ce7ff01f7fffc0,
0x110006d0667e6eaa5fe61eade03e73ff80fbfffe00000008800368333f37552ff30f56f01f39ffc001ffff000000044001b4199f9baa97f987ab780f807fe03effff800000022000da0ccfcdd54bfcc0059c07ce7ff01f7fffc000000110006d0667e6eaa5ce61eade03e73ff80fbfffe00000008800368333f37552db30f56f01f39ffc07dffff000000044001b4199f9baa901987ab780f9cffe03effff800000022000da0ccfcd5ddf9cc3d5be07cffff01f7fffc000000110006d0667e6aeefce61eade03e73fffcfffffe00000008800368333f35777e730f56f01f39ffc07dffff000000044001b4199f9abbbf3987ab780f9cffe000ffff800000022000da0ccfcd5ddf9cc3d5bc07c03ff01f7fffc000000110006d0667e6aeefce6002ce03e73ff80fbfffe00000008800368333f357770330f56f01f39ffc07dffff000000044001b4199f9aba973987ab780f9cffe03effff800000022000da0ccfcd5c038abbbf3987ab780f9cffffc000000110006d0667e6aaedce61eade03e73ff80fbfffe00000008800368333f35572e730f56f01f39ffc07dffff000000044001b4199f9aaa97f987ab780f9cffe03effff800000022000da0ccfcd554bdcc3d5bc07ce7ff01f7fffc000000110006d0667e6aaa5cf01f39ec3f5bff80fbfffe00000008800368333f35552e780f80761fadffc07dffff000000044001b4199f9aaa973b87ab780f9cffe03effff800000022000da0ccfcd554b9cf3fdbc07ce7ff01f7fffc000000110006d0667e6aaa5ce61fede03e73ff80fbfffe00000008800368333f35552e730f56f81fbffffe7fffff000000044001b4199f9aaa973987ab7c0f9fffff3fffff800000022000da0ccfcd554b9cc3d5be07cffff01f7fffc000000110006d0667e6aaa5ce61eadf03e7fff8003fffe00000008800368333f35552e730f56f81f39ffc07dffff000000044001b4199f9aaa973987ab7c0f9b7fe03effff800000022000da0ccfcd554b9cc3d5be07c03ff01f7fffc000000110006d0667e6aaa5ce61eadec3f7bfffcfffffe00000008800368333f35552e730f56f61f3dffc07dffff000000044001b4199f9aaa973987ab78cffcffff3fffff800000022000da0ccfcd554b9cc3d5bc67ce7ff01f7fffc000000110006d0667e6aaa5ce61eade03e7fff80fbfffe00000008800368333f35552e730f56f01f3dffc07dffff000000044001b4199f9aaa973987ab780f9cffff3fffff800000022000da0ccfcd554b9cc3d5bc07ce7fff9f7fffc0,
0x110296f066702aaa5ce61eade03e73ff80fbfffe00000008814b68333f35552e730f56f01f39ffc07dffff0000000440a5b4199f9aaa901987ab780f9cffe03effff800000022050de0ccfcd554b9cc3d5bc07ce7ff01f7fffc000000110216f0667e6aaa5ce61eade03e73ff80fbfffe0000000880a378333f35552e730f56f01f39ffc07dffff000000044051bc199f9aaa901987ab780f9cffe03effff800000022028da0ccfcd554b9cc3d5bc07ce7ff01f7fffc0000001100c6f0667e6aaa5ce61eade03e73ff80fbfffe00000008806378333815552e730f56f01f39ffc07dffff000000044031b4199f9aaa973987ab780f9cffe03effff800000022002de0ccfcd554b9cc3d5bc07ce7ff01f7fffc000000110016f0667e6aaa5ce61eade03e01ff80fbfffe00000008800b68333f35552e730f56f01f39ffc07dffff000000044001bc199f9aaa973987ab780f9cffe03effff800000022000daaeefce61eade03e73c67fe7ff01f7fffc000000110006d5777e730f56e79ffde03e73ff80fbfffe0000000880036a33bf35552e730f56f01f39ffc07dffff000000044001b499fffabbbf3987ab780f9cffe03effff800000022000da4ccffddddffcc3d5bc07ce7ff01f7fffc000000110006d2667feeaa5fe61eade03e73ff80fbfffe00000008800369333ff5777e730f56f01f39ffc07dffff000000044001b4999ffaaa973987ab7c0f9fffe03effff800000022000da4ccffd554b9cc3d5bc07ce7fff9fffffc000000110006d2667feaaa5ce61eade03e73ff80fbfffe00000008800369333ff5552e730f56f01f39ffc001ffff000000044001b4999ffaaa973987ab780f807fe03effff800000022000da4ccffd554b9cc0059c07ce7ff01f7fffc000000110006d2667feaaa40661eade03e73ff80fbfffe00000008800369333f35552e730f56f01f39ffc07dffff000000044001b4999f6aaa973987ab780f9cffe03effff800000022000da4cce05554b9cc3d5bc07ce7ff01f7fffc000000110006d1677e6aaa5ce61eade03e73ff80fbfffe0000000880036833bf35552e730f56f01f39ffc07dffff000000044001b4199ffaaa973987ab780f9cffe03effff800000022000da0ccfed554b9cc3d5bc07ce7ff01f7fffc000000110006d0667e6efafde61eade03e73ff80fbfffe00000008800368333f37777ff30f56f01f39ffc07dffff000000044001b4199f9baa97f987ab7c0f9fffe03effff800000022000da0ccfcdd54bfcc3d5bc07ce7fff9fffffc0,
0x1103d00207ade0cce0555480cc3d5bc07ce7ff01f000000881e378333f35777e730f56f01f39ffc07dffff0000000440f1bc199f9aaa973987ab7c0f9fffe03effff800000022078de0ccfcd554b9cc3d5bc07ce7ff01f7fffc0000001103c6f0667e6aaa5ce61eade03e73ff80fbfff80000000881e378333f35552e730f56f01f00ffc07dffff0000000440f1bc199f9aaa9739878b780f9cffe03effff800000022078de0ccfcd554b9cc0059c07ce7ff01f7fffc0000001103c6f0667e6aaa40661eade03e73ff80fbfffe0000000881e378333f35550e730f56f01f39ffc07dffff0000000440f1bc199c0aaa973987ab780f9cffe03effff800000022078de0cc9cd554b9cc3d5bc07ce7ff01f7fffc0000001103c6d0667e6aaa5ce61eade03e73ff80fbfffe0000000881e368333f35552e730f56f01f00ffc07dffff0000000440e5bc199f9abbbf3987ab780f9cffe03effff800000022072de0ccfcd554b9cc3d5bc07ce7ff01f7fffc000000110356f0667e6aaa5ce61eade03e73ff80fbfffe00000008818b79333ff5552e730f56f01f39ffc07dffff0000000440c5bc199f9bab97f987ab780f9cffe03effff800000022062de0ccfcd5ddf9cc3d5bc07ce7ff01f7fffc000000110316f0667e6aaa5ce61eade03e73ff80fbfffe00000008818b78333f35552e730f56f01f00ffc07dffff0000000440c5bc199f9aaa9739862b780f9cffe03effff800000022062de0ccfcd554b9cc0059c07ce7ff01f7fffc000000110316f0667e6aaa40661eade03e73ff80fbfffe00000008818b78333815552e730f56f01f39ffc07dffff0000000440c5b4199f9aaa973987ab780f9cffe03effff800000022062da0cce05554b9cc3d5bc07ce7ff01f7fffc000000110306f0667e6aaa5ce61eade03e73ff80fbfffe00000008816b78333f35552e730f56f01f39ffc07dffff0000000440a5bc99dffaaa973987ab780f9cffe03effff800000022052de0ccfcdd5ebfcc3d5bc07ce7ff01f7fffc000000110296f0667e6eaa5fe61eade03e73ff80fbfffe00000008814b78333f35777e730f56f01f39ffc07dffff0000000440a5bc199f9aaa973987ab780f9cffe03effff800000022052de0ccfcd554b9cc3d5bc07c03ff01f7fffc000000110296f0667e6aaa5ce614ade03e73ff80fbfffe00000008814b78333f35552e730016701f39ffc07dffff0000000440a5bc199f9aaa901987ab780f9cffe03effff800000022052de0ccfcd54038cc3d5bc07ce7ff01f7fffc0,
0x1103d6e5110020cce0661eade03e73ff80fbfffe0000000881eb7203e630667e6aaa5ce61eadffc07dffff0000000440f5b901f118333f35552e730f56ffe03effff80000002207adc80f88c199f9aaa9739800b3ff01f7fffc0000001103d6e3f83020ccfcd554b9cc3d5bc07c03ff01f000000881eb71fc07d0667e6aaa5ce61eade03e73ffff0000000440f5b8fe03e8333f35552e730f56f01f00ffff80000002207adc7f01b4199f9aaa973987ab780f9cffffc0000001103d6e3f801a0ccfcd554b9cc0059c07ce7fffe0000000881eb68333f35777e730f56f01f39ffc07dffff0000000440f5b4199f9aaa973987ab780f9cffe03effff80000002207ada0ccfcd554b9cc3d5bc07ce3ff01f7fffc0000001103d6d0667e6aaa5ce61eade03e01ff80fbfffe0000000881eb68333f35552e730f56701f39ffc07dffff0000000440f5b4199f9aaa9739800b380f9cffe03effff80000002207ada0ccfcd554b8cc3d5bc07ce7ff01f7fffc0000001103d6d0667e6aaa40661eade03e73ff80fbfffe0000000881eb68333f15552e730f56f01f39ffc07dffff0000000440f5b4199c0aaa973987ab780f9cffe03effff80000002207ad60ccfcd554b9cc3d5bc07ce7ff01f7fffc0000001103d4f0667e6aaa5ce61eade03e73ff80fbfffe0000000881ea58333f35777e730f56f01f39ffc07dffff0000000440f52c199f9aaa973c07ce7b0fdeffe03effff80000002207a960ccfcd554b9dc3d7fc07ce7ff01f7fffc0000001103d4b0667e6aaa5cee1eade03e73ff80fbfffe0000000881ea58333f35552e73cffef01f39ffc07dffff0000000440f52c199f9aaa973987ab780f9cffe03effff80000002207a960ccfcd554b9cc3d5bc07ce7ff0167fffc0000001103d4b0667e6aaa5ce61eade03e53ff80fbfffe0000000881ea58333f35552e730f56f01f00ffc07dffff0000000440f52c199f9aaa973987a0380f9cffe03effff80000002207a960ccfcd554b9cc0059c07ce7ff01f7fffc0000001103d4b0667e6aaa54e61eade03e73ff80fbfffe0000000881ea58333f355520330f56f01f39ffc07dffff0000000440f52c199f98829535552e780f9cffe03effff80000002207a960ccf4d554b9cc3d5bc07ce7ff01f7fffc0000001103d4b066702aaa5ce61eade03e73ff80fbfffe0000000881ea48333f35552e730f56f01f39ffc07dffff0000000440f524199f9aaa9739800b380f9cffe03effff80000002207a0040f5bc199f9abbb81987ab780f9cffe03e,
0x1103d6f0664e6aaa5ce6002ce03e73ff80fbfffe0000000881eb783327355520330f56f01f39ffc07dffff0000000440f5bc19939aaa873987ab780f9cffe03effff80000002207ade0cc9cd01439aaa973987ab7ff01f7fffc0000001103d6f0664e2aaa5ce61eade03e73ff80fbfffe0000000881eb78332715552e730f56f01f00ffc07dffff0000000440f5bc19900aaa973987ab780f9cffe03effff80000002207ade0cc805554b9cc3d5bc07ce7ff01f7fff00000001103d6f0662e6aeefce61eade03e73ff80fbfffe0000000881eb78321735777e730f56f01f39ffc07dffff0000000440f5bc18978aaa973987ab780f9cffe03effff80000002207ade0c4a45554b9cc3d5bc07ce7ff01f7fffc0000001103d6f060522aeefce61eade03e73ff80fbfffe0000000881eb78300715777e730f56f19f39ffc07dffff0000000440f5bc18038abbbf3987ab780f9cffe03effff80000002207ade0c01c55ddf9cc3d5bc07c03ff01f7fffc0000001103d6f0600e2aeefce6002ce03e73ff80fbfffe0000000881eb783007157770330f56f01f39ffc07dffff0000000440f5bc18038aabb73987ab780f9cffe03effff80000002207ade0c01c501d39abbbf3987ab7ff01f7fffc0000001103d6f0600e280e9cd554b9cc3d5bff80fbfffe0000000881eb78300015777e730f56f01f39ffc07dffff0000000440f5bbe66008333815552e730f56f01f39ffc07c000002207add80f80c199f9aaa973987ab7ff01f7fffc0000001103d6eaaad020ccfcd55480cc3d5bc07ce7ff01f000000881eb74c3d4b0667e6aaa5cf01f39ffc07dffff0000000440f5ba6062d8333f35552e780f9cffe03effff80000002207add30316c199c0aaa973c07ce7ff01f7fffc0000001103d6e67854a2cefce61eade03e73ff80fbfffe0000000881eb733c0250667e6aaa5ce6002ce03e73ffff0000000440f5b9544808333f3987ab780f9cffe03effff80000002207adcaa2084199f9cc3d5bc07ce7ff01f7fffc0000001103d6e5152c60ccfce61eade03e73ff80fbfffe0000000881eb728a9030667e730f56f01f39ffc07dffff0000000440f5b9444398333f3987ab780f9cffe03effff80000002207adca221cc199c0cc3d5bc07ce7ff01f7fffc0000001103d6e5110020ccfce61eade03e73ff90fbfffe0000000881eb72888010667e730f56f01f39ffc07dffff0000000440f5b9444008333f3987ab780f807fe03effff80000002207adca22004199f9cc0059c07ce7ff01f7fffc0,
0x1103d6f066702aaa5ce61eade03e73ff80b3fffe0000000881eb78333815552e730f56f01f38ffc07dffff0000000440f5bc199c0aaa973987ab780f98ffe03effff80000002207ade0cce05554b9cc3d5bc07ca7ff01f7fffc0000001103d6f066702aaa5ce61eade03e01ff80fbfffe0000000881eb78333815552e730f56f01f00ffc001ff80f800000440f5bc199c0aaa973987ab380f9cffe03effff80000002207ade0cce05554b9cc3d4bc07ce7ff01f7fffc0000001103d6f066702aaa5ce61e2de03e73ff80fbfffe0000000881eb78333815552e730c56f01f39ffc07dffff0000000440f5bc199c0aaa9739862b380f9cffe03effff80000002207ade0cce05554b9cc295bc07ce7ff01f7fffc0000001103d6f066702aaa5ce6002cec3e7bff80fbfffe0000000881eb78333815552e730016701f39ffc07dffff0000000440f5bc199c0aaa9739800b380f9cffe000ffff80000002207ade0cce05554b9cc0059c07c03ff01f7fffc0000001103d6f066702aaa5cdd5e80cc3d5bc07ce7ff01f000000881eb78333815552e330f56f01f39ffc07dffff0000000440f5bc199c0aaa963987ab780f9cffe03effff80000002207ade0cce05554a9cc3d5bc07ce7ff01f7fffc0000001103d6f066702aaa40679fede03e73ff80fbfffe0000000881eb783338155520330f56f01f39ffc07dffffb400000440f5bc199c0aaa901987ab780f9cffe03effff80000002207ade0cce0555480cc3d5bc07ce7ff0007fe03e000001103d6f066702aaa40661eade03e01ff80fbfffe0000000881eb783338155520330016701f39ffc07dffff0000000440f5bc199c0aaa873987ab780f9cffe03effff80000002207ade0cce05414b9cc3d5bc07ce7ff01f7fffc0000001103d6f06670280e9cd5ddf9cc3d5bff80fbfffe0000000881eb78333814074e6aaa5ce61eadffc07dffff0000000440f5bc199c0883d5b5552e780f9cffe03effff80000002207ade0ccdcd554b9cc3d5bc07ce7ff01f7fffc0000001103d6f0665e6aaa5ce61eade03e73ff80fbfffe0000000881eb78332735777e730f56f01f39ffc07dffff0000000440f5bc19939abbb73987ab780f9cffe03effff80000002207ade0cc9cd554b9cc3d5bc67ce7ff01f7fffc0000001103d6f0664e6aaa5ce61eade03e73ff80fbfffe0000000881eb78332735552e730f56f01f39ffc07dfffc0000000440f5bc19939aaa973987ab780f807fe03effff80000002207ade0cc9cd554b9cc3c5bc07ce7ff01f7fffc0,
0x1103d6f0667a6aaa40661eade03e73ff80fbfffe0000000881eb78333d15552e730f56f01f39ffc07dffff0000000440f5bc199e8aaa9739800b380f9cffe03effff80000002207ade0ccf0d554b9cc3d5bc07ce7ff01f7fffc0000001103d6f066742aaa5ce61eade03e73ff80fbfffe0000000881eb78333935552e730f56f01f39ffc07dffff0000000440f5bc199c8aaa973987ab780f9cffe03effff80000002207ade0cce0d554b9cc3d5bc07ce7ff01f7fffc0000001103d6f066702efafde61eade03e73ff80fbfffe0000000881eb78333817552ff30f56f01f39ffc07dffff0000000440f5bc199c0abbbf39e7fb780f9cffe03effff80000002207ade0cce055ddf9cc3d5bc07ce7ff01f7fffc0000001103d6f066702aeefce61eade03e01ff80fbfffe0000000881eb78333815777e730016701f39ffc07dffff0000000440f5bc199c0abbb81987ab780f9cffe03effff80000002207ade0cce055d4b9cc3d5bc07ce7ff01f7fffc0000001103d6f066702aaedce61eade03e73ff80fbfffe0000000881eb78333815572e730f56f01f39ffc07dffff0000000440f5bc199c0aaa97f987ab780f9cffe03effff80000002207ade0cce05554b9e03e73d87eb7ff01f7fffc0000001103d6f066702aaa5cf01f00ec3f5bff80fbfffe0000000881eb78333815552e770f56f01f39ffc07dffff0000000440f5bc199c0aaa9739e7fb780f9cffe03effff80000002207ade0cce05554b9cf3fdbc07c03ff01f7fffc0000001103d6f066702aaa5ce79eade03e73ff80fbfffe0000000881eb78333815552e73ccf6701f39ffc07dffff0000000440f5bc199c0aaa9739e00b380f9cffe03effff80000002207ade0cce05554b9ce3d5bc07ce7ff01f7fffc0000001103d6f066702aaa5ce61fede03e73ff80fbfffe0000000881eb78333815552e730fd6f01f39ffc07dffff0000000440f5bc199c0aaa973987ab7c0f9fffe03effff80000002207ade0cce05554b9cc3d5bd87cf7ff01f7fffc0000001103d6f066702aaa5ce61eade33e73ff80fbfffe0000000881eb78333815552e730f56f01f3fffc07dffff0000000440f5bc199c0aaa973987ab780f9cfff93effff80000002207ade0cce05554b9cc3d5bc07ce7ff01f7fffc0000001103d6f066702aaa5ce61eade03e73ff80fbfff80000000881eb78333815552e730f56f01f39ffc07dfffa0000000440f5bc199c0aaa973987ab780f9cffe03effe900000002207ade0cce05554b9cc3d5bc07ce7ff01b7fffc0,
0x1103d6f0667e620f56d5ddf9e03e73ff80fbfffe0000000881eb78333f3107ab6aaa5cf01f39ffc07dffff0000000440f5bc199f9883d5b5552e780f807fe03effff80000002207ade0ccfcc41eadaaa901c07ce7ff01f7fffc0000001103d6f0667e620f56d01439e03e73ff80fbfffe0000000881eb78333f3107a96aaa5cf01f39ffc07dffff0000000440f5bc199f9883d4b55520380f9cffe03effff80000002207ade0ccfcc41ca9a03a73987ab7ff01f7fffc0000001103d6f0667e620a56dd54bfe03e73ff80fbfffe0000000881eb78333f31052b6aaa5ff01f39ffc07dffff0000000440f5bc199f988295b5552e780f9cffe03effff80000002207ade0ccfcc414a9aaa973c07ce7ff0167fffc0000001103d6f0667e620a54d01d39cc3d5bff80fbfffe0000000881eb78333f31000b2aaa5cf01f39ffc07dffff0000000440f5bc199f8abbbf3987ab780f9cffe03effff80000002207ade0ccfc5554b9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e2aaa5ce61eade03e71ff80fbfffe0000000881eb78333f15552e730f56f01f00ffc07dffff0000000440f5bc199f8aaa973987ab380f9cffe03effff80000002207ade0ccfc5554b9cc0059c07ce7ff01f7fffc0000001103d6f0667e2aaa5c661eade03e73ff80fbfffe0000000881eb78333f155520330f56f01f39ffc07dffff0000000440f5bc199f1abbbf3987ab780f9cffe03effff80000002207ade0ccf8d554b9cc3d5bc07ce7ff01f7fffc0000001103d6f0667c6aaa5ce61eade03e73ff80dbfffe0000000881eb78333e35552e730f56f01f31ffc07dffff0000000440f5bc199f1aaa973987ab780f807fe03effff80000002207ade0ccf8d554b9cc3d4bc07ce7ff01f7fffc0000001103d6f0667c6aaa5ce6002ce03e73ff80fbfffe0000000881eb78333e35552c730f56f01f39ffc07dffff0000000440f5bc199f1aaa901987ab780f9cffe03effff80000002207ade0ccf85554b9cc3d5bc07ce7ff01f7fffc0000001103d6f0667a6aeefce61eade03e73ff80fbfffe0000000881eb78333d35552e73cff6f01f39ffc07dffff0000000440f5bc199e9aaa973987ab780f9cffe03effff80000002207ade0ccf4d554b9cc3d5bc07ce7ff0167fffc0000001103d6f0667a6aaa5ce61eade03e53ff80fbfffe0000000881eb78333d35552e730f56f01f00ffc07dffff0000000440f5bc199e9aaa9739800b380f9cffe03effff80000002207ade0ccf4d554a9cc3d5bc07ce7ff01f7fffc0,
0x1103d6f0667e6a8a5ce61eade03e73ff80fbfffe0000000881eb78333f35152a730f56f01f39ffc07dffff0000000440f5bc199f9a8a873987ab780f9cffe03effff80000002207ade0ccfcd41db9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6a0a5cf01f39ffc07dffff03ffff6800000881eb78333f35052e730f56ffe03efffe7fffff0000000440f5bc199f9a82973987ab780f9cffe03effff80000002207ade0ccfcd414b9cc3d5bc07c03ff01f7fffc0000001103d6f0667e6a0a5ce6002ce03e73ff80fbfffe0000000881eb78333f35052a780f9cf61fadffc07dffff0000000440f5bc199f9a82953c07c03b0fd6ffe03effff80000002207ade0ccfcd414a9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6a0a54e61eade03e01ff80fbfffe0000000881eb78333f350520330f56f01f39ffc07dffff0000000440f5bc199f9a82873987ab7b0f9effe03effff80000002207ade0ccfcd41439cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6a0a1ce6002cec3e7bff80fbfffe0000000881eb78333f35050e730016701f39ffc07dffff0000000440f5bc199f9a03e735777e730f56ffe03effff80000002207ade0ccfcd01f39aaa973987ab7ff01f7fffc0000001103d6f0667e680e9cdddfffcc3d5bff80fbfffe0000000881eb78333f34074e6eaf5fe61eadffc07dffff0000000440f5bc199f9a03a735777e730f56ffe03effff80000002207ade0ccfcd01d39abbbf39800b3ff01f7fffc0000001103d6f0667e680e9cd5ddc0cc3d5bff80fbfffe0000000881eb78333f34074e6ae01c661eadffc07dffff0000000440f5bc199f9a03a735576e730f56ffe03effff80000002207ade0ccfcd01d39aaa973987ab7ff01f7fffc0000001103d6f0667e680e9cd554b9cc0059ff80fbfffe0000000881eb78333f34074e6aaa40661eadffc07dffff0000000440f5bc199f9a03a735500e330f56ffe03effff80000002207ade0ccfcd01d00abbbf3987ab7ff01f7fffc0000001103d6f0667e680e8055ddc0cc3d5bff80fbfffe0000000881eb78333f3407402aaa5ce61eadffc07dffff0000000440f5bc199f9a028735552e730f56ffe03efffe00000002207ade0ccfccfe03eaaa973987ab780f9cffffc0000001103d6f0667e64cfe0555480cc3d5bc07ce7ff01f000000881eb78333f32600faaaa5ce6002ce03e73ffff0000000440f5bc199f98c315b5552e780f9cffe03effff80000002207ade0ccfcc614adaaa973c07ce7ff01f7fffc0,
0x1103d6f0667e6aaa40679fede03e73ff80fbfffe0000000881eb78333f355520338f56f01f39ffc07dffff0000000440f5bc199f9aaa901987fb780f9cffe03effff80000002207ade0ccfcd55480cc3d5be07cffff01f7fffc0000001103d6f0667e6aaa40661eadec3e7bff80fbfffe0000000881eb78333f355520330f56f19f39ffc07dffff0000000440f5bc199f9aaa901987ab780f9fffe03effff80000002207ade0ccfcd55480cc3d5bc07ce7ffa1f7fffc0000001103d6f0667e6aaa40661eade03e73ff80fbfffe0000000881eb78333f355520330f56f01f39ffc07dfffc0000000440f5bc199f9aaa901987ab780f9cffe03efff380000002207ade0ccfcd55480cc3d5bc07ce7ff01b7fffc0000001103d6f0667e6aaa40661eade03e73ff80b3fffe0000000881eb78333f355520330f56f01f38ffc07dffff0000000440f5bc199f9aaa901987ab780f98ffe03effff80000002207ade0ccfcd55480cc3d5bc07ca7ff01f7fffc0000001103d6f0667e6aaa40661eade03e01ff80fbfffe0000000881eb78333f355520330f56f01f00ffc001ff80f800000440f5bc199f9aaa901987ab380f9cffe03effff80000002207ade0ccfcd55480cc3d4bc07ce7ff01f7fffc0000001103d6f0667e6aaa40661e2de03e73ff80fbfffe0000000881eb78333f355520330c56f01f39ffc07dffff0000000440f5bc199f9aaa9019852b780f9cffe03effff80000002207ade0ccfcd55480cc2959c07ce7ff01f7fffc0000001103d6f0667e6aaa4066002cec3e7bff80fbfffe0000000881eb78333f355520330016701f39ffc07dffff0000000440f5bc199f9aaa9019800b380f9cffe000ffff80000002207ade0ccfcd55480cc0059c07c03ff01f7fffc0000001103d6f0667e6aaa1ce61eade03e73ff80fbfffe0000000881eb78333f35550e730f56f01f39ffc07dfffc0000000440f5bc199f9aaa873987ab780f807fe03effff80000002207ade0ccfcd55439cc3c5bc07ce7ff01f7fffc0000001103d6f0667e6aaa1ce6002ce03e73ff80fbfffe0000000881eb78333f35550e330f56f01f39ffc07dffff0000000440f5bc199f9aaa871987ab780f807fe03effff80000002207ade0ccfcd55400cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aaa00661eade03e73ff80fbfff80000000881eb78333f35510e330f56f01f39ffc07dffff0000000440f5bc199f9aa8811987ab780f9cffe03effff80000002207ade0ccfcd54038cc295bc07ce7ff01f7fffc0,
0x1103d6f0667e6aaa5ce6002ce03e51ff80fbfffe0000000881eb78333f35552e730016701f00ffc07dffff0000000440f5bc199f9aaa9739800b380f807fe000ffff80000002207ade0ccfcd554b9cc0059c07c03ff0007fe03e000001103d6f0667e6aaa5ce6002ce03e01c07ce7ff000000000881eb78333f35552e730016661eade03e01ff800000000440f5bc199f9aaa97398009380f9cffe03effff80000002207ade0ccfcd554b9cc0049c07ce7ff01b7fffc0000001103d6f0667e6aaa5ce41eade03e73ff80fbfffe0000000881eb78333f35552e6ff01f661eade03e73ffff0000000440f5bc199f9aaa973777f0330f56f01f39ffc07c000002207ade0ccfcd554b9bb807d987ab780f9cffffc0000001103d6f0667e6aaa5c661eade03e73ff80fbfffe0000000881eb78333f35552e330f56f01f38ffc07dffff0000000440f5bc199f9aaa971987ab780f807fe03effff80000002207ade0ccfcd554b8cc3d59c07ce7ff01f7fffc0000001103d6f0667e6aaa5c66002ce03e73ff80fbfffe0000000881eb78333f35552c730f56f01f39ffc07dffff0000000440f5bc199f9aaa963987ab780f9cffe036ffff80000002207ade0ccfcd554b1cc3d5bc07cc7ff01f7fffc0000001103d6f0667e6aaa58e61eade03e01ff80fbfffe0000000881eb78333f35552c730f52f01f39ffc07dffff0000000440f5bc199f9aaa9639800b380f9cffe03effff80000002207ade0ccfcd554b0cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aaa54e61eade03e73ff80fbfffe0000000881eb78333f35552a730f56f01f39ffc059ffff0000000440f5bc199f9aaa953987ab780f94ffe03effff80000002207ade0ccfcd554a9cc3d5bc07c03ff01f7fffc0000001103d6f0667e6aaa54e6002ce03e73ff80fbfffe0000000881eb78333f35552a330f56f01f39ffc07dffff0000000440f5bc199f9aaa9519800b380f9cffe03effff80000002207ade0ccfcd554a1cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aaa48661eade03e73ff80fbfffe0000000881eb78333f355522730f56f01f39ffc07dffff0000000440f5bc199f9aaa911987ab780f9cffe03effff80000002207ade0ccfcd55481cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aaa40701f39ec3f5bff80fbfffe0000000881eb78333f355520380f9cf61eadffc07dffff0000000440f5bc199f9aaa901c07c03b0fd6ffe03effff80000002207ade0ccfcd55480dc3d5bc07ce7ff01f7fffc0,
0x1103d6f0667e6aaa5ce61e2ce03e73ff80fbfffe0000000881eb78333f35552e730f16701f00ffc07dffff0000000440f5bc199f9aaa9739872b780f9cffe03effff80000002207ade0ccfcd554b9cc315bc07ce7ff01f7fffc0000001103d6f0667e6aaa5ce618ade03e01ff80fbfffe0000000881eb78333f35552e730c56701f39ffc07dffff0000000440f5bc199f9aaa9739860b780f9cffe03effff80000002207ade0ccfcd554b9cc2d5bc07ce7ff01f7fffc0000001103d6f0667e6aaa5ce614ade03e73ff80fbfffe0000000881eb78333f35552e730a56f01f00ffc07dffff0000000440f5bc199f9aaa9739852b380f9cffe03effff80000002207ade0ccfcd554b9cc285bc07ce7ff01f7fffc0000001103d6f0667e6aaa5ce610ade03e73ff80fbfffe0000000881eb78333f35552e730516701f39ffc07dffff0000000440f5bc199f9aaa9739818b380f9cffe03effff80000002207ade0ccfcd554b9cc0159c07ce7ff01f7fffc0000001103d6f0667e6aaa5ce6002de03e73ff80fbfffe0000000881eb78333f35552e730016781f3fffc07dffff0000000440f5bc199f9aaa9739800b3b0f9effe03effff80000002207ade0ccfcd554b9cc0059d87cf7ff0007fffc0000001103d6f0667e6aaa5ce6002cec3e73ff80fbfffe0000000881eb78333f35552e730016761f2cffc07dffff0000000440f5bc199f9aaa9739800b3b0f807fe03effff80000002207ade0ccfcd554b9cc0059d07ce7ff01f7fffc0000001103d6f0667e6aaa5ce6002ce33e73ff80fbfffe0000000881eb78333f35552e730016701f3fffc07dffff0000000440f5bc199f9aaa9739800b380f9effe03effff80000002207ade0ccfcd554b9cc0059c07ce7ffc9fffffc0000001103d6f0667e6aaa5ce6002ce03e73ffd0fffffe0000000881eb78333f35552e730016701f39ffc07fffff0000000440f5bc199f9aaa9739800b380f9cffe03effffc8000002207ade0ccfcd554b9cc0059c07ce7ff01f7fffc0000001103d6f0667e6aaa5ce6002ce03e73ff80fbfff80000000881eb78333f35552e730016701f39ffc071ffff0000000440f5bc199f9aaa9739800b380f9cffe036ffff80000002207ade0ccfcd554b9cc0059c07ce7ff0167fffc0000001103d6f0667e6aaa5ce6002ce03e73ff8003fffe0000000881eb78333f35552e730016701f38ffc07dffff0000000440f5bc199f9aaa9739800b380f98ffe03effff80000002207ade0ccfcd554b9cc0059c07ca7ff01f7fffc0,
0x1103d6f0667e6aaa5ce61eade03e63ff80fbfffe0000000881eb78333f35552e730f56f01f31ffc06dffff0000000440f5bc199f9aaa973987ab780f987fe03effff80000002207ade0ccfcd554b9cc3d5bc07ca7ff01f7fffc0000001103d6f0667e6aaa5ce61eade03e53ff80b3fffe0000000881eb78333f35552e730f56f01f28ffc07dffff0000000440f5bc199f9aaa973987ab780f90ffe03effff80000002207ade0ccfcd554b9cc3d5bc07c43ff01f7fffc0000001103d6f0667e6aaa5ce61eade03e13ff80fbfffe0000000881eb78333f35552e730f56f01f08ffc07dffff0000000440f5bc199f9aaa973987ab780f80ffe03effff80000002207ade0ccfcd554b9cc3d5bc07c03ffc9f7fffc0000001103d6f0667e6aaa5ce61eade03e01ffd0fbfffe0000000881eb78333f35552e730f56f01f00ffc07dffff9400000440f5bc199f9aaa973987ab780f807fe03effff82000002207ade0ccfcd554b9cc3d5bc07c03ff01f7fffc0000001103d6f0667e6aaa5ce61eade03e01ff80fbfff80000000881eb78333f35552e730f56f01f00ffc07dfffa0000000440f5bc199f9aaa973987ab780f807fe03efff380000002207ade0ccfcd554b9cc3d5bc07c03ff01f7ff480000001103d6f0667e6aaa5ce61eade03e01ff80dbfffe0000000881eb78333f35552e730f56f01f00ffc059ffff0000000440f5bc199f9aaa973987ab780f807fe000ffc07c000002207ade0ccfcd554b9cc3d5bc074e7ff01f7fffc0000001103d6f0667e6aaa5ce61eade00071ff80fbfff80000000881eb78333f35552e730f56efe02ee03e73ffff0000000440f5bc199f9aaa973987ab77c01f701f39ffff80000002207ade0ccfcd554b9cc3d59c07ce7ff01f7fffc0000001103d6f0667e6aaa5ce61eace03e71ff80fbfffe0000000881eb78333f35552e730f56701f00ffc07dffff0000000440f5bc199f9aaa973987a9780f9cffe03effff80000002207ade0ccfcd554b9cc3d4bc07ce7ff01b7fffc0000001103d6f0667e6aaa5ce61ea5e03e63ff80fbfffe0000000881eb78333f35552e730f52f01f00ffc07dffff0000000440f5bc199f9aaa973987a9380f9cffe03effff80000002207ade0ccfcd554b9cc3d01c07ce7ff0167fffc0000001103d6f0667e6aaa5ce61e2dec3e7bff80fbfffe0000000881eb78333f35552e730f16f01f39ffc07dffff0000000440f5bc199f9aaa9739878b780f9cffe03efffe00000002207ade0ccfcd554b9cc3c5bc07c03ff01f7fffc0,
0x1103d6f0667e6aaa5ce61eadf47e7fff80fbfffe0000000881eb78333f35552e730f56f99f3fffc07dffff0000000440f5bc199f9aaa973987ab7c0fdfffe03efffe00000002207ade0ccfcd554b9cc3d5be07cffff01f7fffc0000001103d6f0667e6aaa5ce61eadf03e77ff80fbfffe0000000881eb78333f35552e730f56f81f39ffc07dffff0000000440f5bc199f9aaa973987ab7c0f9b7fe03effff80000002207ade0ccfcd554b9cc3d5be07c03ff01f7fffc0000001103d6f0667e6aaa5ce61eadf0007dfffcfffffe0000000881eb78333f35552e730f56f79f3dffc07dffff0000000440f5bc199f9aaa973987ab7b0fdeffe03efffe00000002207ade0ccfcd554b9cc3d5bd87cf7ff01f7fffc0000001103d6f0667e6aaa5ce61eadec3e73ff80fbfffe0000000881eb78333f35552e730f56f61f2cffc07dffff0000000440f5bc199f9aaa973987ab7b0f807fe03effff80000002207ade0ccfcd554b9cc3d5bd07ce7ff01f7fffc0000001103d6f0667e6aaa5ce61eade43e7bff80fbfffe0000000881eb78333f35552e730f56f19ff9ffc07dfffc0000000440f5bc199f9aaa973987ab78cf9cffe03effff80000002207ade0ccfcd554b9cc3d5bc67ce3ff01f7fffc0000001103d6f0667e6aaa5ce61eade33e01ff80fbfffe0000000881eb78333f35552e730f56f11f39ffc07dffff0000000440f5bc199f9aaa973987ab780f9fffe03effff80000002207ade0ccfcd554b9cc3d5bc07cf7ff01f7fffc0000001103d6f0667e6aaa5ce61eade03e77ff80fbfffe0000000881eb78333f35552e730f56f01f39fff27dffff0000000440f5bc199f9aaa973987ab780f9cfff43effff80000002207ade0ccfcd554b9cc3d5bc07ce7ff21f7fffc0000001103d6f0667e6aaa5ce61eade03e73ff84fbfffe0000000881eb78333f35552e730f56f01f39ffc07dffff9000000440f5bc199f9aaa973987ab780f9cffe03effff88000002207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aaa5ce61eade03e73ff80fbfffc0000000881eb78333f35552e730f56f01f39ffc07dfffc0000000440f5bc199f9aaa973987ab780f9cffe03efffb80000002207ade0ccfcd554b9cc3d5bc07ce7ff01e7fffc0000001103d6f0667e6aaa5ce61eade03e73ff80dbfffe0000000881eb78333f35552e730f56f01f39ffc059ffff0000000440f5bc199f9aaa973987ab780f9cffe024ffff80000002207ade0ccfcd554b9cc3d5bc07ce3ff01f7fffc0,
0x1103d6f0667e6aaa5cf61fadffc07dfffcfbfffe0000000881eb78333f35552e7b0f9effe03effff81ffffb400000440f5bc199f9aaa973d87cf7ff01f7fffc0ffffd8000002207ade0ccfcd554b9e03e73f87eb7ff01f7fffc0000001103d6f0667e6aaa5cf01f39ef3fdbff80fbfffe0000000881eb78333f35552e780f9cf61fbdffc059ffff0000000440f5bc199f9aaa973c07ce7b0fd6ffe03effff80000002207ade0ccfcd554b9e03e73d87cb3ff01f7fffc0000001103d6f0667e6aaa5cf01f39ec3d5bff80fbfffe0000000881eb78333f35552e780f9cf6002cffc07dffff0000000440f5bc199f9aaa973c07ca7b0fd6ffe03effff80000002207ade0ccfcd554b9e03e01d87eb7ff01f7fffc0000001103d6f0667e6aaa5cf01f00ec3f5bff8003ff01f000000881eb78333f35552e780f80761f2cffc07dffff0000000440f5bc199f9aaa973c07c03b0f56ffe03effff80000002207ade0ccfcd554b9e03e01d800b3ff01f7fffc0000001103d6f0667e6aaa5cef9fede03e73ff80fbfffe0000000881eb78333f35552e775ff6f01f39ffc07dffff0000000440f5bc199f9aaa973b87aff80f9cffe02cffff80000002207ade0ccfcd554b9dc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aaa5cee1eade03e01ff80fbfffe0000000881eb78333f35552e770f56701f39ffc07dffff0000000440f5bc199f9aaa973b800b380f9cffe03effff80000002207ade0ccfcd554b9cf3ffbc07ce7ff0167fffc0000001103d6f0667e6aaa5ce79fede03e73ff80fbfffe0000000881eb78333f35552e73cff6f01f00ffc07dffff0000000440f5bc199f9aaa9739e7bb780f9cffe03effff80000002207ade0ccfcd554b9cf3d5bc07ce7ff01f7fffc0000001103d6f0667e6aaa5ce799ece03e73ff80fbfffe0000000881eb78333f35552e73c016701f39ffc07dffff0000000440f5bc199f9aaa9739c7ab780f9cffe03effff80000002207ade0ccfcd554b9cd7fdbc07ce7ff01f7fffc0000001103d6f0667e6aaa5ce69fede03e73ff80fbfffe0000000881eb78333f35552e730ff6f01f39ffc07dffff0000000440f5bc199f9aaa973987fb780f807fe03effff80000002207ade0ccfcd554b9cc3f5bc07ce7ff01f7fffc0000001103d6f0667e6aaa5ce61fade03e01ff80fbfffe0000000881eb78333f35552e730f76f01f39ffc07dffff0000000440f5bc199f9aaa973987ab7f0f9fffe03effff80000002207ade0ccfcd554b9cc3d5beafcffff01f7fffc0,
0x1103d6f0667e6aeef4e61eade03e73ff80fbfffe0000000881eb78333f357770330f56f01f39ffc07dffffb400000440f5bc199f9abbb81987ab780f9cffe03effff80000002207ade0ccfcd5ddc0cc3d5bc07ce7ff0007fe03e000001103d6f0667e6aeee0661eade03e01ff80fbfffe0000000881eb78333f357770330016701f39ffc07dffff0000000440f5bc199f9abbb73987ab780f9cffe03effff80000002207ade0ccfcd5dd39cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aee5ce61eade03e73ff80fbfffe0000000881eb78333f35757e730f56f01f39ffc07dffff0000000440f5bc199f9aba9f3987ab780f9cffe03effff80000002207ade0ccfcd5d4b9cc3d5bc67ce7ff01f7fffc0000001103d6f0667e6aea5ce61eade03e73ff80fbfffe0000000881eb78333f35752e730f56f01f00ffc07dffff0000000440f5bc199f9aba9739800b380f9cffe03effff80000002207ade0ccfcd5d4b8cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aea40661eade03e73ff80fbfffe0000000881eb78333f35677e730f56f01f39ffc07dffff0000000440f5bc199f9aabbf3987ab780f9cffe03effff80000002207ade0ccfcd55db9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aaedce61eade03e01ff80fbfffe0000000881eb78333f35576e730016701f39ffc07dffff0000000440f5bc199f9aabb01987ab780f9cffe03effff80000002207ade0ccfcd55cb9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aae5ce61eade03e01ff80fbfffe0000000881eb78333f35572e730016701f39ffc07dffff0000000440f5bc199f9aab963987ab780f9cffe03effff80000002207ade0ccfcd55ca9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aae40661eade03e73ff80fbfffe0000000881eb78333f35557e730f56f01f39ffc07dffff0000000440f5bc199f9aaab73987ab780f9cffe03effff80000002207ade0ccfcd554f9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aaa5fe61eade03e7fff80fbfffe0000000881eb78333f35552ff30f56f01f39ffc07dffff0000000440f5bc199f9aaa97f987ab780f807fe03effff80000002207ade0ccfcd554bfcc0059c07ce7ff01f7fffc0000001103d6f0667e6aaa5ee61eade03e73ff80fbfffe0000000881eb78333f35552f730016701f39ffc07dffff0000000440f5bc199f9aaa977987ab780f9cffe03effff80000002207ade0ccfcd554b9ec3f5bff80fbfff9fffffc0,
0x1103d6f0667e6eaa5ce61eade03e73ff80fbfffe0000000881eb78333f37552db30f56f01f39ffc07dffff0000000440f5bc199f9baa901987ab780f9cffe03effff80000002207ade0ccfcd5f5f9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aeeffe61eade03e73ff80fbfffe0000000881eb78333f35777e780f9cf61fadffc07dffff0000000440f5bc199f9abbbf3c07c03b0fd6ffe03effff80000002207ade0ccfcd5ddf9dc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aeefce79fede03e73ff80fbfffe0000000881eb78333f35777e730ff6f01f39ffc07dffff0000000440f5bc199f9abbbf3987ab7d1f9fffe03effff80000002207ade0ccfcd5ddf9cc3d5be07cffff01f7fffc0000001103d6f0667e6aeefce61eadec3e7bff80fbfffe0000000881eb78333f35777e730f56f19f39ffc07dffff0000000440f5bc199f9abbbf3987ab780f9fffe03effff80000002207ade0ccfcd5ddf9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aeefce61eade03e73ff80fbfff80000000881eb78333f35777e730f56f01f39ffc07dfff70000000440f5bc199f9abbbf3987ab780f9cffe036ffff80000002207ade0ccfcd5ddf9cc3d5bc07ce7ff0167fffc0000001103d6f0667e6aeefce61eade03e71ff80fbfffe0000000881eb78333f35777e730f56f01f31ffc07dffff0000000440f5bc199f9abbbf3987ab780f94ffe03effff80000002207ade0ccfcd5ddf9cc3d5bc07c03ff01f7fffc0000001103d6f0667e6aeefce61eade03e01ff8003ff01f000000881eb78333f35777e730f56f01d39ffc07dffff0000000440f5bc199f9abbbf3987ab380f9cffe03effff80000002207ade0ccfcd5ddf9cc3d4bc07ce7ff01f7fffc0000001103d6f0667e6aeefce61e2de03e73ff80fbfffe0000000881eb78333f35777e730e56f01f39ffc07dffff0000000440f5bc199f9abbbf39862b780f9cffe03effff80000002207ade0ccfcd5ddf9cc295bc07ce7ff01f7fffc0000001103d6f0667e6aeefce6002cec3e7bff80fbfffe0000000881eb78333f35777e730016701f39ffc07dffff0000000440f5bc199f9abbbf39800b380f9cffe000ffff80000002207ade0ccfcd5ddf9cc0059c07c03ff01f7fffc0000001103d6f0667e6aeefcdddfc0cc3d5bc07ce7ff01f000000881eb78333f35777e6ee01f661eade03e73ffff0000000440f5bc199f9abbbf1987ab780f9cffe03effff80000002207ade0ccfcd5ddf1cc3d5bc07ce7ff01f7fffc0,
0x1103d6f0677e6eaf5fe61eade03e73ff80fbfffe0000000881eb7833bf35777e730f56f01f39ffc07dffff0000000440f5bc19df9aaa973987ab780f9cffe03effff80000002207ade0cefcd554b9cc3d5bc07c03ff01f7fffc0000001103d6f0677e6aaa5ce6002ce03e73ff80fbfffe0000000881eb7833bf355520330f56f01f39ffc07dffff0000000440f5bc19df9aa8071987ab780f9cffe03effff80000002207ade0cef8d554b9cc3d5bc07ce7ff01f7fffc0000001103d6f067702aaa5ce61eade03e73ff80fbfffe0000000881eb78333ff5777ff30f56f01f39ffc07dffff0000000440f5bc199ffabbbf3987ab780f9cffe03effff80000002207ade0ccffd554bfcc3d5bc07ce7ff01f7fffc0000001103d6f0667feaaa5ce61eade03e7fff80fbfffe0000000881eb78333ff5552e730f56f01f39ffc07dffff0000000440f5bc199ffaaa973987ab780f807fe03effff80000002207ade0ccffd554b9cc0059c07ce7ff01f7fffc0000001103d6f0667feaaa40661eade03e73ff80fbfffe0000000881eb78333fb5552e730f56f01f39ffc07dffff0000000440f5bc199fdaaa9739800b380f9cffe03effff80000002207ade0ccfdd554b9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6efefde61eade03e73ff80fbfffe0000000881eb78333f377d7ff30f56f01f39ffc07dffff0000000440f5bc199f9bbebf7987ab780f9cffe03effff80000002207ade0ccfcddf5fbcc3d5bc07c03ff01f7fffc0000001103d6f0667e6efafde6002ce03e73ff80fbfffe0000000881eb78333f377d7e730f56f01f39ffc07dffff0000000440f5bc199f9bbeba5987ab780f9cffe03effff80000002207ade0ccfcddf5c0cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6efa7de61eade03e73ff80fbfffe0000000881eb78333f377d2ef30f56f01f39ffc07dffff0000000440f5bc199f9bbbbff987ab780f9cffe03effff80000002207ade0ccfcddd4bfcc3d5bc07ce7ff01f7fffc0000001103d6f0667e6eba5de61eade03e73ff80fbfffe0000000881eb78333f3757aff30a56f01f39ffc07dffff0000000440f5bc199f9bab97f987ab780f9cffe03effff80000002207ade0ccfcdd54bfcc3d5be07cffff01f7fffc0000001103d6f0667e6eaa5fe61eade03e73ff80fbfffe0000000881eb78333f37552ff30f56f01f00ffc07dffff0000000440f5bc199f9baa97f9800b380f9cffe03effff80000002207ade0ccfcdd54bbcc3d5bc07ce7ff01f7fffc0,
0x1103d6f267ffeaeefce61eade03e01ff80fbfffe0000000881eb7933fff5777e730016701f39ffc07dffff0000000440f5bc99fffabbb81987ab780f9cffe03effff80000002207ade4cfffd55db9cc3d5bc07ce7ff01f7fffc0000001103d6f267ffe80e9cd5ddf9cc3d5bff80fbfffe0000000881eb7933fff4074e6aaa5ce61eadffc07dffff0000000440f5bc99ff9abbbf3987ab780f9cffe03effff80000002207ade4cffbd5ddf9cc3d5bc07ce7ff01f7fffc0000001103d6f267f02aeefce61eade03e73ff80fbfffe0000000881eb7933d7f5777e730f56f01f39ffc07dffff0000000440f5bc99dffaaa973987ab780f9cffe03effff80000002207ade4ccffddddffcc3d5bc07ce7ff01f7fffc0000001103d6f2667feeaa5fe61eade03e73ff80fbfffe0000000881eb79333ff5777e730f56f01f39ffc07dffff0000000440f5bc999ffaaa973987ab7c0f9fffe03effff80000002207ade4ccffd554b9cc3d5bc07ce7ff01f7fffc0000001103d6f2667feaaa5ce61eade03e01ff80fbfffe0000000881eb79333ff5552e730016701f39ffc07dffff0000000440f5bc999ffaaa901987ab780f9cffe03effff80000002207ade4ccfdd554b9cc3d5bc07ce7ff01f7fffc0000001103d6f2667e6aaa5ce61eade03e73ff80fbfffe0000000881eb79333ed5552e730f56f01f39ffc07dffff0000000440f5bc999c0aaa973987ab780f9cffe03effff80000002207ade4c01f55ddf9cc3d5bc07ce7ff01f7fffc0000001103d6f1677e6eaf5fe61eade03e73ff80fbfffe0000000881eb78b3bf35777e730f56f01f39ffc07dffff0000000440f5bc59df9aaa973c07ce7ff01f7fffc0ffffda000002207ade2cefcd554b9cc3d5bc07ce7ff01f7fffc0000001103d6f1677e6aaa5ce61eade03e01ff80fbfffe0000000881eb78b3bf35552e730016701f39ffc07dffff0000000440f5bc59df9aaa901987ab780f9cffe03effff80000002207ade2cefcd54038cc3d5bc07ce7ff01f7fffc0000001103d6f1677e680a1ce61eade03e73ff80fbfffe0000000881eb78b3bd35552e730f56f01f39ffc07dffff0000000440f5bc59dc0aaa973987ab780f9cffe03effff80000002207ade2ccfcd554b9cc3d5bc07ce7ff01f7fffc0000001103d6f1667e6aaa5ce6002ce03e73ff80fbfffe0000000881eb78829534677e730f56f01f39ffc07dffff0000000440f5bc19ffdabbbf3987ab780f9cffe03effff80000002207ade0cffcd5ddf9cc3d5bc07ce7ff01f7fffc0,
0x1103d6f5777e730f56f01f39e33e73ff80fbfffe0000000881eb7abbbf3987ab780f9cf199f9ffc07dffff0000000440f5bd5ddf9cc3d5bc07ce78c01c7fe03effff80000002207adeaeefce61eade03e01c67fe7ff01f7fffc0000001103d6f5777e730f56ef9fffe03e73ff80fbfffe0000000881eb7abbbf3987ab75ddfff01f39ffc07dffff0000000440f5bd5ddf9cc3d5b9e7ff780f9cffe03effff80000002207adeaeefce61eadcf3ffbc07c03ff01f7fffc0000001103d6f5777e730f56e79ff9e03e73ff80fbfffe0000000881eb7abbbf3987ab73cff6f01f39ffc07dffff0000000440f5bd5ddf9cc3d5b9e7f0380f9cffe03effff80000002207adeaeefce61eadcf3d7bc07ce7ff01f7fffc0000001103d6f5777e730f56e799fde03e73ff80fbfffe0000000881eb7abbbf3987ab73c01e701f39ffc07dffff0000000440f5bd5ddf9cc0059c07ce78cffcffe03effff80000002207adeaeefce6002ccf3ffbc07ce7ff01f7fffc0000001103d6f5777e7300166799fde03e73ff80fbfffe0000000881eb7abbbf3867fe730f56f01f39ffc07dffff0000000440f5bd5ddc0cc3d5bc07ce78cffcffe03effff80000002207adeaeee0661eadcf3ffbc07ce7ff01f7fffc0000001103d6f5677e730f56f01f39ec3f7bff80fbfffe0000000881eb7aaa9735777e73cff6f01f39ffc07dffff0000000440f5bd554b9abbbf3987ab78cf9cffe03effff80000002207adeaaa5cd59df9cc3d5bc07ce7ff01f7fffc0000001103d6f5052e6acefce61eade03e73ff80fbfffe0000000881eb7a33bf3757aff30f56f01f39ffc07dffff0000000440f5bd19df9abbbf3987ab780f9cffe03effff80000002207ade8cefcd554b9cc3d5bff80fbfff9fffffc0000001103d6f4677e6aaa5ce61eade03e73ff80fbfffe0000000881eb7a33bf35552e730f56f01f00ffc07dffff0000000440f5bd19df9aaa9739800b380f9cffe03effff80000002207ade8cefcd55480cc3d5bc07ce7ff01f7fffc0000001103d6f4677e6aa01c661eade03e73ff80fbfffe0000000881eb7a33b815552e730f56f01f39ffc07dffff0000000440f5bd199f9aaa973987ab780f9cffe03effff80000002207ade80e9cd5ddf9cc3d5bc67fe7ff01f7fffc0000001103d6f4074e6aeefce61eadcf3ffbff80fbfffe0000000881eb7a03a734677e6aeefce61eadffc07dffff0000000440f5bd01d39a33bf35552e730f56ffe03effff80000002207ade4cfffd5ddf9cc3d5bc07ce7ff01f7fffc0,
0x18333f32600daaaa5ce61eade03e73ff80fbfffe0000000c199f9923d6f5552e730f56f01f39ffc07dffff000000060ccfcc91eb7aaa901987ab780f9cffe03effff800000030667e640fdbd554b9cc3d5bc07ce7ff01f7fffc00000018333f3207edeaaa5ce61eade03e01ff80fbfffe0000000c199f9903d6f5552e730f56f01f39ffc07dffff000000060ccf8c99ff7aaa973987ab780f9cffe03effff800000030667024cffbd5ddf9cc3d5bc07ce7ff01f7fffc0000001833381267fdeaaa5ce79fede03e73ff80fbfffe0000000c199c0933fef5552e730f56f01f39ffc07dffff000000060cce0499ff7aaa973987ab780f807fe03effff800000030667024cffbd554b9cc0059c07ce7ff01f7fffc0000001833381267fdeaaa40661eade03e73ff80fbfffe0000000c199c0933d6f5552e730f56f01f39ffc07dffff000000060cce04999f6aaa973987ab780f9cffe03effff800000030667024c01b5554b9cc3d5bc07ce7ff01f7fffc0000001833381247adeaaa5ce61eade03e73ff80fbfffe0000000c199c0903f6f5552e730f56f01f39ffc07dffff000000060cce0481eb7aaa973987ab780f9cffe03effff800000030064e64cffbd554b9cc3d5bc07ce7ff01f7fffc0000001803201267fdeaaa5ce61eade03e73ff80fbfffe0000000981fb78333f35552e730f56f01f39ffc07dffff000000044cffbc199f9aaa973987ab780f9cffe03effff80000002267bde0ccfcd554b9cc3d5bc07ce7ff01f7fffc0000001113fef0667e6aaa5ce61eade03e73ff80fbfffe0000000881ff78333f35777e730f56f01f39ffc07dffff0000000440ffbc199f9aaa973987fb780f9cffe03effff80000002207fde0ccfcd554b9cc3d5bc07ce7ff01f7fffc0000001103fef0667e6aaa5ce61eade03e01ff80fbfffe0000000881ff78333f35552e730016701f39ffc07dffff0000000440ffbc199f9aaa901987ab780f9cffe03effff80000002207fde0cce05554b9cc3d5bc07ce7ff01f7fffc0000001103f6f0667e6aaa5ce61eade03e73ff80fbfffe0000000881ef78333f35552e730f56f01f39ffc07dffff0000000440f5bd5ddf9cf3ffbc07ce7ff01f7fffc0ffffda000002207adeaeefce61eade33ff3ff80fbfff9fffffc0000001103d6f5777e730f56f01f39f33fffff80fbfffe0000000881eb7abbbf3987ab780f9cf79ffdffc07dffff0000000440f5bd5ddf9cc3d5bc07ce78cffcffe03effff80000002207adeaeefce61eade03e73c67f03ff01f7fffc0,
0x3267ffeaeefce61eade03e73ff80fbfffe07ffff7000001933fef5552e730f56f01f39ffc07dffe7fffffe0000000c99ff7aaa973987ab780f9cffe03efff3fdffff000000064cffbd554b9abbbf3987ab780f9cffe03effff800000032667feaaa5ce61eade03e73ff80fbfffe07ffff70000019333ff5552e730f56f01f39ffc07dffff03ffffb000000c199f9aaa973607adf30f56f01f39ffc07dffff000000060ccfcd554b9b03d6f987ab780f807fe03effff800000030667e6aaa40581eb7cc3d5bc07ce7ff01f7fffc00000018333f3307adeaaa5ce61eade03e73ff80fbfffe0000000c199f9983d6f55520330f56f01f39ffc07dffff000000060ccfcc99fffaaa973987ab780f9cffe036ffff800000030667e64cfffd554b9cc3d4bc07ce7ff01f7fffc00000018333f3267fdeaeefce61eade03e73ff80fbfffe0000000c199f9933fef5552e73cff6f01f39ffc07dffff000000060ccfcc99ff7aaa973987ab780f9cffe03effff800000030667e64cffbd554b9cc3d5bc07c03ff01f7fffc00000018333f3267fdeaaa5ce6002ce03e73ff80fbfffe0000000c199f9933fef55520330f56f01f39ffc07dffff000000060ccfcc99eb7aaa973987ab780f9cffe03effff800000030667e64ccfb5554b9cc3d5bc07ce7ff01f7fffc0]

def hashP6 : List Nat := [0x7600000000000ab4ba000000000ba8000000000000030cb6c93000506a24000000000000000000000000000000000000000000020d25d0000000000000000000000000b85fd800000000000000007ac00000000f5c00000,
0xcdc00000000000000000000000000000000000000000000000007700006b80063cc8c00000000774000000010300020a000000f780052c000000000008000000000000000000000000002590000000000000000000000,
0x7e1ee80000000000000000000000000000000000056c0011980000000000000000000003550000000000000000131a1a35e2ac00000000000000000002700000000000000000000000000000000000014d000ad000000,
0x5cc2d40000000000000000000000002860000000037b0006cc00000628ffd9e00000000000000000000000000000014280000000000358754b700039c000000000006a000000000000000000000000000037e458f90ae000,
0x23a0000dc000000000000000000000000000000000002a0000000004016be625f5800000000001f400000000000000000000000007fc00000000000000003aa000000000000000032f,
0x2b0000db28414640c630000000000000000055dbb9ec4cefa8578000000000000000000000000350000000000000000000000000000000000e4000000000000000007aa00000000000000000000000000000000000000000,
0x7d000658000000000000037600000000000340e1c00127000000000000000c8a40b62d4001688b84f483c00000000000000000000000041500000000000000001d80000009f0000000000001ca2b,
0x663d0748000000000000000000201800000000000000004a0000c5102e75b2800000000000007360000000000000000000000000000003b00000017c204001e0945000000000000000011880000020c00000,
0x70c00000000000e34000000000000000000000000000000000000000b1009ca0000000380000029e0000037d0000000000068c8946000000052c000000000019b0002ee11000000000001fc39a7ee000000000000002a000,
0x200000000000000000006e0000019d8d4000000000000005e800000000000000002b50340000000000000000000c3d4f8000000000023c0000000000023200000000000f1000000000fd4360003f80000000000000000000,
0x30a39c00000000000aac00000224000000004ac000d380000000000000000000000004e800000000000001c8a941b800000000000000001c4000001b90fd502385528ba028000000b0000001b4800000000b2800,
0x10000000000000000000007e23212200000000000302036a213b8000000000000000000035800000000000006f423c00000000000001a121400000000000000548005ee000000000008dc0039e00000000000,
0x33e516000000000000000000075eb24f926a52a91c6900000000000000714000150000000000000000000000000000000001e10000000030b00000072000000001d22760000015317d00000000073000000000c3,
0x5ec000004be000000000000000000000000000000000000003220000000000043200000000000d0c003c25fa001cb800000000003c320e000000000000000000000000000000000000000004a0000000000008ed45176,
0x3cf34a7b800000000000000000000000000000000000000000000000000000000000000000000000000001de23d14e80c01800000001b62e22cee0400000,
0x13496d000000000000000000000000000127000000000000001cc43054000000000001ed12c00172223000000000008360018e2e52de00000000000000002f40004f00000000000000101000001e3842306154af80c,
0xc60000000051c000002aa6dc000ab000000ec93407a000001ea0000000000000000000000000842c040f800000000001f10000016500000000000000000000002b3000000d58000010780000000000022800000ed524800,
0x1d002c000000007b20000000040e000000000000019a0000000000000000000000000000001f01d231a0001c00000000000000000000000000000002b00000000000000000000003a10002f49600000000000000,
0xb2c1f0000003c96b00000000003800000000f200000000000000132000003890001e1a52900003a800001000000003100006eda00000000000034b1c0000000be00046800000000000000000000000000000000000000,
0x39500000000239698b50002010000000000f000eb80000000000000000154000003840000000020d09800000000000000003b649000000000392000003bf00000000000000001370000000000000042600000000,
0x3e8000000002b90fc000000000000000000080cd89a700000045c003ef000000000000000009f836000c840000000000000118000fa4000000000000000000000000000000001f68000000000000000000000000,
0x70a000000000000000000000032c00000000b20000000000000000043ae007d800000024000002c0bc4001cf000000bf12b22aca800000000000000006de048308005640000019e0000000000000000000000000000001d3,
0x2a0001ee37f000000000000000000000038e000000000000011200000000000173212000000000000f0468000000009d8000000000000000000000000000000002bc0007f800000000000001114360007f80000000000000,
0x500013d800000000000ed0000000000071e000000000000000000048c948000000003680000056a0ad2180079c000001725ba0000000037e000000002924100040b5b4290000000000000000000000000000,
0x6740013ec0f0009bd3f0000000000019d000d2084000000c9c638000000000033243e00000000000001719460000000000064c000003d2000001510004aa00000000000d4c00000000000108007e446c0000000000000000,
0x5aa0003c80000000000000000701838000000000031a1ea000593fc0000000000000000146800000000000000000000000000000000000000000001fb41000000000840e64000000000000007000000000000,
0x2846f5d00001846a4000df000218000000000000000000000000000000000000000010640000030400026800000da80000009e0000023200000000000000000003732c459a0e88c000001a3800,
0xef58700000000000000000000000000000009a00000105c000001b000000000000000001d72a2000002423fa000000a20000000022700000000000000000000ae000708d8800000d6800000,
0xb40000000000000000000000000000000000000000073e000000000006d59cbf36c2d98000006920192780000000000000000001e69ad00000000000000000000000000000f000000000a52b10003ac00000,
0xca400000000000000006a200000000000000001ea02e00000000000d6c00000000fe433aa3000000ad8000c40000022d0000017d3c8000000000000000000000068809c0010e000000000000004800000000000000000,
0xc20000000000000000000000000000a00003330000000000079200000000000b000029e00000000000000000003453cc00000000000000000000000000015300000000000000260000000000000000000108800000,
0x55e72c00000000000000000000000000000000000000000000000005f27c0000000000000013300049000000000000003a30000000025432e000000000000000000041600000000000001c6000000001ab265,
0x4840000032a00000000000000003ee0008d92e0000000000008a000000da0000000d1df00000008c000000000000018100000000000000c7c0000000000000319000d5c0005c000000000000000f400049,
0x7a0000005849c1101f52c601400000000000000cd000000000002aa000cc800000770000000000000000000000000000000c149f0000000000011f0000000000000000000000000000000000000005d80000000000000,
0xd0400000524001690000000000000001a00000000000000000000000000000000000000051000000000007560000000000000000000000ed00000000000000194574000000000000000000008e000003b900000000000,
0x52800000000003f60d20800000000000000000000000000000000000000049a000000000000000000000000000057000000000de82800000311496000000000000018480000000212bfa346d5000000,
0x788000000000000000080a000501bc2380000000000000000000000b4d2f0000002e4000000000000000000027c0014467ec10000006b20007780000012d289cd000000000000000000031b0000000000000000000000,
0xb7000000000002ae0000000000000043c0000000102120b5c62e4e80000000000000000000000000008489c800000000000000000000000040a000000000007940000000057c00000169000000002f640472000000,
0x328000000000016380000048800000260000000000be000000000000000035d326001300004f2b402e8000000000018e000000002de0b600000000000000000007b4d3c0000000000000000,
0x2b000000000000000002090005f80000037128e001dd0000000000000000000000000000000ae8000000013f80000000000000000000000001ba000000005d278c000000000011500000000000000000eec68000,
0x6dda91610386e02700038a0001729c000000000000000017a80000000000325706001c9000000324002455fc000000003be6400000000000058c11178000af00000036c4e8640000000012e5e07040000000062973800,
0x74000000000000000000000000000000306000ba103048020b38978000daea000000000001768000000000014c00000000000000000000000000000000000000000000670000000000000000000000000000092,
0xf00000004680000000061a000001680000000000000000000000626000000008460000000000000000000000000000002c82980000000000000000000000e303a0000010b000000c2079a97310000a0000,
0x20800000000000001de00000000000000000a70000000014e9364ea3585bbec00000000000000000003a20ca0000000076e9cc003930001640000000000000000000a60000000000000021c000000003a6,
0xa9dff000000988000000000000000000000000000000000c029a00038c00000000000000004ae000c78308085ac4400000000000000000000001a400000000000000000002d70000000004a02244cdd000000cb400000,
0xa08000bcc01540ec182001f2800000000003307cc67c78a0e120dac000000004a4000002e2000000006ea00000000000000000000000000013700000000000000b040000075206800217000000000006bca64d9000,
0x1ca000000000000000000000000000000000c615e800422001febd119800179800000000001fa2a8101863f000000000000000000000000004a91100000034400198000000000000000000000000000102800,
0x1cc6f80000000000000000000000c74000000f8000000000000009180000000000000000ca0000000000000000023a000000000000011f8003d24e0c89d621624c0000081c0003a80000000000000,
0xf843917f02601073800000001770000000000000033679400000000000000000000016c932000000000000005e400000000000002cc00000000000000d8d5218513c0000000000000000000,
0x4500000000000000000000000000000000000041374e211ec0350008980027125a00000000000000001a2000000000004500000029338600000000000000000000000000000000000000000,
0xfb000001024b600000000000000000a4400000000eb40000008cbec000000003f0000000000000000005e00000000000bc8000000001ec44800000b0de600067ade00020c00000000000000001f3871000d9000000,
0xcd400342430148000004b0000000000000000000000000000018000000001f3220000002150000001f8003b600000000000000000006e8884163e30006980000000000000000000000000000009b00000000000045800,
0xf6c9c80000079c000f60000000000019c00000000000000002b817e3640000000000143800122ec400000730000000000000000000062a0000000051e9b44b80000025000000000000fc99c0000000000000000000000,
0x22c0000000000000000000000000438000000000002d26a000568000000000000033400000000000000000000000003f80076600000000000000df02600000000000000000bc00000000062000000b600022e,
0x1250537ac0000000000000000000000000000000000000000000034c42c1c00000000000001061c10000001800000000000135a14000cb00026400000000000000f78ac80000000000000000000000001aa00000000,
0x41600000000000000000000000008240008e0000000025a00000000000000000b836800000000000000d9d8190d000a6c00000542810000001f000114800000000002ec000000000000000000001d000020002bf,
0x800000d800000000000000000000000000000000000000000000000000001e31870004c5d28001e0000000000007dc0000071684800000000000dc80000000000000000728000002a4000001060002d154b245be0000038e,
0x4a000000000002540000056e0017fa3500010c0000000000000000000000000000008e005800000001fa00000000000000758000000000000017c0cf0000000000000000163000000000003880000012602200000000000,
0x4f026c0004100400162800000000000000000007f0000000000000000000000000000648002cd00076400000000000000000000000021e000000000000000000000000000000000000000560005d41dc00000,
0x4b6dc0000660000000000000000000000000000c5a4000000000000000000000e80000000000000000000000420f88000000000000009a000000000000000000000000000000000000000000005880000003100000000000,
0x40700000000000000001411e00000000032e000d81e823e00000000000000000c60000000000000000000000000000000000000000a40000069a0000000000000000000000bbe0f800000000000000000000028c,
0x39600000000000000000000005761a80000000000000000000000000000001bc00000000f2c000ee0008c0000000000000c800000f140032b0007500000000000000266624000000000000000000000000000000,
0xdb400253000000000000a0000003d323c002080f924a00000000000000000000004140000000000000068000ab000000000029700b300028598800000000000003540018b1d102a000002eb0ec0000000000000000000,
0x3dc000000000000000035cb3c000000004f4000001c40000014300000000000000de517800000000001da7be6b00002400000000000000000000000000000000000000000000000000000fa6409840000000000000000]

def dataP7 : List Nat := [0x110006c3f831a0ccfcd554b9cc3d5bff80fbfffe0000000801fc18333f35552e730f56f01f39efc291ffff0000000400fe0881ff78333f35552e730f56f01f39ffff80000002007f0440f5bc199f9abbbf3987ab780f9cffffc0000001003f82207ade0ccfcd554b9cc3fdbc07ce7fffe0000000801fc1103d6f0667e6aaa5ce61eade03e73ffff0000000400fe0881eb78333f35552e730f56f01f00ffff80000002007f0440f5bc199f9aaa9739800b380f9cffffc0000001003f82207ade0ccfcd55480cc3d5bc07ce7fffe0000000801fc1103d6f0667e620a54e61eade03e73ffff0000000400fe0881eb78333815552e730f56f01f39ffff80000002007f0440f5bbe6606aaa973987ab780f9cffffc0000001003f82207add555a34199f9cc3d5bc07ce7fffe0000000801fc1103d6e67854a0ccfcd554b9e03e73ffff0000000400fe0881eb71fc18d0667e6aaa5ce61eadffff80000002007f044001b4199f9aaa973987ab780f9cffffc0000001003c630667e6aaa5ce61eadf03f7fff80fbfffe00000008019c1103d6f0667e6aaa5ce61eade03e73ffff0000000400c58c99fffaaa973987ab780f9cffe03effff800000020062c440f5bc18038aaa973987ab780f9cffffc000000100007f0667e6aaa5ce61eade03e73df8523ff01f00000080003f103d6f0667feaaa5ce61eade03e73ff80f80000040001f881eb78333f35777e730f56f01f39ffc07c0000020000fc40f5bc199f9aaa97f987ab780f9cffe03e00000100007e207ade0ccfcd554b9cc3d5bc07cffff01f00000080003f103d6f0667e6aaa5ce61eade03e73ff80f80000040001f881eb78333f35552e730f56f01f00ffc07c0000020000fc40f5bc199f9aaa9739800b380f9cffe03e00000100007e207ade0ccfcd55480cc3d5bc07ce7ff01f00000080003f103d6f0667e620a54e61eade03e73ff80f80000040001f881eb78333815552e730f56f01f39ffc07c0000020000fc40f5bc180388333f35552e730f56f01f3900000100007e207addf33035554b9cc3d5bc07ce7ff01f00000080003f103d6eaaad1a0ccfce61eade03e73ff80f80000040001f881eb733c2a50667e6aaa5cf01f39ffc07c0000020000fc40f5b8fe0c68333f35552e730f56ffe03e00000100007e2000da0ccfcd554b9cc3d5bc07ce7ff01f00000080003f003f82207ade0ccfcd554b9cc3d5bc07ce400000000000881eb78b3bf3987ab780f9cffe03effff8000000000000440f5bc18038abbbf3987ab780f9cffffc0,
0x1103d6e511001f3303661eade03e73ff80fbfffe0000000881eb71fc1ff0667e6aaa5ce61eadffc07dffff0000000440f5b8fe0c68333f35777e730f56ffe03effff80000002207adc7f0634199f9aaa973987ab7ff01f7fffc0000001103d6e3f831a0ccfcd554b9cc0059ff80fbfffe0000000881eb71fc18d0667e6aaa40661eadffc07dffff0000000440f5b8fe0c68333f31052a730f56ffe03effff80000002207adc7f0634199c0aaa973987ab7ff01f7fffc0000001103d6e3f831a0c01c4199f9aaa973987ab7fffe0000000881eb71fc18cf9981aaaa5ce61eadffc07dffff0000000440f5b8fe0c655568d0667e730f56ffe03effff80000002207adc7f06319e1528333f35552e7ff01f7fffc0000001103d6e3f83020ccfcd554b9cc3d5bff80fbfffe0000000881eb68333f35552e730f56f01f39ffc07dffff0000000440f58c199f9aaa973987ab780f9cffe03effff80000002207a960ccfcd554b9cc3d5bc07ce7ff01f7fffc0000001103d00207ade0ccfcd554b9cc3d5bc07c03ff01f000000881e80103d6f0667e6aaa40661eade03e73ff80f800000440f40081eb78333815552e730f56f01f39ffc07c0000022078de0ccfcd554b9cc3d5bc07ce7ff01f7fffc000000110316f0667e6aaa5ce61eade03e73ff80fbfffe00000008814b78333f35552e730f56f01f39ffc07dffff000000044001b4999ffaaa973987ab780f9cffe03effff800000022000da0ccfcdd54bfcc3d5bc07ce7ff01f7fffc000000110006d0667e6aeefce61eade03e73ff80fbfffe00000008800368333f35552e730f56f81f3fffc07dffff000000044001b4199f9aaa973987ab780f9cffff3fffff800000022000da0ccfcd554b9cc3d5bc07ce7fff5fffffc000000110006d0667e6aaa5ce61eade03e73ffd2fffffe00000008800368333f35552e730f56f01f39ffc07dffff000000044001b4199f9aaa973987ab780f9cffe000ffff800000022000da0ccfcd554b9cc3d5bc07c03ff01f7fffc000000110006d0667e6aaa5ce6002ce03e73ff80fbfffe00000008800368333f355520330f56f01f39ffc07dffff000000044001b4199f9882953987ab780f9cffe03effff800000022000da0cce05554b9cc3d5bc07ce7ff01f7fffc000000110006d0600e20ccfcd554b9cc3d5bc07ce7fffe00000008800367ccc0d5552e730f56f01f39ffc07dffff000000044001b2aab468333f3987ab780f9cffe03effff800000022000d8cf0a94199f9aaa973c07ce7ff01f7fffc0,
0x1103d6f0600e20ccfcd55480cc3d5bc07ce7fffe0000000881eb78300710667e620a54e61eade03e73ffff0000000440f5bc180388333815552e730f56f01f39ffff80000002207ade00c9cc18038aaa973987ab780f9cffffc0000001103d6f0062a60c01c5554b9cc3d5bc07ce7fffe0000000881eb77cff8f0667e6aaa5ce61eade03e73ffff0000000440f5bbe663faaa973987ab780f9cffe03effff80000002207addf330355ddf9cc3d5bc07ce7ff01f7fffc0000001103d6ef9981aaaa5ce61eade03e73ff98fbfffe0000000881eb77ccc0d5552e730f56f01f39ffc07dffff0000000440f5bbe6606aaa973987ab780f807fe03effff80000002207addf33035554b9cc0059c07ce7ff01f7fffc0000001103d6ef9981aaaa40661eade03e73ff80fbfffe0000000881eb77ccc0d1052a730f56f01f39ffc07dffff0000000440f5bbe66068300715552e730f56f01f39ffff80000002207addf33005554b9cc3d5bc07ce7ff01f7fffc0000001103d6eefad5a0ccfce61eade03e73ff80fbfffe0000000881eb75556ff0667e730f56f01f39ffc07dffff0000000440f5baaab468333f3987ab780f9cffe03effff80000002207add555a34199f9cc3d5bc07c03ff01f7fffc0000001103d6eaaad1a0ccfce6002ce03e73ff80fbfffe0000000881eb755568d06670330f56f01f39ffc07dffff0000000440f5baaab468300710667e730f56f01f39ffff80000002207add555a33e6606cc3d5bc07ce7ff01f7fffc0000001103d6eaaad020ccfce61eade03e73ff80fbfffe0000000881eb754440d0667e730f56f01f39ffc07dffff0000000440f5ba20a048333f3987ab780f9cffe03effff80000002207adccffe9c199f9aaa973c07ce7ff01f7fffc0000001103d6e67854a0ccfcddf5fbe03e73ff80fbfffe0000000881eb733c2a50667e6aeefcf01f39ffc07dffff0000000440f5b99e1528333f35552e780f9cffe03effff80000002207adccf0a94199f9aaa973c07c03ff01f7fffc0000001103d6e67854a0ccfcd55480e03e73ff80fbfffe0000000881eb733c2a50667e620a54f01f39ffc07dffff0000000440f5b99e1528333815552e780f9cffe03effff80000002207adccf0a94180388333f35552e780f9cffffc0000001103d6e678549f33035554b9e03e73ff80fbfffe0000000881eb733c2a4aaad1a0ccfcf01f39ffc07dffff0000000440f5b99e0128333f35552e780f9cffe03effff80000002207adca22004199f9cc3d5bc07ce7ff01f7fffc0,
0x1103d6f0667e6aaa40661eade03e01ff80fbfffe0000000881eb78333f355520330016701f39ffc07dffff0000000440f5bc199f9aaa873987ab780f9cffe03effff80000002207ade0ccfcd54038cc3d5bc07ce7ffa5fffffc0000001103d6f0667e6a0a5ce61eade03e73ff80fbfffe0000000881eb78333f34074e6aeefce61eadffc07dffff0000000440f5bc199f9a03a735552e730f56ffe03effff80000002207ade0ccfcc99fc0aaa973987ab780f9cffe03e000001103d6f0667e64c01f5554b9cc3d5bc07ce7fffe0000000881eb78333f31677e730f56f01f39ffc07dffff0000000440f5bc199f98a2973987ab780f9cffe03effff80000002207ade0ccfcc41eadaaa973c07ce7ff01f7fffc0000001103d6f0667e620e54e61eade03e73ff80fbfffe0000000881eb78333f31052e730f56f01f39ffc07dffff0000000440f5bc199f98829539e7ff780f9cffe03effff80000002207ade0ccfcc414a9cc3d5bc07ce7ff01f7fffc0000001103d6f0667e620a54e61eade03e01ff80fbfffe0000000881eb78333f31052a730016701f39ffc07dffff0000000440f5bc199f9882901987ab780f9cffe03effff80000002207ade0ccfc5554b9cc3d5bc07ce7ff01f7fffc0000001103d6f0667c6aaa5ce61eade03e73ff80fbfffe0000000881eb78333d35552e730f56f01f39ffc07dffff0000000440f5bc199c0abbbf3987ab780f9cffe03effff80000002207ade0cce05554b9cf3fdbc07ce7ff01f7fffc0000001103d6f066702aaa5ce61eade03e73ff80fbfffe0000000881eb78333815552e730f56f01f00ffc07dffff0000000440f5bc199c0aaa9739800b380f9cffe03effff80000002207ade0cce0555480cc3d5bc07ce7ff01f7fffc0000001103d6f06670220a54e61eade03e73ff80fbfffe0000000881eb78332735552e730f56f01f39ffc07dffff0000000440f5bc198b9aaa973987ab780f9cffe03effff80000002207ade0c01c55ddf9cc3d5bc07ce7ff01f7fffc0000001103d6f0600e2aaa5ce61eade03e73ffe7fffffe0000000881eb78300715552e6aeefce61eade03e73ffff0000000440f5bc180388333f35777e730f56f01f39ffff80000002207ade0c01c4199f9aba973987ab780f9cffffc0000001103d6f0600e20ccfcd554b9cc3d5bc67ce7fffe0000000881eb78300710667e6aaa5ce61eade03e73ffff0000000440f5bc180388333f35552e730f56f01f00ffff80000002207ade0c01c4199f9aaa9739800b380f9cffffc0,
0x1103d6f0667e6aaa5ce61eade03e73ff80fbffa40000000881eb78333f35552e730f56f01f39ffc071ffff0000000440f5bc199f9aaa973987ab780f9cffe036ffff80000002207ade0ccfcd554b9cc3d5bc07ce7ff0167fffc0000001103d6f0667e6aaa5ce61eade03e73ff8003fffff000000881eb78333f35552e730f56f01f39f03f01ff80f800000440f5bc199f9aaa973987ab780f9cf18038ffff80000002207ade0ccfcd554b9cc3d5bc07ce3ff01f7fffc0000001103d6f0667e6aaa5ce61eade03e63ff80fbfffe0000000881eb78333f35552e730f56f01f29ffc07dffff0000000440f5bc199f9aaa973987ab780f807fff3effff80000002207ade0ccfcd554b9cc3d5bc07c03ff01f7ffff9000001103d6f0667e6aaa5ce61eade03e01ff80fbffff6800000881eb78333f35552e730f56f01f00ffc07dffff0000000440f5bc199f9aaa973987ab780f807fe000ffc07c000002207ade0ccfcd554b9cc3d5bc064e7ff01f7fffc0000001103d6f0667e6aaa5ce61eade00071fffcfffffe0000000881eb78333f35552e730f56ee1e80e03e73ff80f800000440f5bc199f9aaa973987ab73c01e701f39ffff80000002207ade0ccfcd554b9cc3d59c07ce7ff01f7fffc0000001103d6f0667e6aaa5ce61ea5e03e73ff80fbfffe0000000881eb78333f35552e730f40701f39ffc07dffffb400000440f5bc199f9aaa9739878b780f9cffe03effff80000002207ade0ccfcd554b9cc315bc07ce7ff01f7fffc0000001103d6f0667e6aaa5ce614ade03e73ff80fbfffe0000000881eb78333f35552e730016761f3dffc07dffff0000000440f5bc199f9aaa9739800b380f9cffff3fffff80000002207ade0ccfcd554b9cc0059c07ce7fff5fffffc0000001103d6f0667e6aaa5ce6002ce03e73ffd2fffffe0000000881eb78333f35552e730016701f39ffc07dffff0000000440f5bc199f9aaa9739800b380f9cffe000ffff80000002207ade0ccfcd554b9cc0059c07c03ff01f7fffc0000001103d6f0667e6aaa5ce01e29ec3f7bff80fbfffe0000000881eb78333f35552e6eaf40661eade03e73ff80f800000440f5bc199f9aaa9735700e330f56f01f39ffff80000002207ade0ccfcd554b8cc3d5bc07ce7ff01f7fffc0000001103d6f0667e6aaa58e61eade03e73ff80fbfffe0000000881eb78333f35552a730f56f01f39ffc07dffff0000000440f5bc199f9aaa901987ab780f9cfff4beffff80000002207ade0ccfcd55480cc3d5bc07ce7ff01f7fffc0,
0x1103d6f5552e730f56f01f39e333f3ff80fbfffe0000000881eb7aaa973987ab73ccfef01f39ffc07dffff0000000440f5bd554b9cc00599e67f780f9cffe03effff80000002207ade8cefcd554b9cc3d5bc07ce7ff01f7fffc0000001103d6f267ffeaeefce61eade03e73ff80fbfffe0000000881eb79333ff5552e730f56f01f39ffc07dffff0000000440f5bc59df9aaa973987ab780f9cffe03effff80000002207ade20a54c59df9cc3d5bc07ce7ff01f7fffc0000001103d6f0677e6aaa5ce61eade03e73ff80fbfffe0000000881eb78333ff5552e730f56f01f39ffc07dffff0000000440f5bc199f9cc3d5bc07ce7aaa5cffe03effff80000002207ade0ccfce61eadd777ffc07ce7ff01f7fffc0000001103d6f0667e6efafde61eade03e73ff80fbfffe0000000881eb78333f37552ff30f56f01f39ffc07dffff0000000440f5bc199f9abbbf3987ab780f9cffe03effff80000002207ade0ccfcd5ddf9cc3d5bc07c03ff01f7fffc0000001103d6f0667e6aeefce6002ce03e73ff80fbfffe0000000881eb78333f357770330f56f01f39ffc07dffff0000000440f5bc199f9aba973987ab780f9cffe03effff80000002207ade0ccfcd5c038abbbf3987ab780f9cffffc0000001103d6f0667e6aaedce61eade03e73ff80fbfffe0000000881eb78333f35572e730f56f01f39ffc07dffff0000000440f5bc199f9aaa97f987ab780f9cffe03effff80000002207ade0ccfcd554b9e03e73d87eb7ff01f7fffc0000001103d6f0667e6aaa5cf01f00ec3f5bff80fbfffe0000000881eb78333f35552e770f56f01f39ffc07dffff0000000440f5bc199f9aaa9739e7fb780f9cffe03effff80000002207ade0ccfcd554b9cc3fdbc07ce7ff01f7fffc0000001103d6f0667e6aaa5ce61eadf03e7fff80fbfffe0000000881eb78333f35552e730f56f61f3dffc07dffff0000000440f5bc199f9aaa973987ab78cf9cffe03effff80000002207ade0ccfcd554b9cc3d5bc07cffff01f7fffc0000001103d6f0667e6aaa5ce61eade03e73fffcfbfffe0000000881eb78333f35552e730f56f01f39fffd7dffff0000000440f5bc199f9aaa973987ab780f9cfff4beffff80000002207ade0ccfcd554b9cc3d5bc07ce7ff31f7fffc0000001103d6f0667e6aaa5ce61eade03e73ff80fbfffe0000000881eb78333f35552e730f56f01f39ffc07dfffc0000000440f5bc199f9aaa973987ab780f9cffe03efffd00000002207ade0ccfcd554b9cc3d5bc07ce7ff01f7ff9c0,
0x80003f103d6f0667e6aaa40661eade03e73ff80fbfffe040001f881eb78333815552e730f56f01f39ffc07dffff020000fc4001b4199f9aaa973987ab780f9cffe03effff8100007c207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0800039103d6f0667e6aaa5ce61eade03e73ff80fbfffe040001b881eb78333f35552e730f56f01f39ffc07dffff020000c040f5bc199f9aaa973987ab780f9cffe03effff810000602000da0ccfcd554b9cc3d5bc07ce7ff01f7fffc080002d103d6f0667e6aaa5ce61eade03e73ff80fbfffe0400012081eb78333f35552e730f56f01f39ffc07dffff0200009040f5bc199f9aaa9739800b380f9cffe03effff810000482000da0ccfcd554b9cc3d5bc07ce7ff01f7fffc0800012103d6f0667e6aaa5ce61eade03e73ff80fbfffe0400004081eb78333f35552e730f56f01f39ffc07dffff0200001840f5bc199f9aaa973987ab780f9cffe03effff81000002207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc00000018333f35777e730f56f01f39efc291ff80fbfffe0000000c199f9aaa973987ab780f9cf81fb7ffc07dffff000000060ccfcd554b9cc3d5bc07ce7bffe4ffe03effff800000030667e6aaa5ce61eade03e73df8523ff01f7fffc00000018333f35552e730f56f01f39efc011ff80fbfffe0000000c199f9aaa973987ab780f80781fb7ffc07dffff000000060ccfcd554b9cc3d5bc07c03bf0a47fe03effff800000030667e6aaa5ce61eaddc3d6fc07ce7ff01f7fffc00000018333f35552e730016701f39efc291ff80fbfffe0000000c199f9aaa973757adf30f56f01f39ffc07dffff000000060ccfcd55480cc3d5bc07ce7bf0a47fe03effff800000030667e6aaa405d5eb7cc3d5bc07ce7ff01f7fffc00000018333f3267fdeaaa5ce61eade03e73ff80fbfffe0000000c199f9882953987ab780f9cf7e148ffc07dffff000000060cce05554b9cc3d5bc07ce7bf0a47fe03effff800000030667024cffbd554b9cc3d5bc07ce7ff01f7fffc00000018300710667e6aaa5ce61eade03e73df8523fffe0000000be6606aaa973987ab780f9cf7e148ffc07dffff00000005555a34199f9cc3d5bc07ce7bf0a47fe03effff8000000267854a0ccfcd554b9e03e73df8523ff01f7fffc00000011fc18d0667e6aaa5ce61eadefc291ff80fbfffe0000000881ff78333f35552e730f56f01f39ffc07dffff0000000440f5bd5ddf9cc3d5bc07ce78cffcffe03effff80000002207adeaeefce61eadcf3ffbc07ce7ff01f7fffc0,
0x8019c1103d6f0667e6aaa5ce61eade03e73ff80fbfffe0400c58881eb78333f35777e730f56f01f39ffc07dffff020062c440f5bc199f9aab973987ab780f9cffe03effff81003162207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc08018b1103d6f0667e6aaa5ce61eade03e01ff80fbfffe0400c58881eb78333f35552e730016701f39ffc07dffff020062c440f5bc199f9aaa901987ab780f9cffe03effff81003162207ade0cce05554b9cc3d5bc07ce7ff01f7fffc08018b110006d0667e6aaa5ce61eade03e73ff80fbfffe0400c50881eb78333f35552e730f56f01f39ffc07dffff0200620040f5bc199f9aaa973987ab780f9cffe03effff81003100207ade0cce05554b9cc3d5bc07ce7ff01f7fffc0801831103d6f0667e6aaa5ce61eade03e73ff80fbfffe0400a58881eb7833bf35552e730f56f01f39ffc07dffff020052c440f5bc199f9babd7f987ab780f9cffe03effff81002962207ade0ccfcd5ddf9cc3d5bc07ce7ff01f7fffc08014b1103d6f0667e6aaa5ce61eade03e73ff80fbfffe0400a58881eb78333f35552e730f56f01f00ffc07dffff020052c440f5bc199f9aaa9739800b380f9cffe03effff81002962207ade0ccfcd55480cc3d5bc07ce7ff01f7fffc08014b1103d6f0667e6aa01c661eade03e73ff80fbfffe0400a58881eb78333815552e730f56f01f39ffc07dffff020052c44001b4199f9aaa973987ab780f9cffe03effff81002942207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0801481103d6f0667e6aaa5ce61eade03e73ff80fbfffe0400a40081eb78333f35552e730f56f01f39ffc07dffff0200520040f5bc199f9aaa901987ab780f9cffe03effff81002862207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc08010b1103d6f0667e6aaa5ce61eade03e73ff80fbfffe04005a0081eb78333f35552e730f56f01f39ffc07dffff0200180040f5bc199f9aaa973987ab780f9cffe03effff81000280207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc08000c0103d6f0667e6aaa5ce61eade03e73ff80fbfffe040001f881eb78333ff5552e730f56f01f39ffc07dffff020000fc40f5bc199f9abbbf3987ab780f9cffe03effff8100007e207ade0ccfcd554bfcc3d5bc07ce7ff01f7fffc080003f103d6f0667e6aaa5ce61eade03e7fff80fbfffe040001f881eb78333f35552e730f56f01f39ffc07dffff020000fc40f5bc199f9aaa973987ab780f807fe03effff8100007e207ade0ccfcd554b9cc0059c07ce7ff01f7fffc0,
0x801fc1103d6f0667e6aeefce61eade03e73ff80fbfffe0400fe0881eb78333f35552e730ff6f01f39ffc07dffff02007f0440f5bc199f9aaa973987ab780f9cffe03effff81003f82207ade0ccfcd554b9cc3d5bc07c03ff01f7fffc0801fc1103d6f0667e6aaa5ce6002ce03e73ff80fbfffe0400fe0881eb78333f355520330f56f01f39ffc07dffff02007f0440f5bc199c0aaa973987ab780f9cffe03effff81003f822000da0ccfcd554b9cc3d5bc07ce7ff01f7fffc0801fc0103d6f0667e6aaa5ce61eade03e73ff80fbfffe0400f80881eb78333f35552e730f56f01f39ffc07dffff02007ad440f5bc199f9aaa973987ab780f9cffe03effff81003d62207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0801ea58333f3267ffeaaa5ce61eade03e73ff80fbfffe0400f52881eb78333f35777e730f56f01f39ffc07dffff02007a9440f5bc199f9aaa973c07ce7b0fdeffe03effff81003d4a207ade0ccfcd554b9dc3d7fc07ce7ff01f7fffc0801ea5103d6f0667e6aaa5ce79ffde03e73ff80fbfffe0400f52881eb78333f35552e730f56f01f39ffc07dffff02007a9440f5bc199f9aaa973987ab780f807fe03effff81003d4a207ade0ccfcd554b9cc3d01c07ce7ff01f7fffc0801ea5103d6f0667e6aaa5ce6002ce03e73ff80fbfffe0400f52881eb78333f355520330f56f01f39ffc07dffff02007a9440f5bc199f98829535552e780f9cffe03effff81003d4a207ade0cce05554b9cc3d5bc07ce7ff01f7fffc0801ea5103d010667e6aaa5ce61eade03e73ff80fbfffe0400f528800368333f35552e730f56f01f39ffc07dffff02007a0440f5bc199f9aaa973987ab780f9cffe03effff81003d00207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0801e31103d6f0667e6aeefce61eade03e73ff80fbfffe0400f18881eb78333f35552e730f56f01f39ffc07dffff020078c440f5bc199f9aaa973987ab780f807fe03effff81003c62207ade0ccfcd554b9cc0059c07ce7ff01f7fffc0801e31103d6f0667e6aaa40661eade03e73ff80fbfffe0400f18881eb78333815552e730f56f01f39ffc07dffff020078c44001b4199f9aaa973987ab780f9cffe03effff81003c42207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0801e00103d6f0667e6aaa5ce61eade03e73ff80fbfffe0400f00081eb78333f35552e730f56f01f00ffc07dffff020072c440f5bc199f9abbbf3987ab780f9cffe03effff81003962207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0,
0x8800368333f35552e6eaa5fe61eade03e73ff80fbfffe044001b4199f9aaa9735777e730f56f01f39ffc07dffff022000da0ccfcd55480aaa973987ab780f9cffe03effff8110006d0667e6aa01c5554b9cc3d5bc07ce7ff01f7fffc08800368333f34050e6aaa5ce61eade03e73ff80fbfffe044001b4199f9933fff5552e730f56f01f39ffc07dffff022000da0ccfcc999ffaaa973987ab780f9cffe03effff8110006d0667e620a54d554b9cc3d5bc07ce7ff01f7fffc08800368333810667e6aaa5ce61eade03e73ff80fbfffe044001b4180388333f35552e730f56f01f39ffc07dffff022000da0885cc199f9aaa973987ab780f9cffe03effff8110006d0064e60ccfcd554b9cc3d5bc07ce7ff01f7fffc08800368031530667e6aaa5ce61eade03e73ff80fbfffe044001b3e66068333f35552e730f56f01f39ffc07dffff022000d9555a34199f9aaa973987ab780f9cffe03effff8110006c67854a0ccfcd554b9cc3d5bc07ce7ff01f7fffc08800361fc18d0667e6aaa5ce61eade03e73ff80fbfffe044001b081eb79333ff5552e730f56f01f39ffc07dffff022000d840f5bc199f9baa97f987ab780f9cffe03effff8110006c207ade0ccfcd5ddf9cc3d5bc07ce7ff01f7fffc0880036103d6f0667e6aaa5ce61eadf03e7fff80fbfffe044001b081eb78333f35552e730f56f01f39fffe7fffff022000d840f5bc199f9aaa973987ab780f9cffe03effff8110006c207ade0ccfcd554b9cc3d5bc07ce7ff0007fffc0880036103d6f0667e6aaa5ce61eade03e01ff80fbfffe044001b081eb78333f35552e730016701f39ffc07dffff022000d840f5bc199f9aaa901987ab780f9cffe03effff8110006c207ade0cce05554b9cc3d5bc07ce7ff01f7fffc0880036103d010667e6aaa5ce61eade03e73ff80fbfffe0440009081eb78333f35552e730f56f01f39ffc07dffff0220000040f5bc199f9aaa973987ab780f9cffe03effff811000002000da0ccfcd554b9cc3d5bc07ce7ff01f7fffc087e040103d6f0667e6aaa5ce61eade03e73ff80fbfffe0430042081eb78333f35552e730f56f01f39ffc07dffff0215020040f5bc199f9aaa973987ab780f9cffe03effff810302a0207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc08180c0103d6f0667e6aaa5ce61eade03e73ff80fbfffe04044a0081eb78333f35552e730f56f01f39ffc07dffff02007ffc40f5bc199f9aaa973987ab780f9cffe03effff81003f82207fde0ccfcd554b9cc3d5bc07ce7ff01f7fffc0,
0x881e80103d6f0667e6aaa5ce61eade03e73ff80fbfffe0440f40081eb78333f35552e730f56f01f00ffc07dffff02207a0040f5bc199f9aaa9739800b380f9cffe03effff81103d00207ade0ccfcd55480cc3d5bc07ce7ff01f7fffc0881e80103d6f066702aaa5ce61eade03e73ff80fbfffe0440f1bc199f9aaa973987ab780f9cffe03efffe7fffff022078dc40f5bc199f9aaa973987ab780f9cffe03effff8110316f0667e6aaa5ce61eade03e73ff80fbffcffffffc08818b7103d6f0667e6aaa5ce61eade03e73ff80fbfffe0440a5bc199f9aaa973987ab780f9cffe03effe97fffff022052dc40f5bc199f9aaa973987ab780f9cffe03effff8110140c207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0880606103d6f0667e6aaa5ce61eade03e73ff80fbfffe0440043081eb78333f35552e730f56f01f39ffc07dffff022000da0ccfcd554b9cc3d5bc07ce7ff01f7fffc0fffffd10006d0667e6aaa5ce61eade03e73ff80fbfffe07ffff98800368333f35552e730f56f01f39ffc07dffff03ffffbc4001b4199f9aaa973987ab780f9cffe03effff81ffffda2000da0ccfcd554b9cc3d5bc07ce7ff01f7fffc0ffffdb10006d0667e6aaa5ce61eade03e73ff80fbfff9fffffc08800368333f35552e730f56f01f39ffc07dfffafffffe044001b4199f9aaa973987ab780f9cffe03efff3ffffff022000da0ccfcd554b9cc3d5bc07ce7ff01f7ff4bfffff8110006d0667e6aaa5ce61eade03e73ff8003ff01f7fffc08800368333f35552e730f56f01f39f03f7fff80fbfffe044001b4199f9aaa973987ab780f9cf81f3fffc07dffff022000da0ccfcd554b9cc3d5bc07ce7bffe4ffe03effff8110006d0667e6aaa5ce61eade03e73df8523ff01f7fffc08800368333f35552e730f56f01f39eebd7bff80fbfffe044001b4199f9aaa973987ab780f9cf61fbdffc07dffff022000da0ccfcd554b9cc3d5bc07ce7aafdcffe03effff8110006d0667e6aaa5ce61eade03e73c67fe7ff01f7fffc08800368333f35552e730f56f01f00e03e73ff80fbfffe044001b4199f9aaa973987ab78001c701f39ffc07dffff022000da0ccfcd554b9cc3d5bb87aff80f9cffe03effff8110006d0667e6aaa5ce61eadcf3ffbc07ce7ff01f7fffc08800368333f35552e730f40661eade03e73ff80fbfffe044001b4199f9aaa9739800b330f56f01f39ffc07dffff022000da0ccfcd554b9c03c53987ab780f9cffe03effff8110006d0667e6aaa5cdd5ebfcc3d5bc07ce7ff01f7fffc0,
0x881eb733c2a50667e6aeefce61eade03e73ff80fbfffe0440f5b99e1528333f35552e730f56f01f39ffc07dffff02207adccf0a94199f9aaa973987ab780f807fe03effff81103d6e67854a0ccfcd554b9cc0059c07ce7ff01f7fffc0881eb733c2a50667e6aaa40661eade03e73ff80fbfffe0440f5b99e1528333f31052a730f56f01f39ffc07dffff02207adccf0a94199c0aaa973987ab780f9cffe03effff81103d6e6785020ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb733c0250667e6aaa5ce61eade03e73ff80fbfffe0440f5b9860028333f35552e730f56f01f39ffc07dffff02207adca22004199f9aaa973987ab780f9cffe03effff81103d6e511001f33034199f9cc3d5bc07ce7ff01f7fffc0881eb723c2810667e6aaa5ce61eade03e73ff80fbfffe0440f5b9140108333f35552e730f56f01f39ffc07dffff02207adc800884199f9aaa973987ab780f9cffe03effff81103d6e3fff1e0ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb71ffdef0667e6aaa5ce61eade03e73ff80fbfffe0440f5b8fe0ff8333f35552e730f56f01f39ffc07dffff02207adc7f07fc199f9aaa973987ab780f807fe03effff81103d6e3f831a0ccfcd5ddf9cc3d5bc07ce7ff01f7fffc0881eb71fc18d0667e6aaa5ce61eade03e73ff80fbfffe0440f5b8fe0c68333f35552e730f56f01f00ffc07dffff02207adc7f0634199f9aaa9739800b380f9cffe03effff81103d6e3f831a0ccfcd55480cc3d5bc07ce7ff01f7fffc0881eb71fc18d066702aaa5ce61eade03e73ff80fbfffe0440f5b8fe0c08333f35552e730f56f01f39ffc07dffff02207adc7f0034199f9aaa973987ab780f9cffe03effff81103d6e39801a0ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb715408d0667e6aaa5ce61eade03e73ff80fbfffe0440f5b89e0428333f35552e730f56f01f39ffc07dffff02207adc450a14199f9aaa973987ab780f9cffe03effff81103d6e207fde0ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb7103d7f0667e6aaa5ce61eade03e73ff80fbfffe0440f5b4199f9aaa973987ab780f9cffe03effff81fffffa207ad840f5bc199f9aaa973987ab780f9cffe03effff81103d62207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0881ea58333f35552e730f56f01f39ffc07dffff03ffff6c40f52881eb78333f35552e730f56f01f39ffc07dffff02207a0040f5bc199f9abbbf3987ab780f9cffe03effff81103d00207ade0ccfcd554b9dc3d5bc07ce7ff01f7fffc0,
0x881eb77cff8f0667e6aaa5ce61eade03e73ff80fbfffe0440f5bbe7eb78333f35552e730f56f01f39ffc07dffff02207addf331fc199f9aaa973987ab780f9cffe03effff81103d6ef998fe0cce05554b9cc3d5bc07ce7ff01f7fffc0881eb77ccc0d0667e6aeefce61eade03e73ff80fbfffe0440f5bbe66068333f35552e730f56f01f39ffc07dffff02207addf33034199f9aaa973987ab780f807fe03effff81103d6ef9981a0ccfcd554b9cc0059c07ce7ff01f7fffc0881eb77ccc0d0667e6aaa40661eade03e73ff80fbfffe0440f5bbe66068333815552e730f56f01f39ffc07dffff02207addf33004199f9aaa973987ab780f9cffe03effff81103d6ef9801a0ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb777d6ad0667e6aaa5ce61eade03e73ff80fbfffe0440f5bb660008333f35552e730f56f01f39ffc07dffff02207add803004199f9aaa973987ab780f9cffe03effff81103d6ebfaf1a0ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb7557fef0667e6aaa5ce61eade03e73ff80fbfffe0440f5baabfc78333f35552e730f56f01f39ffc07dffff02207add555bfc199f9aaa973987ab780f9cffe03effff81103d6eaaadfe0ccfcd55480cc3d5bc07ce7ff01f7fffc0881eb755568d0667e6aeefce61eade03e73ff80fbfffe0440f5baaab468333f35552e730f56f01f39ffc07dffff02207add555a34199f9aaa973987ab780f807fe03effff81103d6eaaad1a0ccfcd554b9cc0059c07ce7ff01f7fffc0881eb755568d0667e6aaa40661eade03e73ff80fbfffe0440f5baaab468333815552e730f56f01f39ffc07dffff02207add555a04199f9aaa973987ab780f9cffe03effff81103d6eaa801a0ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb754440d0667e6aeefce61eade03e73ff80fbfffe0440f5baa22068333f35552e730f56f01f39ffc07dffff02207add303024199f9aaa973987ab780f9cffe03effff81103d6e8a85020ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb74414090667e6aaa5ce61eade03e73ff80fbfffe0440f5ba00b008333f35552e730f56f01f39ffc07dffff02207adcff0eb4199f9aaa973987ab780f9cffe03effff81103d6e67ffde0ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb733ffa70667e6aaa5ce61eade03e73ff80fbfffe0440f5b99ffd38333f35552e730016701f39ffc07dffff02207adccf0bfc199f9aaa973987ab780f9cffe03effff81103d6e67854a0ccfcddf5fbcc3d5bc07ce7ff01f7fffc0,
0x881eb78221010667e6aaa5ce61eade03e73ff80fbfffe0440f5bc110808333f355520330f56f01f39ffc07dffff02207ade088404199c0aaa973987ab780f9cffe03effff81103d6f0400e20ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb7803e730667e6aaa5ce61eade03e73ff80fbfffe0440f5bc01ead8333f35552e730f56f01f39ffc07dffff02207ade00cdcc199f9aaa973987ab780f9cffe03effff81103d6f0064e64cfffd554b9cc3d5bc07ce7ff01f7fffc0881eb78032730667e6aeefce61eade03e73ff80fbfffe0440f5bc019398333f35576e730f56f01f39ffc07dffff02207ade00c9cc199f9aaa973987ab780f9cffe03effff81103d6f0064e60ccfcd554b9cc3d5bc07c03ff01f7fffc0881eb78032730667e6aaa5ce6002ce03e73ff80fbfffe0440f5bc019398333f355520330f56f01f39ffc07dffff02207ade00c9cc199f9a028735552e730f56ffe03effff81103d6f0064e60cce05554b9cc3d5bc07ce7ff01f7fffc0881eb78032730600e2aaa5ce61eade03e73ff80fbfffe0440f5bc019008333f35552e730f56f01f39ffc07dffff02207ade00c804199f9aaa973987ab780f807fe03effff81103d6f0064020cce05554b9cc3d5bc07ce7ff01f7fffc0881eb78031730667e6aaa5ce61eade03e73ff80fbfffe0440f5bc018a98333f35777e730f56f01f39ffc07dffff02207ade00c54c199f9aab973987ab780f9cffe03effff81103d6f0062a60ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb78031530667e6aaa5ce61eade03e01ff80fbfffe0440f5bc018a98333f35552e730016701f39ffc07dffff02207ade00c54c199f9aaa901987ab780f9cffe03effff81103d6f0062a60cce05554b9cc3d5bc07ce7ff01f7fffc0881eb78031010667e6aaa5ce61eade03e73ff80fbfffe0440f5bc018808333815552e730f56f01f39ffc07dffff02207ade00c14c199f9aaa973987ab780f9cffe03effff81103d6f0050a60ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb78021530667e6aaa5ce61eade03e73ff80fbfffe0440f5bc010398333f35552e730f56f01f39ffc07dffff02207ade0001c4199f9aaa973987ab780f9cffe03effff81103d6f0000a20ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb78000510667e6aaa5ce6002ce03e73ff80fbfffe0440f5bbfe7568333f35552e730f56f01f39ffc07dffff02207addff3634199f9aaa973987ab780f9cffe03effff81103d6efbbd1a0ccfcd554b9cc3d5bc07ce7ff01f7fffc0,
0x881eb78333815552e700f14e61eade03e73ff80fbfffe0440f5bc199c0aaa973757aff30f56f01f39ffc07dffff02207ade0cce05554b9abbbf3987ab780f9cffe03effff81103d6f066702aaa405554b9cc3d5bc07ce7ff01f7fffc0881eb78333815500e2aaa5ce61eade03e73ff80fbfffe0440f5bc199c0a028735552e730f56f01f39ffc07dffff02207ade0cce0499fffaaa973987ab780f9cffe03effff81103d6f0667024cffbd554b9cc3d5bc07ce7ff01f7fffc0881eb78333811052a6aaa5ce61eade03e73ff80fbfffe0440f5bc199c08333f35777e730f56f01f39ffc07dffff02207ade0cce04199f9aaa9739e7fb780f9cffe03effff81103d6f0667020ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb78333810667e6aaa5ce61eade03e01ff80fbfffe0440f5bc199c08333f35552e730016701f39ffc07dffff02207ade0cce04199f9aaa901987ab780f9cffe03effff81103d6f0664e6aaa5ce61eade03e73ff80fbfff9fffffc0881eb78332730667e6aaa5ce61eade03e73ff80fbfffe0440f5bc198b98333f35552e730f56f01f39ffc07dffff02207ade0c85cc199f9aaa973987ab780f9cffe03effff81103d6f0605220ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb78300715552e6aeefce61eade03e73ff80fbfffe0440f5bc180388333f35777e730f56f01f39ffc07dffff02207ade0c01c4199f9aba973987ab780f9cffe03effff81103d6f0600e20ccfcd554b9cc3d5bc67ce7ff01f7fffc0881eb78300710667e6aaa5ce61eade03e73ff80fbfffe0440f5bc180388333f35552e730f56f01f00ffc07dffff02207ade0c01c4199f9aaa9739800b380f9cffe03effff81103d6f0600e20ccfcd55480cc3d5bc07ce7ff01f7fffc0881eb7830071066702aaa5ce61eade03e73ff80fbfffe0440f5bc180008333f35552e730f56f01f39ffc07dffff02207ade0c0004199c0aaa973987ab780f9cffe03effff81103d6f0466e60ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb78231730667e6aaa5ce61eade03e73ff80fbfffe0440f5bc114b98333f35552e730f56f01f39ffc07dffff02207ade0885cc199f9abbbf3987ab780f9cffe03effff81103d6f0442e60ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb78221730667e6aaa5ce61eade03e01ff80fbfffe0440f5bc110b98333f35552e730016701f39ffc07dffff02207ade0885cc199f9aaa901987ab780f9cffe03effff81103d6f0442e60cce05554b9cc3d5bc07ce7ff01f7fffc0,
0x881eb78333f31052a6aaa40661eade03e73ff80fbfffe0440f5bc199f98829535500e330f56f01f39ffc07dffff02207ade0ccfcc414a9a02873987ab780f9cffe03effff81103d6f0667e620a405554b9cc3d5bc07ce7ff01f7fffc0881eb78333f3105202aaa40661eade03e73ff80fbfffe0440f5bc199f98800515552e730f56f01f39ffc07dffff02207ade0ccfcc40028aaa9739800b380f9cffe03effff81103d6f0667e60cffed554b9cc3d5bc07ce7ff01f7fffc0881eb78333f3067fe6aaa5ce61eade03e73ff80fbfffe0440f5bc199f9833bf35552e730f56f01f39ffc07dffff02207ade0ccfcc199ffaaa973987ab780f9cffe03effff81103d6f0667e2aaa5ce61eade03e73ff80fbfffe07ffffe881eb78333f10667e6aaa5ce61eade03e73ff80fbfffe0440f5bc199f1aaa973987ab780f9cffe03effff81ffffde207ade0ccf8c199f9aaa973987ab780f9cffe03effff81103d6f0667a6aaa5ce61eade03e73ff80fbfffe07fffed881eb78333d30667e6aaa5ce61eade03e73ff80fbfffe0440f5bc199c0aaa973987ab780f9cffe03effff81fffffa207ade0cce05554b9cc3d5bc07ce7ff01f7fffc0fffff3103d6f066702aaa5ce61eade03e73ff80fbfffe07ffff7881eb78333815552e730f56f01f39ffc07dffff03ffff6c40f5bc199c0aaa973987ab780f9cffe03efffe7fffff02207ade0cce05554b9cc3d5bc07ce7ff01f7ffebfffff81103d6f066702aaa5ce61eade03e73ff80fbffcffffffc0881eb78333815552e730f56f01f39ffc07dffe7fbfffe0440f5bc199c0aaa973987ab780f9cffe03effe97fffff02207ade0cce05554b9cc3d5bc07ce7ff0007fe03effff81103d6f066702aaa5ce61eade03e73e07effff01f7fffc0881eb78333815552e730f56f01f39efc291ff80fbfffe0440f5bc199c0aaa973987ab780f9cf75ebdffc07dffff02207ade0cce05554b9cc3d5bc07ce7b0fdeffe03effff81103d6f066702aaa5ce61eade03e73d57ee7ff01f7fffc0881eb78333815552e730f56f01f39e33ff3ff80fbfffe0440f5bc199c0aaa973987ab780f80701f39ffc07dffff02207ade0cce05554b9cc3d5bc000e380f9cffe03effff81103d6f066702aaa5ce61eaddc3d7fc07ce7ff01f7fffc0881eb78333815552e730f56e79ffde03e73ff80fbfffe0440f5bc199c0aaa973987ab73cff6f01f39ffc07dffff02207ade0cce05554b9cc3d01987ab780f9cffe03effff81103d6f066702aaa5ce6002ccc3d5bc07ce7ff01f7fffc0,
0x881eb78333f34050e6aeefce61eade03e73ff80fbfffe0440f5bc199f9a028735552e730f56ffe03efffe7fffff02207ade0ccfcd01439aaa973987ab780f9cffe03effff81103d6f0667e680a1cd554b9cc3d5bc07c03ff01f7fffc0881eb78333f34050e6aaa5ce6002ce03e73ff80fbfffe0440f5bc199f9a0287355520330f56f01f39ffc07dffff02207ade0ccfcd01439aa8071987ab780f9cffe03effff81103d6f0667e680a005554b9cc3d5bc07ce7ff01f7fffc0881eb78333f3405002aaa5ce61eade03e01ff80fbfffe0440f5bc199f9a0280155520330f56f01f39ffc07dffff02207ade0ccfcd00038aaa973987ab780f9cffe03effff81103d6f0667e67fcffd554b9cc3d5bc07ce7ff01f7fffc0881eb78333f3307afeaaa5ce61eade03e73ff80fbfffe0440f5bc199f9933fff5777e730f56f01f39ffc07dffff02207ade0ccfcc99fffaaa973987ab780f9cffe03effff81103d6f0667e64cfffd554b9cc3d5bc07c03ff01f7fffc0881eb78333f3267ffeaaa5ce6002ce03e73ff80fbfffe0440f5bc199f9933fff55520330f56f01f39ffc07dffff02207ade0ccfcc99ff9aaa973987ab780f9cffe03effff81103d6f0667e64cffbd554b9cc3d5bc07ce7ff01f7fffc0881eb78333f3267f02aaa5ce61eade03e73ff80fbfffe0440f5bc199f9933d7f5552e730f56f01f39ffc07dffff02207ade0ccfcc999ffaaa973987ab780f9cffe03effff81103d6f0667e64c01f5554b9cc3d5bc07ce7ff01f7fffc0881eb78333f3247afeaaa5ce61eade03e73ff80fbfffe0440f5bc199f9903f7f5552e730f56f01f39ffc07dffff02207ade0ccfcc81ebfaaa973987ab780f9cffe03effff81103d6f0667e62cefcd554b9cc3d5bc07ce7ff01f7fffc0881eb78333f31452e6aaa5ce61eade03e73ff80fbfffe0440f5bc199f9883d5b5552e730f56f01f39ffc07dffff02207ade0ccfcc41eadaaa973757aff80f9cffe03effff81103d6f0667e620e54d5ddf9cc3d5bc07ce7ff01f7fffc0881eb78333f31072a6aaa5ce61eade03e73ff80fbfffe0440f5bc199f98829735552e730f56f01f39ffc07dffff02207ade0ccfcc414a9babd7f987ab780f9cffe03effff81103d6f0667e620a54d5ddf9cc3d5bc07ce7ff01f7fffc0881eb78333f31052a6aaa5cf01f39ffc07dffff03ffff6c40f5bc199f98829535552e730f56f01f39ffc07dffff02207ade0ccfcc414a9aaa973987ab780f807fe03effff81103d6f0667e620a54d554b9cc0059c07ce7ff01f7fffc0,
0x881eb78333f355520330f56f01f39eebd7bff80fbfffe0440f5bc199f9aaa901987ab780f9cf75eadffc07dffff02207ade0ccfcd55480cc3d5bc07ce7b0fdeffe03effff81103d6f0667e6aaa40661eade03e73d57ee7ff01f7fffc0881eb78333f355520330f56f01f39e33ff3ff80fbfffe0440f5bc199f9aaa901987ab780f80701f39ffc07dffff02207ade0ccfcd55480cc3d5bc000e380f9cffe03effff81103d6f0667e6aaa40661eaddc3d7fc07ce7ff01f7fffc0881eb78333f355520330f56e79ffde03e73ff80fbfffe0440f5bc199f9aaa901987a0330f56f01f39ffc07dffff02207ade0ccfcd55480cc0059987ab780f9cffe03effff81103d6f0667e6aaa40601e29cc3d5bc07ce7ff01f7fffc0881eb78333f3555202eaf5fe61eade03e73ff80fbfffe0440f5bc199f9aaa901757adf30f56f01f39ffc07dffff02207ade0ccfcd55480abbbf3987ab780f9cffe03effff81103d6f0667e6aaa405554b9cc3d5bc07ce7ff01f7fffc0881eb78333f3555202aaa5ce61eade03e01ff80fbfffe0440f5bc199f9aaa9015552e730016701f39ffc07dffff02207ade0ccfcd55439cc3d5bc07ce7ff01f7fff3fffff81103d6f0667e6aaa1cd554b9cc3d5bc07ce7ff01f7fffc0881eb78333f35542e6aaa5ce61eade03e73ff80fbfffe0440f5bc199f9aa8071987ab780f9cffe03effe97fffff02207ade0ccfcd54038abbbf3987ab780f9cffe03effff81103d6f0667e6aa01c5554b9cc3d5bc07ce7ff01f7fffc0881eb78333f35500e2aaa5ce61eade03e01ff80fbfffe0440f5bc199f9aa80715552e730016701f39ffc07dffff02207ade0ccfcd54038aaa901987ab780f9cffe03effff81103d6f0667e6aa0045554b9cc3d5bc07ce7ff01f7fffc0881eb78333f3550002aaa5ce61eade03e73ff80fbfffe0440f5bc199f9aa800155520330f56f01f39ffc07dffff02207ade0ccfcd414b9cc3d5bc07ce7b0fdeffe03effff81103d6f0667e6a0a5cd554b9cc3d5bc07ce7ff01f7fffc0881eb78333f34677e6aaa5ce61eade03e73ff80fbfffe0440f5bc199f9a229735552e730f56f01f39ffc07dffff02207ade0ccfcd01e39aaa973987ab780f9cffe03effff81103d6f0667e680e9cd5ddf9cc3d5bc07ce7ff01f7fffc0881eb78333f34074e6aaa5ce61eade03e73ff80fbfffe0440f5bc199f9a03a735552e6aeefce61eadffc07dffff02207ade0ccfcd014b9aaa973987ab780f9cffe03effff81103d6f0667e680a1cdd5ebfcc3d5bc07ce7ff01f7fffc0,
0x881eb78333f35552e6eaf5fe61eade03e01ff80fbfffe0440f5bc199f9aaa973757aff30016701f39ffc07dffff02207ade0ccfcd554b9babd73987ab780f9cffe03effff81103d6f0667e6aaa5cdd5eb7cc3d5bc07ce7ff01f7fffc0881eb78333f35552e6eaf40661eade03e73ff80fbfffe0440f5bc199f9aaa9737552ff30f56f01f39ffc07dffff02207ade0ccfcd554b9ba807d987ab780f9cffe03effff81103d6f0667e6aaa5cd9f9fbcc3d5bc07ce7ff01f7fffc0881eb78333f35552e6c0f5fe61eade03e73ff80fbfffe0440f5bc199f9aaa9735777e730f56f01f39ffc07dffff02207ade0ccfcd554b9abbbf3987ab780f807fe03effff81103d6f0667e6aaa5cd5ddf9cc0059c07ce7ff01f7fffc0881eb78333f35552e6aeee0661eade03e73ff80fbfffe0440f5bc199f9aaa9735767e730f56f01f39ffc07dffff02207ade0ccfcd554b9aba973987ab780f9cffe03effff81103d6f0667e6aaa5cd5c038cc3d5bc07ce7ff01f7fffc0881eb78333f35552e6aaffce61eade03e73ff80fbfffe0440f5bc199f9aaa973557af730f56f01f39ffc07dffff02207ade0ccfcd554b9aabd73987ab780f9cffe03effff81103d6f0667e6aaa5cd55db9cc3d5bc07ce7ff01f7fffc0881eb78333f35552e6aae5ce61eade03e73ff80fbfffe0440f5bc199f9aaa9735552ff30f56f01f39ffc07dffff02207ade0ccfcd554b8cc3d5bc07ce7ff01f7fffc0fffffd103d6f0667e6aaa5c5554b9cc3d5bc07ce7ff01f7fffc0881eb78333f35552c730f56f01f39ffc07dffff03ffffbc40f5bc199f9aaa9635552e730f56f01f39ffc07dffff02207ade0ccfcd554a9cc3d5bc07ce7ff01f7fffc0ffffdb103d6f0667e6aaa54d554b9cc3d5bc07ce7ff01f7fffc0881eb78333f355520330f56f01f39ffc07dffff03fffff440f5bc199f9aaa901987ab780f9cffe03effff81ffffe6207ade0ccfcd55480cc3d5bc07ce7ff01f7fffc0ffffef103d6f0667e6aaa40661eade03e73ff80fbfffe07fffed881eb78333f355520330f56f01f39ffc07dfffcfffffe0440f5bc199f9aaa901987ab780f9cffe03efffd7fffff02207ade0ccfcd55480cc3d5bc07ce7ff01f7ff9ffffff81103d6f0667e6aaa40661eade03e73ff80fbffa5fffffc0881eb78333f355520330f56f01f39ffc07dffd2fbfffe0440f5bc199f9aaa901987ab780f9cffe000ffc07dffff02207ade0ccfcd55480cc3d5bc07ce7c0fdfffe03effff81103d6f0667e6aaa40661eade03e73df8523ff01f7fffc0,
0x881eb78333f35552e730016701f39ffc07dffd2fffffe0440f5bc199f9aaa9739800b380f9cffe000ffc07dffff02207ade0ccfcd554b9cc0059c07ce7c0fdfffe03effff81103d6f0667e6aaa5ce6002ce03e73df8523ff01f7fffc0881eb78333f35552e730016701f39eebd7bff80fbfffe0440f5bc199f9aaa9739800b380f9cf754bdffc07dffff02207ade0ccfcd554b9cc0059c07ce7b0fdeffe03effff81103d6f0667e6aaa5ce6002ce03e73d87cf7ff01f7fffc0881eb78333f35552e730016701f39eabf73ff80fbfffe0440f5bc199f9aaa9739800b380f9cf19ff9ffc07dffff02207ade0ccfcd554b9cc0059c07c0380f9cffe03effff81103d6f0667e6aaa5ce6002ce00071c07ce7ff01f7fffc0881eb78333f35552e7300166e1ebfe03e73ff80fbfffe0440f5bc199f9aaa9739800b33cffef01f39ffc07dffff02207ade0ccfcd554b9cc00599e67f780f9cffe03effff81103d6f0667e6aaa5ce6002ccc3d5bd87cf7ff01f7fffc0881eb78333f35552e730016661eade03e73ff80fbfffe0440f5bc199f9aaa9739800b330f56f01f39ffc001ffff02207ade0ccfcd554b9cc0059987ab780f807fe03effff81103d6f0667e6aaa5ce6002ccc3d01c07ce7ff01f7fffc0881eb78333f35552e730004661eade03e73ff80fbfffe0440f5bc199f9aaa97398000330f56f01f39ffc07dffff02207ade0ccfcd554b9cc00019800b380f9cffe03effff81103d6f0667e6aaa5ce41ea9cc3d5bc07ce7ff01f7fffc0881eb78333f35552e70cffce61eade03e73ff80fbfffe0440f5bc199f9aaa973807ce730f56f01f39ffc07dffff02207ade0ccfcd554b9c03d5b987ab780f9cffe03effff81103d6f0667e6aaa5ce01ea9cc3d5bc07ce7ff01f7fffc0881eb78333f35552e700f1ce61eade03e73ff80fbfffe0440f5bc199f9aaa9738078a730f56f01f39ffc07dffff02207ade0ccfcd554b9c03c53987ab780f807fe03effff81103d6f0667e6aaa5ce01e29cc0059c07ce7ff01f7fffc0881eb78333f35552e700f00661eade03e73ff80fbfffe0440f5bc199f9aaa97380780330f56f01f00ffc07dffff02207ade0ccfcd554b9c00051987ab780f9cffe03effff81103d6f0667e6aaa5ce00028cc0059c07ce7ff01f7fffc0881eb78333f35552e6ffa7fe61eade03e73ff80fbfffe0440f5bc199f9aaa97377d7ef30f56f01f39ffc07dffff02207ade0ccfcd554b9bbbfff987ab780f9cffe03effff81103d6f0667e6aaa5cdd5ebfcc3d5bc07ce7ff01f7fffc0,
0x881eb78333f35552e730f56ee1eade03e73ff80fbfffe0440f5bc199f9aaa973987ab770f40701f39ffc07dffff02207ade0ccfcd554b9cc3d5bb800fb80f9cffe03effff81103d6f0667e6aaa5ce61eadd777ffc07ce7ff01f7fffc0881eb78333f35552e730f56e81ebfe03e73ff80fbfffe0440f5bc199f9aaa973987ab73cffef01f39ffc07dffff02207ade0ccfcd554b9cc3d5b9e7ff780f807fe03effff81103d6f0667e6aaa5ce61eadcf3ff3c07ce7ff01f7fffc0881eb78333f35552e730f56e79fede03e73ff80fbfffe0440f5bc199f9aaa973987ab73cfe0701f39ffc07dffff02207ade0ccfcd554b9cc3d5b9e7af780f9cffe03effff81103d6f0667e6aaa5ce61eadcf33fbc07ce7ff01f7fffc0881eb78333f35552e730f56e7803ce03e73ff80fbfffe0440f5bc199f9aaa973987ab738f5ef01f39ffc07dffff02207ade0ccfcd554b9cc3d5b987fb780f9cffe03effff81103d6f0667e6aaa5ce61eadcc3f7bc07ce7ff01f7fffc0881eb78333f35552e730f56e61ebfe03e73ff80fbfffe0440f5bc199f9aaa973987ab730f5ef01f39ffc07dffff02207ade0ccfcd554b9cc3d59c07ce7ff01f7fffc0fffffd103d6f0667e6aaa5ce61eaccc3d5bc07ce7ff01f7fffc0881eb78333f35552e730f54e61eade03e73ff80fbfffe0440f5bc199f9aaa973987a9780f9cffe03effff81ffffde207ade0ccfcd554b9cc3d4b987ab780f9cffe03effff81103d6f0667e6aaa5ce61e80e03e73ff80fbfffe07fffed881eb78333f35552e730f40661eade03e73ff80fbfffe0440f5bc199f9aaa973987a0330f56f01f00ffc07dffff02207ade0ccfcd554b9cc3c5bc07ce7ff01f7fff3fffff81103d6f0667e6aaa5ce61e2dcc3d5bc07ce7ff01f7fffc0881eb78333f35552e730c56f01f39ffc07dffe7fffffe0440f5bc199f9aaa9739862b730f56f01f39ffc07dffff02207ade0ccfcd554b9cc295bc07ce7ff01f7ff4bfffff81103d6f0667e6aaa5ce614adcc3d5bc07ce7ff01f7fffc0881eb78333f35552e730016701f39ffc07dffff03fffff440f5bc199f9aaa9739800b380f9cffe03effff81ffffe6207ade0ccfcd554b9cc0059c07ce7ff01f7fffc0ffffef103d6f0667e6aaa5ce6002ce03e73ff80fbfffe07fffed881eb78333f35552e730016701f39ffc07dffff03ffff6440f5bc199f9aaa9739800b380f9cffe03efffe7fffff02207ade0ccfcd554b9cc0059c07ce7ff01f7ffebfffff81103d6f0667e6aaa5ce6002ce03e73ff80fbffcffffffc0,
0x881eb78333f35552e730f56f01f38e03e73ff80fbfffe0440f5bc199f9aaa973987ab780f98ffe03effff81ffffde207ade0ccfcd554b9cc3d5bc07cc780f9cffe03effff81103d6f0667e6aaa5ce61eade03e53ff80fbfffe07fffed881eb78333f35552e730f56f01f29e03e73ff80fbfffe0440f5bc199f9aaa973987ab780f807fe03effff81fffffa207ade0ccfcd554b9cc3d5bc07c03ff01f7fffc0fffff3103d6f0667e6aaa5ce61eade03e01ff80fbfffe07ffff7881eb78333f35552e730f56f01f00ffc07dffff03ffff6c40f5bc199f9aaa973987ab780f807fe03efffe7fffff02207ade0ccfcd554b9cc3d5bc07c03ff01f7fff3effff81103d6f0667e6aaa5ce61eade03e01ff80fbfff5fffffc0881eb78333f35552e730f56f01f00ffc07dffe7fffffe0440f5bc199f9aaa973987ab780f807fe03effe97fffff02207ade0ccfcd554b9cc3d5bc07c03ff0007fe03effff81103d6f0667e6aaa5ce61eade03e01e07effff01f7fffc0881eb78333f35552e730f56f01f00f03f6fff80fbfffe0440f5bc199f9aaa973987ab780f8077e148ffc07dffff02207ade0ccfcd554b9cc3d5bc07c03baf5effe03effff81103d6f0667e6aaa5ce61eade03e01d87ef7ff01f7fffc0881eb78333f35552e730f56f01f00ec3f5bff80fbfffe0440f5bc199f9aaa973987ab780f80755fb9ffc07dffff02207ade0ccfcd554b9cc3d5bc07c038cffcffe03effff81103d6f0667e6aaa5ce61eade03e01c07ce7ff01f7fffc0881eb78333f35552e730f56f01f00e03e73ff8003ff01f440f5bc199f9aaa973987ab780f1cf01f39ffc07dffff02207ade0ccfcd554b9cc3d5bc064e780f9cffe03effff81103d6f0667e6aaa5ce61eade02873c07ce7ff01f7fffc0881eb78333f35552e730f56f00108e03e73ff80fbfffe0440f5bc199f9aaa973987ab78001c7fe03efffe7fffff02207ade0ccfcd554b9cc3d5bc000e380f9cffe03effff81103d6f0667e6aaa5ce61eade00071c07c03ff01f7fffc0881eb78333f35552e730f56f00000e03e73ff80fbfffe0440f5bc199f9aaa973987ab780000701f00ffc07dffff02207ade0ccfcd554b9cc3d5bbffbbf80f9cffe03effff81103d6f0667e6aaa5ce61eaddf3fffc07ce7ff01f7fffc0881eb78333f35552e730f56eebfefe03e73ff80fbfffe0440f5bc199f9aaa973987ab770f5ff01f39ffc07dffff02207ade0ccfcd554b9cc3d5bb87aff80f807fe03effff81103d6f0667e6aaa5ce61eaddc3d6fc07ce7ff01f7fffc0,
0x881eb78333f35552e730f56f01f39efebf3ff80fbfffe0440f5bc199f9aaa973987ab780f9cf7e17fffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7bf0a47fe03effff81103d6f0667e6aaa5ce61eade03e73df8503ff01f7fffc0881eb78333f35552e730f56f01f39efc011ff80fbfffe0440f5bc199f9aaa973987ab780f9cf7dffdffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7bcffeffe03effff81103d6f0667e6aaa5ce61eade03e73dd7ef7ff01f7fffc0881eb78333f35552e730f56f01f39eebd7bff80fbfffe0440f5bc199f9aaa973987ab780f9cf75eb9ffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7baf56ffe03effff81103d6f0667e6aaa5ce61eade03e73dd7a03ff01f7fffc0881eb78333f35552e730f56f01f39eea97bff80fbfffe0440f5bc199f9aaa973987ab780f9cf7403cffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7b0fdeffe03effff81103d6f0667e6aaa5ce61eade03e73d87ee7ff01f7fffc0881eb78333f35552e730f56f01f39ec3f5bff80fbfffe0440f5bc199f9aaa973987ab780f9cf61f80ffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7b0f9effe03effff81103d6f0667e6aaa5ce61eade03e73d87af7ff01f7fffc0881eb78333f35552e730f56f01f39ec0079ff80fbfffe0440f5bc199f9aaa973987ab780f9cf5dff9ffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7aafdcffe03effff81103d6f0667e6aaa5ce61eade03e73d57e03ff01f7fffc0881eb78333f35552e730f56f01f39eabe73ff80fbfffe0440f5bc199f9aaa973987ab780f9cf55eb9ffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7aaa5cffe03effff81103d6f0667e6aaa5ce61eade03e73d500e3ff01f7fffc0881eb78333f35552e730f56f01f39e83f73ff80fbfffe0440f5bc199f9aaa973987ab780f9cf19ff9ffc07dffff02207ade0ccfcd554b9cc3d5bc07ce78cfe07fe03effff81103d6f0667e6aaa5ce61eade03e73c67ce7ff01f7fffc0881eb78333f35552e730f56f01f39e333f3ff80fbfffe0440f5bc199f9aaa973987ab780f9cf18038ffc07dffff02207ade0ccfcd554b9cc3d5bc07ce788fdcffe03effff81103d6f0667e6aaa5ce61eade03e73c07fe7ff01f7fffc0881eb78333f35552e730f56f01f39e03f7bff80fbfffe0440f5bc199f9aaa973987ab780f9cf01fb9ffc07dffff02207ade0ccfcd554b9cc3d5bc07ce780f9fffe03effff81103d6f0667e6aaa5ce61eade03e71ff80fbfffe07ffffe,
0x881eb78333f35552e730f56f01f39ffc07dffd2fbfffe0440f5bc199f9aaa973987ab780f9cffe03effe973ffff02207ade0ccfcd554b9cc3d5bc07ce7ff01f7ff480ffff81103d6f0667e6aaa5ce61eade03e73ff80fbffa1fffffc0881eb78333f35552e730f56f01f39ffc07dffc2fffffe0440f5bc199f9aaa973987ab780f9cffe03effd6fdffff02207ade0ccfcd554b9cc3d5bc07ce7ff01f7feb4effff81103d6f0667e6aaa5ce61eade03e73ff80fbff3a77fffc0881eb78333f35552e730f56f01f39ffc07dff98fbfffe0440f5bc199f9aaa973987ab780f9cffe03effc39dffff02207ade0ccfcd554b9cc3d5bc07ce7ff01f7fe17effff81103d6f0667e6aaa5ce61eade03e73ff80fbff0ad7fffc0881eb78333f35552e730f56f01f39ffc07dff83fbfffe0440f5bc199f9aaa973987ab780f9cffe03effc07fffff02207ade0ccfcd554b9cc3d5bc07ce7ff01c7fe03effff81103d6f0667e6aaa5ce61eade03e73ff80dbfffe07ffff7881eb78333f35552e730f56f01f39ffc06dff80fbfffe0440f5bc199f9aaa973987ab780f9cffe02cffff81ffffb6207ade0ccfcd554b9cc3d5bc07ce7ff0167fe03effff81103d6f0667e6aaa5ce61eade03e73ff8003ff01f7fffc0881eb78333f35552e730f56f01f39feed7fff80fbfffe0440f5bc199f9aaa973987ab780f9cff5ebfffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7f3f9fffe03effff81103d6f0667e6aaa5ce61eade03e73f9fabfff01f7fffc0881eb78333f35552e730f56f01f39fc3f7fff80fbfffe0440f5bc199f9aaa973987ab780f9cfd5fbfffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7d5fbfffe03effff81103d6f0667e6aaa5ce61eade03e73e7fdefff01f7fffc0881eb78333f35552e730f56f01f39f33fffff80fbfffe0440f5bc199f9aaa973987ab780f9cf81fbfffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7c0fdcffe03effff81103d6f0667e6aaa5ce61eade03e73e07edfff01f7fffc0881eb78333f35552e730f56f01f39f03f01ff80fbfffe0440f5bc199f9aaa973987ab780f9cf81f3fffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7c0f5fffe03effff81103d6f0667e6aaa5ce61eade03e73e000fbff01f7fffc0881eb78333f35552e730f56f01f39efffdbff80fbfffe0440f5bc199f9aaa973987ab780f9cf7ffc9ffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7bffbcffe03effff81103d6f0667e6aaa5ce61eade03e73dfe7e7ff01f7fffc0,
0x881eb78333f35552e770f5ff01f39ffc07dffff03ffff6c40f5bc199f9aaa9739e7ff780f9cffe03effff81ffffb6207ade0ccfcd554b9cc3d5be07effff01f7fff3fffff81103d6f0667e6aaa5ce61eadec3f7bff80fbfff9fffffc0881eb78333f35552e730f56f19ff9ffc07dfffcfffffe0440f5bc199f9aaa973987ab780f9cffe03effff81fffffa207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0fffffb103d6f0667e6aaa5ce61eade03e73ff80fbfffe07ffff9881eb78333f35552e730f56f01f39ffc07dffff03ffffc440f5bc199f9aaa973987ab780f9cffe03effff81ffffde207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0ffffed103d6f0667e6aaa5ce61eade03e73ff80fbfffe07ffff1881eb78333f35552e730f56f01f39ffc07dffff03ffff6c40f5bc199f9aaa973987ab780f9cffe03effff81ffffb2207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0ffffd3103d6f0667e6aaa5ce61eade03e73ff80fbfffe07fffe5881eb78333f35552e730f56f01f39ffc07dffff03fffe9440f5bc199f9aaa973987ab780f9cffe03effff81ffff22207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0ffff8d103d6f0667e6aaa5ce61eade03e73ff80fbfffe07fffc1881eb78333f35552e730f56f01f39ffc07dfffefffffe0440f5bc199f9aaa973987ab780f9cffe03efffe7fffff02207ade0ccfcd554b9cc3d5bc07ce7ff01f7fff3effff81103d6f0667e6aaa5ce61eade03e73ff80fbfff9cffffc0881eb78333f35552e730f56f01f39ffc07dfffc03fffe0440f5bc199f9aaa973987ab780f9cffe03efffe01fffcfe207ade0ccfcd554b9cc3d5bc07ce7ff01f7ffebfffff81103d6f0667e6aaa5ce61eade03e73ff80fbfff5f7fffc0881eb78333f35552e730f56f01f39ffc07dfffadffffe0440f5bc199f9aaa973987ab780f9cffe03efffd5bffff02207ade0ccfcd554b9cc3d5bc07ce7ff01f7ffe80ffff81103d6f0667e6aaa5ce61eade03e73ff80fbfff1fffffc0881eb78333f35552e730f56f01f39ffc07dfff7fffffe0440f5bc199f9aaa973987ab780f9cffe03efff3ffffff02207ade0ccfcd554b9cc3d5bc07ce7ff01f7ff9feffff81103d6f0667e6aaa5ce61eade03e73ff80fbffcfcffffc0881eb78333f35552e730f56f01f39ffc07dffe703fffe0440f5bc199f9aaa973987ab780f9cffe03efff27fffff02207ade0ccfcd554b9cc3d5bc07ce7ff01f7ff8bfffff81103d6f0667e6aaa5ce61eade03e73ff80fbffa5fffffc0,
0xc199f9933fff5552e730f56f01f39ffc07dffff03ffffbe0cce04199f9933fef5552e730f56f01f39ffc07dffff02207adeaaa5cd5ddf9cc3d5bc07ce78cffcffe03effff81103d6f5552e6aeefce61eadcf3ffbc07ce7ff01f7fffc0881eb7a028734677e6aaa5ce61eade03e73ff80fbfffe0440f5bc99fffaaa973987ab780f9cffe03efff3ffffff02207ade4cfffd554b9abbbf3987ab780f9cffe03effff81103d6f1052a62cefcd554b9cc3d5bc07ce7ff01f7fffc0881eb78333f3757aff30f56f01f39ffc07dffd2fffffe0440f5bc199f9abbbf3987ab780f9cffe03effff81fffffa207ade0ccfcd5ddf9cc3d5bc07ce7ff01f7fffc0fffff3103d6f0667e6aeefce61eade03e73ff80fbfffe07ffff7881eb78333f35777e730f56f01f39ffc07dffff03ffff6c40f5bc199f9abbbf3987ab780f9cffe03efffe7fffff02207ade0ccfcd5ddf9cc3d5bc07ce7ff01f7ffebfffff81103d6f0667e6aeefce61eade03e73ff80fbffeffffffc0881eb78333f35777e730f56f01f39ffc07dffe7fffffe0440f5bc199f9abbbf3987ab780f9cffe03effe97fffff02207ade0ccfcd5ddf9cc3d5bc07ce7ff0007fe03effff81103d6f0667e6aeefce61eade03e73e07effff01f7fffc0881eb78333f35777e730f56f01f39efc291ff80fbfffe0440f5bc199f9abbbf3987ab780f9cf7dffdffc07dffff02207ade0ccfcd5ddf9cc3d5bc07ce7baf5effe03effff81103d6f0667e6aeefce61eade03e73d87ef7ff01f7fffc0881eb78333f35777e730f56f01f39ebbff3ff80fbfffe0440f5bc199f9abbbf3987ab780f9cf55fb9ffc07dffff02207ade0ccfcd5ddf9cc3d5bc07ce78cffcffe03effff81103d6f0667e6aeefce61eade03e01c07ce7ff01f7fffc0881eb78333f35777e730f56f00038e03e73ff80fbfffe0440f5bc199f9abbbf3987ab770f5ff01f39ffc07dffff02207ade0ccfcd5ddf9cc3d5b9e7ff780f9cffe03effff81103d6f0667e6aeefce61e80cc3d5bc07ce7ff01f7fffc0881eb78333f35777e730016661eade03e73ff80fbfffe0440f5bc199f9abbbf38078a730f56f01f39ffc07dffff02207ade0ccfcd5ddf9bbbfff987ab780f9cffe03effff81103d6f0667e6aeefcdd5ebfcc3d5bc07ce7ff01f7fffc0881eb78333f3577702aeefce61eade03e73ff80fbfffe0440f5bc199f9ab80715777e730f56f01f39ffc07dffff02207ade0ccfcd554b9e03e73d87ef7ff01f7fffc0ffffdb103d6f0667e6aaa5cf01f00e03e73d87eb7ff01f7fffc0]

def hashP7 : List Nat := [0x4620000028f0003fc0010d00000000000000ac400000000000000004502ac000000005740000031c000002bf00000000000000000000000000018cacf00103c0019600000000000000000000000000000000000000000000,
0x7010c000000f3000000000000000c70000000016e000001f58000007a400000000000001dd0000000000000000000000000128002ee15e000000000000000013f0007440000013082000000000001fc8000004c000000,
0xd6d8aae15729045300000000000071000000eab0100000000000348000003281d20640009b000a8c0000079c001920004d600000000000001f2944000000000000000000015b0000019f000,
0x2d034800000000000000000000004880000000000000000000002cd4e05546f00000000000000000000002360000000000000000000000000000038000000000000061a000000000008b8331e700000000000490000a0800,
0x205000000000000001f400000000544a900000000000000000000000000000005804e7be000002ac47abe800000000f040000063c000000000000000000000000000000000000002c2114aa40000000000000000,
0x58000000000002a80000000000000000000e91d580000000079000000095f30b6000000003c0000001c72f40000000000000000000000000000001d2000000b6800000e300033d3ea000000000000011c1763c019000000,
0x360000001c400062e000000000000000000000000000000000000000000000003997100090c000004ea000000c100000000000000a640000071a00129000000890000000000000000003c000af8000000013d800,
0x15c29c00053c0000000000000000000000ba000000d60000000000000000061800000000000000000000000000000000000000240000000000001580b9ab0ec00000000000000000fc0000006d52f000,
0x4e0001bf4a08fc0000081200000000000fa800000000000003d5796000000000000000000000044800000000fcdc1b4c20837c0000000000000000000000000000007c00000000000000000000000b080000000000000,
0x740000000000000000000000000000005ce00000000000000000000000012c8000000013e00000000000000000000c9800000a59a009e820570000000000000000000000180000000000798000000000000000000083000,
0x29e000e551814d0ce2c800000001000da00000000000000000f782a8000000000000014a0000021600000000000000000000002ee00000000000000000000006f97b0b1064000000008085f40000000000000000,
0x7d8000000000000000000000000000000002f2000000000000000000000000009800000000170000000000003db3000000000000000001d1a3732e2e4000000800000008f0000000000000000000000,
0x46000000000000007a9b08000a400000000000fb4000a800000000000000b0c000000000000000000000158000000000003ac38a0000000040c0000000000000000000000001bf00000000000000,
0x1a000150a67001020b580000095c003e30000000000000000000000000ad56e28a0000000039600000000000390d996900000000000000000000000002940000000000000000000142001b380000000000000,
0x18a0000009700011000000000000000000000000000000000000000000000754c2c000004d200000000000000d6000000000000d144e00000000,
0x6840000000000050c00000000000000000000000000000001000000000000000000009a1a72a605e83c000000000000000076600000014000000000000000019b800000cc5fe917000000000004c04700005f000000003c4,
0xcb00000000000000084000b1451ab2000000838000000000000000000000000012000000000000011f08c000000000000c6000000000000000000037600043000000000000000009740000030a0004819d,
0x15812a0000000068ac48000000000000000000000000000000000000007a000194a450000000020c2e000000000000000000005760a0c3800000000000000000001e0003ac00000000,
0x6ba7e800000324000000000000000000049200000000000000000000000000028e3c800000000000000000000006600029f000000000000000000000069000000000000000b00002b21b47b80000000000000,
0x64a698000000000000036a000318f18000000000000000000000000000b1800000000000000000000000000000000000000000000000ca140db01500023a000000000000000000000000000000000000000000009b400000,
0xd64003020000000023b00000000000000000001ab43c001701a900000000000000000000002720000000049400000000000000000000000000014713a000000004cc3d000000000001db000,
0x188800478000002a80000000019b0000013b000590000000000ac000000000000000005e0001d800000000ad0000000000fc0000000000159800000001d0925168429d40000000000000000011c0000000000000225,
0x33b0000000006c000cc800000000000000000000000040b00000000000000000003a7000000000c359200000000000030003657ec001163360000000000000000000000760d34000000000014600034a0004b000,
0x39f000000001210004b4002930000000000000000000000000000000003ee83400000000de0000002c62d40000000086800000000000001b80fe7cc000000000000000042a001a79ba1ba0016221c000fc400000,
0x76e40d9a8004e62917286b00074c00000000f808d800000368000007e442c87000000000268000000000000000000000000000000000000002e0000000000000000000000000000000000000000003e80000000000000000,
0x24c00000000000000000d900000000000000001c100000000000000000000000000000000014221200000000000e5000000000000000000000000000000000000000744001c2294,
0x28a000000000002200b80000000000000000000000000003980000000060c00000000000000000000000000010200000000000000000002cae94002d751600000000000000000000000000000000045400000,
0xff19100000000000000000ff8000000006640c00000000000000000000002ec000520000000001bc000003dc001430f800000000000000000f6bc6000a40000000000000017800000123204000000000003fe78400000,
0x180000000000000000000620000030000000000000000000000000000000001c4000248000000000002100000000000000000000004d4000003fa00000000000000000002fb50600000000404718001b2,
0x32600000000000000af000000000110000000000000000080440800000000000000004980013d000000dc00000039e2508c00000000000000000c1400000000000000000f00380000000000000000,
0x24ed7000000372000000007c8028000000000000034b3080000000d00000000000000000001af000001e987c78a000000001160000000000000029800000b740000000000196a42000000000000000000030f3e200056800,
0x143973000000002af0000000000000077c000002fc000000000000000000000000000000000000002aa00064400000000000000000000000000000000000000000001d48002a6ec51d0005aa0000000020200000000,
0xce0000006b40010b800000001ed1ca0000000005d00021c0e8005fa9b93a09900000000000044000000006aad0c0000000000000000000000000000001a8300240000000000000000000000,
0x30c0000000029c00000000000000002da0000002a37f000000000000000000037b00000000000262000000000000000000000000000000000000003be2bcd1000403000000000000000000000039c0000000023c320002df,
0x82c00000000b780000000000000000000a8000000000000000000007e400000000001570570000000000000000000405794bfcaa38500000000083174d28000007780200000044c3340000000000000105,
0x10800000452764000000000000000065e000000000000000000053afc000000000000000000000000000000000000000000000002d0000000000000000002caba000f64000000000000000000000000000,
0xd0400000000000000000000006280000000000000000000bcaeb60600000000636bd50ca951c20000000070e00800352000ee40000000000000000000000000007a200000000,
0x3c46c13c000000000003c9000a1009800000e018f800000001c88002960000000000084000000000000002e240600000000000464000000000000000000000000000000000000000000015b00000000000000000da000000,
0x7300d8002ed642000000000009f90e80032000000000000000000006780000000000000000000000000600000000000000025600000000000001ed98100000049000000380001a300065400000,
0x4b8003697ce0000000000000000000001029b92ef000000000000000002c307000000000ee4c898c000000007c8548000000000038b0008280030800000000000000001220000000004e0000007249e80000000000000,
0x7c200000000000944000006da001b7ad80000006a0000003940000000000000000000a200016f0007ac000000007d8cf29a74000018800000000218000000a40000000000000000654001c93516e68cc9f0fd,
0x4ac001b18005824d00024e0e84a800000000a940037d17a000000000000010080000000069800001004b21567ee00000114000001df800000000d8800614000002ab7ba63cca2ca0000002784b00000000000,
0x1a3000000524d70001aed79000000000000018a0000000038a00000000000000000003c30000000000067e00000000000000000000004c80000000000000000000000000000003580000000086c00000,
0x192000000000000000000000000020800000001400006300000000000000000000000000000000f40000036434000000072278000000004f200000000000fd4a01280900003700000000000000,
0xb002816c0b4000001a7000000000000000000000016e4dc00000000ee80000000000000180000000000004541440031d0000000000000000000000000fed9d2fc000002068cb52e9fc6235349a00000000548704ab800,
0x71c0000000000000000000001101a20000000031a000000000000008c8000000b600000316384000000006d6001ce80000000148b340002ec00000000000000000000000000000000000000,
0x5f00000000000080000000c497b000000000000000000000034213000133000000ec22f4460000000000000000000000a247a800000001ce2f00000007800000000000000000001a8000,
0x30600000000000056000003ae0000000000000000000000000194001b60000018e0ce000000000000000000000006800000209000c10f61b32d20004f8000001c1cd0f60000000000b00000000000732a6df1000,
0x7f0f3400000000a141c000000000000002e40000039b0000000000000000000000000b906603e000000000004c2ce400281000000000000220000017a000000000000000017300000000000000,
0x208000000006f4000000000000000000000000000000001e4000000001070006c4000000850000000000000000171bd20002f034000000000000007640020700000000000000,
0x6c07800000000000007b000000000000db80000080e000de00011ccb90880500000000000000000768000004e8000000000005700000000000000000000001fd,
0x3700000000000000000000d1c00000000000000000004d80f800000000003570000012989a000001870000000000000036e000003ff00038c000000000000000000000000247000000000000000000000000000000000,
0x44475cb3800258b4c0000006a00000000066000000000000000015a0003ac000000000000b000000000000001b000000000000000003dc4de000002cc4241d4468000000000000066600165800,
0x3f83b80000051800000000000002d17de81c002be4bea48000000000000000000000000000000000002133f604016800000000000006ee6a00000100000000162000001e3800000c4c0000000000000000,
0x21e000000006f2000003975e6ab4ed98b040000000000000000000077000000000000000720000000000000000000000000000e4c000007e874000000000000003890004bc00000000000513d706e00000000,
0xfc2ea00000000000000003864ca000001660000000023400000000000000710000004b470c000000000000032b646000003cf4aa00000000000000000000000000000000000000023000770000000fc00000000,
0x29c0000000000000000000000000000000012c0005fc0000000000000000000000000750ef072000000797028d4000001ce000000000000000000022605400000000224001cb3ca000000000006a80000000000000000,
0x6a8000000000000000042000221000c9cf40970009500000000033c000005e200000000000000000000008e5468005f20008d3900000011680000000151000000000001cd000d7c3081a,
0x7789a97c000000ff00000000000000000ebc003d67a8e7800000000000001cc000c80000000000015b8bf0000000022b000000001500000000000054e00000000000d50c617f000000000003a809c0000000000000000,
0x12d99c7d000000000000000fe000000989ba0000000013b8000000000000000000000000000000003b52443c4fa0006eb03000000000001ddae9000000000000000000000000000000000000000003ec00000000000,
0x498f9000001d300000000000123000b383480000000000000000000000000000016d800000000004065aceb56c9822980000000000000000000000000000000000000000000000000000000000000000006688f800,
0xe8000001be1240000015e8000009c8000000000000000076800000000000000000000000017b90c000000000000000005980000000163aea000000000000000000016a000000ed0000000000000000000000000,
0x8517400000000000000000e3d25a980764ec88a1f33e9b000000000000003ee5044a4d69e65f0fa40000000000000000000000000000000c06da710240000027d000000000000000000034908ab500000000000000000,
0x1ef0000000010022c0f431000000001bb24f00000090000000001e100000000000000000dc40018d000000000000000000000062000000000000001bd000000ef400000612000000c200007000000]

def dataP8 : List Nat := [0x881eb78333f35552e6eaf5fe61eade03e73ff80fbfffe0440f5bc199f9aaa9735777e730f56f01f39ffc07dffff02207ade0ccfcd55480aaa973987ab780f9cffe03effff81103d6f0667e6aa01c5554b9cc3d5bc07ce7ff01f7fffc0881eb78333f34050e6aaa5ce61eade03e73ff80fbfffe0440f5bc199f9933fff5552e730f56f01f39ffc07dffff02207ade0ccfcc414a9aaa973987ab780f9cffe03effff81103d6f0667020ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb78300710667e6aaa5ce61eade03e73ff80fbfffe0440f5bc110b98333f35552e730f56f01f39ffc07dffff02207ade00c9cc199f9aaa973987ab780f9cffe03effff81103d6f0062a60ccfcd554b9cc3d5bc07ce7ff01f7fffc0881eb77ccc0d0667e6aaa5ce61eade03e73ff80fbfffe0440f5baaab468333f35552e730f56f01f39ffc07dffff02207adccf0a94199f9aaa973987ab780f9cffe03effff81103d6e3f831a0ccfcd554b9cc3d5bc07ce7ff01f7fffc0881e80103d6f0667e6aaa5ce61eade03e73ff80fbfffe044001b081eb78333f35552e730f56f01f39ffc07dffff02007f0440f5bc199f9aaa973987ab780f9cffe03effff81003d4a207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0801e31103d6f0667e6aaa5ce61eade03e73ff80fbfffe0400c58881eb78333f35552e730f56f01f39ffc07dffff020052c440f5bc199f9aaa973987ab780f9cffe03effff8100007e207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc00000018333f35552e730f56f01f39efc291ff80fbfffe0000000881eb78333f35777e730f56f01f39ffc07dffff0000000440f5bc199f9aaa973987ab780f9cffe03effff80000002207ade0ccfcd554b9cc3d5bc07c03ff01f7fffc0000001103d6f0667e6aaa5ce6002ce03e73ff80fbfffe0000000881eb78333f355520330f56f01f39ffc07dffff0000000440f5bc199f9882953987ab780f9cffe03effff80000002207ade0cce05554b9cc3d5bc07ce7ff01f7fffc0000001103d6f0600e20ccfcd554b9cc3d5bc07ce7fffe0000000881eb77ccc0d5552e730f56f01f39ffc07dffff0000000440f5baaab468333f3987ab780f9cffe03effff80000002207adccf0a94199f9aaa973c07ce7ff01f7fffc0000001103d6e3f831a0ccfcd554b9cc3d5bff80fbfffe00000008800368333f35552e730f56f01f39ffc07dffff0000000400fe0881eb78333f35552e730f56f01f39ffff800000020000fc40f5bc199f9aaa973987ab780f9cffe03e,
0x2207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0fffffd103d6f0667e6aaa5ce61eade03e73ff80fbfffe07ffff9881eb78333f35552e730f56f01f39ffc07dffff03ffffbc40f5bc199f9aaa973987ab780f9cffe03effff81ffffb6207ade0ccfcd554b9cc3d5bc07ce7ff01f7fff3fffff81103d6f0667e6aaa5ce61eade03e73ff80fbfff5fffffc0881eb78333f35552e730f56f01f39ffc07dffe7fffffe0440f5bc199f9aaa973987ab780f9cffe03effe97fffff02207ade0ccfcd554b9cc3d5bc07ce7ff0007fe03effff81103d6f0667e6aaa5ce61eade03e73e07effff01f7fffc0881eb78333f35552e730f56f01f39efc291ff80fbfffe0440f5bc199f9aaa973987ab780f9cf75ebdffc07dffff02207ade0ccfcd554b9cc3d5bc07ce7b0fdeffe03effff81103d6f0667e6aaa5ce61eade03e73d57ee7ff01f7fffc0881eb78333f35552e730f56f01f39e33ff3ff80fbfffe0440f5bc199f9aaa973987ab780f80701f39ffc07dffff02207ade0ccfcd554b9cc3d5bc000e380f9cffe03effff81103d6f0667e6aaa5ce61eaddc3d7fc07ce7ff01f7fffc0881eb78333f35552e730f56e79ffde03e73ff80fbfffe0440f5bc199f9aaa973987a0330f56f01f39ffc07dffff02207ade0ccfcd554b9cc0059987ab780f9cffe03effff81103d6f0667e6aaa5ce01e29cc3d5bc07ce7ff01f7fffc0]

def hashP8 : List Nat := [0x3d00a0000000005e024000000000940880005a00000800006030190190000000203c01e0001d03605207c070000000dc0e8230720b0000000000000002e076000000170000001102103c000000000000000a810,
0x4c0000500007c0681381600000000000028000000300000001880004801c00034038000000000000000402b0000a81402003006c1a833000034000000000e0030020160000980000004800000]

def dataP9 : List Nat := [0x2207ade0ccfcd554b9cc3d5bc07ce7ff01f7fffc0]

def hashP9 : List Nat := [0x800]

def decP : List Nat := [0x38038038038038038038038038038038000000000000ffffff000000000000fff003d02070070070070070070070070070070070000000000001fffffe000000000000000007a000e80e80e80e80e80e80e80e80e80e80e8000000000003ffc000003ffc000003ffc00f1881d01d01d01d01d01d01d01d01d01d01d0000000000007ff8000000000000007ff801e21038038038038038038038038038038038000000000000fff000000000000000000003c00074074074074074074074074074074074000000000000001ffe001ffe000001ffe0072c40d00d00d00d00d00d00d00d00d00d00d0000000000000003fffffc000000003ffc00ce08190190190190190190190190190190190000000000000007ff8007ff8000007ff8018b1032032032032032032032032032032032000000000000000fff000000000000fff003142060060060060060060060060060060060000000000000001ffe0000000000000000062000c80c80c80c80c80c80c80c80c80c80c8000000000000000000003ffc000003ffc00c188150150150150150150150150150150150000000000000007ff8007ff8000007ff8014b102a02a02a02a02a02a02a02a02a02a02a000000000000000fff000000000000fff002942050050050050050050050050050050050000000000000001ffe000000000001ffe0052040a00a00a00a00a00a00a00a00a00a00a0000000000000003ffc00000000000000000a400150150150150150150150150150150150000000000000000000007ff8000007ff801431022022022022022022022022022022022000000000000000fff000fff000000fff002162028028028028028028028028028028028000000000001ffe001ffe000000000000002d00020020020020020020020020020020020000000000003ffc000000000000000000003000020020020020020020020020020020020000000000000000007ff800000000000000140000000000000000000000000000000000000000000000000ffffff000000000000000180006006006006006006006006006006006000000000000000000001fffffffffffe0000fc00c00c00c00c00c00c00c00c00c00c00c000000000000000000003ffffffffc0000001f0010010010010010010010010010010010000000000000000000007fffff8007ff800039003003003003003003003003003003003000000000000000000000fff000ffffff00006e004004004004004004004004004004004000000000000000000001ffe0000000000000c000c00c00c00c00c00c00c00c00c00c00c000000000000000000000003ffc003ffc00016801801801801801801801801801801801800000000000000000000000000000000000024000000000000000000000000000000000000000000000000000000fff000fff000000024000000000000000000000000000000000000000000000000000000001ffe000000000020004004004004004004004004004004004000000000000000000000000003ffc000000030000000000000000000000000000000000000000000000000000000000000007ff800001,
0x211211211211211211211211211211211000000000000fff000000000000fff00010140c416416416416416416416416416416416000000000001ffe000001ffe001fffffe2018dc82c82c82c82c82c82c82c82c82c82c82c000000000003ffc000003ffc003ffc0004031b1049049049049049049049049049049048000000000007ff8000000000007ff800080606203203203203203203203203203203203000000000000000fff000fff000ffffff10016e406406406406406406406406406406406000000000000001ffe001ffe001ffe0002002d8804804804804804804804804804804804000000000000003ffc000000003ffc000400431019019019019019019019019019019018000000000000000000007ff8007fffff880037203203203203203203203203203203203000000000000000000000fff000fff00010006c406406406406406406406406406406406000000000000000000000000000000000200090800800800800800800800800800800800000000000000000000003ffc003ffc000400091001001001001001001001001001001000000000000000000000000000000000000800001c01c01c01c01c01c01c01c01c01c01c0000fffffffff000000fff0000000000000fc080276276276276276276276276276276276001ffe000001fffffe000000000001ffe187a9440c40c40c40c40c40c40c40c40c40c40c003ffc000000003ffc000003ffc003ffc300568808808808808808808808808808808808007ff8000000007ff800000000000000060084180180180180180180180180180180180000000fff000000fff0000000000000000a81001ec1ec1ec1ec1ec1ec1ec1ec1ec1ec1ec000000000000001ffffffffe000001ffe0667c43d03d03d03d03d03d03d03d03d03d03d0000000000000003ffffffffc000003ffc0cce887a07a07a07a07a07a07a07a07a07a07a0000000000000007fffff8000000007ff8199c10d40d40d40d40d40d40d40d40d40d40d4000000000000000ffffff0000000000000313801a81a81a81a81a81a81a81a81a81a81a8000000000000000001fffffe000000000062540310310310310310310310310310310310000000000000000003fffffc0000000000c0a80600600600600600600600600600600600000000000000007fffff8000000000000180c0054054054054054054054054054054054000000000000000000fff00000000000001128007e07e07e07e07e07e07e07e07e07e07e000000000001ffffffffffffffffffffe007ffc0f00f00f00f00f00f00f00f00f00f00f0000000000003ffffffffc000000003ffc00fe081e01e01e01e01e01e01e01e01e01e01e0000000000007ffffffff800000000000001fc003c03c03c03c03c03c03c03c03c03c03c000000000000fff000000000000000fff003e02076076076076076076076076076076076000000000001fffffe001ffe000001ffe007ad40e80e80e80e80e80e80e80e80e80e80e8000000000003fffffc003ffc000003ffc00f5881d81d81d81d81d81d81d81d81d81d81d8000000000007fffff8000000000007ff801ea5,
0x241241241241241241241241241241241000fff000fff000000fff000000fff00015408c580580580580580580580580580580580000001fffffe000001ffe000001ffe000278108bfcbfcbfcbfcbfcbfcbfcbfcbfcbfcbfc000000000003fffffffffffc003fffffc4cffb97d97d97d97d97d97d97d97d97d97d97d8000000000007fffffffffff8007fffff899ef7244244244244244244244244244244244000000000fff000000fff000000fff0001142844fe4fe4fe4fe4fe4fe4fe4fe4fe4fe4fe000000000001fffffffffffe001fffffe227fdc8fc8fc8fc8fc8fc8fc8fc8fc8fc8fc8fc000000000003fffffffffffc003fffffc40ffb91f91f91f91f91f91f91f91f91f91f91f8000000000007fffff8007ff8007fffff881fb723b23b23b23b23b23b23b23b23b23b23b000000000000ffffffffffff000ffffff103dee476476476476476476476476476476476000000000001fffffe001fffffffffffe207afc8ec8ec8ec8ec8ec8ec8ec8ec8ec8ec8ec000000000003fffffc003ffc003fffffc40f5b91d91d91d91d91d91d91d91d91d91d91d8000000000007fffff8007ff8007ff800081eb623b23b23b23b23b23b23b23b23b23b23b000000000000ffffff000fff000000fff103d6a474474474474474474474474474474474000000000001fffffe001ffe000001ffe207ac48ec8ec8ec8ec8ec8ec8ec8ec8ec8ec8ec000000000003fffffc000000003fffffc40f5391d91d91d91d91d91d91d91d91d91d91d8000000000007fffff8000000000007ff881ea523b23b23b23b23b23b23b23b23b23b23b000000000000ffffff000000000000000103d48470470470470470470470470470470470000000000001fffffe000000000000000207a008ec8ec8ec8ec8ec8ec8ec8ec8ec8ec8ec000000000003ffc000003ffc003fffffc40f1b91d91d91d91d91d91d91d91d91d91d91d8000000000007ff8000007ff8007ff800081e3623b23b23b23b23b23b23b23b23b23b23b000000000000000fff000fff000ffffff10396e466466466466466466466466466466466000000000001fffffe001ffe001fffffe206adc8cc8cc8cc8cc8cc8cc8cc8cc8cc8cc8cc000000000000003ffc003ffc003fffffc40c5b9199199199199199199199199199199198000000000000007ff8007ff8007ff8000818b6233233233233233233233233233233233000000000000000000000fff000ffffff10306e456456456456456456456456456456456000000000001fffffe001ffe001fffffe205adc8ac8ac8ac8ac8ac8ac8ac8ac8ac8ac8ac000000000000003ffc003ffc003fffffc40a5b9159159159159159159159159159159158000000000000007ff8007ff8007ff8000814b622b22b22b22b22b22b22b22b22b22b22b000000000000000000000fff000ffffff10286e446446446446446446446446446446446000000000000001ffe001ffe001fffffe2042dc84c84c84c84c84c84c84c84c84c84c84c000000000003ffc000003ffc003fffffc4051b9099099099099099099099099099099098000000000007ff8000007ff8007ff800080a36,
0x44044044044044044044044044044044ffffff000fff000000fff000000000000454280022022022022022022022022022022023fffffe000001ffe000000000000000000882810050050050050050050050050050050053ffc000000003ffc000000000000000001005803e2be2be2be2be2be2be2be2be2be2be28007ffffffff8007ffffffff8007ff8001fe1d66ff6ff6ff6ff6ff6ff6ff6ff6ff6ff6ff000000ffffffffffffffffff000ffffff33ffeedf8df8df8df8df8df8df8df8df8df8df8000001fffffffffffffffffe001fffffe67ff4db1db1db1db1db1db1db1db1db1db1db1c000003fffffc000003ffffffffffffffccf0bfb623623623623623623623623623623620000007fffff8000007fffff8007ff80019e1526c46c46c46c46c46c46c46c46c46c46c4000000ffffff000000fff00000000000033c280d80d80d80d80d80d80d80d80d80d80d80000001fffffe000000001ffe001ffe000678049801801801801801801801801801801800000003fffffc000000000000003ffc000c300131fb1fb1fb1fb1fb1fb1fb1fb1fb1fb1f8000000000007fffff8007ff8007fffff981fb7588588588588588588588588588588588000000fff000000fff0000000000000002a8900b10b10b10b10b10b10b10b10b10b10b10000001ffe000000000001ffe0000000005510414a94a94a94a94a94a94a94a94a94a94a8000003ffc000003ffc003ffc000003ffca2a58a942942942942942942942942942942940000007ff8000007ff8000000000007ff94548150a50a50a50a50a50a50a50a50a50a50a000000fff000000000000ffffff000fff288872a10a10a10a10a10a10a10a10a10a10a10000001ffe000000000000000000000000511001311311311311311311311311311311310000003fffffc000003ffc0000000000008f0a02402402402402402402402402402402400000007ff8000000000007ff80000000011401043e43e43e43e43e43e43e43e43e43e43e000000000000fff000000fff000000fff203e62878878878878878878878878878878878000000000001ffe000001ffe000001ffe407c45011011011011011011011011011011010000000000000000000003ffc000000000800881fe9fe9fe9fe9fe9fe9fe9fe9fe9fe9fe8007fffffffffffffffff8000007fffff8fffc73fb3fb3fb3fb3fb3fb3fb3fb3fb3fb3fb000fffffffffffffffffffff000ffffff1ffdee786786786786786786786786786786786001ffffffffe001fffffffffffffffffe3f83fcf04f04f04f04f04f04f04f04f04f04f04003ffffffffc003fffffc000003ffc0007f0631e01e01e01e01e01e01e01e01e01e01e00007ffffffff8007fffff8000000000000fe0c03c33c33c33c33c33c33c33c33c33c33c3000fffffffff000000000fffffffff0001fc07c786786786786786786786786786786786001ffffffffe000000001ffe001ffe0003f80d8f04f04f04f04f04f04f04f04f04f04f04003ffffffffc000000000000003ffc0007f0031809809809809809809809809809809808007ffffffff8000000000000007ff8000e6006,
0x830830830830830830830830830830830000000000000000fff000000000000000803101065065065065065065065065065065064000000000000000000000001ffe001fff0060a60aa0aa0aa0aa0aa0aa0aa0aa0aa0aa0a8000000000000000000000003ffc003ffe00a14c114114114114114114114114114114110000000000000007ff8000007ff8007ffc010a9822822822822822822822822822822822000000000000000000000ffffff000fff802073005005005005005005005005005005004000000000000000000001fffffe0000010000e200a00a00a00a00a00a00a00a00a00a008000000000000000000000003ffc000002000143e6be6be6be6be6be6be6be6be6be6be6fffffffffffffff8007fffff8007ff8003fe7567c97c97c97c97c97c97c97c97c97c97c9fffffffffffffffffffff000000fff0007fcd8cebaebaebaebaebaebaebaebaebaebaebbffffffffffffffe001ffe000001ffe000fbbd19cf5cf5cf5cf5cf5cf5cf5cf5cf5cf5cf7ffffffffffffffffffffc000003fffffdf3fe3b9db9db9db9db9db9db9db9db9db9db9dffffffffffffffffff8007ff8007fffffbe7eb770b70b70b70b70b70b70b70b70b70b70bfffffffffffffff000000ffffffffffff7ccc7ee12e12e12e12e12e12e12e12e12e12e13ffffffffffffffe000000000001ffe000f99819c21c21c21c21c21c21c21c21c21c21c23ffffffffffffffc000000000000000001f3300380b80b80b80b80b80b80b80b80b80b80ffffffffffff8000000000000007ff8003e60066d56d56d56d56d56d56d56d56d56d56d5fffffffffffffff000ffffff000fff00077d6acc02c02c02c02c02c02c02c02c02c02c03ffffffffffffffe000000000001ffe000e98819401401401401401401401401401401403fffffffffffc000000000000000000001b300021e21e21e21e21e21e21e21e21e21e21e7ff8000000007ff8000000000000007ffb01f01408408408408408408408408408408408fff000000000fff000000000000000000600c007aa7aa7aa7aa7aa7aa7aa7aa7aa7aa7abffffffffffffffffffffe000001ffe000bfaf189fc9fc9fc9fc9fc9fc9fc9fc9fc9fc9fffffffc003ffffffffffffffc003fffffd55ffb93e93e93e93e93e93e93e93e93e93e93effffff8007fffffffffff8000007fffffaabfc7257257257257257257257257257257257ffffff000ffffff000fffffffffffffff5556fe4aa4aa4aa4aa4aa4aa4aa4aa4aa4aa4abfffffe001fffffe001ffe000001ffe000aaad18950950950950950950950950950950953fffffc003fffffc003ffc000000000001555a0120920920920920920920920920920920ffffff8007ff8000000000000007ff8002aa006201201201201201201201201201201201ffffff000ffffff000000000000fff00054440c276276276276276276276276276276277fffffe000001fffffe000000000001ffe987a9442c42c42c42c42c42c42c42c42c42c42ffffffc000003ffc000000003ffc003ffd30316884884884884884884884884884884884ffffff8000007ff800000000000000000260604,
0x8f68f68f68f68f68f68f68f68f68f68f6000000000000000ffffff000000000fff8333c31e91e91e91e91e91e91e91e91e91e91e8000000000000001ffffffffe0000000010667423d23d23d23d23d23d23d23d23d23d23d0000000000000003fffffc003ffc003ffe0cce4c7a47a47a47a47a47a47a47a47a47a47a0000000000000007fffff8007ff8000004199c88f48f48f48f48f48f48f48f48f48f48f4000000000000000ffffff000000000fff8333831e91e91e91e91e91e91e91e91e91e91e8000000000000001fffffe0000000000010667023da3da3da3da3da3da3da3da3da3da3d8000000000000003ffc003fffffc003ffe0ccdcc7b47b47b47b47b47b47b47b47b47b47b0000000000000000007ffffffff8007ffc199798f68f68f68f68f68f68f68f68f68f68f6000000000000000000000ffffff000fff8332731ed1ed1ed1ed1ed1ed1ed1ed1ed1ed1ec000000000000000000001fffffe0000010664e23d23d23d23d23d23d23d23d23d23d23d00000000000000000000000000000000020cc804794794794794794794794794794794790000000000000007ff8007fffff8007ffc198b98f28f28f28f28f28f28f28f28f28f28f2000000000000000fff000ffffff0000008331711c51c51c51c51c51c51c51c51c51c51c4000000000000001ffe001fffffe001fff0642e635a35a35a35a35a35a35a35a35a35a358000000000000000003ffffffffc0000020c4bc46a46a46a46a46a46a46a46a46a46a46a0000000000000000007ff8007ff8000004189488c48c48c48c48c48c48c48c48c48c48c4000000000000000000fff000fff000000830291185185185185185185185185185185184000000000000000000001fffffe0000010600e23023023023023023023023023023023000000000000000000000000000000000020c00045b45b45b45b45b45b45b45b45b45b45b0000000000000007ff8007fffff8007ffc119b98b28b28b28b28b28b28b28b28b28b28b2000000000000000fff000ffffff000fff823173155155155155155155155155155155154000000000000001ffe001fffffe001fff0452e628a28a28a28a28a28a28a28a28a28a288000000000000003ffc003fffffc003ffe0885cc504504504504504504504504504504500000000000000007ff800000000000000411080882882882882882882882882882882882000000000000000000000ffffff00000082007107d07d07d07d07d07d07d07d07d07d07c000000000001ffe000001fffffe001fff007ce60ee0ee0ee0ee0ee0ee0ee0ee0ee0ee0ec000000000003fffffc000003ffc003ffe00f56c1b41b41b41b41b41b41b41b41b41b41b0000000000000007ff8007fffff8007ffc019b9836836836836836836836836836836836000000000000000000000ffffff000fff8032730690690690690690690690690690690680000000000000000000000000000000010064020ca0ca0ca0ca0ca0ca0ca0ca0ca0ca0c8000000000000003ffc003fffffc003ffe00c5cc194194194194194194194194194194190000000000000007ff8000007ff8007ffc018a9,
0xa3ba3ba3ba3ba3ba3ba3ba3ba3ba3ba3b000000000000ffffff000fff000ffffff903d6f267267267267267267267267267267266001ffe000000001ffe000001ffe001fff1862b64ae4ae4ae4ae4ae4ae4ae4ae4ae4ae4ac003ffc000000003ffc000003ffc003ffe30a56cff4ff4ff4ff4ff4ff4ff4ff4ff4ff4ff0000000000000007fffffffffff8007ffc59df99fe9fe9fe9fe9fe9fe9fe9fe9fe9fe9fe000000000000000ffffff000fff000fff8b3bd33f93f93f93f93f93f93f93f93f93f93f8000000000000001fffffe0000000000011677027da7da7da7da7da7da7da7da7da7da7d8000000000000003fffffffffffc003ffe2ccfcce14e14e14e14e14e14e14e14e14e14e10000000000000000000007fffff8000004580389aa9aa9aa9aa9aa9aa9aa9aa9aa9aa9aa000000000000000fff000ffffff000fff8a2973277277277277277277277277277277276000000000001fffffe000001ffe001fff107ab64ee4ee4ee4ee4ee4ee4ee4ee4ee4ee4ec000000000003fffffc000000000003ffe20f52c9d49d49d49d49d49d49d49d49d49d49d0000000000000007ff8000007ff8007ffc41ca992a92a92a92a92a92a92a92a92a92a92a000000000000000fff000ffffff000fff882973257257257257257257257257257257256000000000000001ffe000001ffe001fff1052b64aa4aa4aa4aa4aa4aa4aa4aa4aa4aa4a8000000000000003ffc000003ffc003ffe20a54c944944944944944944944944944944940000000000000007ff800000000000000441480903903903903903903903903903903903000000000000000000000000fff000000880059205205205205205205205205205205204000000000000000000000001ffe0000011000a23fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fc000000000003ffffffffffffffc003ffe0cffec7f47f47f47f47f47f47f47f47f47f47f0000000000007ffffffffffffff8007ffc19ff98fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe000000000000000ffffffffffff000fff833bf31fd1fd1fd1fd1fd1fd1fd1fd1fd1fd1fc000000000000001ffffffffe000001fff0677c63f23f23f23f23f23f23f23f23f23f23f0000000000000003fffffc0000000000020cee047bc7bc7bc7bc7bc7bc7bc7bc7bc7bc7b8000000000000007fffffffffffffffffc199ff8f78f78f78f78f78f78f78f78f78f78f7000000000000000ffffffffffff000fff8333fb1ed1ed1ed1ed1ed1ed1ed1ed1ed1ed1ec000000000000001ffffffffffffffffff0667ee3da3da3da3da3da3da3da3da3da3da3d8000000000000003fffffffffffc003ffe0ccfcc7b47b47b47b47b47b47b47b47b47b47b0000000000000007fffffffffff8000004199f88f68f68f68f68f68f68f68f68f68f68f6000000000000000fffffffff000000fff8333e31ed1ed1ed1ed1ed1ed1ed1ed1ed1ed1ec000000000000001ffffffffe0000000010667c23da3da3da3da3da3da3da3da3da3da3d8000000000000003fffffc003ffc003ffe0ccf4c7b47b47b47b47b47b47b47b47b47b47b0000000000000007fffff8007ff8000004199e8,
0xc3ec3ec3ec3ec3ec3ec3ec3ec3ec3ec3e000000000000000000000ffffff000fffa03a738798798798798798798798798798798780000000000000000000000000000000014074030ab0ab0ab0ab0ab0ab0ab0ab0ab0ab0a8000000000000003ffc003fffffc003ffe80a5ce156156156156156156156156156156150000000000000000000007fffff8007ffd01439c28c28c28c28c28c28c28c28c28c28c28000000000000000000000000000000000a02801805805805805805805805805805805804000000000000000000001fffffe0000014000e2fdefdefdefdefdefdefdefdefdefdefdc003ffffffffc003fffffffffffffffffe7fcffde1de1de1de1de1de1de1de1de1de1de18007ffffffff8000000007ffffffff8004fe03eb3bb3bb3bb3bb3bb3bb3bb3bb3bb3bb3b000000000000ffffff000ffffffffffff983d7f677677677677677677677677677677676000000000001fffffe001ffe001ffffff307adebfebfebfebfebfebfebfebfebfebfebfc000000000003ffffffffffffffffffffe4cfffd7f57f57f57f57f57f57f57f57f57f57f0000000000007ffffffffffffff8007ffc99ff9affaffaffaffaffaffaffaffaffaffaff000000000000ffffffffffff000ffffff933fef5f95f95f95f95f95f95f95f95f95f95f8000000000001ffffffffe000000000001267f02beebeebeebeebeebeebeebeebeebeebec000000000003fffffc003fffffffffffe4cf5fd7dd7dd7dd7dd7dd7dd7dd7dd7dd7dd7d8000000000007fffff8007ff8007fffffc99eb7affaffaffaffaffaffaffaffaffaffaff000000000000000ffffffffffffffffff933bff5ff5ff5ff5ff5ff5ff5ff5ff5ff5ff5fe000000000000001ffffffffe001ffffff2677debdebdebdebdebdebdebdebdebdebdebdc000000000000003fffffffffffffffffe4ccffd7b57b57b57b57b57b57b57b57b57b57b0000000000000007fffffffffffffffffc999fbaf6af6af6af6af6af6af6af6af6af6af6000000000000000ffffffffffff000fff9333f35ef5ef5ef5ef5ef5ef5ef5ef5ef5ef5ee000000000000001ffffffffe001ffffff2667debdebdebdebdebdebdebdebdebdebdebdc000000000000003ffffffffc003ffc0024ccfb57a57a57a57a57a57a57a57a57a57a57a0000000000000007fffff8000000000004999c0af7af7af7af7af7af7af7af7af7af7af7000000000000000000000fff000fff00093326d587587587587587587587587587587586000000000000000000001ffffffffe0012600fab0eb0eb0eb0eb0eb0eb0eb0eb0eb0eb0c000000000000000000003ffc003ffc0024c01b55dd5dd5dd5dd5dd5dd5dd5dd5dd5dd5d8000000000007fffff8007fffffffffffc91ebfabbabbabbabbabbabbabbabbabbabbabb000000000000ffffff000fff000ffffff923d6f47f47f47f47f47f47f47f47f47f47f47e000000000001fffffe001ffffffffffff207efe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fc000000000003fffffc003ffc003fffffe40fdbd1dd1dd1dd1dd1dd1dd1dd1dd1dd1dd1d8000000000007fffff8007fffffffffffc81ebf,
0xdaadaadaadaadaadaadaadaadaadaadaa000000fff000000fff000000000000fffaaa943b51b51b51b51b51b51b51b51b51b51b50000001ffe000001ffe001ffe0000000015552436a36a36a36a36a36a36a36a36a36a36a0000003ffc000003ffc000003ffc003ffeaaa44ed46d46d46d46d46d46d46d46d46d46d40000007ff8000007ff8000007ff800000555488da8da8da8da8da8da8da8da8da8da8da8000000fff000000fff000000000000fffaaa903b51b51b51b51b51b51b51b51b51b51b50000001ffe000001ffe0000000000000015552036ab6ab6ab6ab6ab6ab6ab6ab6ab6ab6a8000003ffc000000000003fffffc003ffeaaa1ced56d56d56d56d56d56d56d56d56d56d50000007ff8000000000007fffff800000555438da8da8da8da8da8da8da8da8da8da8da8000000fff000000000000000000000000aaa801b45b45b45b45b45b45b45b45b45b45b44000001ffe000001ffe001fffffe001fff5542e762b62b62b62b62b62b62b62b62b62b628000003ffc000000000003fffffc000002aa21c6c46c46c46c46c46c46c46c46c46c46c40000007ff8000000000000007ff800000554408d82d82d82d82d82d82d82d82d82d82d82000000fff000000000000ffffff000000aa8071b01b01b01b01b01b01b01b01b01b01b00000001ffe000000000000001ffe000001550023603603603603603603603603603603600000003ffc000000000000000000000002aa0006d56d56d56d56d56d56d56d56d56d56d50000000000000007ff8007fffff8007ffd514b9d2ad2ad2ad2ad2ad2ad2ad2ad2ad2ad2a000000fff000000fff000000fff000fffa8a953a55a55a55a55a55a55a55a55a55a55a54000001ffe000000000001fffffe001fff5150e74fb4fb4fb4fb4fb4fb4fb4fb4fb4fb4f8000000000000003ffc003fffffc003ffea0edce9f69f69f69f69f69f69f69f69f69f69f0000000000000000000007fffff8007ffd41d39d2ad2ad2ad2ad2ad2ad2ad2ad2ad2ad2a000000000000000fff000ffffff000fffa82973a55a55a55a55a55a55a55a55a55a55a54000000000000001ffe000001ffe001fff5052a74a34a34a34a34a34a34a34a34a34a34a0000000000000003ffc000000000000002a0a406956956956956956956956956956956950000000000000000000007fffff8007ffd41439d2ad2ad2ad2ad2ad2ad2ad2ad2ad2ad2a000000000000000000000000fff000000a828519fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fc000000000000001fffffffffffe001fff4677e73f33f33f33f33f33f33f33f33f33f33f0000000000000003fffffc0000000000028cee067f67f67f67f67f67f67f67f67f67f67f0000000000000000000007fffff8007ffd19d39cf6cf6cf6cf6cf6cf6cf6cf6cf6cf6cf6000000000000000ffffffffffff000fffa333f3955955955955955955955955955955954000000000000001ffe001fffffe001fff4452e70fb0fb0fb0fb0fb0fb0fb0fb0fb0fb0f8000000000003ffc000003fffffc003ffe80f9ce1d61d61d61d61d61d61d61d61d61d61d0000000000007ff8000007fffff8007ffd01e39,
0xdf6df6df6df6df6df6df6df6df6df6df6000000fff000000ffffffffffff000fffabb3f3bddbddbddbddbddbddbddbddbddbddbdc000001ffe000001fffffffffffe001fff5757e77ab7ab7ab7ab7ab7ab7ab7ab7ab7ab7a8000003ffc000003fffffffffffc003ffeaea7cef56f56f56f56f56f56f56f56f56f56f50000007ff8000007ff8007fffff8007ffd5d4b9deadeadeadeadeadeadeadeadeadeadea000000fff000000fff000ffffff000000aba971bd1bd1bd1bd1bd1bd1bd1bd1bd1bd1bd0000001ffe000001ffe00000000000000157520370b70b70b70b70b70b70b70b70b70b708000003ffc000000000003fffffc000002ae01c6ff6ff6ff6ff6ff6ff6ff6ff6ff6ff6ff0000000000000007fffffffffff8007ffd59df9dfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfc000000000000000ffffff000000000000ab3b81bfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfc000000000000000000001fffffe001fff5674e76fb6fb6fb6fb6fb6fb6fb6fb6fb6fb6f8000003ffc003ffffffffffffffc003ffeaaffceddeddeddeddeddeddeddeddeddeddedd8000007ff8007fffff8007fffff8007ffd55ebddbadbadbadbadbadbadbadbadbadbadba000000fff000ffffff000ffffff000fffaabd73b7db7db7db7db7db7db7db7db7db7db7c000001ffe000001fffffffffffe001fff5577e76fb6fb6fb6fb6fb6fb6fb6fb6fb6fb6f8000003ffc000003ffc003fffffc003ffeaaedcede6de6de6de6de6de6de6de6de6de6de0000007ff8000007ff800000000000000555d80dbadbadbadbadbadbadbadbadbadbadba000000fff000000fff000ffffff000fffaab973b75b75b75b75b75b75b75b75b75b75b74000001ffe000001ffe001ffe000001fff5572c76eb6eb6eb6eb6eb6eb6eb6eb6eb6eb6e8000003ffc000003ffc000003ffc003ffeaae54edc6dc6dc6dc6dc6dc6dc6dc6dc6dc6dc0000007ff8000007ff800000000000000555c80daedaedaedaedaedaedaedaedaedaedae000000fff000000ffffffffffff000fffaaabf3b5db5db5db5db5db5db5db5db5db5db5c000001ffe000001ffe001fffffe001fff5556e76ab6ab6ab6ab6ab6ab6ab6ab6ab6ab6a8000003ffc000003fffffffffffc003ffeaaa7ced5ed5ed5ed5ed5ed5ed5ed5ed5ed5ed58000007ff8000007ff8007fffffffffffd554bfdabdabdabdabdabdabdabdabdabdabdab000000fff000000fff000ffffff000fffaaa97bb55b55b55b55b55b55b55b55b55b55b54000001ffe000001ffe001ffffffffffff5552ef6ab6ab6ab6ab6ab6ab6ab6ab6ab6ab6a8000003ffc000003ffc003fffffc003ffeaaa5ced56d56d56d56d56d56d56d56d56d56d50000007ff8000007ff8007fffff8000005554b8daadaadaadaadaadaadaadaadaadaadaa000000fff000000fff000fff000000fffaaa963b55b55b55b55b55b55b55b55b55b55b54000001ffe000001ffe001ffe0000000015552c36ab6ab6ab6ab6ab6ab6ab6ab6ab6ab6a8000003ffc000003ffc000003ffc003ffeaaa54ed56d56d56d56d56d56d56d56d56d56d50000007ff8000007ff8000007ff8000005554a8,
0xfeafeafeafeafeafeafeafeafeafeafea000000ffffff000fff000ffffffffffffbbe977ffffffffffffffffffffffffffffffffe000001ffe001fffffffffffffffffffff777fffff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff0000003ffc003ffffffffc000000000002eefe07ffffffffffffffffffffffffffffffff8000007ff8000007fffffffffffffffffddddffffcffcffcffcffcffcffcffcffcffcffc000000fff000000ffffff000000000000bbbb81fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd6000001ffe000001ffe001ffffffffffff7752fff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0c000003ffc000000000003ffffffffc002ee01f7d57d57d57d57d57d57d57d57d57d57d50000007fffff8007ff8007fffffffffffdd74bbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbb000000fff000ffffff000ffffffffffffbabd7ff75f75f75f75f75f75f75f75f75f75f74000001ffe001fffffe001fffffe001fff757ae7eefeefeefeefeefeefeefeefeefeefeec000003ffc003fffffc003ffc003fffffeeaf5bfdc7dc7dc7dc7dc7dc7dc7dc7dc7dc7dc0000007ff8007fffff8000000000000005d5e80fbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbb000000fff000000fff000ffffffffffffbab97ff57f57f57f57f57f57f57f57f57f57f56000001ffe000001ffe001ffffffffffff7552ffeabeabeabeabeabeabeabeabeabeabea8000003ffc000003ffc003fffffffffffeeaa5dfd57d57d57d57d57d57d57d57d57d57d50000007ff8000007ff8007fffff8007ffdd54b9fabfabfabfabfabfabfabfabfabfabfab000000fff000000fff000fff000fff000baa96df51f51f51f51f51f51f51f51f51f51f50000001ffe000001ffe000000000000001755203e0fe0fe0fe0fe0fe0fe0fe0fe0fe0fe0c000003ffc000000000003ffffffffc002ea01f77b77b77b77b77b77b77b77b77b77b77b0000007fffff8007fffffffffffffffffd9f9fbe3be3be3be3be3be3be3be3be3be3be3b000000000000ffffff000ffffffffffffb03d7fc77c77c77c77c77c77c77c77c77c77c76000000000001fffffe001ffe001ffffff607adf7bb7bb7bb7bb7bb7bb7bb7bb7bb7bb7b8000003fffffc003fffffffffffc003ffeafafceffeffeffeffeffeffeffeffeffeffeff8000007ff8000007fffffffffffffffffd5ddffdfedfedfedfedfedfedfedfedfedfedfe000000fff000000ffffffffffff000fffabbbf3bfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfc000001ffe000001fffffffffffe0000015777e37fb7fb7fb7fb7fb7fb7fb7fb7fb7fb7f8000003ffc000003ffffffffc000003ffeaeef8eff6ff6ff6ff6ff6ff6ff6ff6ff6ff6ff0000007ff8000007fffff8007ff8007ffd5dde9dfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfc000000fff000000ffffff000000000000abbb81bfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfc000001ffe000001ffe001fffffe001fff5776e77fb7fb7fb7fb7fb7fb7fb7fb7fb7fb7f8000003ffc000000000003fffffc003ffeaee9cefd6fd6fd6fd6fd6fd6fd6fd6fd6fd6fd0000007ff8000007ff8007fffff8007ffd5dcb9,
0x92b92b92b92b92b92b92b92b92b92b92bffffff000000000fff000000fff000fffcc295b257257257257257257257257257257257fffffe000000001ffe000001ffe0000019852b24ae4ae4ae4ae4ae4ae4ae4ae4ae4ae4affffffc000000000000000003ffc003fff30a16c91c91c91c91c91c91c91c91c91c91c91ffffff8000000007ff8000007ff8007ffe610ad913913913913913913913913913913913ffffff000000fff000000000fff000000cc1459217217217217217217217217217217217fffffe000001ffe000000001ffe0000019818b240e40e40e40e40e40e40e40e40e40e40ffffffc000000003ffc000003ffc00000330056481c81c81c81c81c81c81c81c81c81c81ffffff8000000000000000007ff8007ffe6002d903903903903903903903903903903903ffffff000000000000000000fff000000cc0059207207207207207207207207207207207fffffe000000000000000000000000001980092402402402402402402402402402402403fffffc000000000000000003ffc000003300044804804804804804804804804804804807fffff80000000000000000000000000066000093b93b93b93b93b93b93b93b93b93b93bfff000000000ffffff000000fff000fffc83d5b275275275275275275275275275275275ffe000000001fffffe000001ffe001fff907aa63fa3fa3fa3fa3fa3fa3fa3fa3fa3fa3fbffc000000003ffffffffffffffc003fff0cffcc1f41f41f41f41f41f41f41f41f41f41f7ff8000000007ff8000007fffff8007ffe01f3983b83b83b83b83b83b83b83b83b83b83bfff000000000ffffff000000fff000fffc03d5b075075075075075075075075075075075ffe000000001fffffe000001ffe001fff807aa60ea0ea0ea0ea0ea0ea0ea0ea0ea0ea0ebffc000000003ffc000003fffffc003fff00f1cc1d41d41d41d41d41d41d41d41d41d41d7ff8000000007ff8000000007ff8007ffe01e29838838838838838838838838838838838fff000000000fff000000000000000000c03c01005005005005005005005005005005005ffe000000000000000000001ffe0000018000a3faffaffaffaffaffaffaffaffaffaffac003ffffffffc003fffffffffffffffffeffa7ffe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe18007ffffffff8000000007ffffffff8005fe03effeffeffeffeffeffeffeffeffeffeffe000000ffffff000ffffffffffffffffffbbfbf7ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff8000001fffffe001fffffe00000000000177f703fbffbffbffbffbffbffbffbffbffbffbc000003fffffc003fffffffffffffffffeefaffff77f77f77f77f77f77f77f77f77f77f70000007fffff8007fffffffffffffffffddf5fbfeefeefeefeefeefeefeefeefeefeefee000000ffffff000ffffffffffff000fffbbebf3fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fd8000001fffffe001ffffffffe001ffe00177d74bfb3fb3fb3fb3fb3fb3fb3fb3fb3fb3fb0000003fffffc003fffffc000000000002efae07f57f57f57f57f57f57f57f57f57f57f50000007fffff8007fffffffffffffffffddf4fb,
0x9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ffffffff000000fffffffff000fff000fffcf3fdb3f93f93f93f93f93f93f93f93f93f93f9fffffe000001ffffffffe0000000000019e7f027ee7ee7ee7ee7ee7ee7ee7ee7ee7ee7effffffc000003ffffffffc003ffc003fff3cf76cfdcfdcfdcfdcfdcfdcfdcfdcfdcfdcfdffffff8000007fffff8007fffff8007ffe79ebd9fb9fb9fb9fb9fb9fb9fb9fb9fb9fb9fbffffff000000ffffff000000fff000fffcf3d5b3ef3ef3ef3ef3ef3ef3ef3ef3ef3ef3effffffe000000001fffffffffffe001fff9e67f67de7de7de7de7de7de7de7de7de7de7dffffffc000000003fffffc003ffc0000033ccf64e1ce1ce1ce1ce1ce1ce1ce1ce1ce1ce1ffffff8000000000000007fffff80000067803c9c39c39c39c39c39c39c39c39c39c39c3ffffff000000000000000000fff000000cf0059377377377377377377377377377377377fffffe000001fffffe001fffffe001fff9c7af66ee6ee6ee6ee6ee6ee6ee6ee6ee6ee6effffffc000003fffffc000003ffc003fff38f56cbfcbfcbfcbfcbfcbfcbfcbfcbfcbfcbfffffff8007fffffffffff8007ff8007ffe6bfed97f97f97f97f97f97f97f97f97f97f97fffffff000000fffffffff000fff000fffcd3fdb27f27f27f27f27f27f27f27f27f27f27ffffffe000001ffffffffe001ffe001fff987fb64fe4fe4fe4fe4fe4fe4fe4fe4fe4fe4fffffffc000003fffffc003fffffc003fff30fdec9fc9fc9fc9fc9fc9fc9fc9fc9fc9fc9fffffff8000007fffff8000007ff8007ffe61fad93b93b93b93b93b93b93b93b93b93b93bffffff000000fffffffff000fff000fffcc3ddb277277277277277277277277277277277fffffe000001fffffe001ffffffffffff987afe4ee4ee4ee4ee4ee4ee4ee4ee4ee4ee4effffffc000003fffffc003fffffc003fff30f5ec9dc9dc9dc9dc9dc9dc9dc9dc9dc9dc9dffffff8000007fffff8000007ff8007ffe61ead93b93b93b93b93b93b93b93b93b93b93bffffff000000ffffff000000fff000000cc3d59275275275275275275275275275275275fffffe000001fffffe000001ffe001fff987aa64ee4ee4ee4ee4ee4ee4ee4ee4ee4ee4effffffc000003fffffc000000000003fff30f52c9dc9dc9dc9dc9dc9dc9dc9dc9dc9dc9dffffff8000007fffff800000000000000661ea4938938938938938938938938938938938ffffff000000ffffff000000000000000cc3d01277277277277277277277277277277277fffffe000001ffe000000001ffe001fff9878b64ee4ee4ee4ee4ee4ee4ee4ee4ee4ee4effffffc000003ffc000000003ffc00000330f1649dc9dc9dc9dc9dc9dc9dc9dc9dc9dc9dffffff8000000007ff8000007ff8007ffe61cad933933933933933933933933933933933ffffff000000000fff000000fff000fffcc315b267267267267267267267267267267267fffffe000000001ffe000001ffe0000019862b24ce4ce4ce4ce4ce4ce4ce4ce4ce4ce4cffffffc000000000000000003ffc003fff30c16c95c95c95c95c95c95c95c95c95c95c95ffffff8000007fffff8000007ff8007ffe616ad,
0xc3cc3cc3cc3cc3cc3cc3cc3cc3cc3cc3cfff000000000fff000000fff000000000e03e21879879879879879879879879879879879ffe000000001ffe000000001ffe001fffc07c270f30f30f30f30f30f30f30f30f30f30f3ffc000000003ffc000000003ffc00000380f8461e61e61e61e61e61e61e61e61e61e61e7ff8000000007ff8000000000000007fff01f01c3cc3cc3cc3cc3cc3cc3cc3cc3cc3cc3cfff000000000fff000000000000000000e03e01875875875875875875875875875875875ffe000000001ffe000001fffffe001fffc078e70fb0fb0fb0fb0fb0fb0fb0fb0fb0fb0fbffc000000000000000003fffffc003fff80e9ce1b61b61b61b61b61b61b61b61b61b61b7ff8000000000000000007fffff8007fff01939c2ac2ac2ac2ac2ac2ac2ac2ac2ac2ac2afff000000000000000000ffffff000fffe02873809809809809809809809809809809809ffe000000000000000000001ffe000001c0042300b00b00b00b00b00b00b00b00b00b00bffc000000000000000003fffffc0000038001c6006006006006006006006006006006007ff800000000000000000000000000000700000bfbbfbbfbbfbbfbbfbbfbbfbbfbbfbbfbfffffffffffffffffffff000fffffffffdffddf787787787787787787787787787787787fffffffffffe000000000001fffffe001bf80baffeffeffeffeffeffeffeffeffeffeffffffffc000003fffffffffffffffffffff7cfffdffdffdffdffdffdffdffdffdffdffdffffffff8000007ffffffff8007ff8007ffef9fedbc3bc3bc3bc3bc3bc3bc3bc3bc3bc3bc3ffffff000000000000000fffffffff000df007d787787787787787787787787787787787fffffe000000000000000001ffe000001be00b2dfedfedfedfedfedfedfedfedfedfedfffffffc003fffffffffffc003fffffffff75ff7dbfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfffffff8007fffffffffff8007ff8007ffeebfedb3bb3bb3bb3bb3bb3bb3bb3bb3bb3bb3bffffff000000ffffff000ffffffffffffdc3d7f677677677677677677677677677677677fffffe000001fffffe001ffe001ffffffb87adeceeceeceeceeceeceeceeceeceeceeceffffffc000003fffffc000003ffc003fff70f56d9dd9dd9dd9dd9dd9dd9dd9dd9dd9dd9dffffff8000007fffff8000007ff8000006e1eacb38b38b38b38b38b38b38b38b38b38b38ffffff000000ffffff000000000000000dc3d01607607607607607607607607607607607fffffe000000000000001ffffffffe001b800fac0ec0ec0ec0ec0ec0ec0ec0ec0ec0ec0ffffffc000000000000000003ffc0000037001657bd7bd7bd7bd7bd7bd7bd7bd7bd7bd7bffffff8007fffffffffffffffffffffffebbbffaf4af4af4af4af4af4af4af4af4af4af4ffffff000ffffffffffff000000000000d77781477477477477477477477477477477477ffe000000001fffffe001ffffffffffffa07afe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fffffffc000003ffffffffffffffc003fff3cffecff4ff4ff4ff4ff4ff4ff4ff4ff4ff4ff7fffff8000007ffffffffffffff8007ffe79ff9,
0xdfedfedfedfedfedfedfedfedfedfedfefff000fff000fffffffffffffff000fffebbff3b7db7db7db7db7db7db7db7db7db7db7dffe001ffe001fffffe001fffffe001fffd57ee76f36f36f36f36f36f36f36f36f36f36f3ffc003ffc003fffffc000000000000003aafc06df6df6df6df6df6df6df6df6df6df6df7ff8007ff8007ff8000007fffff8007fff55f39dbadbadbadbadbadbadbadbadbadbadbafff000fff000ffffff000ffffff000fffeabd73b55b55b55b55b55b55b55b55b55b55b55ffe001ffe000001ffe001fffffe001fffd552e760b60b60b60b60b60b60b60b60b60b60bffc003ffc000000000003fffffc000003aa01c69f69f69f69f69f69f69f69f69f69f69f7ff8000000007fffff8007fffff8007fff41fb9d3ed3ed3ed3ed3ed3ed3ed3ed3ed3ed3efff000000000fff000000ffffff000fffe83e7387f87f87f87f87f87f87f87f87f87f87ffffffe000001ffe000001fffffe001fffc87cf73fb3fb3fb3fb3fb3fb3fb3fb3fb3fb3fbffc000000003ffffffffffffffc003fff8cffce7e67e67e67e67e67e67e67e67e67e67e7ff8000000007ffffffff800000000000719fc0cfecfecfecfecfecfecfecfecfecfecfefff000000000fff000000ffffff000fffe33e739fd9fd9fd9fd9fd9fd9fd9fd9fd9fd9fdffe000000001ffe000001fffffe000001c67ce33f33f33f33f33f33f33f33f33f33f33f3ffc000000003ffc0000000000000000038cf8067b67b67b67b67b67b67b67b67b67b67b7ff8000000000007fffffffffff8007fff199f9cc2cc2cc2cc2cc2cc2cc2cc2cc2cc2cc2fff000000000000000000ffffff000000e3007197d97d97d97d97d97d97d97d97d97d97dffe000000001fffffe001fffffe001fffc47ee72fb2fb2fb2fb2fb2fb2fb2fb2fb2fb2fbffc000000003ffc000003fffffc003fff88f9ce1f61f61f61f61f61f61f61f61f61f61f7ff8000000007ffffffffffffff8007fff01ff9c3fc3fc3fc3fc3fc3fc3fc3fc3fc3fc3ffff000000000ffffff000ffffff000fffe03f7b87d87d87d87d87d87d87d87d87d87d87dffe000000001fffffe001fffffe001fffc07ee70ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ffffc000000003ffc000003ffffffffffff80f9fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1ffff8000000007ff8000007fffff8007fff01f3dc3ec3ec3ec3ec3ec3ec3ec3ec3ec3ec3efff000000000fff000000ffffffffffffe03e7787d87d87d87d87d87d87d87d87d87d87dffe000000001ffe000001fffffe001fffc07ce70fb0fb0fb0fb0fb0fb0fb0fb0fb0fb0fbffc000000003ffc000003fffffc00000380f9c61f61f61f61f61f61f61f61f61f61f61f7ff8000000007ff8000007ff8000007fff01f31c3ec3ec3ec3ec3ec3ec3ec3ec3ec3ec3efff000000000fff000000fff000000000e03e6187d87d87d87d87d87d87d87d87d87d87dffe000000001ffe000000001ffe001fffc07ca70fb0fb0fb0fb0fb0fb0fb0fb0fb0fb0fbffc000000003ffc000000003ffc00000380f9461f61f61f61f61f61f61f61f61f61f61f7ff8000000007ff8000000000000007fff01f21,
0xdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcdfcfffffffffffffffffffff000fff000fffefff93bfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbfdffffffffffffffe001ffffffffe001fffdffde77db7db7db7db7db7db7db7db7db7db7dbfffffffffffc003fffffffffffc003fffbfcfcef76f76f76f76f76f76f76f76f76f76f77fffffffffff8007fffffffffff8007fff7f5f9dc7dc7dc7dc7dc7dc7dc7dc7dc7dc7dc7ffffffffffff000000fffffffffffffffefc2ffb89b89b89b89b89b89b89b89b89b89b89fffffffffffe000001ffe001ffe000001df8523713713713713713713713713713713713fffffffffffc000003ffc000000000003bf0a06e06e06e06e06e06e06e06e06e06e06e07fffffffffff8000000000007ff80000077e008dffdffdffdffdffdffdffdffdffdffdfffffffffff000fffffffffffffff000fffefbffbbffbffbffbffbffbffbffbffbffbffbfffffffe000001ffffffffffffffe001fffde7ff77ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7fffffffc000003ffffffffc003ffc003fffbcff6effeffeffeffeffeffeffeffeffeffeffffffff8000007ff8000007fffff8007fff79f3ddbfdbfdbfdbfdbfdbfdbfdbfdbfdbfdbffffffffff000ffffff000ffffff000fffeebf7bb77b77b77b77b77b77b77b77b77b77b77ffffffffe001fffffe001fffffe001fffdd7af76eb6eb6eb6eb6eb6eb6eb6eb6eb6eb6ebffffffffc003fffffc003fffffc003fffbaf5ceddeddeddeddeddeddeddeddeddeddeddfffffffff8007fffff8000007ff8007fff75eaddb8db8db8db8db8db8db8db8db8db8db8fffffffff000ffffff000000000000000eebd01b57b57b57b57b57b57b57b57b57b57b57ffffffffe000001ffe001fffffe001fffdd52f760f60f60f60f60f60f60f60f60f60f60fffffffffc000000000003fffffc000003ba01e69fe9fe9fe9fe9fe9fe9fe9fe9fe9fe9fffffff8000007fffff8007fffff8007fff61fbdd3ed3ed3ed3ed3ed3ed3ed3ed3ed3ed3effffff000000ffffff000ffffff000fffec3f73a7fa7fa7fa7fa7fa7fa7fa7fa7fa7fa7ffffffe000001fffffe000001ffe001fffd87eb74f34f34f34f34f34f34f34f34f34f34f3fffffc000003fffffc000000000000003b0fc069fe9fe9fe9fe9fe9fe9fe9fe9fe9fe9fffffff8000007ff8000007fffff8007fff61f3dd3ed3ed3ed3ed3ed3ed3ed3ed3ed3ed3effffff000000fff000000ffffff000fffec3e73a7fa7fa7fa7fa7fa7fa7fa7fa7fa7fa7ffffffe000001ffe000000001ffe001fffd87cb74ff4ff4ff4ff4ff4ff4ff4ff4ff4ff4fffffffc000003ffc000000003ffc000003b0f9669e69e69e69e69e69e69e69e69e69e69e7fffff8000007ff800000000000000000761f00d3bd3bd3bd3bd3bd3bd3bd3bd3bd3bd3bffffff000000ffffff000ffffff000fffec3d7ba77a77a77a77a77a77a77a77a77a77a77fffffe000001fffffe000001ffe001fffd87ab740f40f40f40f40f40f40f40f40f40f40ffffffc000000000000003fffffc000003b001e681e81e81e81e81e81e81e81e81e81e81ffffff8000000000000000007ff80000076002c,
0xfc3fc3fc3fc3fc3fc3fc3fc3fc3fc3fc3ffffffffffff000000000ffffff000000ffc079f85f85f85f85f85f85f85f85f85f85f85fffffffffffe000000001fffffe000001ff80e3f0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ffffffffffffc000000003ffc003ffc003ff01b7e1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1ffffffffffff8000000000007ff8000007fe02cfc3fc3fc3fc3fc3fc3fc3fc3fc3fc3fc3ffffffffffff000000000000000000000ffc049f81f81f81f81f81f81f81f81f81f81f81fffffffffffe000000000000000000001ff8003eafeafeafeafeafeafeafeafeafeafeaffffffffffffffffffc003fffffffffffffbb5ffddfddfddfddfddfddfddfddfddfddfddfffffffff8007fffff8007fffffffffffff5ebff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ffffffffffffffff000000fffffffffffffcfe7fe77e77e77e77e77e77e77e77e77e77e77fffffffffffffffffe000001ffffffffff9fabfcffcffcffcffcffcffcffcffcffcffcfffffffc000003fffffc003fffffffffffff0fdff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9fffffff8000007fffff8000007ff8007fffe1fadf3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3fffffff000000fff000000fffffffffffffc3e7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7fffe001ffe001fffffe001fffffffffffff57eff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9fffffffc003fffffc003fffffffffffffffd5fbff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3fffffff8007fffff8000007ffffffffffffabf3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fffffff000ffffff000000fffffffffffff47e7fdfddfddfddfddfddfddfddfddfddfddfdffe001ffffffffe001fffffffffffffffe7fdefbffbffbffbffbffbffbffbffbffbffbffffc000000003fffffffffffffffffffffccffff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ffff8000000007ff8000007ffffffffffff99f3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3ffff000000000ffffff000fffffffffffff03f7fc7dc7dc7dc7dc7dc7dc7dc7dc7dc7dc7dffe000000001fffffe001fffffe001fffe07ee78ff8ff8ff8ff8ff8ff8ff8ff8ff8ff8ffffc000000003fffffc003ffc003ffffffc0fdbf1e71e71e71e71e71e71e71e71e71e71e7ff8000000007fffff800000000000000781f80e3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3ffff000000000fff000000fffffffffffff03e7fc7dc7dc7dc7dc7dc7dc7dc7dc7dc7dc7dffe000000001ffe000001ffffffffffffe07cef8fb8fb8fb8fb8fb8fb8fb8fb8fb8fb8fbffc000000003ffc000003fffffc003fffc0f9cf1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ffff8000000007ff8000007ff8007ff800781f36e3ce3ce3ce3ce3ce3ce3ce3ce3ce3ce3cfff000000000fff000000000000000000f03e01c77c77c77c77c77c77c77c77c77c77c77ffe000000001fffffe001ffffffffffffe07aff80f80f80f80f80f80f80f80f80f80f80fffc000000000000000003ffffffffc003c001f6ffeffeffeffeffeffeffeffeffeffefffffffffffffffffffffff8007ff8007fff7ffed,
0xffbffbffbffbffbffbffbffbffbffbffbffffffffffffffffff000fff000fffffffffd6fff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7fffffffffffffffffe000001ffe001ffffffab7fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fe3fffffffffffffffffc000000000000003fff407fdffdffdffdffdffdffdffdffdffdffdfffffffffffffff8000007ffffffffffffffe3ffffffffffffffffffffffffffffffffffffffffffffff000fffffffffffffffffffffbffff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9fffffffffffe001fffffe000000000001fff703fdffdffdffdffdffdffdffdffdffdffdffffffffffffc003ffffffffffffffffffffcffffbffbffbffbffbffbffbffbffbffbffbffffffffffff8007ffffffffffffff8007ff9feff6ff6ff6ff6ff6ff6ff6ff6ff6ff6ff6ffffffffffff000ffffffffffff000ffffff3f3fe9fe9fe9fe9fe9fe9fe9fe9fe9fe9fe9fffffffffffe001fffffe000000000001ffe703fdffdffdffdffdffdffdffdffdffdffdffffffffffffc000000003ffffffffffffffc9fffbffbffbffbffbffbffbffbffbffbffbffffffffffff8000000007ffffffff8007ff93eff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ffffffffffff000fff000fffffffffffffff17ffd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fffffffffffe001ffe001ffffffffffffffd2fffaffaffaffaffaffaffaffaffaffaffaffffffffffffc003ffc003ffffffffc003ffa5f7f57f57f57f57f57f57f57f57f57f57f57fffffffffff8007ff8007fffff8007fffff4b9fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8ffffffffffff000fff000000000000000ffe901fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fffffffffffe000000001ffffffffffffffd0fffaffaffaffaffaffaffaffaffaffaffaffffffffffffc000000003ffffffffc003ffa1f7f1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ffffffffffff8007ff8007ffffffffffffff0bffd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fd7fffffffffffffff000ffffffffffff000ffd6fdfabfabfabfabfabfabfabfabfabfabfabffffffffffffffe001ffe001fffffe001ffad3bf37f37f37f37f37f37f37f37f37f37f37ffffffffffffffc003ffc003fffffc003ff3a77e5fe5fe5fe5fe5fe5fe5fe5fe5fe5fe5fffffffffffffff8000007ffffffff8007fe63efcbfcbfcbfcbfcbfcbfcbfcbfcbfcbfcbffffffffffff000000000fffffffff000ffc87df8bf8bf8bf8bf8bf8bf8bf8bf8bf8bf8bfffffffffffe001fffffe001fffffe001ff873bf1ff1ff1ff1ff1ff1ff1ff1ff1ff1ff1ffffffffffffc000003fffffffffffc003ff0bf7e27e27e27e27e27e27e27e27e27e27e27fffffffffff8000007fffffffffff8007fe15afc7fc7fc7fc7fc7fc7fc7fc7fc7fc7fc7ffffffffffff000000000fffffffff000ffc27df87f87f87f87f87f87f87f87f87f87f87fffffffffffe001ffffffffffffffe001ff83fbf0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ffffffffffffc000000003ffffffffffffff01ffe1fe1fe1fe1fe1fe1fe1fe1fe1fe1fe1ffffffffffff8000000007ffffffff8007fe03e,
0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc003fffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8007fffffffdffeffeffeffeffeffeffeffeffeffeffefffffffffffffffffffffffffff000ffffffff3ffdffdffdffdffdffdffdffdffdffdffdffffffffffffffffffffffffffe000001ffffe3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffc003ffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffff8007ff8007ffff6ffeffeffeffeffeffeffeffeffeffeffeffffffffffffffffffffffff000000fffffffe3fffffffffffffffffffffffffffffffffffffffffffffffffffffe001ffe001fffffffb7fffffffffffffffffffffffffffffffffffffffffffffffffffffc003ffc000003ffff67ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ff7ffffffffffffffffffff8007ff8007ffffffe9ffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000fffffffcbfffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000001ffff93ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3fffffffffffffffffffffffc003ffc003fffe97fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7ffffffffffffffffffff8007ff8000007fffc8ffdffdffdffdffdffdffdffdffdffdffdfffffffffffffffffffff000000fff000ffff8dffbffbffbffbffbffbffbffbffbffbffbffffffffffffffffffffe000000000001ffff13ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ff3ffffffffffffffffffffc000000003ffffffe0ffe7fe7fe7fe7fe7fe7fe7fe7fe7fe7fe7ffffffffffffffffffff8000000000007fffc0fffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffff7fff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9fffffffffffffffffe000000000000001fffe03fffffffffffffffffffffffffffffffffffffffffffffffc000003fffffffffffffff9fffffffffffffffffffffffffffffffffffffffffffffffff8000007ffffffff8007fff3effeffeffeffeffeffeffeffeffeffeffefffffffffffffff000000ffffff000ffffffe73ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ffffffffffffffe000000000000000001fffc03feffeffeffeffeffeffeffeffeffeffeffffffffffffffffffc003fffffffffffffff5fffdffdffdffdffdffdffdffdffdffdffdffffffffffffffffff8007ffffffff8007ffebe]

def Parent : Certificate :=
  ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], 6135076, [5592249, 4299257, 6692525, 532151, 7348025, 8380478, 8388544], [(0, 2), (0, 5), (0, 8), (0, 10), (0, 11), (0, 12), (0, 15), (0, 16), (0, 18), (0, 19), (0, 20), (0, 22), (1, 2), (1, 5), (1, 8), (1, 10), (1, 11), (1, 12), (1, 15), (1, 16), (1, 18), (1, 19), (1, 20), (1, 22), (3, 2), (3, 5), (3, 8), (3, 10), (3, 11), (3, 12), (3, 15), (3, 16), (3, 18), (3, 19), (3, 20), (3, 22), (4, 2), (4, 5), (4, 8), (4, 10), (4, 11), (4, 12), (4, 15), (4, 16), (4, 18), (4, 19), (4, 20), (4, 22), (6, 2), (6, 5), (6, 8), (6, 10), (6, 11), (6, 12), (6, 15), (6, 16), (6, 18), (6, 19), (6, 20), (6, 22), (7, 2), (7, 5), (7, 8), (7, 10), (7, 11), (7, 12), (7, 15), (7, 16), (7, 18), (7, 19), (7, 20), (7, 22), (9, 2), (9, 5), (9, 8), (9, 10), (9, 11), (9, 12), (9, 15), (9, 16), (9, 18), (9, 19), (9, 20), (9, 22), (13, 2), (13, 5), (13, 8), (13, 10), (13, 11), (13, 12), (13, 15), (13, 16), (13, 18), (13, 19), (13, 20), (13, 22), (14, 2), (14, 5), (14, 8), (14, 10), (14, 11), (14, 12), (14, 15), (14, 16), (14, 18), (14, 19), (14, 20), (14, 22), (17, 2), (17, 5), (17, 8), (17, 10), (17, 11), (17, 12), (17, 15), (17, 16), (17, 18), (17, 19), (17, 20), (17, 22), (21, 2), (21, 5), (21, 8), (21, 10), (21, 11), (21, 12), (21, 15), (21, 16), (21, 18), (21, 19), (21, 20), (21, 22)], [0, 0, 0, 5, 22, 183, 1061, 1040, 62, 1],
    [dataP0, dataP1, dataP2, dataP3, dataP4, dataP5, dataP6, dataP7, dataP8, dataP9], 185, 23, 8388607, true, [1, 1, 1, 16, 64, 512, 4096, 4096, 128, 2], [hashP0, hashP1, hashP2, hashP3, hashP4, hashP5, hashP6, hashP7, hashP8, hashP9],
    23, 132, 602, decP⟩

def emptyCut (_ : Nat) (_ : List Nat) : Bool := false

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck0 : ∀ j, 0 ≤ j → j < 24 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck24 : ∀ j, 24 ≤ j → j < 48 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck48 : ∀ j, 48 ≤ j → j < 72 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck72 : ∀ j, 72 ≤ j → j < 96 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck96 : ∀ j, 96 ≤ j → j < 120 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck120 : ∀ j, 120 ≤ j → j < 144 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck144 : ∀ j, 144 ≤ j → j < 168 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck168 : ∀ j, 168 ≤ j → j < 192 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck192 : ∀ j, 192 ≤ j → j < 216 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck216 : ∀ j, 216 ≤ j → j < 240 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck240 : ∀ j, 240 ≤ j → j < 264 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck264 : ∀ j, 264 ≤ j → j < 288 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck288 : ∀ j, 288 ≤ j → j < 312 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck312 : ∀ j, 312 ≤ j → j < 336 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck336 : ∀ j, 336 ≤ j → j < 360 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck360 : ∀ j, 360 ≤ j → j < 384 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck384 : ∀ j, 384 ≤ j → j < 408 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck408 : ∀ j, 408 ≤ j → j < 432 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 408 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck432 : ∀ j, 432 ≤ j → j < 456 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 432 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck456 : ∀ j, 456 ≤ j → j < 480 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 456 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck480 : ∀ j, 480 ≤ j → j < 504 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 480 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck504 : ∀ j, 504 ≤ j → j < 528 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 504 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck528 : ∀ j, 528 ≤ j → j < 552 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 528 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck552 : ∀ j, 552 ≤ j → j < 576 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 552 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck576 : ∀ j, 576 ≤ j → j < 600 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 24 576 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cacheCheck600 : ∀ j, 600 ≤ j → j < 602 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 2 600 = true)

theorem cachedOK (i : Nat) (hi : i < Parent.cacheCount) : cacheTest Parent i = true :=
  (range_split (range_split (range_split (range_split (range_split cacheCheck0 cacheCheck24) (range_split cacheCheck48 cacheCheck72)) (range_split (range_split cacheCheck96 cacheCheck120) (range_split cacheCheck144 cacheCheck168))) (range_split (range_split (range_split cacheCheck192 cacheCheck216) (range_split cacheCheck240 cacheCheck264)) (range_split (range_split cacheCheck288 cacheCheck312) (range_split cacheCheck336 cacheCheck360)))) (range_split (range_split (range_split (range_split cacheCheck384 cacheCheck408) (range_split cacheCheck432 cacheCheck456)) (range_split (range_split cacheCheck480 cacheCheck504) (range_split cacheCheck528 cacheCheck552))) (range_split cacheCheck576 cacheCheck600))) i (Nat.zero_le i) hi

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked3_0 : ∀ j, 0 ≤ j → j < 5 → testState Parent emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 3) 5 0 = true)

theorem level3 : ∀ j, 0 ≤ j → j < 5 → testState Parent emptyCut 3 j = true := checked3_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_0 : ∀ j, 0 ≤ j → j < 22 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 22 0 = true)

theorem level4 : ∀ j, 0 ≤ j → j < 22 → testState Parent emptyCut 4 j = true := checked4_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_168 : ∀ j, 168 ≤ j → j < 183 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 15 168 = true)

theorem level5 : ∀ j, 0 ≤ j → j < 183 → testState Parent emptyCut 5 j = true := (range_split (range_split (range_split checked5_0 checked5_24) (range_split checked5_48 checked5_72)) (range_split (range_split checked5_96 checked5_120) (range_split checked5_144 checked5_168)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_360 : ∀ j, 360 ≤ j → j < 384 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_384 : ∀ j, 384 ≤ j → j < 408 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_408 : ∀ j, 408 ≤ j → j < 432 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 408 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_432 : ∀ j, 432 ≤ j → j < 456 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 432 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_456 : ∀ j, 456 ≤ j → j < 480 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 456 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_480 : ∀ j, 480 ≤ j → j < 504 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 480 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_504 : ∀ j, 504 ≤ j → j < 528 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 504 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_528 : ∀ j, 528 ≤ j → j < 552 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 528 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_552 : ∀ j, 552 ≤ j → j < 576 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 552 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_576 : ∀ j, 576 ≤ j → j < 600 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 576 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_600 : ∀ j, 600 ≤ j → j < 624 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 600 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_624 : ∀ j, 624 ≤ j → j < 648 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 624 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_648 : ∀ j, 648 ≤ j → j < 672 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 648 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_672 : ∀ j, 672 ≤ j → j < 696 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 672 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_696 : ∀ j, 696 ≤ j → j < 720 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 696 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_720 : ∀ j, 720 ≤ j → j < 744 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 720 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_744 : ∀ j, 744 ≤ j → j < 768 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 744 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_768 : ∀ j, 768 ≤ j → j < 792 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 768 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_792 : ∀ j, 792 ≤ j → j < 816 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 792 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_816 : ∀ j, 816 ≤ j → j < 840 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 816 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_840 : ∀ j, 840 ≤ j → j < 864 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 840 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_864 : ∀ j, 864 ≤ j → j < 888 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 864 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_888 : ∀ j, 888 ≤ j → j < 912 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 888 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_912 : ∀ j, 912 ≤ j → j < 936 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 912 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_936 : ∀ j, 936 ≤ j → j < 960 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 936 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_960 : ∀ j, 960 ≤ j → j < 984 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 960 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_984 : ∀ j, 984 ≤ j → j < 1008 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 984 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_1008 : ∀ j, 1008 ≤ j → j < 1032 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 1008 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_1032 : ∀ j, 1032 ≤ j → j < 1056 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 24 1032 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked6_1056 : ∀ j, 1056 ≤ j → j < 1061 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 5 1056 = true)

theorem level6 : ∀ j, 0 ≤ j → j < 1061 → testState Parent emptyCut 6 j = true := (range_split (range_split (range_split (range_split (range_split (range_split checked6_0 checked6_24) (range_split checked6_48 checked6_72)) (range_split (range_split checked6_96 checked6_120) (range_split checked6_144 checked6_168))) (range_split (range_split (range_split checked6_192 checked6_216) (range_split checked6_240 checked6_264)) (range_split (range_split checked6_288 checked6_312) (range_split checked6_336 checked6_360)))) (range_split (range_split (range_split (range_split checked6_384 checked6_408) (range_split checked6_432 checked6_456)) (range_split (range_split checked6_480 checked6_504) (range_split checked6_528 checked6_552))) (range_split (range_split (range_split checked6_576 checked6_600) (range_split checked6_624 checked6_648)) (range_split (range_split checked6_672 checked6_696) (range_split checked6_720 checked6_744))))) (range_split (range_split (range_split (range_split checked6_768 checked6_792) (range_split checked6_816 checked6_840)) (range_split (range_split checked6_864 checked6_888) (range_split checked6_912 checked6_936))) (range_split (range_split (range_split checked6_960 checked6_984) (range_split checked6_1008 checked6_1032)) checked6_1056)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_360 : ∀ j, 360 ≤ j → j < 384 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_384 : ∀ j, 384 ≤ j → j < 408 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_408 : ∀ j, 408 ≤ j → j < 432 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 408 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_432 : ∀ j, 432 ≤ j → j < 456 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 432 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_456 : ∀ j, 456 ≤ j → j < 480 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 456 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_480 : ∀ j, 480 ≤ j → j < 504 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 480 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_504 : ∀ j, 504 ≤ j → j < 528 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 504 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_528 : ∀ j, 528 ≤ j → j < 552 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 528 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_552 : ∀ j, 552 ≤ j → j < 576 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 552 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_576 : ∀ j, 576 ≤ j → j < 600 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 576 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_600 : ∀ j, 600 ≤ j → j < 624 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 600 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_624 : ∀ j, 624 ≤ j → j < 648 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 624 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_648 : ∀ j, 648 ≤ j → j < 672 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 648 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_672 : ∀ j, 672 ≤ j → j < 696 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 672 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_696 : ∀ j, 696 ≤ j → j < 720 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 696 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_720 : ∀ j, 720 ≤ j → j < 744 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 720 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_744 : ∀ j, 744 ≤ j → j < 768 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 744 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_768 : ∀ j, 768 ≤ j → j < 792 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 768 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_792 : ∀ j, 792 ≤ j → j < 816 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 792 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_816 : ∀ j, 816 ≤ j → j < 840 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 816 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_840 : ∀ j, 840 ≤ j → j < 864 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 840 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_864 : ∀ j, 864 ≤ j → j < 888 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 864 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_888 : ∀ j, 888 ≤ j → j < 912 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 888 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_912 : ∀ j, 912 ≤ j → j < 936 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 912 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_936 : ∀ j, 936 ≤ j → j < 960 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 936 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_960 : ∀ j, 960 ≤ j → j < 984 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 960 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_984 : ∀ j, 984 ≤ j → j < 1008 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 984 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_1008 : ∀ j, 1008 ≤ j → j < 1032 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 1008 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_1032 : ∀ j, 1032 ≤ j → j < 1040 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 8 1032 = true)

theorem level7 : ∀ j, 0 ≤ j → j < 1040 → testState Parent emptyCut 7 j = true := (range_split (range_split (range_split (range_split (range_split (range_split checked7_0 checked7_24) (range_split checked7_48 checked7_72)) (range_split (range_split checked7_96 checked7_120) (range_split checked7_144 checked7_168))) (range_split (range_split (range_split checked7_192 checked7_216) (range_split checked7_240 checked7_264)) (range_split (range_split checked7_288 checked7_312) (range_split checked7_336 checked7_360)))) (range_split (range_split (range_split (range_split checked7_384 checked7_408) (range_split checked7_432 checked7_456)) (range_split (range_split checked7_480 checked7_504) (range_split checked7_528 checked7_552))) (range_split (range_split (range_split checked7_576 checked7_600) (range_split checked7_624 checked7_648)) (range_split (range_split checked7_672 checked7_696) (range_split checked7_720 checked7_744))))) (range_split (range_split (range_split (range_split checked7_768 checked7_792) (range_split checked7_816 checked7_840)) (range_split (range_split checked7_864 checked7_888) (range_split checked7_912 checked7_936))) (range_split (range_split checked7_960 checked7_984) (range_split checked7_1008 checked7_1032))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked8_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 8 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 8) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked8_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent emptyCut 8 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 8) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked8_48 : ∀ j, 48 ≤ j → j < 62 → testState Parent emptyCut 8 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 8) 14 48 = true)

theorem level8 : ∀ j, 0 ≤ j → j < 62 → testState Parent emptyCut 8 j = true := (range_split (range_split checked8_0 checked8_24) checked8_48)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked9_0 : ∀ j, 0 ≤ j → j < 1 → testState Parent emptyCut 9 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 9) 1 0 = true)

theorem level9 : ∀ j, 0 ≤ j → j < 1 → testState Parent emptyCut 9 j = true := checked9_0

theorem allP : ∀ s ≤ 9, ∀ i < count Parent s, testState Parent emptyCut s i = true := by
  intro s hs
  interval_cases s

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · intro i hi
    change i < 0 at hi
    omega

  · exact fun i hi => level3 i (Nat.zero_le i) hi

  · exact fun i hi => level4 i (Nat.zero_le i) hi

  · exact fun i hi => level5 i (Nat.zero_le i) hi

  · exact fun i hi => level6 i (Nat.zero_le i) hi

  · exact fun i hi => level7 i (Nat.zero_le i) hi

  · exact fun i hi => level8 i (Nat.zero_le i) hi

  · exact fun i hi => level9 i (Nat.zero_le i) hi

theorem low : Lower (dom Parent) Parent.roots Parent.target 10 :=
  verifiedLower (C := Parent) (cut := emptyCut) (cap := 9) (start := 6)
    (by decide) (by decide +kernel) (by simp [emptyCut])
    cachedOK allP (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide)

def sampleRows : List Nat := [31, 40, 44, 55, 59, 63, 66, 79, 82, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 113, 116, 119]
def domain : Nat := dom Parent
def roots : List Nat := Parent.roots

def pt7 (r : Nat) : Fin 7 → Bool := fun i => (sampleRows.getD r 0).testBit i.val
theorem roots_bits : ∀ r : Fin 23, roots.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem domain_lt : ∀ r : Fin 23, domain.testBit r.val = true := by decide +kernel
theorem lower_to_circuit7 (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 23, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst domain T)
    (hlow : Lower domain roots T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots, Avail mask256 roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots hfan 0 roots roots rfl hsup0
  set out := (execN C.gates roots).getD C.output 0
  have hout : out &&& domain = T &&& domain := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 23
    · rw [domain_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : domain.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : domain < 2 ^ 23 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : domain &&& mask256 = domain := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& domain = T &&& domain := by
    rw [Nat.and_assoc, Nat.and_comm mask256 domain, hd63, hout]
  have hnc_m : ¬ IsConst domain (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail domain roots w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 domain, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach domain roots 0 roots from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega



def fn (x : Fin 7 → Bool) : Bool := (340194096363725277808245331675263795200 : Nat).testBit (tableIndex x)
theorem target_ok : ∀ r : Fin 23, Parent.target.testBit r.val = fn (pt7 r.val) := by decide +kernel
theorem lower : ∀ t : Nat, HasCircuitSize 7 fn t → 10 ≤ t :=
  lower_to_circuit7 fn Parent.target 10 target_ok (by
    change ¬ (Parent.target &&& domain = 0 ∨ Parent.target &&& domain = domain)
    decide +kernel) low

def wit : Circuit := ⟨[⟨.and, [3,5]⟩, ⟨.or, [1,7]⟩, ⟨.or, [0,8]⟩, ⟨.or, [2,8]⟩, ⟨.and, [2,7]⟩, ⟨.and, [5,10]⟩, ⟨.or, [4,12]⟩, ⟨.and, [9,13]⟩, ⟨.and, [6,14]⟩, ⟨.or, [11,15]⟩], 16⟩
set_option maxRecDepth 40000 in
theorem upper : HasCircuitSize 7 fn 10 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_103840__k10.Data

theorem PEqualNP.Outside.V_meta_103840__k10 :
  (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194096363725277808245331675263795200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_103840__k10.Data.upper, PEqualNP.Outside.V_meta_103840__k10.Data.lower⟩
