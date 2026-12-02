import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126323__k10.Core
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
    (root : span (fun s => cut s C.roots || present C s C.roots || !coversP C.pairs s C.roots) (cap+1-start) start = true)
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
    simp only [Bool.or_eq_true, or_assoc] at hr
    rcases hr with hc | hc | hb
    · exact hcut s _ hc hrun'
    · obtain ⟨i, hi, hh⟩ := present_run hc hrun'
      exact goodState hd hpairs hcut hCache check s (by omega) i hi hh
    · rw [coversP_ok hd C.pairs hpairs hrun'] at hb
      contradiction
  · have hcov := unorientedCov_ok hd C.pairs hpairs hrun'
    have hb := proper _ (List.mem_sublists.2 hz) heq
    rw [hb] at hcov
    exact (by decide : (false : Bool) ≠ true) hcov

end PEqualNP.Outside.V_meta_126323__k10.Core

namespace PEqualNP.Outside.V_meta_126323__k10.Data
open PEqualNP.Outside.V_meta_126323__k10.Core PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def dataP0 : List Nat := []

def hashP0 : List Nat := [0x0]

def dataP1 : List Nat := []

def hashP1 : List Nat := [0x0]

def dataP2 : List Nat := []

def hashP2 : List Nat := [0x0]

def dataP3 : List Nat := [0x88ca531ff869efe7a0000000011194a43530d3df8e00000000000001b394f5353cd7c00000000000036729d75f753500000000000006cdf17f61ea6a0000000000000d98a30d3dd4d400000000000019394e1a7bf9e8000000000000326b8c24a7fc000000000000005013d66f8ea6a00000000000008acaece53e6be00000000000011595d9ca75d7c00000000000022b2bb31461a78000000000000454556729c34f00000000000008a8aace51869e]

def hashP3 : List Nat := [0x1c0000280a010000000000000100680c00602c048010000000100000000003007]

def dataP4 : List Nat := [0x22b2b3cb0d9ca7f1c000000000456567961b37c7fc00000000008acaca28367f9ff80000000001157f59fe70d3dd4d40000000022a2ab3fcebafbfe00000000004545567f9c34f7fcac000000008a8aacff3869eff95000000001151559fe70d3dff000000000022a2ab3fce1a7bfc00000000004545567f9c34f75000000000008a8aacff38600c34f000000001151559fe70929ff000000000022a2ab38059fe70d3c000000004545566f8c34f7fc00000000008a8a9300d869eff8000000000115151e586cff3ff0000000000228f4b3fce1a7ba9a800000000450416729c34f75350000000008a08056576729c34f0000000011194dbcaf0d3df8e00000000022329b38061a7bf9e8000000004445567f9c34f7fc000000000081c7ece53869eea6a000000001038f8acaece53869e00000000201ffb37c61a7ba9a800000000401ff67f9d75f7535000000000803fecff3869eeaea800000001007fd9be30d3dd4d400000000200ffb37c61253a9a800000000401fe9907c34f7535000000000803fcf2c366f8ea6a000000001007f8acaecff3aebe00000000200ff1595d9be30d3c00000000401fe2a2ab3fce1a7800000000803facdf1869eea6a000000001007cd9be30d3dd4d400000000200f8b37c61a7ba9a800000000401a966f8c34f75350000000008027acff3d4d4f37f000000001004f59be30d3dd4d4,
0x278feb3fce1a7ba9a8000000004f1e967f9c34f75350000000009e182cff3d4d4feb08000000013c3059be3a9a9ff000000000025141b3fcf5353fe00000000004a1a967f9c34f7f3d00000000094102cdf1d4d4ff8000000000115ffd9be30d3dd4d40000000022b2bb3fcebafbfe56000000004565767f9d75f7fc80000000008acaecff3aebeff800000000011595d9fe75d7dd4000000000022b2bb3fceb8035d7c000000004565767f9d35f7fc00000000008acaecff3869eff150000000011595d9fe70d3dfc200000000022b2bb3fce1a7b5c40000000004565767f9c3006baf8000000008acaece53869eff7f0000000011595d9ca70d3dfcf40000000022b2bb394e1a7bf1c000000000456576729c34f7e080000000008acaece0167f9d75f0000000011595d9be35f7fff000000000022b2bb37c61a7bfe56000000004565766f8c34f7fc00000000008acaecdf1869eff000000000011595d9be30d3dd4000000000022b2bb37c618030d3c000000004565766f8c24a7fc00000000008acaecdf16700c34f0000000011595d9802cdf1869e0000000022b2bb07059ca70d3c00000000456576020b394e1a78000000008acae4e53869efc700000000011595c9ae35d7dff000000000022b2b935c61a7bfe0000000000456569907c34f7fc00000000008acad31ad869efc700000000011595a601b5d7dff00,
0x344d0b07061a73fe00000000006880166f8c34f7535000000000c9ee70d3dfcf4ff800000000019394e1a7ba9a9f8e000000000326b8d75f75353fe000000000064d71869eea6a7fc0000000000c1a630c01d4d4f870000000001834c5838389a9ff000000000030600b37c61a7ba9a800000000533ff66f8c34f7535000000000a641f0d3dd4d4ff838000000014c83e1a7ba9a9ff000000000029907c34f75353fc00000000005320f869eea007535000000000a641f0c01869eea6a0000000014c83e1253a9a9ff000000000029907b38061a7ba9a8000000005320f6600c34f7535000000000a63fecdf1869eea6a0000000014c6b61a7ba9a9f8e00000000029806d75f75353fe00000000005300d869eeaeaffc0000000000a0a7acff3d4d4fc70000000001404f59fe7a9a9fefe0000000027b6bb37c75353fe00000000004f4d567f9ea6a7fc00000000009e7fecdf1869eea6a0000000013cb0d9fe7ababff000000000027961b3fcf5353fcc0000000004f2c367f9ea6a7f180000000009e586cff3d440fe7a0000000013cb0d9ca7a9a9f8e00000000027961b37c75353fec2000000004f2c366f8ea6a7fc00000000009e586cdf1d4d4ff000000000013cb0d9be3a801d4d40000000027961b37c61803a9a8000000004f2c366f8b38075350000000009e586cc0166f8ea6a0000000013cb0a641fa9a9ff00,
0x366f8c34f75353fe56000000006cdf1869eea6a7fc1c00000000d9be30d3dd4d4ff83000000001b37c61a7ba9a9ff0100000000366f8c34f75353fe00000000006cdf1869eea6a7f80000000000d9be30d3dd4d4fe00000000001b37c61a7ba9a9f70000000000366f8c34f75353ec00000000006cdf1869eea6a79c0000000000d9be30d3dd4d4f300000000001b37c61a7ba9a9d60000000000366f8c34f75003a9a8000000006cdf1869ee26a7fc0000000000d9be30d39d4d4ff80000000001b37c61a63a9a9ff0000000000366f8c34a75353fe00000000006cdf18600c34f7535000000000d9be30929d4d4ff80000000001b37c61253a9a9fe0000000000366f8c24a75003a9a8000000006cdf18494e8607fc0000000000d9be309298600ea6a000000001b37c610030d3dd4d400000000366f8c20061253a9a8000000006cdf16700ea6a79e7800000000d9be2ce01869eea6a000000001b37c59c030929d4d40000000036600c34f75353edf8000000006cc0166f8ea6a79a7800000000d9802cdf1869eea6a000000001b30059be30929d4d400000000364f0c34f75b73fe00000000006c9e1869cea6a7fc0000000000d93c30d31d4d4ff80000000001b07059ca70d3dd4d400000000360e0b38061a73a9a8000000006c0416729c34f7535000000000d1b62c1c18494ff80000000001a26859be30929ff00,
0x367f9c34f75757fc00000000006cff3869eea807575400000000d9fe70d3dd4d4ff30000000001b3fce1a7ba9a9fe2a00000000367f9c34f75353f8c0000000006cff3869eea6a7f08000000000d9fe70d3dd4d4eb85800000001b3fce1a7ba9a9d50100000000367f9c34f75113f1c0000000006cff3869eea207f3d000000000d9fe70d3dd400ebee800000001b3fce1a7ba801d5d500000000367f9c34f6bcaff9e8000000006cff3869ed7107535000000000d9fe70d3dacb4ff80000000001b3fce1a7b0e17d4d400000000367f9c34f61c07a9a8000000006cff38600d75f7535000000000d9fe70c01869eeaea800000001b3fce1657a9a9ff0000000000367f9c24a75757fe00000000006cff38494d75f7fc0000000000d9fe6fec3d4d4ff7f000000001b3fcdf587a9a9f8e00000000036769c34f75353f1c0000000006ce53869eea6a7fbf800000000d9ca70d3dd4d4fe7a000000001b394e1a7ba9a9f8e00000000036729c34f75353f040000000006ce01869eee6b7f3d000000000d9c030d3dd4d4fb7e000000001b38061a73a9a9f0e00000000036700b3fcebafba9a8000000006ce0167f9c34f7575400000000d9be3a9a9e79eff80000000001b37c75353cd3dff0000000000366f8d7dff5353fe00000000006cdf1879fea6a7fc0000000000d9be30d3dd5d5ff80000000001b37c61a7ba9a9ff61,
0x4565698ffc34f7dff7f1c000008acad31ff67f9c34f7f3d000011595a4352cff3869efc700000223294c7fe1a7ba9a9f8e00000401febb2fb3fce1a7bf9e8000080351765f67f9c34f7e38000000000d9fe7a9a9e6feffb0800000001b3fcebafba9a9ff2b00000000367f9d75f75353fe40000000006cff3aebeea6a7fc0000000000d9fe75d7dd400ea6a000000001b3fceb8035d7dd4d400000000367f9d35f75353fe00000000006cff3869eeeeaffc0000000000d9fe70d3dd5d5ff80800000001b3fce1a7bababff00]

def hashP4 : List Nat := [0x15419c00044116000000000000003c8000000000000000000000009000000000cf04a31410051190210000c00ac000000000000d00000017e000000000000000004b000354000000222700000000000000000,
0xec1500000007e000000000002f40000015a130050001460ac3585d084050440b416400045000066000000000000600006900015c000000da2ac00000178000000000d00001c80c000000180040000b80008e0bc0002901f,
0x90034000000000001e800000000000000001361cc38000000000000cc0000006c0811a8234430001321700e80307c0d800000000268058000e80003000002a2c40000018c04c378000000006108f,
0xf62900000e0000000003b0000000009d0001600000000011c4280000001c4f0000000000000003200004000000000400a1078000000000d40000006c0c21c44480000000000000000084690920f00c800000,
0xaa0004b8010fa1001402706e0580002400000000000000000000000000e8000000002a4000c70a62ec00000054358000170000000000002413400000000000410350002e80005b000000670000360000000000000000000,
0x90344578261580bc3f8a61ae1f8080000cc13c000000001041e8001502d40101c1a000000000000000248930700004b0c100000000000000230160be00000000000000000270000002505c80000020c2c80000000000000,
0x598ca00000000000000000000c41402604882201e018000cd000000000001700003a8000461400000d0001dc168000000004f80018600000000000000000000000000000000017c000001a6000000c908600000000,
0x1945b80000021c318310002d8320a20002940000000000000029000000000000c41b80000014e1f04a85a000000000b000a32c0f0000000000000000000000000000000230450001280000000000039000000000000ae]

def dataP5 : List Nat := [0x401a967f9c34f75353f1c0000080352cff3869eea007e3800001006a58382cff3869eea6a0000200d4a26859fe70d3df8e00000401a89806c34f75353f1c0000080350f2c367f9ea6a7e3800001006a0affecff3869efc700000200d41595d9fe70d3df8e00000401a8071fb3fce1a7ba9a8000080342cff3869eea6a7e3800001004f59fe70d3dd4d4ff7f00002009eb3fce1a7ba9a9fcf400004013d67f9c34f75353f1fc00008027acff3869eea6a7e3800001004f59fe70c01d4d4fc7000002009eb07059fe70d3dd4d400004013c9806c34f75353f1c0000080278f3ff67f9ea6a7e3800001004f1e586cff3d4d4fc7000002009e1595d9fe70d3df8e000004013c071fb3fce1a7ba9a8000080262cff3869eea6a7e3800001004a59fe70d3dd4d4fc70000000001b3fcebafba9a9ff0000000000367f9c34f75757fe00000000006ce53869eea6a7e38000000000d9be30d3dd4d4ff80000000001b37c61a7ba9a9fe0000000000366f8c34f75003a9a8000000006cdf18600c34f7535000000000d9be30929d4d4ff80000000001b37c59c030d3dd4d40000000036600b37c61a7ba9a8000000005320f869eea6a7fc00000000009e586cdf1d4d4ff800000000011595d9fe75d7dff000000000022b2bb394e1a7bf1c0000000004565766f8c34f7fc00000000008a8aacff3869eff80000000001007fd9be30d3dd4d4,
0x401fe7961b3fcf5353f1c00000803fcf2c360e0b3fcf53500001007f9e585300dd4d4fc700000200ff3c3059fe70d3dd4d40000401fe78603cb0d9fe7a9a80000803fc565767f9c34f7fbf80001007f8acaecff3869efe7a0000200ff1595d9fe70d3df8e00000401fe2b2bb07059fe70d3c0000803fc56569806c34f7e3800001007f8acacf2c367f9fc700000200ff141059fe70d3dd4d40000401fe28201595d9fe70d3c0000803fc0e3f67f9c34f753500001007f81c7d300d869eea6a0000200ff038f9e586cff3d4d40000401fe071f1595d9fe70d3c0000803fc0e3367f9c34f753500001007f80c2ecff3869eea6a0000200ff0080d9fe70d3dd4d40000401fd67f9c34f75353fdfc0000803facff3869eea6a7e3800001007ed9fe70d3dd4d4fc700000200f9b3fce1a7ba9a9fefe0000401f367f9c34f75353f9e80000803e6cff3869eea6a7e3800001007cd9c030d3dd4d4fc700000200f9b07059fe70d3dd4d40000401f298ffc34f75353f1c00000803e5300d869eea6a7e3800001007c9e586cff3d4d4fc700000200f91595d9fe70d3df8e00000401f2071fb3fce1a7ba9a80000803d2cff3869eea6a7f3d00001007a59fe70d3dd4d4fc700000200deb3fce1a7ba9a9f8e00000401a967fdc34f75353f1c0000080352cff3869eea6a7fbf80001006a59fe70d3dd4d4fe7a0000200d4b3fce1a7ba9a9f8f4,
0x401ff67f9c34f75353fdf00000803fecff3869eea6a7fb800001007fd9fe70d3dd4d4fe7a0000200ffb3fce1a7ba9a9fcf00000401ff67f9c34f75353f9c00000803fecff3869eea6a7e3f80001007fd9fe70d3dd4d4fc7a0000200ffb3fce1a7ba9a9f8e60000401ff67f9c34f75353f1c00000803fecff3869eea6a7d3d00001007fd9fe70d3dd4d4f8700000200ffb3fce1a7ba9a9e6fe0000401ff67f9c34f75353c1c00000803fecff3869eea6a75f7c0001007fd9fe70d3dd0c0fe7a0000200ffb3fce1a7b89a9f8e00000401ff67f9c34f61e7fa9a80000803fecff3869cea6a7e3800001007fd9fe70d31d4d4fc700000200ffb3fce1253adbdf8e00000401ff67f9c24a75353fdfc0000803fecf31869eea6a7e3800001007fd9be30d3dd4d4ff800000200ffb37c61a7ba9a9fefe0000401ff66f8c34f75353f1c00000803fecdf167f9c34f753500001007fd93c2cff3869eea6a0000200ffb07ce1a7ba9a9f8e00000401ff60e0b3fce1a7ba9a80000803fe89a967f9c34f7e3800001007fd1342cff3869efe7a0000200ff834c583830d3dd4d40000401fe9f1fb3fce1a7ba9a80000803fd300d869eea6a7fbf80001007fa601b0d3dd4d4fe7a0000200ff4c0361a7ba9a9f8e60000401fe9806c34f75353f1c00000803fd300d60e0c34f753500001007f9e586cff3d4d4ff7f0000200ff3cb0d9fe7a9a9fcf4,
0x4063f67f9c34f75353fe00000080c7ecff3869eea007535000010187d9fe70d3dd4d4ff8000002030bb3fce1a7bafbfff0000004061767f9c34f75b7bfe00000080c2ecff3869eea6a7fc2c00010185d9fe70d3dd4d4ff8000002030bb3fce1a7ba9a9fc0000004061767f9c34f75003a9a8000080c2ecff3869ee8607fc0000010185d9fe70c01869eea6a00002030bb38059fe70d3dd4d400004061744d0b3fce1a7bfe00000080c2d300d869eea6a7fc00000101859e586cff3d4d4ff8000002030b1595d9fe70d3dff0000004061367f9c34f75353fe00000080a7acff3869eea6a7e380000101050a082cff3869eff800000201ffb3fce1a7ba9a9fefe0000403ff67f9c34f75353f1c000008047ecff3869eea6a7fc000001008fd9fe70c01869eea6a000020107b3fce1a7ba9a9ff0000004020367f9c3cff5353fe00000080406cff3869eeaeaffc0000010080d9fe70d3dd4d4ff80800020101b3fce1a7ba9a9ff0000004020367f9c34f75353fc00000080406cff3869eea007535000010080d9fe70c01869eea6a000020101b3fce1253a9a9ff000000402036700b3fce1a7ba9a8000080406cdf1869eea6a7fc0000010080a601b0d3dd4d4ff800000201013cb0d9fe7a9a9ff000000402022b2bb3fce1a7bfe000000803fecffb869eea6a7e3800001007fd9fe70d3dd6defe7a0000200ffb3fce1a7ba9a9fefe,
0x40e3f44d4b3fce1a7bfe00000081c7e880167f9c34f753500001038fc1a62cff38600ea6a00002071f830059fe70d3dd4d4000040e3e98ffb3fce1a7ba9a8000081c7d300d869eea6a7fc180001038fa601b0d3dd4d4ff8000002071f4c0361a7ba801d4d4000040e3e9806c30061a7ba9a8000081c7d300d6700c34f753500001038f9e7fecff3869eea6a00002071f3cb0d9fe7a9a9ff61000040e3e7961b3fcf5353fe00000081c7cf2c367f9ea00753500001038f9e586cff38600ea6a00002071f3cb0d9c02cff3d4d4000040e3e79614c0375353fe00000081c7c57ff67f9c34f753500001038f8acaecff3869eff9580002071f1595d9fe70d3dff00000040e3e2b2bb3fce1a7ba800000081c7c565767f9c30061a780001038f8acaece0167f9c34f00002071f1595a601b0d3dff00000040e3e2b2b3cb0d9fe7fe00000081c76cff3869eea6a7fc000001038cd9fff0d3dd4d4ff80000020719b3fce1a7ba9a9ff00000040e3367f9c34f75003a9a8000081c66cff38600c34f753500001038cd9c030d3dd4d4ff80000020719b38059fe70d3dd4d4000040e3360e0c34f75353fe00000081c653e3f869eea6a7fc000001038ca601b0d3dd4d4ff800000207193cb0d9fe7a9a9ff00000040e322b2bb3fce1a7bfe0000008187acff3879fea6a7fc00000101ffd9fe70d3dd4d4fe7a0000203ffb3fce1a7ba9a9f8e0,
0x450402b2b3cb0d9fe7fe00000088fe6cff3869eea6a7e38000011195d9fe70d3df8e0ff80000022329b3fce1a7bf9e9ff0000004465367f9c34f7e383fe56000088ca6ce01869eea6a7e380000111948acaece01869efc70000022020b3fce1a7ba9a9ff000000440402b2bb3fce1a7bfe00000087c7ecff3869eea6a7fc0000010c80d9fe70d3dd4d4ff800000218ffb3fce1a7ba9a9f8e0000041e3f67f9c34f75353fe00000082c2ecff3869eea6a7fc000001047fd9fe70d3dd4d4fc70000020802b38061a7ba9a9f8e0000040e3f67fdc34f75353fe00000081c7ecff3869eea6a7fd840001038fd9fe70d3dd4d4ff9580002071fb3fce1a7ba9a9ff06000040e3f67f9c34f75353fe00000081c7ecff3869eea6a7f8000001038fd9fe70d3dd4d4fe0000002071fb3fce1a7ba9a9f700000040e3f67f9c34f75353ce00000081c7ecff3869eea6a75c000001038fd9fe70d3dd4d4eb0000002071fb3fce1a7ba801d4d4000040e3f67f9c34f71353fe00000081c7ecff3869ec380753500001038fd9fe70d39d4d4ff8000002071fb3fce1a63a9a9ff00000040e3f67f9c30061a7ba9a8000081c7ecff38494eb6f7fc000001038fd9fe70801869eea6a00002071fb3cc61a7ba9a9ff00000040e3f6719c34f75353fe00000081c7ece01869eea6a7dff40001038fd9c02cff3869eea6a00002071fb37c61a7ba9a9ff00,
0x456567961b3fcfe383fec200008acacf2c367f9fc707fcac000115959e586cff3f8e0ff80000022b2b3cb0d9fe7a801f8e00000456567961b3fce1803f1c000008acacf2c36700b3fcfe380000115959e586c1c167f9ff80000022b2b3cb0a601bf1c1ff000000456567860b3fce1a7bfe0000008acacf0c07961b3fcffc00000115958affecff3869efc70000022a2ab3fce1a7bfdfdff0000004545567f9c34f7e383fe0000008a8aacff3869eea6a7fc00000115150acaecff3869eff800000229ffb3fce1a7ba9a9f8e000004524367f9c34f7f3d3fe0000008a486cff38494fc707fc000001147059fe70d3dd4d4ff800000228e0b3fce1a7ba801d4d40000451c02bffb3fce1a7ba9a800008a082cff3aebeea6a7fc000001141059fe70d3dfcf4ff80000022820b3fce1a7ba9a9ff2b00004504167f9c34f75353fe4000008a082cff3869eea6a7fc000001141059fe70d3dd400ea6a000022820b3fce18030d3dd4d400004504167f9c24a61a7bfe0000008a082ce0167f9c34f75350000114102601b0d3dd4d4ff800000228203cb0d9fe7a9a9ff000000450402b2bb3fcebafbfe0000008a080565767f9c34f7fcac000114100acaecff3869eff900000228201595d9fe70d3dff000000450402b2bb3fce1a7ba80000008a080565767f9c30061a78000114100acaece0167f9c34f0000228201595a601b0d3dff00,
0x456576798c34f7e383fe0000008acaece53869efc707fcac00011595d9ca70d3df8e0ff80000022b2bb394e1a7ba9a9f8e00000456576729b3fce1a7bf1c000008acaece01869efbfefe38000011595d9c02cff3869eff7f000022b2bb38059fe70d3dfcf40000456576700b3fce1a7bf1c000008acaecdf1869eff7f7fc0000011595d9be30d3df8e0ff80000022b2bb37c61a7ba9a9ff0000004565766f8b3fce1a7bfe0000008acaec9e167f9c34f7fc0000011595d8fa70d3df8e0ff80000022b2bb07059fe70d3dff2b00004565760e0b3fce1a7bfe0000008acaec1c167f9c34f7500000011595d8382cff38600c34f000022b2bb07059c02cff3869e0000456574400b3fce1a7bf1c000008acae4f73869efc707fc0000011595c1a62cff38600fc70000022b2b834c583830d3dff000000456570600b3fce1a7bf1c000008acad3e3f67f9c34f7fc0000011595a63fecff3869efc70000022b2b4c0361a7bfdfdff000000456569806c34f7f3d3fe0000008acad300d869efc737fc0000011595a601b0d3df8e0ff95800022b2b4c0361a7bf1c1ff060000456569806c34f7e383fe0000008acad300d869eea007e38000011595a601b0c01869efc70000022b2b4c0359c030d3df8e00000456569806b07061a7bfe0000008acacf3ff67f9c34f7e380000115959e586cff3fefeff80000022b2b3cb0d9fe7f9e9ff00,
0x4565767f9c34f7e383fe5600008acaecff3869efc707fca400011595d9fe70d3df8e0ff90000022b2bb3fce1a7bf1c1ff0a00004565767f9c34f7e383fe0c00008acaecff3869efc707fc0000011595d9fe70d3df8e0ff00000022b2bb3fce1a7bf1c1fc0000004565767f9c34f7e083fe5600008acaecff3869efc107fc0000011595d9fe70d3df700fc70000022b2bb3fce1a7be9e9ff0000004565767f9c34f7c383fe0000008acaecff3869ef3807e38000011595d9fe70d3de6feff80000022b2bb3fce1a7bc1c1ff0000004565767f9c34f75f7ffe0000008acaecff3869eeb007e38000011595d9fe70d3dd400ff7f000022b2bb3fce1a7ba801fcf400004565767f9c34f75003f9c000008acaecff3869eea007e38000011595d9fe70d3daf2bfc70000022b2bb3fce1a7b5e01f8e000004565767f9c34f6bafbfe0000008acaecff3869ed4507fc0000011595d9fe70d3d879fff80000022b2bb3fce1a73f1c1ff0000004565767f9c34c7e383fe0000008acaecff3860ac34f7e38000011595d9fe70c01869eff7f000022b2bb3fce18030d3dfee000004565767f9c30061a7bf9e800008acaecff38600c34f7e38000011595d9fe70929fefeff80000022b2bb3fce10030d3df8e000004565767f9c1457e383fe0000008acaecff36f2bc34f7e38000011595d9fe6de01869efc70000022b2bb3fcda3830d3dff00,
0x4f0c07961b3fce1803a9a800009e180f2c36700b3fcf535000013c301e585300dd4d4ff80000027161b3fcf5353f1c1ff0000004c3f367f9c34f75353f1c0000098586fff3d4d4fc707fc00000130b0d9fe70c01d4d4fc700000261613c3059fe7a9a9ff0000004c0c167f9c34f75353fe00000098180f2c367f9ea6a7fc0000012a2a59fe70d3df8e0ff800000250d4b3fce1a7ba9a9f8e000004a08167f9ea6a7fbfbfe00000094102cff3869efe7a7fc00000128201e586cff3fcf4ff80000023b2bb3fce1a7bf1c1ff00000045e7f67f9c34f7f3d3fe0000008affecff3869eea6a7fbf8000115ffd9fe70d3dd4d4fe7a000022bffb3fce1a7ba9a9fce00000457ff67f9c34f75353f1c000008affec1c167f9c34f75350000115ffa601b0d3dd4d4fc70000022bff3cb0d9fe7a9a9f8e000004565767f9d7dfffbfbfe0000008acaecff3aebefc707fc0000011595d9fe75d7dd4d4ff80000022b2bb3fce1a7bfdfdff2b00004565767f9c34f7fbfbfe0000008acaecff3869eff7c7fc0000011595d9fe70d3dfee0ff80000022b2bb3fce1a7bfc01fefe00004565767f9c34f7f3d3fe5600008acaecff3869efe7a7fc0000011595d9fe70d3dfcf0ff80000022b2bb3fce1a7bf9c1ff0000004565767f9c34f7f003f9e800008acaecff3869efd757fc0000011595d9fe70d3df8e6ff80000022b2bb3fce1a7bf1c1ff61,
0x4f2c360e0b3fcf5353fe0000009e586c1c167f9ea007535000013cb0d8382cff38600ea6a000027961b07059c02cff3d4d400004f2c344d0b3fcff3d3fe0000009e586880167f9ea6a7e38000013cb0c1a62c1c1d4d4ff80000027961830059fe7a9a9f8e000004f2c29f1fb3fcf5353fe0000009e58531ff67f9ea6a7e38000013cb0a601ba9a9fefeff800000279614c0375353f9e9ff0000004f2c29806ea6a7e39bfe0000009e585300dd4d4fc707fd8400013cb0a601ba9a9f8e0ff830000279614c0375353f1c1ff0000004f2c29806ea0075353f1c000009e585300d8600ea6a7e38000013cb0a601ace01d4d4fc700000279614c0358383a9a9ff0000004f2c279ffb3fcf5353f1c000009e382cff3869eea6a7fc0000013c7059fe70c01869eea6a0000278e03cffd9fe70d3dd4d400004f0c167f9ea6a7fbfbfe0000009e182cff3d4d4fefaffc0000013c3059fe7a9a9f9e1ff80000027860b3fcf5353adbdff0000004f0c167f9c34f75353fec200009e182cff3869eea6a7fd8000013c3059fe70d3dd4d4ff80000027860b3fce1a7ba801d4d400004f0c167f9c30061a7ba9a800009e182ce0167f9c34f7535000013c3041a62cff3d4d4ff800000278604c0361a7ba9a9ff0000004f0c07961b3fcf5353fec200009e180f2c367f9ea6a7fd8000013c301e586cff3d4d4ff800000278603cb0d9fe7a801d4d4,
0x4f2c367f9ea6a7e383f80000009e586cff3d4d4fc307fd8400013cb0d9fe7a9a9f860ff80000027961b3fcf5353ee01f8e000004f2c367f9ea6a7d3d3fe0000009e586cff3d4d4f8707fc0000013cb0d9fe7a9a9e700fc70000027961b3fcf5353cdfdff0000004f2c367f9ea6a78383fe0000009e586cff3d4d4ebefffc0000013cb0d9fe7a9a9d600fc70000027961b3fcf5103a9a9f8e000004f2c367f9ea0075353fdfc00009e586cff3d400ea6a7f3d000013cb0d9fe7a801d4d4fe70000027961b3fcf5003a9a9f8e000004f2c367f9e8607f3d3fe0000009e586cff3c4d4fc707fc0000013cb0d9fe70f3fd4d4ff80000027961b3fce1803a9a9fefe00004f2c367f9c30075353fdc000009e586cff38600ea6a7f3d000013cb0d9fe70c01d4d4fc70000027961b3fce1003a9a9f8e000004f2c367f9bfb0f5353f1c000009e586cff37f00ea6a7e38000013cb0d9fe6f1c1d4d4ff80000027961b3cc75353f1c1ff0000004f2c36761b3fcf5353f1c000009e586ce01d4d4fbfefe38000013cb0d9c02cff3d4d4ff7f000027961b38059fe7a9a9fcf400004f2c36700b3fcf5353f1c000009e586cdf1d4d4ff7f7fc0000013cb0d9be3a9a9f8e0ff80000027961b37c61a7ba9a9ff0000004f2c366f8b3fcf5353fe0000009e586c9e167f9ea6a7fc0000013cb0d8382fff3d4d4ff80000027961b07059fe7a9a9ff61,
0x5300c98ffc34f75353f1c00000a60030d3dd4d4fc737fc000001486a59fe70d3dd4d4fc7000002809eb3fce1a7ba9a9f8e000005000d9e9eea6a7e383fe000000a001ac1c1869eea6a7fc0000013dffd9fe70d3dd4d4fc70000027b6bb3fcf5b7bf1c1ff0000004f6d767f9ea6a7fbfbfe0000009e7fecff3869eea6a7fbf800013cffd9fe70d3dd4d4ff700000279ffb3fce1a7ba9a9fcf400004f3ff67f9c34f75353f1c000009e7fec1c167f9c34f7535000013cffc1a62cff3d4d4fc700000279ff4c0361a7ba9a9f8e000004f2cf67f9ea6a7e383fe0000009e58ecff3d4d4fc707fc0000013cb0ddfe7a9a9f8e0ff80000027961b3fcf5b7bf9e9ff0000004f2c367f9ea6a7fbfbfec200009e586cff3d4d4ff7f7fc0000013cb0d9fe7a9a9fef8ff80000027961b3fcf5353fdc1ff0000004f2c367f9ea6a7f803fdfc00009e586cff3d4d4fe7a7fd8400013cb0d9fe7a9a9fcf4ff80000027961b3fcf5353f9e1ff0000004f2c367f9ea6a7f383fe0000009e586cff3d4d4fe007f3d000013cb0d9fe7a9a9f8e6ff80000027961b3fcf5353f1c1ff6100004f2c367f9ea6a7e383fec000009e586cff3d4d4fc707fd0000013cb0d9fe7a9a9f8e0ff95800027961b3fcf5353f1c1ff0600004f2c367f9ea6a7e383fe0000009e586cff3d4d4fc707f80000013cb0d9fe7a9a9f8e0feb0800027961b3fcf5353f1c1fd00,
0x5300d869eea6a75803f1c00000a601b0d3dd404ea6a7e38000014c0361a7ba801d4d4ff7f000029806c34f75003a9a9fcf400005300d869eea0075353f9c00000a601b0d3dd400ea6a7e39800014c0361a7ba801d4d4fc70000029806c34f74303f9e9ff0000005300d869ee26a7e383fe000000a601b0d3d9e06ea6a7e38000014c0361a7b3c01d4d4fc70000029806c34f61e7fa9a9ff0000005300d869cea6a7e383fe000000a601b0d31d4d4fc707fc0000014c036181b0d3dd4d4fc70000029806c30067a7ba9a9f8e000005300d8600c34f75353fdfc0000a601b0c01869eea6a7fb8000014c03618030d3dd4d4fe7a000029806c30061a7ba9a9f8e600005300d8600c34f75353f1c00000a601b0929d6defc707fc0000014c0361253a9a9fefeff80000029806c20061a7ba9a9f8e000005300d6700c34f75353fdfc0000a601ace01869eea6a7f3d000014c0359c030d3dd4d4fc73000029806b38061a7ba9a9f8e000005300d66f8c34f75353fe000000a601ac9e1869eea6a7fc0000014c03583830d3dd4d4ff83000029806b07061a7ba9a9ff0000005300d60e0c34f75003a9a80000a601ac1c18600c34f7535000014c0358382ce01869eea6a000029806a26861a7bf9e9ff0000005300d4400c34f75353f1c00000a601a0d318600ea6a7e38000014c03418030d3dd4d4fc700000298064f8fe1a7ba9a9ff00,
0x5320f66f8c34f75353fe000000a63ff0d3dd4d4fbfefe38000014c7fd9fe70d3dd4d4ff7f0000298ffb3fce1a7ba9a9fcf40000531ff67f9c34f75353f1c00000a63fec1c167f9c34f7535000014c33e1a7ba9a9f8e0ff80000029806c34f7735bf9e9ff0000005300d869eee6a7e383fe000000a601b0d3dd6defe7a7fc0000014c0361a7ba9a9fefeff83000029806c34f75353fdfdff0000005300d869eea6a7fbe3fe000000a601b0d3dd4d4ff707fc0000014c0361a7ba9a9fe00ff7f000029806c34f75353f9edff0000005300d869eea6a7f3d3fe0c0000a601b0d3dd4d4fe7a7fc0000014c0361a7ba9a9fcf0ff80000029806c34f75353f9c1ff0000005300d869eea6a7f003f9e80000a601b0d3dd4d4fc737fc1800014c0361a7ba9a9f8e6ff80000029806c34f75353f1c9ff0000005300d869eea6a7e383fec20000a601b0d3dd4d4fc707fcac00014c0361a7ba9a9f8e0ff83000029806c34f75353f1c1ff0400005300d869eea6a7e383fe000000a601b0d3dd4d4fc707f80000014c0361a7ba9a9f8e0fe00000029806c34f75353ee01f8e000005300d869eea6a7d3d3fe000000a601b0d3dd4d4f8707fc0000014c0361a7ba9a9e700fc70000029806c34f75353cdfdff0000005300d869eea6a78383fe000000a601b0d3dd4d4ee037e38000014c0361a7ba9a9dc00fc70000029806c34f75353afbfff00,
0x60d3167f9c30075353f1c00000c1a62cff38400ea6a7e3800001834c59be30d3dd4d4ff80000030698b27861a7ba9a9ff00000060d3160e0ea6a79ffffe000000c1a62c1c1d4d4f37f7fc000001834c583830d3dd4d4ff80000030698b07061a7ba801d4d4000060d3160e0c30075353fe000000c1a62c1c18600ea6a7e3800001834c583830c01869eea6a000030698b07061253a9a9ff00000060d3160e0c04075353fe000000c1a62c1c16700c34f753500001830061a7ba9a9f7fdfc70000030600c34f75353cff3f8e0000060c0167f9c34f75353fdfc0000c1802cff3869eea6a7fbe00001830059fe70d3dd4d4ff70000030600b3fce1a7ba9a9fcf4000060c0167f9c34f75353f1c00000c1802c1c167f9c34f753500001830041a62c1c1869eea6a000030400b3fce1a7ba9a9f8e000005f3ff67f9c34f75353f1c00000be59ecff38600ea6a7e38000017cb3d83830d3dd4d4ff8000002f860b3fce1a7ba9a9ff000000577ff67f9c34f75353f1c00000aecbecff3869efe7a7fc0000015c1059fe70d3dd4d4ff80000029f1fb3fce1a7ba9a9ff00000053e3f67f9c34f75003a9a80000a7c7ecff38600c34f7535000014f8fd9c02cff3869eea6a000029f1f834c61a7ba9a9ff0000005361f67f9c34f75353fe000000a641f0d3dd4d4ff7f7fc0000014c83e1a7ba9a9f8e0ff80000029907b3fce1a7ba9a9ff00,
0x689a167f9c34f7f3d3fe000000d1342cff3869efe007f3d00001a26859fe70d3df8e0ff958000344d0b3fce1a7be9e9ff000000689a167f9c34f75003f9e80000d1342cff3869cfc707fc000001a26859fe70c01869efe7a0000344d0b3fce1253fdfdff000000689a16700b3fce1a7bf9e80000d1342cdf1869eea6a7fc000001a268583830d3df7fdff80000034400c34f75353effbf8e0000068801869eea6a7dfe7f1c00000d1002cff3c69eea6a7e3800001a20059fe70d3dd4d4ff7f000034400b3fce1a7ba9a9fcf400006880167f9c34f75353f9e00000d1002cff3869eea6a7f3800001a20059fe70d3dd4d4fc70000034400b07059fe70d3dd4d400006880144d0b3fce1a7bf9e80000d0302cff3869efe7a7fc000001a06059fe70d3df4f4ff800000327b9c34f75353f1c1ff00000060f3f67f9c34f75353fe000000c1e66cff3869eea6a7fc000001834c61a7ba9a9f4f4ff80000030698c34f75353e1c1ff00000060d31869eea6a79bfbfe000000c1a630d3dd4d4f0707fc000001834c61803a9a9f7fdfc70000030698c30075353cffff8e0000060d318600ea6a79fe7f1c00000c1a62cff3d4d4f3807e3800001834c59fe7a9a9e6feff80000030698b3fcf5353c1c1ff00000060d3167f9e26a7e383fe000000c1a62cff3879fea6a7fc000001834c59fe70c01d4d4ff7c000030698b3fce1803a9a9fee0,
0x6c80164f0b3fce1a7ba9a80000d8fa70d3dd4d4fc707fc000001b07ce1a7ba9a9f8e0ff800000360e0c34f75353f1cdff0000006c1c1869cea6a7e383fe000000d83830d31d4d4fc707fc000001b0705ffe70d3dd4d4ff800000360e0b3fcf5353cd3dff0000006c1c167f9c34f75353fec20000d8382cff3869eea6a7fcac0001b07059fe70d3dd4d4ff830000360e0b3fce1a7ba9a9ff0000006c1c167f9c34f75353fc000000d8382cff3869eea6a7f0000001b07059fe70d3dd4d4fb800000360e0b3fce1a7ba9a9f40000006c1c167f9c34f75353ce000000d8382cff3869eea6a798000001b07059fe70d3dd4d4eb000000360e0b3fce1a7ba801d4d400006c1c167f9c34f71353fe000000d8382cff3869cea6a7fc000001b07059fe70d31d4d4ff800000360e0b3fce18030d3dd4d400006c1c167f9c24a75b7bfe000000d8382cff38400c34f753500001b07059e630d3dd4d4ff800000360e0b38061a7ba9a9fff900006c1c16700c34f75353effa0000d8382ce0167f9c34f753500001b07059be30d3dd4d4ff800000347dfb3fce1a7ba9a9ff00000068fb367f9c34f75353fe000000d1b62cff3869efe7a7fc000001a36c59fe70929f8e0ff800000346d8b07061a7ba9a9ff00000068c0167f9c34f75353f1c00000d1352cff3869efc707fc000001a26861a7bcffbf8e0ff800000344d0c34f75003effbf8e0,
0x6cdf1869eea0075353f1c00000d9be30d3dd0c0ea6a7fc000001b37c618030d3dd4d4ff800000366f8c30061a7ba9a9fefe00006cdf18600c34f75353f1c00000d9be30929d4d4ff7f7fc000001b37c61253a9a9f8e0ff800000366f8c24a61a7ba9a9ff0000006cdf18080ea6a7e383fe000000d9be30101869eea6a7fc000001b37c59fe70d3dd4d4ff800000366f8b3fce1a7ba9a9fe0000006cdf167f9c34f75003a9a80000d9be2cff38600c34f753500001b37c59fe70929d4d4ff800000366f8b38061a7ba9a9ff0000006cdf16700c34f75353fdfc0000d9be2ce01869eea6a7e3800001b37c59c02cff3869eea6a0000366e0b3fce1a7ba9a9ff0000006cdc167f9c30061a7ba9a80000d9a630d3dd4d4fc707fc000001b30059fe70d3dd4d4ff7f000036600b3fce1a7ba9a9f8e000006cc0166f8c34f75353fe000000d9802cdf1869eea6a7fbf80001b30059be30d3dd4d4fc70000036600b37c59fe70d3dd4d400006c9e1869eea6a7fc03fffa0000d93c30d3dd4d4ff807ffe40001b27861a7ba9a9f7fdff800000364f0b3fce1a7ba9a9ff0000006c9e167f9c34f75353f8000000d93c2cff3869eea00753500001b27859fe70c01869eea6a0000364f0b38059fe70d3dd4d400006c9c167f9c34f75353fe000000d9382cff3869eea00753500001b20059fe70d3dd4d4fe7a000036400b3fce1a7ba9a9f8e0,
0x6ce0167f9c34f75353fdf00000d9c02cff3869eea6a7fb800001b38059fe70d3dd4d4fe7a000036700b3fce1a7ba9a9fcf000006ce0167f9c34f75353f9c00000d9c02cff3869eea6a7e3980001b38059fe70d3dd4d4fc70000036700b3fce1a7ba9a9f4f400006ce0167f9c34f75353e1c00000d9c02cff3869eea6a79bf80001b38059fe70d3dd4d4f070000036700b3fce1a7ba9a9d7df00006ce0167f9c34f74303f9e80000d9c02cff3869ee26a7e3800001b38059fe70d3d879fea6a000036700b3fce1a73a9a9f8e000006ce0167f9c34c75353f1c00000d9c02cff38494eb6f7e3800001b38059fe70929d4d4ff7f0000366f8c34f75353fe01fffe00006cdf1869eea6a7fc03fff20000d9be30d3dd4d4ff807ffe00001b37c61a7ba9a9ff00fff00000366f8c34f75353fe01ffd400006cdf1869eea6a7fc03ff3c0000d9be30d3dd4d4ff7f7fc000001b37c61a7ba9a9fef8ff800000366f8c34f75353fc01ff0000006cdf1869eea6a7f803fdfc0000d9be30d3dd4d4fe7a7fc000001b37c61a7ba9a9f8e0ff800000366f8c34f75353f1c1fe0000006cdf1869eea6a7e003fe000000d9be30d3dd4d4fbfeffc000001b37c61a7ba9a9f6fcff800000366f8c34f75353cfffff0000006cdf1869eea6a79bfbfe000000d9be30d3dd4d4eb6f7fc000001b37c61a7ba801d4d4ff800000366f8c34f75003a9a9fefe,
0x6cff38400c24a75353fdfc0000d9fe70515d4d4fc707fc000001b3fcdfd870d3dd4d4fc700000367f9bf8061a7ba9a9f8e000006cff378e0c34f75353fe000000d9fe6de57869eea6a7e3800001b3fcdbc030d3dd4d4fc700000367f9b47061a7ba9a9ff0000006cff1869eea6a7fbfbfe000000d9fe30d3dd4d4fc707fc000001b3ec61a7ba9a9f8e0ff80000036798c34f75353fdfdff0000006cf31869eea6a7f3d3fe000000d9e630d3dd4d4fc707fc000001b3cc61803a9a9f8e0ff80000036761b3fce1a7ba9a9f8e000006ce53869eea6a7e383fe560000d9ca70d3dd4d4fc707fc000001b394d9fe70d3dd4d4fc70000036719c34f75353f1c1ff0000006ce01869eea6a7fbe3fe000000d9c030d3dd4d4fc737fc000001b38061a7ba9a9f8e0ffcc000036700c34f75353f1c1ff0600006ce01869eea6a7dff7fdfc0000d9c030d3dd4d4fbfeff3d00001b38061a7ba9a9f7fdfc70000036700c34f75353eff3f8e000006ce01869eea6a7c383effa0000d9c030d3dd4d4f3fefe3800001b38061a7ba9a9e7f9fc70000036700c34f75353b9adf8e000006ce01869cea6a7e383fe000000d9c030d39d4d4fbfefe3800001b38061a63a9a9f8e0ff80000036700b3fcf5353cf3dfefe00006ce0167f9ea6a79a7bf1c00000d9c02cff3c69eea6a7e3800001b38059fe70d3dd6defe7a000036700b3fce1a7ba9a9fefe,
0x6cff38600c34f75353fdc00000d9fe70c01869eea6a7f3d00001b3fce18030d3dd4d4fe780000367f9c30061a7ba9a9fce000006cff38600c34f75353f1cc0000d9fe70c01869eea6a7e3800001b3fce18030d3dd4d4fa7a0000367f9c30061a7ba9a9f0e000006cff38600c34f75353cdfc0000d9fe70c01869eea6a79b800001b3fce18030d3dd4d4f0700000367f9c30061a7ba9a9d7df00006cff38600c34f74303f9e80000d9fe70c01869ee26a7e3800001b3fce18030d3d879fea6a0000367f9c30061a7b0e3fd4d400006cff38600c34e75353f1c00000d9fe70c018698ea6a7e3800001b3fce1253adbdfcf4ff800000367f9c24a75b7bf1c1ff0000006cff38494eb6e7e383fe000000d9fe70929d600eb6f7e3800001b3fce1253a9a9fefeff800000367f9c24a75353fdf1ff0000006cff38494ea6a7f803fdfc0000d9fe70929d4d4f37f7fc000001b3fce1253a801d6defc700000367f9c24a75003a9a9fefe00006cff38494e8607fbfbfe000000d9fe70929c6defc707fc000001b3fce12530d3dd7dfff800000367f9c24a61803adbdf8e000006cff38494c30075353fdfc0000d9fe70801869eeb6a7e3800001b3fce10030d3dd4d4ff7f0000367f9c20061a7ba9a9fee000006cff38400c34f75353f9e80000d9fe70801869eea6a7f3800001b3fce10030d3dd4d4fc700000367f9c20061253adbdf8e0,
0x6cff3869ee26a78383fe000000d9fe70d3dc4d4ea007e3800001b3fce1a7b8801d4d4fc700000367f9c34f7100389a9f8e000006cff3869ed7dfff3d3fe000000d9fe70d3daf2bea6a7e3800001b3fce1a7b5e01d4d4fc700000367f9c34f6bafba9a9ff0000006cff3869ed5d5fe383fe000000d9fe70d3da8a0ea6a7fc000001b3fce1a7b3f3fd4d4ff800000367f9c34f6781ba9a9f8e000006cff3869ecf0075353f1c00000d9fe70d3d879fea6a7fc000001b3fce1a7b0f3fd400ea6a0000367f9c34f61c7fa9a9ff0000006cff3869ec38075353f1c00000d9fe70d3d8700c3cff53500001b3fce1a73a9a9fefeff800000367f9c34e75353fdf9ff0000006cff3869cea6a7f3d3fe000000d9fe70d39d4d4fc707fc000001b3fce1a73a9a9f700fc700000367f9c34e75353e1c1ff0000006cff3869cea0075353f1c00000d9fe70d31d4d4ff7f7fc000001b3fce1a63a9a9fef8ff800000367f9c34c75353f9e9ff0000006cff38698ea6a7e383fe000000d9fe70d31d400ea6a7e3800001b3fce1a53a9a9fefeff800000367f9c30561a7ba9a9f8e000006cff38606c34f75353f1c00000d9fe70c01d4d4fc707fd840001b3fce18033d3dd4d4fc700000367f9c30061a7badbdfcf400006cff38600c34f75b53f9e80000d9fe70c01869eea6a7fbf80001b3fce18030d3dd4d4ff7c0000367f9c30061a7ba9a9fef4,
0x6cff3869eea6a75c03afbe0000d9fe70d3dd4d4eb007fbf80001b3fce1a7ba9a9d600ff700000367f9c34f75353ac01fcf400006cff3869eea6a75803f1c00000d9fe70d3dd4d4eaeaffc000001b3fce1a7ba9a1fcf4ff800000367f9c34f75303f9e9ff0000006cff3869eea2075353f1c00000d9fe70d3dd404ea6a7e3800001b3fce1a7ba801f8e0ff958000367f9c34f75003adbdfcf400006cff3869eea0075b73f1c00000d9fe70d3dd400eb6a7e3800001b3fce1a7ba801d4d4ff7f0000367f9c34f75003a9a9fef800006cff3869eea0075353fdc00000d9fe70d3dd400ea6a7f3d00001b3fce1a7ba801d4d4fe780000367f9c34f75003a9a9fce000006cff3869eea0075353f1cc0000d9fe70d3dd400ea6a7e3800001b3fce1a7ba801d4d4fa7a0000367f9c34f75003a9a9f4e000006cff3869eea0075353e1c00000d9fe70d3dd400ea6a79bf80001b3fce1a7ba801d4d4f0700000367f9c34f75003a9a9d7df00006cff3869eea0075353ae3e0000d9fe70d3dd0c0fe7a7fc000001b3fce1a7ba181fc00fe7a0000367f9c34f74303e9e9ff0000006cff3869ee86075003f9e80000d9fe70d3dc6defe7a7fc000001b3fce1a7b8c01d4d4fc700000367f9c34f71353fdfdff0000006cff3869ee26a7f3d3fe000000d9fe70d3dc4d4fc707fc000001b3fce1a7b89a9e700fc700000367f9c34f71353cdfdff00,
0x6cff3869eea6a7e383fe080000d9fe70d3dd4d4fc707fc080001b3fce1a7ba9a9f8e0ff808000367f9c34f75353f1c1ff0000006cff3869eea6a7e383fc000000d9fe70d3dd4d4fc707f5840001b3fce1a7ba9a9f8e0fe800000367f9c34f75353f1c1fc0000006cff3869eea6a7e183fec20000d9fe70d3dd4d4fc307fc000001b3fce1a7ba9a9f820ff958000367f9c34f75353f041ff0000006cff3869eea6a7dc03fdfc0000d9fe70d3dd4d4fb807f3d00001b3fce1a7ba9a9f700fc700000367f9c34f75353edfdff0000006cff3869eea6a7dbf3fe000000d9fe70d3dd4d4fa7a7fc000001b3fce1a7ba9a9f4e0ff800000367f9c34f75353e801f8e000006cff3869eea6a7d003e9e80000d9fe70d3dd4d4f8707fc000001b3fce1a7ba9a9f0e0fb800000367f9c34f75353ce01fefe00006cff3869eea6a79c03f9e80000d9fe70d3dd4d4f3807e3800001b3fce1a7ba9a9e6feff800000367f9c34f75353cdc1ff0000006cff3869eea6a79803f1c00000d9fe70d3dd4d4f30079bf80001b3fce1a7ba9a9e4f4ff800000367f9c34f75353c1c1ff0000006cff3869eea6a78383ce000000d9fe70d3dd4d4efefffc000001b3fce1a7ba9a9dc06fc700000367f9c34f75353b801f8e000006cff3869eea6a75f7ffe000000d9fe70d3dd4d4ebeeffc000001b3fce1a7ba9a9d71fff800000367f9c34f75353ae01f8e0,
0x6cff3869eea6a7fbf3fe000000d9fe70d3dd4d4ff7c7fc000001b3fce1a7ba9a9fef4ff800000367f9c34f75353fdc1ff0000006cff3869eea6a7f803fdfc0000d9fe70d3dd4d4ff007fbe00001b3fce1a7ba9a9fe00ff700000367f9c34f75353f9edff0000006cff3869eea6a7f3d3fec20000d9fe70d3dd4d4fe7a7fcac0001b3fce1a7ba9a9fcf4ff858000367f9c34f75353f9e9ff0600006cff3869eea6a7f3d3fe000000d9fe70d3dd4d4fe7a7f8000001b3fce1a7ba9a9fcf0ff800000367f9c34f75353f9c1ff0000006cff3869eea6a7f003fdfc0000d9fe70d3dd4d4fe007f3d00001b3fce1a7ba9a9fc00fe780000367f9c34f75353f801fce000006cff3869eea6a7ebabfe000000d9fe70d3dd4d4fc7f7fc000001b3fce1a7ba9a9f8f4ff800000367f9c34f75353f1cdff0600006cff3869eea6a7e39bfe000000d9fe70d3dd4d4fc727fc000001b3fce1a7ba9a9f8e2ff800000367f9c34f75353f1c1ff6b00006cff3869eea6a7e383fece0000d9fe70d3dd4d4fc707fd840001b3fce1a7ba9a9f8e0ffb00000367f9c34f75353f1c1ff4000006cff3869eea6a7e383fe5e0000d9fe70d3dd4d4fc707fcac0001b3fce1a7ba9a9f8e0ff948000367f9c34f75353f1c1ff2100006cff3869eea6a7e383fe400000d9fe70d3dd4d4fc707fc2c0001b3fce1a7ba9a9f8e0ff850000367f9c34f75353f1c1ff06,
0x22b2b4c7fd9fe70d3dd4d4fc70401febb2fb3fce1a7ba9a9f8e000006eff3869eea6a7e383fe000000d9ff70d3dd4d4fc707fc000001b3fcf5353cf3dfefeff800000367f9ea6a79bfbfe01ff9e00006cff3d4d4f34f7e383fe000000d9fe78d3dd4d4fc707fc000001b3fcf1a7ba801d4d4fc700000367f9d7dff5353fdfdff0000006cff3aebeea6a7e383fe000000d9fe71d3dd4d4fc707fc000001b3fce1e7fa9a9fefeff800000367f9c3cff5353adbdff0000006cff3869eee6b7f3d3fe000000d9fe70d3ddcd4fc707fc000001b3fce1a7bafbffcf4ff800000367f9c34f75b7bf9e9ff0000006cff3869eeb6f7f003f9e80000d9fe70d3dd6defa7a7fc000001b3fce1a7badb9fcf4ff800000367f9c34f75b53f9e9ff0000006cff3869eeb0075b7bf9e80000d9fe70d3dd5d5ff7f7fc000001b3fce1a7bababf8e0ff800000367f9c34f75353fdfdff6100006cff3869eea6a7fbfbfe560000d9fe70d3dd4d4ff7f7fc180001b3fce1a7ba9a9fefeff808000367f9c34f75353fdfdff00]

def hashP5 : List Nat := [0x3ae00053000000000f5000000000000008300003300000000000000000000000000000009c0000003d4000000010710e2db000bd000000000001b219121600020a74000000913a1000000004193582500000000000000000,
0x1d000089899000000001bd0000000000000000000000000000f584d2fa0a6001bf0000000000000083e000000001580006b800000000001280000009625141e00000000000a0800000000001aa0003ea000be85a,
0x6e97f0000015d00064e000003051ca6dd6e14e000000000000000000000000000000000000000002c40005740000000000000000000001950007ae00077800000000d92b62f4f0400000,
0xf400000000a2000000000eec8f000000000000000003e800000000001cd8ad0e800000000794000000000000000000000000000000000000001fe842c7c2795116a0000007700000000000000d05db80000000065000,
0x7c0000026c16800c00000000000000470000000000000021000000000000000000000000000000000000000000000000670000000000000089c0439e0000000000000000000000220001b3a9c43c0e800000,
0x14800000000000000000c4c003361d4000000000000006c000000fdd682cf046000003243e25a40000079f01c000000000003280030a91c000002940000000000000000000000d800000000000081800000000fb383,
0x1d0000000000000c1000000000000000009a000000c240000080ab04002840000014d800000000000000000000000064c001b6800000000000003920000000000000000000000000002b1000e100000000000000000,
0x3d05945f000610b9800000000000001e51300b19413b000000003ad482000003e9000d79a78000a060c0000000000000087000000000000f200000000000000000005467e80000000000000000000e092b0000000000a800,
0x5f000000000000384000000ba000003a55b08dc003650000000000000000000000000000000000000000024800000000000000001a00e400000000000000000000003344800000000000143b72000000000005720000020c,
0x1b9ce8000005640009b000e984f8000000000000000000000000000000003b2000000000002dc7180000000078c0034c000c58000002a00000000024e000001291dc2a0000000be00000000000000000d5,
0x10100000000000000000000000000013100000039c00034000000000000000000000041c00000099000000001420000000000000000063800000001b480000000000000000000004090002380000000000000000,
0x249000b80001a80fc0000000000000000000000000001c20000000000000000000000000bcd79063000000000001be00000000008000000000000020983b456000440000000000000000000000338000a1400000,
0x4b400000000000000dd8000000000000035c001d380000017000000000b2cd5c1a6c48a800000000000000000008d85980000000000000000000000000000000000000022800000000584000000007808e80000000000000,
0xb10f00000000000000000000ec21c0000000000000000000000000000000000000021a00095c000c402e0000000000000000000000000002be0000016383f0000000000000000000000000000000006a600000000,
0x1778000000000025010a00000000000000000eb7a000000000000000000000000019d000000ddc0000000000000000472ebdae87a2a6000000000000018880000000000000000b9c00000000001bf800,
0x1520000042d7c8bede1000000000000000000000000000000000428000000000005f80000023532c67800000000690000003f80008c00000000000000000000002590000000009e00000000000,
0x1a280000000000000000001e03a200000000000000000000000000014500000000000000000001ae00000000000000000000000000000000000082c0000000032e55800000000000000000000380000060800000000,
0x1b80000008f05e7453d3ae47c0000000000000000000000fc8273190000000000000000000000500000000000000000000018a0000000000000000000000000000005301580006a0000000038b000001d200077ed8c00000,
0x634000000001980000000000079964000000001783210000000000000000000000000000000000003a00000000000000000001005180000009c800000000001f800083a00030800000000002bd0000000024f40471cbc00b,
0x28c00000000000001de0000000019580000000000000000000000000000000000000000000000000000783570000000000016e0000000000000000000000000003d42c009000000000000000003540000011300000000000,
0xc0c000000000000000000000000000000e00000000000000000000000065800000c94001de000001c4b153ba0000018700000000000000f8c00000000444c9800000000001b900000000000000001dc00000000176000,
0x80c00000000000000000000007c00026e0000000027f0000010b0000003d800390548000000000000000000056a00000000000000000000000000000000000000000000000000002d00000000000046df00000002d86f37d,
0x4b000000001858000008f000000000ba0d4800000000000005fa7b400000000000e7000000000000003a6000e1800000d6c35800000001f2800000aa00042903c09c580000000000d00000000000130000001c3800,
0x36000000000000000001ec7720011180042e410000000005bc000bf000000003b526e0000016a000000000000000016d000000000000000000018380000000000000000b385d0000000000000000000000000,
0xb18000000000018400000082800000da8000000007500000082e0000025400011000000000000001e2000000000000010809b3be7f2a80000000000000006d00000000000000cc8000000000000000000000196948,
0xaa0000003f4002b38040dc000000006c400000746b5c67bcb0010a9db3d20000000000033e124000000000000000000000000039000254838006b20000000000000000000000000000000000000000000000000000,
0x5b2000000000004b80000000000000000000000004273dc134ad80000040000000000000788da0000000000000000000000000000000005eef100000000000000000000a980000022a0000000000000028a3a000f0c00358,
0x1b800000000221000000003ea6de000000000000000039900000000000662000000003de0000000000069c00000000001d60000b6000701c00000000000045000000046302000000a30000004b80000069400000,
0x2da000000000000000000000000000333000000a9275000000000000000020d800000000000007aa24800000001020000000000009980000063800375000000000000002ec00000000358002f10000000001f00000000000,
0x84a0b53e00000000000001a10000000017a8000000016f000000000000003180000000000000172381000000001fd11600000000000000000000009ec000000d00000000000000000000,
0x91000000000000003124ee8343e87f0bc00000000000000000000000000040d00000000000000000000c905a00000000000000180000009f800000000001bc11449a00000078000cd0000000000000000000000000000,
0x320003463be68000000001030200192aa0016100000000000000750000000000000014e80065e0000010243a0000000000022400000000ab80000000000000005000ef5ec2a50001d40000000000000000,
0x2bc000000000000006700000049400000176000ff1e4800000364000000000000000000000186000000d8400000000000000000009c000000300c80250000003b415000246000003c737e0000042b00000000000,
0x10482c0000008200000000003d3b000000bf80000000000000000000000000000000000000019c5b0000000000000000000ef980000000000000000000001970000000000001d0000000000a000b596e9af,
0x1c40000052200000000000f3426000000000b889c00000000000412000f0800000ba8000000000000023f00000004a63000001a2000000000000000000000000000000000000000c38000000000000000000000000000,
0x4060000000000000000000000000000000003cc00000000000000004d6001ad0000000000000000000000000000000002b4000000000005f200000000102000000000000000036c4840000026f0000000000000000000091,
0x7f0000000000023100000000000000001649990000000000000000000000000000ae0000008ec00000000000000006149300019800000000000000001fe8000000000000051600000000000d1c9300000000000000,
0x286200e900000000012800000000000000005f8a48000000000000000000000000000000a392f00000000000000000fd8000008440028e00000000000816a3d2000040a0000000000000000268000000000000000000004b,
0x3820000032c000001fd0000006552a800638c6c0013a000000003297a2da00000000000000000000001fa00100000000000000adc3614f00079c00000000000003f800000000000000000000000000000000000000000000,
0x6f40014c00000000000000e58000007a600000000000000000002e6000000000000005e000000000bc8d00000000000000000000000000d20f580000000000000000dc400225314000b5800,
0x3e70003080000036a000000000000000000000000127036304000600000000000000000000000000000c3dcf800000c780000000000000000154000000000000000000000000011000000000000001260010f800,
0x390000000000000000042e7bc0000000000050400000000eac003ee000000001bc10400000000000001a8215186fb00000000000000000828c0149800000000482ff0000000000000000022800000001c6000000001b7000,
0xa4800000000000001e400000123000000000002cc01a000000004860012ea3800000165000000001630000005140030d000000001a22e080018800000000003b184a000004035ec0000000000000000000,
0xb845e0000012500050050000000a5c00000822d989c9a60000000000000000000000726000000004ca000000007661d80000000000000000000e68000004f00080000031600000000,
0xb380000000000000814cd49e80000000000000000000968000000000039800000000000468000000005a2000000007140000000055e00000000000000000006be00000000620a8934814,
0x3951f70b0669da1f2000000000002340000000000000000000000ed8af00000000000604418000005428cc000002ee0005080000000000000000b94000007ea52c003e8000031da0000000000000000000000000,
0x349000b7cc4000000464003fe7ba8b88d0000000011600017a0019180000000000000000000000004082180009d00000122800242000001d621a1cc00000000000000000000000021000000000000020a5800000,
0xfcc00000000000c480000000000000000000000000000d400000000000988003ef088000000000020a8000000000027c2be3e000000000000000000000000000000000138c0f000000000000000000000000000000000,
0x3b000000000000000001c5000000000000009f40000067e00000000000c500000075486c9f800000148000000001c800000000dd886000000000000003887e0000001cc000000000005d0000000b29b400000,
0x37400000000000001580000000007f800000000002120006b4ec8002ea94c5280000000000000248000003180000000025f090018000e90868600031d6f800000000558c189e01300000000000000000000000000002b800,
0xaec00000000000003e178aa35768000000006a000000000003305568a40033b00000000000000000000000000840000062e0000000037c000000000000000000000000000000320448e595a0000e000000000000f9000,
0xbb8002d20000005914d000000000000000000001b0000000033c1e80ccee1f40000015c000000000000000000015680000000000117000001ce000000001808007ec000000000c8000000000000000025c000ac800018,
0x339000000000000009a800000000000000000000014606f2ccf380000000000000000000f180000000000000000000000000005d6000000000000001300000000000000000000000000000000000000000000000,
0x2a34e000001b98000000000000000000000000000000001860000000000050c00000000000001c7b55000001553cc00000000000000b3400000000001602011b60c80034a00000000000000b542100000000000000,
0x1a1800000000003d900000000000000000ea8000000000000000000000000000001c4000000000000002b0dd11680000000000000760001ed3700000000000000000140a99000978000000000000000000000000000,
0x33a1f15f8000000019f000001001f5a3d0000000000000000000194000000000000000000000000000000000000000000001189cc000000010113ca60552428000007b84ac00000000001e42940f60000000058a00169800,
0x7e400000000001ed800000d340000066e0000000084c0000000000029c001cc022001f88d100107800000000000002584ce000000000000000000053400000000000000000000002ac0015e00000000394,
0x3f0001ff000000000000000000000000008000000000000002220000000000000029000000000000000000004580000000000041800000648000000000000000000000000164000000000000000000000000000000000,
0x72292c0013e3360012d800000000000000000000002b00000000000000001308e30e000069b560000000025200000000000000000000000000000026400000000000000ee80020752a0019ea14000000001cd000000002e2,
0x379000000000000000000002e000dec0000000108c0000000000000000394fbc00000000000000b9000048001a3000318000000000000000000000000000000000be0f70c4000000007520000003c00000000000,
0xd9800000000000000000000000000000000392586000000000000000035100055c0000000000000000000000000280002c400000000000bd81c0000000022400000000000820f882aae1464421ff80000000000000,
0x7f6ba541a9e23ee3800000000349cb80000000000000000000000006a40000042431e000000ae000000c6800000e18000690000000000000000000000000001c680044000000000414180003df,
0x3ed54e0000034b000000000005a80000000000000000206000000001e9000000000000000019112a00000000000000000000000000000000000000000000000000000000000000000000000000000,
0x3426d09a800000000002e33e60a400000000000000002c4000001b6000000000001e4000000004cc5c800000000000001cf0008654480000084c0000000000000000000001b5800001038000e270a288a200000047000000]

def dataP6 : List Nat := [0x4f2c36700b3fcf5353f1c000009e586c1c167f9ea6a7fc0000013cb0a601ba9a9f8e0ff80000027860b3fce1a7ba9a9ff0000004f0c07961b3fcf5353fe0000008affecff3869eea6a7e38000011595d9fe70d3dfefeff80000022b2bb3fce1a7bf9e9ff0000004565767f9c34f7e383fe5600008acaecff3869efc707fc0000011595d9fe70d3dd400fc70000022b2bb3fce18030d3df8e00000456576700b3fce1a7bf1c000008acaec1c167f9c34f7fc0000011595a601b0d3df8e0ff80000022b2b3cb0d9fe7f1c1ff0000004504167f9c34f75353fe0000008a080565767f9c34f7fc000001038fd9fe70d3dd4d4ff8000002071fb3fce1a7ba801d4d4000040e3f67f9c30061a7ba9a8000081c7ece0167f9c34f753500001038fa601b0d3dd4d4ff8000002071f3cb0d9fe7a9a9ff00000040e3e2b2bb3fce1a7bfe00000081c66cff3869eea6a7fc0000010185d9fe70d3dd4d4ff80000020101b3fce1a7ba9a9ff000000401ff67f9c34f75353fdfc0000803fecff3869eea6a7f3d00001007fd9fe70d3dd4d4fc700000200ffb07059fe70d3dd4d40000401fe9806c34f75353f1c00000803fcf2c367f9ea6a7e3800001007f8acaecff3869efc700000200ff038fd9fe70d3dd4d40000401f367f9c34f75353f1c0000080352cff3869eea6a7e3800001004f59fe70d3dd4d4fc70000000001b37c61a7ba9a9ff00,
0x6cff38600c34f75353f1c00000d9fe70929d6defc707fc000001b3fce1253a9a9fefeff800000367f9c20061a7ba9a9f8e000006cf31869eea6a7e383fe000000d9c030d3dd4d4fbfefe3800001b38059fe70d3dd4d4ff7f000036700b3fce1a7ba9a9fcf400006ce0167f9c34f75353f1c00000d9be30d3dd4d4ff7f7fc000001b37c61a7ba9a9f8e0ff800000366f8b3fce1a7ba9a9ff0000006c9e167f9c34f75353fe000000d8382cff3869eea6a7fc000001b07059fe70d3dd400ea6a0000360e0b3fce18030d3dd4d400006c1c16700b3fce1a7ba9a80000d1342cff3869efe7a7fc000001a20059fe70d3dd4d4fc70000030698b3fce1803a9a9f8e0000060d3160e0c34f75353fe000000c1802cff3869eea6a7e38000014f8fd9fe70d3dd4d4ff800000298ffb3fce1a7ba9a9f8e000005300d869eea6a7fbfbfe000000a601b0d3dd4d4fe7a7fc0000014c0361a7ba9a9f8e6ff80000029806c34f75353f1c1ff0600005300d869eea6a7e383fe000000a601b0d3dd400ea6a7e38000014c03618030d3dd4d4fc70000029806b38061a7ba9a9f8e000005300d60e0c34f75353fe0000009e7fecff3869eea6a7e38000013cb0d9fe7a9a9fefeff80000027961b3fcf5353f9e9ff0000004f2c367f9ea6a7e383fec200009e586cff3d4d4fc707fc0000013cb0d9fe7a801d4d4fc70000027961b3fce1803a9a9f8e0,
0x80186cff3869eea6a7e383fe010015d9fe70d3dd4d4fc707fc02001fb3fce1a7ba9a9f8e0ff804000d67f9c34f75353f1c1ff0000006cff3869eeb6f7f3d3fe000000d9fe70d3dd4d4ff7f7fc000001b3fce1a7ba9a9fef8ff800000367f9c34f75353fdc1ff0000006cff3869eea6a7f803fdfc0000d9fe70d3dd4d4fe7a7fc000001b3fce1a7ba9a9fcf0ff800000367f9c34f75353f9c1ff0000006cff3869eea6a7f003f9e80000d9fe70d3dd4d4fc737fc000001b3fce1a7ba9a9f8e0ffb08000367f9c34f75353f1c1ff2b00006cff3869eea6a7e383fe0c0000d9fe70d3dd4d4fc707fc000001b3fce1a7ba9a9f8e0ff000000367f9c34f75353f1c1fc0000006cff3869eea6a7dc03f1c00000d9fe70d3dd4d4fa7a7fc000001b3fce1a7ba9a9f0e0ff800000367f9c34f75353ce01f8e000006cff3869eea6a79bfbfe000000d9fe70d3dd4d4f0707fc000001b3fce1a7ba9a9d7dfff800000367f9c34f75353ac01f8e000006cff3869eea0075353fdfc0000d9fe70d3dd400ea6a7f3d00001b3fce1a7ba801d4d4fe700000367f9c34f75003a9a9f8e000006cff3869ee8607f3d3fe000000d9fe70d3dc4d4fc707fc000001b3fce1a7b0f3fd4d4ff800000367f9c34e75353f1c1ff0000006cff38698ea6a7e383fe000000d9fe70c01869eea6a7fbf80001b3fce18030d3dd4d4ff700000367f9c30061a7ba9a9fcf4,
0x803fecff3869eea6a7e383ffc1007fd9fe70d3dd4d4fc707ff5200ffb3fce1a7ba9a9f8e0ffcf401ff67f9c34f75353f1c1ff00803fecff3869eea6a7e383fdfd007fd9fe70d3dd4d4fc707f3d200ffb3fce1a7ba9a9f8e0fc7fc01ff67f9c34f75353f001f8e0803fecff3869eea6a7dff7f1c1007fd9fe70d3dd4d4f3fffe38200ffb3fce1a7ba9a9d6defc70401ff67f9c34f75353a9fff8e0803fecff3869eea0075353f1c1007fd9fe70d3dd0c0ea6a7e38200ffb3fce1a7b0dffd4d4fc70401ff67f9c30061a7ba9a9f8e0803fecff38494c34f75353f1c1007fd9fe70101869eea6a7e38200ffb3fcd9fff0d3dd4d4fc70401ff6700b3fce1a7ba9a9f8e0803fec1c167f9c34f75353fe01007fd8382cff3869eea6a7e38200ffa26859fe70d3dd4d4fc70401ff0698b3fce1a7ba9a9f8e0803fd300d869eea6a7e383fe01007fa601acff3869eea6a7e38200ff3cb0d9fe7a9a9f8e0ff80401fe7961b3fce1a7ba9a9f8e0803fc565767f9c34f7e383fe01007f8acaecff3869eea6a7e38200ff038fd9fe70d3dd4d4ff80401fe071fb3fce1a7ba9a9f8e0803e6cff3869eea6a7e383fe01007c803fecff3869eea6a7e38200e0b3fce1a7ba9a9f8e0ff80401c000ffb3fce1a7ba9a9f8e080352cff3869eea6a7e383fe01006a003fecff3869eea6a7e382009eb3fce1a7ba9a9f8e0ff804013c00ffb3fce1a7ba9a9f8e0,
0x81c7ecff3869eea6a79ffffe01038fd9fe70d3dd4d4ebefffc02071fb3fce1a7ba9a9d6deff8040e3f67f9c34f75003a9a9ff0081c7ecff3869eea0075353f1c1038fd9fe70d3dd0c0ea6a7fc02071fb3fce1a7b0f3fd4d4ff8040e3f67f9c30061a7ba9a9ff0081c7ecff38600c34f75353f1c1038fd9fe70929869eea6a7fc02071fb3fce02030d3dd4d4ff8040e3f67f9b3ffe1a7ba9a9ff0081c7ece0167f9c34f75353fe01038fd9c02cff3869eea6a7e382071fb07059fe70d3dd4d4ff8040e3f44d0b3fce1a7ba9a9ff0081c7e0d3167f9c34f75353fe01038fa601b0d3dd4d4fc707fc02071f4c0359fe70d3dd4d4ff8040e3e7961b3fcf5353f1c1ff0081c7cf2c367f9c34f75353fe01038f8acaecff3869efc707fc02071f1595d9fe70d3dd4d4ff8040e3367f9c34f75353f1c1ff0081c640e3f67f9c34f75353fe01038059fe70d3dd4d4fc707fc020700038fd9fe70d3dd4d4ff8040c3d67f9c34f75353f1c1ff00818780e3f67f9c34f75353fe01020a59fe70d3dd4d4fc707fc020414038fd9fe70d3dd4d4ff804061767f9c34f75353f9e9ff0080c2ecff3869eea6a7e383fe01010559fe70d3dd4d4fc707fc02020a1595d9fe70d3df8e0ff804020367f9c34f75353fdfdff0080406cff3869eea6a7e383fe01007fd9fe70d3dd4d4ff7f7fc0200ffb3fce1a7ba9a9fcf4ff80401ff67f9c34f75353f1c1fff9,
0x8acaecff3869eea007e383fe011595d9fe70d3dd400ea6a7e3822b2bb3fce1a7ba181f8e0ff804565767f9c34f6befff1c1ff008acaecff38600c34f7e383fe011595d9fe70c01869eea6a7e3822b2bb3fce12530d3df8e0ff804565767f9c04061a7bf1c1ff008acaecff36ffbc34f7e383fe011595d9c02cff3869efc707fc022b2bb38059fe70d3dd4d4fc704565760e0b3fce1a7bf1c1ff008acaec1c167f9c34f75353fe011595d1342cff3869efc707fc022b2b834c59fe70d3df8e0ff80456569806c34f75353f1c1ff008acad300d67f9c34f7e383fe0115959e586cff3d4d4fc707fc022b2b3cb0d9fe70d3df8e0ff804560167f9c34f75353f1c1ff008ac00565767f9c34f7e383fe011490d9fe70d3dd4d4fc707fc022820b3fce1a7ba9a9f8e0ff80450402b2bb3fce1a7bf1c1ff008a080565767f9c34f75353fe011194d9fe70d3dd4d4fc707fc0223291595d9fe70d3df8e0ff804300167f9c34f75353f1c1ff008200acff3869eea6a7e383fe0103ffd9fe70d3dd4d4fc707fc02071fb3fce1a7ba9a9ff00fffcc0e3f67f9c34f75353fe01ffe081c7ecff3869eea6a7fc03ffa9038fd9fe70d3dd4d4ff807fe7a071fb3fce1a7ba9a9ff00ff8fc0e3f67f9c34f75353fdfdff0081c7ecff3869eea6a7f3d3fe01038fd9fe70d3dd4d4fc707fc02071fb3fce1a7ba9a9f800ff8040e3f67f9c34f75353effbff00,
0x9e586cff38600c34f75353f1c13cb0d9fe70929d4d4fc707fc027961b3fce0203a9a9f8e0ff804f2c367f9bffcf5353f1c1ff009e586ce0167f9ea6a7e383fe013cb0d9c02cff3869eea6a7e3827961b07059fe7a9a9f8e0ff804f2c360e0b3fce1a7ba9a9ff009e58689a167f9ea6a7e383fe013cb0c1a62cff3d4d4fc707fc0279614c0361a7ba9a9f8e0ff804f2c29806b3fcf5353f1c1ff009e402cff3869eea6a7e383fe013c801e586cff3d4d4fc707fc027860b3fce1a7ba9a9f8e0ff804f0c07961b3fcf5353f1c1ff009e180f2c367f9c34f75353fe0130b0d9fe70d3dd4d4fc707fc0261613cb0d9fe7a9a9f8e0ff804a08167f9c34f75353f1c1ff0094100f2c367f9ea6a7e383fe01179fd9fe70d3dd4d4fc707fc022bffb3fce1a7ba9a9f8e0ff80457ff67f9c34f75003a9a9f8e08acaecff3869efc707fc03fff31595d9fe70d3df8e0ff807ff822b2bb3fce1a7bf1c1ff00ffea4565767f9c34f7e383fe01ff9e8acaecff3869efc707fc03fe571595d9fe70d3df8e0ff7f7fc022b2bb3fce1a7bf1c1fcf4ff804565767f9c34f7e383f7d7ff008acaecff3869efc007e383fe011595d9fe70d3df7fdfc707fc022b2bb3fce1a7bcffff8e0ff804565767f9c34f75b7bf1c1ff008acaecff3869eea6a7fbfbfe011595d9fe70d3dd4d4fe7a7fc022b2bb3fce1a7ba9a9f8e0ff95c565767f9c34f75353f1c1ff00,
0xa601acff3869eea6a7e383fe014c0359fe70d3dd400ea6a7e3829806b3fce18030d3dd4d4fc705300d6700c34f75353f1c1ff00a601ace0167f9c34f75353f1c14c03583830d3dd4d4fc707fc029806b07059fe70d3dd4d4ff805300d44d0c34f75353f1c1ff00a601a0d31869eea6a7e383fe014c0059fe70d3dd4d4fc707fc0298004c0361a7ba9a9f8e0ff805200967f9c34f75353f1c1ff00a4011300d869eea6a7e383fe01400359fe70d3dd4d4fc707fc0280064c0361a7ba9a9f8e0ff804feff67f9c34f75353f1c1ff009edaecff3869eea6a7e383fe013cffd9fe70d3dd4d4fc707fc0279ffb3fce18030d3dd4d4fc704f2c367f9ea6a7e383fe01fff99e586cff3d4d4fc707fc03ffc13cb0d9fe7a9a9f8e0ff807ff527961b3fcf5353f1c1ff00ffcf4f2c367f9ea6a7e383fe01ff619e586cff3d4d4fc707fbfbfe013cb0d9fe7a9a9f8e0fefaffc027961b3fcf5353f1c1fcf4ff804f2c367f9ea6a7e383f3c3ff009e586cff3d4d4fc007e383fe013cb0d9fe7a9a9f7fdfc707fc027961b3fcf5353cffff8e0ff804f2c367f9ea6a75b7bf1c1ff009e586cff3d400ea6a7e383fe013cb0d9fe7a181d4d4fc707fc027961b3fce1a7ba9a9fefeff804f2c367f9c34f75353f9e9ff009e586cff3869eea6a7e383fec33cb0d9fe70d3dd4d4fc707fc027961b3fce1a7ba801d4d4fc704f2c367f9c30075353f1c1ff00,
0xc1a62ce01869eea6a7e383fe01834c59c02cff3869eea6a7e3830698b07061a7ba9a9f8e0ff8060d3160e0b3fce1a7ba9a9ff00c1802cff3869eea6a7e383fe01830059fe70c01869eea6a7e3830600b38059fe70d3dd4d4fc7060c010698b3fce1a7ba9a9f8e0c1242cff3869eea6a7e383fe01804059fe70d3dd4d4fc707fc030080b07059fe70d3dd4d4ff805f2cf67f9c34f75353f1c1ff00aecbecff3869eea6a7e383fe014f8fd9fe70d3dd4d4fc707fc029f1fb07059fe70d3dd4d4ff80531ff67f9c34f75353f1c1ff00a63fece0167f9c34f75353f1c14c0361a7ba9a9f8e0ff807ffe69806c34f75353f1c1ff00fff05300d869eea6a7e383fe01ffd4a601b0d3dd4d4fc707fc03ff3d4c0361a7ba9a9f8e0ff807fc1a9806c34f75353f1c1fefeff805300d869eea6a7e383f9e9ff00a601b0d3dd4d4fc707e39bfe014c0361a7ba9a9f800fc707fc029806c34f75353effbf8e0ff805300d869eea6a79ffff1c1ff00a601b0d3dd4d4ee6b7e383fe014c0361a7ba9a9d6defc707fc029806c34f75003a9a9f8e0ff805300d869ee86075353f1c1ff00a601b0d3d9e9eea6a7e383fe014c03618030d3dd4d4fc707fc029806c24a61a7ba9a9f8e0ff805300d8080c34f75353f1c1ff00a601acff3869eea6a7fbfbfe014c0359fe70d3dd4d4fe7a7fc029806b3fce1a7ba9a9f8e6ff805300d67f9c34f75353f1c1ff06,
0xd8382cff38600c34f75353f1c1b07059fe70929869eea6a7fc0360e0b3fce02030d3dd4d4ff806c1c16700b3fce1a7ba9a9ff00d8382ce0167f9c34f75353f1c1b00059fe70d3dd4d4fc707fc036000b38059fe70d3dd4d4fc706c00160e0b3fce1a7ba9a9ff00d1b62cff3869eea6a7e383fe01a26861a7ba9a9f7fdfc707fc0344d0b3fce1a7bf1c1ff00ffea689a167f9c34f7e383f9e9ff00d1342cff3869efbfefe383fe01a26859fe70d3dd4d4ff7f7fc0344d0b3fce1a7ba9a9fcf4ff80689a167f9c34f75353f9e1ff00d1342cff3869eea6a7e383fe01a26859fe70d3dd400ea6a7e38344d0b3fce18030d3dd4d4fc70689a167f9c24a61a7bf1c1ff00d1342ce0167f9c34f75353f1c1a26858382cff3869eea6a7fc034400b3fce1a7ba9a9f8e0ff806880167f9c34f75003a9a9f8e0d1002ce0167f9c34f75353f1c1a20051342cff3869eea6a7e38340c0b3fce1a7ba9a9f8e0ff806818160e0b3fce1a7ba9a9ff00c1a630d3dd4d4fbfefe383fe01834c61a7ba9a9e7fffc707fc030698b3fcf5353cffff8e0ff8060d3167f9c34f75353fdfdff00c1a62cff3869eea6a7fbe3fe01834c59fe70d3dd4d4fe7a7fc030698b3fce1a7ba9a9f8e0ff8060d3167f9c34f75003a9a9f8e0c1a62cff38600ea6a7e383fe01834c59fe70c01869eea6a7e3830698b3fce1253a9a9f8e0ff8060d3167f9c04075353f1c1ff00,
0xd9c02cff3869eea6a7e383ffa9b38059fe70d3dd4d4fc707fe7b6700b3fce1a7ba9a9f8e0ff806ce0167f9c34f75353f1c1fefed9c02cff3869eea6a7e383f9e9b38059fe70d3dd4d4fc007e3836700b3fce1a7ba9a9f7fdfc706ce0167f9c34f75353efa9f8e0d9c02cff3869eea6a79ffff1c1b38059fe70d3dd4d4f3cf7e3836700b3fce1a7ba9a9d6defc706ce0167f9c34f75003a9a9f8e0d9c02cff3869ee86075353f1c1b38059fe70c01869eea6a7e3836700b3fce12530d3dd4d4fc706ce0167f9c04061a7ba9a9f8e0d9be30d3dd4d4fc707fbfbfe01b37c59fe70d3dd4d4ff7f7fc0366f8b3fce1a7ba9a9f8e0ff806c9e167f9c34f75353f9e9ff00d93c2cff3869eea6a7e383fe01b07061a7ba9a9f8e0ff807ffe760e0c34f75353effbf8e0ff806c1c167f9c34f75353fe01fff9d8382cff3869eea6a7fc03ffc1b07059fe70d3dd4d4ff807ff5360e0b3fce1a7ba9a9ff00ffcf6c1c167f9c34f75353fdfdff00d8382cff3869eea6a7f3d3fe01b07059fe70d3dd4d4fc707fc0360e0b3fce1a7ba9a9f800ff806c1c167f9c34f75353effbff00d8382cff3869eea6a7d3d3fe01b07059fe70d3dd4d4f3ffffc0360e0b3fce1a7ba9a9e6feff806c1c167f9c34f75353adbdff00d8382cff3869eea0075353fe01b07059fe70d3dd400ea6a7e38360e0b3fce1a7ba181d4d4ff806c1c167f9c30061a7ba9a9ff00,
0xd9fe70c01869eea6a79fe7f1c1b3fce18030d3dd4d4eb6f7e38367f9c30061a7ba9a9d6d4fc706cff38600c34f75003a9a9f8e0d9fe70c01869ee86075353f1c1b3fce1253a9a9f8e0ff7f7fc0367f9c24a75353adbdf8e0ff806cff38494c34f75b7bf1c1ff00d9fe70929869eea6a7fbfbfe01b3fce12530d3dd4d4fe7a7fc0367f9c24a61a7ba9a9f8e0ff806cff38494c34f75003a9a9f8e0d9fe70929869ee8607e383fe01b3fce12530c01869eea6a7e38367f9c20061a7ba9a9f8e0ff806cff38400c34f75003a9a9f8e0d9fe708018600c34f75353f1c1b3fce10030929869eea6a7e38367f9c04075353f1c1fefeff806cff38080ea6a75b7bf1c1ff00d9fe70101869eea6a7fbfbfe01b3fce02030d3dd4d4fe7a7fc0367f9c04061a7ba9a9f8e0ff806cff38080c34f75003a9a9f8e0d9fe701018600c34f75353f1c1b3fce00030d3dd4d4fc707fc0367f9c000618030d3dd4d4fc706cff37ff9c34f75353f1c1ff00d9fe6dff7869eea6a7e383fe01b3fcd9fff0d3dd4d4fc707fc0367e0b3fce1a7ba9a9f8e0ff806cfa167f9c34f75353f1c1ff00d9e630d3dd4d4fc707fc03ff3db3cc59fe70d3dd4d4fc707fc036700c34f75353f1c1ff00fffcece01869eea6a7dff7f1c1ff00d9c02cff3869eea6a7fbfbfe01b38059fe70d3dd4d4fe7a7fc036700b3fce1a7ba9a9f8e0fffcece0167f9c34f75353f1c1ffe0,
0xd9fe70d3dd400ea6a7dff7f1c1b3fce1a7ba801d4d4fbfcfe38367f9c34f75003a9a9e7fffc706cff3869eea0075353adbdf8e0d9fe70d3dd400ea6a75a7bf1c1b3fce1a7ba181f8e0fe7a7fc0367f9c34f74303a9a9fefeff806cff3869ee86075353f9e9ff00d9fe70d3dd0c0ea6a7e383fe01b3fce1a7ba181d400ea6a7e38367f9c34f74003a9a9f8e0ff806cff3869ee80075003a9a9f8e0d9fe70d3dc6deea6a7e383fe01b3fce1a7b89a9e7fffc707fc0367f9c34f71353a9a9f8e0ff806cff3869ed7dff5353f1c1ff00d9fe70d3d9e9eea6a7e383fe01b3fce1a7b0f3fd4d4fc707fc0367f9c34f61bffa9a9f8e0ff806cff3869cea6a7dff7f1c1ff00d9fe70d39869eea6a7e383fe01b3fce1a63a9a9f8e0ff807ffe767f9c34c61a7ba9a9f8e0ff806cff38694c34f75353f1c1ff00d9fe70d01869eea6a7e383fe01b3fce1803a9a9f8e0ff807fe7b67f9c30061a7ba9a9fefeff806cff38600c34f75353fdc1ff00d9fe70c01869eea6a7f3d3fe01b3fce18030d3dd4d4fc707ffe767f9c30061a7ba9a9f8e0fff06cff38600c34f75353f1c1ffd4d9fe70c01869eea6a7e383ff3db3fce18030d3dd4d4fc707fc0367f9c30061a7ba9a9f8e0ff7f6cff38600c34f75353f1c1fee0d9fe70c01869eea6a7e383f9e9b3fce18030d3dd4d4fc007e38367f9c30061a7ba9a9f7fdfc706cff38600c34f75353cffff8e0,
0xd9fe70d3dd4d4f8707e383fe01b3fce1a7ba9a9f0e0fbfeffc0367f9c34f75353cffffefeff806cff3869eea6a79ffff9e9ff00d9fe70d3dd4d4f3fffe383fe01b3fce1a7ba9a9e7fdfc707fc0367f9c34f75353cff3f8e0ff806cff3869eea6a79e7bf1c1ff00d9fe70d3dd4d4f3807e383fe01b3fce1a7ba9a9e700f3fffe38367f9c34f75353cdfdf8e0ff806cff3869eea6a78383f1c1ff00d9fe70d3dd4d4f07079ffffe01b3fce1a7ba9a9dcd6fc707fc0367f9c34f75353afbff8e0ff806cff3869eea6a75b7bfdfdff00d9fe70d3dd4d4eb6f7f3d3fe01b3fce1a7ba9a9d6defc707fc0367f9c34f75353adb9f8e0ff806cff3869eea6a75b53f1c1ff00d9fe70d3dd4d4eb4f7e383fe01b3fce1a7ba9a9d600fc707fc0367f9c34f75353ac01d6defc706cff3869eea6a753fff1c1ff00d9fe70d3dd4d0ea6a7e383fe01b3fce1a7ba981d4d4fc707fc0367f9c34f75253a9a9f8e0ff806cff3869eea007e383fe01ffd4d9fe70d3dd400ea6a7fbfbfe01b3fce1a7ba801d4d4fe7a7fc0367f9c34f75003a9a9fce0ff806cff3869eea0075353f1c1fff9d9fe70d3dd400ea6a7e383ffc1b3fce1a7ba801d4d4fc707ff5367f9c34f75003a9a9f8e0ffcf6cff3869eea0075353f1c1ff00d9fe70d3dd400ea6a7e383fdfdb3fce1a7ba801d4d4fc707f3d367f9c34f75003a9a9f8e0fe706cff3869eea0075353f001f8e0,
0xd9fe70d3dd4d4fc707fc03ff31b3fce1a7ba9a9f8e0ff807fe5367f9c34f75353f1c1ff00ffc06cff3869eea6a7e383fe01ff61d9fe70d3dd4d4fc707fc03fe57b3fce1a7ba9a9f8e0ff807fc7f67f9c34f75353f1c1ff00ff836cff3869eea6a7e383fdfdff00d9fe70d3dd4d4fc707fbe3fe01b3fce1a7ba9a9f8e0ff707fc0367f9c34f75353f1c1fe9eff806cff3869eea6a7e383fc01ff00d9fe70d3dd4d4fc707f803fdfdb3fce1a7ba9a9f8e0fefaffc0367f9c34f75353f1c1fcf4ff806cff3869eea6a7e383f9e1ff00d9fe70d3dd4d4fc707f383fe01b3fce1a7ba9a9f8e0fe6a7fc0367f9c34f75353f1c1fc00ff806cff3869eea6a7e383f801fcf4d9fe70d3dd4d4fc707efaffe01b3fce1a7ba9a9f8e0fcf0ffc0367f9c34f75353f1c1f8ffff806cff3869eea6a7e383f1cdff00d9fe70d3dd4d4fc607e383fe01b3fce1a7ba9a9f880fc707fc0367f9c34f75353f001ff00fff06cff3869eea6a7e003fdfdff00d9fe70d3dd4d4fc007f3d3fe01b3fce1a7ba9a9f800fc707ff8367f9c34f75353f001f8e0ff806cff3869eea6a7dffff1c1ff00d9fe70d3dd4d4fbfeffbfbfe01b3fce1a7ba9a9f7fdfe7a7fc0367f9c34f75353effbf8e0ff806cff3869eea6a7dfe7f1c1ff00d9fe70d3dd4d4fbea7e383fe01b3fce1a7ba9a9f700fc707fc0367f9c34f75353ee01f7fdfc706cff3869eea6a7d3d3f1c1ff00,
0x6cff3869eeb6f7e383f9e9ff00d9fe70d3dd4d4ff7f7fc03fffdb3fce1a7ba9a9fefeff807ffe767f9c34f75353fdfdff00fff06cff3869eea6a7fbfbfe01ffd4d9fe70d3dd4d4ff7f7fc03ff3db3fce1a7ba9a9fe00ff7f7fc0367f9c34f75353f9e9ff00fffeecff3869eea6a7f3d3fe01fff9d9fe70d3dd4d4fe7a7fc03ffe9b3fce1a7ba9a9fcf4ff807ff8367f9c34f75353f9e9ff00ffea6cff3869eea6a7f3d3fe01ff9ed9fe70d3dd4d4fe7a7fbfbfe01b3fce1a7ba9a9fc00fe7a7fc0367f9c34f75353f1c1ff00ffff6cff3869eea6a7e383fe01fffdd9fe70d3dd4d4fc707fc03fff3b3fce1a7ba9a9f8e0ff807ffd367f9c34f75353f1c1ff00fff06cff3869eea6a7e383fe01ffded9fe70d3dd4d4fc707fc03ffa9b3fce1a7ba9a9f8e0ff807ff4367f9c34f75353f1c1ff00ffe06cff3869eea6a7e383fe01ff9e]

def hashP6 : List Nat := [0xe30000000000000000050800000000c210c0000002fa1e000000000000002080e00042605ce71782b000019000478000000000000000000000000000000000000d60760006240014a1ae3e09114600000000253,
0x6c000000000000000000011b20d3267e0000eb0000005280000054407089000000000000000000000000000000000000000000000000003e23e4320011a0001740002580000000000000000000ea9cf0000000007e,
0x4f000000000000b5000000d8000000974b18000003840000012e67800000126001130000005b4000000004c8000002de000000000006cc000000c6484001970000000000000000000000,
0x798000000000024d35e000000000002e40012a000000001cb4b62fc2700f0ae00000000000000a688728a000000000000000000000000000192000000000000200000009b06c000000000000000000000000009800,
0x2843dc0000000000000000076520000000000000024b000000da80000000000000000000000000007b84790d414000000000000000000000000000000000000000000000000000000000000000000000000004de00000000,
0x5e4000002b4000be237000844000000007749f8000000000019f0000000000019055c0e8003f60000018e0c20008d97f3880c06d00015a0dc001ba00000000000000000ec929000001291c923e8b80000000060c00055,
0x113800000000000ef0000009f256000550000000000012300000000000164238000000002700000000000000093800000000000000000000006b00000000000000000000000f0000808000000003d000,
0x3fa944c100000000057a2f000000001754c8001218620b40011c0680000011ca0300e740000004500000880000000000014018000888ac0008607a00000059c00000000000000000004180000000000000000,
0xf88000000491d19d0007e4fb0ec3986f8b08a00f2364dd80000000000000000000000000000011107f00000000000000124c40002be001040003ac70cd498504a068001033a626800000000000001a808200000000,
0x8006a8000000000000000000000083000000001e812416400000000000000000000000005c000000000310000000000000000072248464000000000000000022544200000000000000000f5000000ed00000000120815,
0x2b45600000000000000000000005cc000bc0002c066000000000000000000004c0001ac000cc80000000000216000924dc8000000000000000087c0000000000000094000000c6800,
0x16e00000000000000000000000000000020b154000c0000000000000001a49b839a1b0000000000000000000000000000820000008549e91739a02c0014f48400000000000000da1c7000000001bc21632cd3970,
0x412000a080028600000000000000000000000000010500002400000000000000000000cc0000000030c000000000000011e28e00000000000000001fc1ba000001604485700016500000000000000000af000000964c3000,
0x40c0000000000095c0000031800000000000000e0a4a000000001d200085c0000048e118ac800000880a20004b8720fa8000000000019a000000000003ae00116000000000001f70000000000000000000207,
0x23d2343040000001a0000012e00078c000000000006e000000000b60000008740000000000000000000000001b22201dc2d84f03c28c000000003ec00000000308ff8e00000000007b0000f800118,
0x1a8000000000000008a000000000000cc000000000000008e8000000000000000000000000000001309074a800000000000000000000000000000005e000468000000000007200000000000000000000002fa29000000,
0x194000ed800000000000000004c5380003404ec00245000000000003a80000000000030000000000000000001be0000000000000000000000598998000000000000004400400000000000ef000,
0x2c000000004a00a81e26206a0000c000000000f4800000000bd8000006c4790a70000000000007a000000000004980025a19c0000000000a000000000a8000000d300036c0000037a3f8b58560003a8000000002f400153,
0x900000000000000000000000000328000003b80004a00000000000000000f004c25a000f38e500052400000000000001282323e83680025e00000000000000000000e80000000000000000042000000c800011000000000,
0x4bc114000002e80002e90a176454001500003f0598023e600000000000000001340000000020f00052ca00b717c000000000000000000000000000155000000a9000000000000000000000000000000055800000708db9ae,
0x2ba000000ed000000000000002400000000000000000000000f10002d01800000000000100a302ee0000019b272000000004ce400b900047e4800000000000000000000000ab00000039c0000024a0000000000000000000,
0x4ac040c50000002997e000000000000001f44e800000000000864b00000000034c000000000000011988b000808000003c2000ec00000000000000000438000000009944f84d0400000000049e000e500000027000000,
0x22800000000000000000000000d00000000000013000000000ee0000000009d0000000000000041c0000000000056d318000000000000045419c320520000fc0012c22600000000000000000000000000001b000000cb000,
0x4000000000000000000998000cf0000011d800224000000f600008400000000000000004c069400000000000000000000012716211c1bc000000000002380015000000000000000000000000000022d0860000010f,
0x2e00f80000000000000000000000000000000000000000000000000000000390000000000000000000000000000ca8002e20000026a4e2000000004d8000000000000000017a152000000000000000000000000000000,
0x7b4001f2000000000400dc01000000000000000000000002c000000000000000007d0c5000000018000004520650921c000000000001d209000000000000000000000000000000000126000000000000d000000000000,
0x887e800000000000db000000000000000000000026905a0000000000097cc383a0140000000026c0013698146a7b07f8853d40003a8000001780000000000000000380000000000000006300016800000000000000d5800,
0x27000000f3000278000000000a26e0000000000010d000260000000000521a4e28c92ec0000000035400000000428000920003420005882800000000000000000119e400000000000000001200e800000000000,
0xef80000000000000000000d1000000000000000000000000000048c8b1eb000000710d40000000000300000000000000001028004d00000000000000000000000000001941e00003600000000053000,
0x1a30002c80000035a000000000000004200000066000000000000b5000000000000003de000000000000000000000000000000000420000000006fc000000002640026b000000001350007940009500000000000,
0x316000001690000000009100000000000000001020000000000018f00000000071000000ce02c000000848000000004b20c0000006f0cd000000000000005380000007034400000000000000004887c108223000000000fd,
0x1c616c000000000000b800000000000000000e000000000000000000004aa40800000000204000003fc00000000000000622311f264451000298744d20e600000028000000000000000004dc570c71183c400000]

def dataP7 : List Nat := [0xd9fe70d3dd4d4fc707fc03fff3b3fce1a7ba9a9f8e0ff807ff8367f9c34f75353f1c1ff00ffea6cff3869eea6a7e383fe01ff9ed9fe70d3dd4d4fc707fbfbfe01b3fce1a7ba9a9f8e0fe7a7fc0367f9c34f75353f001f8e0ff806cff3869eea6a7dff7f1c1ff00d9fe70d3dd4d4f3fffe383fe01b3fce1a7ba9a9d6defc707fc0367f9c34f75003a9a9f8e0ff806cff3869ee86075353f1c1ff00d9fe70c01869eea6a7e383fe01b3fce12530d3dd4d4fc707fc0367f9c04061a7ba9a9f8e0ff806ce0167f9c34f75353f1c1ff00d8382cff3869eea6a7e383fe01a26859fe70d3dd4d4fc707fc030698b3fce1a7ba9a9f8e0ff805300d67f9c34f75353f1c1ff009e586cff3869eea6a7e383fe011595d9fe70d3dd4d4fc707fc02071fb3fce1a7ba9a9f8e0ff80401ff67f9c34f75353f1c1ff0000006cff3869eea6a7fbfbfe000000d9fe70d3dd4d4fe7a7fc000001b3fce1a7ba9a9f8e0ff800000367f9c34f75003a9a9f8e000006cff38600c34f75353f1c00000d9c02cff3869eea6a7e3800001b07059fe70d3dd4d4ff80000029806c34f75353f1c1ff0000004f2c367f9ea6a7e383fe0000008acaecff3869efc707fc000001038fd9fe70d3dd4d4ff800000200ffb3fce1a7ba9a9f8e0]

def hashP7 : List Nat := [0xe000018000000000a81e0000140000400000000000000000000000000000000000200000018000000000140000000000000000000000000000050000000000000000005c0000000006c000000000000000000000010800,
0x408c0c812000080000000000000e800034000068000000240981f000000000000000000600004800008800000000080000000001100000002c000000000000000000007004000000000000000000000b00f00c03800000]

def dataP8 : List Nat := [0x367f9c34f75353f1c1ff00]

def hashP8 : List Nat := [0x800]

def decP : List Nat := [0x26262626262626262600000000ffff0000ff038c901010101010101010000000007fff80000001c009c9c9c9c9c9c9c9c9c00000003fc0003fc000c3c0a0a0a0a0a0a0a0a0a00000001fe0000000004143f3f3f3f3f3f3f3f3f0000000000ffffffff01ff93939393939393939380000000007f807fff80c7c8c8c8c8c8c8c8c8c8c0000000003fc03fffc061e4444444444444444440000000001fe01fffe030b2222222222222222220000000000ff0000ff01849b9b9b9b9b9b9b9b9b800000000000007f8000a7888888888888888888800000000000003fc0004143e3e3e3e3e3e3e3e3e0000000001fffffffe01ff0707070707070707070000000000ff00ffff008f80808080808080808080000000007f807fff8041c0000000000000000000000000003fc0003fc02023e3e3e3e3e3e3e3e3e000000000001fffffe00ff1f1f1f1f1f1f1f1f1f000000000000ffff00007f0f8f8f8f8f8f8f8f8f8000000000007f807f803f4787878787878787878000000000003fc03fc01f23c3c3c3c3c3c3c3c3c000000000001fe000000f81d1d1d1d1d1d1d1d1d000000000000ff0000007a0c0c0c0c0c0c0c0c0c0000000000007f8000003805c5c5c5c5c5c5c5c5c000000000003fffc0001bc2a2a2a2a2a2a2a2a2a000000000001fe000000d4141414141414141414000000000000ff000000680b8b8b8b8b8b8b8b8b800000000000007f800027858585858585858585800000000000000000001302a2a2a2a2a2a2a2a2a0000000000000000000094080808080808080808000000000000ff00ff0030850505050505050505000000000000007fff800ac1c1c1c1c1c1c1c1c1c00000000000003fffc003e02020202020202020200000000000001fe000006,
0x5050505050505050500ffff00ff00ff00002a2a000000000000000000007fff80007fff807f9450454545454545454545403fffc000003fc0000a1a800000000000000000001fffe000001fe000050406a6a6a6a6a6a6a6a6a0000ffff00ff00ffff1d95b7b7b7b7b7b7b7b7b78000007fffff807fff8bcfdfdfdfdfdfdfdfdfdfc000003fc03fffffffc57fed4d4d4d4d4d4d4d4d4000001fe01fe01fffe2b2b606060606060606060000000ff00ff00000015803fbfbfbfbfbfbfbfbf8000007f80007fff800abf9a9a9a9a9a9a9a9a9a8000003fc000003fc005454bebebebebebebebebe000001fe01fffffffe29ff484848484848484848000000ff00ff0000ff1490aeaeaeaeaeaeaeaeae8000007f80007f80000a3d1616161616161616160000003fc0003fc000051c0909090909090909090000001fe000000000028207e7e7e7e7e7e7e7e7e0000000000ffff00ff11fcb5353535353535353500000000007f807fff88cada9a9a9a9a9a9a9a9a80000000003fc0003fc4652d4d4d4d4d4d4d4d4d400000000000001fe00222a484848484848484848000000000000000000101013939393939393939380007fffffff807fff87c7c0000000000000000000003fffc03fc0003fc32023e3e3e3e3e3e3e3e3e0001fffe0001fffffe18ff0000000000000000000000ffff00000000000c001393939393939393938000007fffff807fff83c7c888888888888888888000003fc03fc03fffc16163e3e3e3e3e3e3e3e3e000001fe0001fffffe08ff000000000000000000000000ff000000ff0004011f9f9f9f9f9f9f9f9f800000007fffffffff81ffc9c9c9c9c9c9c9c9c9c00000003fffc03fffc0e3e4e4e4e4e4e4e4e4e4e00000001fffe0001fe071d,
0xc8c8c8c8c8c8c8c8c80000ffff00000000005c1053d3d3d3d3d3d3d3d380007fffffff807fffa7c7e8e8e8e8e8e8e8e8e8c0003fffc03fc03fffd361f3f3f3f3f3f3f3f3f3e0001fffe01fffffffe99ff8181818181818181810000ffff00ff00ffff4c83cfcfcfcfcfcfcfcfcf80007fff80007fffffa63fe5656565656565656540003fffc0003fffc0131ad1313131313131313120001fffe0001fffffe98678181818181818181810000ffff000000ff004c0340404040404040404000007fff8000000000260025656565656565656540003fc000003fc000121a90303030303030303020001fe0000000000009004b7b7b7b7b7b7b7b7b700000000000000ff00414f4bcbcbcbcbcbcbcbcb800000000000007f802027a06060606060606060400000000000003fc01000cdedededededededede01fffffffffffffffe7f7f7f7f7f7f7f7f7f7f7f00ffffff00ffffffff3dffb53535353535353535007fffff807fffffff9edada9a9a9a9a9a9a9a9a803fffffc0003fffc00f4d4bebebebebebebebebe01fffffe01fffffffe79ff49494949494949494900ffffff00ffffffff3cb3a42424242424242424007fffff807fffffff9e58d21212121212121212003fffffc03fffc03fcf2c280808080808080808001fffffe01fe00000079005f5f5f5f5f5f5f5f5f00ffffff0000ffff003c7f2eaeaeaeaeaeaeaeae807fffff80007f80001e3d161616161616161616003fffffc0003fc0000f1c090909090909090909001fffffe0001fe0000786048484848484848484800ffff0000ffff00ff38b0af2f2f2f2f2f2f2f2f007f8000007fff807f987e521212121212121212003fc000003fffc03fcc2c290909090909090909001fe00000001fe00006060,
0x606060606060606060ffff0000ff00000000b3002e2e2e2e2e2e2e2e2e7fff80007f807f8000593c1616161616161616163fffc0003fc03fc0002c9c0808080808080808081fffe0001fe0000000164007a7a7a7a7a7a7a7a7affff000000ffff00ffb1f4af2f2f2f2f2f2f2f2f7fff800000007f807fd83e5616161616161616163fffc00000003fc0002c1c0909090909090909091fffe000000000000016020404040404040404040ffff00000000000000b0001b9b9b9b9b9b9b9b9bffff80007fffffffffd1f7cd8d8d8d8d8d8d8d8dbfffc0003fffffc03fe8fb26c6c6c6c6c6c6c6c6dfffe0001fe01fe000146d8202020202020202020ffff0000ff00000000a3000a8a8a8a8a8a8a8a8affff80007f807f800051350505050505050505053fffc0003fc03fc000289a0000000000000000001fffe0001fe000000014400101010101010101010ffff00000000ff0000a0603f3f3f3f3f3f3f3f3f7f8000007fff80007fc9ee5a9a9a9a9a9a9a9a9abfc000003fffc0003fe4e52fcfcfcfcfcfcfcfcfdfe000001fe0000000126b8373737373737373737ff000000ffff00ffff83cf9b1b1b1b1b1b1b1b1b7f8000007fff80007fc1e64d8d8d8d8d8d8d8d8dbfc000003fc000000020d30404040404040404041fe000001fe000000010600141414141414141414ff000000ff0000000082480000000000000000007f8000007f8000000041000404040404040404043fc00000000000000020101bfbfbfbfbfbfbfbfbe01fffffe01fffffffef9ffc9c9c9c9c9c9c9c9c900ffffff00ffffffff7cb3e46464646464646464007fffff80007f80003e183fffffffffffffffffc0003fffc03fffffffd77ffd7d7d7d7d7d7d7d7d60001fffe01fe01fffebb2f,
0x808080808080808080ff000000ff00000000c2005959595959595959597f8000000000007f8060a2a424242424242424243fc00000000000000030101010101010101010101fe000000000000000180007e7e7e7e7e7e7e7e7effffffffffffff00ffbffcb434343434343434347fffffffffffff807fdfd85818181818181818183fffffffffffc000002fe00909090909090909091fffffffffffffe01ff7d61585858585858585858ffffffff0000ff0000bc703f3f3f3f3f3f3f3f3f7fffff807fffff807fddfe5f9f9f9f9f9f9f9f9fbfffc03fffffffffffedff6d4d4d4d4d4d4d4d4d5fffe01fffffe01ffff6f2b606060606060606060ffff00ffffff000000b7802c2c2c2c2c2c2c2c2c7fff807f80007f80005a381fdfdfdfdfdfdfdfdfffffc0003fffffffffecffefefefefefefefefefffffe0001fffffe01ff67fd7e7e7e7e7e7e7e7e7effff0000ffffff00ffb3fcbf3f3f3f3f3f3f3f3f7fff80007fffff800059fe1e1e1e1e1e1e1e1e1e3fffc0003fffffc0002cfc0ececececececececedfffe0001fffffe000167d8747474747474747474ffff0000ffffff0000b3e83b3b3b3b3b3b3b3b3b7fff80007fff80000059e61a9a9a9a9a9a9a9a9abfffc0003fffffc03feced2d0d0d0d0d0d0d0d0d1fffe0001fffffe01ff67616a6a6a6a6a6a6a6a6affff0000ffff0000ffb394b535353535353535357fff80007fff80000059ca199999999999999999bfffc0003fffc0003fece32c0c0c0c0c0c0c0c0c1fffe0001fffe00000167007e7e7e7e7e7e7e7e7effff0000ff00ff0000b37c3c3c3c3c3c3c3c3c3c7fff80007f807f800059b81d9d9d9d9d9d9d9d9dbfffc0003fc00000002cd30d4d4d4d4d4d4d4d4d5fffe0001fe000000016628,
0x808080808080808080ffff0000ff00000000e2007fffffffffffffffffff80007fffff807fffebeffabababababababababfc0003fffffc03ffff5e57c1c1c1c1c1c1c1c1c1fe0001fffffe000001af00ffffffffffffffffffff0000ffff0000ff00d75f7474747474747474747f80007fff800000006b883838383838383838383fc0003fffc000000035c01bbbbbbbbbbbbbbbbbbfe0001fffe00000001acb4fafafafafafafafafaff0000ff00ff00ffffd5d5ec6c6c6c6c6c6c6c6c7f80007f80000000006a283fffffffffffffffffffc000003fc0003fc034d7d6f6f6f6f6f6f6f6f6ffe01fffffffe01ffff9f9fb7b7b7b7b7b7b7b7b7ff00ffffff0000ff00cf4f50d0d0d0d0d0d0d0d0ff807fffff80007f806781a828282828282828283fc03fffffc000000033c016f6f6f6f6f6f6f6f6ffe0001fffe0001fe018e9eb7b7b7b7b7b7b7b7b7ff000000ffff00ffffc3cfd3d3d3d3d3d3d3d3d3ff8000007fff807fffe1c7e8a8a8a8a8a8a8a8a8bfc000003fffc03ffff0e17414141414141414141fe000001fffe0001ff8701a0a0a0a0a0a0a0a0a0ff000000ffff000000c3805fdfdfdfdfdfdfdfdfff8000007f807fffffe1bfedededededededededffc000003fc0003fc030d3d6f6f6f6f6f6f6f6f6ffe000001fe00000001869cb6b6b6b6b6b6b6b6b6ff000000ff00000000c34c5adadadadadadadadaff8000007f8000000061a52c2c2c2c2c2c2c2c2c3fc000003fc000000030d01454545454545454545fe000001fe0001fe01860aa1a1a1a1a1a1a1a1a1ff000000ff0000ff00c3035050505050505050507f8000007f8000000061802565656565656565657fc000003fffc0003ff0b2b2b2b2b2b2b2b2b2b2bfe000001fe000000018494,
0x959595959595959595ffffffffff00ffff00ee6b4acacacacacacacacaffffffffff807f800077352060606060606060607fffffffffc0003fc03b80d010101010101010101fffffffffe00000001dc00b7b7b7b7b7b7b7b7b7ffffff00ffffffffffebefdbdbdbdbdbdbdbdbdbffffff807fffff807ff5f769e9e9e9e9e9e9e9e9ffffffc03fffc03ffffae3f454545454545454545fffffe01fffe01ffffd70ba0a0a0a0a0a0a0a0a0ffffff00ffff000000eb805bdbdbdbdbdbdbdbdbffffff807f807fff8075b7adededededededededffffffc03fc03fc0003adb96b6b6b6b6b6b6b6b6bfffffe01fe01fe0001d6d4b7b7b7b7b7b7b7b7b7ffffff00ff0000ff00eb4f5050505050505050507fffff807f8000000075802565656565656565657fffffc03fffffc03ffabab010101010101010101fffffe01fffe0001ffd501808080808080808080ffffff00ffff000000ea804fcfcfcfcfcfcfcfcfffffff807f807ffffff53fe565656565656565657fffffc03fc03fc0003a9a9292929292929292929fffffe01fe01fe0001d4d0909090909090909090ffffff00ff00ff0000ea604acacacacacacacacaffffff807f8000000075252060606060606060607fffffc03fc03fc0003a889010101010101010101fffffe01fe01fe0001d440818181818181818181ffffff00ff00000000ea024040404040404040407fffff807f8000000075002424242424242424243fffffc000003fc0003a181010101010101010101fffffe000000000001d000b7b7b7b7b7b7b7b7b7ffff0000ff00ffff00e36f5bdbdbdbdbdbdbdbdbffff80007f80007f8071a7a828282828282828283fffc0003fc000000038c012b2b2b2b2b2b2b2b2bfffe0001fe01fe0001c4d4,
0xd8d8d8d8d8d8d8d8d8ffffffff0000ff0000fc706868686868686868687fffffff80007f80007e303434343434343434343fffffffc0000000003f101919191919191919191fffffffe0001fe0001f860c8c8c8c8c8c8c8c8c8ffffffff0000000000fc106060606060606060607fffffff80000000007e003fffffffffffffffffffffffc03ffffffffffeffffffffffffffffffffffffffe01fffffe01fff7fdfefefefefefefefefeffffff00ffffff00fffbfcfafafafafafafafafaffffff807fffff80007df53838383838383838383fffffc03fffc000003ee01fffffffffffffffffffffffe01fe01fffe01f6feffffffffffffffffffffffff00ff00ff0000fb7e7070707070707070707fffff807f800000007d803777777777777777777fffffc03fc03fc0003e9e9b1b1b1b1b1b1b1b1b1fffffe01fe01fe0001f4e0c0c0c0c0c0c0c0c0c0ffffff00ff00000000fa006c6c6c6c6c6c6c6c6c7fffff8000007f80007c383fffffffffffffffffffffc0003ffffffffffcffffffffffffffffffffffffe0001fffffe01ffe7fdfefefefefefefefefeffff0000ffffff00fff3fcfbfbfbfbfbfbfbfbfbffff80007fff807f8079e7b838383838383838383fffc0003fffc000003ce01fffffffffffffffffffffe0001fe01fffe01e6fef8f8f8f8f8f8f8f8f8ffff0000ff00ff0000f3707fffffffffffffffffffff80007f80007f8079afbdfdfdfdfdfdfdfdfdffffc0003fc0003fc03cd3dc1c1c1c1c1c1c1c1c1fffe0001fe00000001e600ddddddddddddddddddffff0000ff00ff0000f27a6c6c6c6c6c6c6c6c6c7fff800000007f800078382dededededededededfffffffffffffffffffbfbf2b2b2b2b2b2b2b2b2bfffffffffffffe01ffddd5,
0xe0e0e0e0e0e0e0e0e0ffffffffffff00ff00ff817070707070707070707fffffffffff80007fffc07838383838383838383fffffffffffc000003fe01fffffffffffffffffffffffffffe01fffe01fefeffffffffffffffffffffffffffff00ff0000ff7e7f7f7f7f7f7f7f7f7f7fffffffff807f80007fbe3f7f7f7f7f7f7f7f7f7fffffffffc03fc0003fde9f1f1f1f1f1f1f1f1f1fffffffffe01fe0001fee0f7f7f7f7f7f7f7f7f7ffffffffff0000ff00ff4f7474747474747474747fffffffff807f80007f983abababababababababfffffffffc0003fc03fc55c1c1c1c1c1c1c1c1c1fffffffffe00000001fe00ddddddddddddddddddffffffffffffff00fffefae464646464646464647fffffffffffff807fff587030303030303030303fffffffffffc000003fa01bbbbbbbbbbbbbbbbbbfffffffffe01fffe01fcf6ddddddddddddddddddffffffffff00ff0000fe7a6e6e6e6e6e6e6e6e6e7fffffffff807f80007f3c3636363636363636363fffffffffc03fc0003f9c1abababababababababfffffffffe01fe0001fcd4c8c8c8c8c8c8c8c8c8ffffffffff00ff0000fe306464646464646464647fffffffff800000007f083030303030303030303fffffffffc00000003f801f5f5f5f5f5f5f5f5f5fffffffe01fffffffffbebfafafafafafafafafaffffffff0000ffff00fd756c6c6c6c6c6c6c6c6c7fffffff807fff807ffe7877f7f7f7f7f7f7f7f7ffffffffc0003fffffff1ffbfbfbfbfbfbfbfbfbffffffffe0001fffe01f8feddddddddddddddddddffffffff0000ff0000fc7a6cececececececececffffffff80007fff807e39b676767676767676767fffffffc0003fc0003f1c9b1b1b1b1b1b1b1b1b1fffffffe0001fffe01f8e2,
0x7fffffffffffffffffffffffffffffffff807fffbfffffffffffffffffffffffffffffffc03fffffbfdfdfdfdfdfdfdfdfdfffffffffffffe01fffff9fefefefefefefefefeffffffffffffff0000fffc7efefefefefefefefeffffffffffffff80007ffd3e3e3e3e3e3e3e3e3e3fffffffffffffc0003ffc1efefefefefefefefeffffffffffffffffe01ffdef5f5f5f5f5f5f5f5f5ffffffffffffff0000ffea7a7a7a7a7a7a7a7a7a7fffffffffffff80007ff43c3c3c3c3c3c3c3c3c3fffffffffffffc0003ff81efefefefefefefefeffffffffffffe01fe01ff9ef6f6f6f6f6f6f6f6f6ffffffffffff000000ffcc7afafafafafafafafaffffffffffff8000007fe53c3c3c3c3c3c3c3c3c3fffffffffffc000003ff01d5d5d5d5d5d5d5d5d5ffffffffffffffffffff6be9e9e9e9e9e9e9e9e9ffffffffffffffffffffb3f474747474747474747fffffffffffff807fffd87a3a3a3a3a3a3a3a3a3fffffffffffffc0003fec1c1c1c1c1c1c1c1c1c1fffffffffffffe0001ff40ebebebebebebebebebffffffffffff00ffffff97f575757575757575757fffffffffff807fffffcafabababababababababfffffffffffc03fc03fe55d5d5d5d5d5d5d5d5d5fffffffffffe0001ffff29e8e8e8e8e8e8e8e8e8ffffffffffff0000ffff90f474747474747474747fffffffffff8000007fc839f9f9f9f9f9f9f9f9ffffffffffffc03fffffe3fc5c5c5c5c5c5c5c5c5fffffffffffe01ffffff0be2e2e2e2e2e2e2e2e2ffffffffffff00ff00ff8570f0f0f0f0f0f0f0f0ffffffffffff807fffffc1f878787878787878787fffffffffffc03fc03fe0dc3c3c3c3c3c3c3c3c3fffffffffffe000001ff04]

def Parent : Certificate :=
  ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], 41660, [120020, 92153, 99998, 129248, 130816], [(0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 9), (0, 13), (0, 15), (1, 2), (1, 3), (1, 4), (1, 5), (1, 7), (1, 9), (1, 13), (1, 15), (6, 2), (6, 3), (6, 4), (6, 5), (6, 7), (6, 9), (6, 13), (6, 15), (8, 2), (8, 3), (8, 4), (8, 5), (8, 7), (8, 9), (8, 13), (8, 15), (10, 2), (10, 3), (10, 4), (10, 5), (10, 7), (10, 9), (10, 13), (10, 15), (11, 2), (11, 3), (11, 4), (11, 5), (11, 7), (11, 9), (11, 13), (11, 15), (12, 2), (12, 3), (12, 4), (12, 5), (12, 7), (12, 9), (12, 13), (12, 15), (14, 2), (14, 3), (14, 4), (14, 5), (14, 7), (14, 9), (14, 13), (14, 15), (16, 2), (16, 3), (16, 4), (16, 5), (16, 7), (16, 9), (16, 13), (16, 15)], [0, 0, 0, 14, 216, 1070, 625, 36, 1],
    [dataP0, dataP1, dataP2, dataP3, dataP4, dataP5, dataP6, dataP7, dataP8], 103, 17, 131071, true, [1, 1, 1, 32, 512, 4096, 2048, 128, 2], [hashP0, hashP1, hashP2, hashP3, hashP4, hashP5, hashP6, hashP7, hashP8],
    17, 72, 319, decP⟩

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
theorem cacheCheck312 : ∀ j, 312 ≤ j → j < 319 → cacheTest Parent j = true :=
  span_ok (by decide +kernel : span (cacheTest Parent) 7 312 = true)

theorem cachedOK (i : Nat) (hi : i < Parent.cacheCount) : cacheTest Parent i = true :=
  (range_split (range_split (range_split (range_split cacheCheck0 cacheCheck24) (range_split cacheCheck48 cacheCheck72)) (range_split (range_split cacheCheck96 cacheCheck120) (range_split cacheCheck144 cacheCheck168))) (range_split (range_split (range_split cacheCheck192 cacheCheck216) (range_split cacheCheck240 cacheCheck264)) (range_split cacheCheck288 cacheCheck312))) i (Nat.zero_le i) hi

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked3_0 : ∀ j, 0 ≤ j → j < 14 → testState Parent emptyCut 3 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 3) 14 0 = true)

theorem level3 : ∀ j, 0 ≤ j → j < 14 → testState Parent emptyCut 3 j = true := checked3_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_24 : ∀ j, 24 ≤ j → j < 48 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 24 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_48 : ∀ j, 48 ≤ j → j < 72 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 48 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_72 : ∀ j, 72 ≤ j → j < 96 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 72 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_96 : ∀ j, 96 ≤ j → j < 120 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 96 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_120 : ∀ j, 120 ≤ j → j < 144 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 120 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_144 : ∀ j, 144 ≤ j → j < 168 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 144 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked4_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent emptyCut 4 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 4) 24 192 = true)

theorem level4 : ∀ j, 0 ≤ j → j < 216 → testState Parent emptyCut 4 j = true := (range_split (range_split (range_split (range_split checked4_0 checked4_24) (range_split checked4_48 checked4_72)) (range_split (range_split checked4_96 checked4_120) (range_split checked4_144 checked4_168))) checked4_192)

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
theorem checked5_168 : ∀ j, 168 ≤ j → j < 192 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 168 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_192 : ∀ j, 192 ≤ j → j < 216 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 192 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_216 : ∀ j, 216 ≤ j → j < 240 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 216 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_240 : ∀ j, 240 ≤ j → j < 264 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 240 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_264 : ∀ j, 264 ≤ j → j < 288 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 264 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_288 : ∀ j, 288 ≤ j → j < 312 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 288 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_312 : ∀ j, 312 ≤ j → j < 336 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 312 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_336 : ∀ j, 336 ≤ j → j < 360 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 336 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_360 : ∀ j, 360 ≤ j → j < 384 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 360 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_384 : ∀ j, 384 ≤ j → j < 408 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 384 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_408 : ∀ j, 408 ≤ j → j < 432 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 408 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_432 : ∀ j, 432 ≤ j → j < 456 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 432 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_456 : ∀ j, 456 ≤ j → j < 480 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 456 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_480 : ∀ j, 480 ≤ j → j < 504 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 480 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_504 : ∀ j, 504 ≤ j → j < 528 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 504 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_528 : ∀ j, 528 ≤ j → j < 552 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 528 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_552 : ∀ j, 552 ≤ j → j < 576 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 552 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_576 : ∀ j, 576 ≤ j → j < 600 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 576 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_600 : ∀ j, 600 ≤ j → j < 624 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 600 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_624 : ∀ j, 624 ≤ j → j < 648 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 624 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_648 : ∀ j, 648 ≤ j → j < 672 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 648 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_672 : ∀ j, 672 ≤ j → j < 696 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 672 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_696 : ∀ j, 696 ≤ j → j < 720 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 696 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_720 : ∀ j, 720 ≤ j → j < 744 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 720 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_744 : ∀ j, 744 ≤ j → j < 768 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 744 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_768 : ∀ j, 768 ≤ j → j < 792 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 768 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_792 : ∀ j, 792 ≤ j → j < 816 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 792 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_816 : ∀ j, 816 ≤ j → j < 840 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 816 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_840 : ∀ j, 840 ≤ j → j < 864 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 840 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_864 : ∀ j, 864 ≤ j → j < 888 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 864 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_888 : ∀ j, 888 ≤ j → j < 912 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 888 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_912 : ∀ j, 912 ≤ j → j < 936 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 912 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_936 : ∀ j, 936 ≤ j → j < 960 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 936 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_960 : ∀ j, 960 ≤ j → j < 984 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 960 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_984 : ∀ j, 984 ≤ j → j < 1008 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 984 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1008 : ∀ j, 1008 ≤ j → j < 1032 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1008 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1032 : ∀ j, 1032 ≤ j → j < 1056 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 24 1032 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked5_1056 : ∀ j, 1056 ≤ j → j < 1070 → testState Parent emptyCut 5 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 5) 14 1056 = true)

theorem level5 : ∀ j, 0 ≤ j → j < 1070 → testState Parent emptyCut 5 j = true := (range_split (range_split (range_split (range_split (range_split (range_split checked5_0 checked5_24) (range_split checked5_48 checked5_72)) (range_split (range_split checked5_96 checked5_120) (range_split checked5_144 checked5_168))) (range_split (range_split (range_split checked5_192 checked5_216) (range_split checked5_240 checked5_264)) (range_split (range_split checked5_288 checked5_312) (range_split checked5_336 checked5_360)))) (range_split (range_split (range_split (range_split checked5_384 checked5_408) (range_split checked5_432 checked5_456)) (range_split (range_split checked5_480 checked5_504) (range_split checked5_528 checked5_552))) (range_split (range_split (range_split checked5_576 checked5_600) (range_split checked5_624 checked5_648)) (range_split (range_split checked5_672 checked5_696) (range_split checked5_720 checked5_744))))) (range_split (range_split (range_split (range_split checked5_768 checked5_792) (range_split checked5_816 checked5_840)) (range_split (range_split checked5_864 checked5_888) (range_split checked5_912 checked5_936))) (range_split (range_split (range_split checked5_960 checked5_984) (range_split checked5_1008 checked5_1032)) checked5_1056)))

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
theorem checked6_624 : ∀ j, 624 ≤ j → j < 625 → testState Parent emptyCut 6 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 6) 1 624 = true)

theorem level6 : ∀ j, 0 ≤ j → j < 625 → testState Parent emptyCut 6 j = true := (range_split (range_split (range_split (range_split (range_split checked6_0 checked6_24) (range_split checked6_48 checked6_72)) (range_split (range_split checked6_96 checked6_120) (range_split checked6_144 checked6_168))) (range_split (range_split (range_split checked6_192 checked6_216) (range_split checked6_240 checked6_264)) (range_split (range_split checked6_288 checked6_312) (range_split checked6_336 checked6_360)))) (range_split (range_split (range_split (range_split checked6_384 checked6_408) (range_split checked6_432 checked6_456)) (range_split (range_split checked6_480 checked6_504) (range_split checked6_528 checked6_552))) (range_split (range_split checked6_576 checked6_600) checked6_624)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_0 : ∀ j, 0 ≤ j → j < 24 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 24 0 = true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked7_24 : ∀ j, 24 ≤ j → j < 36 → testState Parent emptyCut 7 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 7) 12 24 = true)

theorem level7 : ∀ j, 0 ≤ j → j < 36 → testState Parent emptyCut 7 j = true := (range_split checked7_0 checked7_24)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem checked8_0 : ∀ j, 0 ≤ j → j < 1 → testState Parent emptyCut 8 j = true :=
  span_ok (by decide +kernel : span (testState Parent emptyCut 8) 1 0 = true)

theorem level8 : ∀ j, 0 ≤ j → j < 1 → testState Parent emptyCut 8 j = true := checked8_0

theorem allP : ∀ s ≤ 8, ∀ i < count Parent s, testState Parent emptyCut s i = true := by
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

theorem low : Lower (dom Parent) Parent.roots Parent.target 9 :=
  verifiedLower (C := Parent) (cut := emptyCut) (cap := 8) (start := 4)
    (by decide) (by decide +kernel) (by simp [emptyCut])
    cachedOK allP (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide)

def sampleRows : List Nat := [2, 4, 5, 6, 7, 10, 11, 15, 18, 22, 23, 24, 25, 26, 27, 29, 31]
def domain : Nat := dom Parent
def roots : List Nat := Parent.roots

def pt5 (r : Nat) : Fin 5 → Bool := fun i => (sampleRows.getD r 0).testBit i.val
theorem roots_bits : ∀ r : Fin 17, roots.map (·.testBit r.val) = List.ofFn (pt5 r.val) := by decide +kernel
theorem domain_lt : ∀ r : Fin 17, domain.testBit r.val = true := by decide +kernel
theorem lower_to_circuit5 (f : (Fin 5 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 17, T.testBit r.val = f (pt5 r.val))
    (hncT : ¬ IsConst domain T)
    (hlow : Lower domain roots T lb) :
    ∀ t : ℕ, HasCircuitSize 5 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots, Avail mask256 roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots hfan 0 roots roots rfl hsup0
  set out := (execN C.gates roots).getD C.output 0
  have hout : out &&& domain = T &&& domain := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 17
    · rw [domain_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt5 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : domain.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : domain < 2 ^ 17 := by decide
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



def fn (x : Fin 5 → Bool) : Bool := (1684071648 : Nat).testBit (tableIndex x)
theorem target_ok : ∀ r : Fin 17, Parent.target.testBit r.val = fn (pt5 r.val) := by decide +kernel
theorem lower : ∀ t : Nat, HasCircuitSize 5 fn t → 9 ≤ t :=
  lower_to_circuit5 fn Parent.target 9 target_ok (by
    change ¬ (Parent.target &&& domain = 0 ∨ Parent.target &&& domain = domain)
    decide +kernel) low

end PEqualNP.Outside.V_meta_126323__k10.Data


namespace PEqualNP.Outside.V_meta_126323__k10.Rename
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

lemma rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

lemma rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

lemma rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]



theorem preserves {n : ℕ} {f : (Fin n → Bool) → Bool} {s : ℕ}
    (pi : Fin n → Fin n) (h : HasCircuitSize n f s) :
    HasCircuitSize n (fun x => f (x ∘ pi)) s := by
  obtain ⟨C, hf, hs, he⟩ := h
  refine ⟨relabel n n pi C, ?_, by simpa [Circuit.size, relabel] using hs, ?_⟩
  · intro g hg
    obtain ⟨g0, h0, rfl⟩ := List.mem_map.mp hg
    simpa [relGate] using hf g0 h0
  · intro x
    exact (rel_fold n n pi C.gates _ _ (rel_init n n pi x)).2.2 C.output |>.trans (he (x ∘ pi))

end PEqualNP.Outside.V_meta_126323__k10.Rename


namespace PEqualNP.Outside.V_meta_126323__k10.Cofactor
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool


def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim_one (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      statVal (wiresFrom acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, elim_ok n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

end PEqualNP.Outside.V_meta_126323__k10.Cofactor


namespace PEqualNP.Outside.V_meta_126323__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def table : Nat := 0x78707800f870f800

def fn (x : Fin 6 → Bool) : Bool := table.testBit (tableIndex x)

def circuit : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [14, 10]⟩], 15⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 fn 10 :=
  ⟨circuit, by simp [circuit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_126323__k10
namespace PEqualNP.Outside.V_meta_126323__k10

open PEqualNP.MetaComplexity

def pi : Fin 6 → Fin 6 := ![5, 0, 1, 2, 3, 4]
def renamed (x : Fin 6 → Bool) : Bool := fn (x ∘ pi)
def restricted (x : Fin 5 → Bool) : Bool := renamed (Fin.snoc x true)

def pt {n : Nat} (r : Nat) (i : Fin n) : Bool := r.testBit i.val

theorem lift {n bnd : Nat} (f : (Fin (n + 1) → Bool) → Bool) (b : Bool)
    (hdep : ∃ x : Fin (n + 1) → Bool,
      f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (hlo : ∀ t : Nat, HasCircuitSize n (fun x => f (Fin.snoc x b)) t → bnd ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → bnd + 1 ≤ t := by
  intro t ht
  obtain ⟨s, ht', hs⟩ := Cofactor.gate_elim_one n f b t hdep hnc ht
  have := hlo s hs
  omega

theorem baseEq : ∀ x : Fin 5 → Bool, restricted x = Data.fn x := by decide +kernel

theorem lo5 : ∀ t : Nat, HasCircuitSize 5 restricted t → 9 ≤ t := by
  rw [funext baseEq]
  exact Data.lower

theorem lo6 : ∀ t : Nat, HasCircuitSize 6 renamed t → 10 ≤ t :=
  lift renamed true ⟨pt 5, by decide⟩ ⟨pt 0, pt 5, by decide⟩ lo5

theorem lower (t : Nat) (ht : HasCircuitSize 6 fn t) : 10 ≤ t :=
  lo6 t (Rename.preserves pi ht)

end PEqualNP.Outside.V_meta_126323__k10

theorem PEqualNP.Outside.V_meta_126323__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8678568427506432000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8678568427506432000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126323__k10.upper, PEqualNP.Outside.V_meta_126323__k10.lower⟩
